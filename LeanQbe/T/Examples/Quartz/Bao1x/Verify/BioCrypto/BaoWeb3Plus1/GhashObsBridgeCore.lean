/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.Dma3Plus1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3Subr
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridgeScratch
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 3 GHASH `CtReach` → `bioBdmaObs` Bridge (`BaoWeb3Plus1.GhashObsBridgeCore`)

Private-helper module proving:
1. `ghash_confined_of_validPc`: every valid PC of `ghash_shoup22_dma_c3` (`pc ∈ ghashValidPcs`)
   satisfies `DmaCore3ConfinedAt c sh` (zero FIFO/event/GPIO/quantum access across ALL 297 PCs).
2. `ctReach_bioBdmaObsList`: lifts ANY `CtReach ks₀ ks₁ L` (`GhashPureLeak L`) directly to exact
   `bioBdmaObsList 3 c₀ sh₀ clks = bdmaObsOfExtLeak sh₀.filter (extBusLeak L)`.
3. `cmv_x31_bioBdmaObs`: 1-step `c.mv rd, x31` emits `memAddr? = none, status = .stepped`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Per-Core BDMA Observation List & `extBusLeak` Decoder -/

/-- Exact list of `(pc, bdmaBusAddr?, status)` observations emitted by stepping core `cid`
along `clks` (non-quantum). -/
noncomputable def bioBdmaObsList (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState) :
    List (BitVec 30) → List BioObsEvent
  | [] => []
  | clk :: rest =>
    let env : BioCoreEnv := { quantum := false, clkCount := clk }
    let (c1, sh1, st) := stepCore cid c₀ sh₀ env
    { pc := c₀.pc
      memAddr? := (bioStepMemAddr? cid c₀ sh₀ env).bind (bdmaBusAddr? sh₀.filter)
      status := st } :: bioBdmaObsList cid c1 sh1 rest

theorem bioBdmaObsList_append (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (a b : List (BitVec 30)) :
    bioBdmaObsList cid c₀ sh₀ (a ++ b) =
      bioBdmaObsList cid c₀ sh₀ a ++
      bioBdmaObsList cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs a)).1
        (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs a)).2 b := by
  induction a generalizing c₀ sh₀ with
  | nil => rfl
  | cons clk rest ih =>
    simp only [List.cons_append, bioBdmaObsList, nonQuantumEnvs, List.map_cons, bioCoreSteps]
    rcases stepCore cid c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c1, sh1, st⟩
    simp only [ih c1 sh1]
    rfl

theorem bioBdmaObsList_take (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (clks : List (BitVec 30)) (k : Nat) :
    bioBdmaObsList cid c₀ sh₀ (clks.take k) = (bioBdmaObsList cid c₀ sh₀ clks).take k := by
  induction clks generalizing c₀ sh₀ k with
  | nil => simp [bioBdmaObsList]
  | cons clk rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.take_succ_cons, bioBdmaObsList]
      rcases stepCore cid c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c1, sh1, st⟩
      simp only [ih c1 sh1 k']

theorem bioBdmaObsTrace_coreRun (cid : CoreId) (s : BioSystem) (clks : List (BitVec 30))
    (hen : s.coreEnabled.get cid = true) :
    bioBdmaObsTrace cid s (clks.map fun clk => .coreStep cid clk) =
      bioBdmaObsList cid (s.cores.get cid) s.shared clks := by
  induction clks generalizing s with
  | nil => rfl
  | cons clk rest ih =>
    simp only [List.map_cons, bioBdmaObsTrace, beq_self_eq_true, ↓reduceIte, bioBdmaObsList,
      bioBdmaObs, bioCoreObs, stepSystem, hen, Bool.not_true, Bool.false_eq_true]
    rcases stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk } with
      ⟨c1, sh1, st⟩
    have hIh := ih { s with cores := s.cores.set cid c1, shared := sh1 } hen
    simpa [Vec4.get_set_same] using hIh

/-- Pure deterministic projection from an external-bus `LeakTrace` (`extBusLeak L`) and static
`FilterConfig` to the exact list of `BioObsEvent`s emitted by Core 3. -/
def bdmaObsOfExtLeak (cfg : FilterConfig) : LeakTrace 32 → List BioObsEvent
  | [] => []
  | .fetch pc _ :: .load a _ :: rest =>
    { pc := pc, memAddr? := bdmaBusAddr? cfg a, status := .stepped } :: bdmaObsOfExtLeak cfg rest
  | .fetch pc _ :: .store a _ :: rest =>
    { pc := pc, memAddr? := bdmaBusAddr? cfg a, status := .stepped } :: bdmaObsOfExtLeak cfg rest
  | .fetch pc _ :: rest =>
    { pc := pc, memAddr? := none, status := .stepped } :: bdmaObsOfExtLeak cfg rest
  | _ :: rest => bdmaObsOfExtLeak cfg rest

theorem bdmaObsOfExtLeak_append_of_fetch (cfg : FilterConfig) (a b : LeakTrace 32)
    (hb : b = [] ∨ ∃ pc sz t, b = .fetch pc sz :: t) :
    bdmaObsOfExtLeak cfg (a ++ b) = bdmaObsOfExtLeak cfg a ++ bdmaObsOfExtLeak cfg b := by
  suffices ∀ n a, a.length ≤ n →
      bdmaObsOfExtLeak cfg (a ++ b) = bdmaObsOfExtLeak cfg a ++ bdmaObsOfExtLeak cfg b from
    this a.length a (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro a ha
    cases a with
    | nil => rfl
    | cons _ _ => simp at ha
  | succ k ih =>
    intro a ha
    cases a with
    | nil => rfl
    | cons e1 rest1 =>
      cases e1 with
      | fetch pc sz =>
        cases rest1 with
        | nil =>
          rcases hb with rfl | ⟨_, _, _, rfl⟩ <;> simp [bdmaObsOfExtLeak]
        | cons e2 rest2 =>
          cases he2 : e2 with
          | load a' mw | store a' mw =>
            simp only [List.cons_append, bdmaObsOfExtLeak, ih rest2 (by grind)]
          | _ =>
            have h := ih (e2 :: rest2) (by grind)
            simp only [List.cons_append, bdmaObsOfExtLeak, he2] at h ⊢
            rw [h]
      | _ =>
        have h := ih rest1 (by grind)
        simp only [List.cons_append, bdmaObsOfExtLeak] at h ⊢
        exact h

/-! ## 2. Core 3 Fetch & `DmaCore3ConfinedAt` Across All 297 Valid PCs -/

private theorem bioFetch_eq_readU_ghash' {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems)
    {pc : BitVec 32} (heven : pc.getLsbD 0 = false) (hlt : pc.toNat < 706) :
    bioFetchHalf 3 sh pc = readU16LE ghashImg pc.toNat ∧
    (pc.toNat + 4 ≤ 708 → bioFetchWord32 3 sh pc = readU32LE ghashImg pc.toNat) := by
  have hcode := ghashCodeMatchesImage him
  have hrb : ∀ k, pc.toNat + k < 708 →
      bioReadByte 3 sh (pc + BitVec.ofNat 32 k) =
        (byteAt ghashImg (pc.toNat + k)).toBitVec := fun k hk => by
    have ha : pc + BitVec.ofNat 32 k = 0#32 + BitVec.ofNat 32 (pc.toNat + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.zero_add, BitVec.toNat_ofNat]
      omega
    rw [ha]
    exact hcode.2.2 (pc.toNat + k) (ghashImg_size ▸ hk)
  have hhalf : ∀ a : BitVec 32, a.getLsbD 0 = false →
      bioReadHalf 3 sh a = bioReadByte 3 sh (a + 1#32) ++ bioReadByte 3 sh a := fun a ha => by
    have hmod2 : a.toNat % 2 = 0 := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at ha
      omega
    have hw : bioReadWord32 3 sh (a + 1#32) = bioReadWord32 3 sh a := by
      unfold bioReadWord32 routeAddr
      rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
    have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
      have hb : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
        simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hx : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by simp [BitVec.extractLsb']
      rw [hb, hx]
      by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
    have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
      have hb : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
        simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have haLt := a.isLt
      have hx : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
        simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_zero]
        omega
      rw [hb, hx]
      by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
    unfold bioReadHalf bioReadByte
    rw [hw, hl0, hl1]
    cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)
  refine ⟨?_, fun h4 => ?_⟩
  · unfold bioFetchHalf readU16LE
    rw [hhalf pc heven, show pc + 1#32 = pc + BitVec.ofNat 32 1 from rfl, hrb 1 (by omega),
      show bioReadByte 3 sh pc = (byteAt ghashImg pc.toNat).toBitVec by
        simpa using hrb 0 (by omega)]
  · have he2 : (pc + 2#32).getLsbD 0 = false := by wnf_bv
    unfold bioFetchWord32 readU32LE
    rw [hhalf pc heven, hhalf (pc + 2#32) he2,
      show pc + 2#32 + 1#32 = pc + BitVec.ofNat 32 3 by wnf_omega,
      show pc + 2#32 = pc + BitVec.ofNat 32 2 from rfl,
      show pc + 1#32 = pc + BitVec.ofNat 32 1 from rfl,
      hrb 3 (by omega), hrb 2 (by omega), hrb 1 (by omega),
      show bioReadByte 3 sh pc = (byteAt ghashImg pc.toNat).toBitVec by
        simpa using hrb 0 (by omega)]
    wnf_omega

private theorem ghashValidPcsAux_even : ∀ fuel start pc, start % 2 = 0 →
    pc ∈ ghashValidPcsAux fuel start → pc < 706 ∧ pc % 2 = 0
  | 0, _, _, _, h => nomatch h
  | fuel + 1, start, pc, hev, h => by
    unfold ghashValidPcsAux at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | htl
      · exact ⟨by assumption, hev⟩
      · refine ghashValidPcsAux_even fuel _ pc ?_ htl
        split <;> omega
    · nomatch h

theorem ghash_bioDecode_of_validPc {sh : BioSharedState}
    (him : GhashCore3ImemLoaded sh.imems) {pc : BitVec 32} (hmem : pc.toNat ∈ ghashValidPcs) :
    ∃ d, bioDecode (bioFetchHalf 3 sh (pc &&& ~~~1#32))
        (bioFetchWord32 3 sh (pc &&& ~~~1#32)) = some d ∧
      bioDecode (readU16LE ghashImg pc.toNat) (readU32LE ghashImg pc.toNat) = some d ∧
      checkGhashPcMeta pc.toNat = true := by
  have hEv := ghashValidPcsAux_even 300 0 pc.toNat rfl hmem
  have hMeta := List.all_eq_true.mp ghash_validPcs_meta_ok pc.toNat hmem
  have hpcEven : pc.getLsbD 0 = false := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]
    omega
  have hpcAl : pc &&& ~~~1#32 = pc := by wnf_omega
  have ⟨hH, hW⟩ := bioFetch_eq_readU_ghash' him hpcEven hEv.1
  have hMeta' := hMeta
  unfold checkGhashPcMeta at hMeta'
  dsimp only at hMeta'
  cases hdec : bioDecode (readU16LE ghashImg pc.toNat) (readU32LE ghashImg pc.toNat) with
  | none =>
    rw [hdec] at hMeta'
    cases hMeta'
  | some d =>
    rw [hdec] at hMeta'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hMeta'
    have hEnd : pc.toNat + d.size ≤ 706 := hMeta'.1.2
    refine ⟨d, ?_, rfl, hMeta⟩
    rw [hpcAl, hH]
    by_cases h32 : ((readU16LE ghashImg pc.toNat).extractLsb' 0 2 == 3#2) = true
    · have hsz4 : d.size = 4 := by
        unfold bioDecode at hdec
        simp [h32] at hdec
        cases hd32 : decode32 .RV32 (readU32LE ghashImg pc.toNat) with
        | none => simp [hd32] at hdec
        | some i0 =>
          simp only [hd32] at hdec
          split at hdec <;> cases hdec
          rfl
      rw [hW (by omega), hdec]
    · unfold bioDecode at hdec ⊢
      rw [ite_eq_right h32] at hdec ⊢
      exact hdec

private theorem bioQuantaRd_false_of_wf' {d : DecodedBioInstr}
    (hwf : bioWellFormedInstr d = true) : bioQuantaRd d = false := by
  have href := bioWellFormedInstr_implies_refinable hwf
  unfold bioRefinableInstr at href
  simp_all

private theorem pureRv32e_fifo_ev_rd {sh : BioSharedState} {pc : BitVec 32} {d : DecodedBioInstr}
    (hdec : bioDecode (bioFetchHalf 3 sh (pc &&& ~~~1#32))
      (bioFetchWord32 3 sh (pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eBioInstr d = true) :
    bioFifoRdMask d = 0#4 ∧ bioEventRd d = false ∧
    (∀ rd, d.rd = some rd → rd.toNat < 16) := by
  have hwf : bioWellFormedInstr d = true := isPureRv32eBioInstr_implies_wellFormed hpure
  have hopP : opUsesOnlyRv32eRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  have hRdLt : ∀ rd, d.rd = some rd → rd.toNat < 16 := fun rd hrd => by
    have hRdEq : d.rd = opArchRd d.instr.op := by
      cases hf : isFenceOp d.instr.op with
      | false => exact (bioDecode_spec hdec).2.2.2.1 (hf.symm ▸ Bool.false_ne_true)
      | true =>
        have href := bioWellFormedInstr_implies_refinable hwf
        unfold bioRefinableInstr at href
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at href
        have hnone : d.rd.isSome = false := href.1.1.1.2.resolve_left (by simp [hf])
        rw [hrd] at hnone
        cases hnone
    rw [hrd] at hRdEq
    unfold opUsesOnlyRv32eRegs at hopP
    rw [← hRdEq] at hopP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hopP
    exact hopP.1.1
  let cT : BioCoreState := { ({} : BioCoreState) with pc := pc, eventMask := 1#32 }
  let shT : BioSharedState :=
    { sh with fifos := Vec4.replicate {}, eventBits := 0#24, fifoEvents := {} }
  have hdecT : bioDecode (bioFetchHalf 3 shT (cT.pc &&& ~~~1#32))
      (bioFetchWord32 3 shT (cT.pc &&& ~~~1#32)) = some d := hdec
  have hClean := stepCore_eq_clean_of_wellFormed 3 cT shT {} rfl rfl hdecT hwf
  have hArchFif : archFifoRdMask d.instr.op = 0#4 := by
    unfold opUsesOnlyRv32eRegs at hopP
    simp only [Bool.and_eq_true] at hopP
    have hZ : ∀ r : Reg, r.toNat < 16 → fifoMaskOfReg r = 0#4 := fun r hr => by
      cases r <;> first | rfl | exact absurd hr (by decide)
    unfold archFifoRdMask
    cases hs1 : (opSrcRegs d.instr.op).1 <;> cases hs2 : (opSrcRegs d.instr.op).2 <;>
      simp only [hs1, hs2, decide_eq_true_eq] at hopP ⊢ <;>
      simp [hZ, hopP]
  have hArchEv : archEventRd d.instr.op = false := by
    unfold opUsesOnlyRv32eRegs at hopP
    simp only [Bool.and_eq_true] at hopP
    have hZ : ∀ r : Reg, r.toNat < 16 → (r == .x30) = false := fun r hr => by
      cases r <;> first | rfl | exact absurd hr (by decide)
    unfold archEventRd
    cases hs1 : (opSrcRegs d.instr.op).1 <;> cases hs2 : (opSrcRegs d.instr.op).2 <;>
      simp only [hs1, hs2, decide_eq_true_eq] at hopP ⊢
    · rfl
    · simp [hZ _ hopP.2]
    · simp [hZ _ hopP.1.2]
    · simp [hZ _ hopP.1.2, hZ _ hopP.2]
  have hCleanNoBlk : checkArchReadBlock cT shT d.instr.op = none := by
    unfold checkArchReadBlock
    rw [hArchFif, hArchEv]
    rfl
  have hCleanNotBlk : ∀ r : BlockReason, (stepCore 3 cT shT {}).2.2 ≠ .blocked r := fun r hb => by
    rw [hClean] at hb
    unfold stepCoreCleanOp at hb
    rw [hCleanNoBlk] at hb
    dsimp only at hb
    split at hb
    · cases hb
    · rename_i nextPc wdata? shM _
      cases hrd : opArchRd d.instr.op with
      | none => simp [hrd] at hb
      | some rd =>
        cases wdata? with
        | none => simp [hrd] at hb
        | some wdata =>
          have hrdLt : rd.toNat < 16 := by
            unfold opUsesOnlyRv32eRegs at hopP
            rw [hrd] at hopP
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hopP
            exact hopP.1.1
          have hCwb : checkWriteBlock shM {} rd = none := by
            cases rd <;> first | rfl | exact absurd hrdLt (by decide)
          simp [hrd, hCwb] at hb
  have hRbNone : checkReadBlock cT shT {} d = none := by
    cases hrb : checkReadBlock cT shT {} d with
    | none => rfl
    | some reason =>
      have hStep : (stepCore 3 cT shT {}).2.2 = .blocked reason := by
        have htr : cT.trapped = false := rfl
        have hpw : cT.pendingWb = none := rfl
        unfold stepCore
        simp only [htr, Bool.false_eq_true, ↓reduceIte, hpw, hdecT, hrb]
      exact absurd hStep (hCleanNotBlk reason)
  unfold checkReadBlock at hRbNone
  rw [bioQuantaRd_false_of_wf' hwf] at hRbNone
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRbNone
  have hFeNone : firstEmptyFifo shT (bioFifoRdMask d) = none := by
    cases hfe : firstEmptyFifo shT (bioFifoRdMask d) with
    | none => rfl
    | some _ =>
      rw [hfe] at hRbNone
      cases hRbNone
  have hFif0 : bioFifoRdMask d = 0#4 := by
    unfold firstEmptyFifo at hFeNone
    have hEmp : ∀ f : FifoId, (shT.fifos.get f).readable = false := fun f => by
      cases f with | mk n hn => match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    simp only [hEmp, Bool.not_false, Bool.and_true] at hFeNone
    have hb0 : (bioFifoRdMask d)[0] = false := by
      cases h : (bioFifoRdMask d)[0]
      · rfl
      · simp [h] at hFeNone
    have hb1 : (bioFifoRdMask d)[1] = false := by
      cases h : (bioFifoRdMask d)[1]
      · rfl
      · simp [hb0, h] at hFeNone
    have hb2 : (bioFifoRdMask d)[2] = false := by
      cases h : (bioFifoRdMask d)[2]
      · rfl
      · simp [hb0, hb1, h] at hFeNone
    have hb3 : (bioFifoRdMask d)[3] = false := by
      cases h : (bioFifoRdMask d)[3]
      · rfl
      · simp [hb0, hb1, hb2, h] at hFeNone
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · simp [hb0]
    · simp [hb1]
    · simp [hb2]
    · simp [hb3]
  have hEvF : bioEventRd d = false := by
    rw [hFeNone] at hRbNone
    dsimp only at hRbNone
    have hAgg0 : shT.aggregatedEvents = 0#32 := by
      unfold BioSharedState.aggregatedEvents
      have h0 : evalFifoEventBits shT.fifos {} = 0#8 := by simp [evalFifoEventBits]
      change evalFifoEventBits shT.fifos {} ++ 0#24 = 0#32
      rw [h0]
      rfl
    cases he : bioEventRd d with
    | false => rfl
    | true => simp [cT, he, hAgg0] at hRbNone
  exact ⟨hFif0, hEvF, hRdLt⟩

/-- Every valid PC of `ghash_shoup22_dma_c3` is strictly `DmaCore3ConfinedAt` (zero FIFO `0..3`,
zero event `x27..x30`, zero GPIO `x21..x26`, zero quantum `x20`). -/
theorem ghash_confined_of_validPc {c : BioCoreState} {sh : BioSharedState}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : GhashCore3ImemLoaded sh.imems) (hmem : c.pc.toNat ∈ ghashValidPcs) :
    DmaCore3ConfinedAt c sh := by
  obtain ⟨d, hdecAt, hdecImg, hMeta⟩ := ghash_bioDecode_of_validPc him hmem
  unfold DmaCore3ConfinedAt
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdecAt]
  have hMeta' := hMeta
  unfold checkGhashPcMeta at hMeta'
  dsimp only at hMeta'
  rw [show BitVec.ofNat 32 c.pc.toNat = c.pc from BitVec.eq_of_toNat_eq (by simp),
    hdecImg] at hMeta'
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hMeta'
  have hRdSafe : ∀ rd : Reg, rd.toNat < 16 →
      rd ≠ .x16 ∧ rd ≠ .x17 ∧ rd ≠ .x18 ∧ rd ≠ .x19 ∧ rd ≠ .x21 ∧
      rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 ∧ rd ≠ .x28 ∧ rd ≠ .x29 := by
    intro rd hr
    cases rd <;> first | exact absurd hr (by decide) |
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide⟩
  have hClkConf : ∀ (rd : Reg), rd.toNat < 16 →
      d = ⟨⟨.ADD rd .x0 .x31⟩, 2, .x0, .x31, true, true, some rd⟩ →
      bioFifoRdMask d = 0#4 ∧ bioEventRd d = false ∧
      (∀ r, d.rd = some r → r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x21 ∧
        r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x28 ∧ r ≠ .x29) ∧
      (isPureRv32eBioInstr d = true ∨
        ((d.raddr1 ≠ .x16 ∧ d.raddr1 ≠ .x17 ∧ d.raddr1 ≠ .x18 ∧ d.raddr1 ≠ .x19 ∧
          d.raddr1 ≠ .x21 ∧ d.raddr1 ≠ .x30) ∧
         (d.raddr2 ≠ .x16 ∧ d.raddr2 ≠ .x17 ∧ d.raddr2 ≠ .x18 ∧ d.raddr2 ≠ .x19 ∧
          d.raddr2 ≠ .x21 ∧ d.raddr2 ≠ .x30))) := by
    rintro rd hrd rfl
    dsimp only
    exact ⟨rfl, rfl, fun r hr => Option.some.inj hr ▸ hRdSafe rd hrd,
      Or.inr ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
              ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩⟩
  rcases hMeta'.1.1.1.2 with hClk | hPure
  · unfold isGhashClkPc at hClk
    simp only [Bool.or_eq_true, beq_iff_eq] at hClk
    rcases hClk with ((h26 | h58) | h82) | hac
    · exact hClkConf .x12 (by decide)
        (Option.some.inj ((h26 ▸ hdecImg).symm.trans ghashClkBioDecode_all.1))
    · exact hClkConf .x14 (by decide)
        (Option.some.inj ((h58 ▸ hdecImg).symm.trans ghashClkBioDecode_all.2.1))
    · exact hClkConf .x15 (by decide)
        (Option.some.inj ((h82 ▸ hdecImg).symm.trans ghashClkBioDecode_all.2.2.1))
    · exact hClkConf .x15 (by decide)
        (Option.some.inj ((hac ▸ hdecImg).symm.trans ghashClkBioDecode_all.2.2.2))
  · obtain ⟨hFif, hEv, hRdLt⟩ := pureRv32e_fifo_ev_rd hdecAt hPure
    exact ⟨hFif, hEv, fun rd hrd => hRdSafe rd (hRdLt rd hrd), Or.inl hPure⟩

/-! ## 3. Generic `CtReach` → `bioBdmaObsList` Lifter (`ctReach_bioBdmaObsList`) -/

private theorem bdmaBusAddr_none_of_local (cfg : FilterConfig) {a : BitVec 32}
    (hlt : a.toNat < 0x1000) : bdmaBusAddr? cfg a = none := by
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bdmaBusAddr? routeAddr
  dsimp only
  rw [htop]
  rfl

private theorem memExpr_eval_eq_of_lt16 {c : BioCoreState} {sh : BioSharedState} {env : BioCoreEnv}
    {d : DecodedBioInstr} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ks)
    (e : MemExpr) (p : Std.Rco Int64) (hlt : e.base.toNat < 16) :
    letI : Kraken.Labels := ⟨fun _ => none⟩
    e.eval (buildKrakenEvalRegs 3 c sh env d) p = e.eval ks.data.regs p := by
  have hReg : (buildKrakenEvalRegs 3 c sh env d).get e.base = ks.data.regs.get e.base := by
    rw [hrel.regsEq e.base hlt]
    unfold buildKrakenEvalRegs
    dsimp only
    have hne : ∀ r : Reg, r.toNat ≥ 16 → r ≠ e.base := fun r hr h => by
      subst h
      omega
    split <;> try rw [RegFile.get_set_of_ne _ (hne _ ‹_›)]
    all_goals split <;> try rw [RegFile.get_set_of_ne _ (hne _ ‹_›)]
    all_goals exact BioRegs.toRegFile_get_lt16 _ hlt
  cases e with
  | mk base off =>
    dsimp only [MemExpr.eval]
    rw [hReg]

theorem fetchDecode_eq_bioDecode_ghash {pc : Nat} {sz' : Nat} {ins' : Instr}
    {d : DecodedBioInstr} {kspc : Int64}
    (hin : pcInImage 0#32 ghashImg.size kspc)
    (hpcNat : kspc.toUInt64.toNat = pc)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 kspc = some (sz', ins'))
    (hdec : bioDecode (readU16LE ghashImg pc) (readU32LE ghashImg pc) = some d) :
    d.instr = ins' ∧ d.size = sz' := by
  unfold fetchDecode at hfd
  simp only [hin, ↓reduceIte, hpcNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero] at hfd
  split at hfd
  · split at hfd
    · by_cases h32 : ((readU16LE ghashImg pc).extractLsb' 0 2 == 3#2) = true
      · rw [ite_eq_left h32] at hfd
        split at hfd
        · dsimp only [Config.rv32imc, Config.hasExt32] at hfd
          unfold bioDecode at hdec
          rw [ite_eq_left h32] at hdec
          cases hd : decode32 .RV32 (readU32LE ghashImg pc) with
          | none =>
            rw [hd] at hfd
            cases hfd
          | some i0 =>
            simp only [hd] at hfd hdec
            cases hs : isBioSupportedOp i0.op <;>
              simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hdec
            · cases hdec
            · cases hfd
              rw [← hdec]
              exact ⟨rfl, rfl⟩
        · cases hfd
      · rw [ite_eq_right h32] at hfd
        unfold bioDecode at hdec
        rw [ite_eq_right h32] at hdec
        cases hd : decode16 .RV32 (readU16LE ghashImg pc) with
        | none =>
          rw [hd] at hfd
          cases hfd
        | some i0 =>
          simp only [hd] at hfd hdec
          cases hs : isBioSupportedOp i0.op <;>
            simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at hdec
          · cases hdec
          · cases hfd
            rw [← hdec]
            exact ⟨rfl, rfl⟩
    · cases hfd
  · cases hfd

/-- **Generic `CtReach` → `bioBdmaObsList` Bridge (`ctReach_bioBdmaObsList`):**
For ANY pure RV32EC `CtReach ks₀ ks₁ L` span (`GhashPureLeak L`) starting from
`BioKrakenRelScratch 3 ghashImg 0#32 c₀ sh₀ ks₀`, Core 3's exact per-step
`(pc, bdmaBusAddr?, status)` observation list equals `bdmaObsOfExtLeak sh₀.filter (extBusLeak L)`
(100% determined by `sh₀.filter` and `extBusLeak L`, independent of all secret values and clocks!).
-/
theorem ctReach_bioBdmaObsList {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ ks₁ : MachineState 32} {L : LeakTrace 32}
    (him₀ : GhashCore3ImemLoaded sh₀.imems)
    (hrel₀ : BioKrakenRelScratch 3 ghashImg 0#32 c₀ sh₀ ks₀)
    (hreach : CtReach ks₀ ks₁ L) (hPureL : GhashPureLeak L) :
    ∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
      bioBdmaObsList 3 c₀ sh₀ clks = bdmaObsOfExtLeak sh₀.filter (extBusLeak L) := by
  have hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ghashImg 0#32)
      (fun st => st.ms = ks₁ ∧ st.leak = L) ⟨ks₀, []⟩ := by
    simpa using hreach.to_eventually []
  suffices hgen : ∀ {img : ByteArray} {st₀ : MachineStateCT 32}
      (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
        (fun st => st.ms = ks₁ ∧ st.leak = L) st₀)
      {Lrem : LeakTrace 32} {c : BioCoreState} {sh : BioSharedState},
      img = ghashImg →
      st₀.leak ++ Lrem = L →
      GhashCore3ImemLoaded sh.imems →
      BioKrakenRelScratch 3 img 0#32 c sh st₀.ms →
      GhashPureLeak Lrem →
      (Lrem = [] ∨ ∃ pc sz t, Lrem = .fetch pc sz :: t) ∧
      ∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak Lrem).length →
        bioBdmaObsList 3 c sh clks = bdmaObsOfExtLeak sh.filter (extBusLeak Lrem) from
    (hgen hev rfl rfl him₀ hrel₀ hPureL).2
  intro img st₀ hev
  induction hev with
  | done st hq =>
    intro Lrem c sh _ hpref _ _ _
    rcases hq with ⟨rfl, hL⟩
    have hnil : Lrem = [] := by
      have : st.leak ++ Lrem = st.leak ++ [] := by simpa [hL] using hpref
      exact List.append_cancel_left this
    subst hnil
    refine ⟨Or.inl rfl, fun clks hlen => ?_⟩
    cases clks with
    | nil => rfl
    | cons _ _ => cases hlen
  | step st midP hstep hcont ih =>
    intro Lrem c sh himg hpref him hrel hPure
    rcases st with ⟨ks, tr⟩
    have hstep1 :=
      (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x img 0#32 ⟨ks, tr⟩ midP).mp
        hstep
    by_cases hin : pcInImage 0#32 img.size ks.pc
    · obtain ⟨ksMid, hr1, hmid1⟩ := byteStepRel_exists hstep1
      let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks
      have hΔpc : fetchPcsOfLeak Δ = [c.pc] := by
        rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hrel.pcEq]
        congr 1
        wnf_omega
      have hExSplit : ∃ Ltail, Lrem = Δ ++ Ltail := by
        have hExQ : ∀ {s : MachineStateCT 32} {P : MachineStateCT 32 → Prop}
            (e : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) P s),
            ∃ s', P s' ∧ ∃ suf, s'.leak = s.leak ++ suf := by
          intro s P e
          induction e with
          | done a hq => exact ⟨a, hq, [], by simp⟩
          | step a mP hst' _ ih' =>
            have hs1 :=
              (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x img 0#32 a mP).mp hst'
            obtain ⟨ms', _, hm'⟩ := byteStepRel_exists hs1
            obtain ⟨s', hq', suf, hsuf⟩ := ih' _ hm'
            exact ⟨s', hq', byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 a.ms ++ suf,
              by simpa [List.append_assoc] using hsuf⟩
        obtain ⟨s', ⟨_, hLk⟩, suf, hsuf⟩ := hExQ (hcont _ hmid1)
        dsimp only at hLk hsuf
        rw [List.append_assoc, hLk, ← hpref] at hsuf
        exact ⟨suf, List.append_cancel_left hsuf⟩
      rcases hExSplit with ⟨Ltail, hLsplit⟩
      have hΔpure : GhashPureLeak Δ := fun e he => hPure e (hLsplit ▸ List.mem_append_left Ltail he)
      have hTailPure : GhashPureLeak Ltail :=
        fun e he => hPure e (hLsplit ▸ List.mem_append_right Δ he)
      obtain ⟨sz', ins', hfd', _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr1
      have hΔeq : Δ = .fetch c.pc sz' ::
          letI : Kraken.Labels := ⟨fun _ => none⟩
          let nextPc : Int64 := Int64.ofBitVec
            (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz').zeroExtend 64)
          ins'.op.leakEvents Config.rv32imc CtProfile.bao1x ⟨ks.pc, nextPc⟩ ks.data := by
        have hpcSw : ks.pc.toBitVec.setWidth 32 = c.pc := by
          rw [hrel.pcEq]
          wnf_omega
        unfold Δ byteStepDelta
        rw [hfd', hpcSw]
      have hFetchMem : c.pc.toNat ∈ ghashValidPcs ∧ isGhashClkPc c.pc = false :=
        hΔpure _ (hΔeq.symm ▸ List.mem_cons_self ..)
      obtain ⟨d, hdecPc, hdecImg, hMeta⟩ := ghash_bioDecode_of_validPc him hFetchMem.1
      have hPureD : isPureRv32eBioInstr d = true := by
        unfold checkGhashPcMeta at hMeta
        dsimp only at hMeta
        rw [show BitVec.ofNat 32 c.pc.toNat = c.pc from BitVec.eq_of_toNat_eq (by simp),
          hdecImg] at hMeta
        simp only [Bool.and_eq_true, Bool.or_eq_true, hFetchMem.2, Bool.false_eq_true,
          false_or] at hMeta
        exact hMeta.1.1.1.2
      have hpcAl : c.pc &&& ~~~1#32 = c.pc := by
        have := hrel.pcEven
        wnf_omega
      have hdecAt : bioDecode (bioFetchHalf 3 sh c.pc) (bioFetchWord32 3 sh c.pc) = some d := by
        rwa [hpcAl] at hdecPc
      have hpureS := isPureRv32eBioInstr_implies_scratch hPureD
      have hbio : match bioDecode (bioFetchHalf 3 sh c.pc) (bioFetchWord32 3 sh c.pc) with
          | some d' => isPureRv32eScratchBioInstr d' = true
          | none => False := by
        rw [hdecAt]
        exact hpureS
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel hin hstep1 hbio
      rcases hst : stepCore 3 c sh {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim
      rw [hst] at hsim
      rcases hsim with ⟨rfl, _, _, _, _, hflt, _, _, hoff, ks1, _, hrel1, hmid1'⟩
      have hirr : ∀ env, stepCore 3 c sh env = (c1, sh1, .stepped) := fun env => by
        rw [← hst]
        exact stepCore_env_irrelevant_of_pureRv32eScratch 3 c sh env {}
          hrel.notTrapped hrel.noPending hdecPc hpureS
      have him1 : GhashCore3ImemLoaded sh1.imems := by
        intro idx hidx
        have hlt : idx < 177 := by
          change idx < ghashImemWords.length at hidx
          rw [ghashImemWords_length] at hidx
          exact hidx
        have hpres := hoff.2.1 (BitVec.ofNat 10 idx) fun k hk hm => by
          have hnat : ((0#20 ++ BitVec.ofNat 10 idx ++ 0#2) + BitVec.ofNat 32 k).toNat =
              4 * idx + k := by wnf_omega
          have hd := hrel.codeDisj _ hm
          rw [himg, ghashImg_size] at hd
          have : 0 ≤ ((0#20 ++ BitVec.ofNat 10 idx ++ 0#2) + BitVec.ofNat 32 k).toNat ∧
              ((0#20 ++ BitVec.ofNat 10 idx ++ 0#2) + BitVec.ofNat 32 k).toNat < 708 :=
            ⟨by omega, by omega⟩
          exact hd this
        exact hpres.trans (him idx hidx)
      obtain ⟨hTailHead, hIh⟩ :=
        ih ⟨ks1, tr ++ Δ⟩ hmid1' himg (by simpa [hLsplit, List.append_assoc] using hpref)
          him1 hrel1 hTailPure
      have hTailExtHead :
          extBusLeak Ltail = [] ∨ ∃ pc sz t, extBusLeak Ltail = .fetch pc sz :: t := by
        rcases hTailHead with rfl | ⟨pc, sz, t, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨pc, sz, extBusLeak t, rfl⟩
      refine ⟨Or.inr ⟨c.pc, sz', _, by
          rw [hLsplit, hΔeq]
          rfl⟩, fun clks hcl => ?_⟩
      rw [hLsplit, fetchPcsOfLeak_append, hΔpc] at hcl
      cases clks with
      | nil => simp at hcl
      | cons clk rest =>
        have hIh' := hIh rest (by simpa using hcl)
        rw [hflt] at hIh'
        rw [hLsplit, extBusLeak_append, bdmaObsOfExtLeak_append_of_fetch _ _ _ hTailExtHead,
          ← hIh']
        simp only [bioBdmaObsList, hirr]
        have hStepObs :
            [{ pc := c.pc,
               memAddr? := (bioStepMemAddr? 3 c sh { quantum := false, clkCount := clk }).bind
                 (bdmaBusAddr? sh.filter),
               status := .stepped }] = bdmaObsOfExtLeak sh.filter (extBusLeak Δ) := by
          have hwf : bioWellFormedInstr d = true := isPureRv32eBioInstr_implies_wellFormed hPureD
          have hConf := ghash_confined_of_validPc hrel.notTrapped hrel.noPending him hFetchMem.1
          unfold DmaCore3ConfinedAt at hConf
          simp only [hrel.notTrapped, Bool.false_eq_true, ↓reduceIte,
            hrel.noPending, hdecPc] at hConf
          have hrb : checkReadBlock c sh { quantum := false, clkCount := clk } d = none := by
            unfold checkReadBlock
            rw [bioQuantaRd_false_of_wf' hwf, hConf.1, hConf.2.1]
            rfl
          have hpcNat : ks.pc.toUInt64.toNat = c.pc.toNat := by
            rw [hrel.pcEq]
            wnf_omega
          have hinsEq : d.instr = ins' ∧ d.size = sz' :=
            fetchDecode_eq_bioDecode_ghash (himg ▸ hin) hpcNat (himg ▸ hfd') hdecImg
          have hpcSw : (Int64.ofBitVec (c.pc.zeroExtend 64)).toBitVec.setWidth 32 = c.pc := by
            wnf_omega
          have hpEq :
              (⟨Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64),
                Int64.ofBitVec
                  ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ :
                Std.Rco Int64) =
              ⟨ks.pc, Int64.ofBitVec
                (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz').zeroExtend 64)⟩ := by
            have hszEv : d.size = 2 ∨ d.size = 4 := (bioDecode_spec hdecAt).2.2.1
            have hlo :
                ((c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32) = c.pc + BitVec.ofNat 32 d.size := by
              have := hrel.pcEven
              rcases hszEv with h | h <;> (
                rw [h]
                wnf_omega)
            rw [hpcAl, hlo, hrel.pcEq, hpcSw, hinsEq.2]
          unfold bioStepMemAddr?
          simp only [hrel.notTrapped, Bool.false_eq_true, ↓reduceIte, hrel.noPending, hdecPc, hrb,
            hpEq, hinsEq.1]
          rw [hΔeq]
          have hSup : isBioSupportedOp ins'.op = true := by
            have h1 := (bioDecode_spec hdecAt).1
            rwa [hinsEq.1] at h1
          have hOpPure : opUsesOnlyRv32eRegs ins'.op = true := by
            have h2 := ((Bool.and_eq_true _ _).mp hPureD).2
            rwa [hinsEq.1] at h2
          let p' : Std.Rco Int64 :=
            ⟨ks.pc, Int64.ofBitVec
              (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz').zeroExtend 64)⟩
          have hMemCase : ∀ (me : MemExpr) (_hBaseLt : me.base.toNat < 16)
              (evFn : BitVec 32 → LeakEvent 32),
              (∀ a, bdmaObsOfExtLeak sh.filter [LeakEvent.fetch c.pc sz', evFn a] =
                [{ pc := c.pc, memAddr? := bdmaBusAddr? sh.filter a, status := .stepped }]) →
              letI : Kraken.Labels := ⟨fun _ => none⟩
              [{ pc := c.pc,
                 memAddr? := (some (me.eval (buildKrakenEvalRegs 3 c sh
                   { quantum := false, clkCount := clk } d) p')).bind (bdmaBusAddr? sh.filter),
                 status := .stepped }] =
              bdmaObsOfExtLeak sh.filter
                (LeakEvent.fetch c.pc sz' ::
                  if decide (4096 ≤ (me.eval ks.data.regs p').toNat) = true then
                    [evFn (me.eval ks.data.regs p')]
                  else []) := by
            intro me hBaseLt evFn hEvObs
            letI : Kraken.Labels := ⟨fun _ => none⟩
            have hevEq := memExpr_eval_eq_of_lt16 (env := { quantum := false, clkCount := clk })
              (d := d) (himg ▸ hrel) me p' hBaseLt
            rw [hevEq]
            by_cases hloc : 4096 ≤ (me.eval ks.data.regs p').toNat
            · simp only [hloc, decide_true, ↓reduceIte, hEvObs, Option.bind_some]
            · have hbn := bdmaBusAddr_none_of_local sh.filter (a := me.eval ks.data.regs p')
                (by omega)
              simp [hloc, bdmaObsOfExtLeak, hbn]
          cases hop : ins'.op <;>
            simp only [Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
              extBusLeak, List.filter_cons, List.filter_nil, ↓reduceIte]
          all_goals
            first
            | rfl
            | (rw [hop] at hSup
               simp [isBioSupportedOp] at hSup
               done)
            | (rename_i _ me
               have hBaseLt : me.base.toNat < 16 := by
                 rw [hop] at hOpPure
                 simp [opUsesOnlyRv32eRegs, opSrcRegs, opArchRd] at hOpPure
                 first | exact hOpPure.1.2 | exact hOpPure.2.1 | exact hOpPure.2 | exact hOpPure.1
               first
               | exact hMemCase me hBaseLt (LeakEvent.load · .W8) (fun _ => rfl)
               | exact hMemCase me hBaseLt (LeakEvent.load · .W16) (fun _ => rfl)
               | exact hMemCase me hBaseLt (LeakEvent.load · .W32) (fun _ => rfl)
               | exact hMemCase me hBaseLt (LeakEvent.store · .W8) (fun _ => rfl)
               | exact hMemCase me hBaseLt (LeakEvent.store · .W16) (fun _ => rfl)
               | exact hMemCase me hBaseLt (LeakEvent.store · .W32) (fun _ => rfl))
        simpa [List.cons_append] using congrArg (· ++ bioBdmaObsList 3 c1 sh1 rest) hStepObs
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hmid : midP ⟨ks, tr⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨ks, tr⟩ hmid himg hpref him hrel hPure

/-- 1-step `c.mv rd, x31` (`ADD rd, x0, x31`) BDMA observation:
`memAddr? = none, status = .stepped`. -/
theorem cmv_x31_bioBdmaObs {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {pc : Nat} {rd : Reg} (clk : BitVec 30)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hmemPc : pc ∈ ghashValidPcs) (hlt : pc + 2 < 706) (heven : pc % 2 = 0)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (him : GhashCore3ImemLoaded sh.imems)
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ks)
    (hdecOp : bioDecode (readU16LE ghashImg pc) (readU32LE ghashImg pc) =
      some ⟨⟨.ADD rd .x0 .x31⟩, 2, .x0, .x31, true, true, some rd⟩) :
    bioBdmaObsList 3 c sh [clk] =
      [{ pc := BitVec.ofNat 32 pc, memAddr? := none, status := .stepped }] := by
  have hEx := (bioCoreExec3_cmv_x31 clk hpc hmemPc hlt heven hrd0 hrd16 him hrel hdecOp).1
  have hRun := hEx.run_eq
  simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hRun
  have hpcNat : c.pc.toNat = pc := by
    rw [hpc]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨d, hdecPc, hdecImg, _⟩ := ghash_bioDecode_of_validPc him (hpcNat.symm ▸ hmemPc)
  rw [hpcNat] at hdecImg
  have hdEq : d = ⟨⟨.ADD rd .x0 .x31⟩, 2, .x0, .x31, true, true, some rd⟩ :=
    Option.some.inj (hdecImg.symm.trans hdecOp)
  subst hdEq
  have hMemNone : bioStepMemAddr? 3 c sh { quantum := false, clkCount := clk } = none := by
    unfold bioStepMemAddr?
    simp only [hrel.notTrapped, Bool.false_eq_true, ↓reduceIte, hrel.noPending, hdecPc]
    cases checkReadBlock c sh { quantum := false, clkCount := clk } _ <;> rfl
  rcases hst : stepCore 3 c sh { quantum := false, clkCount := clk } with ⟨c1, sh1, st⟩
  rw [hst] at hRun
  dsimp only [bioCoreSteps] at hRun
  have hc1Pc : c1.pc = BitVec.ofNat 32 (pc + 2) :=
    congrArg (fun p : BioCoreState × BioSharedState => p.1.pc) hRun
  have hStStepped : st = .stepped := by
    have hPcNe : (stepCore 3 c sh { quantum := false, clkCount := clk }).1.pc ≠ c.pc := by
      rw [hst]
      dsimp only
      rw [hc1Pc, hpc]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    have h2 : (stepCore 3 c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
      unfold stepCore at hPcNe ⊢
      simp only [hrel.notTrapped, Bool.false_eq_true, ↓reduceIte, hrel.noPending] at hPcNe ⊢
      split at hPcNe <;> try exact absurd rfl hPcNe
      split at hPcNe <;> try exact absurd rfl hPcNe
      split at hPcNe <;> try exact absurd rfl hPcNe
      split at hPcNe
      · split at hPcNe
        · rfl
        · split at hPcNe <;> exact absurd rfl hPcNe
      · rfl
    rw [hst] at h2
    exact h2
  subst hStStepped
  simp [bioBdmaObsList, hst, hMemNone, hpc]

theorem obs_poll_got_cmd_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32)
    (hnew : m.mbCmd ≠ m.sram ⟨11, by decide⟩) :
    let r1 := regs.set .x13 0x50000000#32
    let r2 := r1.set .x15 (m.sram ⟨11, by decide⟩)
    let r3 := r2.set .x14 m.mbCmd
    let m' := { m with sram := wordArrSet m.sram ⟨4, by decide⟩ m.mbCmd }
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x10⟩
      ⟨⟨r3, mkGhashMem m', csrs⟩, Int64.ofNat 0x26⟩ pollGotCmdLeak ∧
    GhashPureLeak pollGotCmdLeak := by
  let r1 := regs.set .x13 0x50000000#32
  let r2 := r1.set .x15 (m.sram ⟨11, by decide⟩)
  let r3 := r2.set .x14 m.mbCmd
  have i0 := ct_lui_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0x50000000#32)
    dec_0x10.1 (by decide)
  have i1 := ct_lw_sram_f (idx := ⟨11, by decide⟩) (regs := r1) (m := m) (csrs := csrs)
    hcfg hdma dec_0x14.1 (by simp [r1, hsp])
  have i2 := ct_lw_mbCmd_f (regs := r2) (m := m) (csrs := csrs)
    hcfg hdma dec_0x16.1 (by simp [r2, r1])
  have hne : (r3.get .x14 != r3.get .x15) = true := by
    simp only [r3, r2, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, bne_iff_ne]
    exact hnew
  have i3 := ct_branch (d := ⟨r3, mkGhashMem m, csrs⟩) (pc := 0x18) (sz := 4) (tgt := 0x24)
    (taken := true) (by decide) (by decide) (by decide) dec_0x18.1
    (Or.inr (Or.inl ⟨.x14, .x15, 12, rfl, hne, by decide⟩))
  have i4 := ct_sw_sram_f (idx := ⟨4, by decide⟩) (regs := r3) (m := m) (csrs := csrs)
    hcfg hdma dec_0x24.1 (by simp [r3, r2, r1, hsp])
  rw [show r3.get .x14 = m.mbCmd by simp [r3]] at i4
  refine ⟨i0.trans (i1.trans (i2.trans (i3.trans i4))), ?_⟩
  intro e he
  simp only [pollGotCmdLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> try first | exact True.intro | exact Nat.le_of_ble_eq_true rfl
  · exact ⟨dec_0x10.2, by decide⟩
  · exact ⟨dec_0x14.2, by decide⟩
  · exact ⟨dec_0x16.2, by decide⟩
  · exact ⟨dec_0x18.2, by decide⟩
  · exact ⟨dec_0x24.2, by decide⟩

theorem obs_commit_ack_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {oldAck : BitVec 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hack : m.mbAck? = some oldAck)
    (ha3 : regs.get .x13 = 0x50000000#32) :
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x7c⟩
        ⟨⟨regs', mkGhashMem { m with mbAck? := some (regs.get .x15) }, csrs⟩,
          Int64.ofNat 0x10⟩ commitAckLoopLeak ∧
      GhashPureLeak commitAckLoopLeak := by
  have i0 := ct_sw_mbAck_f (regs := regs) (m := m) (csrs := csrs) hcfg hdma hack
    dec_0x7c.1 (by simp [ha3])
  have i1 := ct_jal (d := ⟨regs, mkGhashMem { m with mbAck? := some (regs.get .x15) }, csrs⟩)
    (pc := 0x7e) (sz := 2) (tgt := 0x10) (by decide) (by decide) (by decide) dec_0x7e.1 (by decide)
  refine ⟨regs.set .x0 0x80#32, by simpa [commitAckLoopLeak] using i0.trans i1, ?_⟩
  intro e he
  simp only [commitAckLoopLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    dsimp only <;> try first | exact True.intro | exact Nat.le_of_ble_eq_true rfl
  · exact ⟨dec_0x7c.2, by decide⟩
  · exact ⟨dec_0x7e.2, by decide⟩

theorem obs_dispatch_set_key_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hop : m.mbBody ⟨0, by decide⟩ = 1#32) :
    let s1 := wordArrSet m.sram ⟨2, by decide⟩ (regs.get .x12)
    let s2 := wordArrSet s1 ⟨3, by decide⟩ 0#32
    let s3 := wordArrSet s2 ⟨0, by decide⟩ 0#32
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x28⟩
        ⟨⟨regs', mkGhashMem { m with sram := s3 }, csrs⟩, Int64.ofNat 0x82⟩
        dispatchSetKeyLeak ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak dispatchSetKeyLeak := by
  let m1 := { m with sram := wordArrSet m.sram ⟨2, by decide⟩ (regs.get .x12) }
  let m2 := { m1 with sram := wordArrSet m1.sram ⟨3, by decide⟩ 0#32 }
  let r1 := regs.set .x11 1#32
  let r2 := r1.set .x11 0#32
  have i0 := ct_sw_sram_f (idx := ⟨2, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0x28.1 (by simp [hsp])
  have i1 := ct_sw_sram_f (idx := ⟨3, by decide⟩) (regs := regs) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x2a.1 (by simp [hsp])
  have i2 := ct_lw_mbBody_f (idx := ⟨0, by decide⟩) (regs := regs) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x2c.1 (by simp [ha3])
  rw [show m2.mbBody ⟨0, by decide⟩ = 1#32 from hop] at i2
  have i3 := ct_branch (d := ⟨r1, mkGhashMem m2, csrs⟩) (pc := 0x2e) (sz := 2) (tgt := 0x58)
    (taken := false) (by decide) (by decide) (by decide) dec_0x2e.1
    (Or.inl ⟨.x11, .x0, 42, rfl, by simp [r1], by decide⟩)
  have i4 := ct_addi_v (d := ⟨r1, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0x30.1 (by simp [r1])
  have i5 := ct_branch (d := ⟨r2, mkGhashMem m2, csrs⟩) (pc := 0x32) (sz := 2) (tgt := 0x80)
    (taken := true) (by decide) (by decide) (by decide) dec_0x32.1
    (Or.inl ⟨.x11, .x0, 78, rfl, by simp [r2], by decide⟩)
  have i6 := ct_sw_sram_f (idx := ⟨0, by decide⟩) (regs := r2) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x80.1 (by simp [r2, r1, hsp])
  have hall := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans i6)))))
  refine ⟨r2, by simpa [dispatchSetKeyLeak, m2, m1] using hall,
    by simp [r2, r1, hsp], by simp [r2, r1, ha3], ?_⟩
  intro e he
  simp only [dispatchSetKeyLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> try first | exact True.intro | exact Nat.le_of_ble_eq_true rfl
  · exact ⟨dec_0x28.2, by decide⟩
  · exact ⟨dec_0x2a.2, by decide⟩
  · exact ⟨dec_0x2c.2, by decide⟩
  · exact ⟨dec_0x2e.2, by decide⟩
  · exact ⟨dec_0x30.2, by decide⟩
  · exact ⟨dec_0x32.2, by decide⟩
  · exact ⟨dec_0x80.2, by decide⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

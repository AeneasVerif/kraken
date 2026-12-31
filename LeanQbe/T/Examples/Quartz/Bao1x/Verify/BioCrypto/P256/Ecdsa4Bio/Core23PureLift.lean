/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23Base
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Reachable-PC Pure RV32IMC → `CoreIoExec` Lifter (`Ecdsa4Bio.Core23PureLift`)

Lifts any `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)` proof directly
into `SeqCore.CoreIoExec` using ONLY pureness (`BioFetchPureAt`) at the **actually fetched PCs**
in `fetchPcsOfLeak L`, completely immune to unreachable mid-instruction halfwords and compatible
with BIO IO instructions elsewhere in `img` (e.g., `fe_mul`, `c2_push*`, `fg_worker`, `main`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

private theorem bioReadHalf_eq_bytes_even' (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf cid shared a =
      bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a := by
  have hw : bioReadWord32 cid shared (a + 1#32) = bioReadWord32 cid shared a := by
    unfold bioReadWord32 routeAddr
    rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have hmod0 : a.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven
    omega
  have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have ha := a.isLt
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [hbit1]
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [hbit1]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte
  rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]
     wnf_omega)

private theorem bioFetch_eq_readU_of_rel' {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc) :
    baseAddr.toNat ≤ core.pc.toNat ∧
    (core.pc.toNat - baseAddr.toNat + 2 ≤ img.size →
      bioFetchHalf cid shared core.pc = readU16LE img (core.pc.toNat - baseAddr.toNat)) ∧
    (core.pc.toNat - baseAddr.toNat + 4 ≤ img.size →
      bioFetchWord32 cid shared core.pc = readU32LE img (core.pc.toNat - baseAddr.toNat)) := by
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]
    exact int64_toUInt64_toNat_zeroExtend' core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by
    have := hin.2.1
    omega
  have hbyte : ∀ k : Nat, core.pc.toNat - baseAddr.toNat + k < img.size →
      bioReadByte cid shared (core.pc + BitVec.ofNat 32 k) =
        (byteAt img (core.pc.toNat - baseAddr.toNat + k)).toBitVec := fun k hk => by
    have heq : baseAddr + BitVec.ofNat 32 (core.pc.toNat - baseAddr.toNat + k) =
        core.pc + BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      have hfit := hrel.codeEq.1
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : core.pc.toNat - baseAddr.toNat + k < 2 ^ 32 := by omega
      have h2 : k < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
        show baseAddr.toNat + (core.pc.toNat - baseAddr.toNat + k) = core.pc.toNat + k by omega]
    rw [← heq]
    exact hrel.codeEq.2.2 _ hk
  have hev2 : (core.pc + 2#32).getLsbD 0 = false := by
    have := hrel.pcEven
    wnf_bv
  refine ⟨hle, fun h2 => ?_, fun h4 => ?_⟩
  · unfold bioFetchHalf readU16LE
    have h0 := hbyte 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [bioReadHalf_eq_bytes_even' cid shared core.pc hrel.pcEven, h0,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, hbyte 1 (by omega)]
    rfl
  · unfold bioFetchWord32 readU32LE
    have h0 := hbyte 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [bioReadHalf_eq_bytes_even' cid shared core.pc hrel.pcEven,
      bioReadHalf_eq_bytes_even' cid shared (core.pc + 2#32) hev2, h0,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, hbyte 1 (by omega),
      show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl, hbyte 2 (by omega),
      show core.pc + BitVec.ofNat 32 2 + 1#32 = core.pc + BitVec.ofNat 32 3 by wnf_bv,
      hbyte 3 (by omega)]
    wnf_bv

private theorem bioFetchPureAt_to_bioDecode {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hpure : BioFetchPureAt img baseAddr core.pc) :
    match bioDecode (bioFetchHalf cid shared core.pc) (bioFetchWord32 cid shared core.pc) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none => False := by
  rcases hpure with ⟨_, hin, h2, hdec⟩
  obtain ⟨_, hloFn, hw32Fn⟩ := bioFetch_eq_readU_of_rel' hrel (hrel.pcEq ▸ hin)
  dsimp only at hdec
  rw [hloFn h2]
  by_cases h32 :
      ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32] at hdec
    rw [hw32Fn hdec.1]
    exact hdec.2
  · rw [ite_eq_right h32] at hdec
    rwa [show bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
          (bioFetchWord32 cid shared core.pc) =
        bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
          (0#16 ++ readU16LE img (core.pc.toNat - baseAddr.toNat)) by
      unfold bioDecode
      simp [Bool.eq_false_iff.mpr h32]]

private theorem bioWriteMasked_gpio (cid : CoreId) (s : BioSharedState) (g : GpioState)
    (a wdata : BitVec 32) (wstrb : BitVec 4) :
    bioWriteMasked cid { s with gpio := g } a wdata wstrb =
      { bioWriteMasked cid s a wdata wstrb with gpio := g } := by
  unfold bioWriteMasked
  cases routeAddr s.filter a <;> rfl

private theorem bioCoreGpioIrrel_of_pure {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true) :
    BioCoreGpioIrrel cid c sh := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hop := ((Bool.and_eq_true _ _).mp hpure).2
  unfold opUsesOnlyRv32eScratchRegs at hop
  simp only [Bool.and_eq_true] at hop
  intro env g
  rw [stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf]
  have hReadEq : ∀ r : Reg, isRv32eScratchReg r = true →
      readBioReg cid c { sh with gpio := g } env r = readBioReg cid c sh env r := fun r hr => by
    cases r <;> first | exact absurd hr (by decide) | rfl
  have hEvalEq : archEvalRegs cid c { sh with gpio := g } env d.instr.op =
      archEvalRegs cid c sh env d.instr.op := by
    unfold archEvalRegs
    cases hsrc : opSrcRegs d.instr.op with
    | mk s1 s2 =>
      rw [hsrc] at hop
      dsimp only at hop ⊢
      cases s1 <;> cases s2 <;> simp_all
  have hEffEq : ∀ (s : BioSharedState) (eff : Kraken.RISCV.Effects 32),
      evalBioEffects cid { s with gpio := g } eff =
        (evalBioEffects cid s eff).map fun p => (p.1, { p.2 with gpio := g }) := fun s eff => by
    induction eff generalizing s with
    | done _ => rfl
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact ih () s
    | nonmem_load _ _ _ _ ih =>
      simp only [evalBioEffects]
      split <;> try split
      all_goals exact ih _ _ s
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals
        rw [bioWriteMasked_gpio]
        exact ih _ _
    | _ => rfl
  have hDpEq : ∀ (s : BioSharedState),
      execBioDatapathOp cid { s with gpio := g }
          (archEvalRegs cid c sh env d.instr.op) (c.pc &&& ~~~1#32)
          d.instr.op d.size (opArchRd d.instr.op) =
        (execBioDatapathOp cid s
          (archEvalRegs cid c sh env d.instr.op) (c.pc &&& ~~~1#32)
          d.instr.op d.size (opArchRd d.instr.op)).map
          fun p => (p.1, p.2.1, { p.2.2 with gpio := g }) := fun s => by
    unfold execBioDatapathOp
    dsimp only
    rw [hEffEq s _]
    cases evalBioEffects cid s _ with
    | some _ => rfl
    | none =>
      cases d.instr.op <;>
        simp [execMisalignedFallback, bioWriteHalf, bioWriteWord32, bioWriteMasked_gpio,
          bioReadHalf, bioReadWord32]
  have hDwEq : ∀ c' s' rd w, isRv32eScratchReg rd = true →
      applyDeviceWrite c' { s' with gpio := g } rd w =
        let p := applyDeviceWrite c' s' rd w
        (p.1, { p.2 with gpio := g }) := fun _ _ rd _ hrd => by
    cases rd <;> first | exact absurd hrd (by decide) | rfl
  unfold stepCoreCleanOp
  rw [hEvalEq, show checkArchReadBlock c { sh with gpio := g } d.instr.op =
      checkArchReadBlock c sh d.instr.op from rfl,
    show popMaskedFifos { sh with gpio := g } (archFifoRdMask d.instr.op) =
      { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g } from rfl]
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hDpEq (popMaskedFifos sh (archFifoRdMask d.instr.op))]
    cases execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs cid c sh env d.instr.op) (c.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      dsimp only [Option.map]
      cases hrd : opArchRd d.instr.op with
      | none => rfl
      | some rd =>
        rw [hrd] at hop
        cases wbVal? with
        | none => rfl
        | some w =>
          dsimp only
          rw [show checkWriteBlock { shM with gpio := g } env rd = checkWriteBlock shM env rd by
            cases rd <;> rfl]
          cases checkWriteBlock shM env rd with
          | none =>
            dsimp only
            rw [hDwEq _ shM rd w hop.1.1]
          | some _ =>
            dsimp only
            split <;> rfl

private theorem bioWriteMasked_extMem_of_local' (cid : CoreId) (s : BioSharedState)
    (a wdata : BitVec 32) (wstrb : BitVec 4) (h : a.toNat < 0x1000) :
    (bioWriteMasked cid s a wdata wstrb).extMem = s.extMem := by
  unfold bioWriteMasked routeAddr
  dsimp only
  rw [show ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 by wnf_omega]
  rfl

private theorem mem_loadInt_some_mem' {m : Mem 32} {a : BitVec 32} {n : Nat} {v : Int}
    (hn : 0 < n) (h : Mem.loadInt m a n = some v) : a ∈ m := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, Option.map_eq_some_iff] at h
  rcases h with ⟨_, hbs, _⟩
  cases n with
  | zero => omega
  | succ _ =>
    rw [List.range_succ_eq_map, List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hbs
    cases h0 : m.get? (a + BitVec.ofNat 32 0) with
    | none =>
      rw [h0] at hbs
      cases hbs
    | some _ =>
      rw [BitVec.add_zero, Std.ExtHashMap.get?_eq_getElem?] at h0
      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h0]; rfl)

private noncomputable def effectsLocalStores' : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    effectsLocalStores' (ok ())
  | .nonmem_load _ _ _ ret => ∀ v m, effectsLocalStores' (ret v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ ret =>
    a.toNat < 0x1000 ∧ ∀ m, effectsLocalStores' (ret m)
  | _ => True

private theorem evalBioEffects_extMem_eq_of_local' (cid : CoreId) (s : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) (hloc : effectsLocalStores' eff)
    {st' : MachineState 32} {sh' : BioSharedState}
    (he : evalBioEffects cid s eff = some (st', sh')) :
    sh'.extMem = s.extMem := by
  induction eff generalizing s with
  | done _ =>
    cases he
    rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () s hloc he
  | nonmem_load _ _ _ _ ih => exact ih _ _ s (hloc _ _) he
  | nonmem_store _ _ _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
    split at he <;> try split at he
    all_goals
      exact (ih _ _ (hloc.2 _) he).trans (bioWriteMasked_extMem_of_local' _ _ _ _ _ hloc.1)
  | _ => cases he

private theorem stepCore_extMem_eq_of_localSram'
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hlocal : BioLocalSramDom ks.data.dmem)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hbio : match bioDecode (bioFetchHalf cid shared core.pc)
                            (bioFetchWord32 cid shared core.pc) with
            | some d => isPureRv32eScratchBioInstr d = true
            | none   => False) :
    (stepCore cid core shared env).2.1.extMem = shared.extMem := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := and_not_one_eq_self_of_even' hrel.pcEven
  cases hdec : bioDecode (bioFetchHalf cid shared core.pc)
      (bioFetchWord32 cid shared core.pc) with
  | none =>
    rw [hdec] at hbio
    exact hbio.elim
  | some d =>
    rw [hdec] at hbio
    have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hbio
    have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
    rw [stepCore_eq_clean_of_wellFormed cid core shared env
      hrel.notTrapped hrel.noPending (by rwa [hpcAl]) hwf]
    have ⟨hszMatch, hmatch⟩ : d.size = sz ∧ d.instr = ins := by
      have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
        rw [hrel.pcEq]
        exact int64_toUInt64_toNat_zeroExtend' core.pc
      obtain ⟨_, hloFn, hw32Fn⟩ := bioFetch_eq_readU_of_rel' hrel hin
      unfold fetchDecode at hfd
      simp only [hin, ↓reduceIte, hpcNat] at hfd
      split at hfd
      · split at hfd
        · rename_i _ h2
          have hdecMatch : ∀ (n : Nat) (dec : Option Instr) (mkD : Instr → DecodedBioInstr),
              (∀ i, (mkD i).size = n ∧ (mkD i).instr = i) →
              (match dec with | none => none | some i => some (n, i)) = some (sz, ins) →
              (match dec with
               | none => none
               | some i => if !isBioSupportedOp i.op then none else some (mkD i)) = some d →
              d.size = sz ∧ d.instr = ins := fun n dec mkD hmk hm1 hm2 => by
            cases dec with
            | none => cases hm1
            | some i =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hm1
              rcases hm1 with ⟨rfl, rfl⟩
              dsimp only at hm2
              cases hs0 : isBioSupportedOp i.op <;> rw [hs0] at hm2
              · cases hm2
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hm2
                subst hm2
                exact hmk i
          by_cases h32 :
              ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
          · rw [ite_eq_left h32] at hfd
            split at hfd
            · rename_i h4
              dsimp only [Config.rv32imc, Config.hasExt32] at hfd
              unfold bioDecode at hdec
              rw [hloFn h2, hw32Fn h4, ite_eq_left h32] at hdec
              exact hdecMatch 4 _ _ (fun _ => ⟨rfl, rfl⟩) hfd hdec
            · cases hfd
          · rw [ite_eq_right h32] at hfd
            dsimp only [Config.rv32imc] at hfd
            unfold bioDecode at hdec
            rw [hloFn h2, ite_eq_right h32] at hdec
            exact hdecMatch 2 _ _ (fun _ => ⟨rfl, rfl⟩) hfd hdec
        · cases hfd
      · cases hfd
    have hReadScratch : ∀ r : Reg, isRv32eScratchReg r = true →
        readBioReg cid core shared env r = ks.data.regs.get r := fun r hr => by
      by_cases h16 : r.toNat < 16
      · rw [show readBioReg cid core shared env r = core.regs.get r by
          cases r <;> first | rfl | exact absurd h16 (by decide)]
        exact (hrel.regsEq r h16).symm
      · cases r <;> first
          | exact hrel.x26Eq.symm
          | exact hrel.x27Eq.symm
          | exact absurd (by decide) h16
          | exact absurd hr (by decide)
    have hDeviceExt : ∀ c' sh' rd w, (applyDeviceWrite c' sh' rd w).2.extMem = sh'.extMem :=
      fun _ _ rd _ => by cases rd <;> rfl
    unfold stepCoreCleanOp
    cases checkArchReadBlock core shared d.instr.op with
    | some _ => rfl
    | none =>
      dsimp only
      have hM : ∀ nextPc wbVal? shM,
          execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
            (archEvalRegs cid core shared env d.instr.op) (core.pc &&& ~~~1#32)
            d.instr.op d.size (opArchRd d.instr.op) = some (nextPc, wbVal?, shM) →
          shM.extMem = shared.extMem := fun nextPc wbVal? shM hdp => by
        letI : Kraken.Labels := ⟨fun _ => none⟩
        have hPopEq : (popMaskedFifos shared (archFifoRdMask d.instr.op)).extMem = shared.extMem :=
          rfl
        have hopSc := ((Bool.and_eq_true _ _).mp hbio).2
        have hexec' : effectsReach ks' (execDecoded Config.rv32imc ks sz d.instr .done) :=
          hmatch ▸ hexec
        unfold execDecoded Instr.interp at hexec'
        have hNextPcEq :
            (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
              (ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz := by
          rw [hpcAl, hszMatch, hrel.pcEq, int64_setWidth32_zeroExtend']
          have hszEven : sz = 2 ∨ sz = 4 := by
            have := (bioDecode_spec hdec).2.2.1
            omega
          have hev : (core.pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
            have := hrel.pcEven
            rcases hszEven with rfl | rfl <;> wnf_bv
          exact and_not_one_eq_self_of_even' hev
        let nextPc32 := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
        have hStoreLocal : ∀ (rs2 : Reg) (dst : MemExpr),
            (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
            (dst.eval (archEvalRegs cid core shared env d.instr.op)
              ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
               Int64.ofBitVec (nextPc32.zeroExtend 64)⟩).toNat < 0x1000 := fun rs2 dst hstore => by
          have hbaseSc : isRv32eScratchReg dst.base = true := by
            rcases hstore with hop | hop | hop <;>
              (rw [hop] at hopSc
               unfold opUsesOnlyRv32eScratchRegs at hopSc
               simp only [opSrcRegs, Bool.and_eq_true] at hopSc
               exact hopSc.1.2)
          have hbaseEq : (archEvalRegs cid core shared env d.instr.op).get dst.base =
              ks.data.regs.get dst.base := by
            have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
              rcases hstore with hop | hop | hop <;> simp [hop, opSrcRegs]
            have hBaseAt : ∀ rf : RegFile 32,
                (dst.base.toNat < 16 → rf.get dst.base = ks.data.regs.get dst.base) →
                (if dst.base.toNat ≥ 16 then
                  rf.set dst.base (readBioReg cid core shared env dst.base)
                else rf).get dst.base = ks.data.regs.get dst.base := fun rf hlt => by
              by_cases h16 : dst.base.toNat ≥ 16
              · have hne0 : dst.base ≠ .x0 := fun h => by
                  rw [h] at h16
                  exact absurd h16 (by decide)
                rw [ite_eq_left h16, RegFile.get_set_same _ hne0, hReadScratch dst.base hbaseSc]
              · rw [ite_eq_right h16]
                exact hlt (by omega)
            have hCore : dst.base.toNat < 16 →
                core.regs.toRegFile.get dst.base = ks.data.regs.get dst.base := fun h => by
              rw [BioRegs.toRegFile_get_lt16 _ h, hrel.regsEq dst.base h]
            unfold archEvalRegs
            rw [hsrc]
            dsimp only
            by_cases heq : rs2 = dst.base
            · subst heq
              exact hBaseAt _ (fun h => by
                rw [ite_eq_right (Nat.not_le.mpr h)]
                exact hCore h)
            · by_cases h16_2 : rs2.toNat ≥ 16
              · rw [ite_eq_left h16_2, RegFile.get_set_of_ne _ heq]
                exact hBaseAt _ hCore
              · rw [ite_eq_right h16_2]
                exact hBaseAt _ hCore
          have hme : dst.eval (archEvalRegs cid core shared env d.instr.op)
              ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
               Int64.ofBitVec (nextPc32.zeroExtend 64)⟩ =
              dst.eval ks.data.regs
                ⟨ks.pc, Int64.ofBitVec
                  (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)⟩ := by
            unfold MemExpr.eval
            dsimp only [nextPc32]
            rw [hbaseEq, hNextPcEq, hpcAl, ← hrel.pcEq]
          rw [hme]
          rcases hstore with hop | hop | hop <;>
            (rw [hop] at hexec'
             unfold effectsReach Operation.interp MachineData.store at hexec'
             dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at hexec'
             split at hexec'
             · cases hexec'
             · unfold Kraken.require_access at hexec'
               dsimp only at hexec'
               split at hexec' <;>
                 (dsimp only [effectsReach] at hexec'
                  cases hld : Mem.loadInt ks.data.dmem _ _ with
                  | none =>
                    rw [hld] at hexec'
                    cases hexec'
                  | some _ => exact hlocal _ (mem_loadInt_some_mem' (by decide) hld)))
        have hReqLoc : ∀ {ctor a n k},
            (∀ sp c, effectsLocalStores' (c ()) → effectsLocalStores' (ctor sp c)) →
            effectsLocalStores' (k ()) →
            effectsLocalStores' (Kraken.require_access ctor a n k) := fun hc hk => by
          unfold Kraken.require_access
          dsimp only
          split
          · exact hc _ _ hk
          · exact hc _ _ (hc _ _ hk)
        unfold execBioDatapathOp at hdp
        dsimp only at hdp
        cases heff : evalBioEffects cid (popMaskedFifos shared (archFifoRdMask d.instr.op)) _ with
        | some res =>
          rcases res with ⟨st', sh'⟩
          rw [heff] at hdp
          cases hdp
          refine (evalBioEffects_extMem_eq_of_local' cid _ _ ?_ heff).trans hPopEq
          cases hop : d.instr.op with
          | SB rs2 dst | SH rs2 dst | SW rs2 dst =>
            have hL : (dst.eval (archEvalRegs cid core shared env d.instr.op)
                ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
                 Int64.ofBitVec (nextPc32.zeroExtend 64)⟩).toNat < 0x1000 :=
              hStoreLocal rs2 dst (by simp [hop])
            rw [hop] at hL
            unfold Operation.interp MachineData.store
            dsimp only [Config.bits, Xlen.bits]
            split
            · exact trivial
            · refine hReqLoc (fun _ _ h => h) ?_
              cases Mem.loadInt (∅ : Mem 32) _ _ with
              | some _ => exact trivial
              | none => exact ⟨hL, fun _ => trivial⟩
          | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
            unfold Operation.interp MachineData.load
            dsimp only [Config.bits, Xlen.bits]
            split
            · exact trivial
            · refine hReqLoc (fun _ _ h => h) ?_
              cases Mem.loadInt (∅ : Mem 32) _ _ with
              | some _ => exact trivial
              | none => exact fun _ _ => trivial
          | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
          | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
          | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
          | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
          | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
          | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
          | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
          | FENCE _ _ =>
            unfold Operation.interp
            dsimp only [Config.bits, Xlen.bits]
            repeat split
            all_goals exact trivial
          | _ =>
            rw [hop] at hsup
            cases hsup
        | none =>
          rw [heff] at hdp
          cases hop : d.instr.op with
          | SH rs2 dst | SW rs2 dst =>
            have hL := hStoreLocal rs2 dst (by simp [hop])
            rw [hop] at hL hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩
            exact (bioWriteMasked_extMem_of_local' _ _ _ _ _ hL).trans hPopEq
          | _ =>
            rw [hop] at hdp
            simp only [execMisalignedFallback] at hdp
            cases hdp <;> exact hPopEq
      cases hdp : execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
          (archEvalRegs cid core shared env d.instr.op) (core.pc &&& ~~~1#32)
          d.instr.op d.size (opArchRd d.instr.op) with
      | none => rfl
      | some res =>
        rcases res with ⟨nextPc, wbVal?, shM⟩
        have hMeq := hM nextPc wbVal? shM hdp
        cases opArchRd d.instr.op <;> cases wbVal? <;> try exact hMeq
        rename_i rd wdata
        dsimp only
        cases checkWriteBlock shM env rd with
        | none =>
          dsimp only
          rw [hDeviceExt, hMeq]
        | some _ =>
          dsimp only
          split <;> first | exact hMeq | rfl

/-- **Reachable-PC `Eventually (byteStepCT ...)` → `CoreIoExec` Lifter:**
Requires ONLY `BioFetchPureAt img baseAddr pc` on each PC in `fetchPcsOfLeak L`, completely
immune to unreachable mid-instruction halfwords and IO instructions elsewhere in `img`! -/
theorem coreIoExec_of_eventually_fetchPure
    {prof : CtProfile} {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ : LeakTrace 32} {P : MachineState 32 → LeakTrace 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hev : Eventually (byteStepCT Config.rv32imc prof img baseAddr)
      (fun st => ∃ L, st.leak = k₀ ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt img baseAddr pc) ∧ P st.ms L) ⟨ks₀, k₀⟩) :
    ∃ (L : LeakTrace 32) (core' : BioCoreState)
      (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
      P ks' L ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  suffices hgen : ∀ (st₀ : MachineStateCT 32)
      (hev : Eventually (byteStepCT Config.rv32imc prof img baseAddr)
        (fun st => ∃ L, st.leak = k₀ ++ L ∧
          (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt img baseAddr pc) ∧ P st.ms L) st₀)
      (pre : LeakTrace 32) (core₀ : BioCoreState) (shared₀ : BioSharedState),
      st₀.leak = k₀ ++ pre →
      BioKrakenRelScratch cid img baseAddr core₀ shared₀ st₀.ms →
      BioLocalSramDom st₀.ms.data.dmem →
      ∃ (L' : LeakTrace 32) (core' : BioCoreState)
        (shared' : BioSharedState) (ks' : MachineState 32),
        (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L').length →
          CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L')) ∧
        BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
        P ks' (pre ++ L') ∧
        (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ st₀.ms.data.dmem) ∧
        bioOffDmemPreserved cid st₀.ms.data.dmem shared₀ shared' by
    simpa using hgen ⟨ks₀, k₀⟩ hev [] core₀ shared₀ (by simp) hrel₀ hlocal₀
  intro st₀ hev
  induction hev with
  | done st hq =>
    intro pre core₀ shared₀ hlk hrel₀ _
    rcases hq with ⟨L, hLF, _, hP⟩
    have hEq : L = pre := List.append_cancel_left (hLF.symm.trans hlk)
    subst hEq
    exact ⟨[], core₀, shared₀, st.ms,
      (fun clks hlen => by
        cases clks with
        | nil => exact CoreIoExec.refl cid core₀ shared₀
        | cons _ _ => cases hlen),
      hrel₀, (by simpa using hP), (fun _ => Iff.rfl),
      ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | step st midP hstep hcont ih =>
    intro pre core₀ shared₀ hlk hrel₀ hlocal₀
    rcases st with ⟨ks₀, tr₀⟩
    dsimp only at hlk hrel₀ hlocal₀ ⊢
    have hstep1 : byteStep1 Config.rv32imc img baseAddr ks₀
        (fun ms' => midP ⟨ms', tr₀ ++ byteStepDelta Config.rv32imc prof img baseAddr ks₀⟩) :=
      (byteStepCT_iff_byteStep1_delta ..).mp hstep
    by_cases hin : pcInImage baseAddr img.size ks₀.pc
    · obtain ⟨_, hr1, hmid_w⟩ := byteStepRel_exists hstep1
      let Δ := byteStepDelta Config.rv32imc prof img baseAddr ks₀
      have hΔpc : fetchPcsOfLeak Δ = [core₀.pc] := by
        rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hrel₀.pcEq, int64_setWidth32_zeroExtend']
      have hPureHere : BioFetchPureAt img baseAddr core₀.pc := by
        have hwalk : ∀ (st₁ : MachineStateCT 32)
            (hEv : Eventually (byteStepCT Config.rv32imc prof img baseAddr)
              (fun st => ∃ L, st.leak = k₀ ++ L ∧
                (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt img baseAddr pc) ∧ P st.ms L) st₁)
            (Lpre : LeakTrace 32),
            st₁.leak = k₀ ++ Lpre →
            core₀.pc ∈ fetchPcsOfLeak Lpre →
            BioFetchPureAt img baseAddr core₀.pc := fun st₁ hEv => by
          induction hEv with
          | done _ hqF =>
            intro Lpre hlkF hmem
            rcases hqF with ⟨L, hLF, hpF, _⟩
            exact hpF _ ((List.append_cancel_left (hLF.symm.trans hlkF)) ▸ hmem)
          | step stM _ hstM _ ihM =>
            intro Lpre hlkM hmem
            obtain ⟨msN, _, hmidN⟩ :=
              byteStepRel_exists ((byteStepCT_iff_byteStep1_delta ..).mp hstM)
            exact ihM ⟨msN, stM.leak ++ byteStepDelta Config.rv32imc prof img baseAddr stM.ms⟩
              hmidN (Lpre ++ byteStepDelta Config.rv32imc prof img baseAddr stM.ms)
              (by rw [hlkM, List.append_assoc])
              (by rw [fetchPcsOfLeak_append]; exact List.mem_append_left _ hmem)
        exact hwalk _ (hcont _ hmid_w) (pre ++ Δ) (by rw [hlk, List.append_assoc])
          (by rw [fetchPcsOfLeak_append, hΔpc]; exact List.mem_append_right _ (by simp))
      have hbio := bioFetchPureAt_to_bioDecode hrel₀ hPureHere
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin hstep1 hbio
      have hext := stepCore_extMem_eq_of_localSram' (env := {}) hrel₀ hlocal₀ hin hstep1 hbio
      rcases hst : stepCore cid core₀ shared₀ {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim hext
      rw [hst] at hsim hext
      rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff,
        ks1, hdom1, hrel1, hmid1⟩
      have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := and_not_one_eq_self_of_even' hrel₀.pcEven
      have ⟨hirr, hnog⟩ : (∀ env, stepCore cid core₀ shared₀ env = (c1, sh1, .stepped)) ∧
          BioCoreGpioIrrel cid core₀ shared₀ := by
        cases hdec : bioDecode (bioFetchHalf cid shared₀ core₀.pc)
            (bioFetchWord32 cid shared₀ core₀.pc) with
        | none =>
          rw [hdec] at hbio
          exact hbio.elim
        | some d =>
          rw [hdec] at hbio
          refine ⟨fun env => ?_,
            bioCoreGpioIrrel_of_pure hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hbio⟩
          rw [← hst]
          exact stepCore_env_irrelevant_of_pureRv32eScratch cid core₀ shared₀ env {}
            hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hbio
      have hnoq : NoQuantumAccess cid core₀ shared₀ :=
        noQuantumAccess_of_stepCore_nonQuantum cid core₀ shared₀ 0#30
          (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
      obtain ⟨L', core', shared', ks', hExec, hrel', hP', hdom', hoff'⟩ :=
        ih ⟨ks1, tr₀ ++ Δ⟩ hmid1 (pre ++ Δ) c1 sh1 (by rw [hlk, List.append_assoc]) hrel1
          (fun a ha => hlocal₀ a ((hdom1 a).mp ha))
      refine ⟨Δ ++ L', core', shared', ks', fun clks hcl => ?_, hrel',
        by simpa [List.append_assoc] using hP',
        fun a => (hdom' a).trans (hdom1 a),
        ⟨fun a hna hf =>
            (hoff'.1 a (fun h => hna ((hdom1 a).mp h)) (hflt ▸ hf)).trans (hoff.1 a hna hf),
         fun w hw => (hoff'.2.1 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.1 w hw),
         fun w hw => (hoff'.2.2 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.2 w hw)⟩⟩
      rw [fetchPcsOfLeak_append, hΔpc] at hcl ⊢
      cases clks with
      | nil => simp at hcl
      | cons clk rest =>
        have h1 : CoreIoExec cid core₀ shared₀ [clk] c1 sh1 [] [core₀.pc] :=
          CoreIoExec.single (by rw [hirr]; exact ⟨rfl, rfl⟩) hrel₀.notTrapped hnoq hnog
            ⟨hfif, hevb, hfev, hext, hflt, hirq⟩ hgp him
        simpa using h1.trans (hExec rest (by simp at hcl; exact hcl))
    · have hΔnil : byteStepDelta Config.rv32imc prof img baseAddr ks₀ = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hmid : midP ⟨ks₀, tr₀⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨ks₀, tr₀⟩ hmid pre core₀ shared₀ hlk hrel₀ hlocal₀

/-- **Sub-Image Reachable-PC `Eventually` → `CoreIoExec` Lifter.** -/
theorem coreIoExec_of_eventually_subimage_fetchPure
    {cid : CoreId} {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ : LeakTrace 32} {P : MachineState 32 → LeakTrace 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st => ∃ L, st.leak = k₀ ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt subr subrBase pc) ∧ P st.ms L) ⟨ks₀, k₀⟩) :
    ∃ (L : LeakTrace 32) (core' : BioCoreState)
      (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
      P ks' L ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' :=
  coreIoExec_of_eventually_fetchPure hrel₀ hlocal₀
    (eventually_trans _ _ _ _ (eventually_byteStepCT_subimage hsub hev) fun _ ⟨L, hLk, hPure, hP⟩ =>
      .done _ ⟨L, hLk, fun pc hm => (hPure pc hm).of_subimage hsub, hP⟩)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

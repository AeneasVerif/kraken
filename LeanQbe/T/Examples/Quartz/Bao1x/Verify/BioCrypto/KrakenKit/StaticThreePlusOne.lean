/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOneCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness

/-!
# BaoWeb `3+1` Composer: Filter Isolation, Contention Freedom, Multi-Phase/Job, CT & `CoreFair`

High-level composition theorems built atop `StaticThreePlusOneCore` (with zero Kraken TCB types
in any exported theorem signature):

1. **BDMA `FilterConfig` Isolation & Hardware Contention-Freedom (`ERRATA.md` E9/E10/E11):**
   - `FilterProtectsWord`, `stepCore_filter_protects_extMem`, `threePlusOne_filter_isolation`.
   - `threePlusOne_hw_contention_free` (lifting `PriorityDemuxRaceFree` on `x28`/`x29` and
     `FifoSingleWriterReaderFree` across all 4 cores and all 4 FIFOs).
2. **Host Overlay Reload & Multi-Phase `012` × Multi-Job Persistent Core `3` Composition:**
   - `hostReload012Evs`, `hostReload012Evs_preserves_core3_and_loads_012`.
   - `PersistentCore3LoopSpec`, `persistentCore3_multiJob_sound`.
   - `MultiPhase012Spec`, `multiPhase012_overlay_sound`.
   - `threePlusOne_multiPhase_multiJob_compose`.
3. **Universal-Schedule `(pc, memAddr?, stepStatus)` CT & `CoreFair` Liveness Composition:**
   - `threePlusOne_bioObsTrace_eq`, `threePlusOne_corePcTrace_eq`,
     `threePlusOne_universal_ct_compose`.
   - `CoreFair`, `AllCoresFair`, `ClusterLivenessSpec012`, `ClusterLivenessSpec3`,
     `coreFair_leadsTo_of_kahn_progress`, `threePlusOne_coreFair_liveness_compose`,
     `threePlusOne_safely_compose`.
4. **Concrete Non-Vacuity Witness:**
   - Real RV32I 2-phase Core `0..2` overlay × 2-job persistent Core `3` FIFO 3 loop witness
     instantiating all composer specs and invoking every headline theorem without vacuity.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. BDMA `FilterConfig` Isolation & Hardware Contention-Freedom (`ERRATA.md` E9/E10/E11) -/

/-- External word index `widx : BitVec 30` (physical byte address `widx << 2`) is protected by
BDMA filter `cfg`: `disableFilterMem = false` (E11), `widx`'s 4 KiB page lies outside all four
whitelist ranges `r0..r3`, and `widx` is neither `periGutter` nor `memGutter`. -/
def FilterProtectsWord (cfg : FilterConfig) (widx : BitVec 30) : Prop :=
  cfg.disableFilterMem = false ∧
  let page := widx.extractLsb' 10 20
  filterRangeMatches cfg.r0 page = false ∧
  filterRangeMatches cfg.r1 page = false ∧
  filterRangeMatches cfg.r2 page = false ∧
  filterRangeMatches cfg.r3 page = false ∧
  widx ≠ cfg.periGutter.extractLsb' 2 30 ∧
  widx ≠ cfg.memGutter.extractLsb' 2 30

private theorem extractLsb'_12_20_eq (a : BitVec 32) :
    a.extractLsb' 12 20 = (a.extractLsb' 2 30).extractLsb' 10 20 := by
  ext i hi
  have h1 : 10 + i < 30 := by omega
  have h2 : 12 + i = 2 + (10 + i) := by omega
  simp [BitVec.getElem_extractLsb', h1, h2]

private theorem bioWriteMasked_filter_protects_extMem (cid : CoreId) (sh : BioSharedState)
    (addr w : BitVec 32) (strb : BitVec 4) (widx : BitVec 30)
    (hprot : FilterProtectsWord sh.filter widx) :
    (bioWriteMasked cid sh addr w strb).extMem.readWord widx = sh.extMem.readWord widx := by
  rcases hprot with ⟨hdis, hr0, hr1, hr2, hr3, hpg, hmg⟩
  have hneOfAllow : ∀ a : BitVec 32, filterAllows sh.filter a = true →
      a.extractLsb' 2 30 ≠ widx := by
    intro a ha heq
    have hpage : a.extractLsb' 12 20 = widx.extractLsb' 10 20 := by
      rw [extractLsb'_12_20_eq, heq]
    simp [filterAllows, hdis, hpage, hr0, hr1, hr2, hr3] at ha
  have hRouteNe : ∀ busAddr f,
      (routeAddr sh.filter addr = .bdmaPeri busAddr f ∨
       routeAddr sh.filter addr = .bdmaMem busAddr f) →
      busAddr.extractLsb' 2 30 ≠ widx := by
    intro busAddr f hrt
    unfold routeAddr at hrt
    dsimp only at hrt
    split at hrt
    · rcases hrt with h | h <;> cases h
    · split at hrt
      · split at hrt
        · rename_i _ _ ha
          rcases hrt with h | h <;> cases h
          exact hneOfAllow _ ha
        · rcases hrt with h | h <;> cases h
          exact hpg.symm
      · split at hrt
        · split at hrt
          · rename_i _ _ _ ha
            rcases hrt with h | h <;> cases h
            exact hneOfAllow _ ha
          · rcases hrt with h | h <;> cases h
            exact hmg.symm
        · rcases hrt with h | h <;> cases h
  unfold bioWriteMasked
  cases hrt : routeAddr sh.filter addr with
  | localRam _ | bdmaUnmapped => rfl
  | bdmaPeri busAddr f =>
    dsimp only
    unfold WordMem.writeMasked
    split
    · rfl
    · exact WordMem.readWord_writeWord_ne _ (hRouteNe busAddr f (Or.inl hrt)) _
  | bdmaMem busAddr f =>
    dsimp only
    unfold WordMem.writeMasked
    split
    · rfl
    · exact WordMem.readWord_writeWord_ne _ (hRouteNe busAddr f (Or.inr hrt)) _

/-- **Single-Step BDMA Filter Protection (`stepCore_filter_protects_extMem`):**
When `FilterProtectsWord sh.filter widx` holds, NO single core step on ANY core `cid` can modify
`sh.extMem.readWord widx`. -/
theorem stepCore_filter_protects_extMem (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (widx : BitVec 30)
    (hprot : FilterProtectsWord sh.filter widx) :
    (stepCore cid c sh env).2.1.extMem.readWord widx = sh.extMem.readWord widx := by
  have hWr : ∀ sh0 a w s, sh0.filter = sh.filter →
      (bioWriteMasked cid sh0 a w s).extMem.readWord widx = sh0.extMem.readWord widx ∧
      (bioWriteMasked cid sh0 a w s).filter = sh.filter := fun sh0 a w s hf =>
    ⟨bioWriteMasked_filter_protects_extMem cid sh0 a w s widx (hf ▸ hprot),
     by unfold bioWriteMasked; cases routeAddr sh0.filter a <;> exact hf⟩
  have hEff : ∀ eff sh0, sh0.filter = sh.filter →
      match evalBioEffects cid sh0 eff with
      | none => True
      | some (_, sh') =>
        sh'.extMem.readWord widx = sh0.extMem.readWord widx ∧ sh'.filter = sh.filter := by
    intro eff
    induction eff with
    | done _ =>
      intro _ hf
      exact ⟨rfl, hf⟩
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact fun sh0 hf => ih () sh0 hf
    | nonmem_load _ _ _ _ ih => exact fun sh0 hf => ih _ _ sh0 hf
    | nonmem_store dmem a bs ret ih =>
      intro sh0 hf
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      have hS : ∀ w s, match evalBioEffects cid (bioWriteMasked cid sh0 a w s) (ret dmem) with
          | none => True
          | some (_, sh') =>
            sh'.extMem.readWord widx = sh0.extMem.readWord widx ∧ sh'.filter = sh.filter :=
        fun w s => by
          obtain ⟨hw, hwf⟩ := hWr sh0 a w s hf
          have hRec := ih dmem (bioWriteMasked cid sh0 a w s) hwf
          cases h3 : evalBioEffects cid (bioWriteMasked cid sh0 a w s) (ret dmem) with
          | none => trivial
          | some p =>
            rw [h3] at hRec
            exact ⟨hRec.1.trans hw, hRec.2⟩
      by_cases h1 : (bs.length == 1) = true
      · simp only [h1, ↓reduceIte]
        exact hS _ _
      · by_cases h2 : (bs.length == 2) = true
        · simp only [h1, h2, ↓reduceIte]
          exact hS _ _
        · simp only [h1, h2]
          exact hS _ _
    | _ =>
      intro _ _
      trivial
  have hDw : ∀ c0 sh0 rd w, (applyDeviceWrite c0 sh0 rd w).2.extMem = sh0.extMem :=
    fun _ _ rd _ => by cases rd <;> rfl
  unfold stepCore
  cases ht : c.trapped with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpw : c.pendingWb with
    | some wb =>
      dsimp only
      cases checkWriteBlock sh env wb.rd with
      | none => rw [hDw]
      | some _ => rfl
    | none =>
      dsimp only
      cases bioDecode _ _ with
      | none => rfl
      | some d =>
        dsimp only
        cases checkReadBlock c sh env d with
        | some _ => rfl
        | none =>
          dsimp only
          have hDp : match execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
              (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
              | none => True
              | some (_, _, sh') => sh'.extMem.readWord widx = sh.extMem.readWord widx := by
            unfold execBioDatapath execBioDatapathOp
            dsimp only
            letI : Kraken.Labels := ⟨fun _ => none⟩
            generalize Kraken.RISCV.Operation.interp Kraken.RISCV.Config.rv32imc d.instr.op
              _ _ _ _ = eff
            have hE := hEff eff (popMaskedFifos sh (bioFifoRdMask d)) rfl
            cases h1 : evalBioEffects cid (popMaskedFifos sh (bioFifoRdMask d)) eff with
            | some p =>
              rw [h1] at hE
              exact hE.1
            | none =>
              dsimp only
              unfold execMisalignedFallback
              cases d.instr.op with
              | LH _ _ | LHU _ _ | LW _ _ => rfl
              | SH _ _ =>
                exact (hWr (popMaskedFifos sh (bioFifoRdMask d)) _ _ _ rfl).1
              | SW _ _ =>
                exact (hWr (popMaskedFifos sh (bioFifoRdMask d)) _ _ _ rfl).1
              | _ => trivial
          cases hdp : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
              (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
          | none => rfl
          | some res =>
            dsimp only
            rw [hdp] at hDp
            rcases res with ⟨_, wb?, shM⟩
            cases hrd : d.rd with
            | none => exact hDp
            | some rd =>
              cases wb? with
              | none => exact hDp
              | some wdata =>
                dsimp only
                cases checkWriteBlock shM env rd with
                | none =>
                  rw [hDw]
                  exact hDp
                | some _ =>
                  cases hasSideEffectOrVolatileRead d with
                  | false => rfl
                  | true => exact hDp

/-- Event does not directly overwrite protected `extMem` word `widx` or alter `FilterConfig`. -/
def EventPreservesProtectedExtWord (widx : BitVec 30) : BioEvent → Prop
  | .host (.writeExtWord a _) => a ≠ widx
  | .host (.configFilter _) => False
  | _ => True

/-- **Trace-Level BDMA Filter Isolation (`threePlusOne_filter_isolation`):**
Across ANY `BioEvent` trace `evs` whose host actions do not overwrite `widx` or reconfigure the
BDMA filter, `FilterProtectsWord` guarantees that no core (neither Cores `0..2` nor Core `3`)
can alter `extMem.readWord widx`, and `shared.filter` stays unchanged. -/
theorem threePlusOne_filter_isolation (sys0 : BioSystem) (evs : List BioEvent)
    (widx : BitVec 30) (hprot : FilterProtectsWord sys0.shared.filter widx)
    (hevs : ∀ ev ∈ evs, EventPreservesProtectedExtWord widx ev) :
    (runTrace sys0 evs).shared.extMem.readWord widx = sys0.shared.extMem.readWord widx ∧
    (runTrace sys0 evs).shared.filter = sys0.shared.filter := by
  induction evs generalizing sys0 with
  | nil => exact ⟨rfl, rfl⟩
  | cons ev rest ih =>
    have hEv := hevs ev (List.mem_cons_self ..)
    have hRest := fun e h => hevs e (List.mem_cons_of_mem _ h)
    have hStep : (stepSystem sys0 ev).1.shared.extMem.readWord widx =
          sys0.shared.extMem.readWord widx ∧
        (stepSystem sys0 ev).1.shared.filter = sys0.shared.filter := by
      cases ev with
      | coreStep cid clk =>
        cases hen : sys0.coreEnabled.get cid with
        | false => simp [stepSystem, hen]
        | true =>
          simp only [stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨stepCore_filter_protects_extMem cid _ _ _ widx hprot,
            (stepCore_preserves_fifoEvents_filter cid _ _ _).2⟩
      | host act =>
        cases act with
        | writeExtWord a d =>
          exact ⟨WordMem.readWord_writeWord_ne _ hEv d, rfl⟩
        | configFilter _ => exact hEv.elim
        | writeImem cid _ _ | loadImem cid _ _ =>
          cases he : sys0.coreEnabled.get cid <;> simp [stepSystem, applyHostAction, he]
        | _ => exact ⟨rfl, rfl⟩
      | quantumTick mask clks =>
        have hqt : ∀ cid (s : BioSystem), s.shared.filter = sys0.shared.filter →
            (releaseQuantumCore s mask clks cid).shared.extMem.readWord widx =
              s.shared.extMem.readWord widx ∧
            (releaseQuantumCore s mask clks cid).shared.filter = sys0.shared.filter :=
          fun cid s hf => by
            unfold releaseQuantumCore
            dsimp only
            split
            · exact ⟨rfl, hf⟩
            · split
              · exact ⟨rfl, hf⟩
              · split
                · exact ⟨stepCore_filter_protects_extMem cid _ _ _ widx (hf ▸ hprot),
                    (stepCore_preserves_fifoEvents_filter cid _ _ _).2.trans hf⟩
                · exact ⟨rfl, hf⟩
        unfold stepSystem
        dsimp only
        let s0 := { sys0 with shared :=
          { sys0.shared with gpio := updateGpioSnap sys0.shared.gpio mask } }
        obtain ⟨h0, hf0⟩ := hqt ⟨0, by decide⟩ s0 rfl
        obtain ⟨h1, hf1⟩ := hqt ⟨1, by decide⟩ _ hf0
        obtain ⟨h2, hf2⟩ := hqt ⟨2, by decide⟩ _ hf1
        obtain ⟨h3, hf3⟩ := hqt ⟨3, by decide⟩ _ hf2
        exact ⟨h3.trans (h2.trans (h1.trans h0)), hf3⟩
      | pinChange _ | dmaReqSet _ => exact ⟨rfl, rfl⟩
    obtain ⟨hw, hf⟩ := ih (stepSystem sys0 ev).1 (hStep.2 ▸ hprot) hRest
    exact ⟨hw.trans hStep.1, hf.trans hStep.2⟩

private theorem core3_not_writesEvSet {sys : BioSystem}
    (hc3 : Core3ConfinedAt (sys.cores.get 3) sys.shared) : ¬ CoreWritesEvSet 3 sys := by
  intro ⟨_, ht, hw⟩
  unfold Core3ConfinedAt at hc3
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc3
  cases hpw : (sys.cores.get 3).pendingWb with
  | some wb =>
    simp only [hpw] at hc3 hw
    exact hc3.2.2.2.2.2.2.2.2.1 hw
  | none =>
    simp only [hpw] at hc3 hw
    cases hdec : bioDecode (bioFetchHalf 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32))
        (bioFetchWord32 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32)) with
    | none => simp only [hdec] at hw
    | some d =>
      simp only [hdec] at hc3 hw
      exact (hc3.2.2.2 .x28 hw).2.2.2.2.2.2.2.2.1 rfl

private theorem core3_not_writesEvClr {sys : BioSystem}
    (hc3 : Core3ConfinedAt (sys.cores.get 3) sys.shared) : ¬ CoreWritesEvClr 3 sys := by
  intro ⟨_, ht, hw⟩
  unfold Core3ConfinedAt at hc3
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc3
  cases hpw : (sys.cores.get 3).pendingWb with
  | some wb =>
    simp only [hpw] at hc3 hw
    exact hc3.2.2.2.2.2.2.2.2.2 hw
  | none =>
    simp only [hpw] at hc3 hw
    cases hdec : bioDecode (bioFetchHalf 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32))
        (bioFetchWord32 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32)) with
    | none => simp only [hdec] at hw
    | some d =>
      simp only [hdec] at hc3 hw
      exact (hc3.2.2.2 .x29 hw).2.2.2.2.2.2.2.2.2 rfl

private theorem core012_not_writesFifo3 {cid : CoreId} {sys : BioSystem}
    (hc : Core012ConfinedAt cid (sys.cores.get cid) sys.shared) : ¬ CoreWritesFifo cid 3 sys := by
  intro ⟨_, ht, hw⟩
  unfold Core012ConfinedAt at hc
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
  have hBad : ∀ rd : Kraken.RISCV.Reg, rd ≠ .x19 → regToFifo? rd ≠ some 3 := fun rd h19 heq => by
    cases rd with
    | x19 => exact h19 rfl
    | x16 | x17 | x18 => simp [regToFifo?] at heq
    | _ => simp [regToFifo?] at heq
  cases hpw : (sys.cores.get cid).pendingWb with
  | some wb =>
    simp only [hpw] at hc hw
    exact hBad wb.rd hc.1 hw
  | none =>
    simp only [hpw] at hc hw
    cases hdec : bioDecode (bioFetchHalf cid sys.shared ((sys.cores.get cid).pc &&& ~~~1#32))
        (bioFetchWord32 cid sys.shared ((sys.cores.get cid).pc &&& ~~~1#32)) with
    | none => simp only [hdec] at hw
    | some d =>
      simp only [hdec] at hc hw
      cases hrd : d.rd with
      | none => simp only [hrd] at hw
      | some rd =>
        simp only [hrd] at hw
        exact hBad rd (hc.2.2.2.2.2.2.2.1 rd hrd).1 hw

private theorem core012_not_readsFifo3 {cid : CoreId} {sys : BioSystem}
    (hc : Core012ConfinedAt cid (sys.cores.get cid) sys.shared) : ¬ CoreReadsFifo cid 3 sys := by
  intro ⟨_, ht, hpw, hr⟩
  unfold Core012ConfinedAt at hc
  simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw] at hc
  cases hdec : bioDecode (bioFetchHalf cid sys.shared ((sys.cores.get cid).pc &&& ~~~1#32))
      (bioFetchWord32 cid sys.shared ((sys.cores.get cid).pc &&& ~~~1#32)) with
  | none => simp only [hdec] at hr
  | some d =>
    simp only [hdec] at hc hr
    have h3 : (bioFifoRdMask d).getLsbD 3 = false := hc.2.2.1
    change (bioFifoRdMask d).getLsbD 3 = true at hr
    rw [h3] at hr
    exact Bool.false_ne_true hr

private theorem core3_not_writesFifo012 {fid : FifoId} (hf : fid ≠ 3) {sys : BioSystem}
    (hc3 : Core3ConfinedAt (sys.cores.get 3) sys.shared) : ¬ CoreWritesFifo 3 fid sys := by
  intro ⟨_, ht, hw⟩
  unfold Core3ConfinedAt at hc3
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc3
  have hBad : ∀ rd : Kraken.RISCV.Reg,
      rd ≠ .x16 → rd ≠ .x17 → rd ≠ .x18 → regToFifo? rd ≠ some fid := fun rd h16 h17 h18 heq => by
    cases rd with
    | x16 => exact h16 rfl
    | x17 => exact h17 rfl
    | x18 => exact h18 rfl
    | x19 =>
      have : (3 : FifoId) = fid := by simpa [regToFifo?] using heq
      exact hf this.symm
    | _ => simp [regToFifo?] at heq
  cases hpw : (sys.cores.get 3).pendingWb with
  | some wb =>
    simp only [hpw] at hc3 hw
    exact hBad wb.rd hc3.1 hc3.2.1 hc3.2.2.1 hw
  | none =>
    simp only [hpw] at hc3 hw
    cases hdec : bioDecode (bioFetchHalf 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32))
        (bioFetchWord32 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32)) with
    | none => simp only [hdec] at hw
    | some d =>
      simp only [hdec] at hc3 hw
      cases hrd : d.rd with
      | none => simp only [hrd] at hw
      | some rd =>
        simp only [hrd] at hw
        have hok := hc3.2.2.2 rd hrd
        exact hBad rd hok.1 hok.2.1 hok.2.2.1 hw

private theorem core3_not_readsFifo012 {fid : FifoId} (hf : fid ≠ 3) {sys : BioSystem}
    (hc3 : Core3ConfinedAt (sys.cores.get 3) sys.shared) : ¬ CoreReadsFifo 3 fid sys := by
  intro ⟨_, ht, hpw, hr⟩
  unfold Core3ConfinedAt at hc3
  simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw] at hc3
  cases hdec : bioDecode (bioFetchHalf 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32))
      (bioFetchWord32 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32)) with
  | none => simp only [hdec] at hr
  | some d =>
    simp only [hdec] at hc3 hr
    have hlt : fid.val < 3 := by
      have h1 := fid.isLt
      have h2 : fid.val ≠ 3 := Fin.val_ne_of_ne hf
      omega
    have hg := congrArg (fun x => x.getLsbD fid.val) hc3.1
    have h7 : (0b0111#4 : BitVec 4).getLsbD fid.val = true := by
      match fid.val, hlt with | 0, _ | 1, _ | 2, _ => rfl
    have h0 : (bioFifoRdMask d).getLsbD fid.val = false := by
      have h7e : (7#4 : BitVec 4)[fid.val] = true := by
        simpa [BitVec.getLsbD_eq_getElem, fid.isLt] using h7
      have hge : (bioFifoRdMask d)[fid.val] = false := by
        simpa [BitVec.getLsbD_eq_getElem, fid.isLt, h7e] using hg
      simpa [BitVec.getLsbD_eq_getElem, fid.isLt] using hge
    change (bioFifoRdMask d).getLsbD fid.val = true at hr
    rw [h0] at hr
    exact Bool.false_ne_true hr

/-- **Global `3+1` Hardware Contention-Freedom (`threePlusOne_hw_contention_free`):**
Lifts Cluster `012`'s `PriorityDemuxRaceFree` (`x28`/`x29`) and FIFO `0..2` single-writer /
single-reader discipline to ALL 4 cores and ALL 4 FIFOs under `spec.Inv012 ∧ spec.Inv3`
(`ERRATA.md` E9/E10). -/
theorem threePlusOne_hw_contention_free {en3 : Bool} (spec : ThreePlusOneSpec en3)
    (hDemux012 : ∀ s, spec.Inv012 s →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂))
    (hFifo012 : ∀ s, spec.Inv012 s → ∀ f : FifoId, f ≠ 3 →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂)) :
    PriorityDemuxRaceFree (fun s => spec.Inv012 s ∧ spec.Inv3 s)
      CoreWritesEvSet CoreWritesEvClr ∧
    FifoSingleWriterReaderFree (fun s => spec.Inv012 s ∧ spec.Inv3 s) := by
  refine ⟨fun s ⟨h0, h3⟩ => ⟨fun c₁ c₂ hw1 hw2 => ?_, fun c₁ c₂ hw1 hw2 => ?_⟩,
    fun s ⟨h0, h3⟩ fid => ⟨fun c₁ c₂ hw1 hw2 => ?_, fun c₁ c₂ hr1 hr2 => ?_⟩⟩
  · by_cases h1 : c₁ = 3
    · subst h1
      exact absurd hw1 (core3_not_writesEvSet (spec.inv3_confined s h3).1)
    · by_cases h2 : c₂ = 3
      · subst h2
        exact absurd hw2 (core3_not_writesEvSet (spec.inv3_confined s h3).1)
      · exact (hDemux012 s h0).1 c₁ c₂ h1 h2 hw1 hw2
  · by_cases h1 : c₁ = 3
    · subst h1
      exact absurd hw1 (core3_not_writesEvClr (spec.inv3_confined s h3).1)
    · by_cases h2 : c₂ = 3
      · subst h2
        exact absurd hw2 (core3_not_writesEvClr (spec.inv3_confined s h3).1)
      · exact (hDemux012 s h0).2 c₁ c₂ h1 h2 hw1 hw2
  · by_cases hf3 : fid = 3
    · subst hf3
      by_cases h1 : c₁ = 3
      · by_cases h2 : c₂ = 3
        · exact h1.trans h2.symm
        · exact absurd hw2 (core012_not_writesFifo3 (spec.inv012_confined s h0 c₂ h2).1)
      · exact absurd hw1 (core012_not_writesFifo3 (spec.inv012_confined s h0 c₁ h1).1)
    · by_cases h1 : c₁ = 3
      · subst h1
        exact absurd hw1 (core3_not_writesFifo012 hf3 (spec.inv3_confined s h3).1)
      · by_cases h2 : c₂ = 3
        · subst h2
          exact absurd hw2 (core3_not_writesFifo012 hf3 (spec.inv3_confined s h3).1)
        · exact (hFifo012 s h0 fid hf3).1 c₁ c₂ h1 h2 hw1 hw2
  · by_cases hf3 : fid = 3
    · subst hf3
      by_cases h1 : c₁ = 3
      · by_cases h2 : c₂ = 3
        · exact h1.trans h2.symm
        · exact absurd hr2 (core012_not_readsFifo3 (spec.inv012_confined s h0 c₂ h2).1)
      · exact absurd hr1 (core012_not_readsFifo3 (spec.inv012_confined s h0 c₁ h1).1)
    · by_cases h1 : c₁ = 3
      · subst h1
        exact absurd hr1 (core3_not_readsFifo012 hf3 (spec.inv3_confined s h3).1)
      · by_cases h2 : c₂ = 3
        · subst h2
          exact absurd hr2 (core3_not_readsFifo012 hf3 (spec.inv3_confined s h3).1)
        · exact (hFifo012 s h0 fid hf3).2 c₁ c₂ h1 h2 hr1 hr2

/-! ## 2. Host Overlay Reload, Persistent Core `3` Loop Re-Entrancy, and Multi-Phase Composition -/

theorem runTrace_append (sys : BioSystem) (evs₁ evs₂ : List BioEvent) :
    runTrace sys (evs₁ ++ evs₂) = runTrace (runTrace sys evs₁) evs₂ := by
  induction evs₁ generalizing sys with
  | nil => rfl
  | cons ev rest ih => exact ih (stepSystem sys ev).1

/-- Host overlay reload sequence for Cluster `012` (halt & reset Cores `0..2` + FIFOs `0..2`
while preserving Core `3` enable bit `en3` and `restart[3] = 0`, load IMEMs `0..2`, and
re-enable Cores `0..2`). -/
def hostReload012Evs (en3 : Bool) (im0 im1 im2 : List (BitVec 32)) : List BioEvent :=
  [ .host (.setCoreCtrl (if en3 then 0b1000#4 else 0b0000#4) 0b0111#4),
    .host (.loadImem 0 0#10 im0),
    .host (.loadImem 1 0#10 im1),
    .host (.loadImem 2 0#10 im2),
    .host (.setCoreCtrl (if en3 then 0b1111#4 else 0b0111#4) 0b0000#4) ]

theorem hostReload012Evs_all_event012 (en3 : Bool) (im0 im1 im2 : List (BitVec 32)) :
    ∀ ev ∈ hostReload012Evs en3 im0 im1 im2, isEvent012 en3 ev = true := by
  intro ev hev
  simp only [hostReload012Evs, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl
  · cases en3 <;> decide
  · simp [isEvent012]
  · simp [isEvent012]
  · simp [isEvent012]
  · cases en3 <;> decide

/-- **Host Overlay Reload Preservation Theorem (`hostReload012Evs_preserves_core3_and_loads_012`):**
Executing `hostReload012Evs en3 im0 im1 im2` on any `sys` with `sys.coreEnabled.get 3 = en3`:
1. Preserves Cluster `3` (`StateEq3 sys sf`) bit-for-bit (Core 3 state, enable bit 3, IMEM 3,
   FIFO 3, `extMem`, `filter` untouched!),
2. Resets Cores `0..2` and FIFOs `0..2` and enables Cores `0..2`,
3. Loads `im0, im1, im2` into IMEMs `0, 1, 2`. -/
theorem hostReload012Evs_preserves_core3_and_loads_012 {en3 : Bool} (sys : BioSystem)
    (im0 im1 im2 : List (BitVec 32)) (hen3 : sys.coreEnabled.get 3 = en3) :
    let sf := runTrace sys (hostReload012Evs en3 im0 im1 im2)
    StateEq3 sys sf ∧
    (∀ c : CoreId, c ≠ 3 → sf.coreEnabled.get c = true ∧
      sf.cores.get c = (sys.cores.get c).reset ∧
      sf.shared.fifos.get c = (sys.shared.fifos.get c).clear) ∧
    sf.shared.imems.get 0 = (sys.shared.imems.get 0).loadWords 0#10 im0 ∧
    sf.shared.imems.get 1 = (sys.shared.imems.get 1).loadWords 0#10 im1 ∧
    sf.shared.imems.get 2 = (sys.shared.imems.get 2).loadWords 0#10 im2 ∧
    sf.shared.eventBits = sys.shared.eventBits ∧
    sf.shared.fifoEvents = sys.shared.fifoEvents := by
  cases en3
  · refine ⟨⟨rfl, hen3, rfl, rfl, rfl, rfl⟩, fun c hc => ?_, rfl, rfl, rfl, rfl, rfl⟩
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl⟩
    | 3, _ => exact absurd rfl hc
  · refine ⟨⟨rfl, hen3, rfl, rfl, rfl, rfl⟩, fun c hc => ?_, rfl, rfl, rfl, rfl, rfl⟩
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl⟩
    | 3, _ => exact absurd rfl hc

/-- Reusable persistent Core `3` service loop specification for `M` sequential jobs. -/
structure PersistentCore3LoopSpec (Model3 Job3 : Type) where
  Ready3    : Model3 → BioSystem → Prop
  stepModel : Model3 → Job3 → Model3
  jobEvs    : Job3 → List BioEvent
  ready_eq3 : ∀ m s₁ s₂, StateEq3 s₁ s₂ → Ready3 m s₁ → Ready3 m s₂
  job_all3  : ∀ j ev, ev ∈ jobEvs j → isEvent3 ev = true
  job_sound : ∀ m j s, Ready3 m s → Ready3 (stepModel m j) (runTrace s (jobEvs j))

/-- **Persistent Core `3` Multi-Job Loop Re-Entrancy (`persistentCore3_multiJob_sound`):**
Executing `M` sequential jobs `jobs : List Job3` from `Ready3 m0 s0` preserves loop re-entrancy
and advances the Core `3` abstract state to `jobs.foldl spec3.stepModel m0`. -/
theorem persistentCore3_multiJob_sound {Model3 Job3 : Type}
    (spec3 : PersistentCore3LoopSpec Model3 Job3) (m0 : Model3) (jobs : List Job3)
    (s0 : BioSystem) (h0 : spec3.Ready3 m0 s0) :
    spec3.Ready3 (jobs.foldl spec3.stepModel m0) (runTrace s0 (jobs.flatMap spec3.jobEvs)) ∧
    (∀ ev ∈ jobs.flatMap spec3.jobEvs, isEvent3 ev = true) := by
  induction jobs generalizing m0 s0 with
  | nil => exact ⟨h0, fun _ h => by simp at h⟩
  | cons j rest ih =>
    simp only [List.flatMap_cons, List.foldl_cons, runTrace_append]
    obtain ⟨hPost, hAll⟩ := ih (spec3.stepModel m0 j) (runTrace s0 (spec3.jobEvs j))
      (spec3.job_sound m0 j s0 h0)
    refine ⟨hPost, fun ev hev => ?_⟩
    rcases List.mem_append.mp hev with h1 | h2
    · exact spec3.job_all3 j ev h1
    · exact hAll ev h2

/-- Multi-phase dynamic overlay workload specification for Cluster `012` (`K` sequential phases
separated by `hostReload012Evs`). -/
structure MultiPhase012Spec (en3 : Bool) (Phase012 : Type) where
  PhaseReady   : Phase012 → BioSystem → Prop
  PhasePost    : Phase012 → BioSystem → Prop
  phaseImem    : Phase012 → Vec4 (List (BitVec 32))
  phaseWorkEvs : Phase012 → List BioEvent
  post_eq012   : ∀ p s₁ s₂, StateEq012 s₁ s₂ → PhasePost p s₁ → PhasePost p s₂
  work_all012  : ∀ p ev, ev ∈ phaseWorkEvs p → isEvent012 en3 ev = true
  reload_ready : ∀ p s, s.coreEnabled.get 3 = en3 →
    PhaseReady p (runTrace s (hostReload012Evs en3
      (phaseImem p).e0 (phaseImem p).e1 (phaseImem p).e2))
  work_sound   : ∀ p s, PhaseReady p s → PhasePost p (runTrace s (phaseWorkEvs p))

/-- Complete Cluster `012` event sequence for a single overlay phase (reload + execute). -/
noncomputable def MultiPhase012Spec.phaseEvs {en3 : Bool} {Phase012 : Type}
    (spec012 : MultiPhase012Spec en3 Phase012) (p : Phase012) : List BioEvent :=
  hostReload012Evs en3 (spec012.phaseImem p).e0 (spec012.phaseImem p).e1 (spec012.phaseImem p).e2 ++
    spec012.phaseWorkEvs p

private theorem runTrace_all_event012_preserves_en3 {en3 : Bool} (s : BioSystem)
    (evs : List BioEvent) (hen3 : s.coreEnabled.get 3 = en3)
    (hall : ∀ ev ∈ evs, isEvent012 en3 ev = true) :
    (runTrace s evs).coreEnabled.get 3 = en3 := by
  induction evs generalizing s with
  | nil => exact hen3
  | cons ev rest ih =>
    have hEv := hall ev (List.mem_cons_self ..)
    have hRest := fun e h => hall e (List.mem_cons_of_mem _ h)
    have hen' : (stepSystem s ev).1.coreEnabled.get 3 = en3 := by
      cases ev with
      | coreStep cid _ =>
        cases h : s.coreEnabled.get cid <;> simp [stepSystem, h, hen3]
      | host act =>
        cases act with
        | setCoreCtrl en rst =>
          simp only [isEvent012, Bool.and_eq_true, beq_iff_eq] at hEv
          simpa [stepSystem, applyHostAction, Vec4.get] using hEv.1
        | writeImem cid _ _ | loadImem cid _ _ =>
          cases h : s.coreEnabled.get cid <;> simp [stepSystem, applyHostAction, h, hen3]
        | _ => simpa [stepSystem, applyHostAction] using hen3
      | _ => simp [isEvent012] at hEv
    exact ih (stepSystem s ev).1 hen' hRest

/-- **Multi-Phase Cluster `012` Overlay Soundness (`multiPhase012_overlay_sound`):**
Running `K` sequential overlay phases (`prefixPhases ++ [pLast]`) from any `sys0` with
`sys0.coreEnabled.get 3 = en3` produces a post-state satisfying `spec012.PhasePost pLast`. -/
theorem multiPhase012_overlay_sound {en3 : Bool} {Phase012 : Type}
    (spec012 : MultiPhase012Spec en3 Phase012) (prefixPhases : List Phase012) (pLast : Phase012)
    (sys0 : BioSystem) (hen3 : sys0.coreEnabled.get 3 = en3) :
    spec012.PhasePost pLast
      (runTrace sys0 ((prefixPhases ++ [pLast]).flatMap spec012.phaseEvs)) ∧
    (∀ ev ∈ (prefixPhases ++ [pLast]).flatMap spec012.phaseEvs, isEvent012 en3 ev = true) := by
  have hPhaseAll : ∀ p ev, ev ∈ spec012.phaseEvs p → isEvent012 en3 ev = true := fun p ev h => by
    rcases List.mem_append.mp h with h1 | h2
    · exact hostReload012Evs_all_event012 en3 _ _ _ ev h1
    · exact spec012.work_all012 p ev h2
  have hPrefAll : ∀ ev ∈ prefixPhases.flatMap spec012.phaseEvs, isEvent012 en3 ev = true := by
    intro ev hev
    rcases List.mem_flatMap.mp hev with ⟨p, _, hp⟩
    exact hPhaseAll p ev hp
  have hAll : ∀ ev ∈ (prefixPhases ++ [pLast]).flatMap spec012.phaseEvs,
      isEvent012 en3 ev = true := by
    intro ev hev
    rcases List.mem_flatMap.mp hev with ⟨p, _, hp⟩
    exact hPhaseAll p ev hp
  refine ⟨?_, hAll⟩
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    runTrace_append]
  have hEnMid : (runTrace sys0 (prefixPhases.flatMap spec012.phaseEvs)).coreEnabled.get 3 = en3 :=
    runTrace_all_event012_preserves_en3 sys0 _ hen3 hPrefAll
  unfold MultiPhase012Spec.phaseEvs
  rw [runTrace_append]
  exact spec012.work_sound pLast _ (spec012.reload_ready pLast _ hEnMid)

/-- **Master `3+1` Multi-Phase × Multi-Job Composition
(`threePlusOne_multiPhase_multiJob_compose`):**
Under ANY interleaved `3+1` execution trace `evs` whose Cluster `012` projection runs `K`
sequential overlay phases (`prefixPhases ++ [pLast]`, separated by `hostReload012Evs`) and whose
Cluster `3` projection runs `M` sequential persistent Core `3` jobs (`jobs`), BOTH postconditions
hold simultaneously on `runTrace sys0 evs`! -/
theorem threePlusOne_multiPhase_multiJob_compose {en3 : Bool} {Phase012 Model3 Job3 : Type}
    (spec : ThreePlusOneSpec en3)
    (spec012 : MultiPhase012Spec en3 Phase012)
    (spec3 : PersistentCore3LoopSpec Model3 Job3)
    (sys0 : BioSystem) (evs : List BioEvent)
    (prefixPhases : List Phase012) (pLast : Phase012)
    (m0 : Model3) (jobs : List Job3)
    (hI012 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hR3 : spec3.Ready3 m0 sys0)
    (hen3 : sys0.coreEnabled.get 3 = en3)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEvent3Plus1 en3 ev)
    (hProj012 : project012 en3 evs = (prefixPhases ++ [pLast]).flatMap spec012.phaseEvs)
    (hProj3 : project3 evs = jobs.flatMap spec3.jobEvs) :
    let sf := runTrace sys0 evs
    spec012.PhasePost pLast sf ∧
    spec3.Ready3 (jobs.foldl spec3.stepModel m0) sf ∧
    spec.Inv012 sf ∧ spec.Inv3 sf ∧
    sf.coreEnabled.get 3 = en3 ∧
    FifoEventsDisjointFrom3 sf.shared.fifoEvents := by
  obtain ⟨hEq012, hEq3, hI012', hI3', hen3', hdisj'⟩ :=
    threePlusOne_trace_projection spec sys0 evs hI012 hI3 hen3 hdisj hevs
  have hPost012 := (multiPhase012_overlay_sound spec012 prefixPhases pLast sys0 hen3).1
  have hPost3 := (persistentCore3_multiJob_sound spec3 m0 jobs sys0 hR3).1
  rw [← hProj012] at hPost012
  rw [← hProj3] at hPost3
  exact ⟨spec012.post_eq012 pLast _ _ hEq012.symm hPost012,
    spec3.ready_eq3 _ _ _ hEq3.symm hPost3, hI012', hI3', hen3', hdisj'⟩

/-! ## 3. Universal-Schedule `(pc, memAddr?, stepStatus)` CT & `CoreFair` Liveness Composition -/

private theorem stepSystem_neutral_frame {en3 : Bool} (spec : ThreePlusOneSpec en3)
    {s : BioSystem} {ev : BioEvent} (hN : isEventNeutral ev = true)
    (hi0 : spec.Inv012 s) (hi3 : spec.Inv3 s) :
    StateEq012 s (stepSystem s ev).1 ∧ StateEq3 s (stepSystem s ev).1 := by
  have hView : BioCryptoViewEq s (stepSystem s ev).1 := by
    cases ev with
    | pinChange p => exact stepSystem_pinChange_viewEq s p
    | quantumTick m clks =>
      exact stepSystem_quantumTick_viewEq s m clks fun cid hen => by
        by_cases hc3 : cid = 3
        · subst hc3
          exact (spec.inv3_confined s hi3).2 hen
        · exact (spec.inv012_confined s hi0 cid hc3).2 hen
    | _ => simp [isEventNeutral] at hN
  exact ⟨stateEq012_of_viewEq hView, stateEq3_of_viewEq hView⟩

/-- **Exact Per-Core Observation Trace Projection (`threePlusOne_bioObsTrace_eq`):**
Under ANY interleaved `3+1` trace `evs`, every core's full `(pc, memAddr?, stepStatus)`
observation trace `bioObsTrace` equals its isolated cluster's projected observation trace! -/
theorem threePlusOne_bioObsTrace_eq {en3 : Bool} (spec : ThreePlusOneSpec en3)
    (sys0 : BioSystem) (evs : List BioEvent)
    (hI012 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = en3)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEvent3Plus1 en3 ev) :
    (∀ c : CoreId, c ≠ 3 → bioObsTrace c sys0 evs = bioObsTrace c sys0 (project012 en3 evs)) ∧
    bioObsTrace 3 sys0 evs = bioObsTrace 3 sys0 (project3 evs) := by
  suffices hGen : ∀ (es : List BioEvent) (s s012 s3 : BioSystem),
      (∀ ev ∈ es, IsEvent3Plus1 en3 ev) →
      StateEq012 s s012 → StateEq3 s s3 →
      spec.Inv012 s → spec.Inv3 s →
      s.coreEnabled.get 3 = en3 → FifoEventsDisjointFrom3 s.shared.fifoEvents →
      (∀ c : CoreId, c ≠ 3 → bioObsTrace c s es = bioObsTrace c s012 (project012 en3 es)) ∧
      bioObsTrace 3 s es = bioObsTrace 3 s3 (project3 es) from
    hGen evs sys0 sys0 sys0 hevs (.refl sys0) (.refl sys0) hI012 hI3 hen3 hdisj
  intro es
  induction es with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _
    exact ⟨fun _ _ => rfl, rfl⟩
  | cons ev rest ih =>
    intro s s012 s3 hes h012 h3 hi012 hi3 he hd
    have hEv := hes ev (List.mem_cons_self ..)
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    rcases hEv with h1 | h2 | hN
    · have hNot3 : isEvent3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h1, h⟩
      obtain ⟨hEq012', hFr3, he', hd', _, _, _⟩ :=
        stepSystem_event012_frame_congr h1 h012 he hd fun cid clk hEq => by
          have hc3 : cid ≠ 3 := by
            subst hEq
            simpa [isEvent012] using h1
          exact (spec.inv012_confined s hi012 cid hc3).1
      obtain ⟨ih012, ih3⟩ := ih (stepSystem s ev).1 (stepSystem s012 ev).1 s3 hRest hEq012'
        (hFr3.symm.trans h3) (spec.inv012_step s ev hi012 h1 he hd) (spec.inv3_eq s _ hFr3 hi3)
        he' hd'
      refine ⟨fun c hc => ?_, ?_⟩
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid ≠ 3 := by simpa [isEvent012] using h1
          simp only [bioObsTrace, project012, List.filter_cons, h1, ↓reduceIte]
          by_cases hcc : cid = c
          · subst hcc
            have hObs := (stepCore_012_confined hcid3 clk h012 hd
              (spec.inv012_confined s hi012 cid hcid3).1).2.1
            simp only [beq_self_eq_true, ↓reduceIte, hObs, ih012 cid hcid3]
            rfl
          · have hbf : (cid == c) = false := beq_eq_false_iff_ne.mpr hcc
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, ih012 c hc]
            rfl
        | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ =>
          simpa [bioObsTrace, project012, List.filter_cons, h1] using ih012 c hc
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid ≠ 3 := by simpa [isEvent012] using h1
          have hbf : (cid == 3) = false := beq_eq_false_iff_ne.mpr hcid3
          simpa [bioObsTrace, project3, List.filter_cons, hNot3, hbf] using ih3
        | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ =>
          simpa [bioObsTrace, project3, List.filter_cons, hNot3] using ih3
    · have hNot012 : isEvent012 en3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h, h2⟩
      obtain ⟨hEq3', hFr012, he', _, _, _⟩ :=
        stepSystem_event3_frame_congr h2 h3 fun _ _ => (spec.inv3_confined s hi3).1
      obtain ⟨ih012, ih3⟩ := ih (stepSystem s ev).1 s012 (stepSystem s3 ev).1 hRest
        (hFr012.symm.trans h012) hEq3' (spec.inv012_eq s _ hFr012 hi012)
        (spec.inv3_step s ev hi3 h2) (he'.trans he) (hFr012.2.2.2.2.2 ▸ hd)
      refine ⟨fun c hc => ?_, ?_⟩
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid = 3 := by simpa [isEvent3] using h2
          subst hcid3
          have hbf : ((3 : CoreId) == c) = false := beq_eq_false_iff_ne.mpr hc.symm
          simpa [bioObsTrace, project012, List.filter_cons, hNot012, hbf] using ih012 c hc
        | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ =>
          simpa [bioObsTrace, project012, List.filter_cons, hNot012] using ih012 c hc
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid = 3 := by simpa [isEvent3] using h2
          subst hcid3
          have hObs := (stepCore_3_confined clk h3 (spec.inv3_confined s hi3).1).2.1
          simp only [bioObsTrace, project3, List.filter_cons, h2, ↓reduceIte, beq_self_eq_true,
            hObs, ih3]
        | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ =>
          simpa [bioObsTrace, project3, List.filter_cons, h2] using ih3
    · have hNot012 : isEvent012 en3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent012]
      have hNot3 : isEvent3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent3]
      obtain ⟨hFr012, hFr3⟩ := stepSystem_neutral_frame spec hN hi012 hi3
      obtain ⟨ih012, ih3⟩ := ih (stepSystem s ev).1 s012 s3 hRest (hFr012.symm.trans h012)
        (hFr3.symm.trans h3) (spec.inv012_eq s _ hFr012 hi012) (spec.inv3_eq s _ hFr3 hi3)
        (hFr3.2.1.symm.trans he) (hFr012.2.2.2.2.2 ▸ hd)
      cases ev with
      | pinChange _ =>
        refine ⟨fun c hc => ?_, ?_⟩
        · simpa [bioObsTrace, project012, List.filter_cons, hNot012] using ih012 c hc
        · simpa [bioObsTrace, project3, List.filter_cons, hNot3] using ih3
      | quantumTick _ _ =>
        refine ⟨fun c hc => ?_, ?_⟩
        · simpa [bioObsTrace, project012, List.filter_cons, hNot012] using ih012 c hc
        · simpa [bioObsTrace, project3, List.filter_cons, hNot3] using ih3
      | _ => simp [isEventNeutral] at hN

/-- **Exact Per-Core `corePcTrace` Composition (`threePlusOne_corePcTrace_eq`):**
If two `3+1` states `sA, sB` yield identical `corePcTrace` on their isolated projected traces
`project012 en3 evs` (for Cores `0..2`) and `project3 evs` (for Core `3`), then they yield
identical `corePcTrace` on ALL 4 cores under the full interleaved trace `evs`. -/
theorem threePlusOne_corePcTrace_eq {en3 : Bool} (spec : ThreePlusOneSpec en3)
    (sA sB : BioSystem) (evs : List BioEvent)
    (hIA0 : spec.Inv012 sA) (hIA3 : spec.Inv3 sA)
    (hIB0 : spec.Inv012 sB) (hIB3 : spec.Inv3 sB)
    (henA : sA.coreEnabled.get 3 = en3) (henB : sB.coreEnabled.get 3 = en3)
    (hdA : FifoEventsDisjointFrom3 sA.shared.fifoEvents)
    (hdB : FifoEventsDisjointFrom3 sB.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEvent3Plus1 en3 ev)
    (hPc012 : ∀ c : CoreId, c ≠ 3 →
      corePcTrace c sA (project012 en3 evs) = corePcTrace c sB (project012 en3 evs))
    (hPc3 : corePcTrace 3 sA (project3 evs) = corePcTrace 3 sB (project3 evs)) :
    ∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs := by
  suffices hGen : ∀ (es : List BioEvent) (a b a0 b0 a3 b3 : BioSystem),
      (∀ ev ∈ es, IsEvent3Plus1 en3 ev) →
      StateEq012 a a0 → StateEq012 b b0 → StateEq3 a a3 → StateEq3 b b3 →
      spec.Inv012 a → spec.Inv3 a → spec.Inv012 b → spec.Inv3 b →
      a.coreEnabled.get 3 = en3 → b.coreEnabled.get 3 = en3 →
      FifoEventsDisjointFrom3 a.shared.fifoEvents → FifoEventsDisjointFrom3 b.shared.fifoEvents →
      (∀ c : CoreId, c ≠ 3 →
        corePcTrace c a0 (project012 en3 es) = corePcTrace c b0 (project012 en3 es)) →
      corePcTrace 3 a3 (project3 es) = corePcTrace 3 b3 (project3 es) →
      ∀ c : CoreId, corePcTrace c a es = corePcTrace c b es from
    hGen evs sA sB sA sB sA sB hevs (.refl _) (.refl _) (.refl _) (.refl _)
      hIA0 hIA3 hIB0 hIB3 henA henB hdA hdB hPc012 hPc3
  intro es
  induction es with
  | nil =>
    intro a b a0 b0 a3 b3 _ ha0 hb0 ha3 hb3 _ _ _ _ _ _ _ _ hp0 hp3 c
    by_cases hc : c = 3
    · subst hc
      have hpc : (a3.cores.get 3).pc = (b3.cores.get 3).pc := by
        simpa [corePcTrace, project3] using hp3
      simp [corePcTrace, ha3.1, hb3.1, hpc]
    · have hpc : (a0.cores.get c).pc = (b0.cores.get c).pc := by
        simpa [corePcTrace, project012] using hp0 c hc
      simp [corePcTrace, ha0.1 c hc, hb0.1 c hc, hpc]
  | cons ev rest ih =>
    intro a b a0 b0 a3 b3 hes ha0 hb0 ha3 hb3 hia0 hia3 hib0 hib3 hea heb hda hdb hp0 hp3 c
    have hEv := hes ev (List.mem_cons_self ..)
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    have hHeadPc : (a.cores.get c).pc = (b.cores.get c).pc := by
      have hHead : ∀ o s es, (corePcTrace o s es).head? = some (s.cores.get o).pc := fun o s es =>
        by cases es <;> rfl
      by_cases hc : c = 3
      · subst hc
        have hp : (a3.cores.get 3).pc = (b3.cores.get 3).pc := by
          have := congrArg List.head? hp3
          rw [hHead, hHead] at this
          exact Option.some.inj this
        rw [ha3.1, hb3.1, hp]
      · have hp : (a0.cores.get c).pc = (b0.cores.get c).pc := by
          have := congrArg List.head? (hp0 c hc)
          rw [hHead, hHead] at this
          exact Option.some.inj this
        rw [ha0.1 c hc, hb0.1 c hc, hp]
    simp only [corePcTrace, hHeadPc, List.cons.injEq, true_and]
    rcases hEv with h1 | h2 | hN
    · have hNot3 : isEvent3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h1, h⟩
      obtain ⟨ha0', haFr3, hea', hda', _, _, _⟩ :=
        stepSystem_event012_frame_congr h1 ha0 hea hda fun cid clk hEq => by
          have hc3 : cid ≠ 3 := by
            subst hEq
            simpa [isEvent012] using h1
          exact (spec.inv012_confined a hia0 cid hc3).1
      obtain ⟨hb0', hbFr3, heb', hdb', _, _, _⟩ :=
        stepSystem_event012_frame_congr h1 hb0 heb hdb fun cid clk hEq => by
          have hc3 : cid ≠ 3 := by
            subst hEq
            simpa [isEvent012] using h1
          exact (spec.inv012_confined b hib0 cid hc3).1
      exact ih (stepSystem a ev).1 (stepSystem b ev).1 (stepSystem a0 ev).1 (stepSystem b0 ev).1
        a3 b3 hRest ha0' hb0' (haFr3.symm.trans ha3) (hbFr3.symm.trans hb3)
        (spec.inv012_step a ev hia0 h1 hea hda) (spec.inv3_eq a _ haFr3 hia3)
        (spec.inv012_step b ev hib0 h1 heb hdb) (spec.inv3_eq b _ hbFr3 hib3)
        hea' heb' hda' hdb'
        (fun o ho => by
          have h := hp0 o ho
          simp only [project012, List.filter_cons, h1, ↓reduceIte, corePcTrace,
            List.cons.injEq] at h
          exact h.2)
        (by simpa [project3, List.filter_cons, hNot3] using hp3) c
    · have hNot012 : isEvent012 en3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h, h2⟩
      obtain ⟨ha3', haFr0, hea', _, _, _⟩ :=
        stepSystem_event3_frame_congr h2 ha3 fun _ _ => (spec.inv3_confined a hia3).1
      obtain ⟨hb3', hbFr0, heb', _, _, _⟩ :=
        stepSystem_event3_frame_congr h2 hb3 fun _ _ => (spec.inv3_confined b hib3).1
      exact ih (stepSystem a ev).1 (stepSystem b ev).1 a0 b0 (stepSystem a3 ev).1
        (stepSystem b3 ev).1 hRest (haFr0.symm.trans ha0) (hbFr0.symm.trans hb0) ha3' hb3'
        (spec.inv012_eq a _ haFr0 hia0) (spec.inv3_step a ev hia3 h2)
        (spec.inv012_eq b _ hbFr0 hib0) (spec.inv3_step b ev hib3 h2)
        (hea'.trans hea) (heb'.trans heb) (haFr0.2.2.2.2.2 ▸ hda) (hbFr0.2.2.2.2.2 ▸ hdb)
        (fun o ho => by simpa [project012, List.filter_cons, hNot012] using hp0 o ho)
        (by
          have h := hp3
          simp only [project3, List.filter_cons, h2, ↓reduceIte, corePcTrace, List.cons.injEq] at h
          exact h.2) c
    · have hNot012 : isEvent012 en3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent012]
      have hNot3 : isEvent3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent3]
      obtain ⟨haFr0, haFr3⟩ := stepSystem_neutral_frame spec hN hia0 hia3
      obtain ⟨hbFr0, hbFr3⟩ := stepSystem_neutral_frame spec hN hib0 hib3
      exact ih (stepSystem a ev).1 (stepSystem b ev).1 a0 b0 a3 b3 hRest
        (haFr0.symm.trans ha0) (hbFr0.symm.trans hb0) (haFr3.symm.trans ha3) (hbFr3.symm.trans hb3)
        (spec.inv012_eq a _ haFr0 hia0) (spec.inv3_eq a _ haFr3 hia3)
        (spec.inv012_eq b _ hbFr0 hib0) (spec.inv3_eq b _ hbFr3 hib3)
        (haFr3.2.1.symm.trans hea) (hbFr3.2.1.symm.trans heb)
        (haFr0.2.2.2.2.2 ▸ hda) (hbFr0.2.2.2.2.2 ▸ hdb)
        (fun o ho => by simpa [project012, List.filter_cons, hNot012] using hp0 o ho)
        (by simpa [project3, List.filter_cons, hNot3] using hp3) c

/-- **Universal-Schedule `(pc, memAddr?, stepStatus)` CT Composition
(`threePlusOne_universal_ct_compose`):**
Composes isolated Cluster `012` constant-time noninterference and isolated Cluster `3`
constant-time noninterference into universal-schedule `(pc, memAddr?, stepStatus)` AND
`corePcTrace` noninterference across ALL 4 cores for ANY interleaved `3+1` schedule `evs`! -/
theorem threePlusOne_universal_ct_compose {en3 : Bool} (spec : ThreePlusOneSpec en3)
    (sA sB : BioSystem) (evs : List BioEvent)
    (hIA0 : spec.Inv012 sA) (hIA3 : spec.Inv3 sA)
    (hIB0 : spec.Inv012 sB) (hIB3 : spec.Inv3 sB)
    (henA : sA.coreEnabled.get 3 = en3) (henB : sB.coreEnabled.get 3 = en3)
    (hdA : FifoEventsDisjointFrom3 sA.shared.fifoEvents)
    (hdB : FifoEventsDisjointFrom3 sB.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEvent3Plus1 en3 ev)
    (hObs012 : ∀ c : CoreId, c ≠ 3 →
      bioObsTrace c sA (project012 en3 evs) = bioObsTrace c sB (project012 en3 evs))
    (hObs3 : bioObsTrace 3 sA (project3 evs) = bioObsTrace 3 sB (project3 evs))
    (hPc012 : ∀ c : CoreId, c ≠ 3 →
      corePcTrace c sA (project012 en3 evs) = corePcTrace c sB (project012 en3 evs))
    (hPc3 : corePcTrace 3 sA (project3 evs) = corePcTrace 3 sB (project3 evs)) :
    (∀ c : CoreId, bioObsTrace c sA evs = bioObsTrace c sB evs) ∧
    (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) := by
  obtain ⟨hA0, hA3⟩ := threePlusOne_bioObsTrace_eq spec sA evs hIA0 hIA3 henA hdA hevs
  obtain ⟨hB0, hB3⟩ := threePlusOne_bioObsTrace_eq spec sB evs hIB0 hIB3 henB hdB hevs
  refine ⟨fun c => ?_, threePlusOne_corePcTrace_eq spec sA sB evs hIA0 hIA3 hIB0 hIB3
    henA henB hdA hdB hevs hPc012 hPc3⟩
  by_cases hc : c = 3
  · subst hc
    rw [hA3, hB3, hObs3]
  · rw [hA0 c hc, hB0 c hc, hObs012 c hc]

/-- Infinite execution trace generated by a schedule `sched : Nat → BioEvent`. -/
noncomputable def schedTrace (sys0 : BioSystem) (sched : Nat → BioEvent) : Nat → BioSystem
  | 0 => sys0
  | i + 1 => (stepSystem (schedTrace sys0 sched i) (sched i)).1

/-- All 4 BIO cores are scheduled infinitely often (reusing `KrakenKit.CoreFair`). -/
def AllCoresFair (sched : Nat → BioEvent) : Prop :=
  ∀ cid : CoreId, CoreFair sched cid

/-- Kahn progress specification for Cluster `012` (monotonic actor readiness + well-founded rank,
invariant under `StateEq012`). -/
structure ClusterLivenessSpec012 (en3 : Bool) (Inv012 : BioSystem → Prop) where
  Done        : BioSystem → Prop
  rank        : BioSystem → Nat
  ReadyCore   : CoreId → BioSystem → Prop
  rank_eq012  : ∀ s₁ s₂, StateEq012 s₁ s₂ → rank s₁ = rank s₂
  done_eq012  : ∀ s₁ s₂, StateEq012 s₁ s₂ → Done s₁ → Done s₂
  ready_eq012 : ∀ c s₁ s₂, StateEq012 s₁ s₂ → ReadyCore c s₁ → ReadyCore c s₂
  done_of_zero : ∀ s, Inv012 s → rank s = 0 → Done s
  rank_noninc : ∀ s ev, Inv012 s → isEvent012 en3 ev = true →
    rank (stepSystem s ev).1 ≤ rank s
  exists_ready : ∀ s, Inv012 s → 0 < rank s → ∃ c : CoreId, c ≠ 3 ∧ ReadyCore c s
  ready_persist : ∀ c s ev, Inv012 s → ReadyCore c s → isEvent012 en3 ev = true →
    rank (stepSystem s ev).1 = rank s → ReadyCore c (stepSystem s ev).1
  ready_dec : ∀ c s clk, Inv012 s → ReadyCore c s →
    rank (stepSystem s (.coreStep c clk)).1 < rank s

/-- Progress specification for Cluster `3` (single core `3`, well-founded rank invariant under
`StateEq3`). -/
structure ClusterLivenessSpec3 (Inv3 : BioSystem → Prop) where
  Done        : BioSystem → Prop
  rank        : BioSystem → Nat
  rank_eq3    : ∀ s₁ s₂, StateEq3 s₁ s₂ → rank s₁ = rank s₂
  done_eq3    : ∀ s₁ s₂, StateEq3 s₁ s₂ → Done s₁ → Done s₂
  done_of_zero : ∀ s, Inv3 s → rank s = 0 → Done s
  rank_noninc : ∀ s ev, Inv3 s → isEvent3 ev = true → rank (stepSystem s ev).1 ≤ rank s
  step_dec    : ∀ s clk, Inv3 s → 0 < rank s →
    rank (stepSystem s (.coreStep 3 clk)).1 < rank s

private theorem schedTrace_inv {en3 : Bool} (spec : ThreePlusOneSpec en3)
    (sys0 : BioSystem) (sched : Nat → BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = en3)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (hSched : ∀ i, IsEvent3Plus1 en3 (sched i)) :
    ∀ i, spec.Inv012 (schedTrace sys0 sched i) ∧ spec.Inv3 (schedTrace sys0 sched i) ∧
      (schedTrace sys0 sched i).coreEnabled.get 3 = en3 ∧
      FifoEventsDisjointFrom3 (schedTrace sys0 sched i).shared.fifoEvents := by
  intro i
  induction i with
  | zero => exact ⟨hI0, hI3, hen3, hdisj⟩
  | succ k ih =>
    rcases ih with ⟨hi0, hi3, he, hd⟩
    rcases hSched k with h1 | h2 | hN
    · obtain ⟨_, hFr3, he', hd', _, _, _⟩ :=
        stepSystem_event012_frame_congr h1 (.refl _) he hd fun cid clk hEq => by
          rw [hEq] at h1
          have hc3 : cid ≠ 3 := by simpa [isEvent012] using h1
          exact (spec.inv012_confined _ hi0 cid hc3).1
      exact ⟨spec.inv012_step _ _ hi0 h1 he hd, spec.inv3_eq _ _ hFr3 hi3, he', hd'⟩
    · obtain ⟨_, hFr0, he', _, _, _⟩ :=
        stepSystem_event3_frame_congr h2 (.refl _) fun _ _ => (spec.inv3_confined _ hi3).1
      exact ⟨spec.inv012_eq _ _ hFr0 hi0, spec.inv3_step _ _ hi3 h2, he'.trans he,
        hFr0.2.2.2.2.2 ▸ hd⟩
    · obtain ⟨hFr0, hFr3⟩ := stepSystem_neutral_frame spec hN hi0 hi3
      exact ⟨spec.inv012_eq _ _ hFr0 hi0, spec.inv3_eq _ _ hFr3 hi3,
        hFr3.2.1.symm.trans he, hFr0.2.2.2.2.2 ▸ hd⟩

/-- Pure zero-Kraken-TCB discrete trace leads-to modality (`P ↝ Q`). -/
def BioLeadsTo (P Q : Nat → Prop) : Prop :=
  ∀ i, P i → ∃ j, i ≤ j ∧ Q j

theorem BioLeadsTo.mono {P P' Q Q' : Nat → Prop} (h : BioLeadsTo P Q)
    (hP : ∀ i, P' i → P i) (hQ : ∀ i, Q i → Q' i) : BioLeadsTo P' Q' := by
  intro i hi
  obtain ⟨j, hij, hj⟩ := h i (hP i hi)
  exact ⟨j, hij, hQ j hj⟩

private theorem bioLeadsTo_wf {P Q : Nat → Prop} (μ : Nat → Nat)
    (h : ∀ n, BioLeadsTo (fun i => P i ∧ μ i = n) (fun i => Q i ∨ (P i ∧ μ i < n))) :
    BioLeadsTo P Q := by
  suffices hRec : ∀ n, BioLeadsTo (fun i => P i ∧ μ i = n) Q from fun i hi => hRec (μ i) i ⟨hi, rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hi
    obtain ⟨j, hij, hj | ⟨hpj, hlt⟩⟩ := h n i hi
    · exact ⟨j, hij, hj⟩
    · obtain ⟨k, hjk, hk⟩ := ih (μ j) hlt j ⟨hpj, rfl⟩
      exact ⟨k, Nat.le_trans hij hjk, hk⟩

/-- **Generic `CoreFair` Progress Theorem (`coreFair_leadsTo_of_kahn_progress`):**
If a rank `r : Nat → Nat` never increases and whenever `0 < r i` there is a fair core `c` whose
readiness persists across non-decreasing steps and whose `.coreStep c clk` strictly decreases `r`,
then `BioLeadsTo (fun _ => True) (fun i => r i = 0)`. -/
theorem coreFair_leadsTo_of_kahn_progress (sched : Nat → BioEvent)
    (r : Nat → Nat) (Ready : CoreId → Nat → Prop)
    (hFair : AllCoresFair sched)
    (hNoninc : ∀ i, r (i + 1) ≤ r i)
    (hEx : ∀ i, 0 < r i → ∃ c : CoreId, Ready c i)
    (hPersist : ∀ c i, Ready c i → r (i + 1) = r i → Ready c (i + 1))
    (hDec : ∀ c i clk, Ready c i → sched i = .coreStep c clk → r (i + 1) < r i) :
    BioLeadsTo (fun _ => True) (fun i => r i = 0) := by
  refine bioLeadsTo_wf r fun n i ⟨_, hrn⟩ => ?_
  by_cases h0 : n = 0
  · exact ⟨i, Nat.le_refl i, Or.inl (hrn.trans h0)⟩
  · have hpos : 0 < r i := by omega
    obtain ⟨c, hRc⟩ := hEx i hpos
    obtain ⟨k, hik, clk, hsk⟩ := hFair c i
    have hWalk : ∀ d, r (i + d) < n ∨ (r (i + d) = n ∧ Ready c (i + d)) := by
      intro d
      induction d with
      | zero => exact Or.inr ⟨hrn, hRc⟩
      | succ d ih =>
        rcases ih with hlt | ⟨heq, hRd⟩
        · exact Or.inl (Nat.lt_of_le_of_lt (hNoninc (i + d)) hlt)
        · have hle := hNoninc (i + d)
          by_cases hst : r (i + d + 1) < n
          · exact Or.inl hst
          · have heq' : r (i + d + 1) = r (i + d) := by omega
            exact Or.inr ⟨heq'.trans heq, hPersist c (i + d) hRd heq'⟩
    have hkd : i + (k - i) = k := Nat.add_sub_cancel' hik
    rcases hWalk (k - i) with hlt | ⟨heq, hRk⟩
    · rw [hkd] at hlt
      exact ⟨k, hik, Or.inr ⟨trivial, hlt⟩⟩
    · rw [hkd] at heq hRk
      have hlt' : r (k + 1) < r k := hDec c k clk hRk hsk
      exact ⟨k + 1, Nat.le_succ_of_le hik, Or.inr ⟨trivial, heq ▸ hlt'⟩⟩

/-- **Joint `3+1` `CoreFair` Scheduler-Fair Liveness Composition
(`threePlusOne_coreFair_liveness_compose`):**
Under ANY infinite `3+1` schedule `sched` satisfying `AllCoresFair sched` (pure per-core
scheduler fairness, NO deadlock-freedom assumption), BOTH Cluster `012` AND Cluster `3`
eventually terminate — and because `Done` persists at rank `0`, they reach a joint state where
`live012.Done (tr i) ∧ live3.Done (tr i)` holds simultaneously! -/
theorem threePlusOne_coreFair_liveness_compose {en3 : Bool} (spec : ThreePlusOneSpec en3)
    (live012 : ClusterLivenessSpec012 en3 spec.Inv012)
    (live3 : ClusterLivenessSpec3 spec.Inv3)
    (sys0 : BioSystem) (sched : Nat → BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = en3)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (hSched : ∀ i, IsEvent3Plus1 en3 (sched i))
    (hFair : AllCoresFair sched) :
    let tr := schedTrace sys0 sched
    BioLeadsTo (fun _ => True) (fun i => live012.Done (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => live3.Done (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => live012.Done (tr i) ∧ live3.Done (tr i)) := by
  let tr := schedTrace sys0 sched
  have hInv := schedTrace_inv spec sys0 sched hI0 hI3 hen3 hdisj hSched
  have hFrame : ∀ i,
      (isEvent012 en3 (sched i) = true → StateEq3 (tr i) (tr (i + 1))) ∧
      (isEvent3 (sched i) = true → StateEq012 (tr i) (tr (i + 1))) ∧
      (isEventNeutral (sched i) = true →
        StateEq012 (tr i) (tr (i + 1)) ∧ StateEq3 (tr i) (tr (i + 1))) := fun i => by
    obtain ⟨hi0, hi3, he, hd⟩ := hInv i
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun hN => ?_⟩
    · exact (stepSystem_event012_frame_congr h1 (.refl _) he hd fun cid clk hEq => by
        rw [hEq] at h1
        have hc3 : cid ≠ 3 := by simpa [isEvent012] using h1
        exact (spec.inv012_confined _ hi0 cid hc3).1).2.1
    · exact (stepSystem_event3_frame_congr h2 (.refl _) fun _ _ =>
        (spec.inv3_confined _ hi3).1).2.1
    · exact stepSystem_neutral_frame spec hN hi0 hi3
  have hNoninc0 : ∀ i, live012.rank (tr (i + 1)) ≤ live012.rank (tr i) := fun i => by
    rcases hSched i with h1 | h2 | hN
    · exact live012.rank_noninc (tr i) (sched i) (hInv i).1 h1
    · rw [← live012.rank_eq012 _ _ ((hFrame i).2.1 h2)]
      exact Nat.le_refl _
    · rw [← live012.rank_eq012 _ _ ((hFrame i).2.2 hN).1]
      exact Nat.le_refl _
  have hNoninc3 : ∀ i, live3.rank (tr (i + 1)) ≤ live3.rank (tr i) := fun i => by
    rcases hSched i with h1 | h2 | hN
    · rw [← live3.rank_eq3 _ _ ((hFrame i).1 h1)]
      exact Nat.le_refl _
    · exact live3.rank_noninc (tr i) (sched i) (hInv i).2.1 h2
    · rw [← live3.rank_eq3 _ _ ((hFrame i).2.2 hN).2]
      exact Nat.le_refl _
  have hL0 : BioLeadsTo (fun _ => True) (fun i => live012.rank (tr i) = 0) :=
    coreFair_leadsTo_of_kahn_progress sched (fun i => live012.rank (tr i))
      (fun c i => c ≠ 3 ∧ live012.ReadyCore c (tr i)) hFair hNoninc0
      (fun i hp => live012.exists_ready (tr i) (hInv i).1 hp)
      (fun c i ⟨hc, hR⟩ heq => ⟨hc, by
        rcases hSched i with h1 | h2 | hN
        · exact live012.ready_persist c (tr i) (sched i) (hInv i).1 hR h1 heq
        · exact live012.ready_eq012 c _ _ ((hFrame i).2.1 h2) hR
        · exact live012.ready_eq012 c _ _ ((hFrame i).2.2 hN).1 hR⟩)
      (fun c i clk ⟨_, hR⟩ hsk => by
        show live012.rank (stepSystem (tr i) (sched i)).1 < live012.rank (tr i)
        rw [hsk]
        exact live012.ready_dec c (tr i) clk (hInv i).1 hR)
  have hL3 : BioLeadsTo (fun _ => True) (fun i => live3.rank (tr i) = 0) :=
    coreFair_leadsTo_of_kahn_progress sched (fun i => live3.rank (tr i))
      (fun c i => c = 3 ∧ 0 < live3.rank (tr i)) hFair hNoninc3
      (fun i hp => ⟨3, rfl, hp⟩)
      (fun c i ⟨hc, hp⟩ heq => ⟨hc, heq ▸ hp⟩)
      (fun c i clk ⟨hc, hp⟩ hsk => by
        subst hc
        show live3.rank (stepSystem (tr i) (sched i)).1 < live3.rank (tr i)
        rw [hsk]
        exact live3.step_dec (tr i) clk (hInv i).2.1 hp)
  have hZeroStay0 : ∀ i j, i ≤ j → live012.rank (tr i) = 0 → live012.rank (tr j) = 0 := by
    intro i j hij hz
    induction hij with
    | refl => exact hz
    | step _ ih => exact Nat.eq_zero_of_le_zero (ih ▸ hNoninc0 _)
  have hDone0 : BioLeadsTo (fun _ => True) (fun i => live012.Done (tr i)) :=
    hL0.mono (fun _ h => h) (fun i hz => live012.done_of_zero _ (hInv i).1 hz)
  have hDone3 : BioLeadsTo (fun _ => True) (fun i => live3.Done (tr i)) :=
    hL3.mono (fun _ h => h) (fun i hz => live3.done_of_zero _ (hInv i).2.1 hz)
  refine ⟨hDone0, hDone3, fun i _ => ?_⟩
  obtain ⟨j, hij, hj0⟩ := hL0 i trivial
  obtain ⟨k, hjk, hk3⟩ := hL3 j trivial
  exact ⟨k, Nat.le_trans hij hjk,
    live012.done_of_zero _ (hInv k).1 (hZeroStay0 j k hjk hj0),
    live3.done_of_zero _ (hInv k).2.1 hk3⟩

/-- Single-step `3+1` transition relation on `BioSystem` (for `Concurrency.Safely`). -/
def Step3Plus1 (en3 : Bool) (s s' : BioSystem) : Prop :=
  ∃ ev, IsEvent3Plus1 en3 ev ∧ s' = (stepSystem s ev).1

/-- **`Concurrency.Safely` Composition (`threePlusOne_safely_compose`):**
Any `ThreePlusOneSpec en3` guarantees coinductive `Safely` preservation of `Inv012 ∧ Inv3` (and
`en3`, `FifoEventsDisjointFrom3`) under `Step3Plus1`, plus every `Step3Plus1`-reachable state
satisfies any implied `Post`. -/
theorem threePlusOne_safely_compose {en3 : Bool} (spec : ThreePlusOneSpec en3)
    (Post : BioSystem → Prop)
    (hPost : ∀ s, spec.Inv012 s → spec.Inv3 s → s.coreEnabled.get 3 = en3 →
      FifoEventsDisjointFrom3 s.shared.fifoEvents → Post s)
    (sys0 : BioSystem) (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = en3)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents) :
    Safely (fun s R => ∀ s', Step3Plus1 en3 s s' → R s') Post sys0 ∧
    (∀ evs, (∀ ev ∈ evs, IsEvent3Plus1 en3 ev) → Post (runTrace sys0 evs)) := by
  refine ⟨⟨fun s => spec.Inv012 s ∧ spec.Inv3 s ∧ s.coreEnabled.get 3 = en3 ∧
      FifoEventsDisjointFrom3 s.shared.fifoEvents,
    ⟨hI0, hI3, hen3, hdisj⟩,
    fun s ⟨hi0, hi3, he, hd⟩ => Or.inl (hPost s hi0 hi3 he hd)⟩,
    fun evs hevs => ?_⟩
  obtain ⟨_, _, hi0', hi3', he', hd'⟩ :=
    threePlusOne_trace_projection spec sys0 evs hI0 hI3 hen3 hdisj hevs
  exact hPost _ hi0' hi3' he' hd'

/-! ## 4. Concrete Non-Vacuity Witness (Audit P1-8): 2-Phase `012` Overlay × 2-Job Core `3` Loop -/

/-- Phase A RV32I program for Cores `0..2`: `ADDI x1, x0, 1; JAL x0, 0`. -/
def witnessImem012PhaseA : List (BitVec 32) := [0x00100093#32, 0x0000006F#32]

/-- Phase B RV32I program for Cores `0..2`: `ADDI x1, x0, 2; JAL x0, 0`. -/
def witnessImem012PhaseB : List (BitVec 32) := [0x00200093#32, 0x0000006F#32]

/-- Persistent Core `3` RV32I FIFO `3` loop: `ADDI x19, x19, 1; JAL x0, -4`. -/
def witnessImem3Loop : List (BitVec 32) := [0x00198993#32, 0xFFDFF06F#32]

/-- Active BDMA `FilterConfig` whitelisting `0x6000_0000..0x6000_0FFF` and protecting external
pages outside `r0` and gutters (`disableFilterMem = false`). -/
def witnessFilterCfg : FilterConfig :=
  { r0 := { base := 0x60000#20, length := 1#20 }
    periGutter := 0x50000000#32
    memGutter := 0x70000000#32
    disableFilterMem := false }

/-- Protected external memory word index (`0x6000_1000 >> 2`), outside `r0` and gutters. -/
def witnessProtectedWidx : BitVec 30 := 0x18000400#30

/-- Initial `3+1` witness system: Core `3` enabled with `witnessImem3Loop` and two FIFO `3`
job payloads `[v1, v2]`, while Cores `0..2` start disabled awaiting Phase A overlay load. -/
noncomputable def witnessSys0 (v1 v2 : BitVec 32) : BioSystem :=
  let im3 := WordMem.loadWords ({} : Imem) 0#10 witnessImem3Loop
  let f3 := (({} : BioFifo).push v1).push v2
  { coreEnabled := ⟨false, false, false, true⟩
    shared :=
      { fifos := ⟨{}, {}, {}, f3⟩
        imems := ⟨{}, {}, {}, im3⟩
        filter := witnessFilterCfg } }

/-- Interleaved 2-phase Core `0..2` overlay × 2-job persistent Core `3` execution trace
(Core `3` runs Job 1 during Phase A and Job 2 across the `hostReload012Evs` Phase B reload!). -/
def witnessInterleavedEvs : List BioEvent :=
  hostReload012Evs true witnessImem012PhaseA witnessImem012PhaseA witnessImem012PhaseA ++
  [.coreStep 0 0#30, .coreStep 3 0#30, .coreStep 1 0#30, .coreStep 3 1#30, .coreStep 2 0#30] ++
  hostReload012Evs true witnessImem012PhaseB witnessImem012PhaseB witnessImem012PhaseB ++
  [.coreStep 3 2#30, .coreStep 0 1#30, .coreStep 1 1#30, .coreStep 3 3#30, .coreStep 2 1#30]

private theorem witness_filter_protects :
    FilterProtectsWord witnessFilterCfg witnessProtectedWidx := by
  simp [FilterProtectsWord, witnessFilterCfg, witnessProtectedWidx, filterRangeMatches]

private theorem witness_decode_addi1 :
    bioDecode 0x0093#16 0x00100093#32 =
      some ⟨⟨.ADDI .x1 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .x1⟩ := rfl

private theorem witness_decode_addi2 :
    bioDecode 0x0093#16 0x00200093#32 =
      some ⟨⟨.ADDI .x1 .x0 (.int64 2)⟩, 4, .x0, .x2, true, false, some .x1⟩ := rfl

private theorem witness_decode_c3addi :
    bioDecode 0x8993#16 0x00198993#32 =
      some ⟨⟨.ADDI .x19 .x19 (.int64 1)⟩, 4, .x19, .x1, true, false, some .x19⟩ := rfl

private theorem witness_decode_c3jal :
    bioDecode 0xF06F#16 0xFFDFF06F#32 =
      some ⟨⟨.JAL .x0 (.int64 (-4))⟩, 4, .x31, .x29, false, false, none⟩ := rfl

private theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (a b : α) :
    (v.set i a).set i b = v.set i b := by
  cases v
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem witness_step_addi012 (c : CoreId) (w0 val : BitVec 32)
    (hw : (w0 = 0x00100093#32 ∧ val = 1#32) ∨ (w0 = 0x00200093#32 ∧ val = 2#32))
    (s : BioSystem) (clk : BitVec 30)
    (hen : s.coreEnabled.get c = true) (ht : (s.cores.get c).trapped = false)
    (hpw : (s.cores.get c).pendingWb = none) (hpc : (s.cores.get c).pc = 0#32)
    (h0 : (s.shared.imems.get c).readWord 0#10 = w0) :
    let c' : BioCoreState :=
      { s.cores.get c with pc := 4#32, regs := (s.cores.get c).regs.set .x1 val }
    (stepSystem s (.coreStep c clk)).1 = { s with cores := s.cores.set c c' } ∧
    bioCoreObs c s clk = { pc := 0#32, memAddr? := none, status := .stepped } := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hf1 : bioFetchHalf c s.shared (0#32 &&& ~~~1#32) = 0x0093#16 := by
      simp [bioFetchHalf, bioReadHalf, bioReadWord32, routeAddr, h0]
    have hf2 : bioFetchWord32 c s.shared (0#32 &&& ~~~1#32) = 0x00100093#32 := by
      simp [bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, h0]
    have hcb : checkReadBlock (s.cores.get c) s.shared { quantum := false, clkCount := clk }
        ⟨⟨.ADDI .x1 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .x1⟩ = none := rfl
    have h1 : letI : Kraken.Labels := ⟨fun _ => none⟩
        BitVec.setWidth 32 ((Kraken.RISCV.ConstExpr.int64 1).interp! (0...4)).toBitVec = 1#32 := rfl
    simp only [stepSystem, bioCoreObs, stepCore, bioStepMemAddr?, hen, ht, hpw, hpc, hf1, hf2,
      witness_decode_addi1, hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [bioFifoRdMask, buildKrakenEvalRegs, readBioReg, popMaskedFifos, execBioDatapath,
      execBioDatapathOp, Kraken.RISCV.Operation.interp, evalBioEffects,
      Kraken.RISCV.MachineData.setReg, isFenceOp, checkWriteBlock, applyDeviceWrite]
    simp [ht, hpw, h1]
  · have hf1 : bioFetchHalf c s.shared (0#32 &&& ~~~1#32) = 0x0093#16 := by
      simp [bioFetchHalf, bioReadHalf, bioReadWord32, routeAddr, h0]
    have hf2 : bioFetchWord32 c s.shared (0#32 &&& ~~~1#32) = 0x00200093#32 := by
      simp [bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, h0]
    have hcb : checkReadBlock (s.cores.get c) s.shared { quantum := false, clkCount := clk }
        ⟨⟨.ADDI .x1 .x0 (.int64 2)⟩, 4, .x0, .x2, true, false, some .x1⟩ = none := rfl
    have h2 : letI : Kraken.Labels := ⟨fun _ => none⟩
        BitVec.setWidth 32 ((Kraken.RISCV.ConstExpr.int64 2).interp! (0...4)).toBitVec = 2#32 := rfl
    simp only [stepSystem, bioCoreObs, stepCore, bioStepMemAddr?, hen, ht, hpw, hpc, hf1, hf2,
      witness_decode_addi2, hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [bioFifoRdMask, buildKrakenEvalRegs, readBioReg, popMaskedFifos, execBioDatapath,
      execBioDatapathOp, Kraken.RISCV.Operation.interp, evalBioEffects,
      Kraken.RISCV.MachineData.setReg, isFenceOp, checkWriteBlock, applyDeviceWrite]
    simp [ht, hpw, h2]

private theorem witness_step_core3_addi (s : BioSystem) (clk : BitVec 30)
    (v lr : BitVec 32) (rest : List (BitVec 32)) (hlen : rest.length < bioFifoDepth)
    (hen : s.coreEnabled.get 3 = true) (ht : (s.cores.get 3).trapped = false)
    (hpw : (s.cores.get 3).pendingWb = none) (hpc : (s.cores.get 3).pc = 0#32)
    (h0 : (s.shared.imems.get 3).readWord 0#10 = 0x00198993#32)
    (hf3 : s.shared.fifos.get 3 = { entries := v :: rest, lastRead := lr }) :
    let r := stepSystem s (.coreStep 3 clk)
    r.1 = { s with
      cores := s.cores.set 3 { s.cores.get 3 with pc := 4#32 }
      shared := { s.shared with
        fifos := s.shared.fifos.set 3
          { entries := rest ++ [v + 1#32], lastRead := v } } } ∧
    bioCoreObs 3 s clk = { pc := 0#32, memAddr? := none, status := .stepped } := by
  have hf1 : bioFetchHalf 3 s.shared (0#32 &&& ~~~1#32) = 0x8993#16 := by
    simp [bioFetchHalf, bioReadHalf, bioReadWord32, routeAddr, h0]
  have hf2 : bioFetchWord32 3 s.shared (0#32 &&& ~~~1#32) = 0x00198993#32 := by
    simp [bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, h0]
  have hcb : checkReadBlock (s.cores.get 3) s.shared { quantum := false, clkCount := clk }
      ⟨⟨.ADDI .x19 .x19 (.int64 1)⟩, 4, .x19, .x1, true, false, some .x19⟩ = none := by
    have hfe : firstEmptyFifo s.shared 8#4 = none := by
      unfold firstEmptyFifo
      have hf3' : (s.shared.fifos.get 3).readable = true := by
        simpa [BioFifo.readable] using congrArg BioFifo.readable hf3
      simp [hf3']
    unfold checkReadBlock
    rw [show bioFifoRdMask ⟨⟨.ADDI .x19 .x19 (.int64 1)⟩, 4, .x19, .x1, true, false, some .x19⟩ =
        8#4 from rfl, hfe]
    rfl
  have hpop : popMaskedFifos s.shared 8#4 =
      { s.shared with fifos := s.shared.fifos.set 3 { entries := rest, lastRead := v } } := by
    rcases s with ⟨_, _, _, ⟨⟨e0, e1, e2, e3⟩, _, _, _, _, _, _, _⟩⟩
    change e3 = _ at hf3
    subst hf3
    rfl
  have hwr : ({ entries := rest, lastRead := v } : BioFifo).writable = true := by
    simp [BioFifo.writable, hlen]
  have hpush : ({ entries := rest, lastRead := v } : BioFifo).push (v + 1#32) =
      { entries := rest ++ [v + 1#32], lastRead := v } := by
    simp [BioFifo.push, BioFifo.writable, hlen]
  have h1 : letI : Kraken.Labels := ⟨fun _ => none⟩
      BitVec.setWidth 32 ((Kraken.RISCV.ConstExpr.int64 1).interp! (0...4)).toBitVec = 1#32 := rfl
  simp only [stepSystem, bioCoreObs, stepCore, bioStepMemAddr?, hen, ht, hpw, hpc, hf1, hf2,
    witness_decode_c3addi, hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hm : bioFifoRdMask ⟨⟨.ADDI .x19 .x19 (.int64 1)⟩, 4, .x19, .x1, true, false, some .x19⟩ =
      8#4 := rfl
  simp only [hm, hpop, buildKrakenEvalRegs, readBioReg, BioFifo.peek]
  dsimp only [execBioDatapath, execBioDatapathOp, Kraken.RISCV.Operation.interp, evalBioEffects,
    Kraken.RISCV.MachineData.setReg, isFenceOp, checkWriteBlock, applyDeviceWrite]
  have h19 : (16 : Nat) ≤ Kraken.RISCV.Reg.x19.toNat := by decide
  have h1lt : ¬ ((16 : Nat) ≤ Kraken.RISCV.Reg.x1.toNat) := by decide
  simp [Vec4.get_set_same, hwr, vec4_set_set_same, ht, hpw, h1, h19, h1lt, hf3, hpush]

private theorem witness_step_core3_jal (s : BioSystem) (clk : BitVec 30)
    (hen : s.coreEnabled.get 3 = true) (ht : (s.cores.get 3).trapped = false)
    (hpw : (s.cores.get 3).pendingWb = none) (hpc : (s.cores.get 3).pc = 4#32)
    (h1 : (s.shared.imems.get 3).readWord 1#10 = 0xFFDFF06F#32) :
    let r := stepSystem s (.coreStep 3 clk)
    r.1 = { s with cores := s.cores.set 3 { s.cores.get 3 with pc := 0#32 } } ∧
    bioCoreObs 3 s clk = { pc := 4#32, memAddr? := none, status := .stepped } := by
  have hf1 : bioFetchHalf 3 s.shared (4#32 &&& ~~~1#32) = 0xF06F#16 := by
    simp [bioFetchHalf, bioReadHalf, bioReadWord32, routeAddr, h1]
  have hf2 : bioFetchWord32 3 s.shared (4#32 &&& ~~~1#32) = 0xFFDFF06F#32 := by
    simp [bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, h1]
  have hcb : checkReadBlock (s.cores.get 3) s.shared { quantum := false, clkCount := clk }
      ⟨⟨.JAL .x0 (.int64 (-4))⟩, 4, .x31, .x29, false, false, none⟩ = none := rfl
  have hpc0 : letI : Kraken.Labels := ⟨fun _ => none⟩
      BitVec.setWidth 32 ((Kraken.RISCV.ConstExpr.int64 (-4)).evalBranchTarget (4...8)).toBitVec =
      0#32 := rfl
  simp only [stepSystem, bioCoreObs, stepCore, bioStepMemAddr?, hen, ht, hpw, hpc, hf1, hf2,
    witness_decode_c3jal, hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [bioFifoRdMask, buildKrakenEvalRegs, popMaskedFifos, execBioDatapath,
    execBioDatapathOp, Kraken.RISCV.Operation.interp, evalBioEffects,
    Kraken.RISCV.MachineData.setReg, Kraken.RISCV.Config.rv32imc, Kraken.RISCV.Config.bits,
    Kraken.RISCV.Xlen.bits, Kraken.RISCV.Config.ialign]
  simp [hpc0]

private noncomputable def witnessImemA : Imem :=
  WordMem.loadWords ({} : Imem) 0#10 witnessImem012PhaseA
private noncomputable def witnessImemB : Imem :=
  WordMem.loadWords witnessImemA 0#10 witnessImem012PhaseB
private noncomputable def witnessImem3 : Imem :=
  WordMem.loadWords ({} : Imem) 0#10 witnessImem3Loop

private theorem witness_imA0 : witnessImemA.readWord 0#10 = 0x00100093#32 := rfl
private theorem witness_imB0 : witnessImemB.readWord 0#10 = 0x00200093#32 := rfl
private theorem witness_im30 : witnessImem3.readWord 0#10 = 0x00198993#32 := rfl
private theorem witness_im31 : witnessImem3.readWord 1#10 = 0xFFDFF06F#32 := rfl

private theorem bioObsTrace_append (cid : CoreId) (sys : BioSystem) (evs₁ evs₂ : List BioEvent) :
    bioObsTrace cid sys (evs₁ ++ evs₂) =
      bioObsTrace cid sys evs₁ ++ bioObsTrace cid (runTrace sys evs₁) evs₂ := by
  induction evs₁ generalizing sys with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | coreStep c clk =>
      simp only [List.cons_append, bioObsTrace, runTrace, List.foldl_cons, ih]
      split <;> rfl
    | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ =>
      exact ih (stepSystem sys _).1

private theorem bioObsTrace_hostReload012 (cid : CoreId) (sys : BioSystem)
    (en3 : Bool) (im0 im1 im2 : List (BitVec 32)) :
    bioObsTrace cid sys (hostReload012Evs en3 im0 im1 im2) = [] := rfl

private theorem corePcTrace_ne_nil (cid : CoreId) (sys : BioSystem) (evs : List BioEvent) :
    corePcTrace cid sys evs ≠ [] := by
  cases evs <;> simp [corePcTrace]

private theorem corePcTrace_append (cid : CoreId) (sys : BioSystem) (evs₁ evs₂ : List BioEvent) :
    corePcTrace cid sys (evs₁ ++ evs₂) =
      (corePcTrace cid sys evs₁).dropLast ++ corePcTrace cid (runTrace sys evs₁) evs₂ := by
  induction evs₁ generalizing sys with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, corePcTrace, runTrace, List.foldl_cons,
      List.dropLast_cons_of_ne_nil (corePcTrace_ne_nil cid (stepSystem sys ev).1 rest),
      List.cons_append, ih]

private theorem corePcTrace_hostReload012_dropLast (cid : CoreId) (sys : BioSystem)
    (en3 : Bool) (im0 im1 im2 : List (BitVec 32)) :
    (corePcTrace cid sys (hostReload012Evs en3 im0 im1 im2)).dropLast =
      [(sys.cores.get cid).pc,
       if cid = 3 then (sys.cores.get 3).pc else 0#32,
       if cid = 3 then (sys.cores.get 3).pc else 0#32,
       if cid = 3 then (sys.cores.get 3).pc else 0#32,
       if cid = 3 then (sys.cores.get 3).pc else 0#32] := by
  rcases cid with ⟨n, hn⟩
  cases en3 <;> match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- **Concrete Non-Vacuity Witness (`threePlusOne_nonvacuity_witness`):**
Exhibits a concrete 2-phase Core `0..2` overlay (`ADDI x1, x0, 1; JAL x0, 0` reloaded via
`hostReload012Evs true` to `ADDI x1, x0, 2; JAL x0, 0`) interleaved with a persistent Core `3`
FIFO `3` loop (`ADDI x19, x19, 1; JAL x0, -4`) processing 2 sequential jobs `(v1, v2)` under an
active BDMA `FilterConfig`, proving non-vacuous joint satisfiability of:
1. `threePlusOne_filter_isolation` (`extMem` protected outside `FilterRange`),
2. `hostReload012Evs_preserves_core3_and_loads_012` (Core `3` + FIFO `3` + `filter` untouched),
3. Exact 2-phase × 2-job interleaved execution (Cores `0..2` finish Phase B with `x1 = 2` at PC `4`,
   while Core `3` returns to PC `0` with `[v1 + 1, v2 + 1]` in FIFO `3`),
4. Exact secret-independent CT (`bioObsTrace` and `corePcTrace` identical across ALL 4 cores for
   arbitrary secret payloads `(v1, v2)` vs `(v1', v2')`)! -/
theorem threePlusOne_nonvacuity_witness (v1 v2 v1' v2' : BitVec 32) :
    let sf := runTrace (witnessSys0 v1 v2) witnessInterleavedEvs
    (∀ ev ∈ witnessInterleavedEvs, IsEvent3Plus1 true ev) ∧
    FilterProtectsWord witnessFilterCfg witnessProtectedWidx ∧
    sf.shared.extMem.readWord witnessProtectedWidx = 0#32 ∧
    sf.shared.filter = witnessFilterCfg ∧
    (∀ c : CoreId, c ≠ 3 → (sf.cores.get c).regs.get .x1 = 2#32 ∧ (sf.cores.get c).pc = 4#32) ∧
    (sf.cores.get 3).pc = 0#32 ∧
    (sf.shared.fifos.get 3).entries = [v1 + 1#32, v2 + 1#32] ∧
    (∀ c : CoreId, bioObsTrace c (witnessSys0 v1 v2) witnessInterleavedEvs =
      bioObsTrace c (witnessSys0 v1' v2') witnessInterleavedEvs) ∧
    (∀ c : CoreId, corePcTrace c (witnessSys0 v1 v2) witnessInterleavedEvs =
      corePcTrace c (witnessSys0 v1' v2') witnessInterleavedEvs) := by
  have hEvs31 : ∀ ev ∈ witnessInterleavedEvs, IsEvent3Plus1 true ev := by
    intro ev hev
    simp only [witnessInterleavedEvs, hostReload012Evs, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
  have hNoHost : ∀ ev ∈ witnessInterleavedEvs,
      EventPreservesProtectedExtWord witnessProtectedWidx ev := by
    intro ev hev
    simp only [witnessInterleavedEvs, hostReload012Evs, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals trivial
  obtain ⟨hExtProt, hFltPres⟩ :=
    threePlusOne_filter_isolation (witnessSys0 v1 v2) witnessInterleavedEvs witnessProtectedWidx
      witness_filter_protects hNoHost
  have hRun : ∀ (a b : BitVec 32),
      let sf := runTrace (witnessSys0 a b) witnessInterleavedEvs
      (∀ c : CoreId, c ≠ 3 → (sf.cores.get c).regs.get .x1 = 2#32 ∧ (sf.cores.get c).pc = 4#32) ∧
      (sf.cores.get 3).pc = 0#32 ∧
      (sf.shared.fifos.get 3).entries = [a + 1#32, b + 1#32] ∧
      (∀ c : CoreId, bioObsTrace c (witnessSys0 a b) witnessInterleavedEvs =
        if c = 3 then
          [ { pc := 0#32, memAddr? := none, status := .stepped },
            { pc := 4#32, memAddr? := none, status := .stepped },
            { pc := 0#32, memAddr? := none, status := .stepped },
            { pc := 4#32, memAddr? := none, status := .stepped } ]
        else
          [ { pc := 0#32, memAddr? := none, status := .stepped },
            { pc := 0#32, memAddr? := none, status := .stepped } ]) ∧
      (∀ c : CoreId, corePcTrace c (witnessSys0 a b) witnessInterleavedEvs =
        if c = 0 then
          [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32, 4#32, 4#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32, 4#32]
        else if c = 1 then
          [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32]
        else if c = 2 then
          [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32]
        else
          [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 0#32, 0#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32, 0#32, 0#32]) := by
    intro a b
    let cR : BioCoreState := BioCoreState.reset {}
    let cA : BioCoreState := { cR with pc := 4#32, regs := cR.regs.set .x1 1#32 }
    let cR2 : BioCoreState := cA.reset
    let cB : BioCoreState := { cR2 with pc := 4#32, regs := cR2.regs.set .x1 2#32 }
    let c3_0 : BioCoreState := {}
    let c3_4 : BioCoreState := { c3_0 with pc := 4#32 }
    let f3_0 : BioFifo := { entries := [a, b], lastRead := 0#32 }
    let f3_1 : BioFifo := { entries := [b, a + 1#32], lastRead := a }
    let f3_2 : BioFifo := { entries := [a + 1#32, b + 1#32], lastRead := b }
    let mkSys (cs : Vec4 BioCoreState) (ims : Vec4 Imem) (f3 : BioFifo) : BioSystem :=
      { cores := cs, coreEnabled := ⟨true, true, true, true⟩,
        shared := { fifos := ⟨{}, {}, {}, f3⟩, imems := ims, filter := witnessFilterCfg } }
    let imsA : Vec4 Imem := ⟨witnessImemA, witnessImemA, witnessImemA, witnessImem3⟩
    let imsB : Vec4 Imem := ⟨witnessImemB, witnessImemB, witnessImemB, witnessImem3⟩
    let s5 := mkSys ⟨cR, cR, cR, c3_0⟩ imsA f3_0
    let s6 := mkSys ⟨cA, cR, cR, c3_0⟩ imsA f3_0
    let s7 := mkSys ⟨cA, cR, cR, c3_4⟩ imsA f3_1
    let s8 := mkSys ⟨cA, cA, cR, c3_4⟩ imsA f3_1
    let s9 := mkSys ⟨cA, cA, cR, c3_0⟩ imsA f3_1
    let s10 := mkSys ⟨cA, cA, cA, c3_0⟩ imsA f3_1
    let s15 := mkSys ⟨cR2, cR2, cR2, c3_0⟩ imsB f3_1
    let s16 := mkSys ⟨cR2, cR2, cR2, c3_4⟩ imsB f3_2
    let s17 := mkSys ⟨cB, cR2, cR2, c3_4⟩ imsB f3_2
    let s18 := mkSys ⟨cB, cB, cR2, c3_4⟩ imsB f3_2
    let s19 := mkSys ⟨cB, cB, cR2, c3_0⟩ imsB f3_2
    let s20 := mkSys ⟨cB, cB, cB, c3_0⟩ imsB f3_2
    have hst5 : (stepSystem s5 (.coreStep 0 0#30)).1 = s6 ∧
        bioCoreObs 0 s5 0#30 = { pc := 0#32, memAddr? := none, status := .stepped } :=
      witness_step_addi012 0 0x00100093#32 1#32 (Or.inl ⟨rfl, rfl⟩) s5 0#30 rfl rfl rfl rfl
        witness_imA0
    have hst6 : (stepSystem s6 (.coreStep 3 0#30)).1 = s7 ∧
        bioCoreObs 3 s6 0#30 = { pc := 0#32, memAddr? := none, status := .stepped } :=
      witness_step_core3_addi s6 0#30 a 0#32 [b] (by simp [bioFifoDepth]) rfl rfl rfl rfl
        witness_im30 rfl
    have hst7 : (stepSystem s7 (.coreStep 1 0#30)).1 = s8 ∧
        bioCoreObs 1 s7 0#30 = { pc := 0#32, memAddr? := none, status := .stepped } :=
      witness_step_addi012 1 0x00100093#32 1#32 (Or.inl ⟨rfl, rfl⟩) s7 0#30 rfl rfl rfl rfl
        witness_imA0
    have hst8 : (stepSystem s8 (.coreStep 3 1#30)).1 = s9 ∧
        bioCoreObs 3 s8 1#30 = { pc := 4#32, memAddr? := none, status := .stepped } :=
      witness_step_core3_jal s8 1#30 rfl rfl rfl rfl witness_im31
    have hst9 : (stepSystem s9 (.coreStep 2 0#30)).1 = s10 ∧
        bioCoreObs 2 s9 0#30 = { pc := 0#32, memAddr? := none, status := .stepped } :=
      witness_step_addi012 2 0x00100093#32 1#32 (Or.inl ⟨rfl, rfl⟩) s9 0#30 rfl rfl rfl rfl
        witness_imA0
    have hst15 : (stepSystem s15 (.coreStep 3 2#30)).1 = s16 ∧
        bioCoreObs 3 s15 2#30 = { pc := 0#32, memAddr? := none, status := .stepped } :=
      witness_step_core3_addi s15 2#30 b a [a + 1#32] (by simp [bioFifoDepth]) rfl rfl rfl rfl
        witness_im30 rfl
    have hst16 : (stepSystem s16 (.coreStep 0 1#30)).1 = s17 ∧
        bioCoreObs 0 s16 1#30 = { pc := 0#32, memAddr? := none, status := .stepped } :=
      witness_step_addi012 0 0x00200093#32 2#32 (Or.inr ⟨rfl, rfl⟩) s16 1#30 rfl rfl rfl rfl
        witness_imB0
    have hst17 : (stepSystem s17 (.coreStep 1 1#30)).1 = s18 ∧
        bioCoreObs 1 s17 1#30 = { pc := 0#32, memAddr? := none, status := .stepped } :=
      witness_step_addi012 1 0x00200093#32 2#32 (Or.inr ⟨rfl, rfl⟩) s17 1#30 rfl rfl rfl rfl
        witness_imB0
    have hst18 : (stepSystem s18 (.coreStep 3 3#30)).1 = s19 ∧
        bioCoreObs 3 s18 3#30 = { pc := 4#32, memAddr? := none, status := .stepped } :=
      witness_step_core3_jal s18 3#30 rfl rfl rfl rfl witness_im31
    have hst19 : (stepSystem s19 (.coreStep 2 1#30)).1 = s20 ∧
        bioCoreObs 2 s19 1#30 = { pc := 0#32, memAddr? := none, status := .stepped } :=
      witness_step_addi012 2 0x00200093#32 2#32 (Or.inr ⟨rfl, rfl⟩) s19 1#30 rfl rfl rfl rfl
        witness_imB0
    have hRelA : runTrace (witnessSys0 a b)
        (hostReload012Evs true witnessImem012PhaseA witnessImem012PhaseA witnessImem012PhaseA) =
        s5 := rfl
    have hRunA : runTrace s5
        [.coreStep 0 0#30, .coreStep 3 0#30, .coreStep 1 0#30, .coreStep 3 1#30,
         .coreStep 2 0#30] = s10 := by
      unfold runTrace
      rw [List.foldl_cons, hst5.1, List.foldl_cons, hst6.1, List.foldl_cons, hst7.1,
        List.foldl_cons, hst8.1, List.foldl_cons, hst9.1, List.foldl_nil]
    have hRelB : runTrace s10
        (hostReload012Evs true witnessImem012PhaseB witnessImem012PhaseB witnessImem012PhaseB) =
        s15 := rfl
    have hRunB : runTrace s15
        [.coreStep 3 2#30, .coreStep 0 1#30, .coreStep 1 1#30, .coreStep 3 3#30,
         .coreStep 2 1#30] = s20 := by
      unfold runTrace
      rw [List.foldl_cons, hst15.1, List.foldl_cons, hst16.1, List.foldl_cons, hst17.1,
        List.foldl_cons, hst18.1, List.foldl_cons, hst19.1, List.foldl_nil]
    have hSf : runTrace (witnessSys0 a b) witnessInterleavedEvs = s20 := by
      unfold witnessInterleavedEvs
      rw [runTrace_append, runTrace_append, runTrace_append, hRelA, hRunA, hRelB, hRunB]
    have hObsA : ∀ c : CoreId, bioObsTrace c s5
        [.coreStep 0 0#30, .coreStep 3 0#30, .coreStep 1 0#30, .coreStep 3 1#30,
         .coreStep 2 0#30] =
        if c = 3 then
          [ { pc := 0#32, memAddr? := none, status := .stepped },
            { pc := 4#32, memAddr? := none, status := .stepped } ]
        else [ { pc := 0#32, memAddr? := none, status := .stepped } ] := by
      intro c
      rw [bioObsTrace, hst5.1, bioObsTrace, hst6.1, bioObsTrace, hst7.1, bioObsTrace, hst8.1,
        bioObsTrace, hst9.1, bioObsTrace]
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => simp [hst5.2]
      | 1, _ => simp [hst7.2]
      | 2, _ => simp [hst9.2]
      | 3, _ => simp [hst6.2, hst8.2]
    have hObsB : ∀ c : CoreId, bioObsTrace c s15
        [.coreStep 3 2#30, .coreStep 0 1#30, .coreStep 1 1#30, .coreStep 3 3#30,
         .coreStep 2 1#30] =
        if c = 3 then
          [ { pc := 0#32, memAddr? := none, status := .stepped },
            { pc := 4#32, memAddr? := none, status := .stepped } ]
        else [ { pc := 0#32, memAddr? := none, status := .stepped } ] := by
      intro c
      rw [bioObsTrace, hst15.1, bioObsTrace, hst16.1, bioObsTrace, hst17.1, bioObsTrace, hst18.1,
        bioObsTrace, hst19.1, bioObsTrace]
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => simp [hst16.2]
      | 1, _ => simp [hst17.2]
      | 2, _ => simp [hst19.2]
      | 3, _ => simp [hst15.2, hst18.2]
    have hObsTr : ∀ c : CoreId, bioObsTrace c (witnessSys0 a b) witnessInterleavedEvs =
        if c = 3 then
          [ { pc := 0#32, memAddr? := none, status := .stepped },
            { pc := 4#32, memAddr? := none, status := .stepped },
            { pc := 0#32, memAddr? := none, status := .stepped },
            { pc := 4#32, memAddr? := none, status := .stepped } ]
        else
          [ { pc := 0#32, memAddr? := none, status := .stepped },
            { pc := 0#32, memAddr? := none, status := .stepped } ] := by
      intro c
      unfold witnessInterleavedEvs
      rw [bioObsTrace_append, bioObsTrace_append, bioObsTrace_append,
        runTrace_append, runTrace_append, runTrace_append, hRelA, hRunA, hRelB,
        bioObsTrace_hostReload012, bioObsTrace_hostReload012, hObsA c, hObsB c]
      split <;> rfl
    have hPcA : ∀ c : CoreId, corePcTrace c s5
        [.coreStep 0 0#30, .coreStep 3 0#30, .coreStep 1 0#30, .coreStep 3 1#30,
         .coreStep 2 0#30] =
        [(s5.cores.get c).pc, (s6.cores.get c).pc, (s7.cores.get c).pc,
         (s8.cores.get c).pc, (s9.cores.get c).pc, (s10.cores.get c).pc] := by
      intro c
      rw [corePcTrace, hst5.1, corePcTrace, hst6.1, corePcTrace, hst7.1, corePcTrace, hst8.1,
        corePcTrace, hst9.1, corePcTrace]
    have hPcB : ∀ c : CoreId, corePcTrace c s15
        [.coreStep 3 2#30, .coreStep 0 1#30, .coreStep 1 1#30, .coreStep 3 3#30,
         .coreStep 2 1#30] =
        [(s15.cores.get c).pc, (s16.cores.get c).pc, (s17.cores.get c).pc,
         (s18.cores.get c).pc, (s19.cores.get c).pc, (s20.cores.get c).pc] := by
      intro c
      rw [corePcTrace, hst15.1, corePcTrace, hst16.1, corePcTrace, hst17.1, corePcTrace, hst18.1,
        corePcTrace, hst19.1, corePcTrace]
    have hPcTr : ∀ c : CoreId, corePcTrace c (witnessSys0 a b) witnessInterleavedEvs =
        if c = 0 then
          [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32, 4#32, 4#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32, 4#32]
        else if c = 1 then
          [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32]
        else if c = 2 then
          [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32]
        else
          [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 0#32, 0#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 4#32, 4#32, 4#32, 0#32, 0#32] := by
      intro c
      unfold witnessInterleavedEvs
      rw [corePcTrace_append, corePcTrace_append, corePcTrace_append,
        runTrace_append, runTrace_append, runTrace_append, hRelA, hRunA, hRelB,
        hPcA c, hPcB c, List.dropLast_append_of_ne_nil (corePcTrace_ne_nil _ _ _),
        List.dropLast_append_of_ne_nil (by simp),
        corePcTrace_hostReload012_dropLast, corePcTrace_hostReload012_dropLast]
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    refine ⟨?_, ?_, ?_, hObsTr, hPcTr⟩
    · rw [hSf]
      intro c hc
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl⟩
      | 3, _ => exact absurd rfl hc
    · rw [hSf]
      rfl
    · rw [hSf]
      rfl
  obtain ⟨h012, hpc3, hf3, hObs, hPc⟩ := hRun v1 v2
  obtain ⟨_, _, _, hObs', hPc'⟩ := hRun v1' v2'
  exact ⟨hEvs31, witness_filter_protects, hExtProt, hFltPres, h012, hpc3, hf3,
    fun c => (hObs c).trans (hObs' c).symm,
    fun c => (hPc c).trans (hPc' c).symm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.Dma3Plus1Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.X25519Cluster012Pcs
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.MemLemmas

/-!
# BDMA-Freedom Theorem for `X25519_3Bio` (`BaoWeb3Plus1.X25519Cluster012Base`)

Private-helper module (imported strictly privately by `X25519Cluster012`) discharging
`stepMatchesComm_bdmaBusAddr_none`: zero external BDMA bus traffic (`bdmaBusAddr? = none`) at
every reachable `X25519_3Bio` instruction!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

@[expose] public section

private theorem mergeWordMask_ne_all (w : BitVec 32) (strb : BitVec 4) (hstrb : strb ≠ 0#4) :
    ¬ (mergeWordMask 0#32 w strb = 0#32 ∧ mergeWordMask 0xFFFFFFFF#32 w strb = 0xFFFFFFFF#32) := by
  intro ⟨h0, h1⟩
  have hex : ∃ i : Fin 4, strb.getLsbD i.val = true :=
    Classical.byContradiction fun hall => hstrb <| BitVec.eq_of_getLsbD_eq fun i hi => by
      have hf : strb.getLsbD i = false := Bool.eq_false_iff.mpr fun ht => hall ⟨⟨i, hi⟩, ht⟩
      simpa using hf
  rcases hex with ⟨⟨i, hi⟩, hbit⟩
  have hByte : ∀ (old : BitVec 32),
      (mergeWordMask old w strb).extractLsb' (8 * i) 8 = w.extractLsb' (8 * i) 8 := fun old => by
    unfold mergeWordMask
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      have hb : strb.getLsbD _ = true := hbit
      simp only [hb, ↓reduceIte]
      grind
  have hEq0 := congrArg (fun x : BitVec 32 => x.extractLsb' (8 * i) 8) h0
  have hEq1 := congrArg (fun x : BitVec 32 => x.extractLsb' (8 * i) 8) h1
  rw [hByte 0#32] at hEq0
  rw [hByte 0xFFFFFFFF#32] at hEq1
  have hDiff := hEq0.symm.trans hEq1
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => cases hDiff

private theorem readBioReg_localBase_indep (cid : CoreId) (c : BioCoreState)
    (sh₁ sh₂ : BioSharedState) (env₁ env₂ : BioCoreEnv)
    {r : Kraken.RISCV.Reg} (hr : isLocalBaseReg r = true) :
    readBioReg cid c sh₁ env₁ r = readBioReg cid c sh₂ env₂ r := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x26 | x27 => rfl
  | _ => cases hr

private theorem buildKrakenEvalRegs_get_localBase (cid : CoreId) (c : BioCoreState)
    (sh₁ sh₂ : BioSharedState) (env₁ env₂ : BioCoreEnv) (d : DecodedBioInstr)
    {r : Kraken.RISCV.Reg} (hr : isLocalBaseReg r = true) :
    (buildKrakenEvalRegs cid c sh₁ env₁ d).get r =
      (buildKrakenEvalRegs cid c sh₂ env₂ d).get r := by
  have hRd := readBioReg_localBase_indep cid c sh₁ sh₂ env₁ env₂ hr
  have hNe0 : ∀ a : Kraken.RISCV.Reg, a.toNat ≥ 16 → a = r → r ≠ .x0 := fun a ha heq hx => by
    subst heq
    subst hx
    exact absurd ha (by decide)
  unfold buildKrakenEvalRegs
  dsimp only
  split
  · rename_i h2
    by_cases he2 : d.raddr2 = r
    · have hr0 := hNe0 d.raddr2 h2 he2
      rw [he2, Kraken.RISCV.RegFile.get_set_same _ hr0,
        Kraken.RISCV.RegFile.get_set_same _ hr0, hRd]
    · rw [Kraken.RISCV.RegFile.get_set_of_ne _ he2, Kraken.RISCV.RegFile.get_set_of_ne _ he2]
      split
      · rename_i h1
        by_cases he1 : d.raddr1 = r
        · have hr0 := hNe0 d.raddr1 h1 he1
          rw [he1, Kraken.RISCV.RegFile.get_set_same _ hr0,
            Kraken.RISCV.RegFile.get_set_same _ hr0, hRd]
        · rw [Kraken.RISCV.RegFile.get_set_of_ne _ he1, Kraken.RISCV.RegFile.get_set_of_ne _ he1]
      · rfl
  · split
    · rename_i h1
      by_cases he1 : d.raddr1 = r
      · have hr0 := hNe0 d.raddr1 h1 he1
        rw [he1, Kraken.RISCV.RegFile.get_set_same _ hr0,
          Kraken.RISCV.RegFile.get_set_same _ hr0, hRd]
      · rw [Kraken.RISCV.RegFile.get_set_of_ne _ he1, Kraken.RISCV.RegFile.get_set_of_ne _ he1]
    · rfl

private theorem memExpr_eval_indep (cid : CoreId) (c : BioCoreState)
    (sh₁ sh₂ : BioSharedState) (env₁ env₂ : BioCoreEnv) (d : DecodedBioInstr)
    (me : Kraken.RISCV.MemExpr) (p : Std.Rco Int64) (hb : isLocalBaseReg me.base = true) :
    letI : Kraken.Labels := ⟨fun _ => none⟩
    me.eval (buildKrakenEvalRegs cid c sh₁ env₁ d) p =
      me.eval (buildKrakenEvalRegs cid c sh₂ env₂ d) p := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  unfold Kraken.RISCV.MemExpr.eval
  rw [buildKrakenEvalRegs_get_localBase cid c sh₁ sh₂ env₁ env₂ d hb]

private theorem mem_loadInt_empty_none (addr : BitVec 32) (mw : Kraken.RISCV.MemWidth) :
    _root_.Mem.loadInt (∅ : _root_.Mem 32) addr mw.bytes = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases mw <;> simp [List.range, List.range.loop]

private theorem evalBioEffects_req_read (cid : CoreId) (sh : BioSharedState)
    (addr : BitVec 32) (mw : Kraken.RISCV.MemWidth) (k : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid sh
      (Kraken.require_access .require_read_access addr (BitVec.ofNat 32 mw.bytes) k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem evalBioEffects_req_write (cid : CoreId) (sh : BioSharedState)
    (addr : BitVec 32) (mw : Kraken.RISCV.MemWidth) (k : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid sh
      (Kraken.require_access .require_write_access addr (BitVec.ofNat 32 mw.bytes) k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem checkWriteBlock_ne_event (sh : BioSharedState) (env : BioCoreEnv)
    (rd : Kraken.RISCV.Reg) : checkWriteBlock sh env rd ≠ some .event := by
  cases rd <;> simp [checkWriteBlock]
  all_goals
    try (split <;> intro h <;> cases h)

private theorem checkWriteBlock_congr_fifos {sh₁ sh₂ : BioSharedState} (env : BioCoreEnv)
    (rd : Kraken.RISCV.Reg) (hf : sh₁.fifos = sh₂.fifos) :
    checkWriteBlock sh₁ env rd = checkWriteBlock sh₂ env rd := by
  cases rd <;> simp [checkWriteBlock, hf]

private theorem execBioDatapath_memOp_some {cid : CoreId} {sh : BioSharedState}
    {er : Kraken.RISCV.RegFile 32} {pc32 : BitVec 32} {d : DecodedBioInstr}
    (hMem : (∃ rd src, isMemLoadOp d.instr.op = some (rd, src) ∧ d.rd = some rd) ∨
      (∃ rs2 dst, isMemStoreOp d.instr.op = some (rs2, dst) ∧ d.rd = none)) :
    match execBioDatapath cid sh er pc32 d with
    | none => False
    | some (_, wb?, shM) =>
      shM.fifos = sh.fifos ∧ (∀ rd, d.rd = some rd → wb?.isSome = true) := by
  unfold execBioDatapath execBioDatapathOp
  dsimp only
  letI : Kraken.Labels := ⟨fun _ => none⟩
  rcases hMem with ⟨rd, src, hld, hrd⟩ | ⟨rs2, dst, hst, hrd⟩
  · cases hop : d.instr.op with
    | LB rd' src' | LBU rd' src' =>
      simp only [hop, isMemLoadOp, Option.some.injEq, Prod.mk.injEq] at hld
      rcases hld with ⟨rfl, rfl⟩
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.load, Kraken.RISCV.MachineData.setReg,
        Kraken.RISCV.isAligned, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [evalBioEffects_req_read, mem_loadInt_empty_none]
      simp [evalBioEffects, hrd]
    | LH rd' src' | LHU rd' src' =>
      simp only [hop, isMemLoadOp, Option.some.injEq, Prod.mk.injEq] at hld
      rcases hld with ⟨rfl, rfl⟩
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.load, Kraken.RISCV.MachineData.setReg]
      cases Kraken.RISCV.isAligned .W16 (src'.eval er _)
      · simp [evalBioEffects, execMisalignedFallback, hrd]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_req_read, mem_loadInt_empty_none]
        simp [evalBioEffects, hrd]
    | LW rd' src' =>
      simp only [hop, isMemLoadOp, Option.some.injEq, Prod.mk.injEq] at hld
      rcases hld with ⟨rfl, rfl⟩
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.load, Kraken.RISCV.MachineData.setReg]
      cases Kraken.RISCV.isAligned .W32 (src'.eval er _)
      · simp [evalBioEffects, execMisalignedFallback, hrd]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_req_read, mem_loadInt_empty_none]
        simp [evalBioEffects, hrd]
    | _ => simp [hop, isMemLoadOp] at hld
  · have hWrF : ∀ a w s, (bioWriteMasked cid sh a w s).fifos = sh.fifos := fun a w s => by
      unfold bioWriteMasked
      cases routeAddr sh.filter a <;> rfl
    cases hop : d.instr.op <;> simp [hop, isMemStoreOp] at hst
    · rcases hst with ⟨rfl, rfl⟩
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.store, Kraken.RISCV.isAligned, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [evalBioEffects_req_write, mem_loadInt_empty_none]
      simp [evalBioEffects, bioWriteByte, hWrF, hrd]
    · rename_i rs2' dst'
      rcases hst with ⟨rfl, rfl⟩
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.store]
      cases Kraken.RISCV.isAligned .W16 (dst'.eval er _)
      · simp [evalBioEffects, execMisalignedFallback, bioWriteHalf, hWrF, hrd]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_req_write, mem_loadInt_empty_none]
        simp [evalBioEffects, bioWriteHalf, hWrF, hrd]
    · rename_i rs2' dst'
      rcases hst with ⟨rfl, rfl⟩
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.store]
      cases Kraken.RISCV.isAligned .W32 (dst'.eval er _)
      · simp [evalBioEffects, execMisalignedFallback, bioWriteWord32, hWrF, hrd]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_req_write, mem_loadInt_empty_none]
        simp [evalBioEffects, bioWriteWord32, hWrF, hrd]

private theorem stepCore_memOp_status {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hrb : checkReadBlock c sh env d = none)
    (hMem : (∃ rd src, isMemLoadOp d.instr.op = some (rd, src) ∧ d.rd = some rd) ∨
      (∃ rs2 dst, isMemStoreOp d.instr.op = some (rs2, dst) ∧ d.rd = none)) :
    (stepCore cid c sh env).2.2 ≠ .trapped ∧
    (stepCore cid c sh env).2.2 ≠ .blocked .event ∧
    ((stepCore cid c sh env).2.2 = .stepped → ∀ rd, d.rd = some rd →
      checkWriteBlock (popMaskedFifos sh (bioFifoRdMask d)) env rd = none) := by
  have hDp := execBioDatapath_memOp_some (cid := cid) (sh := popMaskedFifos sh (bioFifoRdMask d))
    (er := buildKrakenEvalRegs cid c sh env d) (pc32 := c.pc &&& ~~~1#32) hMem
  unfold stepCore
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec, hrb]
  cases hdp : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
      (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
  | none =>
    rw [hdp] at hDp
    exact hDp.elim
  | some p =>
    rcases p with ⟨npc, wb?, shM⟩
    rw [hdp] at hDp
    refine ⟨?_, ?_, ?_⟩
    · cases hrd : d.rd with
      | none => exact fun h => nomatch h
      | some rd =>
        cases wb? with
        | none => exact fun h => nomatch h
        | some wdata =>
          dsimp only
          cases checkWriteBlock shM env rd with
          | none => exact fun h => nomatch h
          | some _ => cases hasSideEffectOrVolatileRead d <;> exact fun h => nomatch h
    · cases hrd : d.rd with
      | none => exact fun h => nomatch h
      | some rd =>
        cases wb? with
        | none => exact fun h => nomatch h
        | some wdata =>
          dsimp only
          cases hcw : checkWriteBlock shM env rd with
          | none => exact fun h => nomatch h
          | some r =>
            cases hasSideEffectOrVolatileRead d with
            | true => exact fun h => nomatch h
            | false =>
              intro h
              cases h
              exact checkWriteBlock_ne_event shM env rd hcw
    · intro hst rd hrd
      have hwb := hDp.2 rd hrd
      cases wb? with
      | none => simp at hwb
      | some wdata =>
        simp only [hrd] at hst
        cases hcw : checkWriteBlock shM env rd with
        | none => exact (checkWriteBlock_congr_fifos env rd hDp.1).symm.trans hcw
        | some _ =>
          rw [hcw] at hst
          cases hse : hasSideEffectOrVolatileRead d <;> rw [hse] at hst <;> cases hst

private theorem extMem_step_helpers {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr}
    (hpcLt : (c.pc &&& ~~~1#32).toNat < 0x1000)
    (hpc2Lt : ((c.pc &&& ~~~1#32) + 2#32).toNat < 0x1000)
    (hrb : checkReadBlock c sh env d = none) (em : ExtMem) :
    bioFetchHalf cid { sh with extMem := em } (c.pc &&& ~~~1#32) =
      bioFetchHalf cid sh (c.pc &&& ~~~1#32) ∧
    bioFetchWord32 cid { sh with extMem := em } (c.pc &&& ~~~1#32) =
      bioFetchWord32 cid sh (c.pc &&& ~~~1#32) ∧
    buildKrakenEvalRegs cid c { sh with extMem := em } env d =
      buildKrakenEvalRegs cid c sh env d ∧
    popMaskedFifos { sh with extMem := em } (bioFifoRdMask d) =
      { popMaskedFifos sh (bioFifoRdMask d) with extMem := em } ∧
    checkReadBlock c { sh with extMem := em } env d = none := by
  refine ⟨by
      unfold bioFetchHalf bioReadHalf
      rw [bioReadWord32_of_local_cid cid hpcLt, bioReadWord32_of_local_cid cid hpcLt],
    by
      unfold bioFetchWord32 bioReadHalf
      rw [bioReadWord32_of_local_cid cid hpcLt, bioReadWord32_of_local_cid cid hpcLt,
        bioReadWord32_of_local_cid cid hpc2Lt, bioReadWord32_of_local_cid cid hpc2Lt],
    ?_, by simp [popMaskedFifos], hrb⟩
  have hR : ∀ r, readBioReg cid c { sh with extMem := em } env r = readBioReg cid c sh env r :=
    fun r => by cases r <;> rfl
  simp [buildKrakenEvalRegs, hR]

private theorem stepCore_load_extMem_diff {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr} {rd : Kraken.RISCV.Reg} {src : Kraken.RISCV.MemExpr}
    {a busAddr : BitVec 32}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcLt : (c.pc &&& ~~~1#32).toNat < 0x1000)
    (hpc2Lt : ((c.pc &&& ~~~1#32) + 2#32).toNat < 0x1000)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hrb : checkReadBlock c sh env d = none)
    (hld : isMemLoadOp d.instr.op = some (rd, src))
    (hrd : d.rd = some rd) (hRdOk : isWritableLoadRd rd = true)
    (hCwNone : checkWriteBlock (popMaskedFifos sh (bioFifoRdMask d)) env rd = none)
    (ha : bioStepMemAddr? cid c sh env = some a)
    (hbus : bdmaBusAddr? sh.filter a = some busAddr) :
    let widx := busAddr.extractLsb' 2 30
    let sh0 : BioSharedState := { sh with extMem := WordMem.writeWord sh.extMem widx 0#32 }
    let sh1 : BioSharedState := { sh with extMem := WordMem.writeWord sh.extMem widx 0xFFFFFFFF#32 }
    ¬ ((stepCore cid c sh0 env).1 = (stepCore cid c sh1 env).1 ∧
       (stepCore cid c sh0 env).2.1.fifos = (stepCore cid c sh1 env).2.1.fifos) := by
  intro widx sh0 sh1 ⟨hCEq, hFEq⟩
  have hH := fun em => extMem_step_helpers (cid := cid) hpcLt hpc2Lt hrb em
  have hCw : ∀ em : ExtMem,
      checkWriteBlock { popMaskedFifos sh (bioFifoRdMask d) with extMem := em } env rd = none :=
    fun em => (checkWriteBlock_congr_fifos env rd rfl).trans hCwNone
  have hRdVal : ∀ v : BitVec 32,
      bioReadWord32 cid { popMaskedFifos sh (bioFifoRdMask d) with
        extMem := WordMem.writeWord sh.extMem widx v } a = v := by
    intro v
    unfold bioReadWord32
    unfold bdmaBusAddr? at hbus
    cases hrt : routeAddr sh.filter a with
    | localRam _ | bdmaUnmapped => simp [hrt] at hbus
    | bdmaPeri ba _ | bdmaMem ba _ =>
      simp only [hrt, Option.some.injEq] at hbus
      subst hbus
      have hfEq : (popMaskedFifos sh (bioFifoRdMask d)).filter = sh.filter := rfl
      rw [hfEq, hrt]
      exact WordMem.readWord_writeWord_same sh.extMem widx v
  have hStepW : ∀ v : BitVec 32,
      let shV : BioSharedState := { sh with extMem := WordMem.writeWord sh.extMem widx v }
      let shM : BioSharedState :=
        { popMaskedFifos sh (bioFifoRdMask d) with extMem := WordMem.writeWord sh.extMem widx v }
      let loaded : BitVec 32 :=
        match d.instr.op with
        | .LB _ _ => (bioReadByte cid shM a).signExtend 32
        | .LBU _ _ => (bioReadByte cid shM a).zeroExtend 32
        | .LH _ _ => (bioReadHalf cid shM a).signExtend 32
        | .LHU _ _ => (bioReadHalf cid shM a).zeroExtend 32
        | .LW _ _ => bioReadWord32 cid shM a
        | _ => 0#32
      (stepCore cid c shV env).1.regs = (applyDeviceWrite c shM rd loaded).1.regs ∧
      (stepCore cid c shV env).1.gpioMask = (applyDeviceWrite c shM rd loaded).1.gpioMask ∧
      (stepCore cid c shV env).1.eventMask = (applyDeviceWrite c shM rd loaded).1.eventMask ∧
      (stepCore cid c shV env).2.1.fifos = (applyDeviceWrite c shM rd loaded).2.fifos := by
    intro v shV shM loaded
    let pc32 := c.pc &&& ~~~1#32
    let nextPc32 := (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let p : Std.Rco Int64 :=
      ⟨Int64.ofBitVec (pc32.zeroExtend 64), Int64.ofBitVec (nextPc32.zeroExtend 64)⟩
    have hSetup : ∀ {rd' : Kraken.RISCV.Reg} {src' : Kraken.RISCV.MemExpr},
        (d.instr.op = .LB rd' src' ∨ d.instr.op = .LH rd' src' ∨ d.instr.op = .LW rd' src' ∨
         d.instr.op = .LBU rd' src' ∨ d.instr.op = .LHU rd' src') →
        letI : Kraken.Labels := ⟨fun _ => none⟩
        src'.eval (buildKrakenEvalRegs cid c sh env d) p = a := by
      intro rd' src' hdisj
      have ha0 := ha
      unfold bioStepMemAddr? at ha0
      rw [hnt] at ha0
      simp only [Bool.false_eq_true, ↓reduceIte] at ha0
      rw [hnp] at ha0
      simp only [hdec, hrb] at ha0
      rcases hdisj with hop | hop | hop | hop | hop <;>
        (rw [hop] at ha0
         exact Option.some.inj ha0)
    dsimp only [p, nextPc32] at hSetup
    have hPrep : stepCore cid c shV env =
        match execBioDatapath cid shM (buildKrakenEvalRegs cid c sh env d) pc32 d with
        | none => ({ c with trapped := true }, shV, .trapped)
        | some (nextPc, wbVal?, sharedAfterMem) =>
          match d.rd, wbVal? with
          | some rd0, some wdata =>
            match checkWriteBlock sharedAfterMem env rd0 with
            | none =>
              let (c', sh') := applyDeviceWrite c sharedAfterMem rd0 wdata
              ({ c' with pc := nextPc }, sh', .stepped)
            | some reason =>
              if hasSideEffectOrVolatileRead d then
                ({ c with pendingWb := some { rd := rd0, wdata := wdata, nextPc := nextPc } },
                  sharedAfterMem, .blockedWriteback reason)
              else (c, shV, .blocked reason)
          | _, _ => ({ c with pc := nextPc }, sharedAfterMem, .stepped) := by
      unfold stepCore
      rw [hnt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hnp]
      dsimp only
      rw [(hH _).1, (hH _).2.1, hdec]
      dsimp only
      rw [(hH _).2.2.2.2]
      dsimp only
      rw [(hH _).2.2.1, (hH _).2.2.2.1]
      rfl
    have hCwM : checkWriteBlock shM env rd = none := hCw _
    have hRdNe0 : rd ≠ .x0 := fun h => by
      subst h
      cases hRdOk
    rw [hPrep]
    unfold execBioDatapath execBioDatapathOp
    dsimp only
    letI : Kraken.Labels := ⟨fun _ => none⟩
    cases hop : d.instr.op <;> simp [hop, isMemLoadOp] at hld
    · rename_i rd' src'
      rcases hld with ⟨rfl, rfl⟩
      have haEval := hSetup (Or.inl hop)
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.load, Kraken.RISCV.MachineData.setReg, haEval,
        Kraken.RISCV.isAligned, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [evalBioEffects_req_read, mem_loadInt_empty_none]
      simp [evalBioEffects, isFenceOp, Kraken.RISCV.RegFile.get_set_same _ hRdNe0,
        hrd, hCwM, loaded, hop]
    · rename_i rd' src'
      rcases hld with ⟨rfl, rfl⟩
      have haEval := hSetup (Or.inr (Or.inl hop))
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.load, Kraken.RISCV.MachineData.setReg, haEval]
      cases hal : Kraken.RISCV.isAligned .W16 a
      · simp only [Bool.not_false, ↓reduceIte, evalBioEffects, execMisalignedFallback, haEval]
        simp [hrd, hCwM, loaded, hop]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_req_read, mem_loadInt_empty_none]
        simp [evalBioEffects, isFenceOp, Kraken.RISCV.RegFile.get_set_same _ hRdNe0,
          hrd, hCwM, loaded, hop]
    · rename_i rd' src'
      rcases hld with ⟨rfl, rfl⟩
      have haEval := hSetup (Or.inr (Or.inr (Or.inl hop)))
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.load, Kraken.RISCV.MachineData.setReg, haEval]
      cases hal : Kraken.RISCV.isAligned .W32 a
      · simp only [Bool.not_false, ↓reduceIte, evalBioEffects, execMisalignedFallback, haEval]
        simp [hrd, hCwM, loaded, hop]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_req_read, mem_loadInt_empty_none]
        simp [evalBioEffects, isFenceOp, Kraken.RISCV.RegFile.get_set_same _ hRdNe0,
          hrd, hCwM, loaded, hop]
    · rename_i rd' src'
      rcases hld with ⟨rfl, rfl⟩
      have haEval := hSetup (Or.inr (Or.inr (Or.inr (Or.inl hop))))
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.load, Kraken.RISCV.MachineData.setReg, haEval,
        Kraken.RISCV.isAligned, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [evalBioEffects_req_read, mem_loadInt_empty_none]
      simp [evalBioEffects, isFenceOp, Kraken.RISCV.RegFile.get_set_same _ hRdNe0,
        hrd, hCwM, loaded, hop]
    · rename_i rd' src'
      rcases hld with ⟨rfl, rfl⟩
      have haEval := hSetup (Or.inr (Or.inr (Or.inr (Or.inr hop))))
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.load, Kraken.RISCV.MachineData.setReg, haEval]
      cases hal : Kraken.RISCV.isAligned .W16 a
      · simp only [Bool.not_false, ↓reduceIte, evalBioEffects, execMisalignedFallback, haEval]
        simp [hrd, hCwM, loaded, hop]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_req_read, mem_loadInt_empty_none]
        simp [evalBioEffects, isFenceOp, Kraken.RISCV.RegFile.get_set_same _ hRdNe0,
          hrd, hCwM, loaded, hop]
  have hNeLoaded :
      let shM0 : BioSharedState :=
        { popMaskedFifos sh (bioFifoRdMask d) with extMem := WordMem.writeWord sh.extMem widx 0#32 }
      let shM1 : BioSharedState :=
        { popMaskedFifos sh (bioFifoRdMask d) with
          extMem := WordMem.writeWord sh.extMem widx 0xFFFFFFFF#32 }
      (match d.instr.op with
       | .LB _ _ => (bioReadByte cid shM0 a).signExtend 32
       | .LBU _ _ => (bioReadByte cid shM0 a).zeroExtend 32
       | .LH _ _ => (bioReadHalf cid shM0 a).signExtend 32
       | .LHU _ _ => (bioReadHalf cid shM0 a).zeroExtend 32
       | .LW _ _ => bioReadWord32 cid shM0 a
       | _ => 0#32) ≠
      (match d.instr.op with
       | .LB _ _ => (bioReadByte cid shM1 a).signExtend 32
       | .LBU _ _ => (bioReadByte cid shM1 a).zeroExtend 32
       | .LH _ _ => (bioReadHalf cid shM1 a).signExtend 32
       | .LHU _ _ => (bioReadHalf cid shM1 a).zeroExtend 32
       | .LW _ _ => bioReadWord32 cid shM1 a
       | _ => 0#32) := by
    have h4 : (a.extractLsb' 0 2).toNat < 4 := BitVec.isLt _
    cases hop : d.instr.op <;> simp [hop, isMemLoadOp] at hld
    · simp only [bioReadByte, hRdVal]
      match h : (a.extractLsb' 0 2).toNat, h4 with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide
    · simp only [bioReadHalf, hRdVal]
      cases a.getLsbD 1 <;> decide
    · simp [hRdVal]
    · simp only [bioReadByte, hRdVal]
      match h : (a.extractLsb' 0 2).toNat, h4 with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide
    · simp only [bioReadHalf, hRdVal]
      cases a.getLsbD 1 <;> decide
  have hs0 := hStepW 0#32
  have hs1 := hStepW 0xFFFFFFFF#32
  have hPush : ∀ (f : FifoId) (sA sB : BioSharedState) (w0 w1 : BitVec 32),
      sA.fifos = sB.fifos → (sA.fifos.get f).writable = true →
      (sA.fifos.set f ((sA.fifos.get f).push w0) =
       sB.fifos.set f ((sB.fifos.get f).push w1)) → w0 = w1 := fun f sA sB w0 w1 hf hw heq => by
    have hg := congrArg (fun v : Vec4 BioFifo => (v.get f).entries) heq
    rw [hf] at hw
    simp only [Vec4.get_set_same, BioFifo.push, hf, hw, ↓reduceIte] at hg
    exact List.singleton_inj.mp (List.append_cancel_left hg)
  have hRegAll := congrArg (fun x : BioCoreState => x.regs.get rd) hCEq
  rw [hs0.1, hs1.1] at hRegAll
  have hFifoCase : ∀ (f : FifoId)
      (hRd : rd = match f.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19), False := by
    intro f hRd
    subst hRd
    rw [hs0.2.2.2, hs1.2.2.2] at hFEq
    have hW : ∀ (f' : FifoId),
        (if ((popMaskedFifos sh (bioFifoRdMask d)).fifos.get f').writable then
        none else some (BlockReason.fifoFull f')) = none →
        ((popMaskedFifos sh (bioFifoRdMask d)).fifos.get f').writable = true := fun f' h => by
      cases hw : ((popMaskedFifos sh (bioFifoRdMask d)).fifos.get f').writable
      · simp [hw] at h
      · rfl
    rcases f with ⟨_ | _ | _ | _ | _, hfn⟩
    · exact hNeLoaded (hPush 0 _ _ _ _ rfl (hW 0 hCwNone) hFEq)
    · exact hNeLoaded (hPush 1 _ _ _ _ rfl (hW 1 hCwNone) hFEq)
    · exact hNeLoaded (hPush 2 _ _ _ _ rfl (hW 2 hCwNone) hFEq)
    · exact hNeLoaded (hPush 3 _ _ _ _ rfl (hW 3 hCwNone) hFEq)
    · omega
  cases rd with
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    exact hNeLoaded hRegAll
  | x16 => exact hFifoCase 0 rfl
  | x17 => exact hFifoCase 1 rfl
  | x18 => exact hFifoCase 2 rfl
  | x19 => exact hFifoCase 3 rfl
  | x26 =>
    have hG := congrArg BioCoreState.gpioMask hCEq
    rw [hs0.2.1, hs1.2.1] at hG
    exact hNeLoaded hG
  | x27 =>
    have hE := congrArg BioCoreState.eventMask hCEq
    rw [hs0.2.2.1, hs1.2.2.1] at hE
    exact hNeLoaded hE
  | _ => cases hRdOk

private theorem stepCore_store_extMem_diff {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr} {rs2 : Kraken.RISCV.Reg} {dst : Kraken.RISCV.MemExpr}
    {a busAddr : BitVec 32}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcLt : (c.pc &&& ~~~1#32).toNat < 0x1000)
    (hpc2Lt : ((c.pc &&& ~~~1#32) + 2#32).toNat < 0x1000)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hrb : checkReadBlock c sh env d = none)
    (hst : isMemStoreOp d.instr.op = some (rs2, dst)) (hrd : d.rd = none)
    (ha : bioStepMemAddr? cid c sh env = some a)
    (hbus : bdmaBusAddr? sh.filter a = some busAddr) :
    let widx := busAddr.extractLsb' 2 30
    let sh0 : BioSharedState := { sh with extMem := WordMem.writeWord sh.extMem widx 0#32 }
    let sh1 : BioSharedState := { sh with extMem := WordMem.writeWord sh.extMem widx 0xFFFFFFFF#32 }
    ¬ ((stepCore cid c sh0 env).2.1.extMem = sh0.extMem ∧
       (stepCore cid c sh1 env).2.1.extMem = sh1.extMem) := by
  intro widx sh0 sh1 ⟨he0, he1⟩
  have hH := fun em => extMem_step_helpers (cid := cid) hpcLt hpc2Lt hrb em
  have hWr : ∀ (v w : BitVec 32) (strb : BitVec 4), strb ≠ 0#4 →
      (bioWriteMasked cid { popMaskedFifos sh (bioFifoRdMask d) with
          extMem := WordMem.writeWord sh.extMem widx v } a w strb).extMem.readWord widx =
        mergeWordMask v w strb := by
    intro v w strb hnz
    unfold bioWriteMasked
    unfold bdmaBusAddr? at hbus
    cases hrt : routeAddr sh.filter a with
    | localRam _ | bdmaUnmapped => simp [hrt] at hbus
    | bdmaPeri ba _ | bdmaMem ba _ =>
      simp only [hrt, Option.some.injEq] at hbus
      subst hbus
      have hfEq : (popMaskedFifos sh (bioFifoRdMask d)).filter = sh.filter := rfl
      rw [hfEq, hrt]
      dsimp only
      unfold WordMem.writeMasked
      have hbf : (strb == 0#4) = false := beq_eq_false_iff_ne.mpr hnz
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [WordMem.readWord_writeWord_same, WordMem.readWord_writeWord_same]
  let er := buildKrakenEvalRegs cid c sh env d
  let pc32 := c.pc &&& ~~~1#32
  let nextPc32 := (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32
  let p : Std.Rco Int64 :=
    ⟨Int64.ofBitVec (pc32.zeroExtend 64), Int64.ofBitVec (nextPc32.zeroExtend 64)⟩
  have hSetup : ∀ {rs2' : Kraken.RISCV.Reg} {dst' : Kraken.RISCV.MemExpr},
      (d.instr.op = .SB rs2' dst' ∨ d.instr.op = .SH rs2' dst' ∨ d.instr.op = .SW rs2' dst') →
      letI : Kraken.Labels := ⟨fun _ => none⟩
      dst'.eval er p = a := by
    intro rs2' dst' hdisj
    have ha0 := ha
    unfold bioStepMemAddr? at ha0
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec, hrb] at ha0
    rcases hdisj with hop | hop | hop <;> (rw [hop] at ha0; exact Option.some.inj ha0)
  dsimp only [p, nextPc32] at hSetup
  have hPrep : ∀ v : BitVec 32,
      let shV : BioSharedState := { sh with extMem := WordMem.writeWord sh.extMem widx v }
      let shM : BioSharedState :=
        { popMaskedFifos sh (bioFifoRdMask d) with extMem := WordMem.writeWord sh.extMem widx v }
      stepCore cid c shV env =
        match execBioDatapath cid shM er pc32 d with
        | none => ({ c with trapped := true }, shV, .trapped)
        | some (nextPc, _, sharedAfterMem) =>
          ({ c with pc := nextPc }, sharedAfterMem, .stepped) := by
    intro v shV shM
    unfold stepCore
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp]
    rw [(hH _).1, (hH _).2.1, hdec]
    dsimp only
    rw [(hH _).2.2.2.2]
    dsimp only
    rw [(hH _).2.2.1, (hH _).2.2.2.1]
    cases execBioDatapath cid shM er pc32 d with
    | none => rfl
    | some q =>
      rcases q with ⟨_, _, _⟩
      simp [hrd]
  have hRun : ∃ w strb, strb ≠ 0#4 ∧
      ∀ v : BitVec 32,
        let shV : BioSharedState := { sh with extMem := WordMem.writeWord sh.extMem widx v }
        (stepCore cid c shV env).2.1.extMem.readWord widx = mergeWordMask v w strb := by
    cases hop : d.instr.op <;> simp [hop, isMemStoreOp] at hst
    · rename_i rs2' dst'
      rcases hst with ⟨rfl, rfl⟩
      have haEval := hSetup (Or.inl hop)
      have hnzB : (1#4 <<< (a.extractLsb' 0 2).toNat) ≠ 0#4 := by
        have h4 : (a.extractLsb' 0 2).toNat < 4 := BitVec.isLt _
        match h : (a.extractLsb' 0 2).toNat, h4 with
        | 0, _ | 1, _ | 2, _ | 3, _ => decide
      let b8 := (er.get rs2').setWidth 8
      refine ⟨b8 ++ (b8 ++ (b8 ++ b8)), 1#4 <<< (a.extractLsb' 0 2).toNat, hnzB, fun v => ?_⟩
      intro shV
      rw [hPrep v]
      unfold execBioDatapath execBioDatapathOp
      dsimp only
      rw [hop]
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.store, haEval, Kraken.RISCV.isAligned, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [evalBioEffects_req_write, mem_loadInt_empty_none]
      simp only [evalBioEffects, bioWriteByte, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
      exact hWr v (b8 ++ (b8 ++ (b8 ++ b8))) (1#4 <<< (a.extractLsb' 0 2).toNat) hnzB
    · rename_i rs2' dst'
      rcases hst with ⟨rfl, rfl⟩
      have haEval := hSetup (Or.inr (Or.inl hop))
      have hnzH : (if a.getLsbD 1 then 0b1100#4 else 0b0011#4) ≠ 0#4 := by
        cases a.getLsbD 1 <;> decide
      cases hal : Kraken.RISCV.isAligned .W16 a
      · let b16 := (er.get rs2').extractLsb' 0 16
        refine ⟨b16 ++ b16, if a.getLsbD 1 then 0b1100#4 else 0b0011#4, hnzH, fun v => ?_⟩
        intro shV
        rw [hPrep v]
        unfold execBioDatapath execBioDatapathOp
        dsimp only
        rw [hop]
        dsimp only [Kraken.RISCV.Operation.interp]
        simp only [Kraken.RISCV.MachineData.store, haEval, hal, Bool.not_false, ↓reduceIte,
          evalBioEffects, execMisalignedFallback, bioWriteHalf]
        exact hWr v (b16 ++ b16) _ hnzH
      · let b16 := (er.get rs2').setWidth 16
        refine ⟨b16 ++ b16, if a.getLsbD 1 then 0b1100#4 else 0b0011#4, hnzH, fun v => ?_⟩
        intro shV
        rw [hPrep v]
        unfold execBioDatapath execBioDatapathOp
        dsimp only
        rw [hop]
        dsimp only [Kraken.RISCV.Operation.interp]
        simp only [Kraken.RISCV.MachineData.store, haEval, hal, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
        rw [evalBioEffects_req_write, mem_loadInt_empty_none]
        simp only [evalBioEffects, bioWriteHalf, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
        exact hWr v (b16 ++ b16) _ hnzH
    · rename_i rs2' dst'
      rcases hst with ⟨rfl, rfl⟩
      have haEval := hSetup (Or.inr (Or.inr hop))
      refine ⟨er.get rs2', 0b1111#4, by decide, fun v => ?_⟩
      intro shV
      rw [hPrep v]
      unfold execBioDatapath execBioDatapathOp
      dsimp only
      rw [hop]
      dsimp only [Kraken.RISCV.Operation.interp]
      simp only [Kraken.RISCV.MachineData.store, haEval]
      cases hal : Kraken.RISCV.isAligned .W32 a
      · simp only [Bool.not_false, ↓reduceIte, evalBioEffects, execMisalignedFallback,
          haEval, bioWriteWord32]
        exact hWr v (er.get rs2') 0b1111#4 (by decide)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_req_write, mem_loadInt_empty_none]
        simp only [evalBioEffects, bioWriteWord32, BitVec.setWidth_eq]
        exact hWr v (er.get rs2') 0b1111#4 (by decide)
  obtain ⟨w, strb, hnz, hAll⟩ := hRun
  have hm0 : mergeWordMask 0#32 w strb = 0#32 := by
    rw [← hAll 0#32, he0, WordMem.readWord_writeWord_same]
  have hm1 : mergeWordMask 0xFFFFFFFF#32 w strb = 0xFFFFFFFF#32 := by
    rw [← hAll 0xFFFFFFFF#32, he1, WordMem.readWord_writeWord_same]
  exact mergeWordMask_ne_all w strb hnz ⟨hm0, hm1⟩

private theorem checkReadBlock_setFifo_singleton {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr} (fid : FifoId) (v : BitVec 32)
    (hNoEv : bioEventRd d = false) (hrb : checkReadBlock c sh env d = none) :
    checkReadBlock c { sh with fifos := sh.fifos.set fid { entries := [v] } } env d = none := by
  unfold checkReadBlock at hrb ⊢
  rw [hNoEv] at hrb ⊢
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrb ⊢
  have hfe0 : firstEmptyFifo sh (bioFifoRdMask d) = none := by
    cases h1 : firstEmptyFifo sh (bioFifoRdMask d)
    · rfl
    · rw [h1] at hrb
      split at hrb <;> cases hrb
  have hfe1 : firstEmptyFifo { sh with fifos := sh.fifos.set fid { entries := [v] } }
      (bioFifoRdMask d) = none := by
    have hGet : ∀ i : FifoId,
        ((sh.fifos.set fid { entries := [v] }).get i).readable = false →
          (sh.fifos.get i).readable = false := by
      intro i hi
      by_cases hif : i = fid
      · subst hif
        simp [Vec4.get_set_same, BioFifo.readable] at hi
      · rwa [Vec4.get_set_of_ne _ (Ne.symm hif)] at hi
    unfold firstEmptyFifo at hfe0 ⊢
    have hNone : ∀ i : FifoId,
        ((bioFifoRdMask d).getLsbD i.val && !(sh.fifos.get i).readable) = false := by
      have hc : ∀ (b0 b1 b2 b3 : Bool),
          (if b0 then some (0 : FifoId) else if b1 then some 1
           else if b2 then some 2 else if b3 then some 3 else none) = none →
          b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false := by
        intro b0 b1 b2 b3 h
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at h ⊢
      have ⟨c0, c1, c2, c3⟩ := hc _ _ _ _ hfe0
      intro i
      rcases i with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact c0
      | 1, _ => exact c1
      | 2, _ => exact c2
      | 3, _ => exact c3
    have hNew : ∀ i : FifoId,
        ((bioFifoRdMask d).getLsbD i.val &&
          !((sh.fifos.set fid { entries := [v] }).get i).readable) = false := fun i => by
      cases hb : (bioFifoRdMask d).getLsbD i.val
      · rfl
      · cases hr : ((sh.fifos.set fid { entries := [v] }).get i).readable
        · have h0 := hNone i
          rw [hb, hGet i hr] at h0
          cases h0
        · rfl
    have h0 := hNew ⟨0, by decide⟩
    have h1 := hNew ⟨1, by decide⟩
    have h2 := hNew ⟨2, by decide⟩
    have h3 := hNew ⟨3, by decide⟩
    dsimp only at h0 h1 h2 h3
    change (if ((bioFifoRdMask d).getLsbD 0 &&
        !((sh.fifos.set fid { entries := [v] }).get ⟨0, by decide⟩).readable) then
        some (⟨0, by decide⟩ : FifoId)
      else if ((bioFifoRdMask d).getLsbD 1 &&
        !((sh.fifos.set fid { entries := [v] }).get ⟨1, by decide⟩).readable) then
        some ⟨1, by decide⟩
      else if ((bioFifoRdMask d).getLsbD 2 &&
        !((sh.fifos.set fid { entries := [v] }).get ⟨2, by decide⟩).readable) then
        some ⟨2, by decide⟩
      else if ((bioFifoRdMask d).getLsbD 3 &&
        !((sh.fifos.set fid { entries := [v] }).get ⟨3, by decide⟩).readable) then
        some ⟨3, by decide⟩
      else none) = none
    rw [h0, h1, h2, h3]
    rfl
  rw [hfe0] at hrb
  rw [hfe1]
  exact hrb

theorem stepMatchesComm_bdmaBusAddr_none {ci : CoreImg} {cid : CoreId}
    {c c' : BioCoreState} {im im' : Imem} {ev : CommEvent} {sh : BioSharedState}
    {clk : BitVec 30} {allowSet allowClr : Bool} {evSetPc : Nat}
    (hTB2 : ci.textBytes + 2 ≤ 0x1000)
    (hPcOk : checkPcMemAndEv ci allowSet allowClr evSetPc c.pc = true)
    (him : sh.imems.get cid = im)
    (hst : StepMatchesComm ci cid c im c' im' ev) :
    (bioStepMemAddr? cid c sh { quantum := false, clkCount := clk }).bind
      (bdmaBusAddr? sh.filter) = none := by
  cases ha : bioStepMemAddr? cid c sh { quantum := false, clkCount := clk } with
  | none => rfl
  | some a =>
    dsimp only [Option.bind]
    cases hbus : bdmaBusAddr? sh.filter a with
    | none => rfl
    | some busAddr =>
      exfalso
      have hnt := hst.2.2.1
      have hnp := hst.2.2.2.1
      unfold checkPcMemAndEv at hPcOk
      simp only [Bool.and_eq_true] at hPcOk
      have hin := hPcOk.1
      have hMeta := hPcOk.2
      have hDecEq := decode_of_pcInText (him ▸ hst.1) hin
      have hInB := hin
      simp only [pcInText, Bool.and_eq_true, decide_eq_true_eq] at hInB
      have hpcEven : c.pc &&& ~~~1#32 = c.pc := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (~~~(1#32 : BitVec 32)).toNat = 2 ^ 32 - 2 := by decide
        have h2 : c.pc.toNat % 2 = 0 := hInB.1.2
        grind
      have hpcLt : (c.pc &&& ~~~1#32).toNat < 0x1000 := by
        rw [hpcEven]
        omega
      have hpc2Lt : ((c.pc &&& ~~~1#32) + 2#32).toNat < 0x1000 := by
        rw [hpcEven]
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have ha' := ha
      unfold bioStepMemAddr? at ha'
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp] at ha'
      cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none =>
        rw [hdec] at ha'
        cases ha'
      | some d =>
        rw [hdec] at ha'
        dsimp only at ha'
        cases hrb : checkReadBlock c sh { quantum := false, clkCount := clk } d with
        | some _ =>
          rw [hrb] at ha'
          cases ha'
        | none =>
          rw [hrb] at ha'
          dsimp only at ha'
          rw [← hDecEq, hdec] at hMeta
          simp only [Bool.and_eq_true] at hMeta
          have hMemInfo :
              bioEventRd d = false ∧
              ((∃ rd src, isMemLoadOp d.instr.op = some (rd, src) ∧ d.rd = some rd ∧
                isLocalBaseReg src.base = true ∧ isWritableLoadRd rd = true) ∨
              (∃ rs2 dst, isMemStoreOp d.instr.op = some (rs2, dst) ∧ d.rd = none ∧
                isLocalBaseReg dst.base = true)) := by
            cases hld : isMemLoadOp d.instr.op with
            | some p =>
              rcases p with ⟨rd, src⟩
              have hm := hMeta.1.1.1
              simp only [hld, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hm
              exact ⟨hm.2.1.1, Or.inl ⟨rd, src, rfl, hm.1.1.1, hm.1.1.2, hm.1.2⟩⟩
            | none =>
              cases hstOp : isMemStoreOp d.instr.op with
              | some p =>
                rcases p with ⟨rs2, dst⟩
                have hm := hMeta.1.1.2
                simp only [hstOp, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hm
                exact ⟨hm.2.1.1, Or.inr ⟨rs2, dst, rfl, hm.1.1, hm.1.2⟩⟩
              | none =>
                cases hop : d.instr.op <;> simp [hop, isMemLoadOp, isMemStoreOp] at hld hstOp ha'
          rcases hMemInfo with ⟨hNoEv, hMem⟩
          have hMemSimple : (∃ rd src, isMemLoadOp d.instr.op = some (rd, src) ∧ d.rd = some rd) ∨
              (∃ rs2 dst, isMemStoreOp d.instr.op = some (rs2, dst) ∧ d.rd = none) :=
            hMem.elim (fun ⟨rd, src, h1, h2, _, _⟩ => Or.inl ⟨rd, src, h1, h2⟩)
              (fun ⟨rs2, dst, h1, h2, _⟩ => Or.inr ⟨rs2, dst, h1, h2⟩)
          have hDecSh : ∀ shP : BioSharedState, shP.imems = sh.imems →
              bioDecode (bioFetchHalf cid shP (c.pc &&& ~~~1#32))
                (bioFetchWord32 cid shP (c.pc &&& ~~~1#32)) = some d := fun shP himP => by
            have h1 : bioFetchHalf cid shP (c.pc &&& ~~~1#32) =
                bioFetchHalf cid sh (c.pc &&& ~~~1#32) := by
              unfold bioFetchHalf bioReadHalf
              rw [bioReadWord32_of_local_cid cid hpcLt, bioReadWord32_of_local_cid cid hpcLt, himP]
            have h2 : bioFetchWord32 cid shP (c.pc &&& ~~~1#32) =
                bioFetchWord32 cid sh (c.pc &&& ~~~1#32) := by
              unfold bioFetchWord32 bioReadHalf
              rw [bioReadWord32_of_local_cid cid hpcLt, bioReadWord32_of_local_cid cid hpcLt,
                bioReadWord32_of_local_cid cid hpc2Lt, bioReadWord32_of_local_cid cid hpc2Lt, himP]
            rw [h1, h2]
            exact hdec
          have hAddrSh : ∀ (shP : BioSharedState) (clk' : BitVec 30),
              shP.imems = sh.imems →
              checkReadBlock c shP { quantum := false, clkCount := clk' } d = none →
              bioStepMemAddr? cid c shP { quantum := false, clkCount := clk' } = some a := by
            intro shP clk' himP hrbP
            unfold bioStepMemAddr? at ha ⊢
            simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDecSh shP himP, hrbP]
            simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec, hrb] at ha
            rcases hMem with ⟨rd, src, hld, _, hb, _⟩ | ⟨rs2, dst, hstOp, _, hb⟩
            · cases hop : d.instr.op <;> simp [hop, isMemLoadOp] at hld
              all_goals
                rename_i _ src'
                rcases hld with ⟨rfl, rfl⟩
                simp only [hop] at ha ⊢
                rw [memExpr_eval_indep cid c shP sh _ _ d src' _ hb]
                exact ha
            · cases hop : d.instr.op <;> simp [hop, isMemStoreOp] at hstOp
              all_goals
                rename_i _ dst'
                rcases hstOp with ⟨rfl, rfl⟩
                simp only [hop] at ha ⊢
                rw [memExpr_eval_indep cid c shP sh _ _ d dst' _ hb]
                exact ha
          have hBuildOk : ∃ (shP : BioSharedState) (clk' : BitVec 30),
              shP.imems = sh.imems ∧ shP.filter = sh.filter ∧
              checkReadBlock c shP { quantum := false, clkCount := clk' } d = none ∧
              (stepCore cid c shP { quantum := false, clkCount := clk' }).2.2 = .stepped ∧
              let widx := busAddr.extractLsb' 2 30
              let sh0 : BioSharedState :=
                { shP with extMem := WordMem.writeWord shP.extMem widx 0#32 }
              let sh1 : BioSharedState :=
                { shP with extMem := WordMem.writeWord shP.extMem widx 0xFFFFFFFF#32 }
              (stepCore cid c sh0 { quantum := false, clkCount := clk' }).1 =
                (stepCore cid c sh1 { quantum := false, clkCount := clk' }).1 ∧
              (stepCore cid c sh0 { quantum := false, clkCount := clk' }).2.1.fifos =
                (stepCore cid c sh1 { quantum := false, clkCount := clk' }).2.1.fifos ∧
              (stepCore cid c sh0 { quantum := false, clkCount := clk' }).2.1.extMem = sh0.extMem ∧
              (stepCore cid c sh1 { quantum := false, clkCount := clk' }).2.1.extMem =
                sh1.extMem := by
            cases ev with
            | «local» =>
              have hS := hst.2.2.2.2.2.2.2
              refine ⟨sh, clk, rfl, rfl, hrb, by rw [hS sh clk him], ?_⟩
              intro widx sh0 sh1
              rw [hS sh0 clk him, hS sh1 clk him]
              exact ⟨rfl, rfl, rfl, rfl⟩
            | push fid _ =>
              have hS := hst.2.2.2.2.2.2.2.2
              let shW : BioSharedState :=
                { sh with fifos := sh.fifos.set fid { entries := [0#32] } }
              have hWr : (shW.fifos.get fid).writable = true := by
                simp [shW, Vec4.get_set_same, BioFifo.writable, bioFifoDepth]
              refine ⟨shW, clk, rfl, rfl, checkReadBlock_setFifo_singleton fid 0#32 hNoEv hrb,
                by rw [(hS shW clk him).2 hWr], ?_⟩
              intro widx sh0 sh1
              rw [(hS sh0 clk him).2 hWr, (hS sh1 clk him).2 hWr]
              exact ⟨rfl, rfl, rfl, rfl⟩
            | pop fid val =>
              have hS := hst.2.2.2.2.2.2.2.2
              let shP : BioSharedState := { sh with fifos := sh.fifos.set fid { entries := [val] } }
              have hEnt : (shP.fifos.get fid).entries = val :: [] := by
                simp [shP, Vec4.get_set_same]
              refine ⟨shP, clk, rfl, rfl, checkReadBlock_setFifo_singleton fid val hNoEv hrb,
                by rw [(hS shP clk him).2 [] hEnt], ?_⟩
              intro widx sh0 sh1
              rw [(hS sh0 clk him).2 [] hEnt, (hS sh1 clk him).2 [] hEnt]
              exact ⟨rfl, rfl, rfl, rfl⟩
            | setEv _ | clrEv _ =>
              have hS := hst.2.2.2.2.2.2.2.2
              refine ⟨sh, clk, rfl, rfl, hrb, by rw [hS sh clk him], ?_⟩
              intro widx sh0 sh1
              rw [hS sh0 clk him, hS sh1 clk him]
              exact ⟨rfl, rfl, rfl, rfl⟩
            | waitEv m _ =>
              exfalso
              let shZ : BioSharedState := { sh with eventBits := 0#24, fifoEvents := {} }
              have hEvZ : evalFifoEventBits shZ.fifos {} = 0#8 := by simp [evalFifoEventBits]
              have hagg : shZ.aggregatedEvents = 0#32 := by
                unfold BioSharedState.aggregatedEvents
                change evalFifoEventBits shZ.fifos {} ++ 0#24 = 0#32
                rw [hEvZ]
                rfl
              have hBlk := congrArg (fun x => x.2.2)
                ((hst.2.2.2.2.2.2.2.2.2 shZ clk him).1 (by rw [hagg, BitVec.and_zero]))
              have hrbZ : checkReadBlock c shZ { quantum := false, clkCount := clk } d = none := by
                have hrb0 := hrb
                unfold checkReadBlock at hrb0 ⊢
                rw [hNoEv] at hrb0 ⊢
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrb0 ⊢
                exact hrb0
              exact (stepCore_memOp_status hnt hnp (hDecSh shZ rfl) hrbZ hMemSimple).2.1 hBlk
            | readClk obs =>
              have hS := hst.2.2.2.2.2.2.2.2
              have hrbO : checkReadBlock c sh { quantum := false, clkCount := obs } d = none := by
                unfold checkReadBlock at hrb ⊢
                exact hrb
              refine ⟨sh, obs, rfl, rfl, hrbO, by rw [hS sh him], ?_⟩
              intro widx sh0 sh1
              have h0 := hS sh0 him
              have h1 := hS sh1 him
              rw [h0, h1]
              exact ⟨rfl, rfl, rfl, rfl⟩
            | halt =>
              exfalso
              have hTr := congrArg (fun x => x.2.2) (hst.2.2.2.2.2.2.2 sh clk him)
              exact (stepCore_memOp_status hnt hnp hdec hrb hMemSimple).1 hTr
          obtain ⟨shP, clk', himP, hfltP, hrbP, hStP, hCEq, hFEq, hE0, hE1⟩ := hBuildOk
          have hdecP := hDecSh shP himP
          have haP := hAddrSh shP clk' himP hrbP
          have hbusP : bdmaBusAddr? shP.filter a = some busAddr := hfltP.symm ▸ hbus
          rcases hMem with ⟨rd, src, hld, hrd, _, hRdOk⟩ | ⟨rs2, dst, hstOp, hrd, _⟩
          · have hCwNone :=
              (stepCore_memOp_status hnt hnp hdecP hrbP hMemSimple).2.2 hStP rd hrd
            exact stepCore_load_extMem_diff hnt hnp hpcLt hpc2Lt hdecP hrbP hld hrd hRdOk hCwNone
              haP hbusP ⟨hCEq, hFEq⟩
          · exact stepCore_store_extMem_diff hnt hnp hpcLt hpc2Lt hdecP hrbP hstOp hrd haP hbusP
              ⟨hE0, hE1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

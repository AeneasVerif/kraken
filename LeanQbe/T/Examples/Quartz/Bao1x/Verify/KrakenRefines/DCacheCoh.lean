/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInv
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Write-Through DCache–DBus Coherence & Tag-Uniqueness Preservation
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DCacheCoh`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) 1-step preservation of `DCacheMemCoherent ... true`
(full-word M2 stores, shielding `SyncRamStep` RDW via `DataCache` collision detection)
and 4-way DCache tag uniqueness across live `CoreBusStep`:
1. **`DCacheBusInv`:** Clean DCache–`DbusAxi`–`Bao1xBusEnvState` coupling invariant
   bundling `DCacheMemCoherent ... true`, 4-way tag uniqueness, `env.awPending = false`,
   zero-skid `m2s.valid = 0#1`, `pendingWrites = bValid`, `dcacheTags` pipeline-read
   coherence, and the 5-phase refill coupling (`Idle` / `Queued` / `Beat0InEnv` /
   `Streaming` / `Beat7InRsp`).
2. **`dcacheBusInv_of_cleanEntry`:** `Bao1xCleanCoreEntry → DCacheBusInv`.
3. **`dcacheBusInv_preserve`:** 1-step preservation of `DCacheBusInv` across live
   `CoreBusStep` (directly supplying both `DCacheMemCoherent ... true` and `hDcTagUniq'`
   for `PipeInv.pipeGhostInv_preserve_bareMMode`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs DatapathIsaSpecs CoreStageSpecs
  CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs Rv32DatapathRef
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete CoreInvPreservation CoreRefinesStep

/-! ## 0. Address, Word-Memory, One-Hot & RDW-Shielding Helpers -/

/-- 32-byte-aligned DCache line base address (`pa[31:5] ++ 0#5`). -/
@[expose] def dcLineBase (pa : BitVec 32) : BitVec 32 :=
  BitVec.cast (by decide : 27 + 5 = 32) (pa.extractLsb' 5 27 ++ 0#5)

/-- 4-byte-aligned word address of beat `b` (`0..7`) within `pa`'s 32-byte cache line. -/
@[expose] def dcBeatAddr (pa : BitVec 32) (b : Nat) : BitVec 32 :=
  BitVec.cast (by decide : 27 + 3 + 2 = 32)
    ((pa.extractLsb' 5 27 ++ BitVec.ofNat 3 b) ++ 0#2)

theorem dcLineBase_wordAlign32 (pa : BitVec 32) :
    wordAlign32 (dcLineBase pa) = dcLineBase pa := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordAlign32, dcLineBase, BitVec.getLsbD_and, BitVec.getLsbD_cast,
    BitVec.getLsbD_append]
  by_cases h2 : i < 2
  · simp [show i < 5 by omega]
  · have h32 : ∀ j : Fin 32, (0xfffffffc : Nat).testBit j.val = decide (2 ≤ j.val) := by decide
    have hmask : (0xfffffffc#32 : BitVec 32).getLsbD i = true := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      simpa [show 2 ≤ i by omega] using h32 ⟨i, hi⟩
    simp [hmask]

theorem dcBeatAddr_zero (pa : BitVec 32) : dcBeatAddr pa 0 = dcLineBase pa := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [dcBeatAddr, dcLineBase, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  by_cases h2 : i < 2
  · simp [h2, show i < 5 by omega]
  · by_cases h5 : i < 5
    · simp [h2, h5, show i - 2 < 3 by omega]
    · simp [h2, h5, show ¬(i - 2 < 3) by omega, show i - 2 - 3 = i - 5 by omega]

private theorem nat_shiftLeft_or_eq_add (x : Nat) : ∀ (m y : Nat), y < 2 ^ m →
    (x * 2 ^ m ||| y) = x * 2 ^ m + y
  | 0, y, hy => by have hy0 : y = 0 := (by omega); subst hy0; simp [Nat.or_zero]
  | m + 1, y, hy => by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have ih := nat_shiftLeft_or_eq_add x m (y / 2) (by omega)
    apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.pow_succ,
        ← Nat.mul_assoc]
      simp [show (x * 2 ^ m * 2) % 2 = 0 by omega, show (x * 2 ^ m * 2 + y) % 2 = y % 2 by omega]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.pow_succ,
        ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2),
        show (x * 2 ^ m * 2 + y) / 2 = x * 2 ^ m + y / 2 by omega, ← ih, Nat.testBit_or]

private theorem bv_append_toNat_eq {n m : Nat} (a : BitVec n) (b : BitVec m) :
    (a ++ b).toNat = a.toNat * 2 ^ m + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]; exact nat_shiftLeft_or_eq_add a.toNat m b.toNat b.isLt

theorem dcBeatAddr_toNat (pa : BitVec 32) {k : Nat} (hk : k < 8) :
    (dcBeatAddr pa k).toNat = 32 * (pa.toNat / 32) + 4 * k := by
  have hpa := pa.isLt
  simp only [dcBeatAddr, BitVec.toNat_cast, bv_append_toNat_eq, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 5 = 32 by decide,
    show (2 : Nat) ^ 3 = 8 by decide, show (2 : Nat) ^ 2 = 4 by decide,
    show (0 : Nat) % 4 = 0 by decide, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (show pa.toNat / 32 < 2 ^ 27 by omega)]; omega

theorem dcBeatAddr_add4 (pa : BitVec 32) {k : Nat} (hk : k < 7) :
    dcBeatAddr pa k + 4#32 = dcBeatAddr pa (k + 1) := by
  apply BitVec.eq_of_toNat_eq; have hpa := pa.isLt
  rw [BitVec.toNat_add, dcBeatAddr_toNat pa (by omega), dcBeatAddr_toNat pa (by omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem dcBeatAddr_eq_tag_set (pa : BitVec 32) (w : BitVec 3) :
    BitVec.cast (by decide : 20 + 7 + 3 + 2 = 32)
      (((pa.extractLsb' 12 20 ++ pa.extractLsb' 5 7) ++ w) ++ 0#2) = dcBeatAddr pa w.toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [dcBeatAddr, BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat]
  by_cases h2 : i < 2
  · simp [h2]
  · by_cases h5 : i < 5
    · simp [h2, show i - 2 < 3 by omega, BitVec.getLsbD]
    · by_cases h12 : i < 12
      · simp [h2, show ¬(i - 2 < 3) by omega, show i - 2 - 3 < 7 by omega,
          show i - 2 - 3 < 27 by omega]
      · simp [h2, show ¬(i - 2 < 3) by omega, show ¬(i - 2 - 3 < 7) by omega,
          show i - 2 - 3 < 27 by omega, show i - 2 - 3 - 7 < 20 by omega,
          show 12 + (i - 2 - 3 - 7) = 5 + (i - 2 - 3) by omega]

theorem dcBeatAddr_inM2 {pa : BitVec 32} (h : InM2Addr pa) {k : Nat} (hk : k < 8) :
    InM2Addr (dcBeatAddr pa k) := by
  rcases h with ⟨hLo, hHi⟩; rw [InM2Addr, dcBeatAddr_toNat pa hk]; exact ⟨by omega, by omega⟩

theorem tag_set_word_eq_wordAlign32 (pa : BitVec 32) :
    BitVec.cast (by decide : 20 + 7 + 3 + 2 = 32)
      (((pa.extractLsb' 12 20 ++ pa.extractLsb' 5 7) ++ pa.extractLsb' 2 3) ++ 0#2) =
    wordAlign32 pa := by
  apply BitVec.eq_of_toNat_eq
  rw [dcBeatAddr_eq_tag_set, dcBeatAddr_toNat pa (pa.extractLsb' 2 3).isLt, wordAlign32_toNat]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega

theorem tag_set_word_toNat_mod4 (tag : BitVec 20) (set : BitVec 7) (w : BitVec 3) :
    (BitVec.cast (by decide : 20 + 7 + 3 + 2 = 32) (((tag ++ set) ++ w) ++ 0#2)).toNat % 4 = 0 := by
  simp only [BitVec.toNat_cast, bv_append_toNat_eq, BitVec.toNat_ofNat]; omega

theorem tag_set_word_parts (tag : BitVec 20) (set : BitVec 7) (w : BitVec 3) :
    let a : BitVec 32 := BitVec.cast (by decide : 20 + 7 + 3 + 2 = 32) (((tag ++ set) ++ w) ++ 0#2)
    a.extractLsb' 12 20 = tag ∧ a.extractLsb' 5 7 = set ∧ a.extractLsb' 2 3 = w := by
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  · simp [hi, show ¬(12 + i < 2) by omega, show ¬(12 + i - 2 < 3) by omega,
      show ¬(12 + i - 2 - 3 < 7) by omega, show 12 + i - 2 - 3 - 7 = i by omega]
  · simp [hi, show ¬(5 + i < 2) by omega, show ¬(5 + i - 2 < 3) by omega,
      show 5 + i - 2 - 3 = i by omega]
  · simp [hi, show ¬(2 + i < 2) by omega, show 2 + i - 2 = i by omega]

theorem readWord32_writeMasked32_fullWord (mem : PhysMem) (a1 a2 val : BitVec 32)
    (h1 : a1.toNat % 4 = 0) (h2 : a2.toNat % 4 = 0) :
    (mem.writeMasked32 a1 val 0xF#4).readWord32 a2 =
      if a2 = a1 then val else mem.readWord32 a2 := by
  by_cases heq : a2 = a1
  · subst heq; simp only [↓reduceIte]
    unfold PhysMem.readWord32 PhysMem.writeMasked32 PhysMem.writeByte
    have hNe : ∀ (j k : Nat), j < 4 → k < 4 → j ≠ k →
        a2 + BitVec.ofNat 32 j ≠ a2 + BitVec.ofNat 32 k := fun j k hj hk hjk hEq => by
      have hn := congrArg BitVec.toNat hEq; have ha := a2.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
    have h0 : ∀ k : Nat, k < 4 → 0 ≠ k → a2 ≠ a2 + BitVec.ofNat 32 k := fun k hk hne h =>
      hNe 0 k (by decide) hk hne (by rw [BitVec.add_zero]; exact h)
    simp only [show (0xF#4 : BitVec 4).getLsbD 0 = true by decide,
      show (0xF#4 : BitVec 4).getLsbD 1 = true by decide,
      show (0xF#4 : BitVec 4).getLsbD 2 = true by decide,
      show (0xF#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte,
      h0 1 (by decide) (by decide), h0 2 (by decide) (by decide), h0 3 (by decide) (by decide),
      hNe 1 2 (by decide) (by decide) (by decide), hNe 1 3 (by decide) (by decide) (by decide),
      hNe 2 3 (by decide) (by decide) (by decide)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; grind
  · simp only [heq, ↓reduceIte]; apply readWord32_congr; intro j hj
    apply PhysMem.writeMasked32_disjoint_byte; intro k hk _ hEq
    apply heq; apply BitVec.eq_of_toNat_eq
    have hn := congrArg BitVec.toNat hEq; have ha1 := a1.isLt; have ha2 := a2.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega

theorem isOneHot4_extract_unique {x : BitVec 4} (hOh : isOneHot4 x) {w1 w2 : Fin 4}
    (h1 : x.extractLsb' w1.val 1 = 1#1) (h2 : x.extractLsb' w2.val 1 = 1#1) : w1 = w2 := by
  rcases hOh with rfl | rfl | rfl | rfl <;>
    rcases w1 with ⟨i1, hi1⟩ <;> rcases w2 with ⟨i2, hi2⟩ <;>
    match i1, hi1, i2, hi2 with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => simp at h1 h2

theorem qIntAlu_addSub (bwCtrl : BitVec 2) (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    evalQFns AluBranchShift.intAluFn (AluCtrl.addSub.toQ, bwCtrl, srcOut, ()) = srcOut.2.2.1 := rfl

theorem rv32Decode_memEn_aluCtrl_addSub (inst : BitVec 32)
    (hLeg : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).legal = 1#1)
    (hMem : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn = 1#1) :
    (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.aluCtrl =
      AluCtrl.addSub := by
  have hLegE : rv32LegalEval inst = 1#1 := by
    rcases bv1_cases (rv32LegalEval inst) with h0 | h1
    · exfalso
      have hIf : rv32DecodeEval inst =
          if (rv32LegalEval inst != 0#1) = true then ctrlOfEval inst (rv32ClassifyEval inst)
          else (Decode.illegalFill (var := QType.interp) (fn := QType.interpFn)
            (.const inst)).interp := rfl
      have hF : (rv32DecodeEval inst).1 = 0#1 := by rw [hIf, h0]; rfl
      exact absurd (hF.symm.trans hLeg) (by decide)
    · exact h1
  rw [rv32Decode_legal_eq_ctrlOf_full inst hLegE] at hMem ⊢
  dsimp only [Decode.Rv32DecodedRec.ofQ, Decode.DecodedCtrlRec.ofQ, ctrlOfEval, Decode.ctrlOf,
    rv32ClassifyEval, Decode.rv32Classify, Decode.rvOpcode, Decode.rvFunct3, Decode.rvFunct7,
    Decode.rvRd, Decode.rvRs1, Decode.rvRs2, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, Decode.opReg, Decode.opLoad, Decode.opStore, Decode.opAmo, Decode.opImm,
    Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr, Decode.opBranch, Decode.opSystem,
    Decode.opMiscMem, Decode.Rv32Class, Decode.Rv32ClassRec.qtype, Decode.Rv32Decoded,
    Decode.Rv32DecodedRec.qtype, Decode.DecodedCtrl, Decode.DecodedCtrlRec.qtype, QExpr.btrue,
    QExpr.bfalse, QType.interp] at hMem ⊢
  have hOp : inst.extractLsb' 0 7 = 0x03#7 ∨ inst.extractLsb' 0 7 = 0x23#7 ∨
      inst.extractLsb' 0 7 = 0x2f#7 := by
    apply Classical.byContradiction; intro hNot
    simp [beq_false_of_ne (fun h => hNot (Or.inl h)),
      beq_false_of_ne (fun h => hNot (Or.inr (Or.inl h))),
      beq_false_of_ne (fun h => hNot (Or.inr (Or.inr h)))] at hMem
  rcases hOp with hO | hO | hO <;> simp [hO, AluCtrl.toQ, AluCtrl.ofQ]

/-- **Full-Word RDW Collision Shielding (`dcacheData_rdw_sets_collision_of_fullWord`):**
When every DCache data-RAM write uses full-word mask `0xF#4` (`allStoresFullWord = true`),
any simultaneous same-word read+write (`wrValid = 1#1`, `wrAddr = rdAddr`, `rdMask ≠ 0#4`)
forces `Lsu.wrCollides = 1#1`, so `DataCache` sets `collisions` and triggers `redo` —
guaranteeing `SyncRamStep`'s nondeterministic `rdReg'` on RDW is never observed as a hit. -/
theorem dcacheData_rdw_sets_collision_of_fullWord
    (wrAddr rdAddr : BitVec 10) (rdMask : BitVec 4)
    (hEq : wrAddr = rdAddr) (hRdNz : rdMask ≠ 0#4) :
    (Lsu.wrCollides (var := QType.interp) (fn := QType.interpFn)
      (.const 1#1) (.const wrAddr) (.const rdAddr) (.const rdMask) (.const 0xF#4)).interp =
      1#1 := by
  subst hEq; dsimp only [Lsu.wrCollides, QExpr.interp, QBinop.interp, QUnop.interp]
  have hAnd : (rdMask &&& 0xF#4) = rdMask := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_and, show (0xF#4 : BitVec 4).getLsbD i = true by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide]
  rw [hAnd, beq_false_of_ne hRdNz]; simp

/-! ## 1. DCache–DBus Coupling Invariant (`DCacheBusInv`) & Clean Entry -/

/-- Active/idle 5-phase refill coupling between `DataCache` loader, `DbusAxi`, and
`Bao1xBusEnvState`. -/
@[expose] def DCacheRefillCoupling (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) :
    Prop :=
  let c := dcCtrl (cpuDCache s.1)
  let sBPhys := qget((cpuDCache s.1) .stageBMmu.physicalAddress)
  let axi := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)
  (dcCtrlLoaderValid c = 0#1 →
    (axi.s2m.valid = 1#1 → axi.s2m.payload.wr = 1#1) ∧
    (qget((cpuStages s.1) .wb.valid) = 1#1 → dcCtrlMemCmdSent c = 0#1) ∧
    env.rValid = 0#1 ∧ axi.rsp.valid = 0#1) ∧
  (dcCtrlLoaderValid c = 1#1 →
    InM2Addr sBPhys ∧ dcCtrlLoaderError c = 0#1 ∧
    ((dcCtrlLoaderValidPrev c = 0#1 ∧ dcCtrlMemCmdSent c = 1#1 ∧ dcCtrlLoaderCounter c = 0#3 ∧
      qget((cpuStages s.1) .wb.valid) = 1#1 ∧ qget((cpuStages s.1) .wb.ctrl.memEn) = 1#1) ∨
     (qget((cpuStages s.1) .wb.valid) = 0#1 ∧ qget((cpuStages s.1) .mem.valid) = 0#1)) ∧
    (∀ w : Fin 4,
      tagWordValid ((s.2.dcacheTags w).mem (sBPhys.extractLsb' 5 7)) = 1#1 →
      tagWordAddr ((s.2.dcacheTags w).mem (sBPhys.extractLsb' 5 7)) ≠ sBPhys.extractLsb' 12 20) ∧
    ((dcCtrlLoaderCounter c = 0#3 ∧ axi.s2m.valid = 1#1 ∧ axi.s2m.payload.wr = 0#1 ∧
      axi.s2m.payload.address = dcLineBase sBPhys ∧ axi.s2m.payload.size = 5#3 ∧
      env.rValid = 0#1 ∧ axi.rsp.valid = 0#1) ∨
     (dcCtrlLoaderCounter c = 0#3 ∧ axi.s2m.valid = 0#1 ∧ axi.rsp.valid = 0#1 ∧
      env.rValid = 1#1 ∧ env.rRem = 7#8 ∧ env.rAddr = dcLineBase sBPhys ∧
      env.rData = env.extMem.readWord32 (dcLineBase sBPhys)) ∨
     (let k := (dcCtrlLoaderCounter c).toNat
      k < 7 ∧ axi.s2m.valid = 0#1 ∧ axi.rsp.valid = 1#1 ∧ axi.rsp.error = 0#1 ∧
      axi.rsp.data = env.extMem.readWord32 (dcBeatAddr sBPhys k) ∧
      env.rValid = 1#1 ∧ env.rRem = BitVec.ofNat 8 (6 - k) ∧
      env.rAddr = dcBeatAddr sBPhys (k + 1) ∧
      env.rData = env.extMem.readWord32 (dcBeatAddr sBPhys (k + 1))) ∨
     (dcCtrlLoaderCounter c = 7#3 ∧ axi.s2m.valid = 0#1 ∧ axi.rsp.valid = 1#1 ∧
      axi.rsp.error = 0#1 ∧ axi.rsp.data = env.extMem.readWord32 (dcBeatAddr sBPhys 7) ∧
      env.rValid = 0#1)))

/-- **DCache–DBus Coherence & Tag-Uniqueness Invariant (`DCacheBusInv`):**
Bundles full-word `DCacheMemCoherent ... true`, 4-way DCache tag uniqueness,
`env.awPending = false`, zero-skid `m2s.valid = 0#1`, `pendingWrites = bValid`, `dcacheTags`
read-port/hit-mask coherence, and 5-phase `DCacheRefillCoupling`. -/
structure DCacheBusInv (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) : Prop where
  coherent : DCacheMemCoherent s (applyPendingDbusWrites (cpuDbusAxi s.1) env.extMem) true
  tagUniq :
    ∀ (set : BitVec 7) (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((s.2.dcacheTags w1).mem set) = 1#1 →
      tagWordAddr ((s.2.dcacheTags w1).mem set) = tag →
      tagWordValid ((s.2.dcacheTags w2).mem set) = 1#1 →
      tagWordAddr ((s.2.dcacheTags w2).mem set) = tag → w1 = w2
  awPendingFalse : env.awPending = false
  m2sEmpty : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).m2s.valid = 0#1
  pendingWritesEqBValid :
    (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).pendingWrites =
      if env.bValid = 1#1 then 1#3 else 0#3
  memTagRdExact :
    qget((cpuStages s.1) .mem.valid) = 1#1 →
    qget((cpuStages s.1) .mem.ctrl.wb.memEn) = 1#1 →
    ∀ w : Fin 4,
      (s.2.dcacheTags w).rdReg =
        (s.2.dcacheTags w).mem (qget((cpuStages s.1) .mem.rfData).extractLsb' 5 7)
  wbWaysHitsExact :
    qget((cpuStages s.1) .wb.valid) = 1#1 →
    qget((cpuStages s.1) .wb.ctrl.memEn) = 1#1 →
    let sBPhys := qget((cpuDCache s.1) .stageBMmu.physicalAddress)
    ∀ w : Fin 4,
      (qget((cpuDCache s.1) .stageB.waysHits)).extractLsb' w.val 1 = 1#1 ↔
        (tagWordValid ((s.2.dcacheTags w).mem (sBPhys.extractLsb' 5 7)) = 1#1 ∧
         tagWordAddr ((s.2.dcacheTags w).mem (sBPhys.extractLsb' 5 7)) = sBPhys.extractLsb' 12 20)
  refillCoupling : DCacheRefillCoupling s env

/-- **Clean Entry Establishes `DCacheBusInv` (`dcacheBusInv_of_cleanEntry`):** -/
theorem dcacheBusInv_of_cleanEntry (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) (pc0 : BitVec 32)
    (hClean : Bao1xCleanCoreEntry img baseAddr s env pc0) :
    DCacheBusInv s env := by
  obtain ⟨hS2m0, hM2s0, hPw0, _, hRsp0⟩ := hClean.dbusAxiIdle
  obtain ⟨_, hAw0, hRv0, hBv0⟩ := hClean.busEnvIdle
  exact
    { coherent :=
        { validDataCoherent := hClean.dcacheCoherent.validDataCoherent
          activeLoaderCoherent := hClean.dcacheCoherent.activeLoaderCoherent
          s2mWriteInM2 := fun hV _ => absurd (hS2m0.symm.trans hV) (by decide)
          m2sWriteInM2 := fun hV _ => absurd (hM2s0.symm.trans hV) (by decide) }
      tagUniq := fun set => hClean.bareMMode.coreInv.2.2.2.2.2.2.2.1.2.2.2.2.2.2 set
        (Or.inl hClean.bareMMode.dcFlushDone)
      awPendingFalse := hAw0
      m2sEmpty := hM2s0
      pendingWritesEqBValid := by rw [hPw0, hBv0]; decide
      memTagRdExact := fun hM1 => absurd (hClean.memInvalid.symm.trans hM1) (by decide)
      wbWaysHitsExact := fun hW1 => absurd (hClean.wbInvalid.symm.trans hW1) (by decide)
      refillCoupling :=
        ⟨fun _ => ⟨fun hV => absurd (hS2m0.symm.trans hV) (by decide),
          fun hW1 => absurd (hClean.wbInvalid.symm.trans hW1) (by decide), hRv0, hRsp0⟩,
         fun h1 => absurd (hClean.loadersIdle.2.symm.trans h1) (by decide)⟩ }

/-! ## 2. O(N) DAG-Preserving `DCacheStepView` on Live `Core.stepCpuAclk` -/

private theorem qLet {tx t : QType} {nm : String} {a : QExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) : P (QEExpr.letE nm a body).interp :=
  h a.interp rfl
private theorem qBind {tx t : QType} {nm : String} {a : QEExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) : P (QEExpr.bind nm a body).interp :=
  h a.interp rfl
private theorem qUpd {t t2 : QType} {nm : String} {p : QPath}
    {idx : QExpr QType.interp QType.interpFn p.indices}
    {s : QExpr QType.interp QType.interpFn (p.plug t)} {v : QExpr QType.interp QType.interpFn t}
    {body : (p.plug t).interp → QEExpr QType.interp QType.interpFn t2} {P : t2.interp → Prop}
    (h : ∀ x : t.interp, x = v.interp → ∀ u : (p.plug t).interp,
         u = p.upd s.interp idx.interp (fun _ => x) → P (body u).interp) :
    P (QEExpr.bind nm (QEExpr.upd p idx s v) body).interp :=
  h v.interp rfl (p.upd s.interp idx.interp (fun _ => v.interp)) rfl
private theorem qSL {tx t : QType} {nm : String} {a : QExpr QType.interp QType.interpFn tx}
    {b : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, P (b x).interp) : P (QEExpr.letE nm a b).interp := h a.interp
private theorem qSB {tx t : QType} {nm : String} {a : QEExpr QType.interp QType.interpFn tx}
    {b : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, P (b x).interp) : P (QEExpr.bind nm a b).interp := h a.interp
private theorem qseq_bind_pairL_eq {In State Out : QType} (m : QSeqModule In State Out)
    (st : State.interp) (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.hole.pairL Out) (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
      QEExpr.ret (QExpr.call (m.step QType.interp QType.interpFn).interp
        (QExpr.binop QBinop.mkPair (QExpr.var st) (QExpr.var anf_elem))))).interp)
      QExpr.tt).interp = (m.stepFn st arg.interp).1 := rfl
private theorem qcomb_bind_eq {In Out : QType} (m : QCombModule In Out)
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem => QEExpr.ret (QExpr.call
      (m.body QType.interp QType.interpFn).interp (QExpr.var anf_elem)))).interp =
      m.eval arg.interp := rfl
private theorem qfns_bind_eq {In Out : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In Out)
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem => QEExpr.ret (QExpr.call
      (f QType.interp QType.interpFn).interp (QExpr.var anf_elem)))).interp =
      evalQFns f arg.interp := rfl
private theorem qcomb_call_eq {In Out : QType} (m : QCombModule In Out) (x : In.interp) :
    (QExpr.call (m.body QType.interp QType.interpFn).interp (QExpr.var x)).interp = m.eval x := rfl
private theorem qStageRegsStep_in_eq (st : StageRegs.PipeStagesState.interp)
    (x : StageRegs.StageRegsStepIn.interp) (r : BitVec 1) (a : StageRegs.StageArbCtrl.interp)
    (h1 : x.1 = r) (h2 : x.2.1 = a) :
    (StageRegs.qStageRegsStep.stepFn st x).1 =
      (StageRegs.qStageRegsStep.stepFn st (r, a, x.2.2.1, ())).1 := by
  rcases x with ⟨x1, x2, x3, ⟨⟩⟩; dsimp only at h1 h2; subst h1; subst h2; rfl

/-- Focused O(N) DAG-preserving witness exposing `DataCache`, `DbusAxi`, `StageRegs`, `Mmu`,
`FourStageArb`, and `coreOut.sramCmd.dcache` directly on live `Core.stepCpuAclk (st, inp)`. -/
structure DCacheStepViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) where
  axiOut    : DbusAxi.DbusAxiOut.interp
  dcWbValid : BitVec 1
  dcComb    : DataCache.DCacheWbCombOut.interp
  csrEIn    : CsrTrap.CsrTrapEarlyIn.interp
  csrEarly  : CsrTrap.CsrTrapEarlyOut.interp
  mmuLIn    : Mmu.MmuLookupIn.qtype.interp
  mmuComb   : Mmu.MmuLookupOut.qtype.interp
  srcOut    : AluBranchShift.SrcOut.qtype.interp
  exAluOut  : BitVec 32
  wbCommit  : PipeArb.WbCommit.interp
  arbIn     : PipeArb.FourStageArbIn.interp
  arbOut    : PipeArb.FourStageArbOut.interp
  forceDp   : BitVec 1
  stgDp     : StageRegs.StageDatapathIn.interp
  dcIn      : DataCache.DCacheNextIn.interp
  hW1       : axiOut = DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st) ∧
              qget(coreO.dbusAxi) = axiOut ∧
              dcWbValid = (((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
                (cpuStages st).2.2.2.1.2.1) ∧
              dcComb = DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbValid,
                (cpuStages st).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
                axiOut.2.1.2.1, ())
  hCsrMmu   : csrEarly = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧
              csrEIn.1 = cpuCsrTrap st ∧
              csrEIn.2.2.2.2.1 = ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
                dcComb.1.2.2.2.2.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
                (cpuStages st).2.2.1.2.2.1.1, dcComb.1.2.2.2.2.2.2.1,
                dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
              mmuComb = Mmu.mmuLookup.eval mmuLIn ∧ mmuLIn.1 = cpuMmu st ∧
              mmuLIn.2.1.1 = csrEarly.2.1.1.1
  hExAlu    : exAluOut = evalQFns AluBranchShift.intAluFn
                ((cpuStages st).1.2.2.2.2.1.2.2.1, (cpuStages st).1.2.2.2.2.1.2.1, srcOut, ()) ∧
              (mmuComb.2.2.2.1 = 0#1 → forceDp = 0#1)
  hArb      : wbCommit = PipeArb.wbCommitEval.eval ((cpuStages st).2.2.1.1,
                (cpuStages st).2.2.1.2.2.2.1.2.2.2.1, (cpuStages st).2.2.2.1.2.1,
                (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
                dcComb.1.2.2.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1,
                dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
              arbOut = PipeArb.fourStageArb.eval arbIn ∧
              ((cpuStages st).1.1 = 1#1 → dcComb.1.2.1 = 1#1 → arbIn.2.2.1.2.1 = 1#1) ∧
              arbIn.2.2.1.2.2.1 = 0#1 ∧ arbIn.2.2.2.1.2.2.1 = 0#1 ∧
              arbIn.2.2.2.1.2.2.2.1 = 0#1 ∧
              arbIn.2.2.2.1.2.2.2.2.1 =
                ((cpuStages st).2.1.1 &&& (cpuStages st).2.1.2.2.2.2.2.1) ∧
              arbIn.2.2.2.1.2.2.2.2.2.1 = 0#1 ∧ arbIn.2.2.2.2.1.2.1 = wbCommit.2.2.2.1 ∧
              arbIn.2.2.2.2.1.2.2.1 = 0#1 ∧ arbIn.2.2.2.2.1.2.2.2.1 = 0#1 ∧
              arbIn.2.2.2.2.1.2.2.2.2.1 = (wbCommit.2.1 ||| (wbCommit.2.2.1 |||
                (csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))) ∧
              arbIn.2.2.2.2.1.2.2.2.2.2.1 = (wbCommit.2.1 ||| wbCommit.2.2.1)
  hStages   : cpuStages cpuN = (StageRegs.qStageRegsStep.stepFn (cpuStages st) (inp.1,
                (arbIn.2.1.1, arbOut.1.2.2.2.2.1, arbOut.2.1.2.2.2.1,
                 arbOut.2.1.2.2.2.2.1, arbOut.2.1.2.1, arbOut.2.2.1.2.2.2.1,
                 arbOut.2.2.1.2.2.2.2.1, arbOut.2.2.1.2.1, arbOut.2.2.2.1.2.2.2.1,
                 arbOut.2.2.2.1.2.1, (BitVec.ofBool (wbCommit.2.1 == 0#1) &&&
                   ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 ||| wbCommit.2.2.1)), ()),
                stgDp, ())).1 ∧
              stgDp.2.2.2.2.2.2.1 = exAluOut ∧
              stgDp.2.2.2.2.2.2.2.2.2.2.2.2.1 = forceDp
  hDc       : cpuDCache cpuN = (DataCache.dcacheNextMod.eval dcIn).1 ∧
              qget(coreO.sramCmd.dcache) = (DataCache.dcacheNextMod.eval dcIn).2.1 ∧
              dcIn.1 = inp.1 ∧ dcIn.2.1 = cpuDCache st ∧ dcIn.2.2.1 = dcComb.2.2.1 ∧
              dcIn.2.2.2.1.1 = (((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.1.1.2.2.2.1) |||
                (BitVec.ofBool (dcComb.1.2.1 == 0#1) &&& forceDp)) ∧
              dcIn.2.2.2.1.2.1 = (if (forceDp != 0#1) = true
                then BitVec.cast (by decide : 30 + 2 = 32) (mmuComb.2.2.1 ++ 0#2)
                else srcOut.2.2.1).extractLsb' 0 12 ∧
              dcIn.2.2.2.2.1.2.1 = arbOut.2.2.1.2.2.2.1 ∧
              dcIn.2.2.2.2.1.2.2.2.1.1 = BitVec.cast (by decide : 20 + 12 = 32)
                (mmuComb.2.1.2.2.2.2.2.2.1 ++ (cpuStages st).2.1.2.2.2.2.2.2.1.extractLsb' 0 12) ∧
              dcIn.2.2.2.2.2.1 = (dcWbValid, arbOut.2.2.2.1.2.2.2.1, wbCommit.1,
                (cpuStages st).2.2.1.2.2.2.2.2.1, ()) ∧
              dcIn.2.2.2.2.2.2.1.2.2.2.1 = axiOut.1 ∧
              dcIn.2.2.2.2.2.2.1.2.2.2.2.1 = axiOut.2.1.1 ∧
              dcIn.2.2.2.2.2.2.1.2.2.2.2.2.1 = axiOut.2.1.2.2.1 ∧
              dcIn.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = axiOut.2.1.2.1 ∧
              dcIn.2.2.2.2.2.2.2.1 = inp.2.2.2.2.2.1.2.2.1
  hAxi      : cpuDbusAxi cpuN = DbusAxi.dbusAxiNext.eval (inp.1, (cpuDbusAxi st,
                (dcComb.2.1.1, (dcComb.2.1.2.1, dcComb.2.1.2.2.2.1, dcComb.2.1.2.2.2.2.1,
                 dcComb.2.1.2.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.2.1,
                 dcComb.2.1.2.2.2.2.2.2.2.1, ()), inp.2.2.2.2.1.1, inp.2.2.2.2.1.2.1,
                 inp.2.2.2.2.1.2.2.1.2.2.2.1, inp.2.2.2.2.1.2.2.2.1,
                 inp.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1, inp.2.2.2.2.1.2.2.2.2.1.2.2.1,
                 inp.2.2.2.2.1.2.2.2.2.1.2.1, ())))

abbrev DCacheStepView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  DCacheStepViewAt st inp (cpuAclkStepFn st inp).1 (cpuAclkStepFn st inp).2

private def DcViewGoal (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (out : CpuAclkStepOut.interp) : Prop := Nonempty (DCacheStepViewAt st inp out.1 out.2.1)
private def DcViewBody (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (coreO : VexCoreOut.interp) (cpuN : CpuAclkState.interp) : Prop :=
  Nonempty (DCacheStepViewAt st inp cpuN coreO)
private def DcViewBody2 (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) : Prop :=
  Nonempty (DCacheStepViewAt st inp cpuN coreO)

set_option maxHeartbeats 800000 in
/-- **O(N) DAG-Preserving `Core.stepCpuAclk` DCache View (`stepCpuAclk_dcacheView`):** -/
theorem stepCpuAclk_dcacheView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (DCacheStepView st inp) := by
  have hMain : DcViewGoal st inp (Core.combEval Core.stepCpuAclk (st, inp)) := by
    dsimp only [Core.combEval, Core.stepCpuAclk]; repeat rw [FastWf.bindQFns_interp]
    dsimp only [QFns.interp]
    refine qLet fun st_ hSt => qLet fun inp_ hInp => qLet fun rst hRst => qSL fun _ =>
      qSL fun _ => qLet fun stages hStages => qLet fun ex hEx => qLet fun mem hMem =>
      qLet fun wb hWb => qLet fun ptwSh hPtwSh => qSL fun _ => qSL fun _ =>
      qSL fun _ => qLet fun csr hCsr => qLet fun mmu hMmu => qSL fun _ =>
      qLet fun dc hDc => qLet fun axi hAxi => qSL fun _ => qSL fun _ =>
      qSL fun _ => qLet fun axiOut hAxiOut => qLet fun dcWbValid hDcWbValid =>
      qBind fun dcComb hDcComb => qLet fun dcCpu hDcCpu => qLet fun dcMem hDcMem =>
      qSB fun _ => qBind fun csrEarly hCsrEarly => qLet fun mmuView hMmuView =>
      qBind fun mmuRes hMmuRes => qSL fun _ => qLet fun dtlbOut hDtlbOut =>
      qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
      qSL fun _ => qBind fun srcOut hSrcOut => qBind fun exAluOut hExAluOut =>
      qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
      qBind fun wbCommit hWbCommit =>
      qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
      qLet fun wt hWt => qLet fun csrJumpValid hCsrJumpValid =>
      qSL fun _ => qLet fun branchJumpValid hBranchJumpValid =>
      qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
      qSL fun _ => qSL fun _ => qSL fun _ =>
      qLet fun wbExcValid hWbExcValid => qLet fun exSelfStuck hExSelfStuck => qSL fun _ =>
      qBind fun arbOut hArbOut => qSL fun _ => qSL fun _ => qSL fun _ =>
      qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ => qSB fun _ =>
      qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
      qSL fun _ => qSL fun _ => qSL fun _ => qLet fun forceDp hForceDp =>
      qLet fun ptwDbusShare hPtwDbusShare => qSL fun _ => qSB fun _ => qSB fun _ =>
      qSL fun _ => qSL fun _ => qSB fun _ => qBind fun stagesRes hStagesRes =>
      qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ =>
      qSB fun _ => qSL fun _ => qSB fun _ => qSL fun _ =>
      qSB fun _ => qSB fun _ => qSL fun _ => qSB fun _ => qSL fun _ =>
      qSB fun _ => qLet fun dcExecAddr hDcExecAddr => qBind fun dcNextIn hDcNextIn =>
      qLet fun dcNext hDcNext => qBind fun axiNext hAxiNext => qBind fun cpuNext hCpuNext =>
      qBind fun coreOut hCoreOut => qSB fun _ => ?_
    repeat first | (refine qLet fun _ _ => ?_) | (refine qBind fun _ _ => ?_)
    rename_i u7 hU7 u5 hU5 u3 hU3 u1 hU1
    have hStEq : st_ = st := hSt; have hInpEq : inp_ = inp := hInp; subst st_; subst inp_
    have hRstEq : rst = inp.1 := hRst; have hStgEq : stages = cpuStages st := hStages
    have hExEq : ex = (cpuStages st).1 := by rw [hEx, hStgEq]; rfl
    have hMemEq : mem = (cpuStages st).2.1 := by rw [hMem, hStgEq]; rfl
    have hWbEq : wb = (cpuStages st).2.2.1 := by rw [hWb, hStgEq]; rfl
    have hPtwShEq : ptwSh = (cpuStages st).2.2.2.1 := by rw [hPtwSh, hStgEq]; rfl
    have hCsrEq : csr = cpuCsrTrap st := hCsr; have hMmuEq : mmu = cpuMmu st := hMmu
    have hDcEq : dc = cpuDCache st := hDc; have hAxiEq : axi = cpuDbusAxi st := hAxi
    have hAxiOutEq : axiOut = DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st) := by
      rw [hAxiOut, ← hAxiEq]; rfl
    have hDcWbValidEq : dcWbValid = (((cpuStages st).2.2.1.1 &&&
        (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) ||| (cpuStages st).2.2.2.1.2.1) := by
      rw [hDcWbValid, ← hWbEq, ← hPtwShEq]; rfl
    have hDcCombEq : dcComb = DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbValid,
        (cpuStages st).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
        axiOut.2.1.2.1, ()) := by
      rw [hDcComb, qcomb_bind_eq DataCache.dcacheWbCombMod, ← hDcEq, ← hWbEq]; rfl
    have hDcCpuEq : dcCpu = dcComb.1 := hDcCpu; have hDcMemEq : dcMem = dcComb.2.1 := hDcMem
    have hU1_1 : u1.1 = cpuNext := by
      rw [hU1]; change u3.1 = cpuNext; rw [hU3]; change u5.1 = cpuNext
      rw [hU5]; change u7.1 = cpuNext; rw [hU7]; rfl
    have hU1_2 : u1.2.1 = coreOut := by
      rw [hU1]; change u3.2.1 = coreOut; rw [hU3]; change u5.2.1 = coreOut; rw [hU5]; rfl
    dsimp only [DcViewGoal]; change DcViewBody st inp u1.2.1 u1.1; rw [hU1_1, hU1_2, hCpuNext]
    refine qUpd fun _ _ cf0 hCf0 => qUpd fun _ _ cf1 hCf1 => qUpd fun vStg hVStg cf2 hCf2 =>
      qUpd fun _ _ cf3 hCf3 => qUpd fun _ _ cf4 hCf4 => qUpd fun _ _ cf5 hCf5 =>
      qUpd fun _ _ cf6 hCf6 => qUpd fun _ _ cf7 hCf7 => qUpd fun _ _ cf8 hCf8 =>
      qUpd fun vDc hVDc cf9 hCf9 => ?_
    subst hCf0 hCf1 hCf2 hCf3 hCf4 hCf5 hCf6 hCf7 hCf8 hCf9
    change DcViewBody2 st inp _ coreOut; rw [hCoreOut]
    refine qUpd fun _ _ co0 hCo0 => qUpd fun _ _ co1 hCo1 => qUpd fun _ _ co2 hCo2 =>
      qUpd fun _ _ co3 hCo3 => qUpd fun _ _ co4 hCo4 => qUpd fun _ _ co5 hCo5 =>
      qUpd fun vCoreAxi hVCoreAxi co6 hCo6 => ?_
    subst hCo0 hCo1 hCo2 hCo3 hCo4 hCo5 hCo6; dsimp only [DcViewBody2]
    refine ⟨{
      axiOut := axiOut, dcWbValid := dcWbValid, dcComb := dcComb, csrEIn := _, csrEarly := csrEarly
      mmuLIn := _, mmuComb := mmuRes, srcOut := srcOut, exAluOut := exAluOut, wbCommit := wbCommit
      arbIn := _, arbOut := arbOut, forceDp := forceDp, stgDp := _, dcIn := dcNextIn
      hW1 := ⟨hAxiOutEq, by change vCoreAxi = axiOut; exact hVCoreAxi, hDcWbValidEq, hDcCombEq⟩
      hCsrMmu := ⟨hCsrEarly.trans (qcomb_bind_eq CsrTrap.csrTrapEarlyMod _), by rw [← hCsrEq]; rfl,
        by rw [← hWbEq, ← hDcCpuEq]; rfl, hMmuRes.trans (qcomb_bind_eq Mmu.mmuLookup _),
        by rw [← hMmuEq]; rfl, by rw [hMmuView]; rfl⟩
      hExAlu := ⟨by
          rw [hExAluOut, qfns_bind_eq AluBranchShift.intAluFn]
          change evalQFns AluBranchShift.intAluFn
            (ex.2.2.2.2.1.2.2.1, ex.2.2.2.2.1.2.1, srcOut, ()) = _
          rw [hExEq],
        fun hPtw0 => by rw [hForceDp]; change (mmuRes.2.2.2.1 &&& _) = 0#1; rw [hPtw0]; simp⟩
      hArb := ⟨by
          rw [hWbCommit, qcomb_bind_eq PipeArb.wbCommitEval]
          change PipeArb.wbCommitEval.eval (wb.1, wb.2.2.2.1.2.2.2.1, ptwSh.2.1,
            wb.2.2.2.1.2.2.2.2.2.2.1, wb.2.2.2.1.1, dcCpu.2.2.2.2.2.2.2.2.2.2.1, dcCpu.2.2.2.1,
            dcCpu.2.2.2.2.2.2.2.2.1, dcCpu.2.2.2.2.2.2.1, dcCpu.2.2.2.2.2.2.2.1, ()) = _
          rw [hWbEq, hPtwShEq, hDcCpuEq],
        hArbOut.trans (qcomb_bind_eq PipeArb.fourStageArb _),
        fun hE1 hRef1 => by
          change exSelfStuck = 1#1; rw [hExSelfStuck]
          change (dcCpu.1 ||| (ex.1 &&& (dcCpu.2.1 ||| _))) = 1#1
          rw [hExEq, hE1, hDcCpuEq, hRef1]; simp [bv1_one_or, bv1_or_one],
        rfl, rfl, rfl, by rw [hBranchJumpValid, hMemEq]; rfl, rfl, rfl, rfl, rfl,
        by rw [hCsrJumpValid, hWt]; rfl, rfl⟩
      hStages := ⟨by
          change vStg = _; rw [hVStg, hStagesRes, ← hStgEq, ← hRstEq]
          exact (qseq_bind_pairL_eq StageRegs.qStageRegsStep stages _).trans
            (qStageRegsStep_in_eq stages _ rst _ rfl (by rw [hWbExcValid, hCsrEq]; rfl)),
        rfl, rfl⟩
      hDc := ⟨by change vDc = _; rw [hVDc, hDcNext, qcomb_call_eq DataCache.dcacheNextMod]; rfl,
        by change dcNext.2.1 = _; rw [hDcNext, qcomb_call_eq DataCache.dcacheNextMod],
        by rw [hDcNextIn, ← hRstEq]; rfl, by rw [hDcNextIn, ← hDcEq]; rfl,
        by rw [hDcNextIn]; rfl, by rw [hDcNextIn, hPtwDbusShare, hStgEq, hDcCpuEq]; rfl,
        by rw [hDcNextIn, hDcExecAddr]; rfl, by rw [hDcNextIn]; rfl,
        by rw [hDcNextIn, hDtlbOut, hStgEq]; rfl, by rw [hDcNextIn, hStgEq]; rfl,
        by rw [hDcNextIn]; rfl, by rw [hDcNextIn]; rfl, by rw [hDcNextIn]; rfl,
        by rw [hDcNextIn]; rfl, by rw [hDcNextIn]; rfl⟩
      hAxi := by change axiNext = _; rw [hAxiNext, ← hAxiEq, ← hRstEq, ← hDcMemEq]; rfl }⟩
  exact hMain

/-! ## 3. Standalone Unit Step Lemmas (`DbusAxi`/`BusEnv`, `DataCache`, `StageRegs`) -/

private theorem wayHits4_extract_iff (tags : QVec (BitVec 22) 4) (physTag : BitVec 20)
    (w : Fin 4) :
    (CacheCommon.wayHits4 (var := QType.interp) (fn := QType.interpFn)
      (.const tags) (.const physTag)).interp.extractLsb' w.val 1 = 1#1 ↔
      tagWordValid (qvec4Get tags w) = 1#1 ∧ tagWordAddr (qvec4Get tags w) = physTag := by
  have hEx : ∀ (b3 b2 b1 b0 : BitVec 1),
      let v : BitVec 4 := BitVec.cast (by decide : 1 + 3 = 4)
        (b3 ++ BitVec.cast (by decide : 1 + 2 = 3)
          (b2 ++ BitVec.cast (by decide : 1 + 1 = 2) (b1 ++ b0)))
      v.extractLsb' 0 1 = b0 ∧ v.extractLsb' 1 1 = b1 ∧
      v.extractLsb' 2 1 = b2 ∧ v.extractLsb' 3 1 = b3 := by decide
  have hBit : ∀ t : BitVec 22,
      (t.extractLsb' 0 1 &&& BitVec.ofBool (t.extractLsb' 2 20 == physTag)) = 1#1 ↔
        tagWordValid t = 1#1 ∧ tagWordAddr t = physTag := fun t => by
    rw [bv1_and_eq_one_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, beq_iff_eq.mp (by
        cases h : (t.extractLsb' 2 20 == physTag) <;> simp_all)⟩,
      fun ⟨h1, h2⟩ => ⟨h1, by simp [h2]⟩⟩
  rcases tags with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, tl⟩⟩⟩⟩; cases tl
  rcases w with ⟨wi, hwi⟩
  match wi, hwi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp only [CacheCommon.wayHits4, CacheCommon.tagHit, CacheCommon.tagValid, CacheCommon.tagAddr,
      QExpr.interp, QBinop.interp, QUnop.interp, QPath.get, qvec4Get, QVec.getD]
    first | (rw [(hEx _ _ _ _).1]; exact hBit t0) | (rw [(hEx _ _ _ _).2.1]; exact hBit t1)
          | (rw [(hEx _ _ _ _).2.2.1]; exact hBit t2) | (rw [(hEx _ _ _ _).2.2.2]; exact hBit t3)

local macro "dbus_simp_step" : tactic => `(tactic| simp only [bv1_one_and, bv1_or_one,
  show (0#1 == 1#1) = false by decide, show (1#1 == 1#1) = true by decide,
  show (0#1 == 0#1) = true by decide, show (1#1 == 0#1) = false by decide,
  show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
  show (0#1 : BitVec 1) ≠ 1#1 by decide, show (0#3 == 0#3) = true by decide,
  show (1#3 == 0#3) = false by decide, show (0#3 == 7#3) = false by decide,
  show (1#3 == 7#3) = false by decide, bv1_ofBool_true, bv1_ofBool_false, bv1_zero_and,
  bv1_and_zero, bv1_and_one, bv1_zero_or, bv1_or_zero, Bool.false_eq_true, Bool.true_and,
  Bool.false_and, Bool.and_false, Bool.or_false, ↓reduceIte])

private theorem dbusAxi_busEnv_step_exact
    (axi : DbusAxi.DbusAxiState.interp) (cmdValid cmdWr : BitVec 1) (cmdAddr cmdData : BitVec 32)
    (cmdMask : BitVec 4) (cmdSize : BitVec 3) (env : Bao1xBusEnvState)
    (ibusV : BitVec 1) (ibusA : BitVec 32)
    (hM2s0 : qget(axi.m2s.valid) = 0#1) (hInB0 : qget(axi.inBurst) = 0#1)
    (hForkA : qget(axi.forkAddrEn) = 1#1) (hForkD : qget(axi.forkDataEn) = 1#1)
    (hAw0 : env.awPending = false)
    (hPwEq : qget(axi.pendingWrites) = if env.bValid = 1#1 then 1#3 else 0#3)
    (hNoCmdOnRead : qget(axi.s2m.valid) = 1#1 → qget(axi.s2m.payload.wr) = 0#1 →
      cmdValid = 0#1) :
    let _axiOut := DbusAxi.dbusAxiFullOut.eval axi
    let axiIn : DbusAxi.DbusAxiIn.interp :=
      (cmdValid, (cmdWr, cmdAddr, cmdData, cmdMask, cmdSize, 1#1, ()),
       1#1, 1#1, env.bValid, 1#1, env.rValid, 0#2, env.rData, ())
    let axi' := DbusAxi.dbusAxiNext.eval (0#1, (axi, axiIn))
    let busCmd : Bao1xBusCmd :=
      { ibusCmdValid := ibusV, ibusCmdAddr := ibusA, awValid := qget(_axiOut.axiAw.valid)
      , awAddr := qget(_axiOut.axiAw.addr), awId := qget(_axiOut.axiAw.id)
      , wValid := qget(_axiOut.axiW.valid), wData := qget(_axiOut.axiW.payload.data)
      , wStrb := qget(_axiOut.axiW.payload.strb), bReady := qget(_axiOut.axiBReady)
      , arValid := qget(_axiOut.axiAr.valid), arAddr := qget(_axiOut.axiAr.addr)
      , arLen := qget(_axiOut.axiAr.len), arId := qget(_axiOut.axiAr.id)
      , rReady := qget(_axiOut.axiRReady) }
    let env' := env.step busCmd
    qget(_axiOut.cmdReady) = 1#1 ∧ qget(axi'.m2s.valid) = 0#1 ∧
    qget(axi'.pendingWrites) = (if env'.bValid = 1#1 then 1#3 else 0#3) ∧
    env'.awPending = false ∧
    applyPendingDbusWrites axi' env'.extMem =
      (if cmdValid = 1#1 ∧ cmdWr = 1#1 then
        (applyPendingDbusWrites axi env.extMem).writeMasked32 (wordAlign32 cmdAddr) cmdData cmdMask
      else applyPendingDbusWrites axi env.extMem) ∧
    qget(axi'.rsp.valid) = env.rValid ∧ qget(axi'.rsp.error) = 0#1 ∧
    qget(axi'.rsp.data) = env.rData ∧
    ((qget(axi.s2m.valid) = 0#1 ∨ qget(axi.s2m.payload.wr) = 1#1) →
      qget(axi'.s2m.valid) = cmdValid ∧
      (cmdValid = 1#1 → qget(axi'.s2m.payload.wr) = cmdWr ∧
        qget(axi'.s2m.payload.address) = cmdAddr ∧
        qget(axi'.s2m.payload.mask) = cmdMask ∧ qget(axi'.s2m.payload.size) = cmdSize) ∧
      env'.extMem = applyPendingDbusWrites axi env.extMem ∧
      (env.rValid = 0#1 → env'.rValid = 0#1) ∧
      (env.rValid = 1#1 → env.rRem = 0#8 → env'.rValid = 0#1) ∧
      (env.rValid = 1#1 → env.rRem ≠ 0#8 → env'.rValid = 1#1 ∧ env'.rRem = env.rRem - 1#8 ∧
        env'.rAddr = env.rAddr + 4#32 ∧ env'.rData = env'.extMem.readWord32 (env.rAddr + 4#32))) ∧
    (qget(axi.s2m.valid) = 1#1 → qget(axi.s2m.payload.wr) = 0#1 → env.bValid = 1#1 →
      qget(axi'.s2m) = qget(axi.s2m) ∧ env'.extMem = env.extMem ∧
      (env.rValid = 0#1 → env'.rValid = 0#1)) ∧
    (qget(axi.s2m.valid) = 1#1 → qget(axi.s2m.payload.wr) = 0#1 → env.bValid = 0#1 →
      qget(axi'.s2m.valid) = 0#1 ∧ env'.extMem = env.extMem ∧
      (env.rValid = 0#1 → env'.rValid = 1#1 ∧
        env'.rAddr = wordAlign32 qget(axi.s2m.payload.address) ∧
        env'.rData = env.extMem.readWord32 (wordAlign32 qget(axi.s2m.payload.address)) ∧
        env'.rRem = (if (qget(axi.s2m.payload.size) == 5#3) = true then 7#8 else 0#8))) := by
  rcases axi with ⟨⟨mV, mPay, ⟨⟩⟩, ⟨sV, ⟨sWr, sAdr, sDat, sMsk, sSz, sLst, ⟨⟩⟩, ⟨⟩⟩,
    pw, inB, fA, fD, rsp, ⟨⟩⟩
  rcases env with ⟨cM, bA, bAd, bI, eM, awP, awA, awI, rV, rD, rAd, rRm, rId, bV, bId⟩
  dsimp only [QPath.get, QType.structGetAt] at hM2s0 hInB0 hForkA hForkD hPwEq hNoCmdOnRead
  dsimp only at hAw0 hPwEq
  subst hM2s0; subst hInB0; subst hForkA; subst hForkD; subst hAw0; subst hPwEq
  have hRdNoAr : ∀ (extN : PhysMem),
      let rd := if rV == 1#1 then
        if (1#1 : BitVec 1) == 0#1 then (1#1, rD, rAd, rRm, rId)
        else if rRm != 0#8 then
          (1#1, extN.readWord32 (rAd + 4#32), rAd + 4#32, rRm - 1#8, rId)
        else (0#1, rD, rAd, 0#8, rId)
      else (0#1, rD, rAd, 0#8, rId)
      (rV = 0#1 → rd.1 = 0#1) ∧
      (rV = 1#1 → rRm = 0#8 → rd.1 = 0#1) ∧
      (rV = 1#1 → rRm ≠ 0#8 → rd.1 = 1#1 ∧ rd.2.2.2.1 = rRm - 1#8 ∧
        rd.2.2.1 = rAd + 4#32 ∧ rd.2.1 = extN.readWord32 (rAd + 4#32)) := fun extN =>
    ⟨fun h0 => by simp [h0], fun h1 h0 => by simp [h1, h0], fun h1 hNe => by simp [h1, hNe]⟩
  dsimp only [QCombModule.eval, DbusAxi.dbusAxiFullOut, DbusAxi.dbusAxiNext, mkCombE,
    DbusAxi.dbusAxiFullOutBody, DbusAxi.dbusAxiNextBody, DbusAxi.haltWhen, DbusAxi.stepFork2,
    DbusAxi.stepM2sPipe, DbusAxi.stepS2mPipe, applyPendingDbusWrites, applyDbusCmdStage,
    Bao1xBusEnvState.step, DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
    DbusAxi.DbusCmdStage, DbusAxi.DbusCmdStageRec.qtype, DbusAxi.DbusCmdPayload,
    DbusAxi.DbusCmdPayloadRec.qtype, DbusAxi.DbusAxiOut, DbusAxi.DbusAxiOutRec.qtype,
    AxiSlaveAddrChan.qtype, AxiWChan.qtype, AxiWPayload.qtype, AxiBurst.incr, AxiResp.okay,
    DbusAxi.DbusAxiIn, DbusAxi.DbusAxiInRec.qtype,
    DbusAxi.Fork2StepOut, DbusAxi.Fork2StepOutRec.qtype, DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype,
    QExpr.btrue, QExpr.bfalse,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases sV with rfl | rfl
  · rcases bv1_cases bV with rfl | rfl <;>
    rcases bv1_cases cmdValid with rfl | rfl <;> rcases bv1_cases cmdWr with rfl | rfl <;>
      (dbus_simp_step;
       refine ⟨trivial, trivial, by decide, trivial, by simp, trivial, by decide, trivial,
         fun _ => ⟨trivial, fun _ => ⟨trivial, trivial, trivial, trivial⟩, trivial, hRdNoAr _⟩,
         fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
  · rcases bv1_cases sWr with rfl | rfl
    · have hCmd0 : cmdValid = 0#1 := hNoCmdOnRead rfl rfl; subst hCmd0
      rcases bv1_cases bV with rfl | rfl
      · dbus_simp_step
        refine ⟨trivial, trivial, by decide, trivial, by simp, trivial, by decide, trivial,
          fun h => by rcases h with h | h <;> exact absurd h (by decide),
          fun _ _ h => absurd h (by decide), fun _ _ _ => ⟨trivial, trivial, fun hR0 => by
            simp only [hR0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : sSz = 5#3
            · subst h5; simp
            · simp [beq_false_of_ne h5]⟩⟩
      · dbus_simp_step
        refine ⟨trivial, trivial, by decide, trivial, by simp, trivial, by decide, trivial,
          fun h => by rcases h with h | h <;> exact absurd h (by decide),
          fun _ _ _ => ⟨rfl, trivial, fun hR0 => by simp [hR0]⟩,
          fun _ _ h => absurd h (by decide)⟩
    · rcases bv1_cases bV with rfl | rfl <;>
      rcases bv1_cases cmdValid with rfl | rfl <;> rcases bv1_cases cmdWr with rfl | rfl <;>
        (dbus_simp_step;
         refine ⟨trivial, trivial, by decide, trivial, by simp, trivial, by decide, trivial,
           fun _ => ⟨trivial, fun _ => ⟨trivial, trivial, trivial, trivial⟩, trivial, hRdNoAr _⟩,
           fun _ h => absurd h (by decide), fun _ h => absurd h (by decide)⟩)

private theorem extract_zero_four (w : Fin 4) : (0#4 : BitVec 4).extractLsb' w.val 1 = 0#1 := by
  rcases w with ⟨wi, hwi⟩; match wi, hwi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
private theorem bv32_and_allOnes (x : BitVec 32) : x &&& 0xFFFFFFFF#32 = x := by
  change x &&& BitVec.allOnes 32 = x; exact BitVec.and_allOnes
private theorem bv22_and_allOnes (x : BitVec 22) : x &&& 4194303#22 = x := by
  change x &&& BitVec.allOnes 22 = x; exact BitVec.and_allOnes
private theorem applyPendingDbusWrites_eq_of_no_wr (st : DbusAxi.DbusAxiState.interp) (m : PhysMem)
    (hM0 : qget(st .m2s.valid) = 0#1)
    (hS : qget(st .s2m.valid) = 0#1 ∨ qget(st .s2m.payload.wr) = 0#1) :
    applyPendingDbusWrites st m = m := by
  rcases st with ⟨⟨mV, mP, ⟨⟩⟩, ⟨sV, ⟨sW, sA, sD, sM, sS, sL, ⟨⟩⟩, ⟨⟩⟩, pW, iB, fA, fD, rsp, ⟨⟩⟩
  dsimp only [applyPendingDbusWrites, applyDbusCmdStage, QPath.get, QType.structGetAt] at hM0 hS ⊢
  subst hM0; rcases hS with h | h <;> (subst h; simp)
private theorem qvec4Get_modify4 {α : Type} (x0 : α) (f0 f1 f2 f3 : α → α) (w : Fin 4) :
    qvec4Get (((((QVec.replicate 4 x0).modify (0#2).toNat f0).modify (1#2).toNat f1).modify
      (2#2).toNat f2).modify (3#2).toNat f3) w =
      match w with
      | ⟨0, _⟩ => f0 x0 | ⟨1, _⟩ => f1 x0 | ⟨2, _⟩ => f2 x0 | ⟨3, _⟩ => f3 x0 := by
  rcases w with ⟨wi, hwi⟩; match wi, hwi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
private theorem aluCtrl_toQ_ofQ (b : BitVec 2) : (AluCtrl.ofQ b).toQ = b := by
  rcases bv2_cases b with rfl | rfl | rfl | rfl <;> rfl
private theorem mkDecExCtrl_aluCtrl (c : Decode.DecodedCtrl.interp) :
    (StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (.const c) (.const 0#1)).interp).aluCtrl =
      (Decode.DecodedCtrlRec.ofQ c).aluCtrl.toQ := (aluCtrl_toQ_ofQ _).symm
private theorem bv10_append_eq_parts {a c : BitVec 7} {b d : BitVec 3}
    (h : a ++ b = BitVec.cast (by decide : 7 + 3 = 10) (c ++ d)) : a = c ∧ b = d :=
  ⟨by apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun x : BitVec 10 => x.getLsbD (3 + i)) h
      simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, show ¬(3 + i < 3) by omega,
        show 3 + i - 3 = i by omega, ↓reduceIte] at hb; exact hb,
   by apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun x : BitVec 10 => x.getLsbD i) h
      simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, ↓reduceIte] at hb; exact hb⟩

private theorem dcacheNext_step_spec (dcIn : DataCache.DCacheNextIn.interp)
    (hRst0 : dcIn.1 = 0#1)
    (hFlDone : (dcCtrlFlusherCounter (dcCtrl dcIn.2.1)).extractLsb' 7 1 = 1#1) :
    let st := dcIn.2.1; let p2 := dcIn.2.2.1; let ex := dcIn.2.2.2.1
    let ms := dcIn.2.2.2.2.1; let wb := dcIn.2.2.2.2.2.1; let fm := dcIn.2.2.2.2.2.2.1
    let rd := dcIn.2.2.2.2.2.2.2.1
    let c := dcCtrl st; let sBPhys := qget(st.stageBMmu.physicalAddress)
    let refillWr := dcCtrlLoaderValid c &&& fm.2.2.2.2.1
    let ldrDone := refillWr &&& BitVec.ofBool (dcCtrlLoaderCounter c == 7#3)
    let cpuCacheWr := wb.1 &&& (BitVec.ofBool (st.2.1.2.1 == 0#1) &&& (st.2.2.1.2.1.1 &&&
      (BitVec.ofBool (BitVec.ofBool (st.2.2.1.2.2.2.2.2.1 == 0#4) == 0#1) &&&
       (BitVec.ofBool (p2.2.2.2.1 == 0#1) &&&
        (BitVec.ofBool (p2.2.2.2.2.1 == 0#1) &&& BitVec.ofBool (p2.2.1 == 0#1))))))
    let dataWrValid := refillWr ||| cpuCacheWr
    let dataWrWay := if (refillWr != 0#1) = true then dcCtrlLoaderWays c else st.2.2.1.2.2.2.2.2.1
    let dataWrAddr := if (refillWr != 0#1) = true
      then BitVec.cast (by decide : 7 + 3 = 10) (sBPhys.extractLsb' 5 7 ++ dcCtrlLoaderCounter c)
      else sBPhys.extractLsb' 2 10
    let dataWrData := if (refillWr != 0#1) = true then fm.2.2.2.2.2.1
      else if (st.2.2.1.2.1.2.2.2.1 != 0#1) = true then c.1 else wb.2.2.2.1
    let dataWrMask := if (refillWr != 0#1) = true then 0xF#4 else st.2.2.1.2.2.2.2.2.2.1
    let out := DataCache.dcacheNextMod.eval dcIn
    let st' := out.1; let c' := dcCtrl st'; let sram := out.2.1
    let wbAdv := BitVec.ofBool (wb.2.1 == 0#1)
    let mmuAdv := wbAdv &&& BitVec.ofBool ((p2.2.2.1 ||| dcCtrlLoaderValid c) == 0#1)
    dcCtrlLoaderValid c' = (BitVec.ofBool (ldrDone == 0#1) &&& (p2.2.2.1 ||| dcCtrlLoaderValid c)) ∧
    dcCtrlLoaderCounter c' = (if (refillWr != 0#1) = true then dcCtrlLoaderCounter c + 1#3
      else dcCtrlLoaderCounter c) ∧
    dcCtrlLoaderWays c' = (if (BitVec.ofBool (dcCtrlLoaderValid c == 0#1) != 0#1) = true
      then BitVec.cast (by decide : 3 + 1 = 4)
        ((dcCtrlLoaderWays c).extractLsb' 0 3 ++ (dcCtrlLoaderWays c).extractLsb' 3 1)
      else dcCtrlLoaderWays c) ∧
    dcCtrlLoaderError c' = (BitVec.ofBool (ldrDone == 0#1) &&&
      ((refillWr &&& fm.2.2.2.2.2.2.1) ||| dcCtrlLoaderError c)) ∧
    dcCtrlLoaderValidPrev c' = dcCtrlLoaderValid c ∧
    dcCtrlMemCmdSent c' = (BitVec.ofBool (wbAdv == 0#1) &&&
      ((p2.2.2.2.2.2.1 &&& fm.2.2.2.1) ||| dcCtrlMemCmdSent c)) ∧
    qget(st'.stageBMmu.physicalAddress) =
      (if (mmuAdv != 0#1) = true then ms.2.2.2.1.1 else sBPhys) ∧
    qget(st'.stageB.waysHits) =
      (if (wbAdv != 0#1) = true then
        (CacheCommon.wayHits4 (var := QType.interp) (fn := QType.interpFn)
          (.const rd.2.1) (.const (ms.2.2.2.1.1.extractLsb' 12 20))).interp
      else st.2.2.1.2.2.2.2.2.1) ∧
    (∀ w : Fin 4,
      let tc := qvec4Get sram.2.1 w
      ramWrEn (ramCmdWr tc) = (ldrDone &&& (dcCtrlLoaderWays c).extractLsb' w.val 1) ∧
      (ldrDone = 1#1 → ramWrAddr (ramCmdWr tc) = sBPhys.extractLsb' 5 7 ∧
        tagWordValid (ramWrData (ramCmdWr tc)) = 1#1 ∧
        tagWordError (ramWrData (ramCmdWr tc)) =
          (dcCtrlLoaderError c ||| (fm.2.2.2.2.1 &&& fm.2.2.2.2.2.2.1)) ∧
        tagWordAddr (ramWrData (ramCmdWr tc)) = sBPhys.extractLsb' 12 20) ∧
      ramRdEn (ramCmdRd tc) = (ex.1 &&& BitVec.ofBool (ms.2.1 == 0#1)) ∧
      ramRdAddr (ramCmdRd tc) = ex.2.1.extractLsb' 5 7) ∧
    (∀ w : Fin 4,
      let dc := qvec4Get sram.1 w
      ramWrEn (ramCmdWr dc) = (dataWrValid &&& dataWrWay.extractLsb' w.val 1) ∧
      ramWrMask (ramCmdWr dc) = dataWrMask ∧
      ramWrAddr (ramCmdWr dc) = dataWrAddr ∧
      ramWrData (ramCmdWr dc) = dataWrData) := by
  rcases dcIn with ⟨rst, ⟨sA, ⟨phys, isIo, mRest⟩,
    ⟨ways, ⟨wr, sz, lrsc, isAmo, aSwp, aAlu, ⟨⟩⟩, tErrs, cols, unal, wHits, mask, ⟨⟩⟩,
    ⟨amoR, amoV, flW, flC, flS, lrRes, mcS, lVld, lCnt, lWays, lErr, lVldP, ⟨⟩⟩, ⟨⟩⟩,
    ⟨p2Amo, p2Ab, p2Ldr, p2Aw, p2Sc, p2Mc, p2Redo, ⟨⟩⟩,
    ⟨exV, exA, exR, ⟨⟩⟩, ⟨msV, msStk, msA, ⟨msPhys, msMmuR⟩, ⟨⟩⟩, ⟨wbV, wbStk, wbFi, wbStD, ⟨⟩⟩,
    ⟨flV, flSL, flId, mcRdy, mrV, mrD, mrE, ⟨⟩⟩, ⟨rdD, rdT, ⟨⟩⟩, ⟨⟩⟩
  dsimp only at hRst0 hFlDone; subst hRst0
  dsimp only [QCombModule.eval, DataCache.dcacheNextMod, DataCache.dcacheNextFn,
    DataCache.dcacheNextBody, CacheCommon.dcacheCfg, CacheCommon.beatLast, CacheCommon.beatStep,
    CacheCommon.victimStep, CacheCommon.victimWayMask4, CacheCommon.tagWriteMux,
    CacheCommon.mkTagWord, CacheCommon.mkWayRamFanout4, CacheCommon.mkRamCmd,
    DataCache.DCacheNextIn, DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut,
    DataCache.DCacheNextOutRec.qtype, DataCache.DCacheSramCmds,
    DataCache.DCacheSramCmdsRec.qtype, DataCache.DataCacheState, DataCache.DataCacheStateRec.qtype,
    DataCache.DCacheStageA, DataCache.DCacheStageARec.qtype, DataCache.DCacheMmuRsp,
    DataCache.DCacheMmuRspRec.qtype, DataCache.DCacheStageB, DataCache.DCacheStageBRec.qtype,
    DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype, DataCache.DCacheWbInternal,
    DataCache.DCacheWbInternalRec.qtype, DataCache.DCacheExecIn, DataCache.DCacheExecInRec.qtype,
    DataCache.DCacheMemIn, DataCache.DCacheMemInRec.qtype, DataCache.DCacheWbCtrlIn,
    DataCache.DCacheWbCtrlInRec.qtype, DataCache.DCacheFlushMemIn,
    DataCache.DCacheFlushMemInRec.qtype, DataCache.DCacheSramRdIn,
    DataCache.DCacheSramRdInRec.qtype, Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, QFns.interp,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp, dcCtrl,
    dcCtrlLoaderValid, dcCtrlLoaderCounter, dcCtrlLoaderWays, dcCtrlLoaderError,
    dcCtrlLoaderValidPrev, dcCtrlMemCmdSent, dcCtrlFlusherCounter] at hFlDone ⊢
  rw [hFlDone]
  simp only [show (1#1 == 0#1) = false by decide, show (0#1 != 0#1) = false by decide,
    bv1_ofBool_false, bv1_zero_and, bv1_zero_or, bv1_or_zero, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, rfl, trivial, trivial, ?_, ?_, fun w => ?_, fun w => ?_⟩
  · rcases bv1_cases wbStk with rfl | rfl <;> rcases bv1_cases p2Ldr with rfl | rfl <;>
      rcases bv1_cases lVld with rfl | rfl <;> simp
  · rcases bv1_cases wbStk with rfl | rfl <;> simp
  · have hLd : ∀ (e : BitVec 1),
        tagWordValid (BitVec.cast (by decide : 20 + 2 = 22)
          (phys.extractLsb' 12 20 ++ BitVec.cast (by decide : 1 + 1 = 2) (e ++ 1#1))) = 1#1 ∧
        tagWordError (BitVec.cast (by decide : 20 + 2 = 22)
          (phys.extractLsb' 12 20 ++ BitVec.cast (by decide : 1 + 1 = 2) (e ++ 1#1))) = e ∧
        tagWordAddr (BitVec.cast (by decide : 20 + 2 = 22)
          (phys.extractLsb' 12 20 ++ BitVec.cast (by decide : 1 + 1 = 2) (e ++ 1#1))) =
            phys.extractLsb' 12 20 := fun e =>
      ⟨by apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [tagWordValid, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
            BitVec.getLsbD_append]; grind,
       by apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [tagWordError, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
            BitVec.getLsbD_append]; grind,
       by apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [tagWordAddr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
            BitVec.getLsbD_append]; grind⟩
    rw [qvec4Get_modify4]
    rcases w with ⟨wi, hwi⟩
    match wi, hwi with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      dsimp only [ramWrEn, ramWrAddr, ramWrData, ramRdEn, ramRdAddr, ramCmdWr, ramCmdRd,
        QPath.get, QType.structGetAt]
      refine ⟨?_, fun hL1 => ?_, rfl, rfl⟩
      · rcases bv1_cases lVld with rfl | rfl <;> rcases bv1_cases mrV with rfl | rfl <;>
          simp [bv1_one_and]
        rcases bv1_cases (BitVec.ofBool (lCnt == 7#3)) with h | h <;> (rw [h]; simp)
      · have h1 := (bv1_and_eq_one_iff _ _).mp hL1
        have h2 := (bv1_and_eq_one_iff _ _).mp h1.1
        obtain ⟨rfl, rfl⟩ := h2
        have h7 : BitVec.ofBool (lCnt == BitVec.allOnes 3) = 1#1 := h1.2
        simp only [bv1_one_and, h7, show (1#1 != 0#1) = true by decide, ↓reduceIte]
        exact ⟨trivial, hLd _⟩
  · rcases w with ⟨wi, hwi⟩
    match wi, hwi with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      dsimp only [qvec4Get, ramWrEn, ramWrMask, ramWrAddr, ramWrData, ramCmdWr,
        QPath.get, QType.structGetAt]
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem stageRegsNext_mem_wb_exact
    (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp) :
    let st' := (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    st'.2.2.1.1 = (if (arb.2.2.2.2.2.2.2.2.1 == 0#1) = true
      then (st.2.1.1 &&& arb.2.2.2.2.2.2.1)
      else (BitVec.ofBool (arb.2.2.2.2.2.2.2.2.2.1 == 0#1) &&& st.2.2.1.1)) ∧
    st'.2.2.1.2.2.2.1.2.2.2.1 = (if (arb.2.2.2.2.2.2.2.2.1 == 0#1) = true
      then st.2.1.2.2.2.1.1.2.2.2.1 else st.2.2.1.2.2.2.1.2.2.2.1) ∧
    st'.2.1.1 = (if (arb.2.2.2.2.2.1 == 0#1) = true
      then (st.1.1 &&& arb.2.2.2.1)
      else (BitVec.ofBool (arb.2.2.2.2.2.2.2.1 == 0#1) &&& st.2.1.1)) ∧
    st'.2.1.2.2.2.1.1.2.2.2.1 = (if (arb.2.2.2.2.2.1 == 0#1) = true
      then st.1.2.2.2.2.1.1.1.2.2.2.1 else st.2.1.2.2.2.1.1.2.2.2.1) ∧
    st'.2.1.2.2.2.2.2.2.1 = (if (arb.2.2.2.2.2.1 == 0#1) = true
      then (if (dp.2.2.2.2.2.2.2.2.2.2.2.2.1 != 0#1) = true
        then dp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else dp.2.2.2.2.2.2.1)
      else st.2.1.2.2.2.2.2.2.1) := by
  rcases st with ⟨ex, mem, wb, ptw, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases dp with ⟨dPc, dIns, dRvc, dC, dRs1, dRs2, aOut, bDo, bHi, shR, stD, mRf, fDp, pAdr, dcR,
    mCl, ⟨⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rcases bv1_cases wS with rfl | rfl <;> rcases bv1_cases mS with rfl | rfl <;> rfl)

private theorem fourStageArb_dc_props (inp : PipeArb.FourStageArbIn.interp) :
    let ex := inp.2.2.1; let mem := inp.2.2.2.1; let wb := inp.2.2.2.2.1
    let o := PipeArb.fourStageArb.eval inp
    o.2.2.2.1.2.2.2.1 = (wb.2.1 ||| wb.2.2.1) ∧
    o.2.2.2.1.2.1 = (wb.2.2.2.2.2.1 ||| wb.2.2.2.1) ∧
    o.2.2.1.2.1 = (mem.2.2.2.2.2.1 ||| (wb.2.2.2.2.1 ||| (wb.2.2.2.1 ||| mem.2.2.2.1))) ∧
    o.2.2.1.2.2.2.1 = (mem.2.1 ||| (mem.2.2.1 ||| o.2.2.2.1.2.2.2.1)) ∧
    o.2.2.1.2.2.2.2.1 =
      (BitVec.ofBool (o.2.2.1.2.2.2.1 == 0#1) &&& BitVec.ofBool (o.2.2.1.2.1 == 0#1)) ∧
    o.2.1.2.1 = (ex.2.2.2.2.2.1 ||| (mem.2.2.2.2.1 |||
      ((wb.2.2.2.2.1 ||| (wb.2.2.2.1 ||| mem.2.2.2.1)) ||| ex.2.2.2.1))) ∧
    o.2.1.2.2.2.1 = (ex.2.1 ||| (ex.2.2.1 ||| (o.2.2.1.2.2.2.1 ||| o.2.2.2.1.2.2.2.1))) ∧
    o.2.1.2.2.2.2.1 =
      (BitVec.ofBool (o.2.1.2.2.2.1 == 0#1) &&& BitVec.ofBool (o.2.1.2.1 == 0#1)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Bare-M-mode M2 `DataCache` Wave-2 internal/bus/control specification (for `cmdReady = 1#1`). -/
private theorem dcacheWbComb_m2_full_spec (inp : DataCache.DCacheWbCombIn.interp)
    (hWbV : inp.2.1 = 1#1) (hNotIo : inp.1.2.1.2.1 = 0#1) (hNoPage : inp.1.2.1.2.2.1 = 0#1)
    (hAllowR : inp.1.2.1.2.2.2.1 = 1#1) (hAllowW : inp.1.2.1.2.2.2.2.1 = 1#1)
    (hNoExc : inp.1.2.1.2.2.2.2.2.1 = 0#1) (hNoRef : inp.1.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoLrsc : inp.1.2.2.1.2.1.2.2.1 = 0#1) (hNoAmo : inp.1.2.2.1.2.1.2.2.2.1 = 0#1)
    (hAligned : inp.1.2.2.1.2.2.2.2.1 = 0#1)
    (hNoTagErr : (inp.1.2.2.1.2.2.2.2.2.1 &&& inp.1.2.2.1.2.2.1) = 0#4)
    (hCmdRdy : inp.2.2.2.1 = 1#1) :
    let out := DataCache.dcacheWbCombMod.eval inp
    let cpu := out.1; let mem := out.2.1; let p2 := out.2.2.1
    let phys := inp.1.2.1.1; let wr := inp.1.2.2.1.2.1.1
    let wHits := inp.1.2.2.1.2.2.2.2.2.1; let mask := inp.1.2.2.1.2.2.2.2.2.2.1
    let mcS := inp.1.2.2.2.1.2.2.2.2.2.2.1
    let lVld := inp.1.2.2.2.1.2.2.2.2.2.2.2.1
    let lVldP := inp.1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
    cpu.2.1 = lVld ∧
    cpu.2.2.2.2.2.2.1 = 0#1 ∧ cpu.2.2.2.2.2.2.2.1 = 0#1 ∧ cpu.2.2.2.2.2.2.2.2.1 = 0#1 ∧
    p2.2.1 = 0#1 ∧ p2.2.2.2.1 = 0#1 ∧ p2.2.2.2.2.1 = 0#1 ∧
    (wr = 1#1 →
      mem.1 = 1#1 ∧ mem.2.1 = 1#1 ∧ mem.2.2.2.1 = phys ∧ mem.2.2.2.2.1 = inp.2.2.1 ∧
      mem.2.2.2.2.2.1 = mask ∧ p2.2.2.1 = 0#1 ∧ p2.2.2.2.2.2.1 = 1#1 ∧ cpu.2.2.2.1 = 0#1) ∧
    (wr = 0#1 →
      mem.2.1 = 0#1 ∧
      p2.2.2.1 = BitVec.ofBool (wHits == 0#4) ∧
      mem.1 = (BitVec.ofBool (wHits == 0#4) &&& BitVec.ofBool (mcS == 0#1)) ∧
      p2.2.2.2.2.2.1 = mem.1 ∧
      (wHits = 0#4 →
        mem.2.2.2.1 = dcLineBase phys ∧ mem.2.2.2.2.2.2.1 = 5#3 ∧
        cpu.2.2.2.1 = 1#1 ∧ (lVld = 0#1 → cpu.2.2.2.2.2.2.2.2.2.2.1 = 0#1))) ∧
    (lVld = 1#1 → lVldP = 0#1 → cpu.2.2.2.2.2.2.2.2.2.2.1 = 1#1) := by
  rcases inp with ⟨⟨sA, ⟨phys, isIo, isPg, aR, aW, mExc, mRef, ⟨⟩⟩,
    ⟨ways, ⟨wr, sz, lrsc, isAmo, aSwp, aAlu, ⟨⟩⟩, tErrs, cols, unal, wHits, mask, ⟨⟩⟩,
    ⟨amoR, amoV, flW, flC, flS, lrRes, mcS, lVld, lCnt, lWays, lErr, lVldP, ⟨⟩⟩, ⟨⟩⟩,
    wbV, stData, mcRdy, mrV, mrD, mrE, ⟨⟩⟩
  dsimp only at hWbV hNotIo hNoPage hAllowR hAllowW hNoExc hNoRef hNoLrsc hNoAmo hAligned
  dsimp only at hNoTagErr hCmdRdy
  subst hWbV; subst hNotIo; subst hNoPage; subst hAllowR; subst hAllowW
  subst hNoExc; subst hNoRef; subst hNoLrsc; subst hNoAmo; subst hAligned; subst hCmdRdy
  dsimp only [QCombModule.eval, DataCache.dcacheWbCombMod, DataCache.dcacheWbCombFn,
    DataCache.dcacheWbCombBody, Mmu.dtlbFault, DataCache.DCacheWbCombIn,
    DataCache.DCacheWbCombInRec.qtype, DataCache.DCacheWbCombOut,
    DataCache.DCacheWbCombOutRec.qtype, DataCache.DCacheCpuOut, DataCache.DCacheCpuOutRec.qtype,
    DataCache.DCacheMemCmdOut, DataCache.DCacheMemCmdOutRec.qtype, DataCache.DCacheWbInternal,
    DataCache.DCacheWbInternalRec.qtype, DataCache.DataCacheState,
    DataCache.DataCacheStateRec.qtype, DataCache.DCacheStageA, DataCache.DCacheStageARec.qtype,
    DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype, DataCache.DCacheStageB,
    DataCache.DCacheStageBRec.qtype, DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
    Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, Mmu.DtlbFaultOut.qtype, QExpr.bfalse, QExpr.btrue,
    dcLineBase, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
    QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QType.interp]
  rw [hNoTagErr]
  simp only [show (0#4 == 0#4) = true by decide, show (1#1 == 0#1) = false by decide,
    show (0#1 == 0#1) = true by decide, show (0#1 != 0#1) = false by decide, bv1_ofBool_true,
    bv1_ofBool_false, bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_and_one, bv1_zero_or,
    bv1_or_zero, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_, ?_, ?_⟩
  · intro hWr1; subst hWr1; simp [bv1_or_one]
  · intro hWr0; subst hWr0
    simp only [show (0#1 == 0#1) = true by decide, bv1_ofBool_true, bv1_and_zero, bv1_one_and,
      bv1_or_zero]
    have hDbl : ∀ b : BitVec 1, BitVec.ofBool (BitVec.ofBool (b == 0#1) == 0#1) = b := by
      intro b; rcases bv1_cases b with rfl | rfl <;> decide
    refine ⟨trivial, hDbl _, ?_, ?_, fun hWh0 => ?_⟩
    · by_cases h0 : wHits = 0#4
      · subst h0; simp [bv1_one_and]
      · simp [beq_false_of_ne h0]
    · by_cases h0 : wHits = 0#4
      · subst h0; simp
      · simp
    · subst hWh0; simp only [show (0#4 == 0#4) = true by decide, bv1_ofBool_true, bv1_ofBool_false,
        show (1#1 == 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        show (0#1 == 0#1) = true by decide, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, fun hLv0 => by subst hLv0; simp⟩
  · intro hLv1 hLvp0; subst hLv1; subst hLvp0; simp [bv1_or_one]

private theorem dcacheWbComb_invalid_full (inp : DataCache.DCacheWbCombIn.interp)
    (hWb0 : inp.2.1 = 0#1) :
    let out := DataCache.dcacheWbCombMod.eval inp
    out.1.2.1 = inp.1.2.2.2.1.2.2.2.2.2.2.2.1 ∧
    out.2.1.1 = 0#1 ∧ out.2.2.1.2.2.1 = 0#1 ∧ out.2.2.1.2.2.2.2.2.1 = 0#1 := by
  rcases inp with ⟨st, wbV, stData, mcRdy, mrV, mrD, mrE, ⟨⟩⟩; dsimp only at hWb0; subst hWb0
  exact ⟨rfl, by change (0#1 &&& _) = 0#1; simp, by change (0#1 &&& _) = 0#1; simp,
    by change (0#1 &&& _) = 0#1; simp⟩

private theorem wbCommit_redo_zero (inp : PipeArb.WbCommitIn.interp)
    (hDcr : inp.2.2.2.2.2.1 = 0#1) : (PipeArb.wbCommitEval.eval inp).2.1 = 0#1 := by
  rcases inp with ⟨wv, wme, wds, wrf, wenv, dcr, dch, dca, dcm, dcu, ⟨⟩⟩
  dsimp only at hDcr; subst hDcr
  dsimp only [QCombModule.eval, PipeArb.wbCommitEval, mkCombE, PipeArb.wbCommitBody,
    PipeArb.WbCommitIn, PipeArb.WbCommitInRec.qtype, PipeArb.WbCommit, PipeArb.WbCommitRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp
private theorem wbCommit_stuck_zero (inp : PipeArb.WbCommitIn.interp)
    (hWds : inp.2.2.1 = 0#1) (hDch : inp.2.2.2.2.2.2.1 = 0#1) :
    (PipeArb.wbCommitEval.eval inp).2.2.2.1 = 0#1 := by
  rcases inp with ⟨wv, wme, wds, wrf, wenv, dcr, dch, dca, dcm, dcu, ⟨⟩⟩
  dsimp only at hWds hDch; subst hWds hDch
  dsimp only [QCombModule.eval, PipeArb.wbCommitEval, mkCombE, PipeArb.wbCommitBody,
    PipeArb.WbCommitIn, PipeArb.WbCommitInRec.qtype, PipeArb.WbCommit, PipeArb.WbCommitRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp


/-! ## 4. Modular Preservation Helpers & Main `dcacheBusInv_preserve` -/

private theorem wbComb_m2_of_spec {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {w : StageGhostEntry} {regs0 : Fin 32 → BitVec 32}
    {mem0 : PhysMem} (hWs : WbStageSpec s env w regs0 mem0) (v : DCacheStepView s.1 inp)
    (hDcV1 : v.dcWbValid = 1#1) (hM1 : w.ctrl.memEn = 1#1) (hCmdRdy1 : v.axiOut.1 = 1#1) :
    let dc := v.dcComb; let cpu := dc.1; let mem := dc.2.1; let p2 := dc.2.2.1
    let phys := qget((cpuDCache s.1) .stageBMmu.physicalAddress)
    let wHits := (cpuDCache s.1).2.2.1.2.2.2.2.2.1
    let mcS := dcCtrlMemCmdSent (dcCtrl (cpuDCache s.1))
    let lVld := dcCtrlLoaderValid (dcCtrl (cpuDCache s.1))
    let lVldP := dcCtrlLoaderValidPrev (dcCtrl (cpuDCache s.1))
    cpu.2.1 = lVld ∧ cpu.2.2.2.2.2.2.1 = 0#1 ∧ cpu.2.2.2.2.2.2.2.1 = 0#1 ∧
    cpu.2.2.2.2.2.2.2.2.1 = 0#1 ∧ p2.2.1 = 0#1 ∧ p2.2.2.2.1 = 0#1 ∧ p2.2.2.2.2.1 = 0#1 ∧
    (w.ctrl.memWr = 1#1 →
      mem.1 = 1#1 ∧ mem.2.1 = 1#1 ∧ mem.2.2.2.1 = phys ∧
      mem.2.2.2.2.1 = (cpuStages s.1).2.2.1.2.2.2.2.2.1 ∧
      mem.2.2.2.2.2.1 = (cpuDCache s.1).2.2.1.2.2.2.2.2.2.1 ∧
      p2.2.2.1 = 0#1 ∧ p2.2.2.2.2.2.1 = 1#1 ∧ cpu.2.2.2.1 = 0#1) ∧
    (w.ctrl.memWr = 0#1 →
      mem.2.1 = 0#1 ∧ p2.2.2.1 = BitVec.ofBool (wHits == 0#4) ∧
      mem.1 = (BitVec.ofBool (wHits == 0#4) &&& BitVec.ofBool (mcS == 0#1)) ∧
      p2.2.2.2.2.2.1 = mem.1 ∧
      (wHits = 0#4 →
        mem.2.2.2.1 = dcLineBase phys ∧ mem.2.2.2.2.2.2.1 = 5#3 ∧
        cpu.2.2.2.1 = 1#1 ∧ (lVld = 0#1 → cpu.2.2.2.2.2.2.2.2.2.2.1 = 0#1))) ∧
    (lVld = 1#1 → lVldP = 0#1 → cpu.2.2.2.2.2.2.2.2.2.2.1 = 1#1) := by
  have hMs := hWs.memStageBMatch hM1
  have hF := dcacheWbComb_m2_full_spec (cpuDCache s.1, v.dcWbValid,
    (cpuStages s.1).2.2.1.2.2.2.2.2.1, v.axiOut.1, v.axiOut.2.1.1, v.axiOut.2.1.2.2.1,
    v.axiOut.2.1.2.1, ()) hDcV1 hMs.2.2.2.2.1 hMs.2.2.2.2.2.1 hMs.2.2.2.2.2.2.1
    hMs.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.1
    hMs.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCmdRdy1
  rw [v.hW1.2.2.2]
  exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
    fun h1 => hF.2.2.2.2.2.2.2.1 (hMs.2.2.2.2.2.2.2.2.2.2.1.trans h1),
    fun h0 => hF.2.2.2.2.2.2.2.2.1 (hMs.2.2.2.2.2.2.2.2.2.2.1.trans h0), hF.2.2.2.2.2.2.2.2.2⟩

private abbrev dcStepBusCmd (axi : DbusAxi.DbusAxiState.interp)
    (ibV : BitVec 1) (ibA : BitVec 32) : Bao1xBusCmd :=
  let ax := DbusAxi.dbusAxiFullOut.eval axi
  { ibusCmdValid := ibV, ibusCmdAddr := ibA
  , awValid := qget(ax .axiAw.valid), awAddr := qget(ax .axiAw.addr), awId := qget(ax .axiAw.id)
  , wValid := qget(ax .axiW.valid), wData := qget(ax .axiW.payload.data)
  , wStrb := qget(ax .axiW.payload.strb), bReady := qget(ax .axiBReady)
  , arValid := qget(ax .axiAr.valid), arAddr := qget(ax .axiAr.addr)
  , arLen := qget(ax .axiAr.len), arId := qget(ax .axiAr.id), rReady := qget(ax .axiRReady) }

private abbrev dcStepArbCtrl (st : Core.CpuAclkState.interp) {inp : Core.CpuAclkIn.interp}
    (v : DCacheStepView st inp) : StageRegs.StageArbCtrl.interp :=
  (v.arbIn.2.1.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1, v.arbOut.2.1.2.2.2.2.1,
   v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1, v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1,
   v.arbOut.2.2.2.1.2.2.2.1, v.arbOut.2.2.2.1.2.1,
   BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
     ((cpuCsrTrap st).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1), ())

private abbrev dcStepWcIn (st : Core.CpuAclkState.interp) {inp : Core.CpuAclkIn.interp}
    (v : DCacheStepView st inp) : PipeArb.WbCommitIn.interp :=
  ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1, (cpuStages st).2.2.2.1.2.1,
   (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1,
   v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.2.1,
   v.dcComb.1.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.1, ())

private structure DcStepCtx (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g : PipeGhost) where
  hInv : PipeGhostInv img baseAddr s env g
  hDc : DCacheBusInv s env
  v : DCacheStepView s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))
  hEffRst : (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).1 = 0#1
  hCpuEq : s'.1 = (cpuAclkStepFn s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))).1
  hCmdRdy1 : v.axiOut.1 = 1#1
  hAxiEq : cpuDbusAxi s'.1 = DbusAxi.dbusAxiNext.eval (0#1, (cpuDbusAxi s.1,
    (v.dcComb.2.1.1, (v.dcComb.2.1.2.1, v.dcComb.2.1.2.2.2.1, v.dcComb.2.1.2.2.2.2.1,
     v.dcComb.2.1.2.2.2.2.2.1, v.dcComb.2.1.2.2.2.2.2.2.1, 1#1, ()),
     1#1, 1#1, env.bValid, 1#1, env.rValid, 0#2, env.rData, ())))
  ibV : BitVec 1
  ibA : BitVec 32
  hEnvEq : env' = env.step (dcStepBusCmd (cpuDbusAxi s.1) ibV ibA)
  hTagRams : ∀ w : Fin 4,
    SyncRamStep expandUnmasked (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w)
      (s.2.dcacheTags w) (s'.2.dcacheTags w)
  hDataRams : ∀ w : Fin 4,
    SyncRamStep expandByteMask4 (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w)
      (s.2.dcacheData w) (s'.2.dcacheData w)
  hNoCmdOnRead : qget((cpuDbusAxi s.1) .s2m.valid) = 1#1 →
    qget((cpuDbusAxi s.1) .s2m.payload.wr) = 0#1 → v.dcComb.2.1.1 = 0#1

private abbrev DcStepCtx.dcNext {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (ctx : DcStepCtx img baseAddr s s' env env' inp g) :=
  dcacheNext_step_spec ctx.v.dcIn (ctx.v.hDc.2.2.1.trans ctx.hEffRst)
    (by rw [ctx.v.hDc.2.2.2.1]; exact ctx.hInv.bareMMode.dcFlushDone)

private abbrev DcStepCtx.bus {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (ctx : DcStepCtx img baseAddr s s' env env' inp g) :=
  dbusAxi_busEnv_step_exact (cpuDbusAxi s.1) ctx.v.dcComb.2.1.1 ctx.v.dcComb.2.1.2.1
    ctx.v.dcComb.2.1.2.2.2.1 ctx.v.dcComb.2.1.2.2.2.2.1 ctx.v.dcComb.2.1.2.2.2.2.2.1
    ctx.v.dcComb.2.1.2.2.2.2.2.2.1 env ctx.ibV ctx.ibA
    ctx.hDc.m2sEmpty ctx.hInv.bareMMode.coreInv.2.2.2.2.2.2.2.2.1.2.1
    ctx.hInv.bareMMode.dbusForkEnOne.1 ctx.hInv.bareMMode.dbusForkEnOne.2
    ctx.hDc.awPendingFalse ctx.hDc.pendingWritesEqBValid ctx.hNoCmdOnRead

private theorem DcStepCtx.dcStEq {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (ctx : DcStepCtx img baseAddr s s' env env' inp g) :
    cpuDCache s'.1 = (DataCache.dcacheNextMod.eval ctx.v.dcIn).1 := by
  rw [ctx.hCpuEq, ctx.v.hDc.1]

private theorem DcStepCtx.mrV {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (ctx : DcStepCtx img baseAddr s s' env env' inp g) :
    ctx.v.dcIn.2.2.2.2.2.2.1.2.2.2.2.1 =
      (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).rsp.valid := by
  rw [ctx.v.hDc.2.2.2.2.2.2.2.2.2.2.2.1, ctx.v.hW1.1]; rfl

private theorem DcStepCtx.mrD {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (ctx : DcStepCtx img baseAddr s s' env env' inp g) :
    ctx.v.dcIn.2.2.2.2.2.2.1.2.2.2.2.2.1 =
      (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).rsp.data := by
  rw [ctx.v.hDc.2.2.2.2.2.2.2.2.2.2.2.2.1, ctx.v.hW1.1]; rfl

private theorem DcStepCtx.mrE {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (ctx : DcStepCtx img baseAddr s s' env env' inp g) :
    ctx.v.dcIn.2.2.2.2.2.2.1.2.2.2.2.2.2.1 =
      (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).rsp.error := by
  rw [ctx.v.hDc.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ctx.v.hW1.1]; rfl

private theorem dcacheBusInv_preserve_active_done {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (ctx : DcStepCtx img baseAddr s s' env env' inp g)
    (hLv1 : dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 1#1) (hCmdV0 : ctx.v.dcComb.2.1.1 = 0#1)
    (hM2sB : InM2Addr qget((cpuDCache s.1) .stageBMmu.physicalAddress))
    (hErr0 : dcCtrlLoaderError (dcCtrl (cpuDCache s.1)) = 0#1)
    (hMemIsExt : applyPendingDbusWrites (cpuDbusAxi s.1) env.extMem = env.extMem)
    (hMemEq' : applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem = env.extMem)
    (hWbMemZero' : qget((cpuStages s'.1) .wb.valid) = 0#1 ∧ qget((cpuStages s'.1) .mem.valid) = 0#1)
    (hCnt7 : dcCtrlLoaderCounter (dcCtrl (cpuDCache s.1)) = 7#3)
    (hS2mV0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).s2m.valid = 0#1)
    (hRsp1 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).rsp.valid = 1#1)
    (hRspE0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).rsp.error = 0#1)
    (hRspD : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).rsp.data =
      env.extMem.readWord32 (dcBeatAddr qget((cpuDCache s.1) .stageBMmu.physicalAddress) 7))
    (hRv0 : env.rValid = 0#1) :
    DCacheMemCoherent s' (applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem) true ∧
    DCacheRefillCoupling s' env' := by
  have hBus := ctx.bus; have hDcNext := ctx.dcNext; have hDcStEq := ctx.dcStEq
  have hMrV := ctx.mrV; have hMrD := ctx.mrD; have hMrE := ctx.mrE
  obtain ⟨hInv, hDc, v, hEffRst, hCpuEq, _, hAxiEq, ibV, ibA, hEnvEq, hTagRams, hDataRams,
    hNoCmdOnRead⟩ := ctx
  dsimp only at hBus hDcNext hDcStEq hMrV hMrD hMrE
  let c := dcCtrl (cpuDCache s.1); let sBPhys := qget((cpuDCache s.1) .stageBMmu.physicalAddress)
  let axiR := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)
  have hBusA := hBus.2.2.2.2.2.2.2.2.1 (Or.inl hS2mV0)
  have hLv0' : dcCtrlLoaderValid (dcCtrl (cpuDCache s'.1)) = 0#1 := by
    rw [hDcStEq, hDcNext.1, v.hDc.2.2.2.1, hMrV, hLv1, hRsp1, hCnt7]; simp
  have hDataStep : ∀ (w : Fin 4) (a : BitVec 10),
      (s'.2.dcacheData w).mem a =
        if (dcCtrlLoaderWays c).extractLsb' w.val 1 = 1#1 ∧
            a = BitVec.cast (by decide : 7 + 3 = 10) (sBPhys.extractLsb' 5 7 ++ 7#3) then
          env.extMem.readWord32 (dcBeatAddr sBPhys 7)
        else (s.2.dcacheData w).mem a := fun w a => by
    have hS := (hDataRams w).1 a; have hP := hDcNext.2.2.2.2.2.2.2.2.2 w
    rw [v.hDc.2.2.2.1, hMrV, hMrD, hLv1, hRsp1, hCnt7] at hP
    rw [hS, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hRspD]
    simp [bv1_one_and, bv1_one_or, expandByteMask4_all_ones, bv32_and_allOnes, c, sBPhys]
  have hS2m0' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.valid = 0#1 := by
    rw [hAxiEq]; exact hBusA.1.trans hCmdV0
  have hM2s0' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).m2s.valid = 0#1 := by
    rw [hAxiEq]; exact hBus.2.1
  refine ⟨{
    validDataCoherent := fun w set wo hV hM2 _ => by
      have hTagS := (hTagRams w).1 set; have hTagP := hDcNext.2.2.2.2.2.2.2.2.1 w
      rw [v.hDc.2.2.2.1, hMrV, hMrE, hLv1, hRsp1, hCnt7] at hTagP
      have hLd1' : ((1#1 &&& 1#1) &&& BitVec.ofBool (7#3 == 7#3)) = 1#1 := by decide
      have hTP2 := hTagP.2.1 hLd1'; rw [hMemEq']
      by_cases hHitWay : (dcCtrlLoaderWays c).extractLsb' w.val 1 = 1#1 ∧
          set = sBPhys.extractLsb' 5 7
      · obtain ⟨hW1, hSetEq⟩ := hHitWay
        have hTW : (s'.2.dcacheTags w).mem set =
            ramWrData (ramCmdWr (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w)) := by
          rw [hTagS, hTagP.1, hLd1', bv1_one_and, hW1, hTP2.1, hSetEq]
          simp [expandUnmasked, bv22_and_allOnes, sBPhys]
        rw [hTW, hTP2.2.2.1, hTP2.2.2.2, hErr0, hRspE0, hSetEq, dcBeatAddr_eq_tag_set,
          hDataStep w _]
        refine ⟨by decide, ?_⟩
        by_cases hWo7 : wo = 7#3
        · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hW1, by rw [hWo7]; rfl⟩ h), hWo7]; rfl
        · have hWoLt7 : wo.toNat < 7 := by
            have := wo.isLt; have : wo.toNat ≠ 7 := fun h => hWo7 (BitVec.eq_of_toNat_eq h); omega
          rw [ite_eq_right_iff.mpr (fun ⟨_, hA⟩ => absurd (bv10_append_eq_parts hA).2 hWo7),
            ← hMemIsExt]
          have hAc := (hDc.coherent.activeLoaderCoherent hLv1 hM2sB).2 w
            ⟨wo.toNat, wo.isLt⟩ hW1 (by rw [hCnt7]; exact hWoLt7)
          have hOf : BitVec.ofNat 3 wo.toNat = wo := BitVec.eq_of_toNat_eq (by simp)
          simpa [hOf, dcBeatAddr] using hAc
      · have hTagUn : (s'.2.dcacheTags w).mem set = (s.2.dcacheTags w).mem set := by
          rw [hTagS, hTagP.1, hLd1', bv1_one_and, hTP2.1]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hHitWay)]
        have hDataUn : (s'.2.dcacheData w).mem (set ++ wo) =
            (s.2.dcacheData w).mem (set ++ wo) := by
          rw [hDataStep w _]
          rw [ite_eq_right_iff.mpr (fun ⟨hW, hA⟩ =>
            absurd ⟨hW, (bv10_append_eq_parts hA).1⟩ hHitWay)]
        rw [hTagUn] at hV hM2 ⊢; rw [hDataUn, ← hMemIsExt]
        exact hDc.coherent.validDataCoherent w set wo hV hM2
          (fun ⟨_, hW, hS⟩ => hHitWay ⟨hW, hS.symm⟩)
    activeLoaderCoherent := fun h1 => absurd (hLv0'.symm.trans h1) (by decide)
    s2mWriteInM2 := fun hV _ => absurd (hS2m0'.symm.trans hV) (by decide)
    m2sWriteInM2 := fun hV _ => absurd (hM2s0'.symm.trans hV) (by decide) },
    ⟨fun _ => ⟨fun hV => absurd (hS2m0'.symm.trans hV) (by decide),
      fun hW1' => absurd (hWbMemZero'.1.symm.trans hW1') (by decide),
      by rw [hEnvEq]; exact hBusA.2.2.2.1 hRv0, by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv0⟩,
     fun h1 => absurd (hLv0'.symm.trans h1) (by decide)⟩⟩

private theorem dcacheBusInv_preserve_active {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (ctx : DcStepCtx img baseAddr s s' env env' inp g)
    (hLv1 : dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 1#1)
    (hCmdV0 : ctx.v.dcComb.2.1.1 = 0#1)
    (hNoCpuWr : (ctx.v.dcIn.2.2.2.2.2.1.1 &&& (BitVec.ofBool ((cpuDCache s.1).2.1.2.1 == 0#1) &&&
        ((cpuDCache s.1).2.2.1.2.1.1 &&&
         (BitVec.ofBool (BitVec.ofBool ((cpuDCache s.1).2.2.1.2.2.2.2.2.1 == 0#4) == 0#1) &&&
          (BitVec.ofBool (ctx.v.dcIn.2.2.1.2.2.2.1 == 0#1) &&&
           (BitVec.ofBool (ctx.v.dcIn.2.2.1.2.2.2.2.1 == 0#1) &&&
            BitVec.ofBool (ctx.v.dcIn.2.2.1.2.1 == 0#1))))))) = 0#1) :
    DCacheMemCoherent s' (applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem) true ∧
    DCacheRefillCoupling s' env' := by
  have hBus := ctx.bus; have hDcNext := ctx.dcNext; have hDcStEq := ctx.dcStEq
  have hMrV := ctx.mrV; have hMrD := ctx.mrD; have hMrE := ctx.mrE
  obtain ⟨hInv, hDc, v, hEffRst, hCpuEq, hCmdRdy1, hAxiEq, ibV, ibA, hEnvEq, hTagRams, hDataRams,
    hNoCmdOnRead⟩ := ctx
  dsimp only at hBus hDcNext hDcStEq hMrV hMrD hMrE
  let c := dcCtrl (cpuDCache s.1); let sBPhys := qget((cpuDCache s.1) .stageBMmu.physicalAddress)
  let axiR := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)
  obtain ⟨hM2sB, hErr0, hPipeExcl, hAbsent, hPhases⟩ := hDc.refillCoupling.2 hLv1
  -- Both `s2m` (not a write) and `m2s` (invalid) ⇒ `applyPendingDbusWrites = extMem`!
  have hMemIsExt : applyPendingDbusWrites (cpuDbusAxi s.1) env.extMem = env.extMem := by
    apply applyPendingDbusWrites_eq_of_no_wr _ _ hDc.m2sEmpty
    rcases hPhases with ⟨_, _, hWr0, _, _, _, _⟩ | ⟨_, hS0, _, _, _, _, _⟩ |
        ⟨_, hS0, _, _, _, _, _, _, _⟩ | ⟨_, hS0, _, _, _, _⟩
    · exact Or.inr hWr0
    · exact Or.inl hS0
    · exact Or.inl hS0
    · exact Or.inl hS0
  have hMemEq' : applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem = env.extMem := by
    rw [hAxiEq, hEnvEq, hBus.2.2.2.2.1, hCmdV0]; simp [hMemIsExt]
  have hExtEq' : env'.extMem = env.extMem := by
    rw [hEnvEq]
    rcases hPhases with ⟨_, hS1, hWr0, _, _, _, _⟩ | ⟨_, hS0, _, _, _, _, _⟩ |
        ⟨_, hS0, _, _, _, _, _, _, _⟩ | ⟨_, hS0, _, _, _, _⟩
    · rcases bv1_cases env.bValid with hB0 | hB1
      · exact (hBus.2.2.2.2.2.2.2.2.2.2 hS1 hWr0 hB0).2.1
      · exact (hBus.2.2.2.2.2.2.2.2.2.1 hS1 hWr0 hB1).2.1
    · exact (hBus.2.2.2.2.2.2.2.2.1 (Or.inl hS0)).2.2.1.trans hMemIsExt
    · exact (hBus.2.2.2.2.2.2.2.2.1 (Or.inl hS0)).2.2.1.trans hMemIsExt
    · exact (hBus.2.2.2.2.2.2.2.2.1 (Or.inl hS0)).2.2.1.trans hMemIsExt
  -- `stageBMmu` and `loaderWays` are held constant while `loaderValid = 1#1`
  have hPhys' : qget((cpuDCache s'.1) .stageBMmu.physicalAddress) = sBPhys := by
    rw [hDcStEq, hDcNext.2.2.2.2.2.2.1, v.hDc.2.2.2.1]
    rw [show dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 1#1 from hLv1]
    simp [bv1_or_one, show (1#1 == 0#1) = false by decide, sBPhys]
  have hWays' : dcCtrlLoaderWays (dcCtrl (cpuDCache s'.1)) = dcCtrlLoaderWays c := by
    rw [hDcStEq, hDcNext.2.2.1, v.hDc.2.2.2.1]
    rw [show dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 1#1 from hLv1]
    simp [show (1#1 == 0#1) = false by decide, c]
  -- Next-cycle `wb.valid' = 0#1 ∧ mem.valid' = 0#1`
  have hWbMemZero' : qget((cpuStages s'.1) .wb.valid) = 0#1 ∧
      qget((cpuStages s'.1) .mem.valid) = 0#1 := by
    have hArbP := fourStageArb_dc_props v.arbIn
    have hStgNxt := stageRegsNext_mem_wb_exact (cpuStages s.1) (dcStepArbCtrl s.1 v) v.stgDp
    have hStgEq : cpuStages s'.1 = (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
        (0#1, dcStepArbCtrl s.1 v, v.stgDp, ())).1 := by rw [hCpuEq, v.hStages.1, hEffRst]
    change (cpuStages s'.1).2.2.1.1 = 0#1 ∧ (cpuStages s'.1).2.1.1 = 0#1
    rw [hStgEq, hStgNxt.1, hStgNxt.2.2.1]
    rcases hPipeExcl with ⟨hLvp0, _, _, hW1, hWM1⟩ | ⟨hW0, hM0⟩
    · have hW1' : (cpuStages s.1).2.2.1.1 = 1#1 := hW1
      have hWM1' : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 := hWM1
      have hDcV1 : v.dcWbValid = 1#1 := by
        rw [v.hW1.2.2.1, hW1', hWM1']; simp [bv1_one_or]
      obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hInv.wbPresence.mpr hW1)
      have hWs := hInv.stageSpec.wbSpec w0 hw0
      have hF := wbComb_m2_of_spec hWs v hDcV1 (hWs.ctrlMatch.2.2.2.1.symm.trans hWM1) hCmdRdy1
      have hRedo1 : v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1 = 1#1 := hF.2.2.2.2.2.2.2.2.2 hLv1 hLvp0
      have hWbRedo1 : v.wbCommit.2.1 = 1#1 := by
        rw [v.hArb.1]
        have hP := (wbCommit_eval_props (dcStepWcIn s.1 v)).2.2.2.1 hW1 hWM1 hF.2.2.2.1 hF.2.1
          hF.2.2.1
        rcases bv1_cases (PipeArb.wbCommitEval.eval (dcStepWcIn s.1 v)).2.1 with h0 | h1
        · exact absurd (hRedo1.symm.trans (hP.2.2.1 h0)) (by decide)
        · exact h1
      have hWbFlN1 : v.arbIn.2.2.2.2.1.2.2.2.2.1 = 1#1 := by
        rw [v.hArb.2.2.2.2.2.2.2.2.2.2.2.1, hWbRedo1]; simp [bv1_one_or]
      have hWbRem1 : v.arbOut.2.2.2.1.2.1 = 1#1 := by
        rw [v.hArb.2.1, hArbP.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2, hWbRedo1]; simp [bv1_one_or]
      have hMRem1 : v.arbOut.2.2.1.2.1 = 1#1 := by
        rw [v.hArb.2.1, hArbP.2.2.1, hWbFlN1]; simp [bv1_one_or, bv1_or_one]
      have hERem1 : v.arbOut.2.1.2.1 = 1#1 := by
        rw [v.hArb.2.1, hArbP.2.2.2.2.2.1, hWbFlN1]; simp [bv1_one_or, bv1_or_one]
      have hMMov0 : v.arbOut.2.2.1.2.2.2.2.1 = 0#1 := by
        rw [v.hArb.2.1, hArbP.2.2.2.2.1, ← v.hArb.2.1, hMRem1]; simp
      have hEMov0 : v.arbOut.2.1.2.2.2.2.1 = 0#1 := by
        rw [v.hArb.2.1, hArbP.2.2.2.2.2.2.2, ← v.hArb.2.1, hERem1]; simp
      constructor <;> (split <;> simp [hMMov0, hEMov0, hWbRem1, hMRem1])
    · have hW0' : (cpuStages s.1).2.2.1.1 = 0#1 := hW0
      have hM0' : (cpuStages s.1).2.1.1 = 0#1 := hM0
      constructor
      · split <;> simp [hM0', hW0']
      · rcases bv1_cases (cpuStages s.1).1.1 with hE0 | hE1
        · split <;> simp [hE0, hM0']
        · have hExSt1 : v.arbOut.2.1.2.2.2.1 = 1#1 := by
            rw [v.hArb.2.1, hArbP.2.2.2.2.2.2.1, v.hArb.2.2.1 hE1 (by rw [v.hW1.2.2.2]; exact hLv1)]
            simp [bv1_one_or]
          have hEMov0 : v.arbOut.2.1.2.2.2.2.1 = 0#1 := by
            rw [v.hArb.2.1, hArbP.2.2.2.2.2.2.2, ← v.hArb.2.1, hExSt1]; simp
          split <;> simp [hEMov0, hM0']
  have hM2s0' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).m2s.valid = 0#1 := by
    rw [hAxiEq]; exact hBus.2.1
  have hWait : axiR.rsp.valid = 0#1 → dcCtrlLoaderCounter c = 0#3 →
      (∀ w set, (s'.2.dcacheTags w).mem set = (s.2.dcacheTags w).mem set) ∧
      (∀ w a, (s'.2.dcacheData w).mem a = (s.2.dcacheData w).mem a) ∧
      dcCtrlLoaderValid (dcCtrl (cpuDCache s'.1)) = 1#1 ∧
      dcCtrlLoaderCounter (dcCtrl (cpuDCache s'.1)) = 0#3 ∧
      dcCtrlLoaderError (dcCtrl (cpuDCache s'.1)) = 0#1 := fun hRsp0 hCnt0 =>
    ⟨fun w set => by
       have hS := (hTagRams w).1 set; have hP := hDcNext.2.2.2.2.2.2.2.2.1 w
       rw [v.hDc.2.2.2.1, hMrV, hRsp0] at hP; rw [hS, hP.1]; simp,
     fun w a => by
       have hS := (hDataRams w).1 a; have hP := hDcNext.2.2.2.2.2.2.2.2.2 w
       rw [v.hDc.2.2.2.1, hMrV, hRsp0] at hP; rw [hNoCpuWr] at hP; rw [hS, hP.1]; simp,
     by rw [hDcStEq, hDcNext.1, v.hDc.2.2.2.1, hMrV, hLv1, hRsp0]; simp [bv1_or_one],
     by rw [hDcStEq, hDcNext.2.1, v.hDc.2.2.2.1, hMrV, hRsp0]; simpa using hCnt0,
     by rw [hDcStEq, hDcNext.2.2.2.1, v.hDc.2.2.2.1, hMrV, hRsp0]; simpa [bv1_one_and] using hErr0⟩
  rcases hPhases with ⟨hCnt0, hS2mV1, hS2mWr0, hS2mAdr, hS2mSz, hRv0, hRsp0⟩ |
      ⟨hCnt0, hS2mV0, hRsp0, hRv1, hRem7, hRAdr, hRDat⟩ |
      ⟨hKLt7, hS2mV0, hRsp1, hRspE0, hRspD, hRv1, hRemK, hRAdr, hRDat⟩ |
      ⟨hCnt7, hS2mV0, hRsp1, hRspE0, hRspD, hRv0⟩
  · obtain ⟨hTagUnch, hDataUnch, hLv1', hCnt0', hErr0'⟩ := hWait hRsp0 hCnt0
    refine ⟨{
      validDataCoherent := fun w set wo hV hM2 hNot => by
        rw [hTagUnch w set] at hV hM2 ⊢; rw [hDataUnch w _, hMemEq', ← hMemIsExt]
        exact hDc.coherent.validDataCoherent w set wo hV hM2 (fun ⟨_, hW, hS⟩ =>
          hNot ⟨hLv1', by rw [hWays']; exact hW, by rw [hPhys']; exact hS⟩)
      activeLoaderCoherent := fun _ _ => ⟨hErr0', fun _ _ _ hLt => by
        rw [hCnt0'] at hLt; exact absurd hLt (Nat.not_lt_zero _)⟩
      s2mWriteInM2 := fun hV hWr => by
        rcases bv1_cases env.bValid with hB0 | hB1
        · rw [hAxiEq] at hV
          exact absurd ((hBus.2.2.2.2.2.2.2.2.2.2 hS2mV1 hS2mWr0 hB0).1.symm.trans hV) (by decide)
        · have hWr' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.payload.wr = 0#1 := by
            rw [hAxiEq]
            exact (congrArg (fun x : DbusAxi.DbusCmdStage.interp => x.2.1.1)
              (hBus.2.2.2.2.2.2.2.2.2.1 hS2mV1 hS2mWr0 hB1).1).trans hS2mWr0
          exact absurd (hWr'.symm.trans hWr) (by decide)
      m2sWriteInM2 := fun hV _ => absurd (hM2s0'.symm.trans hV) (by decide) },
      ⟨fun h0 => absurd (hLv1'.symm.trans h0) (by decide), fun _ => by
        refine ⟨by rw [hPhys']; exact hM2sB, hErr0', Or.inr hWbMemZero',
          fun w hV => by rw [hPhys', hTagUnch] at hV ⊢; exact hAbsent w hV, ?_⟩
        rcases bv1_cases env.bValid with hB0 | hB1
        · have hB := hBus.2.2.2.2.2.2.2.2.2.2 hS2mV1 hS2mWr0 hB0; have hR := hB.2.2 hRv0
          right; left
          refine ⟨hCnt0', by rw [hAxiEq]; exact hB.1,
            by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv0, by rw [hEnvEq]; exact hR.1,
            by rw [hEnvEq, hR.2.2.2]
               change (if (axiR.s2m.payload.size == 5#3) = true then _ else _) = _
               rw [hS2mSz]; decide,
            by rw [hEnvEq, hR.2.1, hPhys']; change wordAlign32 axiR.s2m.payload.address = _
               rw [hS2mAdr]; exact dcLineBase_wordAlign32 sBPhys,
            by rw [hExtEq', hEnvEq, hR.2.2.1, hPhys']
               change env.extMem.readWord32 (wordAlign32 axiR.s2m.payload.address) =
                 env.extMem.readWord32 (dcLineBase sBPhys)
               rw [hS2mAdr, dcLineBase_wordAlign32]⟩
        · have hB := hBus.2.2.2.2.2.2.2.2.2.1 hS2mV1 hS2mWr0 hB1; left
          refine ⟨hCnt0', by rw [hAxiEq]; exact (congrArg Prod.fst hB.1).trans hS2mV1,
            by rw [hAxiEq]; exact (congrArg (fun x => x.2.1.1) hB.1).trans hS2mWr0,
            by rw [hAxiEq, hPhys']; exact (congrArg (fun x => x.2.1.2.1) hB.1).trans hS2mAdr,
            by rw [hAxiEq]; exact (congrArg (fun x => x.2.1.2.2.2.2.1) hB.1).trans hS2mSz,
            by rw [hEnvEq]; exact hB.2.2 hRv0,
            by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv0⟩⟩⟩
  · have hBusA := hBus.2.2.2.2.2.2.2.2.1 (Or.inl hS2mV0)
    obtain ⟨hTagUnch, hDataUnch, hLv1', hCnt0', hErr0'⟩ := hWait hRsp0 hCnt0
    have hRd := hBusA.2.2.2.2.2 hRv1 (by rw [hRem7]; decide)
    have hS2m0' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.valid = 0#1 := by
      rw [hAxiEq]; exact hBusA.1.trans hCmdV0
    refine ⟨{
      validDataCoherent := fun w set wo hV hM2 hNot => by
        rw [hTagUnch w set] at hV hM2 ⊢; rw [hDataUnch w _, hMemEq', ← hMemIsExt]
        exact hDc.coherent.validDataCoherent w set wo hV hM2 (fun ⟨_, hW, hS⟩ =>
          hNot ⟨hLv1', by rw [hWays']; exact hW, by rw [hPhys']; exact hS⟩)
      activeLoaderCoherent := fun _ _ => ⟨hErr0', fun _ _ _ hLt => by
        rw [hCnt0'] at hLt; exact absurd hLt (Nat.not_lt_zero _)⟩
      s2mWriteInM2 := fun hV _ => absurd (hS2m0'.symm.trans hV) (by decide)
      m2sWriteInM2 := fun hV _ => absurd (hM2s0'.symm.trans hV) (by decide) },
      ⟨fun h0 => absurd (hLv1'.symm.trans h0) (by decide), fun _ => by
        refine ⟨by rw [hPhys']; exact hM2sB, hErr0', Or.inr hWbMemZero',
          fun w hV => by rw [hPhys', hTagUnch] at hV ⊢; exact hAbsent w hV, ?_⟩
        right; right; left; rw [hCnt0', hPhys', hExtEq']
        refine ⟨by decide, hS2m0', by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv1,
          by rw [hAxiEq]; exact hBus.2.2.2.2.2.2.1,
          by rw [hAxiEq]; exact (hBus.2.2.2.2.2.2.2.1.trans hRDat).trans
               (by rw [← dcBeatAddr_zero]; rfl),
          by rw [hEnvEq]; exact hRd.1, by rw [hEnvEq, hRd.2.1, hRem7]; decide,
          by rw [hEnvEq, hRd.2.2.1, hRAdr, ← dcBeatAddr_zero]
             exact dcBeatAddr_add4 sBPhys (by decide),
          by rw [hEnvEq, hRd.2.2.2, hBusA.2.2.1, hMemIsExt, hRAdr, ← dcBeatAddr_zero,
            dcBeatAddr_add4 sBPhys (by decide)]; rfl⟩⟩⟩
  · let k := (dcCtrlLoaderCounter c).toNat; have hkLt7 : k < 7 := hKLt7
    have hBusA := hBus.2.2.2.2.2.2.2.2.1 (Or.inl hS2mV0)
    have hS2m0' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.valid = 0#1 := by
      rw [hAxiEq]; exact hBusA.1.trans hCmdV0
    have hCntNe7 : dcCtrlLoaderCounter c ≠ 7#3 := fun h7 => by
      have : k = 7 := congrArg BitVec.toNat h7; omega
    have hTagUnch : ∀ (w : Fin 4) (set : BitVec 7),
        (s'.2.dcacheTags w).mem set = (s.2.dcacheTags w).mem set := fun w set => by
      have hS := (hTagRams w).1 set; have hP := hDcNext.2.2.2.2.2.2.2.2.1 w
      rw [v.hDc.2.2.2.1, hMrV, hLv1, hRsp1, beq_false_of_ne hCntNe7] at hP; rw [hS, hP.1]; simp
    have hLv1' : dcCtrlLoaderValid (dcCtrl (cpuDCache s'.1)) = 1#1 := by
      rw [hDcStEq, hDcNext.1, v.hDc.2.2.2.1, hMrV, hLv1, hRsp1, beq_false_of_ne hCntNe7]
      simp [bv1_or_one]
    have hCnt' : dcCtrlLoaderCounter (dcCtrl (cpuDCache s'.1)) = dcCtrlLoaderCounter c + 1#3 := by
      rw [hDcStEq, hDcNext.2.1, v.hDc.2.2.2.1, hMrV, hLv1, hRsp1]; simp [c]
    have hCntToNat' : (dcCtrlLoaderCounter (dcCtrl (cpuDCache s'.1))).toNat = k + 1 := by
      rw [hCnt', BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hErr0' : dcCtrlLoaderError (dcCtrl (cpuDCache s'.1)) = 0#1 := by
      rw [hDcStEq, hDcNext.2.2.2.1, v.hDc.2.2.2.1, hMrV, hMrE, hLv1, hRsp1, hRspE0, hErr0]; simp
    have hDataStep : ∀ (w : Fin 4) (a : BitVec 10),
        (s'.2.dcacheData w).mem a =
          if (dcCtrlLoaderWays c).extractLsb' w.val 1 = 1#1 ∧
              a = BitVec.cast (by decide : 7 + 3 = 10)
                    (sBPhys.extractLsb' 5 7 ++ dcCtrlLoaderCounter c) then
            env.extMem.readWord32 (dcBeatAddr sBPhys k)
          else (s.2.dcacheData w).mem a := fun w a => by
      have hS := (hDataRams w).1 a; have hP := hDcNext.2.2.2.2.2.2.2.2.2 w
      rw [v.hDc.2.2.2.1, hMrV, hMrD, hLv1, hRsp1] at hP
      rw [hS, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hRspD]
      simp [bv1_one_and, bv1_one_or, expandByteMask4_all_ones, bv32_and_allOnes, k, c, sBPhys]
    refine ⟨{
      validDataCoherent := fun w set wo hV hM2 hNot => by
        rw [hTagUnch w set] at hV hM2 ⊢; rw [hDataStep w _, hMemEq', ← hMemIsExt]
        have hNot' : ¬(dcCtrlLoaderValid c = 1#1 ∧ (dcCtrlLoaderWays c).extractLsb' w.val 1 = 1#1 ∧
            sBPhys.extractLsb' 5 7 = set) := fun ⟨_, hW, hS⟩ =>
          hNot ⟨hLv1', by rw [hWays']; exact hW, by rw [hPhys']; exact hS⟩
        rw [ite_eq_right_iff.mpr (fun ⟨hW, hA⟩ =>
          absurd ⟨hLv1, hW, (bv10_append_eq_parts hA).1.symm⟩ hNot')]
        exact hDc.coherent.validDataCoherent w set wo hV hM2 hNot'
      activeLoaderCoherent := fun _ _ => ⟨hErr0', fun w b hW hLt => by
        dsimp only; rw [hWays'] at hW; rw [hPhys']; rw [hCntToNat'] at hLt
        rw [hDataStep w _, hMemEq']
        by_cases hEq : b.val = k
        · have hB : BitVec.ofNat 3 b.val = dcCtrlLoaderCounter c := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hEq]
            have : (dcCtrlLoaderCounter c).toNat = k := rfl; omega
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hW, by rw [hB]; rfl⟩ h)]
          simp only [dcBeatAddr, hEq]
        · have hBNe : BitVec.ofNat 3 b.val ≠ dcCtrlLoaderCounter c := fun h =>
            hEq (by have := congrArg BitVec.toNat h; simp at this; exact this)
          rw [ite_eq_right_iff.mpr (fun ⟨_, hA⟩ => absurd (bv10_append_eq_parts hA).2 hBNe),
            ← hMemIsExt]
          have hBLt : b.val < (dcCtrlLoaderCounter c).toNat := by change b.val < k; omega
          exact (hDc.coherent.activeLoaderCoherent hLv1 hM2sB).2 w b hW hBLt⟩
      s2mWriteInM2 := fun hV _ => absurd (hS2m0'.symm.trans hV) (by decide)
      m2sWriteInM2 := fun hV _ => absurd (hM2s0'.symm.trans hV) (by decide) },
      ⟨fun h0 => absurd (hLv1'.symm.trans h0) (by decide), fun _ => by
        refine ⟨by rw [hPhys']; exact hM2sB, hErr0', Or.inr hWbMemZero',
          fun w hV => by rw [hPhys', hTagUnch] at hV ⊢; exact hAbsent w hV, ?_⟩
        by_cases hK6 : k = 6
        · have hRem0 : env.rRem = 0#8 := by
            rw [hRemK, show (dcCtrlLoaderCounter c).toNat = 6 from hK6]
          right; right; right
          refine ⟨by apply BitVec.eq_of_toNat_eq; rw [hCntToNat', hK6]; decide, hS2m0',
            by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv1,
            by rw [hAxiEq]; exact hBus.2.2.2.2.2.2.1,
            by rw [hAxiEq, hPhys', hExtEq']
               exact (hBus.2.2.2.2.2.2.2.1.trans hRDat).trans
                 (by rw [show (dcCtrlLoaderCounter c).toNat = 6 from hK6]),
            by rw [hEnvEq]; exact hBusA.2.2.2.2.1 hRv1 hRem0⟩
        · have hKLt6 : k < 6 := by omega
          have hRemNe : env.rRem ≠ 0#8 := fun h0 => by
            have h1 := congrArg BitVec.toNat (hRemK.symm.trans h0)
            change (6 - k) % 256 = 0 at h1; omega
          have hRd := hBusA.2.2.2.2.2 hRv1 hRemNe; right; right; left
          have hK1 : (dcCtrlLoaderCounter (dcCtrl (cpuDCache s'.1))).toNat = k + 1 := hCntToNat'
          simp only [hK1, hPhys', hExtEq']
          refine ⟨by omega, hS2m0', by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv1,
            by rw [hAxiEq]; exact hBus.2.2.2.2.2.2.1,
            by rw [hAxiEq]; exact hBus.2.2.2.2.2.2.2.1.trans hRDat,
            by rw [hEnvEq]; exact hRd.1,
            by rw [hEnvEq, hRd.2.1, hRemK]; apply BitVec.eq_of_toNat_eq
               simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; change _ = (6 - (k + 1)) % 256
               have : (dcCtrlLoaderCounter c).toNat = k := rfl; rw [this]; omega,
            by rw [hEnvEq, hRd.2.2.1, hRAdr]; exact dcBeatAddr_add4 sBPhys (k := k + 1) (by omega),
            by rw [hEnvEq, hRd.2.2.2, hBusA.2.2.1, hMemIsExt, hRAdr,
              dcBeatAddr_add4 sBPhys (k := k + 1) (by omega)]⟩⟩⟩
  · exact dcacheBusInv_preserve_active_done
      ⟨hInv, hDc, v, hEffRst, hCpuEq, hCmdRdy1, hAxiEq, ibV, ibA, hEnvEq, hTagRams, hDataRams,
        hNoCmdOnRead⟩ hLv1 hCmdV0 hM2sB hErr0 hMemIsExt hMemEq' hWbMemZero' hCnt7 hS2mV0 hRsp1
      hRspE0 hRspD hRv0

private theorem dcacheBusInv_preserve_idle {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp}
    {g : PipeGhost} (ctx : DcStepCtx img baseAddr s s' env env' inp g)
    (hFullWord : ∀ w, g.wbG = some w → w.isStore = true →
      InM2Addr w.storeAddr ∧ w.storeMask = 0xF#4)
    (hLv0 : dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 0#1) :
    DCacheMemCoherent s' (applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem) true ∧
    DCacheRefillCoupling s' env' := by
  have hBus := ctx.bus; have hDcNext := ctx.dcNext; have hDcStEq := ctx.dcStEq
  have hMrV := ctx.mrV
  obtain ⟨hInv, hDc, v, hEffRst, hCpuEq, hCmdRdy1, hAxiEq, ibV, ibA, hEnvEq, hTagRams, hDataRams,
    hNoCmdOnRead⟩ := ctx
  dsimp only at hBus hDcNext hDcStEq hMrV
  let c := dcCtrl (cpuDCache s.1); let sBPhys := qget((cpuDCache s.1) .stageBMmu.physicalAddress)
  let axiR := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)
  let mem := applyPendingDbusWrites (cpuDbusAxi s.1) env.extMem
  obtain ⟨hS2mWrOfV, hMcS0OfWb, hRv0, hRsp0⟩ := hDc.refillCoupling.1 hLv0
  have hNoReadS2m : qget((cpuDbusAxi s.1) .s2m.valid) = 0#1 ∨
      qget((cpuDbusAxi s.1) .s2m.payload.wr) = 1#1 := by
    rcases bv1_cases qget((cpuDbusAxi s.1) .s2m.valid) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (hS2mWrOfV h1)
  have hBusA := hBus.2.2.2.2.2.2.2.2.1 hNoReadS2m
  have hMcRdy : v.dcIn.2.2.2.2.2.2.1.2.2.2.1 = 1#1 := by
    rw [v.hDc.2.2.2.2.2.2.2.2.2.2.1, hCmdRdy1]
  have hCnt0 : dcCtrlLoaderCounter c = 0#3 :=
    (hInv.bareMMode.coreInv.2.2.2.2.2.2.2.1.2.2.2.1 hLv0).1
  have hErr0 : dcCtrlLoaderError c = 0#1 :=
    (hInv.bareMMode.coreInv.2.2.2.2.2.2.2.1.2.2.2.1 hLv0).2
  have hTagUnch : ∀ (w : Fin 4) (set : BitVec 7),
      (s'.2.dcacheTags w).mem set = (s.2.dcacheTags w).mem set := fun w set => by
    have hS := (hTagRams w).1 set; have hP := hDcNext.2.2.2.2.2.2.2.2.1 w
    rw [v.hDc.2.2.2.1, hMrV, hLv0] at hP; rw [hS, hP.1]; simp
  have hArbP := fourStageArb_dc_props v.arbIn
  have hStgNxt := stageRegsNext_mem_wb_exact (cpuStages s.1) (dcStepArbCtrl s.1 v) v.stgDp
  have hStgEq : cpuStages s'.1 = (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
      (0#1, dcStepArbCtrl s.1 v, v.stgDp, ())).1 := by rw [hCpuEq, v.hStages.1, hEffRst]
  have hMcS0OfNoCmd : v.dcComb.2.2.1.2.2.2.2.2.1 = 0#1 →
      qget((cpuStages s'.1) .wb.valid) = 1#1 →
      dcCtrlMemCmdSent (dcCtrl (cpuDCache s'.1)) = 0#1 := fun hP2Mc0 hW1' => by
    rw [hDcStEq, hDcNext.2.2.2.2.2.1, v.hDc.2.2.2.1, v.hDc.2.2.2.2.1,
      v.hDc.2.2.2.2.2.2.2.2.2.1, hMcRdy, hP2Mc0]
    rcases bv1_cases v.arbOut.2.2.2.1.2.2.2.1 with hWS0 | hWS1
    · simp [hWS0]
    · have hW1'' : (cpuStages s'.1).2.2.1.1 = 1#1 := hW1'
      rw [hStgEq, hStgNxt.1, hWS1] at hW1''
      simp only [show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hW1''
      have hW1 : qget((cpuStages s.1) .wb.valid) = 1#1 := ((bv1_and_eq_one_iff _ _).mp hW1'').2
      rw [hMcS0OfWb hW1]; simp
  have hM2s0' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).m2s.valid = 0#1 := by
    rw [hAxiEq]; exact hBus.2.1
  rcases bv1_cases v.dcWbValid with hDcV0 | hDcV1
  · -- Subcase A0: `dcWbValid = 0#1`
    have hI : v.dcComb.2.1.1 = 0#1 ∧ v.dcComb.2.2.1.2.2.1 = 0#1 ∧
        v.dcComb.2.2.1.2.2.2.2.2.1 = 0#1 := by
      rw [v.hW1.2.2.2]; exact ⟨(dcacheWbComb_invalid_full _ hDcV0).2.1,
        (dcacheWbComb_invalid_full _ hDcV0).2.2.1, (dcacheWbComb_invalid_full _ hDcV0).2.2.2⟩
    have hS2m0' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.valid = 0#1 := by
      rw [hAxiEq]; exact hBusA.1.trans hI.1
    have hMemEq' : applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem = mem := by
      rw [hAxiEq, hEnvEq, hBus.2.2.2.2.1, hI.1]; simp [mem]
    have hLv0' : dcCtrlLoaderValid (dcCtrl (cpuDCache s'.1)) = 0#1 := by
      rw [hDcStEq, hDcNext.1, v.hDc.2.2.2.1, v.hDc.2.2.2.2.1, hMrV, hLv0, hI.2.1]; simp
    have hDataUnch : ∀ (w : Fin 4) (a : BitVec 10),
        (s'.2.dcacheData w).mem a = (s.2.dcacheData w).mem a := fun w a => by
      have hS := (hDataRams w).1 a; have hP := hDcNext.2.2.2.2.2.2.2.2.2 w
      rw [v.hDc.2.2.2.1, hMrV, v.hDc.2.2.2.2.2.2.2.2.2.1, hLv0, hDcV0] at hP
      rw [hS, hP.1]; simp
    refine ⟨{
      validDataCoherent := fun w set wo hV hM2 _ => by
        rw [hTagUnch w set] at hV hM2 ⊢; rw [hDataUnch w _, hMemEq']
        exact hDc.coherent.validDataCoherent w set wo hV hM2
          (fun h => absurd (hLv0.symm.trans h.1) (by decide))
      activeLoaderCoherent := fun h1 => absurd (hLv0'.symm.trans h1) (by decide)
      s2mWriteInM2 := fun hV _ => absurd (hS2m0'.symm.trans hV) (by decide)
      m2sWriteInM2 := fun hV _ => absurd (hM2s0'.symm.trans hV) (by decide) },
      ⟨fun _ => ⟨fun hV => absurd (hS2m0'.symm.trans hV) (by decide),
        hMcS0OfNoCmd hI.2.2,
        by rw [hEnvEq]; exact hBusA.2.2.2.1 hRv0,
        by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv0⟩,
       fun h1 => absurd (hLv0'.symm.trans h1) (by decide)⟩⟩
  · -- Subcase A1/A2: `dcWbValid = 1#1`
    have hWbAct1 : (cpuStages s.1).2.2.1.1 = 1#1 ∧ (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 := by
      have h1 := hDcV1
      rw [v.hW1.2.2.1, show (cpuStages s.1).2.2.2.1.2.1 = 0#1 from hInv.bareMMode.ptwShareZero.2,
        bv1_or_zero] at h1
      exact (bv1_and_eq_one_iff _ _).mp h1
    obtain ⟨hW1, hWM1⟩ := hWbAct1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hInv.wbPresence.mpr hW1)
    have hWs := hInv.stageSpec.wbSpec w hw
    have hM1 : w.ctrl.memEn = 1#1 := hWs.ctrlMatch.2.2.2.1.symm.trans hWM1
    have hMs := hWs.memStageBMatch hM1
    have hF := wbComb_m2_of_spec hWs v hDcV1 hM1 hCmdRdy1
    rcases bv1_cases w.ctrl.memWr with hWr0 | hWr1
    · -- Subcase A2: Load in WB (`wr = 0#1`)
      have hLd := hF.2.2.2.2.2.2.2.2.1 hWr0
      have hMemEq' : applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem = mem := by
        rw [hAxiEq, hEnvEq, hBus.2.2.2.2.1, hLd.1]; simp [mem]
      have hDataUnch : ∀ (w' : Fin 4) (a : BitVec 10),
          (s'.2.dcacheData w').mem a = (s.2.dcacheData w').mem a := fun w' a => by
        have hS := (hDataRams w').1 a; have hP := hDcNext.2.2.2.2.2.2.2.2.2 w'
        have hWrS : (cpuDCache s.1).2.2.1.2.1.1 = 0#1 := hMs.2.2.2.2.2.2.2.2.2.2.1.trans hWr0
        rw [v.hDc.2.2.2.1, hMrV, hLv0, hWrS] at hP
        rw [hS, hP.1]; simp
      by_cases hHits0 : (cpuDCache s.1).2.2.1.2.2.2.2.2.1 = 0#4
      · -- Subcase A2a: Load MISS (`waysHits = 0#4`) → launches refill!
        have hMiss := hLd.2.2.2.2 hHits0
        have hMcS0 : dcCtrlMemCmdSent c = 0#1 := hMcS0OfWb hW1
        have hLdrV1 : v.dcComb.2.2.1.2.2.1 = 1#1 := by rw [hLd.2.1, hHits0]; decide
        have hCmdV1 : v.dcComb.2.1.1 = 1#1 := by rw [hLd.2.2.1, hHits0, hMcS0]; decide
        have hLv1' : dcCtrlLoaderValid (dcCtrl (cpuDCache s'.1)) = 1#1 := by
          rw [hDcStEq, hDcNext.1, v.hDc.2.2.2.1, v.hDc.2.2.2.2.1, hMrV, hLv0, hLdrV1]; simp
        have hCnt0' : dcCtrlLoaderCounter (dcCtrl (cpuDCache s'.1)) = 0#3 := by
          rw [hDcStEq, hDcNext.2.1, v.hDc.2.2.2.1, hMrV, hLv0]; simpa using hCnt0
        have hErr0' : dcCtrlLoaderError (dcCtrl (cpuDCache s'.1)) = 0#1 := by
          rw [hDcStEq, hDcNext.2.2.2.1, v.hDc.2.2.2.1, hMrV, hLv0]; simpa [bv1_one_and] using hErr0
        have hLvp0' : dcCtrlLoaderValidPrev (dcCtrl (cpuDCache s'.1)) = 0#1 := by
          rw [hDcStEq, hDcNext.2.2.2.2.1, v.hDc.2.2.2.1]; exact hLv0
        have hPhys' : qget((cpuDCache s'.1) .stageBMmu.physicalAddress) = sBPhys := by
          rw [hDcStEq, hDcNext.2.2.2.2.2.2.1, v.hDc.2.2.2.1, v.hDc.2.2.2.2.1, hLdrV1]
          simp [bv1_one_or, show (1#1 == 0#1) = false by decide, sBPhys]
        have hM2sB : InM2Addr sBPhys := by
          have hEx := hWs.execMatch.2; dsimp only [InstExecMatchesDatapath] at hEx
          have hM1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memEn =
              1#1 := hM1
          simp only [hM1', ↓reduceIte] at hEx
          have hAddrEq : w.storeAddr = (evalQFns AluBranchShift.srcPluginFn (0#1,
              g.archReg0 ⟨(w.inst.extractLsb' 15 5).toNat, (w.inst.extractLsb' 15 5).isLt⟩,
              g.archReg0 ⟨(w.inst.extractLsb' 20 5).toNat, (w.inst.extractLsb' 20 5).isLt⟩,
              w.pc, w.inst.extractLsb' 7 25, w.ctrl.src1Ctrl.toQ, w.ctrl.src2Ctrl.toQ,
              w.ctrl.src2ForceZero, w.ctrl.srcLessUns, w.ctrl.srcUseSubLess, ())).2.2.1 := by
            rw [← hWs.rs1Match, ← hWs.rs2Match]; exact hMs.2.1
          rw [show sBPhys = w.storeAddr from hMs.2.2.2.1, hAddrEq]; exact hEx.2.1
        have hCP := (wbCommit_eval_props (dcStepWcIn s.1 v)).2.2.2.1 hW1 hWM1 hF.2.2.2.1 hF.2.1
          hF.2.2.1
        have hRedo0 : v.wbCommit.2.1 = 0#1 := by
          rw [v.hArb.1]; exact wbCommit_redo_zero _ (hMiss.2.2.2 hLv0)
        have hStuck1 : v.wbCommit.2.2.2.1 = 1#1 := by
          rcases bv1_cases v.wbCommit.2.2.2.1 with h0 | h1
          · exact absurd (hMiss.2.2.1.symm.trans (hCP.2.2.2 (v.hArb.1 ▸ h0))) (by decide)
          · exact h1
        have hWbSt1 : v.arbOut.2.2.2.1.2.2.2.1 = 1#1 := by
          rw [v.hArb.2.1, hArbP.1, v.hArb.2.2.2.2.2.2.2.2.1, hStuck1]; simp [bv1_one_or]
        have hWbRem0 : v.arbOut.2.2.2.1.2.1 = 0#1 := by
          have hBusExc0 : v.wbCommit.2.2.1 = 0#1 := by rw [v.hArb.1]; exact hCP.1
          rw [v.hArb.2.1, hArbP.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.2,
            v.hArb.2.2.2.2.2.2.2.2.2.2.1, hRedo0, hBusExc0]; decide
        have hWbV1' : qget((cpuStages s'.1) .wb.valid) = 1#1 := by
          change (cpuStages s'.1).2.2.1.1 = 1#1
          rw [hStgEq, hStgNxt.1, hWbSt1, hWbRem0, hW1]; simp
        have hWbM1' : qget((cpuStages s'.1) .wb.ctrl.memEn) = 1#1 := by
          change (cpuStages s'.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1
          rw [hStgEq, hStgNxt.2.1, hWbSt1, hWM1]; simp
        have hMcS1' : dcCtrlMemCmdSent (dcCtrl (cpuDCache s'.1)) = 1#1 := by
          rw [hDcStEq, hDcNext.2.2.2.2.2.1, v.hDc.2.2.2.1, v.hDc.2.2.2.2.1,
            v.hDc.2.2.2.2.2.2.2.2.2.1, hMcRdy, hWbSt1, hLd.2.2.2.1, hCmdV1]; simp [bv1_one_or]
        have hBusP := hBusA.2.1 hCmdV1
        refine ⟨{
          validDataCoherent := fun w' set wo hV hM2 _ => by
            rw [hTagUnch w' set] at hV hM2 ⊢; rw [hDataUnch w' _, hMemEq']
            exact hDc.coherent.validDataCoherent w' set wo hV hM2
              (fun h => absurd (hLv0.symm.trans h.1) (by decide))
          activeLoaderCoherent := fun _ _ => ⟨hErr0', fun w' b _ hLt => by
            rw [hCnt0'] at hLt; exact absurd hLt (Nat.not_lt_zero _)⟩
          s2mWriteInM2 := fun _ hWr => by
            have h0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.payload.wr = 0#1 := by
              rw [hAxiEq]; exact hBusP.1.trans hLd.1
            exact absurd (h0.symm.trans hWr) (by decide)
          m2sWriteInM2 := fun hV _ => absurd (hM2s0'.symm.trans hV) (by decide) },
          ⟨fun h0 => absurd (hLv1'.symm.trans h0) (by decide), fun _ => by
            refine ⟨by rw [hPhys']; exact hM2sB, hErr0',
              Or.inl ⟨hLvp0', hMcS1', hCnt0', hWbV1', hWbM1'⟩,
              fun w' hV hA => by
                rw [hPhys', hTagUnch] at hV hA
                have hWh1 := (hDc.wbWaysHitsExact hW1 hWM1 w').mpr ⟨hV, hA⟩
                have hWh0 : (qget((cpuDCache s.1) .stageB.waysHits)).extractLsb' w'.val 1 =
                    0#1 := by
                  change (cpuDCache s.1).2.2.1.2.2.2.2.2.1.extractLsb' w'.val 1 = 0#1
                  rw [hHits0]; rcases w' with ⟨wi, hwi⟩
                  match wi, hwi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
                exact absurd (hWh1.symm.trans hWh0) (by decide),
              Or.inl ⟨hCnt0', by rw [hAxiEq]; exact hBusA.1.trans hCmdV1,
                by rw [hAxiEq]; exact hBusP.1.trans hLd.1,
                by rw [hAxiEq, hPhys']; exact hBusP.2.1.trans hMiss.1,
                by rw [hAxiEq]; exact hBusP.2.2.2.trans hMiss.2.1,
                by rw [hEnvEq]; exact hBusA.2.2.2.1 hRv0,
                by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv0⟩⟩⟩⟩
      · -- Subcase A2b: Load HIT (`waysHits ≠ 0#4`)
        have hLdrV0 : v.dcComb.2.2.1.2.2.1 = 0#1 := by rw [hLd.2.1, beq_false_of_ne hHits0]; decide
        have hCmdV0 : v.dcComb.2.1.1 = 0#1 := by rw [hLd.2.2.1, beq_false_of_ne hHits0]; simp
        have hS2m0' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.valid = 0#1 := by
          rw [hAxiEq]; exact hBusA.1.trans hCmdV0
        have hLv0' : dcCtrlLoaderValid (dcCtrl (cpuDCache s'.1)) = 0#1 := by
          rw [hDcStEq, hDcNext.1, v.hDc.2.2.2.1, v.hDc.2.2.2.2.1, hMrV, hLv0, hLdrV0]; simp
        refine ⟨{
          validDataCoherent := fun w' set wo hV hM2 _ => by
            rw [hTagUnch w' set] at hV hM2 ⊢; rw [hDataUnch w' _, hMemEq']
            exact hDc.coherent.validDataCoherent w' set wo hV hM2
              (fun h => absurd (hLv0.symm.trans h.1) (by decide))
          activeLoaderCoherent := fun h1 => absurd (hLv0'.symm.trans h1) (by decide)
          s2mWriteInM2 := fun hV _ => absurd (hS2m0'.symm.trans hV) (by decide)
          m2sWriteInM2 := fun hV _ => absurd (hM2s0'.symm.trans hV) (by decide) },
          ⟨fun _ => ⟨fun hV => absurd (hS2m0'.symm.trans hV) (by decide),
            hMcS0OfNoCmd (hLd.2.2.2.1.trans hCmdV0),
            by rw [hEnvEq]; exact hBusA.2.2.2.1 hRv0,
            by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv0⟩,
           fun h1 => absurd (hLv0'.symm.trans h1) (by decide)⟩⟩
    · -- Subcase A1: Store in WB (`wr = 1#1`, full-word `0xF#4` in M2)
      have hStT : w.isStore = true := by rw [hWs.isStoreDef, hM1, hWr1]; decide
      have ⟨hStM2, hStMask⟩ := hFullWord w hw hStT
      have hSt := hF.2.2.2.2.2.2.2.1 hWr1
      have hMaskF : (cpuDCache s.1).2.2.1.2.2.2.2.2.2.1 = 0xF#4 :=
        hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hStMask
      have hLv0' : dcCtrlLoaderValid (dcCtrl (cpuDCache s'.1)) = 0#1 := by
        rw [hDcStEq, hDcNext.1, v.hDc.2.2.2.1, v.hDc.2.2.2.2.1, hMrV, hLv0, hSt.2.2.2.2.2.1]; simp
      have hMemEq' : applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem =
          mem.writeMasked32 (wordAlign32 sBPhys) (cpuStages s.1).2.2.1.2.2.2.2.2.1 0xF#4 := by
        rw [hAxiEq, hEnvEq, hBus.2.2.2.2.1, hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1,
          hSt.2.2.2.2.1, hMaskF]; simp [mem, sBPhys]
      have hWbSt0 : v.arbOut.2.2.2.1.2.2.2.1 = 0#1 := by
        have hSt0 : v.wbCommit.2.2.2.1 = 0#1 := by
          rw [v.hArb.1]
          exact wbCommit_stuck_zero _ hInv.bareMMode.ptwShareZero.2 hSt.2.2.2.2.2.2.2
        rw [v.hArb.2.1, hArbP.1, v.hArb.2.2.2.2.2.2.2.2.1, v.hArb.2.2.2.2.2.2.2.2.2.1, hSt0]
        decide
      have hMcS0' : dcCtrlMemCmdSent (dcCtrl (cpuDCache s'.1)) = 0#1 := by
        rw [hDcStEq, hDcNext.2.2.2.2.2.1, v.hDc.2.2.2.1, v.hDc.2.2.2.2.2.2.2.2.2.1, hWbSt0]; simp
      refine ⟨{
        validDataCoherent := fun w' set wo hV hM2 _ => by
          rw [hTagUnch w' set] at hV hM2 ⊢; rw [hMemEq']
          have hOld := hDc.coherent.validDataCoherent w' set wo hV hM2
            (fun h => absurd (hLv0.symm.trans h.1) (by decide))
          refine ⟨hOld.1, ?_⟩
          let addr32 : BitVec 32 := BitVec.cast (by decide : 20 + 7 + 3 + 2 = 32)
            (((tagWordAddr ((s.2.dcacheTags w').mem set) ++ set) ++ wo) ++ 0#2)
          rw [readWord32_writeMasked32_fullWord mem (wordAlign32 sBPhys) addr32 _
            (by rw [wordAlign32_toNat]; omega) (tag_set_word_toNat_mod4 _ _ _)]
          have hS := (hDataRams w').1 (set ++ wo)
          have hP := hDcNext.2.2.2.2.2.2.2.2.2 w'
          have hIsIo0 : (cpuDCache s.1).2.1.2.1 = 0#1 := hMs.2.2.2.2.1
          have hWrS1 : (cpuDCache s.1).2.2.1.2.1.1 = 1#1 := hMs.2.2.2.2.2.2.2.2.2.2.1.trans hWr1
          have hAmo0 : (cpuDCache s.1).2.2.1.2.1.2.2.2.1 = 0#1 := hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [v.hDc.2.2.2.1, hMrV, hLv0, v.hDc.2.2.2.2.2.2.2.2.2.1, hDcV1, hIsIo0,
            hWrS1, v.hDc.2.2.2.2.1, hF.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.1, hF.2.2.2.2.1, hAmo0, hMaskF] at hP
          rw [hS, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
          by_cases hEq : addr32 = wordAlign32 sBPhys
          · simp only [hEq, ↓reduceIte]
            have hPts := tag_set_word_parts (tagWordAddr ((s.2.dcacheTags w').mem set)) set wo
            have hPts := tag_set_word_parts (tagWordAddr ((s.2.dcacheTags w').mem set)) set wo
            have hPtsB := tag_set_word_parts (sBPhys.extractLsb' 12 20) (sBPhys.extractLsb' 5 7)
              (sBPhys.extractLsb' 2 3)
            have hAEq : addr32 = BitVec.cast (by decide : 20 + 7 + 3 + 2 = 32)
                (((sBPhys.extractLsb' 12 20 ++ sBPhys.extractLsb' 5 7) ++
                  sBPhys.extractLsb' 2 3) ++ 0#2) :=
              hEq.trans (tag_set_word_eq_wordAlign32 sBPhys).symm
            have hTagEq : tagWordAddr ((s.2.dcacheTags w').mem set) = sBPhys.extractLsb' 12 20 := by
              rw [← hPts.1]; exact (congrArg (BitVec.extractLsb' 12 20) hAEq).trans hPtsB.1
            have hSetEq : set = sBPhys.extractLsb' 5 7 := by
              rw [← hPts.2.1]; exact (congrArg (BitVec.extractLsb' 5 7) hAEq).trans hPtsB.2.1
            have hWoEq : wo = sBPhys.extractLsb' 2 3 := by
              rw [← hPts.2.2]; exact (congrArg (BitVec.extractLsb' 2 3) hAEq).trans hPtsB.2.2
            have hHit1 : (qget((cpuDCache s.1) .stageB.waysHits)).extractLsb' w'.val 1 = 1#1 :=
              (hDc.wbWaysHitsExact hW1 hWM1 w').mpr ⟨by rw [← hSetEq]; exact hV,
                by rw [← hSetEq]; exact hTagEq⟩
            have hHitsNe0 : (cpuDCache s.1).2.2.1.2.2.2.2.2.1 ≠ 0#4 := fun h0 => by
              have h0' : (qget((cpuDCache s.1) .stageB.waysHits)).extractLsb' w'.val 1 = 0#1 := by
                change (cpuDCache s.1).2.2.1.2.2.2.2.2.1.extractLsb' w'.val 1 = 0#1
                rw [h0]; exact extract_zero_four w'
              exact absurd (hHit1.symm.trans h0') (by decide)
            have hAdr10 : set ++ wo = sBPhys.extractLsb' 2 10 := by
              rw [hSetEq, hWoEq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
              by_cases h3 : i < 3
              · simp [h3, hi]
              · simp [h3, hi, show i - 3 < 7 by omega, show 5 + (i - 3) = 2 + i by omega]
            have hHit1' : (cpuDCache s.1).2.2.1.2.2.2.2.2.1.extractLsb' w'.val 1 = 1#1 := hHit1
            simp [beq_false_of_ne hHitsNe0, hHit1', hAdr10, expandByteMask4_all_ones,
              bv32_and_allOnes, sBPhys]
          · simp only [hEq, bv1_zero_and, bv1_zero_or, show (0#1 != 0#1) = false by decide,
              Bool.false_eq_true, ↓reduceIte]
            have hNotWr : ¬((1#1 &&& (BitVec.ofBool (0#1 == 0#1) &&& (1#1 &&&
                (BitVec.ofBool (BitVec.ofBool ((cpuDCache s.1).2.2.1.2.2.2.2.2.1 == 0#4) == 0#1) &&&
                 (BitVec.ofBool (0#1 == 0#1) &&& (BitVec.ofBool (0#1 == 0#1) &&&
                  BitVec.ofBool (0#1 == 0#1)))))) &&&
                (cpuDCache s.1).2.2.1.2.2.2.2.2.1.extractLsb' w'.val 1) = 1#1 ∧
                set ++ wo = sBPhys.extractLsb' 2 10) := by
              rintro ⟨hEn, hAdr⟩
              have hHit1 : (qget((cpuDCache s.1) .stageB.waysHits)).extractLsb' w'.val 1 = 1#1 :=
                ((bv1_and_eq_one_iff _ _).mp hEn).2
              have hSetEq : set = sBPhys.extractLsb' 5 7 := by
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                have hb := congrArg (fun x : BitVec 10 => x.getLsbD (3 + i)) hAdr
                simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
                  show ¬(3 + i < 3) by omega, show 3 + i - 3 = i by omega,
                  show 3 + i < 10 by omega, show 2 + (3 + i) = 5 + i by omega,
                  decide_true, Bool.true_and, ↓reduceIte] at hb
                rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
                exact hb
              have hWoEq : wo = sBPhys.extractLsb' 2 3 := by
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                have hb := congrArg (fun x : BitVec 10 => x.getLsbD i) hAdr
                simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
                  hi, show i < 10 by omega, decide_true, Bool.true_and, ↓reduceIte] at hb
                rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
                exact hb
              have hTagEq := ((hDc.wbWaysHitsExact hW1 hWM1 w').mp hHit1).2; rw [← hSetEq] at hTagEq
              apply hEq; dsimp only [addr32]; rw [hTagEq, hSetEq, hWoEq]
              exact tag_set_word_eq_wordAlign32 sBPhys
            rw [ite_eq_right_iff.mpr (fun h => absurd h hNotWr)]; exact hOld.2
        activeLoaderCoherent := fun h1 => absurd (hLv0'.symm.trans h1) (by decide)
        s2mWriteInM2 := fun _ _ => by
          have hP := hBusA.2.1 hSt.1
          have hAdr : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.payload.address =
              w.storeAddr := by rw [hAxiEq]; exact hP.2.1.trans (hSt.2.2.1.trans hMs.2.2.2.1)
          have hMsk : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.payload.mask = 0xF#4 := by
            rw [hAxiEq]; exact hP.2.2.1.trans (hSt.2.2.2.2.1.trans hMaskF)
          exact ⟨by rw [hAdr]; exact hStM2, fun _ => hMsk⟩
        m2sWriteInM2 := fun hV _ => absurd (hM2s0'.symm.trans hV) (by decide) },
        ⟨fun _ => ⟨fun _ => by rw [hAxiEq]; exact (hBusA.2.1 hSt.1).1.trans hSt.2.1,
          fun _ => hMcS0', by rw [hEnvEq]; exact hBusA.2.2.2.1 hRv0,
          by rw [hAxiEq]; exact hBus.2.2.2.2.2.1.trans hRv0⟩,
         fun h1 => absurd (hLv0'.symm.trans h1) (by decide)⟩⟩

/-- **Main 1-Step DCache–DBus Coherence & Tag-Uniqueness Preservation (`dcacheBusInv_preserve`):**
Preserves `DCacheBusInv` across any non-reset quiescent bare-M-mode cycle of `CoreBusStep`
where every store in WB targets M2 with full-word mask `0xF#4` (`allStoresFullWord = true`),
directly yielding both `DCacheMemCoherent s' (applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem)`
(with `allStoresFullWord = true`) and 4-way DCache tag uniqueness `hDcTagUniq'`. -/
theorem dcacheBusInv_preserve (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g : PipeGhost)
    (hInv : PipeGhostInv img baseAddr s env g)
    (hDc : DCacheBusInv s env)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1)
    (_hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hFullWord : ∀ w, g.wbG = some w → w.isStore = true →
      InM2Addr w.storeAddr ∧ w.storeMask = 0xF#4) :
    DCacheBusInv s' env' := by
  obtain ⟨⟨hCpuEq, hRams⟩, hEnvStep⟩ := hStep
  let effIn := feedCoreBusEnv env inp
  let fullIn := feedRamsToCpuAclk s.2 effIn
  obtain ⟨v⟩ := stepCpuAclk_dcacheView s.1 fullIn
  have hEffRst : fullIn.1 = 0#1 := by rcases inp with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩; exact hNoRst
  have hDbusIn : fullIn.2.2.2.2.1 = env.dbusAxiRsp := by
    rcases inp with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩; rfl
  have hSramRd : fullIn.2.2.2.2.2.1.2.2.1 =
      (qvec4OfFn (fun w => (s.2.dcacheData w).rdReg),
       qvec4OfFn (fun w => (s.2.dcacheTags w).rdReg), ()) := by
    rcases inp with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩; rfl
  have hLast1 : v.dcComb.2.1.2.2.2.2.2.2.2.1 = 1#1 := by rw [v.hW1.2.2.2]; rfl
  have hAxOut : qget((cpuAclkStepFn s.1 fullIn).2 .dbusAxi) =
      DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1) := v.hW1.2.1.trans v.hW1.1
  have hCmdRdy1 : v.axiOut.1 = 1#1 := by
    rw [v.hW1.1]
    change BitVec.ofBool ((DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).m2s.valid == 0#1) = 1#1
    rw [hDc.m2sEmpty]; decide
  have hPtwWb0 : (cpuStages s.1).2.2.2.1.2.1 = 0#1 := hInv.bareMMode.ptwShareZero.2
  have hMmu := mmu_bareMMode_bypass_and_ptwIdle fullIn.1 (cpuMmu s.1) v.mmuLIn
    Mmu.MmuLateIn.qtype.default v.hCsrMmu.2.2.2.2.1
    (by rw [v.hCsrMmu.2.2.2.2.2, v.hCsrMmu.1]
        change v.csrEIn.1.1.2.2.1.1 = 0#1; rw [v.hCsrMmu.2.1]; exact hInv.bareMMode.satpBare)
    hInv.bareMMode.ptwIdle
  have hForceDp0 : v.forceDp = 0#1 :=
    v.hExAlu.2 (by rw [v.hCsrMmu.2.2.2.1]; exact hMmu.2.2.2.2.2.2.2.1)
  have hExecRefill : v.dcComb.1.2.1 = dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) := by
    rw [v.hW1.2.2.2]; rfl
  let c := dcCtrl (cpuDCache s.1)
  let sBPhys := qget((cpuDCache s.1) .stageBMmu.physicalAddress)
  let axiR := DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)
  have hActiveNoStore : dcCtrlLoaderValid c = 1#1 →
      v.dcComb.2.1.1 = 0#1 ∧
      (v.dcIn.2.2.2.2.2.1.1 &&& (BitVec.ofBool ((cpuDCache s.1).2.1.2.1 == 0#1) &&&
        ((cpuDCache s.1).2.2.1.2.1.1 &&&
         (BitVec.ofBool (BitVec.ofBool ((cpuDCache s.1).2.2.1.2.2.2.2.2.1 == 0#4) == 0#1) &&&
          (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.1 == 0#1) &&&
           (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.2.1 == 0#1) &&&
            BitVec.ofBool (v.dcIn.2.2.1.2.1 == 0#1))))))) = 0#1 := by
    intro hLv1
    have hAct := hDc.refillCoupling.2 hLv1
    rcases bv1_cases v.dcWbValid with hDcV0 | hDcV1
    · exact ⟨by rw [v.hW1.2.2.2]; exact (dcacheWbComb_invalid_full _ hDcV0).2.1,
        by rw [v.hDc.2.2.2.2.2.2.2.2.2.1, hDcV0]; simp⟩
    · have h1 := hDcV1; rw [v.hW1.2.2.1, hPtwWb0, bv1_or_zero] at h1
      obtain ⟨hW1, hWM1⟩ := (bv1_and_eq_one_iff _ _).mp h1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hInv.wbPresence.mpr hW1)
      have hWs := hInv.stageSpec.wbSpec w hw
      have hM1 : w.ctrl.memEn = 1#1 := hWs.ctrlMatch.2.2.2.1.symm.trans hWM1
      have hMs := hWs.memStageBMatch hM1
      rcases bv1_cases w.ctrl.memWr with hWr0 | hWr1
      · rcases hAct.2.2.1 with ⟨_, hMcS1, _, _, _⟩ | ⟨hW0, _⟩
        · have hF := wbComb_m2_of_spec hWs v hDcV1 hM1 hCmdRdy1
          have hLd := hF.2.2.2.2.2.2.2.2.1 hWr0
          exact ⟨by rw [hLd.2.2.1]; change (_ &&& BitVec.ofBool (dcCtrlMemCmdSent c == 0#1)) = 0#1
                    rw [hMcS1]; simp,
            by have hWrS0 : (cpuDCache s.1).2.2.1.2.1.1 = 0#1 :=
                 hMs.2.2.2.2.2.2.2.2.2.2.1.trans hWr0
               rw [hWrS0]; simp⟩
        · exact absurd (hW0.symm.trans hW1) (by decide)
      · exact absurd ((hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hWr1).2.2.2.symm.trans hLv1)
          (by decide)
  have hNoCmdOnRead : qget((cpuDbusAxi s.1) .s2m.valid) = 1#1 →
      qget((cpuDbusAxi s.1) .s2m.payload.wr) = 0#1 → v.dcComb.2.1.1 = 0#1 := by
    intro hS2mV hS2mWr0
    rcases bv1_cases (dcCtrlLoaderValid c) with hLv0 | hLv1
    · exact absurd (((hDc.refillCoupling.1 hLv0).1 hS2mV).symm.trans hS2mWr0) (by decide)
    · exact (hActiveNoStore hLv1).1
  have hAxiEq : cpuDbusAxi s'.1 = DbusAxi.dbusAxiNext.eval (0#1, (cpuDbusAxi s.1,
      (v.dcComb.2.1.1, (v.dcComb.2.1.2.1, v.dcComb.2.1.2.2.2.1, v.dcComb.2.1.2.2.2.2.1,
       v.dcComb.2.1.2.2.2.2.2.1, v.dcComb.2.1.2.2.2.2.2.2.1, 1#1, ()),
       1#1, 1#1, env.bValid, 1#1, env.rValid, 0#2, env.rData, ()))) := by
    rw [hCpuEq, v.hAxi, hEffRst, hLast1, hDbusIn]; rfl
  let ibV := qget((cpuAclkStepFn s.1 fullIn).2 .ibusCmd.cmdValid)
  let ibA := qget((cpuAclkStepFn s.1 fullIn).2 .ibusCmd.cmdAddr)
  have hEnvEq : env' = env.step (dcStepBusCmd (cpuDbusAxi s.1) ibV ibA) := by
    rw [hEnvStep]; congr 1
  have hBus := dbusAxi_busEnv_step_exact (cpuDbusAxi s.1) v.dcComb.2.1.1 v.dcComb.2.1.2.1
    v.dcComb.2.1.2.2.2.1 v.dcComb.2.1.2.2.2.2.1 v.dcComb.2.1.2.2.2.2.2.1
    v.dcComb.2.1.2.2.2.2.2.2.1 env ibV ibA
    hDc.m2sEmpty hInv.bareMMode.coreInv.2.2.2.2.2.2.2.2.1.2.1
    hInv.bareMMode.dbusForkEnOne.1 hInv.bareMMode.dbusForkEnOne.2
    hDc.awPendingFalse hDc.pendingWritesEqBValid hNoCmdOnRead
  have hDcNext := dcacheNext_step_spec v.dcIn (v.hDc.2.2.1.trans hEffRst)
    (by rw [v.hDc.2.2.2.1]; exact hInv.bareMMode.dcFlushDone)
  have hDcStEq : cpuDCache s'.1 = (DataCache.dcacheNextMod.eval v.dcIn).1 := by rw [hCpuEq, v.hDc.1]
  have hDcSramEq : projCmdsFromCoreOut (cpuAclkStepFn s.1 fullIn).2 =
      { icacheBanks := qvec4Get qget((cpuAclkStepFn s.1 fullIn).2 .sramCmd.icacheBanks)
      , icacheTags  := qvec4Get qget((cpuAclkStepFn s.1 fullIn).2 .sramCmd.icacheTags)
      , dcacheTags  := qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1
      , dcacheData  := qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 } := by
    dsimp only [projCmdsFromCoreOut]; rw [← v.hDc.2.1]; rfl
  have hTagRams : ∀ w : Fin 4,
      SyncRamStep expandUnmasked (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w)
        (s.2.dcacheTags w) (s'.2.dcacheTags w) := fun w => by
    have h := hRams.2.2.1 w; rw [hDcSramEq] at h; exact h
  have hDataRams : ∀ w : Fin 4,
      SyncRamStep expandByteMask4 (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w)
        (s.2.dcacheData w) (s'.2.dcacheData w) := fun w => by
    have h := hRams.2.2.2 w; rw [hDcSramEq] at h; exact h
  have hMrV : v.dcIn.2.2.2.2.2.2.1.2.2.2.2.1 = axiR.rsp.valid := by
    rw [v.hDc.2.2.2.2.2.2.2.2.2.2.2.1, v.hW1.1]; rfl
  let refillWr := dcCtrlLoaderValid c &&& axiR.rsp.valid
  let ldrDone := refillWr &&& BitVec.ofBool (dcCtrlLoaderCounter c == 7#3)
  have hTagMemStep : ∀ (w : Fin 4) (set : BitVec 7),
      (s'.2.dcacheTags w).mem set =
        if (ldrDone &&& (dcCtrlLoaderWays c).extractLsb' w.val 1) = 1#1 ∧
            set = sBPhys.extractLsb' 5 7 then
          ramWrData (ramCmdWr (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w))
        else (s.2.dcacheTags w).mem set := fun w set => by
    have hS := (hTagRams w).1 set; have hP := hDcNext.2.2.2.2.2.2.2.2.1 w
    rw [v.hDc.2.2.2.1, hMrV] at hP; rw [hS, hP.1]
    by_cases hEn : (ldrDone &&& (dcCtrlLoaderWays c).extractLsb' w.val 1) = 1#1
    · dsimp only [ldrDone, refillWr, c] at hEn
      rw [(hP.2.1 ((bv1_and_eq_one_iff _ _).mp hEn).1).1]
      by_cases hSet : set = sBPhys.extractLsb' 5 7 <;>
        simp [ldrDone, refillWr, c, sBPhys, hEn, hSet, expandUnmasked, bv22_and_allOnes]
    · dsimp only [ldrDone, refillWr, c] at hEn; simp [ldrDone, refillWr, c, hEn]
  have hTagUniq' : ∀ (set : BitVec 7) (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((s'.2.dcacheTags w1).mem set) = 1#1 →
      tagWordAddr ((s'.2.dcacheTags w1).mem set) = tag →
      tagWordValid ((s'.2.dcacheTags w2).mem set) = 1#1 →
      tagWordAddr ((s'.2.dcacheTags w2).mem set) = tag → w1 = w2 := by
    intro set tag w1 w2 hV1 hA1 hV2 hA2
    rcases bv1_cases ldrDone with hLd0 | hLd1
    · rw [hTagMemStep w1 set, hLd0] at hV1 hA1; rw [hTagMemStep w2 set, hLd0] at hV2 hA2
      simp only [bv1_zero_and, show (0#1 : BitVec 1) ≠ 1#1 by decide, false_and, ↓reduceIte]
        at hV1 hA1 hV2 hA2
      exact hDc.tagUniq set tag w1 w2 hV1 hA1 hV2 hA2
    · have hLv1 : dcCtrlLoaderValid c = 1#1 :=
        ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp hLd1).1).1
      have hAbsent := (hDc.refillCoupling.2 hLv1).2.2.2.1
      have hOh := hInv.bareMMode.coreInv.2.2.2.2.2.2.2.1.2.2.1
      rw [hTagMemStep w1 set, hLd1, bv1_one_and] at hV1 hA1
      rw [hTagMemStep w2 set, hLd1, bv1_one_and] at hV2 hA2
      by_cases hSet : set = sBPhys.extractLsb' 5 7
      · subst hSet
        rcases bv1_cases ((dcCtrlLoaderWays c).extractLsb' w1.val 1) with hW1_0 | hW1_1 <;>
        rcases bv1_cases ((dcCtrlLoaderWays c).extractLsb' w2.val 1) with hW2_0 | hW2_1
        · simp [hW1_0] at hV1 hA1; simp [hW2_0] at hV2 hA2
          exact hDc.tagUniq _ tag w1 w2 hV1 hA1 hV2 hA2
        · exfalso; simp [hW1_0] at hV1 hA1; simp [hW2_1] at hA2
          have hP2 := (hDcNext.2.2.2.2.2.2.2.2.1 w2).2.1 (by rw [v.hDc.2.2.2.1, hMrV]; exact hLd1)
          rw [v.hDc.2.2.2.1] at hP2; rw [hP2.2.2.2] at hA2
          exact hAbsent w1 hV1 (hA1.trans hA2.symm)
        · exfalso; simp [hW1_1] at hA1; simp [hW2_0] at hV2 hA2
          have hP1 := (hDcNext.2.2.2.2.2.2.2.2.1 w1).2.1 (by rw [v.hDc.2.2.2.1, hMrV]; exact hLd1)
          rw [v.hDc.2.2.2.1] at hP1; rw [hP1.2.2.2] at hA1
          exact hAbsent w2 hV2 (hA2.trans hA1.symm)
        · exact isOneHot4_extract_unique hOh hW1_1 hW2_1
      · simp [hSet] at hV1 hA1 hV2 hA2; exact hDc.tagUniq set tag w1 w2 hV1 hA1 hV2 hA2
  have hArbP := fourStageArb_dc_props v.arbIn
  have hStgNxt := stageRegsNext_mem_wb_exact (cpuStages s.1) (dcStepArbCtrl s.1 v) v.stgDp
  have hStgEq : cpuStages s'.1 = (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
      (0#1, dcStepArbCtrl s.1 v, v.stgDp, ())).1 := by rw [hCpuEq, v.hStages.1, hEffRst]
  have hMemTagRd' : qget((cpuStages s'.1) .mem.valid) = 1#1 →
      qget((cpuStages s'.1) .mem.ctrl.wb.memEn) = 1#1 →
      ∀ w : Fin 4, (s'.2.dcacheTags w).rdReg =
        (s'.2.dcacheTags w).mem (qget((cpuStages s'.1) .mem.rfData).extractLsb' 5 7) := by
    intro hM1' hME1' w
    have hM1'' : (cpuStages s'.1).2.1.1 = 1#1 := hM1'
    have hME1'' : (cpuStages s'.1).2.1.2.2.2.1.1.2.2.2.1 = 1#1 := hME1'
    rw [hStgEq, hStgNxt.2.2.1] at hM1''; rw [hStgEq, hStgNxt.2.2.2.1] at hME1''
    change (s'.2.dcacheTags w).rdReg =
      (s'.2.dcacheTags w).mem ((cpuStages s'.1).2.1.2.2.2.2.2.2.1.extractLsb' 5 7)
    rw [hStgEq, hStgNxt.2.2.2.2]
    rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
    · rw [hMS0] at hM1'' hME1'' ⊢; simp only [beq_self_eq_true, ↓reduceIte] at hM1'' hME1'' ⊢
      obtain ⟨hEx1, hExMov1⟩ := (bv1_and_eq_one_iff _ _).mp hM1''
      rw [v.hArb.2.1, hArbP.2.2.2.2.2.2.2] at hExMov1
      have hExStk0 := (bv1_not_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hExMov1).1
      have hExRem0 := (bv1_not_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hExMov1).2
      have hLv0 : dcCtrlLoaderValid c = 0#1 := by
        rcases bv1_cases (dcCtrlLoaderValid c) with h0 | h1; exact h0
        exfalso; rw [hArbP.2.2.2.2.2.2.1, v.hArb.2.2.1 hEx1 (hExecRefill.trans h1)] at hExStk0
        simp [bv1_one_or] at hExStk0
      have hLd0 : ldrDone = 0#1 := by simp [ldrDone, refillWr, hLv0]
      have hMemBr0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
        rw [hArbP.2.2.2.2.2.1, v.hArb.2.2.2.2.2.2.1] at hExRem0
        rcases bv1_cases ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) with h0 | h1
        · exact h0
        · rw [h1] at hExRem0; simp [bv1_one_or, bv1_or_one] at hExRem0
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hInv.exPresence.mpr hEx1)
      have hEs := hInv.stageSpec.exSpec e he
      have hNS : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
          ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
        rcases bv1_cases (cpuStages s.1).2.1.1 with hm0 | hm1
        · simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, hm0]
        · rw [hm1, bv1_one_and] at hMemBr0
          simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, hm1, hMemBr0]
      rw [hNS] at hEs
      have hLeg := (hEs.nonSpecMatch rfl).2.2.2.2.1.2.1
      have hCtrlEq := hEs.stageMatch.2.2.2.1
      have hEMem : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e.inst)).ctrl.memEn =
          1#1 := by
        have h1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.wb.memEn =
            1#1 := hME1''
        rw [hCtrlEq] at h1; exact h1
      have hAluC : (cpuStages s.1).1.2.2.2.2.1.2.2.1 = AluCtrl.addSub.toQ := by
        have h1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.aluCtrl =
            (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval e.inst)).ctrl.aluCtrl.toQ := by
          rw [hCtrlEq]; exact mkDecExCtrl_aluCtrl _
        rw [rv32Decode_memEn_aluCtrl_addSub e.inst hLeg hEMem] at h1; exact h1
      rw [v.hStages.2.2, hForceDp0, v.hStages.2.1, v.hExAlu.1, hAluC, qIntAlu_addSub]
      simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      have hTc := hDcNext.2.2.2.2.2.2.2.2.1 w; rw [v.hDc.2.2.2.1, hMrV] at hTc
      have hRd1 : ramRdEn (ramCmdRd
          (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w)) = 1#1 := by
        rw [hTc.2.2.1, v.hDc.2.2.2.2.2.1, v.hDc.2.2.2.2.2.2.2.1, hEx1, hME1'', hMS0]
        simp [bv1_one_or]
      have hWr0 : ramWrEn (ramCmdWr
          (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w)) = 0#1 := by
        rw [hTc.1, show dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) &&& axiR.rsp.valid &&&
          BitVec.ofBool (dcCtrlLoaderCounter (dcCtrl (cpuDCache s.1)) == 7#3) = 0#1 from hLd0]; simp
      have hRdAdr : ramRdAddr (ramCmdRd
          (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w)) =
          v.srcOut.2.2.1.extractLsb' 5 7 := by
        rw [hTc.2.2.2, v.hDc.2.2.2.2.2.2.1, hForceDp0]
        simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [(hTagRams w).2.2 hRd1 (fun ⟨hW, _⟩ => absurd (hWr0.symm.trans hW) (by decide)),
        hRdAdr, hTagMemStep w _]; simp [hLd0]
    · rw [hMS1] at hM1'' hME1'' ⊢
      simp only [show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        at hM1'' hME1'' ⊢
      have hM1 : (cpuStages s.1).2.1.1 = 1#1 := ((bv1_and_eq_one_iff _ _).mp hM1'').2
      have hLd0 : ldrDone = 0#1 := by
        rcases bv1_cases (dcCtrlLoaderValid c) with h0 | h1; · simp [ldrDone, refillWr, h0]
        rcases (hDc.refillCoupling.2 h1).2.2.1 with ⟨_, _, hCnt0, _, _⟩ | ⟨_, hM0⟩
        · simp [ldrDone, c, hCnt0]
        · exact absurd (hM0.symm.trans hM1) (by decide)
      have hRd0 : ramRdEn (ramCmdRd
          (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w)) = 0#1 := by
        rw [(hDcNext.2.2.2.2.2.2.2.2.1 w).2.2.1, v.hDc.2.2.2.2.2.2.2.1, hMS1]; simp
      rw [(hTagRams w).2.1 hRd0, hTagMemStep w _]
      simp only [hLd0, bv1_zero_and, show (0#1 : BitVec 1) ≠ 1#1 by decide, false_and, ↓reduceIte]
      exact hDc.memTagRdExact hM1 hME1'' w
  have hWbWaysHits' : qget((cpuStages s'.1) .wb.valid) = 1#1 →
      qget((cpuStages s'.1) .wb.ctrl.memEn) = 1#1 →
      let sBPhys' := qget((cpuDCache s'.1) .stageBMmu.physicalAddress)
      ∀ w : Fin 4, (qget((cpuDCache s'.1) .stageB.waysHits)).extractLsb' w.val 1 = 1#1 ↔
        (tagWordValid ((s'.2.dcacheTags w).mem (sBPhys'.extractLsb' 5 7)) = 1#1 ∧
         tagWordAddr ((s'.2.dcacheTags w).mem (sBPhys'.extractLsb' 5 7)) =
           sBPhys'.extractLsb' 12 20) := by
    intro hW1' hWE1' sBPhys' w
    have hW1'' : (cpuStages s'.1).2.2.1.1 = 1#1 := hW1'
    have hWE1'' : (cpuStages s'.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 := hWE1'
    rw [hStgEq, hStgNxt.1] at hW1''; rw [hStgEq, hStgNxt.2.1] at hWE1''
    have hBPhysEq : sBPhys' =
        qget((DataCache.dcacheNextMod.eval v.dcIn).1 .stageBMmu.physicalAddress) := by
      dsimp only [sBPhys']; rw [hDcStEq]
    have hWHitsEq : qget((cpuDCache s'.1) .stageB.waysHits) =
        qget((DataCache.dcacheNextMod.eval v.dcIn).1 .stageB.waysHits) := by rw [hDcStEq]
    rcases bv1_cases v.arbOut.2.2.2.1.2.2.2.1 with hWS0 | hWS1
    · rw [hWS0] at hW1'' hWE1''; simp only [beq_self_eq_true, ↓reduceIte] at hW1'' hWE1''
      obtain ⟨hM1, hMMov1⟩ := (bv1_and_eq_one_iff _ _).mp hW1''
      rw [v.hArb.2.1, hArbP.2.2.2.2.1] at hMMov1
      have hMRem0 := (bv1_not_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hMMov1).2
      have hWbRedo0 : v.wbCommit.2.1 = 0#1 := by
        rw [hArbP.2.2.1, v.hArb.2.2.2.2.2.2.2.2.2.2.2.1] at hMRem0
        rcases bv1_cases v.wbCommit.2.1 with h0 | h1; exact h0
        rw [h1] at hMRem0; simp [bv1_one_or, bv1_or_one] at hMRem0
      have hLv0 : dcCtrlLoaderValid c = 0#1 := by
        rcases bv1_cases (dcCtrlLoaderValid c) with h0 | h1; exact h0
        exfalso
        rcases (hDc.refillCoupling.2 h1).2.2.1 with ⟨hLvp0, _, _, hW1, hWM1⟩ | ⟨_, hM0⟩
        · have hW1' : (cpuStages s.1).2.2.1.1 = 1#1 := hW1
          have hWM1' : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 := hWM1
          have hDcV1 : v.dcWbValid = 1#1 := by rw [v.hW1.2.2.1, hW1', hWM1']; simp [bv1_one_or]
          obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hInv.wbPresence.mpr hW1)
          have hWs := hInv.stageSpec.wbSpec w0 hw0
          have hF := wbComb_m2_of_spec hWs v hDcV1 (hWs.ctrlMatch.2.2.2.1.symm.trans hWM1) hCmdRdy1
          have hCP := (wbCommit_eval_props (dcStepWcIn s.1 v)).2.2.2.1 hW1 hWM1 hF.2.2.2.1 hF.2.1
            hF.2.2.1
          have hR0 : (PipeArb.wbCommitEval.eval (dcStepWcIn s.1 v)).2.1 = 0#1 := by
            rw [← v.hArb.1]; exact hWbRedo0
          exact absurd ((hF.2.2.2.2.2.2.2.2.2 h1 hLvp0).symm.trans (hCP.2.2.1 hR0)) (by decide)
        · exact absurd (hM0.symm.trans hM1) (by decide)
      have hP2Ldr0 : v.dcComb.2.2.1.2.2.1 = 0#1 := by
        rcases bv1_cases v.dcWbValid with h0 | h1
        · rw [v.hW1.2.2.2]; exact (dcacheWbComb_invalid_full _ h0).2.2.1
        · have h1' := h1; rw [v.hW1.2.2.1, hPtwWb0, bv1_or_zero] at h1'
          obtain ⟨hW1, hWM1⟩ := (bv1_and_eq_one_iff _ _).mp h1'
          obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hInv.wbPresence.mpr hW1)
          have hWs := hInv.stageSpec.wbSpec w0 hw0
          have hF := wbComb_m2_of_spec hWs v h1 (hWs.ctrlMatch.2.2.2.1.symm.trans hWM1) hCmdRdy1
          rcases bv1_cases w0.ctrl.memWr with hWr0 | hWr1
          · have hLd := hF.2.2.2.2.2.2.2.2.1 hWr0; rw [hLd.2.1]
            by_cases h0 : (cpuDCache s.1).2.2.1.2.2.2.2.2.1 = 0#4
            · exfalso
              have hCP := (wbCommit_eval_props (dcStepWcIn s.1 v)).2.2.2.1 hW1 hWM1 hF.2.2.2.1
                hF.2.1 hF.2.2.1
              have hWbSt0 : (PipeArb.wbCommitEval.eval (dcStepWcIn s.1 v)).2.2.2.1 = 0#1 := by
                rw [← v.hArb.1]
                rw [v.hArb.2.1, hArbP.1, v.hArb.2.2.2.2.2.2.2.2.1,
                  v.hArb.2.2.2.2.2.2.2.2.2.1] at hWS0
                simpa [bv1_or_zero] using hWS0
              exact absurd ((hLd.2.2.2.2 h0).2.2.1.symm.trans (hCP.2.2.2 hWbSt0)) (by decide)
            · simp [beq_false_of_ne h0]
          · exact (hF.2.2.2.2.2.2.2.1 hWr1).2.2.2.2.2.1
      have hLd0 : ldrDone = 0#1 := by simp [ldrDone, refillWr, hLv0]
      have hPhys' : sBPhys' = v.dcIn.2.2.2.2.1.2.2.2.1.1 := by
        rw [hBPhysEq, hDcNext.2.2.2.2.2.2.1, v.hDc.2.2.2.2.2.2.2.2.2.1, v.hDc.2.2.2.2.1,
          v.hDc.2.2.2.1, hWS0, hP2Ldr0, hLv0]; simp
      have hWH' : qget((cpuDCache s'.1) .stageB.waysHits) =
          (CacheCommon.wayHits4 (var := QType.interp) (fn := QType.interpFn)
            (.const (qvec4OfFn (fun w => (s.2.dcacheTags w).rdReg)))
            (.const (v.dcIn.2.2.2.2.1.2.2.2.1.1.extractLsb' 12 20))).interp := by
        rw [hWHitsEq, hDcNext.2.2.2.2.2.2.2.1, v.hDc.2.2.2.2.2.2.2.2.2.1,
          v.hDc.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hSramRd, hWS0]; simp
      have hSet' : sBPhys'.extractLsb' 5 7 = (cpuStages s.1).2.1.2.2.2.2.2.2.1.extractLsb' 5 7 := by
        rw [hPhys', v.hDc.2.2.2.2.2.2.2.2.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hi,
          show 5 + i < 12 by omega, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
      rw [hWH', wayHits4_extract_iff, hPhys', hTagMemStep w _]
      simp only [hLd0, bv1_zero_and, show (0#1 : BitVec 1) ≠ 1#1 by decide, false_and, ↓reduceIte]
      have hQv : qvec4Get (qvec4OfFn (fun w => (s.2.dcacheTags w).rdReg)) w =
          (s.2.dcacheTags w).rdReg := by
        rcases w with ⟨wi, hwi⟩; match wi, hwi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      rw [hQv, ← hPhys', hSet']
      exact (by rw [hDc.memTagRdExact hM1 hWE1'' w]; rfl)
    · rw [hWS1] at hW1'' hWE1''
      simp only [show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        at hW1'' hWE1''
      have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 := ((bv1_and_eq_one_iff _ _).mp hW1'').2
      have hLd0 : ldrDone = 0#1 := by
        rcases bv1_cases (dcCtrlLoaderValid c) with h0 | h1; · simp [ldrDone, refillWr, h0]
        rcases (hDc.refillCoupling.2 h1).2.2.1 with ⟨_, _, hCnt0, _, _⟩ | ⟨hW0, _⟩
        · simp [ldrDone, c, hCnt0]
        · exact absurd (hW0.symm.trans hW1) (by decide)
      have hPhys' : sBPhys' = sBPhys := by
        rw [hBPhysEq, hDcNext.2.2.2.2.2.2.1, v.hDc.2.2.2.2.2.2.2.2.2.1, v.hDc.2.2.2.1, hWS1]
        simp [sBPhys]
      have hWH' : qget((cpuDCache s'.1) .stageB.waysHits) =
          qget((cpuDCache s.1) .stageB.waysHits) := by
        rw [hWHitsEq, hDcNext.2.2.2.2.2.2.2.1, v.hDc.2.2.2.2.2.2.2.2.2.1, v.hDc.2.2.2.1, hWS1]
        simp; rfl
      rw [hWH', hPhys', hTagMemStep w _]
      simp only [hLd0, bv1_zero_and, show (0#1 : BitVec 1) ≠ 1#1 by decide, false_and, ↓reduceIte]
      exact hDc.wbWaysHitsExact hW1 hWE1'' w
  let ctx : DcStepCtx img baseAddr s s' env env' inp g :=
    ⟨hInv, hDc, v, hEffRst, hCpuEq, hCmdRdy1, hAxiEq, ibV, ibA, hEnvEq, hTagRams, hDataRams,
      hNoCmdOnRead⟩
  have hCohAndRefill :
      DCacheMemCoherent s' (applyPendingDbusWrites (cpuDbusAxi s'.1) env'.extMem) true ∧
      DCacheRefillCoupling s' env' := by
    rcases bv1_cases (dcCtrlLoaderValid c) with hLv0 | hLv1
    · exact dcacheBusInv_preserve_idle ctx hFullWord hLv0
    · exact dcacheBusInv_preserve_active ctx hLv1 (hActiveNoStore hLv1).1 (hActiveNoStore hLv1).2
  exact
    { coherent := hCohAndRefill.1
      tagUniq := hTagUniq'
      awPendingFalse := by rw [hEnvEq]; exact hBus.2.2.2.1
      m2sEmpty := by rw [hAxiEq]; exact hBus.2.1
      pendingWritesEqBValid := by rw [hAxiEq, hEnvEq]; exact hBus.2.2.1
      memTagRdExact := hMemTagRd'
      wbWaysHitsExact := hWbWaysHits'
      refillCoupling := hCohAndRefill.2 }

/-! ## 5. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.dcacheData_rdw_sets_collision_of_fullWord'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dcacheData_rdw_sets_collision_of_fullWord

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.dcacheBusInv_of_cleanEntry'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dcacheBusInv_of_cleanEntry

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.dcacheBusInv_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dcacheBusInv_preserve

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end

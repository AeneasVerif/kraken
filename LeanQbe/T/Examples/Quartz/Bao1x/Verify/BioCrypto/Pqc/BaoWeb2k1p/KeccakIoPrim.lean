/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakBioBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SampNttExec
import Kraken.OmniSemantics

/-!
# BIO I/O Stream Primitives, `KeccakLeakSafe` Bridges & Head/Flush Decode Tables (`KeccakIoPrim`)

Provides the complete shared execution foundation for the Core 0 & Core 1 Keccak drivers:
1. **`stepReloc_blt`**: relocatable 1-step `BLT` rule complementing `ReachableLift`.
2. **`keccakLeakSafe_of_auxCore` & `keccakLeakSafe_cmdHalt`**: lift `AuxCoreLeakOk` and
   `cmdHaltLeak` directly into `KeccakLeakSafe isC1`.
3. **`stepCoreCleanOp_cmv_eq_mv`**: proves RVC `c.mv rd, rs` (`.ADD rd .x0 rs`) has identical
   Layer-B semantics to `.ADDI rd rs (.int64 0)`, yielding 1-step `KeccakStreamExec` primitives
   for FIFO pop, FIFO push, cycle read (`t6`), FIFO-empty event wait (`t5`), and halt trap.
4. **Single-pass verified decode tables** for `c0HeadWords`, `c1HeadWords`, `c0FlushCycWords`, and
   `c1FlushCycWords` with `SubImageAt` theorems into `kcTextImg isC1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Relocatable `BLT` Rule & `KeccakLeakSafe` Bridges -/

private theorem pcOf32_add_int64_setWidth32' (a : BitVec 32) (imm : Int64) :
    ((pcOf32 a + imm).toBitVec.setWidth 32) = a + imm.toBitVec.setWidth 32 := by
  unfold pcOf32
  have hadd : (Int64.ofBitVec (a.zeroExtend 64) + imm).toBitVec =
      a.zeroExtend 64 + imm.toBitVec := rfl
  rw [hadd]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 : a.toNat < 2 ^ 64 := Nat.lt_trans a.isLt (by decide)
  rw [Nat.mod_eq_of_lt h1]
  have h2 : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h2, Nat.add_mod, Nat.mod_eq_of_lt a.isLt]

theorem stepReloc_blt {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64} {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (hdec : fetchAtOff subr off = some (sz, ⟨.BLT rs1 rs2 (.int64 imm)⟩))
    (htgtEven : (d.regs.get rs1).slt (d.regs.get rs2) = true →
      (subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont :
      let taken := (d.regs.get rs1).slt (d.regs.get rs2)
      let nextPc := if taken then subrBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
        else subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, pcOf32 nextPc⟩,
         tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halSub hfitSub hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All]
  rw [pcOf32_setWidth32]
  dsimp only at hcont
  cases ht : (d.regs.get rs1).slt (d.regs.get rs2)
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hcont ⊢
    exact hcont
  · simp only [ht, ↓reduceIte, pcOf32_add_int64_setWidth32', htgtEven ht,
      Kraken.Effects.All] at hcont ⊢
    exact hcont

private theorem getD_append_right_eq {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (h : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem getD_append_left_eq {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (h : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem kcTextWords_getD_aux (isC1 : Bool) (j : Nat) (hj : j < 90) :
    (kcTextWords isC1).getD ((kcAuxBase isC1).toNat / 4 + j) 0#32 =
      sharedAuxWords.getD j 0#32 := by
  cases isC1
  · unfold kcTextWords kcAuxBase c0TextWords
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    have h0 := c0HeadWords_len; have ha := sharedAuxWords_len
    rw [getD_append_right_eq (h := by
      simp [h0]), getD_append_left_eq (h := by simp [h0, ha]; omega)]
    rw [show (0x0208#32 : BitVec 32).toNat / 4 + j - c0HeadWords.length =
      j by rw [h0]; decide +revert]
  · unfold kcTextWords kcAuxBase c1TextWords
    simp only [↓reduceIte, List.append_assoc]
    have h1 := c1HeadWords_len; have ha := sharedAuxWords_len
    rw [getD_append_right_eq (h := by
      simp [h1]), getD_append_left_eq (h := by simp [h1, ha]; omega)]
    rw [show (0x017c#32 : BitVec 32).toNat / 4 + j - c1HeadWords.length = j by
      rw [h1]; simp only [BitVec.toNat_ofNat]; omega]

private theorem kcTextWords_getD_core (isC1 : Bool) (j : Nat) (_hj : j < 442) :
    (kcTextWords isC1).getD ((kcCoreBase isC1).toNat / 4 + j) 0#32 =
      sharedCoreWords.getD j 0#32 := by
  cases isC1
  · unfold kcTextWords kcCoreBase c0TextWords
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hl : (c0HeadWords ++ sharedAuxWords ++ c0FlushCycWords ++ sharedHaltWords ++
      [0#32]).length =
        252 := by
      simp [c0HeadWords_len, sharedAuxWords_len, c0FlushCycWords_len, sharedHaltWords_len]
    rw [getD_append_right_eq (h := by rw [hl]; simp only [BitVec.toNat_ofNat]; omega)]
    rw [show (0x03f0#32 : BitVec 32).toNat / 4 + j -
      (c0HeadWords ++ sharedAuxWords ++ c0FlushCycWords ++ sharedHaltWords ++ [0#32]).length = j by
      rw [hl]; simp only [BitVec.toNat_ofNat]; omega]
  · unfold kcTextWords kcCoreBase c1TextWords
    simp only [↓reduceIte]
    have hl : (c1HeadWords ++ sharedAuxWords ++ c1FlushCycWords ++ sharedHaltWords ++
      [0#32]).length =
        217 := by
      simp [c1HeadWords_len, sharedAuxWords_len, c1FlushCycWords_len, sharedHaltWords_len]
    rw [getD_append_right_eq (h := by rw [hl]; simp only [BitVec.toNat_ofNat]; omega)]
    rw [show (0x0364#32 : BitVec 32).toNat / 4 + j -
      (c1HeadWords ++ sharedAuxWords ++ c1FlushCycWords ++ sharedHaltWords ++ [0#32]).length = j by
      rw [hl]; simp only [BitVec.toNat_ofNat]; omega]

private theorem kcTextWords_getD_halt (isC1 : Bool) (j : Nat) (hj : j < 10) :
    (kcTextWords isC1).getD ((kcHaltBase isC1).toNat / 4 + j) 0#32 =
      sharedHaltWords.getD j 0#32 := by
  cases isC1
  · unfold kcTextWords kcHaltBase c0TextWords
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpre : (c0HeadWords ++ sharedAuxWords ++ c0FlushCycWords).length = 241 := by
      simp [c0HeadWords_len, sharedAuxWords_len, c0FlushCycWords_len]
    have hh := sharedHaltWords_len
    rw [List.append_assoc, List.append_assoc,
      getD_append_right_eq (h := by rw [hpre]; simp only [BitVec.toNat_ofNat]; omega),
      getD_append_left_eq (h := by rw [hpre, hh]; simp only [BitVec.toNat_ofNat]; omega)]
    rw [show (0x03c4#32 : BitVec 32).toNat / 4 + j -
      (c0HeadWords ++ sharedAuxWords ++ c0FlushCycWords).length = j by
      rw [hpre]; simp only [BitVec.toNat_ofNat]; omega]
  · unfold kcTextWords kcHaltBase c1TextWords
    simp only [↓reduceIte]
    have hpre : (c1HeadWords ++ sharedAuxWords ++ c1FlushCycWords).length = 206 := by
      simp [c1HeadWords_len, sharedAuxWords_len, c1FlushCycWords_len]
    have hh := sharedHaltWords_len
    rw [List.append_assoc, List.append_assoc,
      getD_append_right_eq (h := by rw [hpre]; simp only [BitVec.toNat_ofNat]; omega),
      getD_append_left_eq (h := by rw [hpre, hh]; simp only [BitVec.toNat_ofNat]; omega)]
    rw [show (0x0338#32 : BitVec 32).toNat / 4 + j -
      (c1HeadWords ++ sharedAuxWords ++ c1FlushCycWords).length = j by
      rw [hpre]; simp only [BitVec.toNat_ofNat]; omega]

theorem isKeccakPurePc_of_auxCore {isC1 : Bool} {pc : BitVec 32}
    (h : IsAuxCorePc (kcAuxBase isC1) pc) : IsKeccakPurePc isC1 pc := by
  rcases h with ⟨off, hlt, hev, rfl, hlo⟩ | ⟨off, hlt, hev, rfl, hlo⟩
  · have hnat : (kcAuxBase isC1 + BitVec.ofNat 32 off).toNat = (kcAuxBase isC1).toNat + off := by
      cases isC1 <;> simp only [kcAuxBase, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnat]; cases isC1 <;> simp only [kcAuxBase, kcTextBytes, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_ofNat] <;> omega
    · rw [hnat]; cases isC1 <;> simp only [kcAuxBase, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_ofNat] <;> omega
    · rw [hnat]; cases isC1 <;> unfold isKeccakIoPcNat kcAuxBase <;>
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Bool.or_eq_false_iff,
          beq_eq_false_iff_ne] <;> omega
    · intro hmod
      rw [hnat] at hmod ⊢
      have hdiv : ((kcAuxBase isC1).toNat + off) / 4 = (kcAuxBase isC1).toNat / 4 + off / 4 := by
        cases isC1 <;> simp only [kcAuxBase, Bool.false_eq_true, ↓reduceIte,
          BitVec.toNat_ofNat] <;> omega
      rw [hdiv, kcTextWords_getD_aux isC1 (off / 4) (by omega)]
      exact hlo (by
        cases isC1 <;> simp only [kcAuxBase, Bool.false_eq_true, ↓reduceIte,
          BitVec.toNat_ofNat] at hmod <;> omega)
  · have hcore : kcAuxBase isC1 + 0x1e8#32 = kcCoreBase isC1 := by cases isC1 <;> decide
    rw [hcore]
    have hnat : (kcCoreBase isC1 + BitVec.ofNat 32 off).toNat = (kcCoreBase isC1).toNat + off := by
      cases isC1 <;> simp only [kcCoreBase, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnat]; cases isC1 <;> simp only [kcCoreBase, kcTextBytes, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_ofNat] <;> omega
    · rw [hnat]; cases isC1 <;> simp only [kcCoreBase, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_ofNat] <;> omega
    · rw [hnat]; cases isC1 <;> unfold isKeccakIoPcNat kcCoreBase <;>
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Bool.or_eq_false_iff,
          beq_eq_false_iff_ne] <;> omega
    · intro hmod
      rw [hnat] at hmod ⊢
      have hdiv : ((kcCoreBase isC1).toNat + off) / 4 = (kcCoreBase isC1).toNat / 4 + off / 4 := by
        cases isC1 <;> simp only [kcCoreBase, Bool.false_eq_true, ↓reduceIte,
          BitVec.toNat_ofNat] <;> omega
      rw [hdiv, kcTextWords_getD_core isC1 (off / 4) (by omega)]
      exact hlo (by
        cases isC1 <;> simp only [kcCoreBase, Bool.false_eq_true, ↓reduceIte,
          BitVec.toNat_ofNat] at hmod <;> omega)

theorem keccakLeakSafe_of_auxCore {isC1 : Bool} {L : LeakTrace 32}
    (h : AuxCoreLeakOk (kcAuxBase isC1) L) : KeccakLeakSafe isC1 L :=
  ⟨fun pc sz hm => isKeccakPurePc_of_auxCore (h.1 pc sz hm), h.2⟩

theorem keccakLeakSafe_cons_fetch {isC1 : Bool} {pc : BitVec 32} {sz : Nat} {tl : LeakTrace 32}
    (hp : IsKeccakPurePc isC1 pc) (htl : KeccakLeakSafe isC1 tl) :
    KeccakLeakSafe isC1 (.fetch pc sz :: tl) :=
  ⟨fun pc' sz' hm => by
     rcases List.mem_cons.mp hm with h | h
     · injection h with hpc _; subst hpc; exact hp
     · exact htl.1 pc' sz' h,
   fun a mw hm => by
     rcases List.mem_cons.mp hm with h | h
     · cases h
     · exact htl.2 a mw h⟩

theorem keccakLeakSafe_cons_store {isC1 : Bool} {a : BitVec 32} {mw : MemWidth} {tl : LeakTrace 32}
    (hlo : 0x0c30 ≤ a.toNat) (hhi : a.toNat < 0x1000) (htl : KeccakLeakSafe isC1 tl) :
    KeccakLeakSafe isC1 (.store a mw :: tl) :=
  ⟨fun pc' sz' hm => by
     rcases List.mem_cons.mp hm with h | h
     · cases h
     · exact htl.1 pc' sz' h,
   fun a' mw' hm => by
     rcases List.mem_cons.mp hm with h | h
     · injection h with ha _; subst ha; exact ⟨hlo, hhi⟩
     · exact htl.2 a' mw' h⟩

theorem keccakLeakSafe_cons_other {isC1 : Bool} {e : LeakEvent 32} {tl : LeakTrace 32}
    (hf : ∀ pc sz, e ≠ .fetch pc sz) (hs : ∀ a mw, e ≠ .store a mw)
    (htl : KeccakLeakSafe isC1 tl) :
    KeccakLeakSafe isC1 (e :: tl) :=
  ⟨fun pc' sz' hm => by
     rcases List.mem_cons.mp hm with h | h
     · exact absurd h.symm (hf pc' sz')
     · exact htl.1 pc' sz' h,
   fun a' mw' hm => by
     rcases List.mem_cons.mp hm with h | h
     · exact absurd h.symm (hs a' mw')
     · exact htl.2 a' mw' h⟩

private theorem isKeccakPurePc_haltOff (isC1 : Bool) {off : Nat} (hlt : off < 40) (hev : off % 2 =
  0)
    (hlo : off % 4 = 2 →
      ((sharedHaltWords.getD (off / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2) :
    IsKeccakPurePc isC1 (kcHaltBase isC1 + BitVec.ofNat 32 off) := by
  have hnat : (kcHaltBase isC1 + BitVec.ofNat 32 off).toNat = (kcHaltBase isC1).toNat + off := by
    cases isC1 <;> simp only [kcHaltBase, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnat]; cases isC1 <;> simp only [kcHaltBase, kcTextBytes, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat] <;> omega
  · rw [hnat]; cases isC1 <;> simp only [kcHaltBase, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat] <;> omega
  · rw [hnat]; cases isC1 <;> unfold isKeccakIoPcNat kcHaltBase <;>
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] <;> omega
  · intro hmod
    rw [hnat] at hmod ⊢
    have hdiv : ((kcHaltBase isC1).toNat + off) / 4 = (kcHaltBase isC1).toNat / 4 + off / 4 := by
      cases isC1 <;> simp only [kcHaltBase, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_ofNat] <;> omega
    rw [hdiv, kcTextWords_getD_halt isC1 (off / 4) (by omega)]
    exact hlo (by
      cases isC1 <;> simp only [kcHaltBase, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_ofNat] at hmod <;> omega)

theorem keccakLeakSafe_cmdHalt (isC1 : Bool) :
    KeccakLeakSafe isC1 (cmdHaltLeak (kcHaltBase isC1)) := by
  unfold cmdHaltLeak mkFetchTrace
  simp only [List.map_cons, List.map_nil]
  refine keccakLeakSafe_append (keccakLeakSafe_append ?_ (keccakLeakSafe_flatten ?_)) ?_
  · exact keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by
      decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide))
        (keccakLeakSafe_nil isC1)
  · intro l hl
    rcases List.mem_map.mp hl with ⟨k, hk, rfl⟩
    have hklt : k < 8 := List.mem_range.mp hk
    exact keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by
      decide)) <|
      keccakLeakSafe_cons_store
        (by simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)
  · exact keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by
      decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide)) <|
      keccakLeakSafe_cons_fetch (isKeccakPurePc_haltOff isC1 (by decide) (by decide) (by decide))
        (keccakLeakSafe_nil isC1)

/-! ## 2. `c.mv` = `mv` Equivalence & Single-Step BIO I/O Stream Primitives -/

/-- RVC `c.mv rd, rs` (`.ADD rd .x0 rs`) has identical Layer-B `stepCoreCleanOp` semantics to
32-bit `mv rd, rs` (`.ADDI rd rs (.int64 0)`), for EVERY `rd, rs` (including FIFOs, `x30`,
  `x31`). -/
theorem stepCoreCleanOp_cmv_eq_mv (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs : Reg) (sz : Nat) :
    stepCoreCleanOp cid core shared env (.ADD rd .x0 rs) sz =
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz := by
  have hmask : archFifoRdMask (.ADD rd .x0 rs) = archFifoRdMask (.ADDI rd rs (.int64 0)) := by
    unfold archFifoRdMask opSrcRegs; dsimp only [fifoMaskOfReg]
    rw [BitVec.zero_or, BitVec.or_zero]
  have hevrd : archEventRd (.ADD rd .x0 rs) = archEventRd (.ADDI rd rs (.int64 0)) := by
    unfold archEventRd opSrcRegs; dsimp only
    rw [show (some Reg.x0 == some Reg.x30) = false by decide,
      show (none == some Reg.x30) = false by decide, Bool.false_or, Bool.or_false]
  have hrb : checkArchReadBlock core shared (.ADD rd .x0 rs) =
      checkArchReadBlock core shared (.ADDI rd rs (.int64 0)) := by
    unfold checkArchReadBlock; rw [hmask, hevrd]
  have heval : archEvalRegs cid core shared env (.ADD rd .x0 rs) =
      archEvalRegs cid core shared env (.ADDI rd rs (.int64 0)) := by
    unfold archEvalRegs opSrcRegs; dsimp only
    have hx0 : ¬ ((Reg.x0).toNat ≥ 16) := by decide
    simp [hx0]
  have hrd : opArchRd (.ADD rd .x0 rs) = opArchRd (.ADDI rd rs (.int64 0)) := rfl
  have hvol : archHasSideEffectOrVolatileRead (.ADD rd .x0 rs) =
      archHasSideEffectOrVolatileRead (.ADDI rd rs (.int64 0)) := by
    unfold archHasSideEffectOrVolatileRead opSrcRegs; dsimp only
    rw [hmask, show isVolatileOrSideEffectReg .x0 = false from rfl,
      show isLoadOp (.ADD rd .x0 rs) = false from rfl,
      show isLoadOp (.ADDI rd rs (.int64 0)) = false from rfl]
    simp only [Bool.or_false]
  have hdp : ∀ shM rfile pc32 rd?,
      execBioDatapathOp cid shM rfile pc32 (.ADD rd .x0 rs) sz rd? =
      execBioDatapathOp cid shM rfile pc32 (.ADDI rd rs (.int64 0)) sz rd? := by
    intro shM rfile pc32 rd?
    unfold execBioDatapathOp Operation.interp
    dsimp only [Config.rv32imc, Config.bits, Xlen.bits, ConstExpr.interp!]
    simp only [RegFile.get_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      BitVec.zero_add, BitVec.add_zero, isFenceOp, MachineData.setReg, evalBioEffects]
    rfl
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, hmask, heval, hrd, hdp, hvol]

private theorem bv32_and_not1_of_even {pc : BitVec 32} (hev : pc.toNat % 2 = 0) :
    pc &&& ~~~1#32 = pc := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
  cases j with
  | zero =>
    have h0 : pc.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]; simp [hev]
    simp only [show (1#32).getLsbD 0 = true by decide, Bool.not_true, Bool.and_false]
    exact h0.symm
  | succ j' =>
    have : (1#32).getLsbD (j' + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_succ]; simp
    simp [this]

private theorem bv32_and_not3_add2 (i : Nat) (hi : i < 1024) :
    (BitVec.ofNat 32 (4 * i) + 2#32) &&& ~~~3#32 = BitVec.ofNat 32 (4 * i) &&& ~~~3#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
  by_cases hj2 : j < 2
  · have h3 : (3#32).getLsbD j = true := by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> decide
    simp [h3]
  · have h3 : (3#32).getLsbD j = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hge4 : 4 ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ j); simpa using this
      have hdiv : 3 / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp only [BitVec.getLsbD, BitVec.toNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 32),
      Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 4 * i + 2 < 2 ^ 32),
      Nat.testBit, Nat.shiftRight_eq_div_pow]
    have h4p : 2 ^ j = 4 * 2 ^ (j - 2) := by
      have hje : j = 2 + (j - 2) := by omega
      calc 2 ^ j = 2 ^ (2 + (j - 2)) := by rw [← hje]
        _ = 4 * 2 ^ (j - 2) := by rw [Nat.pow_add]
    rw [h4p]
    have hdiv : (4 * i + 2) / (4 * 2 ^ (j - 2)) = (4 * i) / (4 * 2 ^ (j - 2)) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show (4 * i + 2) / 4 = i by omega, show (4 * i) / 4 = i by omega]
    rw [hdiv]

theorem bioDecode_at_kcPc {isC1 : Bool} {sh : BioSharedState} {pc : BitVec 32}
    {d? : Option DecodedBioInstr} (him : KeccakImemLoaded isC1 sh.imems)
    (hlt : pc.toNat < kcTextBytes isC1) (hev : pc.toNat % 2 = 0)
    (h16 : pc.toNat % 4 = 2 →
      (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16).extractLsb' 0 2 ≠ 3#2)
    (hdec :
      let w := (kcTextWords isC1).getD (pc.toNat / 4) 0#32
      let lo := if pc.toNat % 4 == 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16
      let full := if pc.toNat % 4 == 0 then w else 0#16 ++ lo
      bioDecode lo full = d?) :
    bioDecode (bioFetchHalf (kcCid isC1) sh (pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (pc &&& ~~~1#32)) = d? := by
  have hi : pc.toNat / 4 < kcTextWordCount isC1 := by
    cases isC1 <;> dsimp [kcTextBytes, kcTextWordCount] at hlt ⊢ <;> omega
  rw [bv32_and_not1_of_even hev]
  have ⟨hw, hfh, hfw⟩ := fetchAtK_aligned him hi
  by_cases hmod4 : pc.toNat % 4 = 0
  · have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]; omega
    rw [hpcEq, hfh, hfw]
    simpa only [hmod4, beq_self_eq_true, ↓reduceIte] using hdec
  · have hmod2 : pc.toNat % 4 = 2 := by omega
    have hlt32 : pc.toNat < 4096 := by cases isC1 <;> dsimp [kcTextBytes] at hlt <;> omega
    have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hw2 : bioReadWord32 (kcCid isC1) sh (BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32) =
        (kcTextWords isC1).getD (pc.toNat / 4) 0#32 := by
      rw [← hw]; unfold bioReadWord32 routeAddr
      rw [bv32_and_not3_add2 (pc.toNat / 4) (by omega)]
    have hb2 : (BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32).getLsbD 1 = true := by
      simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 * (pc.toNat / 4) < 2 ^ 32),
        Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * (pc.toNat / 4) + 2 < 2 ^ 32),
        Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [Nat.and_comm, Nat.and_one_is_mod, show (4 * (pc.toNat / 4) + 2) / 2 % 2 = 1 by omega]
      rfl
    have hfh2 : bioFetchHalf (kcCid isC1) sh pc =
        ((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16 := by
      rw [show bioFetchHalf (kcCid isC1) sh pc =
        bioFetchHalf (kcCid isC1) sh (BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32) from
        congrArg _ hpcEq]
      unfold bioFetchHalf bioReadHalf; rw [hw2, hb2]; rfl
    have hne3 :
      ((((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16).extractLsb' 0 2 ==
        3#2) = false := beq_eq_false_iff_ne.mpr (h16 hmod2)
    have hmodF : (pc.toNat % 4 == 0) = false := beq_eq_false_iff_ne.mpr hmod4
    simp only [hmodF, Bool.false_eq_true, ↓reduceIte] at hdec
    rw [hfh2]; unfold bioDecode at hdec ⊢
    simp only [hne3, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
    exact hdec

private theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  rcases v with ⟨a0, a1, a2, a3⟩
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem reg_not_gpio_of_lt16 {r : Reg} (h : r.toNat < 16) :
    r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 := by
  cases r <;> first | (exfalso; revert h; decide) | decide

private theorem opArchRd_add_eq (rd rs1 rs2 : Reg) (hrd0 : rd ≠ .x0) :
    opArchRd (.ADD rd rs1 rs2) = some rd := by
  cases rd <;> first | exact absurd rfl hrd0 | rfl

private theorem opArchRd_addi_eq (rd rs1 : Reg) (imm : ConstExpr) (hrd0 : rd ≠ .x0) :
    opArchRd (.ADDI rd rs1 imm) = some rd := by
  cases rd <;> first | exact absurd rfl hrd0 | rfl

private theorem bioFifo_push_pop_empty (f : BioFifo) (w : BitVec 32) (he : f.entries = []) :
    (f.push w).entries = [w] ∧ ((f.push w).pop.2).entries = [] := by
  cases f with
  | mk es lr =>
    dsimp only at he; subst he
    have hwr : ({ entries := [], lastRead := lr } : BioFifo).writable = true := by
      simp [BioFifo.writable, bioFifoDepth]
    simp [BioFifo.push, BioFifo.pop, hwr]

private theorem bioCoreGpioIrrel_of_keccak_op {isC1 : Bool} {c : BioCoreState}
    {sh : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf (kcCid isC1) sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hs1 : (opSrcRegs d.instr.op).1 ≠ some .x21)
    (hs2 : (opSrcRegs d.instr.op).2 ≠ some .x21)
    (hrd : match opArchRd d.instr.op with
      | some rd => rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25
      | none => True) :
    BioCoreGpioIrrel (kcCid isC1) c sh :=
  keccak_bioCoreGpioIrrel_of_clean hnt hnp hdec hwf hs1 hs2 hrd

/-- 1-step `KeccakStreamExec` **FIFO pop** (handles both `c.mv rd, x16/x17` and `addi rd, x16/x17,
  0`)
when `kcFifo isC1` is empty: host pushes `w`, core pops `w` into `rd`, FIFO returns to `[]`. -/
theorem keccakStream_hostPush_pop {isC1 : Bool} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {pc : BitVec 32} (w : BitVec 32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = pc)
    (him : KeccakImemLoaded isC1 sh.imems)
    (hempty : (sh.fifos.get (kcFifo isC1)).entries = [])
    (hdec : bioDecode (bioFetchHalf (kcCid isC1) sh (pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 (kcFifoReg isC1) ∨
      d.instr.op = .ADDI rd (kcFifoReg isC1) (.int64 0))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let c1 := { c with pc := nextPc, regs := c.regs.set rd w }
    let f1 := ((sh.fifos.get (kcFifo isC1)).push w).pop.2
    let sh1 := { sh with fifos := sh.fifos.set (kcFifo isC1) f1 }
    KeccakStreamExec isC1 c sh c1 sh1 [w] [] [.fifoPop (kcFifo isC1) w] [pc] ∧
    c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = nextPc ∧
    (sh1.fifos.get (kcFifo isC1)).entries = [] ∧
    KeccakImemLoaded isC1 sh1.imems ∧
    (∀ k, readBioWords (kcCid isC1) sh1 kStkBase k = readBioWords (kcCid isC1) sh kStkBase k) ∧
    sh1.eventBits = sh.eventBits ∧ sh1.fifoEvents = sh.fifoEvents := by
  let fid := kcFifo isC1
  let shP := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w) }
  have hlt8 : (sh.fifos.get fid).entries.length < 8 := by rw [hempty]; decide
  have hpush : KeccakStreamExec isC1 c sh c shP [w] [] [] [] :=
    KeccakStreamExec.hostPush hlt8
  have ⟨hentP, hempty1⟩ := bioFifo_push_pop_empty (sh.fifos.get fid) w hempty
  have hentP' : (shP.fifos.get fid).entries = [w] := by
    simp only [shP, Vec4.get_set_same, hentP]
  have hrP : (shP.fifos.get fid).readable = true := by simp [BioFifo.readable, hentP']
  have hvP : (shP.fifos.get fid).pop.1 = w := by
    cases hf : shP.fifos.get fid with
    | mk es lr => simp only [hf] at hentP'; simp [BioFifo.pop, hentP']
  have hdecP : bioDecode (bioFetchHalf (kcCid isC1) shP (c.pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) shP (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc]; exact hdec
  have hfr : kcFifoReg isC1 = fifoReg fid := by cases isC1 <;> rfl
  have hstep : ∀ e : BioCoreEnv,
      stepCore (kcCid isC1) c shP e =
        ({ c with pc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd w },
         { shP with fifos := shP.fifos.set fid (shP.fifos.get fid).pop.2 }, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed (kcCid isC1) c shP e hnt hnp hdecP hwf]
    have hcl : stepCoreCleanOp (kcCid isC1) c shP e d.instr.op d.size =
        stepCoreCleanOp (kcCid isC1) c shP e (.ADDI rd (fifoReg fid) (.int64 0)) d.size := by
      rcases hop with h | h
      · rw [h, hfr]; exact stepCoreCleanOp_cmv_eq_mv ..
      · rw [h, hfr]
    rw [hcl]
    have hok := stepCoreCleanOp_mv_popFifo_ok (kcCid isC1) c shP e fid rd d.size hrd0 hrd16 hrP
    dsimp only at hok; rw [hpc, hvP] at hok; exact hok
  have hnog : BioCoreGpioIrrel (kcCid isC1) c shP := by
    refine bioCoreGpioIrrel_of_keccak_op hnt hnp hdecP hwf ?_ ?_ ?_
    · rcases hop with h | h <;> rw [h] <;> cases isC1 <;> simp [opSrcRegs, kcFifoReg]
    · rcases hop with h | h <;> rw [h] <;> cases isC1 <;> simp [opSrcRegs, kcFifoReg]
    · rcases hop with h | h
      · rw [h, opArchRd_add_eq _ _ _ hrd0]; exact reg_not_gpio_of_lt16 hrd16
      · rw [h, opArchRd_addi_eq _ _ _ hrd0]; exact reg_not_gpio_of_lt16 hrd16
  have hburst : KeccakStreamExec isC1 c shP
      { c with pc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
               regs := c.regs.set rd w }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w).pop.2 }
      [] [] [.fifoPop fid w] [pc] := by
    refine KeccakStreamExec.coreBurst (fun clks hcl => ?_) (fun op hm => by
      cases List.mem_singleton.mp hm; rfl)
    cases clks with
    | nil => cases hcl
    | cons clk rest =>
      cases rest with
      | cons _ _ => cases hcl
      | nil =>
        have hshEq : { shP with fifos := shP.fifos.set fid (shP.fifos.get fid).pop.2 } =
            { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w).pop.2 } := by
          simp only [shP, Vec4.get_set_same, vec4_set_set_same]
        have h1 := CoreIoExec.single (cid := kcCid isC1) (c₀ := c) (sh₀ := shP) (clk := clk)
          (c₁ := { c with pc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                          regs := c.regs.set rd w })
          (sh₁ := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w).pop.2 })
          (ops := [.fifoPop fid w])
          (by rw [hstep, hshEq]; exact ⟨rfl, rfl⟩) hnt
          (noQuantumAccess_of_stepCore_nonQuantum _ _ _ clk
            (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
          hnog (by rw [← hshEq]; exact sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
        simpa only [hpc] using h1
  have htr := hpush.trans hburst
  simp only [List.append_nil, List.nil_append] at htr
  exact ⟨htr, hnt, hnp, rfl, by dsimp only [fid] at hempty1; simp only [Vec4.get_set_same, hempty1],
    him, fun _ => rfl, rfl, rfl⟩

/-- 1-step `KeccakStreamExec` **FIFO push + host drain** (`c.mv x16/x17, rs`) when `kcFifo isC1`
is empty: core pushes `v = c.regs.get rs`, host immediately drains `v`, FIFO returns to `[]`. -/
theorem keccakStream_push_hostDrain {isC1 : Bool} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} {pc : BitVec 32}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = pc)
    (him : KeccakImemLoaded isC1 sh.imems)
    (hempty : (sh.fifos.get (kcFifo isC1)).entries = [])
    (hdec : bioDecode (bioFetchHalf (kcCid isC1) sh (pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (kcFifoReg isC1) .x0 rs)
    (hrs : rs.toNat < 16) :
    let nextPc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs
    let c1 := { c with pc := nextPc }
    let f1 := ((sh.fifos.get (kcFifo isC1)).push v).pop.2
    let sh1 := { sh with fifos := sh.fifos.set (kcFifo isC1) f1 }
    KeccakStreamExec isC1 c sh c1 sh1 [] [v] [.fifoPush (kcFifo isC1) v] [pc] ∧
    c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = nextPc ∧ c1.regs = c.regs ∧
    (sh1.fifos.get (kcFifo isC1)).entries = [] ∧
    KeccakImemLoaded isC1 sh1.imems ∧
    (∀ k, readBioWords (kcCid isC1) sh1 kStkBase k = readBioWords (kcCid isC1) sh kStkBase k) ∧
    sh1.eventBits = sh.eventBits ∧ sh1.fifoEvents = sh.fifoEvents := by
  let fid := kcFifo isC1
  let v := c.regs.get rs
  let nextPc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
  let c1 := { c with pc := nextPc }
  let shP := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
  have hwr : (sh.fifos.get fid).writable = true := by
    dsimp only [fid]; simp [BioFifo.writable, hempty, bioFifoDepth]
  have ⟨hentP0, hempty1⟩ := bioFifo_push_pop_empty (sh.fifos.get fid) v hempty
  have hfr : kcFifoReg isC1 = fifoReg fid := by cases isC1 <;> rfl
  have hdec' : bioDecode (bioFetchHalf (kcCid isC1) sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (c.pc &&& ~~~1#32)) = some d := by rw [hpc]; exact hdec
  have hstep : ∀ e : BioCoreEnv, stepCore (kcCid isC1) c sh e = (c1, shP, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed (kcCid isC1) c sh e hnt hnp hdec' hwf, hop, hfr,
      stepCoreCleanOp_cmv_eq_mv]
    have hok := stepCoreCleanOp_mv_pushFifo_ok (kcCid isC1) c sh e fid rs d.size hrs hwr
    dsimp only at hok; rw [hpc] at hok; exact hok
  have hnog : BioCoreGpioIrrel (kcCid isC1) c sh := by
    refine bioCoreGpioIrrel_of_keccak_op hnt hnp hdec' hwf ?_ ?_ ?_
    · rw [hop]; simp [opSrcRegs]
    · rw [hop]; unfold opSrcRegs; dsimp only; intro h
      exact (reg_not_gpio_of_lt16 hrs).1 (Option.some.inj h)
    · rw [hop]; cases isC1 <;>
        (rw [opArchRd_add_eq _ _ _ (by decide)]; decide)
  have hburst : KeccakStreamExec isC1 c sh c1 shP [] [] [.fifoPush fid v] [pc] := by
    refine KeccakStreamExec.coreBurst (fun clks hcl => ?_) (fun op hm => by
      cases List.mem_singleton.mp hm; rfl)
    cases clks with
    | nil => cases hcl
    | cons clk rest =>
      cases rest with
      | cons _ _ => cases hcl
      | nil =>
        have h1 := CoreIoExec.single (cid := kcCid isC1) (c₀ := c) (sh₀ := sh) (clk := clk)
          (c₁ := c1) (sh₁ := shP) (ops := [.fifoPush fid v])
          (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
          (noQuantumAccess_of_stepCore_nonQuantum _ _ _ clk
            (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
          hnog (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
        simpa only [hpc] using h1
  have hentP : (shP.fifos.get fid).entries = [v] := by
    simp only [shP, Vec4.get_set_same, hentP0]
  have hdrain : KeccakStreamExec isC1 c1 shP c1
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v).pop.2 } [] [v] [] [] := by
    have h := KeccakStreamExec.hostDrain (isC1 := isC1) (c := c1) (sh := shP) (w := v)
      (tl := []) hentP
    have hshD : ({ shP with
        fifos := shP.fifos.set (kcFifo isC1) (shP.fifos.get (kcFifo isC1)).pop.2 } :
          BioSharedState) =
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v).pop.2 } := by
      dsimp only [shP, fid]; simp only [Vec4.get_set_same, vec4_set_set_same]
    rwa [hshD] at h
  have htr := hburst.trans hdrain
  simp only [List.append_nil, List.nil_append] at htr
  exact ⟨htr, hnt, hnp, rfl, rfl,
    by dsimp only [fid, v] at hempty1; simp only [Vec4.get_set_same, hempty1],
    him, fun _ => rfl, rfl, rfl⟩

/-- 1-step `KeccakStreamExec` **cycle counter read** (`c.mv rd, t6` / `.ADD rd .x0 .x31`) at
arbitrary caller-chosen clock sample `clk : BitVec 30`. -/
theorem keccakStream_clkRead {isC1 : Bool} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {pc : BitVec 32} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = pc)
    (hdec : bioDecode (bioFetchHalf (kcCid isC1) sh (pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let clkVal := kcCidBits isC1 ++ clk
    let c1 := { c with pc := nextPc, regs := c.regs.set rd clkVal }
    KeccakStreamExec isC1 c sh c1 sh [] [] [.clkRead clkVal] [pc] ∧
    c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = nextPc := by
  have hdec' : bioDecode (bioFetchHalf (kcCid isC1) sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (c.pc &&& ~~~1#32)) = some d := by rw [hpc]; exact hdec
  have hcidEq : BitVec.ofNat 2 (kcCid isC1).val = kcCidBits isC1 := by cases isC1 <;> rfl
  have hstep : stepCore (kcCid isC1) c sh { quantum := false, clkCount := clk } =
      ({ c with pc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set rd (kcCidBits isC1 ++ clk) }, sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed (kcCid isC1) c sh _ hnt hnp hdec' hwf, hop,
      stepCoreCleanOp_cmv_eq_mv]
    have hok := stepCoreCleanOp_readClkId (kcCid isC1) c sh
      { quantum := false, clkCount := clk } rd d.size hrd0 hrd16
    dsimp only at hok; rw [hpc, hcidEq] at hok; exact hok
  have hnog : BioCoreGpioIrrel (kcCid isC1) c sh := by
    refine bioCoreGpioIrrel_of_keccak_op hnt hnp hdec' hwf
      (by rw [hop]; simp [opSrcRegs])
      (by rw [hop]; simp [opSrcRegs]) ?_
    rw [hop, opArchRd_add_eq _ _ _ hrd0]
    exact reg_not_gpio_of_lt16 hrd16
  have hio : CoreIoExec (kcCid isC1) c sh [clk]
      { c with pc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
               regs := c.regs.set rd (kcCidBits isC1 ++ clk) } sh
      [.clkRead (kcCidBits isC1 ++ clk)] [pc] := by
    have h1 := CoreIoExec.single (cid := kcCid isC1) (c₀ := c) (sh₀ := sh) (clk := clk)
      (c₁ := { c with pc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                      regs := c.regs.set rd (kcCidBits isC1 ++ clk) })
      (sh₁ := sh) (ops := [.clkRead (kcCidBits isC1 ++ clk)])
      (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
      (noQuantumAccess_of_stepCore_nonQuantum _ _ _ clk
        (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
      hnog (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
    simpa only [hpc] using h1
  exact ⟨KeccakStreamExec.coreClkStep hio (fun op hm => by cases List.mem_singleton.mp hm; trivial),
    hnt, hnp, rfl⟩

/-- 1-step `KeccakStreamExec` **FIFO-empty event wait** (`c.mv a4, t5` / `.ADD .a4 .x0 .x30`) when
`c.eventMask = kcEvMask isC1`, `KeccakFifoEmptyEvCfg isC1 sh.fifoEvents`, and `kcFifo isC1` is
empty: fires immediately without stalling! -/
theorem keccakStream_evWait {isC1 : Bool} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {pc : BitVec 32}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = pc)
    (hevm : c.eventMask = kcEvMask isC1)
    (hcfg : KeccakFifoEmptyEvCfg isC1 sh.fifoEvents)
    (hempty : (sh.fifos.get (kcFifo isC1)).entries = [])
    (hdec : bioDecode (bioFetchHalf (kcCid isC1) sh (pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hop : d.instr.op = .ADD .a4 .x0 .x30) :
    let nextPc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let c1 := { c with pc := nextPc, regs := c.regs.set .a4 sh.aggregatedEvents }
    KeccakStreamExec isC1 c sh c1 sh [] [] [.evWait c.eventMask sh.aggregatedEvents] [pc] ∧
    c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = nextPc := by
  have hdec' : bioDecode (bioFetchHalf (kcCid isC1) sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (c.pc &&& ~~~1#32)) = some d := by rw [hpc]; exact hdec
  have hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32 :=
    Or.inr (by rw [hevm]; exact keccakFifoEmpty_enables_ev hcfg hempty)
  have hstep : ∀ e : BioCoreEnv,
      stepCore (kcCid isC1) c sh e =
        ({ c with pc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set .a4 sh.aggregatedEvents }, sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed (kcCid isC1) c sh e hnt hnp hdec' hwf, hop,
      stepCoreCleanOp_cmv_eq_mv]
    have hok := stepCoreCleanOp_eventWait_ok (kcCid isC1) c sh e .a4 d.size (by decide) (by decide)
      hready
    dsimp only at hok; rw [hpc] at hok; exact hok
  have hnog : BioCoreGpioIrrel (kcCid isC1) c sh :=
    bioCoreGpioIrrel_of_keccak_op hnt hnp hdec' hwf
      (by rw [hop]; simp [opSrcRegs])
      (by rw [hop]; simp [opSrcRegs])
      (by rw [hop, opArchRd_add_eq _ _ _ (by decide)]; exact reg_not_gpio_of_lt16 (by decide))
  refine ⟨KeccakStreamExec.coreBurst (fun clks hcl => ?_) (fun op hm => by
      cases List.mem_singleton.mp hm; trivial), hnt, hnp, rfl⟩
  cases clks with
  | nil => cases hcl
  | cons clk rest =>
    cases rest with
    | cons _ _ => cases hcl
    | nil =>
      have h1 := CoreIoExec.single (cid := kcCid isC1) (c₀ := c) (sh₀ := sh) (clk := clk)
        (c₁ := { c with pc := ((pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                        regs := c.regs.set .a4 sh.aggregatedEvents })
        (sh₁ := sh) (ops := [.evWait c.eventMask sh.aggregatedEvents])
        (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
        (noQuantumAccess_of_stepCore_nonQuantum _ _ _ clk
          (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
        hnog (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
      simpa only [hpc] using h1

/-- 1-step `KeccakStreamExec` **halt trap** on `.word 0` at `kcHaltTrapPc isC1`. -/
theorem keccakStream_haltTrap {isC1 : Bool} {c : BioCoreState} {sh : BioSharedState}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = kcHaltTrapPc isC1)
    (him : KeccakImemLoaded isC1 sh.imems) :
    KeccakStreamExec isC1 c sh { c with trapped := true } sh [] [] [.halt] [kcHaltTrapPc isC1] := by
  have hdecNone : bioDecode (bioFetchHalf (kcCid isC1) sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (c.pc &&& ~~~1#32)) = none := by
    rw [hpc]
    refine bioDecode_at_kcPc him (by cases isC1 <;> decide) (by cases isC1 <;> decide)
      (by cases isC1 <;> decide) ?_
    cases isC1 <;> decide +kernel
  refine KeccakStreamExec.coreBurst (fun clks hcl => ?_) (fun op hm => by
      cases List.mem_singleton.mp hm; trivial)
  cases clks with
  | nil => cases hcl
  | cons clk rest =>
    cases rest with
    | cons _ _ => cases hcl
    | nil =>
      have h := coreIoExec_halt_trap (cid := kcCid isC1) clk hnt hnp hdecNone
      have hpc' : { c with trapped := true } = { c with pc := c.pc, trapped := true } := rfl
      simpa only [hpc] using h

/-- Lift any `keccakCt_to_coreIoExec`-eligible compute segment directly into `KeccakStreamExec`. -/
theorem keccakStream_of_ct {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk stk' : List (BitVec 32)} {regs' : RegFile 32} {pc₀ pc₁ : BitVec 32} {Δ : LeakTrace 32}
    (hlen : stk.length = 244) (hlen' : stk'.length = 244)
    (hpc₀Even : pc₀.toNat % 2 = 0)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = pc₀)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk)
    (hev : ∀ (dm : Mem 32) (R : Mem 32 → Prop),
      (dm =⋆ Eq (words32Mem kStkBase stk) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32)
        (fun st => ∃ dm',
          st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 pc₁⟩ ∧
          st.leak = Δ ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
        ⟨⟨{ regs := core₀.toScratchRegFile, dmem := dm, csrs := {} },
          pcOf32 pc₀⟩, []⟩)
    (hsafe : KeccakLeakSafe isC1 Δ) :
    ∃ core₁ sh₁,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] (fetchPcsOfLeak Δ) ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = pc₁ ∧
      (∀ r : Reg, r.toNat < 16 → core₁.regs.get r = regs'.get r) ∧
      core₁.gpioMask = regs'.get .x26 ∧ core₁.eventMask = regs'.get .x27 ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  obtain ⟨core₁, sh₁, hEx, hrest⟩ :=
    keccakCt_to_coreIoExec hlen hlen' hpc₀Even hnt hnp hpc him₀ hstk hev hsafe
  exact ⟨core₁, sh₁, KeccakStreamExec.coreBurst hEx (keccakSafeOps_nil isC1), hrest⟩

/-- Lift any predicate-postcondition `CTByteSem` proof directly into `KeccakStreamExec`. -/
theorem keccakStream_of_ct_pred {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {pc₀ pc₁ : BitVec 32}
    {Post : RegFile 32 → List (BitVec 32) → Prop}
    (hlen : stk.length = 244) (hpc₀Even : pc₀.toNat % 2 = 0)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = pc₀)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk)
    (hev : ∀ (dm : Mem 32) (R : Mem 32 → Prop),
      (dm =⋆ Eq (words32Mem kStkBase stk) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32)
        (fun st => ∃ regs' stk' dm' Δ,
          st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 pc₁⟩ ∧
          st.leak = Δ ∧ KeccakLeakSafe isC1 Δ ∧ stk'.length = 244 ∧ Post regs' stk' ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
        ⟨⟨{ regs := core₀.toScratchRegFile, dmem := dm, csrs := {} },
          pcOf32 pc₀⟩, []⟩) :
    ∃ core₁ sh₁ regs' stk' pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = pc₁ ∧
      (∀ r : Reg, r.toNat < 16 → core₁.regs.get r = regs'.get r) ∧
      core₁.gpioMask = regs'.get .x26 ∧ core₁.eventMask = regs'.get .x27 ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      stk'.length = 244 ∧ Post regs' stk' ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  obtain ⟨core₁, sh₁, regs', stk', pcs, hEx, hrest⟩ :=
    keccakCt_to_coreIoExec_pred hlen hpc₀Even hnt hnp hpc him₀ hstk hev
  exact ⟨core₁, sh₁, regs', stk', pcs, KeccakStreamExec.coreBurst hEx (keccakSafeOps_nil isC1),
    hrest⟩

/-! ## 3. Head & Flush Sub-Images and Verified Single-Pass Decode Tables -/

def c0HeadImg : ByteArray := wordsToByteArray c0HeadWords
def c1HeadImg : ByteArray := wordsToByteArray c1HeadWords
def c0FlushImg : ByteArray := wordsToByteArray c0FlushCycWords
def c1FlushImg : ByteArray := wordsToByteArray c1FlushCycWords

theorem c0HeadImg_size : c0HeadImg.size = 520 := by
  unfold c0HeadImg; rw [wordsToByteArray_size, c0HeadWords_len]
theorem c1HeadImg_size : c1HeadImg.size = 380 := by
  unfold c1HeadImg; rw [wordsToByteArray_size, c1HeadWords_len]
theorem c0FlushImg_size : c0FlushImg.size = 84 := by
  unfold c0FlushImg; rw [wordsToByteArray_size, c0FlushCycWords_len]
theorem c1FlushImg_size : c1FlushImg.size = 84 := by
  unfold c1FlushImg; rw [wordsToByteArray_size, c1FlushCycWords_len]

theorem c0_subImage_head : SubImageAt c0TextImg c0HeadImg 0#32 0#32 := by
  have h := subImageAt_words_slice [] c0HeadWords
    (sharedAuxWords ++ c0FlushCycWords ++ sharedHaltWords ++ [0#32] ++ sharedCoreWords)
    (by
      simp [c0HeadWords_len, sharedAuxWords_len, c0FlushCycWords_len, sharedHaltWords_len,
        sharedCoreWords_len])
  simpa only [c0TextImg, c0HeadImg, c0TextWords, List.nil_append, List.append_assoc,
    List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

theorem c1_subImage_head : SubImageAt c1TextImg c1HeadImg 0#32 0#32 := by
  have h := subImageAt_words_slice [] c1HeadWords
    (sharedAuxWords ++ c1FlushCycWords ++ sharedHaltWords ++ [0#32] ++ sharedCoreWords)
    (by
      simp [c1HeadWords_len, sharedAuxWords_len, c1FlushCycWords_len, sharedHaltWords_len,
        sharedCoreWords_len])
  simpa only [c1TextImg, c1HeadImg, c1TextWords, List.nil_append, List.append_assoc,
    List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

theorem c0_subImage_flush : SubImageAt c0TextImg c0FlushImg 0#32 0x0370#32 := by
  have h := subImageAt_words_slice (c0HeadWords ++ sharedAuxWords) c0FlushCycWords
    (sharedHaltWords ++ [0#32] ++ sharedCoreWords)
    (by
      simp [c0HeadWords_len, sharedAuxWords_len, c0FlushCycWords_len, sharedHaltWords_len,
        sharedCoreWords_len])
  have haddr : BitVec.ofNat 32 (4 * (c0HeadWords ++ sharedAuxWords).length) = 0x0370#32 := by
    simp [c0HeadWords_len, sharedAuxWords_len]
  rw [haddr] at h
  simpa only [c0TextImg, c0FlushImg, c0TextWords, List.append_assoc] using h

theorem c1_subImage_flush : SubImageAt c1TextImg c1FlushImg 0#32 0x02e4#32 := by
  have h := subImageAt_words_slice (c1HeadWords ++ sharedAuxWords) c1FlushCycWords
    (sharedHaltWords ++ [0#32] ++ sharedCoreWords)
    (by
      simp [c1HeadWords_len, sharedAuxWords_len, c1FlushCycWords_len, sharedHaltWords_len,
        sharedCoreWords_len])
  have haddr : BitVec.ofNat 32 (4 * (c1HeadWords ++ sharedAuxWords).length) = 0x02e4#32 := by
    simp [c1HeadWords_len, sharedAuxWords_len]
  rw [haddr] at h
  simpa only [c1TextImg, c1FlushImg, c1TextWords, List.append_assoc] using h

noncomputable def c0HeadTable : List (Nat × Nat × Instr) := [
  (0x00, 4, ⟨.LUI .sp (.int64 1)⟩), (0x02, 4, ⟨.ADDI .sp .sp (.int64 (-976))⟩),
  (0x04, 2, ⟨.SW .x0 ⟨.sp, (.int64 28)⟩⟩), (0x05, 2, ⟨.SW .x0 ⟨.sp, (.int64 24)⟩⟩),
  (0x06, 2, ⟨.ADD .a0 .x0 .x16⟩), (0x07, 2, ⟨.ADDI .a2 .x0 (.int64 6)⟩),
  (0x08, 4, ⟨.ANDI .a1 .a0 (.int64 7)⟩), (0x0a, 4, ⟨.BGEU .a1 .a2 (.int64 944)⟩),
  (0x0c, 4, ⟨.SLLI .a2 .a0 15⟩), (0x0e, 2, ⟨.SRLI .a2 .a2 18⟩),
  (0x0f, 2, ⟨.ADDI .a4 .x0 (.int64 5)⟩), (0x10, 4, ⟨.SRLI .a3 .a0 17⟩),
  (0x12, 4, ⟨.BEQ .a1 .a4 (.int64 908)⟩), (0x14, 4, ⟨.SW .a1 ⟨.sp, (.int64 8)⟩⟩),
  (0x16, 2, ⟨.ADD .s1 .x0 .a2⟩), (0x17, 2, ⟨.SW .a3 ⟨.sp, (.int64 16)⟩⟩),
  (0x18, 2, ⟨.ADDI .a4 .x0 (.int64 17)⟩), (0x19, 2, ⟨.ADDI .a5 .x0 (.int64 1)⟩),
  (0x1a, 4, ⟨.BNE .a1 .a5 (.int64 8)⟩), (0x1c, 2, ⟨.ADDI .a4 .x0 (.int64 9)⟩),
  (0x1d, 2, ⟨.JAL .x0 (.int64 14)⟩), (0x1e, 4, ⟨.ADDI .a5 .x0 (.int64 3)⟩),
  (0x20, 4, ⟨.BNE .a1 .a5 (.int64 8)⟩), (0x22, 4, ⟨.ADDI .a4 .x0 (.int64 21)⟩),
  (0x24, 2, ⟨.SW .a4 ⟨.sp, (.int64 4)⟩⟩), (0x25, 2, ⟨.ADD .a0 .x0 .x31⟩),
  (0x26, 2, ⟨.SW .a0 ⟨.sp, (.int64 0)⟩⟩), (0x27, 2, ⟨.ADDI .a5 .x0 (.int64 4)⟩),
  (0x28, 4, ⟨.BNE .a1 .a5 (.int64 12)⟩), (0x2a, 4, ⟨.ADDI .a1 .x0 (.int64 32)⟩),
  (0x2c, 4, ⟨.JAL .ra (.int64 412)⟩), (0x2e, 4, ⟨.JAL .ra (.int64 648)⟩),
  (0x30, 2, ⟨.LW .a1 ⟨.sp, (.int64 8)⟩⟩), (0x31, 2, ⟨.ADDI .a5 .x0 (.int64 2)⟩),
  (0x32, 4, ⟨.BNE .a1 .a5 (.int64 80)⟩), (0x34, 4, ⟨.SRLI .a5 .s1 13⟩),
  (0x36, 4, ⟨.BEQ .a5 .x0 (.int64 72)⟩), (0x38, 4, ⟨.JAL .ra (.int64 896)⟩),
  (0x3a, 4, ⟨.ADDI .tp .sp (.int64 32)⟩), (0x3c, 4, ⟨.ADDI .t1 .sp (.int64 940)⟩),
  (0x3e, 4, ⟨.ADDI .t2 .sp (.int64 972)⟩), (0x40, 4, ⟨.LW .a0 ⟨.t1, (.int64 0)⟩⟩),
  (0x42, 4, ⟨.LW .a1 ⟨.t1, (.int64 4)⟩⟩), (0x44, 4, ⟨.JAL .ra (.int64 1068)⟩),
  (0x46, 2, ⟨.ADDI .tp .tp (.int64 4)⟩), (0x47, 2, ⟨.ADDI .t1 .t1 (.int64 8)⟩),
  (0x48, 4, ⟨.BNE .t1 .t2 (.int64 (-16))⟩), (0x4a, 4, ⟨.ANDI .a0 .s1 (.int64 255)⟩),
  (0x4c, 4, ⟨.LUI .a5 (.int64 2)⟩), (0x4e, 4, ⟨.ADDI .a5 .a5 (.int64 (-256))⟩),
  (0x50, 2, ⟨.ADDI .a1 .x0 (.int64 0)⟩), (0x51, 2, ⟨.OR .a0 .a0 .a5⟩),
  (0x52, 2, ⟨.JAL .ra (.int64 1040)⟩), (0x53, 2, ⟨.LW .a5 ⟨.sp, (.int64 196)⟩⟩),
  (0x54, 4, ⟨.LUI .t0 (.int64 524288)⟩), (0x56, 4, ⟨.XOR .a5 .a5 .t0⟩),
  (0x58, 2, ⟨.SW .a5 ⟨.sp, (.int64 196)⟩⟩), (0x59, 2, ⟨.JAL .x0 (.int64 154)⟩),
  (0x5a, 2, ⟨.JAL .ra (.int64 828)⟩), (0x5b, 2, ⟨.LW .t2 ⟨.sp, (.int64 4)⟩⟩),
  (0x5c, 4, ⟨.ADDI .tp .sp (.int64 32)⟩), (0x5e, 2, ⟨.SLLI .t2 .t2 2⟩),
  (0x5f, 2, ⟨.ADD .t2 .t2 .tp⟩), (0x60, 4, ⟨.ADDI .a5 .x0 (.int64 8)⟩),
  (0x62, 4, ⟨.BLT .s1 .a5 (.int64 24)⟩), (0x64, 4, ⟨.ADDI .s1 .s1 (.int64 (-8))⟩),
  (0x66, 2, ⟨.ADD .a0 .x0 .x16⟩), (0x67, 2, ⟨.ADD .a1 .x0 .x16⟩),
  (0x68, 2, ⟨.JAL .ra (.int64 996)⟩), (0x69, 2, ⟨.ADDI .tp .tp (.int64 4)⟩),
  (0x6a, 4, ⟨.BNE .tp .t2 (.int64 (-20))⟩), (0x6c, 2, ⟨.JAL .ra (.int64 1036)⟩),
  (0x6d, 2, ⟨.JAL .x0 (.int64 (-38))⟩), (0x6e, 2, ⟨.ADDI .a0 .x0 (.int64 0)⟩),
  (0x6f, 2, ⟨.ADDI .a1 .x0 (.int64 0)⟩), (0x70, 4, ⟨.SLLI .t1 .s1 3⟩),
  (0x72, 4, ⟨.LW .gp ⟨.sp, (.int64 8)⟩⟩), (0x74, 2, ⟨.ADDI .a5 .x0 (.int64 6)⟩),
  (0x75, 2, ⟨.ADDI .x27 .x0 (.int64 4)⟩), (0x76, 4, ⟨.BEQ .gp .x27 (.int64 16)⟩),
  (0x78, 4, ⟨.ADDI .x27 .x0 (.int64 2)⟩), (0x7a, 4, ⟨.BLT .gp .x27 (.int64 8)⟩),
  (0x7c, 4, ⟨.ADDI .a5 .x0 (.int64 31)⟩), (0x7e, 4, ⟨.SLL .t1 .a5 .t1⟩),
  (0x80, 4, ⟨.ADDI .a5 .x0 (.int64 4)⟩), (0x82, 4, ⟨.BLT .s1 .a5 (.int64 24)⟩),
  (0x84, 4, ⟨.ADDI .a0 .x16 (.int64 0)⟩), (0x86, 4, ⟨.BEQ .s1 .a5 (.int64 8)⟩),
  (0x88, 4, ⟨.ADDI .a1 .x16 (.int64 0)⟩), (0x8a, 4, ⟨.XOR .a1 .a1 .t1⟩),
  (0x8c, 4, ⟨.JAL .x0 (.int64 16)⟩), (0x8e, 4, ⟨.BEQ .s1 .x0 (.int64 8)⟩),
  (0x90, 4, ⟨.ADDI .a0 .x16 (.int64 0)⟩), (0x92, 4, ⟨.XOR .a0 .a0 .t1⟩),
  (0x94, 4, ⟨.JAL .ra (.int64 908)⟩), (0x96, 4, ⟨.LW .a5 ⟨.t2, (.int64 96)⟩⟩),
  (0x98, 4, ⟨.LUI .t0 (.int64 524288)⟩), (0x9a, 4, ⟨.XOR .a5 .a5 .t0⟩),
  (0x9c, 4, ⟨.SW .a5 ⟨.t2, (.int64 96)⟩⟩), (0x9e, 2, ⟨.LW .a1 ⟨.sp, (.int64 8)⟩⟩),
  (0x9f, 2, ⟨.ADDI .a5 .x0 (.int64 3)⟩), (0xa0, 4, ⟨.BEQ .a1 .a5 (.int64 200)⟩),
  (0xa2, 4, ⟨.ADDI .a5 .x0 (.int64 4)⟩), (0xa4, 4, ⟨.BEQ .a1 .a5 (.int64 68)⟩),
  (0xa6, 4, ⟨.ADDI .t1 .sp (.int64 460)⟩), (0xa8, 4, ⟨.LW .s1 ⟨.sp, (.int64 16)⟩⟩),
  (0xaa, 4, ⟨.BEQ .s1 .x0 (.int64 44)⟩), (0xac, 2, ⟨.SW .t1 ⟨.sp, (.int64 12)⟩⟩),
  (0xad, 2, ⟨.JAL .ra (.int64 462)⟩), (0xae, 2, ⟨.LW .t1 ⟨.sp, (.int64 12)⟩⟩),
  (0xaf, 2, ⟨.LW .t2 ⟨.sp, (.int64 4)⟩⟩), (0xb0, 4, ⟨.ADDI .a5 .s1 (.int64 1)⟩),
  (0xb2, 4, ⟨.SRLI .a5 .a5 1⟩), (0xb4, 4, ⟨.BLT .t2 .a5 (.int64 8)⟩),
  (0xb6, 4, ⟨.ADDI .t2 .a5 (.int64 0)⟩), (0xb8, 4, ⟨.SLLI .a5 .t2 1⟩),
  (0xba, 4, ⟨.SUB .s1 .s1 .a5⟩), (0xbc, 2, ⟨.SLLI .t2 .t2 2⟩),
  (0xbd, 2, ⟨.ADD .t2 .t2 .tp⟩), (0xbe, 2, ⟨.JAL .ra (.int64 448)⟩),
  (0xbf, 2, ⟨.JAL .x0 (.int64 (-42))⟩), (0xc0, 2, ⟨.LW .a1 ⟨.sp, (.int64 8)⟩⟩),
  (0xc1, 2, ⟨.ADDI .a5 .x0 (.int64 1)⟩), (0xc2, 4, ⟨.BNE .a1 .a5 (.int64 492)⟩),
  (0xc4, 2, ⟨.JAL .ra (.int64 392)⟩), (0xc5, 2, ⟨.JAL .x0 (.int64 486)⟩),
  (0xc6, 4, ⟨.JAL .ra (.int64 412)⟩), (0xc8, 4, ⟨.ADDI .t1 .sp (.int64 492)⟩),
  (0xca, 4, ⟨.ADDI .t2 .tp (.int64 16)⟩), (0xcc, 4, ⟨.JAL .ra (.int64 420)⟩),
  (0xce, 2, ⟨.JAL .ra (.int64 328)⟩), (0xcf, 2, ⟨.JAL .ra (.int64 594)⟩),
  (0xd0, 4, ⟨.ADDI .tp .sp (.int64 32)⟩), (0xd2, 4, ⟨.ADDI .t1 .sp (.int64 460)⟩),
  (0xd4, 4, ⟨.ADDI .t2 .sp (.int64 524)⟩), (0xd6, 4, ⟨.LW .a0 ⟨.t1, (.int64 0)⟩⟩),
  (0xd8, 4, ⟨.LW .a1 ⟨.t1, (.int64 4)⟩⟩), (0xda, 4, ⟨.JAL .ra (.int64 768)⟩),
  (0xdc, 2, ⟨.ADDI .tp .tp (.int64 4)⟩), (0xdd, 2, ⟨.ADDI .t1 .t1 (.int64 8)⟩),
  (0xde, 4, ⟨.BNE .t1 .t2 (.int64 (-16))⟩), (0xe0, 4, ⟨.ADDI .a0 .x0 (.int64 6)⟩),
  (0xe2, 2, ⟨.ADDI .a1 .x0 (.int64 0)⟩), (0xe3, 2, ⟨.JAL .ra (.int64 750)⟩),
  (0xe4, 4, ⟨.LW .a5 ⟨.tp, (.int64 100)⟩⟩), (0xe6, 4, ⟨.LUI .t0 (.int64 524288)⟩),
  (0xe8, 4, ⟨.XOR .a5 .a5 .t0⟩), (0xea, 4, ⟨.SW .a5 ⟨.tp, (.int64 100)⟩⟩),
  (0xec, 4, ⟨.JAL .ra (.int64 336)⟩), (0xee, 4, ⟨.ADDI .t1 .sp (.int64 460)⟩),
  (0xf0, 4, ⟨.ADDI .t2 .tp (.int64 32)⟩), (0xf2, 4, ⟨.JAL .ra (.int64 344)⟩),
  (0xf4, 4, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (0xf6, 2, ⟨.JAL .ra (.int64 292)⟩),
  (0xf7, 2, ⟨.ADDI .a0 .x0 (.int64 16)⟩), (0xf8, 2, ⟨.SW .a0 ⟨.sp, (.int64 16)⟩⟩),
  (0xf9, 2, ⟨.JAL .x0 (.int64 382)⟩), (0xfa, 2, ⟨.ADDI .a0 .sp (.int64 460)⟩),
  (0xfb, 2, ⟨.ADD .a1 .a1 .a0⟩), (0xfc, 4, ⟨.ADDI .a5 .x16 (.int64 0)⟩),
  (0xfe, 2, ⟨.SW .a5 ⟨.a0, (.int64 0)⟩⟩), (0xff, 2, ⟨.ADDI .a0 .a0 (.int64 4)⟩),
  (0x100, 4, ⟨.BNE .a0 .a1 (.int64 (-8))⟩), (0x102, 4, ⟨.JALR .x0 .ra (.int64 0)⟩)
]

noncomputable def c0FlushTable : List (Nat × Nat × Instr) := [
  (0x00, 2, ⟨.ADD .a0 .x0 .x31⟩), (0x01, 2, ⟨.LW .a1 ⟨.sp, (.int64 0)⟩⟩),
  (0x02, 2, ⟨.SUB .a0 .a0 .a1⟩), (0x03, 2, ⟨.SLLI .a0 .a0 2⟩),
  (0x04, 2, ⟨.SRLI .a0 .a0 2⟩), (0x05, 2, ⟨.SW .a0 ⟨.sp, (.int64 24)⟩⟩),
  (0x06, 2, ⟨.LW .a1 ⟨.sp, (.int64 28)⟩⟩), (0x07, 2, ⟨.ADD .a1 .a1 .a0⟩),
  (0x08, 2, ⟨.SW .a1 ⟨.sp, (.int64 28)⟩⟩), (0x09, 2, ⟨.LW .a1 ⟨.sp, (.int64 16)⟩⟩),
  (0x0a, 4, ⟨.BEQ .a1 .x0 (.int64 (-888))⟩), (0x0c, 2, ⟨.SLLI .a1 .a1 2⟩),
  (0x0d, 2, ⟨.ADDI .a4 .sp (.int64 460)⟩), (0x0e, 4, ⟨.ADD .a2 .a4 .a1⟩),
  (0x10, 4, ⟨.LW .a5 ⟨.a4, (.int64 0)⟩⟩), (0x12, 2, ⟨.ADD .x16 .x0 .a5⟩),
  (0x13, 2, ⟨.ADDI .a4 .a4 (.int64 4)⟩), (0x14, 4, ⟨.BNE .a4 .a2 (.int64 (-8))⟩),
  (0x16, 4, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (0x18, 4, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (0x1a, 4, ⟨.LUI .a4 (.int64 4096)⟩), (0x1c, 4, ⟨.ADDI .x27 .a4 (.int64 0)⟩),
  (0x1e, 2, ⟨.ADD .a4 .x0 .x30⟩), (0x1f, 2, ⟨.JAL .x0 (.int64 (-930))⟩),
  (0x20, 4, ⟨.LW .a0 ⟨.sp, (.int64 24)⟩⟩), (0x22, 2, ⟨.LW .a1 ⟨.sp, (.int64 28)⟩⟩),
  (0x23, 2, ⟨.ADD .a3 .x0 .x31⟩), (0x24, 2, ⟨.ADD .x16 .x0 .a0⟩),
  (0x25, 2, ⟨.ADD .x16 .x0 .a1⟩), (0x26, 2, ⟨.ADD .x16 .x0 .a3⟩),
  (0x27, 2, ⟨.BEQ .a2 .x0 (.int64 (-34))⟩), (0x28, 2, ⟨.SW .x0 ⟨.sp, (.int64 28)⟩⟩),
  (0x29, 2, ⟨.JAL .x0 (.int64 (-38))⟩)
]

noncomputable def c1HeadTable : List (Nat × Nat × Instr) := [
  (0x00, 4, ⟨.LUI .sp (.int64 1)⟩), (0x02, 4, ⟨.ADDI .sp .sp (.int64 (-976))⟩),
  (0x04, 2, ⟨.SW .x0 ⟨.sp, (.int64 28)⟩⟩), (0x05, 2, ⟨.SW .x0 ⟨.sp, (.int64 24)⟩⟩),
  (0x06, 2, ⟨.ADD .a0 .x0 .x17⟩), (0x07, 2, ⟨.ADDI .a2 .x0 (.int64 6)⟩),
  (0x08, 4, ⟨.ANDI .a1 .a0 (.int64 7)⟩), (0x0a, 4, ⟨.BGEU .a1 .a2 (.int64 804)⟩),
  (0x0c, 4, ⟨.ADDI .a2 .x0 (.int64 4)⟩), (0x0e, 4, ⟨.BEQ .a1 .a2 (.int64 796)⟩),
  (0x10, 4, ⟨.SLLI .a2 .a0 15⟩), (0x12, 2, ⟨.SRLI .a2 .a2 18⟩),
  (0x13, 2, ⟨.ADDI .a4 .x0 (.int64 5)⟩), (0x14, 4, ⟨.SRLI .a3 .a0 17⟩),
  (0x16, 4, ⟨.BEQ .a1 .a4 (.int64 760)⟩), (0x18, 4, ⟨.SW .a1 ⟨.sp, (.int64 8)⟩⟩),
  (0x1a, 2, ⟨.ADD .s1 .x0 .a2⟩), (0x1b, 2, ⟨.SW .a3 ⟨.sp, (.int64 16)⟩⟩),
  (0x1c, 2, ⟨.ADDI .a4 .x0 (.int64 17)⟩), (0x1d, 2, ⟨.ADDI .a5 .x0 (.int64 1)⟩),
  (0x1e, 4, ⟨.BNE .a1 .a5 (.int64 8)⟩), (0x20, 2, ⟨.ADDI .a4 .x0 (.int64 9)⟩),
  (0x21, 2, ⟨.JAL .x0 (.int64 14)⟩), (0x22, 4, ⟨.ADDI .a5 .x0 (.int64 3)⟩),
  (0x24, 4, ⟨.BNE .a1 .a5 (.int64 8)⟩), (0x26, 4, ⟨.ADDI .a4 .x0 (.int64 21)⟩),
  (0x28, 4, ⟨.SW .a4 ⟨.sp, (.int64 4)⟩⟩), (0x2a, 2, ⟨.ADD .a0 .x0 .x31⟩),
  (0x2b, 2, ⟨.SW .a0 ⟨.sp, (.int64 0)⟩⟩), (0x2c, 4, ⟨.JAL .ra (.int64 512)⟩),
  (0x2e, 2, ⟨.LW .a1 ⟨.sp, (.int64 8)⟩⟩), (0x2f, 2, ⟨.ADDI .a5 .x0 (.int64 2)⟩),
  (0x30, 4, ⟨.BNE .a1 .a5 (.int64 84)⟩), (0x32, 4, ⟨.SRLI .a5 .s1 13⟩),
  (0x34, 4, ⟨.BEQ .a5 .x0 (.int64 76)⟩), (0x36, 4, ⟨.JAL .ra (.int64 760)⟩),
  (0x38, 4, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (0x3a, 4, ⟨.ADDI .tp .sp (.int64 32)⟩),
  (0x3c, 4, ⟨.ADDI .t1 .sp (.int64 940)⟩), (0x3e, 4, ⟨.ADDI .t2 .sp (.int64 972)⟩),
  (0x40, 4, ⟨.LW .a0 ⟨.t1, (.int64 0)⟩⟩), (0x42, 4, ⟨.LW .a1 ⟨.t1, (.int64 4)⟩⟩),
  (0x44, 4, ⟨.JAL .ra (.int64 928)⟩), (0x46, 2, ⟨.ADDI .tp .tp (.int64 4)⟩),
  (0x47, 2, ⟨.ADDI .t1 .t1 (.int64 8)⟩), (0x48, 4, ⟨.BNE .t1 .t2 (.int64 (-16))⟩),
  (0x4a, 4, ⟨.ANDI .a0 .s1 (.int64 255)⟩), (0x4c, 4, ⟨.LUI .a5 (.int64 2)⟩),
  (0x4e, 4, ⟨.ADDI .a5 .a5 (.int64 (-256))⟩), (0x50, 2, ⟨.ADDI .a1 .x0 (.int64 0)⟩),
  (0x51, 2, ⟨.OR .a0 .a0 .a5⟩), (0x52, 2, ⟨.JAL .ra (.int64 900)⟩),
  (0x53, 2, ⟨.LW .a5 ⟨.sp, (.int64 196)⟩⟩), (0x54, 4, ⟨.LUI .t0 (.int64 524288)⟩),
  (0x56, 4, ⟨.XOR .a5 .a5 .t0⟩), (0x58, 2, ⟨.SW .a5 ⟨.sp, (.int64 196)⟩⟩),
  (0x59, 2, ⟨.JAL .x0 (.int64 138)⟩), (0x5a, 2, ⟨.JAL .ra (.int64 688)⟩),
  (0x5b, 2, ⟨.LW .t2 ⟨.sp, (.int64 4)⟩⟩), (0x5c, 4, ⟨.ADDI .tp .sp (.int64 32)⟩),
  (0x5e, 2, ⟨.SLLI .t2 .t2 2⟩), (0x5f, 2, ⟨.ADD .t2 .t2 .tp⟩),
  (0x60, 4, ⟨.ADDI .a5 .x0 (.int64 8)⟩), (0x62, 4, ⟨.BLT .s1 .a5 (.int64 24)⟩),
  (0x64, 4, ⟨.ADDI .s1 .s1 (.int64 (-8))⟩), (0x66, 2, ⟨.ADD .a0 .x0 .x17⟩),
  (0x67, 2, ⟨.ADD .a1 .x0 .x17⟩), (0x68, 2, ⟨.JAL .ra (.int64 856)⟩),
  (0x69, 2, ⟨.ADDI .tp .tp (.int64 4)⟩), (0x6a, 4, ⟨.BNE .tp .t2 (.int64 (-20))⟩),
  (0x6c, 2, ⟨.JAL .ra (.int64 896)⟩), (0x6d, 2, ⟨.JAL .x0 (.int64 (-38))⟩),
  (0x6e, 2, ⟨.ADDI .a0 .x0 (.int64 0)⟩), (0x6f, 2, ⟨.ADDI .a1 .x0 (.int64 0)⟩),
  (0x70, 4, ⟨.SLLI .t1 .s1 3⟩), (0x72, 4, ⟨.LW .gp ⟨.sp, (.int64 8)⟩⟩),
  (0x74, 2, ⟨.ADDI .a5 .x0 (.int64 6)⟩), (0x75, 2, ⟨.ADDI .x27 .x0 (.int64 2)⟩),
  (0x76, 4, ⟨.BLT .gp .x27 (.int64 8)⟩), (0x78, 4, ⟨.ADDI .a5 .x0 (.int64 31)⟩),
  (0x7a, 4, ⟨.SLL .t1 .a5 .t1⟩), (0x7c, 4, ⟨.ADDI .a5 .x0 (.int64 4)⟩),
  (0x7e, 4, ⟨.BLT .s1 .a5 (.int64 24)⟩), (0x80, 4, ⟨.ADDI .a0 .x17 (.int64 0)⟩),
  (0x82, 4, ⟨.BEQ .s1 .a5 (.int64 8)⟩), (0x84, 4, ⟨.ADDI .a1 .x17 (.int64 0)⟩),
  (0x86, 4, ⟨.XOR .a1 .a1 .t1⟩), (0x88, 4, ⟨.JAL .x0 (.int64 16)⟩),
  (0x8a, 4, ⟨.BEQ .s1 .x0 (.int64 8)⟩), (0x8c, 4, ⟨.ADDI .a0 .x17 (.int64 0)⟩),
  (0x8e, 4, ⟨.XOR .a0 .a0 .t1⟩), (0x90, 4, ⟨.JAL .ra (.int64 776)⟩),
  (0x92, 4, ⟨.LW .a5 ⟨.t2, (.int64 96)⟩⟩), (0x94, 4, ⟨.LUI .t0 (.int64 524288)⟩),
  (0x96, 4, ⟨.XOR .a5 .a5 .t0⟩), (0x98, 4, ⟨.SW .a5 ⟨.t2, (.int64 96)⟩⟩),
  (0x9a, 2, ⟨.LW .a1 ⟨.sp, (.int64 8)⟩⟩), (0x9b, 2, ⟨.ADDI .a5 .x0 (.int64 3)⟩),
  (0x9c, 4, ⟨.BEQ .a1 .a5 (.int64 68)⟩), (0x9e, 4, ⟨.ADDI .t1 .sp (.int64 460)⟩),
  (0xa0, 4, ⟨.LW .s1 ⟨.sp, (.int64 16)⟩⟩), (0xa2, 4, ⟨.BEQ .s1 .x0 (.int64 44)⟩),
  (0xa4, 2, ⟨.SW .t1 ⟨.sp, (.int64 12)⟩⟩), (0xa5, 2, ⟨.JAL .ra (.int64 338)⟩),
  (0xa6, 2, ⟨.LW .t1 ⟨.sp, (.int64 12)⟩⟩), (0xa7, 2, ⟨.LW .t2 ⟨.sp, (.int64 4)⟩⟩),
  (0xa8, 4, ⟨.ADDI .a5 .s1 (.int64 1)⟩), (0xaa, 4, ⟨.SRLI .a5 .a5 1⟩),
  (0xac, 4, ⟨.BLT .t2 .a5 (.int64 8)⟩), (0xae, 4, ⟨.ADDI .t2 .a5 (.int64 0)⟩),
  (0xb0, 4, ⟨.SLLI .a5 .t2 1⟩), (0xb2, 4, ⟨.SUB .s1 .s1 .a5⟩),
  (0xb4, 2, ⟨.SLLI .t2 .t2 2⟩), (0xb5, 2, ⟨.ADD .t2 .t2 .tp⟩),
  (0xb6, 2, ⟨.JAL .ra (.int64 324)⟩), (0xb7, 2, ⟨.JAL .x0 (.int64 (-42))⟩),
  (0xb8, 2, ⟨.LW .a1 ⟨.sp, (.int64 8)⟩⟩), (0xb9, 2, ⟨.ADDI .a5 .x0 (.int64 1)⟩),
  (0xba, 4, ⟨.BNE .a1 .a5 (.int64 368)⟩), (0xbc, 2, ⟨.JAL .ra (.int64 268)⟩),
  (0xbd, 2, ⟨.JAL .x0 (.int64 362)⟩)
]

noncomputable def c1FlushTable : List (Nat × Nat × Instr) := [
  (0x00, 2, ⟨.ADD .a0 .x0 .x31⟩), (0x01, 2, ⟨.LW .a1 ⟨.sp, (.int64 0)⟩⟩),
  (0x02, 2, ⟨.SUB .a0 .a0 .a1⟩), (0x03, 2, ⟨.SLLI .a0 .a0 2⟩),
  (0x04, 2, ⟨.SRLI .a0 .a0 2⟩), (0x05, 2, ⟨.SW .a0 ⟨.sp, (.int64 24)⟩⟩),
  (0x06, 2, ⟨.LW .a1 ⟨.sp, (.int64 28)⟩⟩), (0x07, 2, ⟨.ADD .a1 .a1 .a0⟩),
  (0x08, 2, ⟨.SW .a1 ⟨.sp, (.int64 28)⟩⟩), (0x09, 2, ⟨.LW .a1 ⟨.sp, (.int64 16)⟩⟩),
  (0x0a, 4, ⟨.BEQ .a1 .x0 (.int64 (-748))⟩), (0x0c, 2, ⟨.SLLI .a1 .a1 2⟩),
  (0x0d, 2, ⟨.ADDI .a4 .sp (.int64 460)⟩), (0x0e, 4, ⟨.ADD .a2 .a4 .a1⟩),
  (0x10, 4, ⟨.LW .a5 ⟨.a4, (.int64 0)⟩⟩), (0x12, 2, ⟨.ADD .x17 .x0 .a5⟩),
  (0x13, 2, ⟨.ADDI .a4 .a4 (.int64 4)⟩), (0x14, 4, ⟨.BNE .a4 .a2 (.int64 (-8))⟩),
  (0x16, 4, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (0x18, 4, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (0x1a, 4, ⟨.LUI .a4 (.int64 16384)⟩), (0x1c, 4, ⟨.ADDI .x27 .a4 (.int64 0)⟩),
  (0x1e, 2, ⟨.ADD .a4 .x0 .x30⟩), (0x1f, 2, ⟨.JAL .x0 (.int64 (-790))⟩),
  (0x20, 4, ⟨.LW .a0 ⟨.sp, (.int64 24)⟩⟩), (0x22, 2, ⟨.LW .a1 ⟨.sp, (.int64 28)⟩⟩),
  (0x23, 2, ⟨.ADD .a3 .x0 .x31⟩), (0x24, 2, ⟨.ADD .x17 .x0 .a0⟩),
  (0x25, 2, ⟨.ADD .x17 .x0 .a1⟩), (0x26, 2, ⟨.ADD .x17 .x0 .a3⟩),
  (0x27, 2, ⟨.BEQ .a2 .x0 (.int64 (-34))⟩), (0x28, 2, ⟨.SW .x0 ⟨.sp, (.int64 28)⟩⟩),
  (0x29, 2, ⟨.JAL .x0 (.int64 (-38))⟩)
]

/-- 4-stride single-pass decoder check (keeps kernel `decide` depth `≤ N / 4`). -/
private noncomputable def checkDecodeStep (cur : Nat) (hs : List (BitVec 16))
    (e : Nat × Nat × Instr) : Option (Nat × List (BitVec 16)) :=
  if cur == e.1 then
    match fetchHalfStream hs with
    | some (sz', ins', hs') =>
      if sz' == e.2.1 && decide (ins' = e.2.2) then some (cur + sz' / 2, hs') else none
    | none => none
  else none

private noncomputable def checkDecodeAt4 :
    Nat → Nat → List (BitVec 16) → List (Nat × Nat × Instr) → Bool
  | _, _, _, [] => true
  | 0, _, _, _ => false
  | fuel + 1, cur, hs, e0 :: e1 :: e2 :: e3 :: rest =>
    match checkDecodeStep cur hs e0 with
    | none => false
    | some (c1, h1) =>
      match checkDecodeStep c1 h1 e1 with
      | none => false
      | some (c2, h2) =>
        match checkDecodeStep c2 h2 e2 with
        | none => false
        | some (c3, h3) =>
          match checkDecodeStep c3 h3 e3 with
          | none => false
          | some (c4, h4) => checkDecodeAt4 fuel c4 h4 rest
  | fuel + 1, cur, hs, e0 :: rest =>
    match checkDecodeStep cur hs e0 with
    | none => false
    | some (c1, h1) => checkDecodeAt4 fuel c1 h1 rest

private theorem checkDecodeStep_sound {ws : List (BitVec 32)} (hfit : 4 * ws.length ≤ 0x1000)
    {cur c1 : Nat} {hs h1 : List (BitVec 16)} {e : Nat × Nat × Instr}
    (hhs : hs = (wordsToHalfwords ws).drop cur)
    (hstep : checkDecodeStep cur hs e = some (c1, h1)) :
    fetchAtOff (wordsToByteArray ws) (2 * e.1) = some (e.2.1, e.2.2) ∧
    h1 = (wordsToHalfwords ws).drop c1 := by
  rcases e with ⟨k, sz, ins⟩
  unfold checkDecodeStep at hstep; dsimp only at hstep
  by_cases hck : (cur == k) = true
  · rw [ite_eq_left hck] at hstep
    have heqk : cur = k := beq_iff_eq.mp hck; subst heqk
    cases hf : fetchHalfStream hs with
    | none => rw [hf] at hstep; cases hstep
    | some r =>
      rcases r with ⟨sz', ins', nxt⟩
      rw [hf] at hstep; dsimp only at hstep
      by_cases hcond : (sz' == sz && decide (ins' = ins)) = true
      · rw [ite_eq_left hcond] at hstep
        injection hstep with hp; injection hp with hc1 hh1; subst hc1 hh1
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨rfl, rfl⟩
        rw [hhs] at hf
        have hsnd := fetchHalfStream_sound hfit hf
        exact ⟨hsnd.2.1, hsnd.2.2⟩
      · rw [ite_eq_right hcond] at hstep; cases hstep
  · rw [ite_eq_right hck] at hstep; cases hstep

private theorem checkDecodeAt4_sound_aux {ws : List (BitVec 32)} (hfit : 4 * ws.length ≤ 0x1000) :
    ∀ (fuel cur : Nat) (hs : List (BitVec 16)) (tbl : List (Nat × Nat × Instr)),
      hs = (wordsToHalfwords ws).drop cur →
      checkDecodeAt4 fuel cur hs tbl = true →
      ∀ e ∈ tbl, fetchAtOff (wordsToByteArray ws) (2 * e.1) = some (e.2.1, e.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ tbl _ hchk
    cases tbl with
    | nil => intro _ hm; cases hm
    | cons _ _ => cases hchk
  | succ fuel ih =>
    intro cur hs tbl hhs hchk
    match tbl with
    | [] => intro _ hm; cases hm
    | e0 :: e1 :: e2 :: e3 :: rest =>
      unfold checkDecodeAt4 at hchk
      cases s0 : checkDecodeStep cur hs e0 with
      | none => rw [s0] at hchk; cases hchk
      | some p0 =>
        rcases p0 with ⟨c1, h1⟩; rw [s0] at hchk; dsimp only at hchk
        have ⟨he0, hh1⟩ := checkDecodeStep_sound hfit hhs s0
        cases s1 : checkDecodeStep c1 h1 e1 with
        | none => rw [s1] at hchk; cases hchk
        | some p1 =>
          rcases p1 with ⟨c2, h2⟩; rw [s1] at hchk; dsimp only at hchk
          have ⟨he1, hh2⟩ := checkDecodeStep_sound hfit hh1 s1
          cases s2 : checkDecodeStep c2 h2 e2 with
          | none => rw [s2] at hchk; cases hchk
          | some p2 =>
            rcases p2 with ⟨c3, h3⟩; rw [s2] at hchk; dsimp only at hchk
            have ⟨he2, hh3⟩ := checkDecodeStep_sound hfit hh2 s2
            cases s3 : checkDecodeStep c3 h3 e3 with
            | none => rw [s3] at hchk; cases hchk
            | some p3 =>
              rcases p3 with ⟨c4, h4⟩; rw [s3] at hchk; dsimp only at hchk
              have ⟨he3, hh4⟩ := checkDecodeStep_sound hfit hh3 s3
              intro e hm
              rcases List.mem_cons.mp hm with rfl | hm1
              · exact he0
              · rcases List.mem_cons.mp hm1 with rfl | hm2
                · exact he1
                · rcases List.mem_cons.mp hm2 with rfl | hm3
                  · exact he2
                  · rcases List.mem_cons.mp hm3 with rfl | hm4
                    · exact he3
                    · exact ih c4 h4 rest hh4 hchk e hm4
    | [e0] =>
      unfold checkDecodeAt4 at hchk
      cases s0 : checkDecodeStep cur hs e0 with
      | none => rw [s0] at hchk; cases hchk
      | some p0 =>
        rcases p0 with ⟨c1, h1⟩; have ⟨he0, _⟩ := checkDecodeStep_sound hfit hhs s0
        intro e hm; cases List.mem_singleton.mp hm; exact he0
    | [e0, e1] =>
      unfold checkDecodeAt4 at hchk
      cases s0 : checkDecodeStep cur hs e0 with
      | none => rw [s0] at hchk; cases hchk
      | some p0 =>
        rcases p0 with ⟨c1, h1⟩; rw [s0] at hchk; dsimp only at hchk
        have ⟨he0, hh1⟩ := checkDecodeStep_sound hfit hhs s0
        intro e hm
        rcases List.mem_cons.mp hm with rfl | hm1
        · exact he0
        · exact ih c1 h1 [e1] hh1 hchk e hm1
    | [e0, e1, e2] =>
      unfold checkDecodeAt4 at hchk
      cases s0 : checkDecodeStep cur hs e0 with
      | none => rw [s0] at hchk; cases hchk
      | some p0 =>
        rcases p0 with ⟨c1, h1⟩; rw [s0] at hchk; dsimp only at hchk
        have ⟨he0, hh1⟩ := checkDecodeStep_sound hfit hhs s0
        intro e hm
        rcases List.mem_cons.mp hm with rfl | hm1
        · exact he0
        · exact ih c1 h1 [e1, e2] hh1 hchk e hm1

private theorem checkDecodeAt4_sound {ws : List (BitVec 32)} {fuel : Nat}
    {tbl : List (Nat × Nat × Instr)} (hfit : 4 * ws.length ≤ 0x1000)
    (hchk : checkDecodeAt4 fuel 0 (wordsToHalfs8 ws) tbl = true) :
    ∀ e ∈ tbl, fetchAtOff (wordsToByteArray ws) (2 * e.1) = some (e.2.1, e.2.2) := by
  rw [wordsToHalfs8_eq] at hchk
  exact checkDecodeAt4_sound_aux hfit fuel 0 (wordsToHalfwords ws) tbl rfl hchk

private theorem c0HeadTable_ok :
    checkDecodeAt4 50 0 (wordsToHalfs8 c0HeadWords) c0HeadTable = true := by decide
private theorem c0FlushTable_ok :
    checkDecodeAt4 20 0 (wordsToHalfs8 c0FlushCycWords) c0FlushTable = true := by decide
private theorem c1HeadTable_ok :
    checkDecodeAt4 40 0 (wordsToHalfs8 c1HeadWords) c1HeadTable = true := by decide
private theorem c1FlushTable_ok :
    checkDecodeAt4 20 0 (wordsToHalfs8 c1FlushCycWords) c1FlushTable = true := by decide

noncomputable def dropTbl4 {α : Type} : List α → List α
  | _ :: _ :: _ :: _ :: rest => rest
  | _ => []

private theorem dropTbl4_eq {α : Type} (xs : List α) : dropTbl4 xs = xs.drop 4 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | rest⟩⟩⟩ <;> rfl

noncomputable def dropTbl16 {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | n + 1, xs => dropTbl16 n (dropTbl4 (dropTbl4 (dropTbl4 (dropTbl4 xs))))

private theorem dropTbl16_eq_drop {α : Type} (n : Nat) (xs : List α) :
    dropTbl16 n xs = xs.drop (16 * n) := by
  induction n generalizing xs with
  | zero => simp [dropTbl16]
  | succ n ih =>
    simp only [dropTbl16, ih, dropTbl4_eq, List.drop_drop]
    congr 1
    omega

noncomputable def lenTbl4 {α : Type} : List α → Nat
  | _ :: _ :: _ :: _ :: rest => 4 + lenTbl4 rest
  | xs => xs.length

private theorem lenTbl4_eq {α : Type} (xs : List α) : lenTbl4 xs = xs.length := by
  match xs with
  | _ :: _ :: _ :: _ :: rest =>
    rw [lenTbl4, lenTbl4_eq rest]
    simp
    omega
  | [] | [_] | [_, _] | [_, _, _] => rfl

noncomputable def getTbl16 (tbl : List (Nat × Nat × Instr)) (idx : Nat) : Nat × Nat × Instr :=
  (dropTbl16 (idx / 16) tbl).getD (idx % 16) (0, 0, ⟨.ADDI .x0 .x0 (.int64 0)⟩)

private theorem getTbl16_mem {tbl : List (Nat × Nat × Instr)} {idx : Nat} (h : idx < tbl.length) :
    getTbl16 tbl idx ∈ tbl := by
  unfold getTbl16
  rw [dropTbl16_eq_drop, List.getD_eq_getElem?_getD, List.getElem?_drop,
    show 16 * (idx / 16) + idx % 16 = idx by omega, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private theorem c0HeadTable_len : c0HeadTable.length = 164 := by rw [← lenTbl4_eq]; decide
private theorem c0FlushTable_len : c0FlushTable.length = 33 := by rw [← lenTbl4_eq]; decide
private theorem c1HeadTable_len : c1HeadTable.length = 121 := by rw [← lenTbl4_eq]; decide
private theorem c1FlushTable_len : c1FlushTable.length = 33 := by rw [← lenTbl4_eq]; decide

theorem fetchAtOff_c0Head (idx : Nat) (h : idx < 164) :
    let e := getTbl16 c0HeadTable idx
    fetchAtOff c0HeadImg (2 * e.1) = some (e.2.1, e.2.2) :=
  checkDecodeAt4_sound (by rw [c0HeadWords_len]; decide) c0HeadTable_ok _
    (getTbl16_mem (c0HeadTable_len ▸ h))

theorem fetchAtOff_c0Flush (idx : Nat) (h : idx < 33) :
    let e := getTbl16 c0FlushTable idx
    fetchAtOff c0FlushImg (2 * e.1) = some (e.2.1, e.2.2) :=
  checkDecodeAt4_sound (by rw [c0FlushCycWords_len]; decide) c0FlushTable_ok _
    (getTbl16_mem (c0FlushTable_len ▸ h))

theorem fetchAtOff_c1Head (idx : Nat) (h : idx < 121) :
    let e := getTbl16 c1HeadTable idx
    fetchAtOff c1HeadImg (2 * e.1) = some (e.2.1, e.2.2) :=
  checkDecodeAt4_sound (by rw [c1HeadWords_len]; decide) c1HeadTable_ok _
    (getTbl16_mem (c1HeadTable_len ▸ h))

theorem fetchAtOff_c1Flush (idx : Nat) (h : idx < 33) :
    let e := getTbl16 c1FlushTable idx
    fetchAtOff c1FlushImg (2 * e.1) = some (e.2.1, e.2.2) :=
  checkDecodeAt4_sound (by rw [c1FlushCycWords_len]; decide) c1FlushTable_ok _
    (getTbl16_mem (c1FlushTable_len ▸ h))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverPrecompIngest
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverPrecomp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverMainLoop

/-!
# 1-Core P-256 ECDH: Finalization (`0x01f6..0x0264`) & Full Core-0 Driver (`ecdh_core0_full_exec`)

Verifies `_start` `0x01f6..0x0264` and composes the complete Core-0 execution from `pc = 0#32` to
clean halt trap at `pc = 0x0264#32`:
1. Doubling correction (`0x01f6..0x0226`): handles `k = n256 - 2` (`dblFlag = 0xffffffff#32`)
   via constant-time `run_dbl_2y` + `2 × cmov8`.
2. SafeGCD #2 (`0x0226..0x0232`) with `const_e0_fin`, `2 × fe_mul` (`0x0232..0x0242`), and
   `fe_freeze` (`0x0242..0x024a`) yielding canonical `(p256ScalarMul k x y).1 < p256`.
3. 8-word `FIFO2` emit (`0x024a..0x0258`), `t6` cycle-delta emit to `FIFO3` (`0x0258..0x0264`),
   and halt trap at `0x0264` (`ecdh_core0_full_exec`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

private theorem sep_of_ac {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hp : P m) : Q m :=
  h ▸ hp

private theorem slots9At_eq (sp0 : BitVec 32) (S : Fin 9 → Fe8) :
    slots9At sp0 S =
      (fe8At (sp0 + 0x20#32) (S 0) ⋆ fe8At (sp0 + 0x40#32) (S 1) ⋆
       fe8At (sp0 + 0x60#32) (S 2) ⋆ fe8At (sp0 + 0x80#32) (S 3) ⋆
       fe8At (sp0 + 0xa0#32) (S 4) ⋆ fe8At (sp0 + 0xc0#32) (S 5) ⋆
       fe8At (sp0 + 0xe0#32) (S 6) ⋆ fe8At (sp0 + 0x100#32) (S 7) ⋆
       fe8At (sp0 + 0x120#32) (S 8)) := rfl

private def bc9DstFin : Bc9Op → Fin 9
  | .mul d _ _ | .sqr d _ | .add d _ _ | .sub d _ _ => d

private theorem evalBc9Mont_unchanged_fin (ops : List Bc9Op) (S : Fin 9 → Nat) (k : Fin 9)
    (h : ops.all (fun op => decide (bc9DstFin op ≠ k)) = true) :
    evalBc9Mont ops S k = S k := by
  induction ops generalizing S with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalBc9Mont, ih _ h.2]
    cases op <;> simp only [bc9DstFin] at h <;> simp [evalBc9OpMont, h.1.symm]

/-! ## 1. Public Trace Builders (`0x01f6..0x0264` & Full `_start`) -/

noncomputable def finDblPreLeak : LeakTrace 32 :=
  [.fetch 0x1f6#32 2, .fetch 0x1f8#32 2, .fetch 0x1fa#32 2, .jump] ++
  copy8Leak (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x80#32) 0x1fc#32 ++
  [.fetch 0x1fc#32 2, .fetch 0x1fe#32 2, .fetch 0x200#32 2, .jump] ++
  copy8Leak (ecdhSp0 + 0x60#32) (ecdhSp0 + 0xa0#32) 0x202#32 ++
  [.fetch 0x202#32 2, .fetch 0x204#32 2, .fetch 0x206#32 2, .fetch 0x208#32 4, .jump] ++
  copyWLoopLeak 0xb20#32 (ecdhSp0 + 0x240#32) (ecdhSp0 + 0x20#32) 24 ++
  [.fetch (0xb20#32 + 12#32) 2, .jalr (0x20c#32 &&& ~~~1#32),
   .fetch 0x20c#32 2, .jump]

noncomputable def finDblPostLeak : LeakTrace 32 :=
  [.fetch 0x20e#32 2, .load (ecdhSp0 + 24#32) .W32, .fetch 0x210#32 4,
   .fetch 0x214#32 2, .fetch 0x216#32 2, .fetch 0x218#32 2, .jump] ++
  cmov8Leak (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x80#32) 0x21a#32 ++
  [.fetch 0x21a#32 2, .fetch 0x21c#32 2, .fetch 0x21e#32 2, .jump] ++
  cmov8Leak (ecdhSp0 + 0x60#32) (ecdhSp0 + 0xa0#32) 0x220#32 ++
  [.fetch 0x220#32 2, .fetch 0x222#32 2, .fetch 0x224#32 2, .jump] ++
  copy8Leak (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x240#32) 0x226#32

noncomputable def finFreezeLeak : LeakTrace 32 :=
  [.fetch 0x242#32 2, .fetch 0x244#32 2, .fetch 0x246#32 4, .jump] ++
  feFreezeBodyLeak 0xac8#32 (ecdhSp0 + 0x20#32) ++
  [.fetch (0xac8#32 + 84#32) 4, .jump] ++
  lazyFoldAddLeak 0x88c#32 (ecdhSp0 + 0x20#32) 0x24a#32 ++
  [.fetch 0x24a#32 2, .fetch 0x24c#32 2]

noncomputable def finEmitIterPcsObs (ptr : BitVec 32) (taken : Bool) :
    List (BitVec 32) × List BioObsStep :=
  let l1 : LeakTrace 32 := [.fetch 0x24e#32 2, .load ptr .W32]
  let l2 : LeakTrace 32 :=
    [.fetch 0x252#32 2, .fetch 0x254#32 2, .fetch 0x256#32 2, .branch taken]
  (fetchPcsOfLeak l1 ++ [0x250#32] ++ fetchPcsOfLeak l2,
   obsTraceOfLeak l1 ++ [mkStepObs 0x250#32] ++ obsTraceOfLeak l2)

noncomputable def finEmitLoopPcsObs : BitVec 32 → Nat → List (BitVec 32) × List BioObsStep
  | _, 0 => ([], [])
  | ptr, n + 1 =>
    let (p1, o1) := finEmitIterPcsObs ptr (decide (n ≠ 0))
    let (p2, o2) := finEmitLoopPcsObs (ptr + 4#32) n
    (p1 ++ p2, o1 ++ o2)

noncomputable def ecdhFinalizePcsObs : List (BitVec 32) × List BioObsStep :=
  let (dp, do_) := runDbl2yPcsObs ecdhSp0 0x20e#32
  let sgL := safegcdInvPLeak ecdhSp0 (ecdhSp0 + 96#32) 0x0c50#32 0x232#32
  let (m1p, m1o) :=
    feMulPcsObs ecdhSp0 (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x100#32) (ecdhSp0 + 0x100#32) 0x23a#32
  let (m2p, m2o) :=
    feMulPcsObs ecdhSp0 (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x240#32) (ecdhSp0 + 0x20#32) 0x242#32
  let (ep, eo) := finEmitLoopPcsObs (ecdhSp0 + 0x20#32) 8
  (fetchPcsOfLeak finDblPreLeak ++ dp ++ fetchPcsOfLeak finDblPostLeak ++
    [0x226#32, 0x228#32, 0x22c#32, 0x230#32] ++ fetchPcsOfLeak sgL ++
    [0x232#32, 0x234#32, 0x236#32, 0x238#32] ++ m1p ++
    [0x23a#32, 0x23c#32, 0x23e#32, 0x240#32] ++ m2p ++
    fetchPcsOfLeak finFreezeLeak ++ ep,
   obsTraceOfLeak finDblPreLeak ++ do_ ++ obsTraceOfLeak finDblPostLeak ++
    [mkStepObs 0x226#32, mkStepObs 0x228#32, mkStepObs 0x22c#32, mkStepObs 0x230#32] ++
    obsTraceOfLeak sgL ++
    [mkStepObs 0x232#32, mkStepObs 0x234#32, mkStepObs 0x236#32, mkStepObs 0x238#32] ++ m1o ++
    [mkStepObs 0x23a#32, mkStepObs 0x23c#32, mkStepObs 0x23e#32, mkStepObs 0x240#32] ++ m2o ++
    obsTraceOfLeak finFreezeLeak ++ eo)

noncomputable def ecdhEmitClkPcsObs : List (BitVec 32) × List BioObsStep :=
  let preL : LeakTrace 32 :=
    [.fetch 0x25a#32 2, .load (ecdhSp0 + 8#32) .W32,
     .fetch 0x25c#32 2, .fetch 0x25e#32 2, .fetch 0x260#32 2]
  (fetchPcsOfLeak preL ++ [0x262#32], obsTraceOfLeak preL ++ [mkStepObs 0x262#32])

/-- Full Core-0 PC trace from `0x0000` to halt trap `0x0264` (100% secret-independent!). -/
noncomputable def ecdhFullPcs : List (BitVec 32) :=
  ecdhProloguePcsObs.1 ++ [0x0a#32] ++ ecdhIngestPcsObs.1 ++ ecdhPrecompPcsObs.1 ++
  ecdhMainLoopPcsObs.1 ++ ecdhFinalizePcsObs.1 ++ [0x258#32] ++ ecdhEmitClkPcsObs.1 ++ [0x264#32]

/-- Full Core-0 `BioObsStep` trace from `0x0000` to halt `0x0264` (100% secret-independent!). -/
noncomputable def ecdhFullObs : List BioObsStep :=
  ecdhProloguePcsObs.2 ++ [mkStepObs 0x0a#32] ++ ecdhIngestPcsObs.2 ++ ecdhPrecompPcsObs.2 ++
  ecdhMainLoopPcsObs.2 ++ ecdhFinalizePcsObs.2 ++ [mkStepObs 0x258#32] ++ ecdhEmitClkPcsObs.2 ++
  [{ pc := 0x0264#32, memAccess := none, status := some .trapped }]

/-- Index of the start clock read (`0x000a`) in `clks`. -/
def ecdhClkStartIdx : Nat := 3

/-- Index of the end clock read (`0x0258`) in `clks`. -/
noncomputable def ecdhClkEndIdx : Nat :=
  (ecdhProloguePcsObs.1 ++ [0x0a#32] ++ ecdhIngestPcsObs.1 ++ ecdhPrecompPcsObs.1 ++
    ecdhMainLoopPcsObs.1 ++ ecdhFinalizePcsObs.1).length

/-! ## 2. Pure Finalization Segments (`0x01f6..0x020e`, `0x020e..0x0226`, `0x0242..0x024e`) -/

private theorem finDblPre_pure {S : Fin 9 → Fe8} {b0 b1 b2 : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆ slots9At ecdhSp0 S ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
      fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R) :
    let S' : Fin 9 → Fe8 := fun i =>
      match i.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => S 0 | 4 => S 2 | _ => S i
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x2d0 ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        st.ms.data.regs.get .ra = 0x20e#32 ∧
        (st.ms.data.dmem =⋆ slots9At ecdhSp0 S' ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
          fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R)) ∧
        st.leak = [] ++ finDblPreLeak) ⟨⟨d, pcAt 0#32 0x1f6⟩, []⟩ := by
  dsimp only
  refine ecdh_aluBlock_step (off := 0x1f6) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x20)), (2, .ADDI .a1 .sp (.int64 0x80))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x1fa) (sz := 2) (rd := .ra) (delta := 0x68a)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC8 : pcAt 0#32 (((0x1fa : Nat) : Int) + (0x68a : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt; decide
  rw [hpcC8]
  refine eventually_trans _ _ _ _
    (ecdh_copy8_spec (srcPtr := ecdhSp0 + 0x20#32) (dstPtr := ecdhSp0 + 0x80#32)
      (src := S 0) (old := S 3)
      (R := fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆ fe8At (ecdhSp0 + 0x60#32) (S 2) ⋆
        fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
        fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
        fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
        fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R)
      (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (by rw [slots9At_eq] at hmem; exact sep_of_ac (by ac_rfl) hmem))
    fun st1 ⟨hpc1, _, _, hsp1, _, hdm1, hlk1⟩ => ?_
  have hpc1fc : st1.ms.pc = pcAt 0#32 0x1fc := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp1' : st1.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp1, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
  rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpc1fc hsp1' hdm1 hlk1
  subst hpc1fc
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  refine ecdh_aluBlock_step (off := 0x1fc) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x60)), (2, .ADDI .a1 .sp (.int64 0xa0))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x200) (sz := 2) (rd := .ra) (delta := 0x684)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC8' : pcAt 0#32 (((0x200 : Nat) : Int) + (0x684 : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt; decide
  rw [hpcC8']
  refine eventually_trans _ _ _ _
    (ecdh_copy8_spec (srcPtr := ecdhSp0 + 0x60#32) (dstPtr := ecdhSp0 + 0xa0#32)
      (src := S 2) (old := S 4)
      (R := fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
        fe8At (ecdhSp0 + 0x80#32) (S 0) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
        fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
        fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
        fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R)
      (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp1']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp1']; rfl)
      (sep_of_ac (by ac_rfl) hdm1))
    fun st2 ⟨hpc2, _, _, hsp2, _, hdm2, hlk2⟩ => ?_
  have hpc202 : st2.ms.pc = pcAt 0#32 0x202 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp2' : st2.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp2, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1']
  rcases st2 with ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, _⟩; dsimp only at hpc202 hsp2' hdm2 hlk2
  subst hpc202
  rw [RegFile.get_set_same _ (by decide)] at hlk2
  let cwOps : List (Nat × Operation) :=
    [(2, .ADDI .a0 .sp (.int64 0x240)), (2, .ADDI .a1 .sp (.int64 0x20)),
     (2, .ADDI .a2 .x0 (.int64 0x18))]
  refine ecdh_aluBlock_step (off := 0x202) (byteLen := 6) cwOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x208) (sz := 4) (rd := .ra) (delta := 0x918)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCw : pcAt 0#32 (((0x208 : Nat) : Int) + (0x918 : Int64).toInt).toNat =
      pcAt 0xb20#32 0 := by unfold pcAt; decide
  rw [hpcCw]
  have htrS := fe8_triple_eq_wordsAt (ecdhSp0 + 0x240#32) b0 b1 b2
  have htrD := fe8_triple_eq_wordsAt (ecdhSp0 + 0x20#32) (S 0) (S 1) (S 2)
  have htrN := fe8_triple_eq_wordsAt (ecdhSp0 + 0x20#32) b0 b1 b2
  simp only [BitVec.add_assoc, show (0x20#32 + 32#32 : BitVec 32) = 0x40#32 by decide,
    show (0x20#32 + 64#32 : BitVec 32) = 0x60#32 by decide,
    show (0x240#32 + 32#32 : BitVec 32) = 0x260#32 by decide,
    show (0x240#32 + 64#32 : BitVec 32) = 0x280#32 by decide] at htrS htrD htrN
  refine eventually_trans _ _ _ _
    (ecdh_copyW_ptrs_spec (srcPtr := ecdhSp0 + 0x240#32) (dstPtr := ecdhSp0 + 0x20#32)
      (src := b0.toList ++ b1.toList ++ b2.toList)
      (dst := (S 0).toList ++ (S 1).toList ++ (S 2).toList)
      (R := fe8At (ecdhSp0 + 0x80#32) (S 0) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 2) ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ R)
      (by change 1 ≤ 24; decide) (by change 24 < 2 ^ 32; decide) (by rfl) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [cwOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [cwOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [cwOps, evalAluOps, evalAluOp32]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
          change (0#32 + BitVec.setWidth 32 (Int64.toBitVec 24)) = BitVec.ofNat 32 24; decide)
      (by rw [← htrS, ← htrD]; exact sep_of_ac (by ac_rfl) hdm2))
    fun st3 ⟨hpc3, _, _, hsp3, _, hdm3, hlk3⟩ => ?_
  have hpc20c : st3.ms.pc = pcAt 0#32 0x20c := by
    rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp3' : st3.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp3, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [cwOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2']
  rcases st3 with ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, _⟩; dsimp only at hpc20c hsp3' hdm3 hlk3
  subst hpc20c
  rw [RegFile.get_set_same _ (by decide)] at hlk3
  rw [← htrS, ← htrN] at hdm3
  refine reloc_jal_step (off := 0x20c) (sz := 2) (rd := .ra) (delta := 0xc4)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  refine .done _ ⟨⟨by dsimp only [pcAt]; decide, by rw [RegFile.get_set_of_ne _ (by decide), hsp3'],
    by rw [RegFile.get_set_same _ (by decide)]; decide,
    by have hS' : slots9At ecdhSp0 (fun i : Fin 9 =>
         match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => S 0 | 4 => S 2 | _ => S i) =
         (fe8At (ecdhSp0 + 0x20#32) b0 ⋆ fe8At (ecdhSp0 + 0x40#32) b1 ⋆
          fe8At (ecdhSp0 + 0x60#32) b2 ⋆ fe8At (ecdhSp0 + 0x80#32) (S 0) ⋆
          fe8At (ecdhSp0 + 0xa0#32) (S 2) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
          fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
          fe8At (ecdhSp0 + 0x120#32) (S 8)) := rfl
       rw [hS']; exact sep_of_ac (by ac_rfl) hdm3⟩, ?_⟩
  rw [hlk3, hlk2, hlk1]
  dsimp only [finDblPreLeak, cwOps, aluBlockLeak, blockByteSize]
  have hlen24 : (b0.toList ++ b1.toList ++ b2.toList).length = 24 := rfl
  rw [hlen24]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

private theorem finDblPost_pure {dblFlag : Bool} {S : Fin 9 → Fe8} {b0 : Fe8}
    {d : MachineData 32} {R : Mem 32 → Prop} (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec (if dblFlag then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆ R) :
    let finX : Fe8 := if dblFlag then S 0 else S 3
    let finZ : Fe8 := if dblFlag then S 2 else S 4
    let S' : Fin 9 → Fe8 := fun i =>
      match i.val with
      | 0 => finX | 2 => finZ | _ => S i
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x226 ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec (if dblFlag then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 24#32)) ⋆
          slots9At ecdhSp0 S' ⋆ fe8At (ecdhSp0 + 0x240#32) finX ⋆ R)) ∧
        st.leak = [] ++ finDblPostLeak) ⟨⟨d, pcAt 0#32 0x20e⟩, []⟩ := by
  dsimp only
  let flgMask : BitVec 32 := if dblFlag then 0xffffffff#32 else 0#32
  let invMask : BitVec 32 := if dblFlag then 0#32 else 0xffffffff#32
  refine reloc_lw_off (pcOff := 0x20e) (sz := 2) (off := 24) (rd := .t0) (rs1 := .sp) (v := flgMask)
    (R := slots9At ecdhSp0 S ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp]; dsimp only [flgMask]; exact sep_of_ac (by ac_rfl) hmem)
      (by rw [hsp]; exact ecdhSp0_off_aligned 24 (by decide)) ?_
  let p1Ops : List (Nat × Operation) :=
    [(4, .XORI .t0 .t0 (.int64 (-1))), (2, .ADDI .a0 .sp (.int64 0x20)),
     (2, .ADDI .a1 .sp (.int64 0x80))]
  refine ecdh_aluBlock_step (off := 0x210) (byteLen := 8) p1Ops
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have ht0_1 : (evalAluOps (d.regs.set .t0 flgMask) p1Ops).get .t0 = invMask := by
    dsimp only [p1Ops, flgMask, invMask, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    cases dblFlag <;> decide
  refine reloc_jal_step (off := 0x218) (sz := 2) (rd := .ra) (delta := 0x664)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCm : pcAt 0#32 (((0x218 : Nat) : Int) + (0x664 : Int64).toInt).toNat =
      pcAt 0x87c#32 0 := by unfold pcAt; decide
  rw [hpcCm]
  refine eventually_trans _ _ _ _
    (ecdh_cmov8_spec (dstPtr := ecdhSp0 + 0x20#32) (srcPtr := ecdhSp0 + 0x80#32)
      (mask := invMask) (dst := S 0) (src := S 3)
      (R := Eq ((UInt32.ofBitVec flgMask).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆ fe8At (ecdhSp0 + 0x60#32) (S 2) ⋆
        fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
        fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
        fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆ R)
      (by dsimp only [invMask]; cases dblFlag <;> simp) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [p1Ops, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [p1Ops, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide), ht0_1])
      (by rw [slots9At_eq] at hmem; dsimp only [flgMask]; exact sep_of_ac (by ac_rfl) hmem))
    fun st1 ⟨hpc1, hsp1, _, ht01, hdm1, hlk1⟩ => ?_
  have hpc21a : st1.ms.pc = pcAt 0#32 0x21a := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp1' : st1.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp1, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [p1Ops, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
  rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpc21a hsp1' ht01 hdm1 hlk1
  subst hpc21a
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  have hselX : (if invMask == 0#32 then S 0 else S 3) = (if dblFlag then S 0 else S 3) := by
    dsimp only [invMask]; cases dblFlag <;> rfl
  rw [hselX] at hdm1
  refine ecdh_aluBlock_step (off := 0x21a) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x60)), (2, .ADDI .a1 .sp (.int64 0xa0))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x21e) (sz := 2) (rd := .ra) (delta := 0x65e)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCm2 : pcAt 0#32 (((0x21e : Nat) : Int) + (0x65e : Int64).toInt).toNat =
      pcAt 0x87c#32 0 := by unfold pcAt; decide
  rw [hpcCm2]
  refine eventually_trans _ _ _ _
    (ecdh_cmov8_spec (dstPtr := ecdhSp0 + 0x60#32) (srcPtr := ecdhSp0 + 0xa0#32)
      (mask := invMask) (dst := S 2) (src := S 4)
      (R := Eq ((UInt32.ofBitVec flgMask).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) (if dblFlag then S 0 else S 3) ⋆
        fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
        fe8At (ecdhSp0 + 0x240#32) b0 ⋆ R)
      (by dsimp only [invMask]; cases dblFlag <;> simp) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp1']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp1']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ht01])
      (sep_of_ac (by ac_rfl) hdm1))
    fun st2 ⟨hpc2, hsp2, _, _, hdm2, hlk2⟩ => ?_
  have hpc220 : st2.ms.pc = pcAt 0#32 0x220 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp2' : st2.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp2, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1']
  rcases st2 with ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, _⟩; dsimp only at hpc220 hsp2' hdm2 hlk2
  subst hpc220
  rw [RegFile.get_set_same _ (by decide)] at hlk2
  have hselZ : (if invMask == 0#32 then S 2 else S 4) = (if dblFlag then S 2 else S 4) := by
    dsimp only [invMask]; cases dblFlag <;> rfl
  rw [hselZ] at hdm2
  refine ecdh_aluBlock_step (off := 0x220) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x20)), (2, .ADDI .a1 .sp (.int64 0x240))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x224) (sz := 2) (rd := .ra) (delta := 0x660)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC8 : pcAt 0#32 (((0x224 : Nat) : Int) + (0x660 : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt; decide
  rw [hpcC8]
  refine eventually_trans _ _ _ _
    (ecdh_copy8_spec (srcPtr := ecdhSp0 + 0x20#32) (dstPtr := ecdhSp0 + 0x240#32)
      (src := if dblFlag then S 0 else S 3) (old := b0)
      (R := Eq ((UInt32.ofBitVec flgMask).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
        fe8At (ecdhSp0 + 0x60#32) (if dblFlag then S 2 else S 4) ⋆
        fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ R)
      (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2']; rfl)
      (sep_of_ac (by ac_rfl) hdm2))
    fun st3 ⟨hpc3, _, _, hsp3, _, hdm3, hlk3⟩ => ?_
  refine .done _ ⟨⟨by rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide,
    by rw [hsp3, RegFile.get_set_of_ne _ (by decide)]
       dsimp only [evalAluOps, evalAluOp32]
       simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2'],
    by have hS' : slots9At ecdhSp0 (fun i : Fin 9 =>
         match i.val with
         | 0 => if dblFlag then S 0 else S 3
         | 2 => if dblFlag then S 2 else S 4 | _ => S i) =
         (fe8At (ecdhSp0 + 0x20#32) (if dblFlag then S 0 else S 3) ⋆
          fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
          fe8At (ecdhSp0 + 0x60#32) (if dblFlag then S 2 else S 4) ⋆
          fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
          fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
          fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8)) := rfl
       rw [hS']; dsimp only [flgMask] at hdm3; exact sep_of_ac (by ac_rfl) hdm3⟩, ?_⟩
  rw [hlk3, hlk2, hlk1, hsp, RegFile.get_set_same _ (by decide)]
  dsimp only [finDblPostLeak, p1Ops, aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

private theorem finFreeze_pure {x : Fe8} {d : MachineData 32} {R : Mem 32 → Prop}
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆ fe8At (ecdhSp0 + 0x20#32) x ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x24e ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        st.ms.data.regs.get .a0 = ecdhSp0 + 0x20#32 ∧ st.ms.data.regs.get .a2 = 8#32 ∧
        ∃ outFe : Fe8, outFe.val = x.val % p256 ∧ outFe.val < p256 ∧
          (st.ms.data.dmem =⋆ fe8At (ecdhSp0 + 0x20#32) outFe ⋆ R)) ∧
        st.leak = [] ++ finFreezeLeak) ⟨⟨d, pcAt 0#32 0x242⟩, []⟩ := by
  refine ecdh_aluBlock_step (off := 0x242) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x20)), (2, .ADD .a1 .x0 .a0)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x246) (sz := 4) (rd := .ra) (delta := 0x882)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcFr : pcAt 0#32 (((0x246 : Nat) : Int) + (0x882 : Int64).toInt).toNat =
      pcAt 0xac8#32 0 := by unfold pcAt; decide
  rw [hpcFr]
  refine eventually_trans _ _ _ _
    (ecdh_feFreeze_spec (outPtr := ecdhSp0 + 0x20#32) (xPtr := ecdhSp0 + 0x20#32)
      (x := x) (old := x) (R := R) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_x0, BitVec.zero_add,
            ne_eq, reduceCtorEq, not_false_eq_true, hsp]; rfl)
      (fe8Readable_of_sep hmem) hmem)
    fun st1 ⟨hpc1, _, hsp1, _, ⟨outFe, houtVal, houtLt, hdm1⟩, hlk1⟩ => ?_
  have hpc24a : st1.ms.pc = pcAt 0#32 0x24a := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp1' : st1.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp1, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
  rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpc24a hsp1' hdm1 hlk1
  subst hpc24a
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  refine ecdh_aluBlock_step (off := 0x24a) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x20)), (2, .ADDI .a2 .x0 (.int64 8))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine .done _ ⟨⟨rfl,
    by dsimp only [evalAluOps, evalAluOp32]
       simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1'],
    by dsimp only [evalAluOps, evalAluOp32]
       simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
         not_false_eq_true, hsp1']; rfl,
    by dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide),
      RegFile.get_x0]; decide,
    outFe, houtVal, houtLt, hdm1⟩, ?_⟩
  rw [hlk1]
  dsimp only [finFreezeLeak, aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

/-! ## 3. 8-Word `FIFO2` Emit Loop (`0x024e..0x0258`) & Clock Delta (`0x025a..0x0264`) -/

private theorem finEmitLoop_exec :
    ∀ (n : Nat) {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
      {ptr : BitVec 32} {ws prev : List (BitVec 32)} {R : Mem 32 → Prop},
      1 ≤ n → n ≤ 8 → ws.length = n → prev.length + n ≤ 8 →
      BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀ →
      EcdhDmemDom ks₀.data.dmem → EcdhImemLoaded sh₀.imems →
      ks₀.pc = pcAt 0#32 0x24e → isAligned .W32 ptr = true →
      ks₀.data.regs.get .sp = ecdhSp0 →
      ks₀.data.regs.get .a0 = ptr → ks₀.data.regs.get .a2 = BitVec.ofNat 32 n →
      (ks₀.data.dmem =⋆ wordsAt ptr ws ⋆ R) →
      (sh₀.fifos.get 2).entries = prev →
      let (pcs, obs) := finEmitLoopPcsObs ptr n
      EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
        ks₁.pc = pcAt 0#32 0x258 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
        sh₁.fifos.get 0 = sh₀.fifos.get 0 ∧ sh₁.fifos.get 1 = sh₀.fifos.get 1 ∧
        (sh₁.fifos.get 2).entries = prev ++ ws ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
        ks₁.data.dmem = ks₀.data.dmem := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ j ih =>
    intro c₀ sh₀ ks₀ ptr ws prev R _ hj8 hws hcap hrel₀ hdom₀ him₀ hpc hpAl
      hsp ha0 ha2 hmem hf2
    rcases ws with _ | ⟨w, wr⟩; · cases hws
    dsimp only [finEmitLoopPcsObs, finEmitIterPcsObs]
    simp only [List.append_assoc]
    -- 1. 0x24e: lw a3, 0(a0)
    have hLw := EcdhRun.of_pure (L := [.fetch 0x24e#32 2, .load ptr .W32])
      (P := fun ms => ms.pc = pcAt 0#32 0x250 ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs = ks₀.data.regs.set .a3 w)
      hrel₀ hdom₀ him₀
        (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x24e#32) hrel₀ hpc]; decide))
      (by rcases ks₀ with ⟨⟨rf0, dm0, cs0⟩, pc0⟩; dsimp only at hpc ha0 hmem; subst hpc
          refine reloc_lw_off (pcOff := 0x24e) (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v :=
            w)
            (R := wordsAt (ptr + 4#32) wr ⋆ R)
            (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
            (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
            (by rw [ha0,
              BitVec.add_zero]; dsimp only [wordsAt] at hmem; exact sep_of_ac (by ac_rfl) hmem)
            (by rw [ha0, BitVec.add_zero]; exact hpAl) ?_
          exact .done _ ⟨⟨rfl, rfl, rfl⟩, by rw [ha0, BitVec.add_zero]; rfl⟩)
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
      (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
    refine hLw.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, hdm1, hrf1⟩, hff1⟩ => ?_
    -- 2. 0x250: mv s2, a3 (FIFO2 push w)
    have hpcC1 := EcdhRun.pc_eq_of_rel (pc := 0x250#32) hrel1 hpc1
    have hPush := ecdhRun_pushFifo_at (pc := 0x250#32) (fid := 2) (rs2 := .a3)
      hrel1 hdom1 him1 hpcC1 (by decide) (by decide) (by decide +kernel) (by decide)
      (by rw [hff1, hf2]; unfold bioFifoDepth; omega) (by decide)
    refine hPush.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨hks2, hsh2⟩ => ?_
    -- 3. 0x252..0x256: addi a0, 4; addi a2, -1; bnez a2, 0x24e
    let stepOps : List (Nat × Operation) :=
      [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a2 .a2 (.int64 (-1)))]
    let tlL : LeakTrace 32 :=
      [.fetch 0x252#32 2, .fetch 0x254#32 2, .fetch 0x256#32 2, .branch (decide (j ≠ 0))]
    have hpc2 : ks2.pc = pcAt 0#32 0x252 := by rw [hks2]; dsimp only [pcAt]; decide
    have hTl := EcdhRun.of_pure (L := tlL)
      (P := fun ms => ms.pc = (if j ≠ 0 then pcAt 0#32 0x24e else pcAt 0#32 0x258) ∧
        ms.data.regs.get .sp = ecdhSp0 ∧ ms.data.regs.get .a0 = ptr + 4#32 ∧
        ms.data.regs.get .a2 = BitVec.ofNat 32 j ∧ ms.data.dmem = ks₀.data.dmem)
      hrel2 hdom2 him2
        (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x252#32) hrel2 hpc2]; decide))
      (by rcases ks2 with ⟨⟨rf2, dm2, cs2⟩, pc2⟩; dsimp only at hpc2 hks2; subst hpc2
          have hdm2 : dm2 = ks₀.data.dmem := by
            rw [← hdm1]; exact congrArg (fun m => m.data.dmem) hks2
          have hrf2 : rf2 = ks₀.data.regs.set .a3 w := by
            rw [← hrf1]; exact congrArg (fun m => m.data.regs) hks2
          refine ecdh_aluBlock_step (off := 0x252) (byteLen := 4) stepOps
            (by decide) (by decide) (by decide) (by decide +kernel) ?_
          have ha2' : (evalAluOps rf2 stepOps).get .a2 = BitVec.ofNat 32 j := by
            rw [hrf2]; dsimp only [stepOps, evalAluOps, evalAluOp32]
            simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true, ha2]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add,
              show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
          have hbne : ((evalAluOps rf2 stepOps).get .a2 != (evalAluOps rf2 stepOps).get .x0) =
              decide (j ≠ 0) := by
            rw [ha2', RegFile.get_x0]
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          refine reloc_bne_step (off := 0x256) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -8)
            (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
            (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
            (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
          dsimp only; rw [hbne]
          have hpcNext : (if decide (j ≠ 0) = true then
              pcAt 0#32 (((0x256 : Nat) : Int) + (-8 : Int64).toInt).toNat else pcAt 0#32 (0x256 +
                2)) =
              (if j ≠ 0 then pcAt 0#32 0x24e else pcAt 0#32 0x258) := by
            by_cases hj0 : j ≠ 0
            · rw [ite_eq_left hj0, show decide (j ≠ 0) = true from decide_eq_true hj0]
              simp only [↓reduceIte]; dsimp only [pcAt]; decide
            · rw [ite_eq_right hj0, show decide (j ≠ 0) = false from decide_eq_false hj0]
              simp only [Bool.false_eq_true, ↓reduceIte]
          refine .done _ ⟨⟨hpcNext,
            by rw [hrf2]; dsimp only [stepOps, evalAluOps, evalAluOp32]
               simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp],
            by rw [hrf2]; dsimp only [stepOps, evalAluOps, evalAluOp32]
               simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
                 not_false_eq_true, ha0]; rfl,
            ha2', hdm2⟩, ?_⟩
          dsimp only [tlL, stepOps, aluBlockLeak, blockByteSize]
          simp only [List.cons_append, List.nil_append, BitVec.zero_add])
      (ecdhPureLeakOk_of_noStore (by dsimp only [tlL, fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by dsimp only [tlL] at h; simp at h))
      (fun ks h =>
        isValidEcdhPc_of_fast (by rw [h.1]; by_cases hj0 : j ≠ 0 <;> simp [hj0] <;> decide))
    refine hTl.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨⟨hpc3, hsp3, ha03, ha23, hdm3⟩, hff3⟩ => ?_
    have hf03 : sh3.fifos.get 0 = sh₀.fifos.get 0 := by
      rw [hff3, hsh2]; dsimp only; rw [Vec4.get_set_of_ne _ (by decide), hff1]
    have hf13 : sh3.fifos.get 1 = sh₀.fifos.get 1 := by
      rw [hff3, hsh2]; dsimp only; rw [Vec4.get_set_of_ne _ (by decide), hff1]
    have hf33 : sh3.fifos.get 3 = sh₀.fifos.get 3 := by
      rw [hff3, hsh2]; dsimp only; rw [Vec4.get_set_of_ne _ (by decide), hff1]
    have hf23 : (sh3.fifos.get 2).entries = prev ++ [w] := by
      rw [hff3, hsh2]; dsimp only; rw [Vec4.get_set_same, hff1, hf2, hrf1,
        RegFile.get_set_same _ (by decide)]
    cases j with
    | zero =>
      dsimp only [finEmitLoopPcsObs]
      simp only [show ¬((0 : Nat) ≠ 0) by decide, ↓reduceIte] at hpc3
      cases wr with | cons _ _ => cases hws | nil =>
      exact EcdhRun.refl hrel3 hdom3 him3 ⟨hpc3, hsp3, hf03, hf13, hf23, hf33, hdm3⟩
    | succ m =>
      rw [ite_eq_left (Nat.succ_ne_zero m)] at hpc3
      refine (ih (ptr := ptr + 4#32) (ws := wr) (prev := prev ++ [w])
        (R := Eq ((UInt32.ofBitVec w).At ptr) ⋆ R) (by omega) (by omega) (Nat.succ.inj hws)
        (by simp; omega) hrel3 hdom3 him3 hpc3 (isAligned32_add_const hpAl 4 (by decide))
        hsp3 ha03 ha23
          (by rw [hdm3]; dsimp only [wordsAt] at hmem; exact sep_of_ac (by ac_rfl) hmem)
        hf23).conseq fun ks4 sh4 ⟨hp4, hsp4, hf04, hf14, hf24, hf34, hdm4⟩ =>
        ⟨hp4, hsp4, hf04.trans hf03, hf14.trans hf13, by simpa [List.append_assoc] using hf24,
          hf34.trans hf33, hdm4.trans hdm3⟩

private theorem ecdh_emitClk_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {clkStart clkEnd : BitVec 30} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x25a) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (ha0 : ks₀.data.regs.get .a0 = (0#2 : BitVec 2) ++ clkEnd)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec ((0#2 : BitVec 2) ++
      clkStart)).At (ecdhSp0 + 8#32)) ⋆ R)
    (hf3 : (sh₀.fifos.get 3).entries = []) :
    let (pcs, obs) := ecdhEmitClkPcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x264 ∧
      sh₁.fifos.get 0 = sh₀.fifos.get 0 ∧ sh₁.fifos.get 1 = sh₀.fifos.get 1 ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
      (sh₁.fifos.get 3).entries = [(clkEnd - clkStart).zeroExtend 32] := by
  dsimp only [ecdhEmitClkPcsObs]
  let deltaOps : List (Nat × Operation) :=
    [(2, .SUB .a0 .a0 .a1), (2, .SLLI .a0 .a0 2), (2, .SRLI .a0 .a0 2)]
  let preL : LeakTrace 32 :=
    [.fetch 0x25a#32 2, .load (ecdhSp0 + 8#32) .W32,
     .fetch 0x25c#32 2, .fetch 0x25e#32 2, .fetch 0x260#32 2]
  have hDelta : ((((0#2 : BitVec 2) ++ clkEnd) - ((0#2 : BitVec 2) ++
    clkStart)) <<< 2).ushiftRight 2 =
      (clkEnd - clkStart).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    change (((((0#2 : BitVec 2) ++ clkEnd) - ((0#2 : BitVec 2) ++ clkStart)) <<< 2) >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
      BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_append, BitVec.toNat_append,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have h1 := clkEnd.isLt; have h2 := clkStart.isLt
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    omega
  have hPre := EcdhRun.of_pure (L := preL)
    (P := fun ms => ms.pc = pcAt 0#32 0x262 ∧
      ms.data.regs.get .a0 = (clkEnd - clkStart).zeroExtend 32)
    hrel₀ hdom₀ him₀
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x25a#32) hrel₀ hpc]; decide))
    (by rcases ks₀ with ⟨⟨rf0, dm0, cs0⟩, pc0⟩; dsimp only at hpc hsp ha0 hmem; subst hpc
        refine reloc_lw_off (pcOff := 0x25a) (sz := 2) (off := 8) (rd := .a1) (rs1 := .sp)
          (v := (0#2 : BitVec 2) ++ clkStart) (R := R)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
          (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
          (by rw [hsp]; exact hmem) (by rw [hsp]; exact ecdhSp0_off_aligned 8 (by decide)) ?_
        refine ecdh_aluBlock_step (off := 0x25c) (byteLen := 6) deltaOps
          (by decide) (by decide) (by decide) (by decide +kernel) ?_
        refine .done _ ⟨⟨rfl, by
          dsimp only [deltaOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, ha0]
          exact hDelta⟩, ?_⟩
        rw [hsp]; dsimp only [preL, deltaOps, aluBlockLeak, blockByteSize]
        simp only [List.cons_append, List.nil_append, BitVec.zero_add])
    (ecdhPureLeakOk_of_noStore (by dsimp only [preL, fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by dsimp only [preL] at h; simp at h))
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hPre.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, ha01⟩, hff1⟩ => ?_
  have hpcC1 := EcdhRun.pc_eq_of_rel (pc := 0x262#32) hrel1 hpc1
  have hPush := ecdhRun_pushFifo_at (pc := 0x262#32) (fid := 3) (rs2 := .a0)
    hrel1 hdom1 him1 hpcC1 (by decide) (by decide) (by decide +kernel) (by decide)
    (by rw [hff1, hf3]; decide) (by decide)
  refine hPush.conseq fun ks2 sh2 ⟨hks2, hsh2⟩ =>
    ⟨by rw [hks2]; dsimp only [pcAt]; decide,
     by rw [hsh2]; dsimp only; rw [Vec4.get_set_of_ne _ (by decide), hff1],
     by rw [hsh2]; dsimp only; rw [Vec4.get_set_of_ne _ (by decide), hff1],
     by rw [hsh2]; dsimp only; rw [Vec4.get_set_of_ne _ (by decide), hff1],
     by rw [hsh2]; dsimp only; rw [Vec4.get_set_same, hff1, hf3, ha01]; rfl⟩

/-! ## 4. Full Finalization (`0x01f6..0x0258`) & Complete Core-0 Driver (`ecdh_core0_full_exec`) -/

private theorem ecdhPureLeakOk_finDblPre : EcdhPureLeakOk finDblPreLeak := by
  unfold finDblPreLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_copy8 (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_copy8 (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_copyWLoop (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))

private theorem ecdhPureLeakOk_finDblPost : EcdhPureLeakOk finDblPostLeak := by
  unfold finDblPostLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_cmov8 (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_cmov8 (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_copy8 (by decide))

private theorem ecdhPureLeakOk_finFreeze : EcdhPureLeakOk finFreezeLeak := by
  unfold finFreezeLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_feFreezeBody _))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_lazyFoldAdd (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))

theorem ecdh_finalize_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {x y : Nat} {r0 r1 r2 w0 w4 savedT6 w10 w14 w1C : BitVec 32}
    {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {b0 b1 b2 kFe : Fe8} {R : Mem 32 → Prop}
    (hP : (AffPt.pt x y).onCurve) (hk : kFe.val < n256)
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x1f6) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hno : kFe.val ≠ n256 - 2 → Pt2Y.representsMont ⟨(S 0).val, (S 1).val, (S 2).val⟩
      (affScalarMul kFe.val (.pt x y)))
    (hyes : kFe.val = n256 - 2 →
      Pt2Y.representsMont ⟨b0.val, b1.val, b2.val⟩
        (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y)) ∧
      affAdd (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y))
        (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y)) = affScalarMul kFe.val (.pt x y))
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      ecdhHdrAt w0 w4 savedT6 0#32 w10 w14
        (if kFe.val = n256 - 2 then 0xffffffff#32 else 0#32) w1C ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let (pcs, obs) := ecdhFinalizePcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x258 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (outFe : Fe8) (Rf : Mem 32 → Prop),
        outFe.val = (p256ScalarMul kFe.val x y).1 ∧ outFe.val < p256 ∧
        (sh₁.fifos.get 2).entries = outFe.toList ∧
        (ks₁.data.dmem =⋆ Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆ Rf) := by
  dsimp only [ecdhFinalizePcsObs]
  generalize hdblPO : runDbl2yPcsObs ecdhSp0 0x20e#32 = dblPO
  generalize hsgL : safegcdInvPLeak ecdhSp0 (ecdhSp0 + 96#32) 0x0c50#32 0x232#32 = sgL
  generalize hm1PO : feMulPcsObs ecdhSp0 (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x100#32) (ecdhSp0 +
    0x100#32) 0x23a#32 = m1PO
  generalize hm2PO : feMulPcsObs ecdhSp0 (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x240#32) (ecdhSp0 +
    0x20#32) 0x242#32 = m2PO
  simp only [List.append_assoc]
  let dblFlag : Bool := decide (kFe.val = n256 - 2)
  have hdblEq : (if kFe.val = n256 - 2 then 0xffffffff#32 else 0#32) =
      (if dblFlag then 0xffffffff#32 else 0#32) := by
    dsimp only [dblFlag]; by_cases h : kFe.val = n256 - 2 <;> simp [h]
  rw [hdblEq] at hmem
  -- 1. 0x1f6..0x20e: finDblPre_pure + run_dbl_2y
  let S1 : Fin 9 → Fe8 := fun i =>
    match i.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => S 0 | 4 => S 2 | _ => S i
  have hPre := EcdhRun.of_pure (L := finDblPreLeak)
    (P := fun ms => ms.pc = pcAt 0#32 0x2d0 ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      ms.data.regs.get .ra = 0x20e#32 ∧
      (ms.data.dmem =⋆ slots9At ecdhSp0 S1 ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
        fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
        (feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
         ecdhHdrAt w0 w4 savedT6 0#32 w10 w14 (if dblFlag then 0xffffffff#32 else 0#32) w1C ⋆
         tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)))
    hrel₀ hdom₀ him₀
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x1f6#32) hrel₀ hpc]; decide))
    (by rcases ks₀ with ⟨d0, pc0⟩; dsimp only at hpc hsp hmem; subst hpc
        exact finDblPre_pure hsp (sep_of_ac (by ac_rfl) hmem))
    ecdhPureLeakOk_finDblPre (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hPre.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, hsp1, hra1, hdm1⟩, hff1⟩ => ?_
  let RroDbl : Mem 32 → Prop :=
    fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c10#32 constR2ModPFe8 ⋆
    fe8At 0x0c30#32 constE0MontFe8 ⋆ fe8At 0x0c50#32 constE0FinFe8 ⋆
    hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
    hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
    hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
    hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R
  have hDbl := ecdh_runDbl2y_exec (sp0 := ecdhSp0) (oldRa := r0) (oldOut := r1) (oldA := r2)
    (oldSlot0 := w0) (oldSlot4 := w4) (S := S1)
    (R := Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec (if dblFlag then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 24#32)) ⋆
      Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
      tbl4At T ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ RroDbl)
    hrel1 hdom1 him1 hpc1 ecdhSp0_aligned ecdhSp0_rng
    (isValidEcdhPc_of_fast (by rw [hra1]; decide)) hsp1
    (by
      unfold ecdhHdrAt ecdhRodataAt at hdm1
      dsimp only [RroDbl]
      exact sep_of_ac (by ac_rfl) hdm1)
    (by rw [hff1, hf0]) (by rw [hff1, hf1])
  rw [hra1, hdblPO] at hDbl
  refine hDbl.trans fun c2 sh2 ks2 hrel2 hdom2 him2
      ⟨hpc2, hsp2, _, hf02, hf12, hf22, hf32, S2, r0_2, r1_2, r2_2, w0_2, hS2, hdm2⟩ => ?_
  have hpc20e : ks2.pc = pcAt 0#32 0x20e := by rw [hpc2]; unfold pcAt; decide
  -- 2. 0x20e..0x226: finDblPost_pure
  let finX : Fe8 := if dblFlag then S2 0 else S2 3
  let finZ : Fe8 := if dblFlag then S2 2 else S2 4
  let S3 : Fin 9 → Fe8 := fun i => match i.val with | 0 => finX | 2 => finZ | _ => S2 i
  let Rpost : Mem 32 → Prop :=
    feMulFrameAt ecdhSp0 r0_2 r1_2 r2_2 ⋆ Eq ((UInt32.ofBitVec w0_2).At ecdhSp0) ⋆
    Eq ((UInt32.ofBitVec 0x20e#32).At (ecdhSp0 + 4#32)) ⋆
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆
    Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
    Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    tbl4At T ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
    fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R
  have hPost := EcdhRun.of_pure (L := finDblPostLeak)
    (P := fun ms => ms.pc = pcAt 0#32 0x226 ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      (ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec (if dblFlag then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 24#32)) ⋆
        slots9At ecdhSp0 S3 ⋆ fe8At (ecdhSp0 + 0x240#32) finX ⋆ Rpost))
    hrel2 hdom2 him2
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x20e#32) hrel2 hpc20e]; decide))
    (by rcases ks2 with ⟨d2, pc2⟩; dsimp only at hpc20e hsp2 hdm2; subst hpc20e
        exact finDblPost_pure (dblFlag := dblFlag) (S := S2) (b0 := b0) (R := Rpost) hsp2 (by
          dsimp only [RroDbl] at hdm2; dsimp only [Rpost]; unfold ecdhRodataAt
          exact sep_of_ac (by ac_rfl) hdm2))
    ecdhPureLeakOk_finDblPost (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hPost.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨⟨hpc3, hsp3, hdm3⟩, hff3⟩ => ?_
  -- Establish Pt2Y.representsMont ⟨finX, finY, finZ⟩ (affScalarMul kFe.val (.pt x y))
  have hS2_34 : (S2 3).val % p256 = (S 0).val % p256 ∧ (S2 4).val % p256 = (S 2).val % p256 := by
    have h3 := hS2 3; have h4 := hS2 4
    rw [evalBc9Mont_unchanged_fin bcDbl2yProg _ 3 (by decide)] at h3
    rw [evalBc9Mont_unchanged_fin bcDbl2yProg _ 4 (by decide)] at h4
    exact ⟨h3, h4⟩
  have hFinRep : ∃ finY : Fe8,
      Pt2Y.representsMont ⟨finX.val, finY.val, finZ.val⟩ (affScalarMul kFe.val (.pt x y)) := by
    by_cases hkEq : kFe.val = n256 - 2
    · have hdf : dblFlag = true := decide_eq_true hkEq
      obtain ⟨hRrep, h2Req⟩ := hyes hkEq
      have hDblRep := pt2Y_representsMont_dbl (S := fun i => (S1 i).val)
        (S' := fun i => (S2 i).val) (affScalarMul_onCurve _ hP) hRrep hS2
      rw [h2Req] at hDblRep
      refine ⟨S2 1, ?_⟩
      simpa only [finX, finZ, hdf, ↓reduceIte] using hDblRep
    · have hdf : dblFlag = false := decide_eq_false hkEq
      refine ⟨S 1, ?_⟩
      dsimp only [finX, finZ]; rw [hdf]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact pt2Y_representsMont_congr (P := ⟨(S 0).val, (S 1).val, (S 2).val⟩)
        (Q := ⟨(S2 3).val, (S 1).val, (S2 4).val⟩) hS2_34.1.symm rfl hS2_34.2.symm (hno hkEq)
  obtain ⟨finY, hFinRep⟩ := hFinRep
  -- 3. 0x226..0x232: SafeGCD #2 (inG = S3 2 = finZ, e0 = const_e0_fin)
  have hA1 := ecdhRun_aluBlock_at (off := 0x226) (byteLen := 2) [(2, .ADDI .a1 .sp (.int64 0x60))]
    hrel3 hdom3 him3 hpc3 (by decide) (by decide)
    (by simp [aluBlockLeak, fetchPcsOfLeak, BitVec.zero_add]; decide)
    rfl (by decide) (by decide) (by decide +kernel)
  have hfp226 : fetchPcsOfLeak (aluBlockLeak 0#32 0x226 [(2, .ADDI .a1 .sp (.int64 0x60))]) =
    [0x226#32] := rfl
  have hob226 : obsTraceOfLeak (aluBlockLeak 0#32 0x226 [(2, .ADDI .a1 .sp (.int64 0x60))]) =
    [mkStepObs 0x226#32] := rfl
  dsimp only at hA1; rw [hfp226, hob226] at hA1
  refine hA1.trans fun c4 sh4 ks4 hrel4 hdom4 him4 ⟨hpc4, hdm4, hrf4, hff4⟩ => ?_
  have hAu := ecdhRun_auipc_addi_at (off := 0x228) (rd := .a2) (hi := 1) (lo := -1496)
    (addr := 0x0c50#32) hrel4 hdom4 him4 hpc4 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  refine hAu.trans fun c5 sh5 ks5 hrel5 hdom5 him5 ⟨hpc5, hdm5, hrf5, hff5⟩ => ?_
  have hJal := ecdhRun_jal_at (off := 0x230) (sz := 2) (target := 0x324) (delta := 0xf4)
    hrel5 hdom5 him5 hpc5 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine hJal.trans fun c6 sh6 ks6 hrel6 hdom6 him6 ⟨hpc6, hdm6, hrf6, hff6⟩ => ?_
  have hra6 : ks6.data.regs.get .ra = 0x232#32 := by
    rw [hrf6, RegFile.get_set_same _ (by decide)]
  let RroFin : Mem 32 → Prop :=
    fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c10#32 constR2ModPFe8 ⋆
    fe8At 0x0c30#32 constE0MontFe8 ⋆
    hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
    hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
    hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
    hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
    hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R
  let Rsg : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec r1_2).At (ecdhSp0 - 12#32)) ⋆
    Eq ((UInt32.ofBitVec r2_2).At (ecdhSp0 - 8#32)) ⋆
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
    Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    tbl4At T ⋆ fe8At (ecdhSp0 + 0x240#32) finX ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
    fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ RroFin
  have hSg := ecdh_safegcdInvP_exec (inGPtr := ecdhSp0 + 96#32) (e0Ptr := 0x0c50#32)
    (oldDsRa := r0_2) (old0 := w0_2) (old4 := 0x20e#32) (old12 := 0#32)
    (old24 := if dblFlag then 0xffffffff#32 else 0#32)
    (inG := finZ) (e0 := constE0FinFe8) (S := S3) (R := Rsg)
    hrel6 hdom6 him6 hpc6 (by decide) (Or.inr ⟨rfl, rfl⟩)
    (isValidEcdhPc_of_fast (by rw [hra6]; decide))
    (by rw [hrf6, RegFile.get_set_of_ne _ (by decide), hrf5,
          RegFile.get_set_of_ne _ (by decide), hrf4]
        dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp3])
    (by rw [hrf6, RegFile.get_set_of_ne _ (by decide), hrf5,
          RegFile.get_set_of_ne _ (by decide), hrf4]
        dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp3]; rfl)
    (by rw [hrf6, RegFile.get_set_of_ne _ (by decide), hrf5, RegFile.get_set_same _ (by decide)])
    (by rw [hdm6, hdm5, hdm4]; dsimp only [Rpost] at hdm3
        unfold feMulFrameAt ecdhRodataAt at hdm3; dsimp only [Rsg, RroFin]
        exact sep_of_ac (by ac_rfl) hdm3)
  rw [hra6, hsgL] at hSg
  refine hSg.trans fun c7 sh7 ks7 hrel7 hdom7 him7
      ⟨hpc7, hsp7, _, hff7, dFe, S4, w0_7, w4_7, w24_7, dsRa_7, hS4_7, hdNz, hdZ, hdm7⟩ => ?_
  have hpc232 : ks7.pc = pcAt 0#32 0x232 := by rw [hpc7]; unfold pcAt; decide
  -- 4. 0x232..0x23a: fe_mul S0 := S7 * S7 (d^2)
  let m1Ops : List (Nat × Operation) :=
    [(2, .ADDI .a0 .sp (.int64 0x20)), (2, .ADDI .a1 .sp (.int64 0x100)),
     (2, .ADD .a2 .x0 .a1)]
  have hM1Pre := ecdhRun_aluBlock_at (off := 0x232) (byteLen := 6) m1Ops
    hrel7 hdom7 him7 hpc232 (by decide) (by decide)
    (by dsimp only [m1Ops, aluBlockLeak, fetchPcsOfLeak]; decide +kernel)
    rfl (by decide) (by decide) (by decide +kernel)
  have hfp232 : fetchPcsOfLeak (aluBlockLeak 0#32 0x232 m1Ops) = [0x232#32, 0x234#32, 0x236#32] :=
    rfl
  have hob232 : obsTraceOfLeak (aluBlockLeak 0#32 0x232 m1Ops) =
      [mkStepObs 0x232#32, mkStepObs 0x234#32, mkStepObs 0x236#32] := rfl
  dsimp only at hM1Pre; rw [hfp232, hob232] at hM1Pre
  refine hM1Pre.trans fun c8 sh8 ks8 hrel8 hdom8 him8 ⟨hpc8, hdm8, hrf8, hff8⟩ => ?_
  have hJalM1 := ecdhRun_jal_at (off := 0x238) (sz := 2) (target := 0x3c2) (delta := 0x18a)
    hrel8 hdom8 him8 hpc8 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine hJalM1.trans fun c9 sh9 ks9 hrel9 hdom9 him9 ⟨hpc9, hdm9, hrf9, hff9⟩ => ?_
  have hra9 : ks9.data.regs.get .ra = 0x23a#32 := by
    rw [hrf9, RegFile.get_set_same _ (by decide)]
  let Rm1 : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec w0_7).At ecdhSp0) ⋆ Eq ((UInt32.ofBitVec w4_7).At (ecdhSp0 + 4#32)) ⋆
    Eq ((UInt32.ofBitVec 0x232#32).At (ecdhSp0 + 12#32)) ⋆
    Eq ((UInt32.ofBitVec w24_7).At (ecdhSp0 + 24#32)) ⋆
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
    Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    fe8At (ecdhSp0 + 0x40#32) (S4 1) ⋆ fe8At (ecdhSp0 + 0x60#32) (S4 2) ⋆
    fe8At (ecdhSp0 + 0x80#32) (S4 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S4 4) ⋆
    fe8At (ecdhSp0 + 0xc0#32) (S4 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S4 6) ⋆
    fe8At (ecdhSp0 + 0x100#32) dFe ⋆ fe8At (ecdhSp0 + 0x120#32) (S4 8) ⋆
    tbl4At T ⋆ fe8At (ecdhSp0 + 0x240#32) finX ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
    fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
    fe8At 0x0c50#32 constE0FinFe8 ⋆ RroFin
  have hdRead : ∀ (F : Mem 32 → Prop) (dm : Mem 32),
      (dm =⋆ F ⋆ (fe8At (ecdhSp0 + 0x20#32) (S4 0) ⋆ Rm1)) →
      Fe8Readable dm (ecdhSp0 + 0x100#32) dFe := fun F dm h => by
    dsimp only [Rm1] at h
    exact fe8Readable_of_sep (R := F ⋆ fe8At (ecdhSp0 + 0x20#32) (S4 0) ⋆
      Eq ((UInt32.ofBitVec w0_7).At ecdhSp0) ⋆ Eq ((UInt32.ofBitVec w4_7).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec 0x232#32).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w24_7).At (ecdhSp0 + 24#32)) ⋆
      Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
      fe8At (ecdhSp0 + 0x40#32) (S4 1) ⋆ fe8At (ecdhSp0 + 0x60#32) (S4 2) ⋆
      fe8At (ecdhSp0 + 0x80#32) (S4 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S4 4) ⋆
      fe8At (ecdhSp0 + 0xc0#32) (S4 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S4 6) ⋆
      fe8At (ecdhSp0 + 0x120#32) (S4 8) ⋆ tbl4At T ⋆ fe8At (ecdhSp0 + 0x240#32) finX ⋆
      fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
      fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ fe8At 0x0c50#32 constE0FinFe8 ⋆ RroFin)
      (sep_of_ac (by ac_rfl) h)
  have hMul1 := ecdh_feMul_exec (sp0 := ecdhSp0) (oldRa := dsRa_7) (oldOut := r1_2) (oldA := r2_2)
    (outPtr := ecdhSp0 + 0x20#32) (aPtr := ecdhSp0 + 0x100#32) (bPtr := ecdhSp0 + 0x100#32)
    (a := dFe) (b := dFe) (old := S4 0) (R := Rm1)
    hrel9 hdom9 him9 hpc9 ecdhSp0_aligned ecdhSp0_sub16_rng (by decide) (by decide)
    (by decide) (by decide) (isValidEcdhPc_of_fast (by rw [hra9]; decide))
    (by rw [hrf9, RegFile.get_set_of_ne _ (by decide), hrf8]
        dsimp only [m1Ops, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp7])
    (by rw [hrf9, RegFile.get_set_of_ne _ (by decide), hrf8]
        dsimp only [m1Ops, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, hsp7]; rfl)
    (by rw [hrf9, RegFile.get_set_of_ne _ (by decide), hrf8]
        dsimp only [m1Ops, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, hsp7]; rfl)
    (by rw [hrf9, RegFile.get_set_of_ne _ (by decide), hrf8]
        dsimp only [m1Ops, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add,
          ne_eq, reduceCtorEq, not_false_eq_true, hsp7]; rfl)
    (by rw [hdm9, hdm8]; rw [slots9At_eq] at hdm7; rw [hS4_7] at hdm7
        unfold feMulFrameAt; dsimp only [Rsg] at hdm7; dsimp only [Rm1]
        exact sep_of_ac (by ac_rfl) hdm7)
    hdRead hdRead
    (by rw [hff9, hff8, hff7, hff6, hff5, hff4, hff3, hf02])
    (by rw [hff9, hff8, hff7, hff6, hff5, hff4, hff3, hf12])
  rw [hra9, hm1PO] at hMul1
  refine hMul1.trans fun c10 sh10 ks10 hrel10 hdom10 him10
      ⟨hpc10, hsp10, _, _, hf010, hf110, hf210, hf310, t1, ht1Mod, hdm10⟩ => ?_
  have hpc23a : ks10.pc = pcAt 0#32 0x23a := by rw [hpc10]; unfold pcAt; decide
  -- 5. 0x23a..0x242: fe_mul S0 := b0 (finX) * S0 (t1)
  let m2Ops : List (Nat × Operation) :=
    [(2, .ADDI .a0 .sp (.int64 0x20)), (2, .ADDI .a1 .sp (.int64 0x240)),
     (2, .ADDI .a2 .sp (.int64 0x20))]
  have hM2Pre := ecdhRun_aluBlock_at (off := 0x23a) (byteLen := 6) m2Ops
    hrel10 hdom10 him10 hpc23a (by decide) (by decide)
    (by dsimp only [m2Ops, aluBlockLeak, fetchPcsOfLeak]; decide +kernel)
    rfl (by decide) (by decide) (by decide +kernel)
  have hfp23a : fetchPcsOfLeak (aluBlockLeak 0#32 0x23a m2Ops) = [0x23a#32, 0x23c#32, 0x23e#32] :=
    rfl
  have hob23a : obsTraceOfLeak (aluBlockLeak 0#32 0x23a m2Ops) =
      [mkStepObs 0x23a#32, mkStepObs 0x23c#32, mkStepObs 0x23e#32] := rfl
  dsimp only at hM2Pre; rw [hfp23a, hob23a] at hM2Pre
  refine hM2Pre.trans fun c11 sh11 ks11 hrel11 hdom11 him11 ⟨hpc11, hdm11, hrf11, hff11⟩ => ?_
  have hJalM2 := ecdhRun_jal_at (off := 0x240) (sz := 2) (target := 0x3c2) (delta := 0x182)
    hrel11 hdom11 him11 hpc11 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine hJalM2.trans fun c12 sh12 ks12 hrel12 hdom12 him12 ⟨hpc12, hdm12, hrf12, hff12⟩ => ?_
  have hra12 : ks12.data.regs.get .ra = 0x242#32 := by
    rw [hrf12, RegFile.get_set_same _ (by decide)]
  have hfinXRead : ∀ (F : Mem 32 → Prop) (dm : Mem 32),
      (dm =⋆ F ⋆ (fe8At (ecdhSp0 + 0x20#32) t1 ⋆ Rm1)) →
      Fe8Readable dm (ecdhSp0 + 0x240#32) finX := fun F dm h => by
    dsimp only [Rm1] at h
    exact fe8Readable_of_sep (R := F ⋆ fe8At (ecdhSp0 + 0x20#32) t1 ⋆
      Eq ((UInt32.ofBitVec w0_7).At ecdhSp0) ⋆ Eq ((UInt32.ofBitVec w4_7).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec 0x232#32).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w24_7).At (ecdhSp0 + 24#32)) ⋆
      Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
      fe8At (ecdhSp0 + 0x40#32) (S4 1) ⋆ fe8At (ecdhSp0 + 0x60#32) (S4 2) ⋆
      fe8At (ecdhSp0 + 0x80#32) (S4 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S4 4) ⋆
      fe8At (ecdhSp0 + 0xc0#32) (S4 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S4 6) ⋆
      fe8At (ecdhSp0 + 0x100#32) dFe ⋆ fe8At (ecdhSp0 + 0x120#32) (S4 8) ⋆
      tbl4At T ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
      fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ fe8At 0x0c50#32 constE0FinFe8 ⋆ RroFin)
      (sep_of_ac (by ac_rfl) h)
  have ht1Read : ∀ (F : Mem 32 → Prop) (dm : Mem 32),
      (dm =⋆ F ⋆ (fe8At (ecdhSp0 + 0x20#32) t1 ⋆ Rm1)) →
      Fe8Readable dm (ecdhSp0 + 0x20#32) t1 := fun F dm h =>
    fe8Readable_of_sep (R := F ⋆ Rm1) (sep_of_ac (by ac_rfl) h)
  have hMul2 := ecdh_feMul_exec (sp0 := ecdhSp0) (oldRa := 0x23a#32)
    (oldOut := ecdhSp0 + 0x20#32) (oldA := ecdhSp0 + 0x100#32)
    (outPtr := ecdhSp0 + 0x20#32) (aPtr := ecdhSp0 + 0x240#32) (bPtr := ecdhSp0 + 0x20#32)
    (a := finX) (b := t1) (old := t1) (R := Rm1)
    hrel12 hdom12 him12 hpc12 ecdhSp0_aligned ecdhSp0_sub16_rng (by decide) (by decide)
    (by decide) (by decide) (isValidEcdhPc_of_fast (by rw [hra12]; decide))
    (by rw [hrf12, RegFile.get_set_of_ne _ (by decide), hrf11]
        dsimp only [m2Ops, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp10])
    (by rw [hrf12, RegFile.get_set_of_ne _ (by decide), hrf11]
        dsimp only [m2Ops, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, hsp10]; rfl)
    (by rw [hrf12, RegFile.get_set_of_ne _ (by decide), hrf11]
        dsimp only [m2Ops, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, hsp10]; rfl)
    (by rw [hrf12, RegFile.get_set_of_ne _ (by decide), hrf11]
        dsimp only [m2Ops, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, hsp10]; rfl)
    (by rw [hdm12, hdm11]; exact hdm10) hfinXRead ht1Read
    (by rw [hff12, hff11, hf010]) (by rw [hff12, hff11, hf110])
  rw [hra12, hm2PO] at hMul2
  refine hMul2.trans fun c13 sh13 ks13 hrel13 hdom13 him13
      ⟨hpc13, hsp13, _, _, hf013, hf113, hf213, hf313, t2, ht2Mod, hdm13⟩ => ?_
  have hpc242 : ks13.pc = pcAt 0#32 0x242 := by rw [hpc13]; unfold pcAt; decide
  -- 6. 0x242..0x24e: fe_freeze + loop setup
  have hFrz := EcdhRun.of_pure (L := finFreezeLeak)
    (P := fun ms => ms.pc = pcAt 0#32 0x24e ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      ms.data.regs.get .a0 = ecdhSp0 + 0x20#32 ∧ ms.data.regs.get .a2 = 8#32 ∧
      ∃ outFe : Fe8, outFe.val = t2.val % p256 ∧ outFe.val < p256 ∧
        (ms.data.dmem =⋆ fe8At (ecdhSp0 + 0x20#32) outFe ⋆
          (feMulFrameAt ecdhSp0 0x242#32 (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x240#32) ⋆ Rm1)))
    hrel13 hdom13 him13
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x242#32) hrel13 hpc242]; decide))
    (by rcases ks13 with ⟨d13, pc13⟩; dsimp only at hpc242 hsp13 hdm13; subst hpc242
        exact finFreeze_pure hsp13 (sep_of_ac (by ac_rfl) hdm13))
    ecdhPureLeakOk_finFreeze (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hFrz.trans fun c14 sh14 ks14 hrel14 hdom14 him14
      ⟨⟨hpc14, hsp14, ha014, ha214, outFe, houtVal, houtLt, hdm14⟩, hff14⟩ => ?_
  -- 7. 0x24e..0x258: 8-word FIFO2 emit loop
  have hEmit := finEmitLoop_exec 8 (ptr := ecdhSp0 + 0x20#32) (ws := outFe.toList) (prev := [])
    (R := feMulFrameAt ecdhSp0 0x242#32 (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x240#32) ⋆ Rm1)
    (by decide) (by decide) rfl (by decide) hrel14 hdom14 him14 hpc14 (by decide)
    hsp14 ha014 ha214 (by rw [← fe8At_eq_wordsAt]; exact hdm14)
    (by rw [hff14, hf213, hff12, hff11, hf210, hff9, hff8, hff7, hff6, hff5, hff4, hff3, hf22,
          hff1, hf2])
  have he0Fin : constE0FinFe8.val = constE0Fin := by decide
  have houtFinal : outFe.val = (p256ScalarMul kFe.val x y).1 :=
    finalize_x_eq_p256ScalarMul hk hP hFinRep (by simpa [he0Fin] using hdNz) hdZ
      (by rw [ht1Mod]; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)).symm)
      (by rw [ht2Mod]; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)).symm) houtVal
  refine hEmit.conseq fun ks15 sh15 ⟨hpc15, hsp15, hf015, hf115, hf215, hf315, hdm15⟩ =>
    ⟨hpc15, hsp15, by rw [hf015, hff14, hf013], by rw [hf115, hff14, hf113],
      by rw [hf315, hff14, hf313, hff12, hff11, hf310, hff9, hff8, hff7, hff6, hff5, hff4, hff3,
          hf32, hff1],
      outFe,
      (fe8At (ecdhSp0 + 0x20#32) outFe ⋆
       feMulFrameAt ecdhSp0 0x242#32 (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x240#32) ⋆
       Eq ((UInt32.ofBitVec w0_7).At ecdhSp0) ⋆ Eq ((UInt32.ofBitVec w4_7).At (ecdhSp0 + 4#32)) ⋆
       Eq ((UInt32.ofBitVec 0x232#32).At (ecdhSp0 + 12#32)) ⋆
       Eq ((UInt32.ofBitVec w24_7).At (ecdhSp0 + 24#32)) ⋆
       Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
       Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
       Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
       fe8At (ecdhSp0 + 0x40#32) (S4 1) ⋆ fe8At (ecdhSp0 + 0x60#32) (S4 2) ⋆
       fe8At (ecdhSp0 + 0x80#32) (S4 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S4 4) ⋆
       fe8At (ecdhSp0 + 0xc0#32) (S4 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S4 6) ⋆
       fe8At (ecdhSp0 + 0x100#32) dFe ⋆ fe8At (ecdhSp0 + 0x120#32) (S4 8) ⋆
       tbl4At T ⋆ fe8At (ecdhSp0 + 0x240#32) finX ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
       fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
       fe8At 0x0c50#32 constE0FinFe8 ⋆ RroFin),
      houtFinal, houtLt, by simpa using hf215, by
        rw [hdm15]; dsimp only [Rm1] at hdm14; exact sep_of_ac (by ac_rfl) hdm14⟩

private theorem fe8_val_eq_evalWords32 (x : Fe8) : x.val = evalWords32 x.toList := by
  rcases x with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
  unfold Fe8.val Fe8.toList
  simp only [evalWords32_cons, evalWords32_nil]
  omega

/-- **Complete Core-0 Execution Theorem (`ecdh_core0_full_exec`):**
From any valid Core-0 initial state (`pc = 0#32`, `trapped = false`, `pendingWb = none`,
`EcdhImemLoaded`, `FIFO0 = ks`, `FIFO1 = xs`, `FIFO2 = ys`, `FIFO3 = []`) with on-curve
`P = (x, y)` of order `n256` and `0 ≤ k < n256`, executes `p256_ecdh_1core` to clean halt trap
at `pc = 0x0264#32` in exact constant-time `ecdhFullPcs`/`ecdhFullObs`, draining `FIFO0..2`,
emitting canonical `(p256ScalarMul k x y).1` (8 LE words) to `FIFO2` and exact 30-bit hardware
cycle delta `(clkEnd - clkStart).zeroExtend 32` to `FIFO3`. -/
theorem ecdh_core0_full_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks xs ys : List (BitVec 32)} {clks : List (BitVec 30)}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : EcdhImemLoaded sh₀.imems)
    (hK : ks.length = 8) (hX : xs.length = 8) (hY : ys.length = 8)
    (hkLt : evalWords32 ks < n256)
    (hP : (AffPt.pt (evalWords32 xs) (evalWords32 ys)).onCurve)
    (hOrd : affScalarMul n256 (.pt (evalWords32 xs) (evalWords32 ys)) = .inf)
    (hf0 : (sh₀.fifos.get 0).entries = ks) (hf1 : (sh₀.fifos.get 1).entries = xs)
    (hf2 : (sh₀.fifos.get 2).entries = ys) (hf3 : (sh₀.fifos.get 3).entries = [])
    (hcl : clks.length = ecdhFullPcs.length) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ops : List BioIoOp) (outFe : Fe8),
      EcdhFullExec c₀ sh₀ clks c' sh' ops ecdhFullPcs ecdhFullObs ∧
      c'.trapped = true ∧ c'.pc = 0x0264#32 ∧ EcdhImemLoaded sh'.imems ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = outFe.toList ∧
      outFe.val = (p256ScalarMul (evalWords32 ks) (evalWords32 xs) (evalWords32 ys)).1 ∧
      outFe.val < p256 ∧
      (sh'.fifos.get 3).entries =
        [(clks.getD ecdhClkEndIdx 0#30 - clks.getD ecdhClkStartIdx 0#30).zeroExtend 32] ∧
      sh'.gpio = sh₀.gpio ∧ sh'.eventBits = sh₀.eventBits ∧
      sh'.fifoEvents = sh₀.fifoEvents ∧ sh'.filter = sh₀.filter ∧ sh'.irqCfg = sh₀.irqCfg := by
  -- 1. Build initial Kraken state and unpack .rodata + 180-word stack
  obtain ⟨ks₀, pad8, stack180, hrel₀, hdom₀, _, hstLen, hpc₀, hdm₀⟩ :=
    ecdhInitKrakenState hnt hnp hpc him
  rw [ecdhRodataWords_eq_rodataAt] at hdm₀
  obtain ⟨r0, r1, r2, pad3, w0, w4, w8, wC, w10, w14, w18, w1C, S0, T0, b0, b1, b2, k0, hstk⟩ :=
    ecdhStack180_unpack hstLen
  rw [hstk] at hdm₀
  let Rpad : Mem 32 → Prop :=
    wordsAt 0x0d10#32 pad8 ⋆ Eq ((UInt32.ofBitVec pad3).At (ecdhSp0 - 4#32))
  -- 2. Split clks across [pro | clkStart | mid | clkEnd | emit | clkHalt]
  let pPro := ecdhProloguePcsObs.1
  let pMid :=
    ecdhIngestPcsObs.1 ++ ecdhPrecompPcsObs.1 ++ ecdhMainLoopPcsObs.1 ++ ecdhFinalizePcsObs.1
  let pEmit := ecdhEmitClkPcsObs.1
  have hProLen : pPro.length = 3 := by decide
  have hFullEq : ecdhFullPcs = pPro ++ [0x0a#32] ++ pMid ++ [0x258#32] ++ pEmit ++ [0x264#32] := by
    unfold ecdhFullPcs pPro pMid pEmit; simp only [List.append_assoc]
  have hObsEq : ecdhFullObs =
      ecdhProloguePcsObs.2 ++ [mkStepObs 0x0a#32] ++
      (ecdhIngestPcsObs.2 ++ ecdhPrecompPcsObs.2 ++ ecdhMainLoopPcsObs.2 ++ ecdhFinalizePcsObs.2) ++
      [mkStepObs 0x258#32] ++ ecdhEmitClkPcsObs.2 ++
      [{ pc := 0x0264#32, memAccess := none, status := some .trapped }] := by
    unfold ecdhFullObs; simp only [List.append_assoc]
  have hclSplit : ∃ (cPro cMid cEmit : List (BitVec 30)) (clkStart clkEnd clkHalt : BitVec 30),
      clks = cPro ++ [clkStart] ++ cMid ++ [clkEnd] ++ cEmit ++ [clkHalt] ∧
      cPro.length = pPro.length ∧ cMid.length = pMid.length ∧ cEmit.length = pEmit.length ∧
      clkStart = clks.getD ecdhClkStartIdx 0#30 ∧ clkEnd = clks.getD ecdhClkEndIdx 0#30 := by
    have hsplit : ∀ (xs : List (BitVec 30)) (a b c : Nat),
        xs.length = a + 1 + b + 1 + c + 1 →
        ∃ (x1 x2 x3 : List (BitVec 30)) (s e h : BitVec 30),
          xs = x1 ++ [s] ++ x2 ++ [e] ++ x3 ++ [h] ∧
          x1.length = a ∧ x2.length = b ∧ x3.length = c ∧
          s = xs.getD a 0#30 ∧ e = xs.getD (a + 1 + b) 0#30 := by
      intro xs a b c hlen
      let x1 := xs.take a
      let r1 := xs.drop a
      have hr1 : r1.length = 1 + b + 1 + c + 1 := by simp [r1, hlen]; omega
      rcases hr1c : r1 with _ | ⟨s, r1'⟩; · simp [hr1c] at hr1
      have hr1' : r1'.length = b + 1 + c + 1 := by simp [hr1c] at hr1; omega
      let x2 := r1'.take b
      let r2 := r1'.drop b
      have hr2 : r2.length = 1 + c + 1 := by simp [r2, hr1']; omega
      rcases hr2c : r2 with _ | ⟨e, r2'⟩; · simp [hr2c] at hr2
      have hr2' : r2'.length = c + 1 := by simp [hr2c] at hr2; omega
      let x3 := r2'.take c
      let r3 := r2'.drop c
      have hr3 : r3.length = 1 := by simp [r3, hr2']
      rcases hr3c : r3 with _ | ⟨h, r3'⟩; · simp [hr3c] at hr3
      cases r3' with | cons _ _ => simp [hr3c] at hr3 | nil =>
      have hcat : xs = x1 ++ [s] ++ x2 ++ [e] ++ x3 ++ [h] := by
        have h1 : xs = x1 ++ r1 := (List.take_append_drop a xs).symm
        have h2 : r1' = x2 ++ r2 := (List.take_append_drop b r1').symm
        have h3 : r2' = x3 ++ r3 := (List.take_append_drop c r2').symm
        rw [h1, hr1c, h2, hr2c, h3, hr3c]; simp [List.append_assoc]
      have hx1 : x1.length = a := by simp [x1, hlen]; omega
      have hx2 : x2.length = b := by simp [x2, hr1']; omega
      have hx3 : x3.length = c := by simp [x3, hr2']
      refine ⟨x1, x2, x3, s, e, h, hcat, hx1, hx2, hx3, ?_, ?_⟩
      · conv => rhs; rw [hcat]
        simp only [List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hx1, Nat.sub_self]
        rfl
      · conv => rhs; rw [hcat]
        have hlen12 : (x1 ++ [s] ++ x2).length = a + 1 + b := by
          rw [List.length_append, List.length_append, List.length_singleton, hx1, hx2]
        simp only [List.getD_eq_getElem?_getD]
        rw [show x1 ++ [s] ++ x2 ++ [e] ++ x3 ++ [h] = (x1 ++ [s] ++ x2) ++ (e :: (x3 ++ [h])) by
              simp [List.append_assoc],
          List.getElem?_append_right (by omega), hlen12, Nat.sub_self]
        rfl
    have hcl' : clks.length = pPro.length + 1 + pMid.length + 1 + pEmit.length + 1 := by
      rw [hcl, hFullEq]; simp only [List.length_append, List.length_singleton]
    obtain ⟨cPro, cMid, cEmit, clkStart, clkEnd, clkHalt, heq, h1, h2, h3, hs, he⟩ :=
      hsplit clks pPro.length pMid.length pEmit.length hcl'
    refine ⟨cPro, cMid, cEmit, clkStart, clkEnd, clkHalt, heq, h1, h2, h3, ?_, ?_⟩
    · unfold ecdhClkStartIdx; rw [← hProLen]; exact hs
    · have hend : ecdhClkEndIdx = pPro.length + 1 + pMid.length := by
        unfold ecdhClkEndIdx pPro pMid; simp only [List.length_append, List.length_singleton]; omega
      rw [hend]; exact he
  obtain ⟨cPro, cMid, cEmit, clkStart, clkEnd, clkHalt, hclEq, hcPro, hcMid, hcEmit, hcs, hce⟩ :=
    hclSplit
  -- 3. Execute Prologue (0x0000..0x000a)
  obtain ⟨c1, sh1, ks1, ops1, hex1, hrel1, hdom1, him1, hg1, hev1, hfe1, hfl1, hir1,
      hpc1, hdm1, hsp1, hff1⟩ :=
    ecdh_prologue_exec hrel₀ hdom₀ him hpc₀
  -- 4. Step 0x000a: mv a0, t6 (readClk clkStart)
  have hpcC1 := EcdhRun.pc_eq_of_rel (pc := 0x0a#32) hrel1 hpc1
  let d0a := (bioDecode (ecdhHalfAt 0x0a#32) (ecdhWord32At 0x0a#32)).get (by decide +kernel)
  have ⟨hexClk1, hrel2⟩ := ecdhExec_step_readClk (rd := .a0) (d := d0a)
    clkStart hrel1 him1 (isValidEcdhPc_of_fast (by rw [hpcC1]; decide))
    (by rw [hpcC1]; decide) (by rw [hpcC1]; exact (Option.some_get _).symm)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by unfold checkReadBlock
        rw [show bioFifoRdMask d0a = 0#4 by decide +kernel,
            show bioQuantaRd d0a = false by decide +kernel,
            show bioEventRd d0a = false by decide +kernel]
        rfl)
    (by decide +kernel) (by decide +kernel) (by rw [hpcC1]; decide)
  rw [hpcC1] at hexClk1
  let ks2 : MachineState 32 :=
    ⟨{ ks1.data with regs := ks1.data.regs.set .a0 ((0#2 : BitVec 2) ++ clkStart) },
      Int64.ofBitVec ((0x0a#32 + 2#32 : BitVec 32).zeroExtend 64)⟩
  have hpc2 : ks2.pc = pcAt 0#32 0x0c := by dsimp only [ks2, pcAt]; decide
  have hsp2 : ks2.data.regs.get .sp = ecdhSp0 := by
    dsimp only [ks2]; rw [RegFile.get_set_of_ne _ (by decide), hsp1]
  have ha02 : ks2.data.regs.get .a0 = (0#2 : BitVec 2) ++ clkStart :=
    RegFile.get_set_same ks1.data.regs (by decide : Reg.a0 ≠ Reg.x0) _
  -- 5. Compose Ingest + Precomp + MainLoop + Finalize (0x000c..0x0258)
  have hIng := ecdh_ingest_exec (savedT6 := (0#2 : BitVec 2) ++ clkStart) (oldT6 := w8)
    (oldK := k0) (oldX := S0 2) (oldY := S0 3) (ks := ks) (xs := xs) (ys := ys)
    (R := feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆ Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec wC).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
      Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) (S0 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S0 1) ⋆
      fe8At (ecdhSp0 + 0xa0#32) (S0 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S0 5) ⋆
      fe8At (ecdhSp0 + 0xe0#32) (S0 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S0 7) ⋆
      fe8At (ecdhSp0 + 0x120#32) (S0 8) ⋆ tbl4At T0 ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ ecdhRodataAt ⋆ Rpad)
    (by rwa [hpcC1] at hrel2) (by dsimp only [ks2]; rw [hdm1]; exact hdom₀) him1
    hpc2 hsp2 ha02 hK hX hY
    (by dsimp only [ks2]; rw [hdm1]; unfold ecdhHdrAt at hdm₀; rw [slots9At_eq] at hdm₀
        dsimp only [Rpad]; exact sep_of_ac (by ac_rfl) hdm₀)
    (by rw [hff1, hf0]) (by rw [hff1, hf1]) (by rw [hff1, hf2])
  have hMid : EcdhRun
      { (applyDeviceWrite c1 sh1 Reg.a0 ((0#2 : BitVec 2) ++ clkStart)).1 with pc :=
        0x0a#32 + 2#32 }
      sh1 ks2 pMid
      (ecdhIngestPcsObs.2 ++ ecdhPrecompPcsObs.2 ++ ecdhMainLoopPcsObs.2 ++ ecdhFinalizePcsObs.2)
      fun ksF shF =>
        ksF.pc = pcAt 0#32 0x258 ∧ ksF.data.regs.get .sp = ecdhSp0 ∧
        (shF.fifos.get 0).entries = [] ∧ (shF.fifos.get 1).entries = [] ∧
        shF.fifos.get 3 = sh1.fifos.get 3 ∧
        ∃ (outFe : Fe8) (Rf : Mem 32 → Prop),
          outFe.val = (p256ScalarMul (evalWords32 ks) (evalWords32 xs) (evalWords32 ys)).1 ∧
          outFe.val < p256 ∧ (shF.fifos.get 2).entries = outFe.toList ∧
          (ksF.data.dmem =⋆ Eq ((UInt32.ofBitVec ((0#2 : BitVec 2) ++
            clkStart)).At (ecdhSp0 + 8#32)) ⋆ Rf) := by
    dsimp only [pMid]
    generalize hIngPO : ecdhIngestPcsObs = ingPO
    generalize hPrePO : ecdhPrecompPcsObs = prePO
    generalize hLpPO : ecdhMainLoopPcsObs = lpPO
    generalize hFinPO : ecdhFinalizePcsObs = finPO
    simp only [List.append_assoc]
    rw [hIngPO] at hIng
    refine hIng.trans fun c3 sh3 ks3 hrel3 hdom3 him3
        ⟨hpc3, hsp3, hf03, hf13, hf23, hf33, kFe, xFe, yFe, hkL, hxL, hyL, hdm3⟩ => ?_
    have hkVal : kFe.val = evalWords32 ks := by rw [← hkL]; exact fe8_val_eq_evalWords32 kFe
    have hxVal : xFe.val = evalWords32 xs := by rw [← hxL]; exact fe8_val_eq_evalWords32 xFe
    have hyVal : yFe.val = evalWords32 ys := by rw [← hyL]; exact fe8_val_eq_evalWords32 yFe
    let S1 : Fin 9 → Fe8 := fun i =>
      match i.val with | 2 => xFe | 3 => yFe | _ => S0 i
    have hPre := ecdh_precomp_exec (r0 := r0) (r1 := r1) (r2 := r2) (w0 := w0) (w4 := w4)
      (savedT6 := (0#2 : BitVec 2) ++ clkStart) (wC := wC) (w10 := w10) (w14 := w14)
      (w18 := w18) (w1C := w1C)
      (S := S1) (T := T0) (b0 := b0) (b1 := b1) (b2 := b2)
      (kFe := kFe) (R := Rpad) (x := evalWords32 xs) (y := evalWords32 ys)
      hrel3 hdom3 him3 hpc3 hsp3 hxVal hyVal hP hOrd
      (by have hS1 : slots9At ecdhSp0 S1 =
            (fe8At (ecdhSp0 + 0x20#32) (S0 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S0 1) ⋆
             fe8At (ecdhSp0 + 0x60#32) xFe ⋆ fe8At (ecdhSp0 + 0x80#32) yFe ⋆
             fe8At (ecdhSp0 + 0xa0#32) (S0 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S0 5) ⋆
             fe8At (ecdhSp0 + 0xe0#32) (S0 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S0 7) ⋆
             fe8At (ecdhSp0 + 0x120#32) (S0 8)) := rfl
          unfold ecdhHdrAt; rw [hS1]; exact sep_of_ac (by ac_rfl) hdm3) hf03 hf13
    rw [hPrePO] at hPre
    refine hPre.trans fun c4 sh4 ks4 hrel4 hdom4 him4
        ⟨hpc4, hsp4, hf04, hf14, hf24, hf34, r0_4, r1_4, r2_4, w0_4, w18_4, S4, T4, h1Fe, h2Fe,
          hT4, hTopRep, hdm4⟩ => ?_
    have hLp := ecdh_mainLoop_exec hP hOrd (by rw [hkVal]; exact hkLt) hT4
      hrel4 hdom4 him4 hpc4 hsp4 hTopRep hdm4 hf04 hf14
    rw [hLpPO] at hLp
    refine hLp.trans fun c5 sh5 ks5 hrel5 hdom5 him5
        ⟨hpc5, hsp5, hf05, hf15, hf25, hf35, r0_5, r1_5, r2_5, w0_5, w4_5, w10_5, w14_5,
          S5, b0_5, b1_5, b2_5, hno, hyes, hdm5⟩ => ?_
    have hFin := ecdh_finalize_exec hP (by rw [hkVal]; exact hkLt)
      hrel5 hdom5 him5 hpc5 hsp5 hno hyes hdm5 hf05 hf15 (by rw [hf25, hf24, hf23])
    rw [hFinPO] at hFin
    refine hFin.conseq fun ks6 sh6 ⟨hpc6, hsp6, hf06, hf16, hf36, outFe, Rf, houtEq, houtLt, hf26,
      hdm6⟩ =>
      ⟨hpc6, hsp6, hf06, hf16, by rw [hf36, hf35, hf34, hf33],
        outFe, Rf, by rw [← hkVal]; exact houtEq, houtLt, hf26, hdm6⟩
  obtain ⟨c3, sh3, ks3, opsMid, hexMid, hrel3, hdom3, him3, hg3, hev3, hfe3, hfl3, hir3,
      hpc3, hsp3, hf03, hf13, hf33, outFe, Rf, houtEq, houtLt, hf23, hdm3⟩ := hMid
  -- 6. Step 0x0258: mv a0, t6 (readClk clkEnd)
  have hpcC3 := EcdhRun.pc_eq_of_rel (pc := 0x258#32) hrel3 hpc3
  let d258 := (bioDecode (ecdhHalfAt 0x258#32) (ecdhWord32At 0x258#32)).get (by decide +kernel)
  have ⟨hexClk2, hrel4⟩ := ecdhExec_step_readClk (rd := .a0) (d := d258)
    clkEnd hrel3 him3 (isValidEcdhPc_of_fast (by rw [hpcC3]; decide))
    (by rw [hpcC3]; decide) (by rw [hpcC3]; exact (Option.some_get _).symm)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by unfold checkReadBlock
        rw [show bioFifoRdMask d258 = 0#4 by decide +kernel,
            show bioQuantaRd d258 = false by decide +kernel,
            show bioEventRd d258 = false by decide +kernel]
        rfl)
    (by decide +kernel) (by decide +kernel) (by rw [hpcC3]; decide)
  rw [hpcC3] at hexClk2
  let ks4 : MachineState 32 :=
    ⟨{ ks3.data with regs := ks3.data.regs.set .a0 ((0#2 : BitVec 2) ++ clkEnd) },
      Int64.ofBitVec ((0x258#32 + 2#32 : BitVec 32).zeroExtend 64)⟩
  -- 7. Execute clock-delta emit (0x025a..0x0264)
  obtain ⟨c5, sh5, ks5, opsEmit, hexEmit, hrel5, _, him5, hg5, hev5, hfe5, hfl5, hir5,
      hpc5, hf05, hf15, hf25, hf35⟩ :=
    ecdh_emitClk_exec (ks₀ := ks4) (clkStart := clkStart) (clkEnd := clkEnd) (R := Rf)
      (by rwa [hpcC3] at hrel4) hdom3 him3 (by dsimp only [ks4, pcAt]; decide)
      (by dsimp only [ks4]; rw [RegFile.get_set_of_ne _ (by decide), hsp3])
      (RegFile.get_set_same ks3.data.regs (by decide : Reg.a0 ≠ Reg.x0) _) hdm3
        (by rw [hf33, hff1, hf3])
  -- 8. Compose full EcdhExec + append halt at 0x0264
  have hExecPre :=
    ((((hex1 cPro hcPro).trans hexClk1).trans (hexMid cMid hcMid)).trans hexClk2).trans
    (hexEmit cEmit hcEmit)
  have hpcC5 := EcdhRun.pc_eq_of_rel (pc := 0x264#32) hrel5 hpc5
  have hFull := ecdhFullExec_append_halt clkHalt hExecPre hrel5.1.notTrapped hrel5.1.noPending
    hpcC5 him5
  refine ⟨{ c5 with trapped := true }, sh5, ops1 ++ [] ++ opsMid ++ [] ++ opsEmit, outFe, ?_,
    rfl, hpcC5, him5,
    by rw [hf05, hf03], by rw [hf15, hf13], by rw [hf25, hf23], houtEq, houtLt,
    by rw [← hcs, ← hce]; exact hf35,
    hg5.trans (hg3.trans hg1), hev5.trans (hev3.trans hev1),
    hfe5.trans (hfe3.trans hfe1), hfl5.trans (hfl3.trans hfl1), hir5.trans (hir3.trans hir1)⟩
  rw [hclEq, hFullEq, hObsEq]
  exact hFull

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

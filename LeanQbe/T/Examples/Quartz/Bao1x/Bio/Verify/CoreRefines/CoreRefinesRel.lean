/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoCoreEval
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDatapathBridge

/-!
# M3 Foundation: Closed-Loop `qPicoRv32` Step, Abstraction Relation & Per-State Projections
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesRel`)

Defines:
1. Closed-loop single-core hardware step `stepPicoCore` wrapping fabricated `qPicoRv32.stepFn`
   (`1,202` FF) with BIO memory (`BioIsa.Memory`), `bio_bdma.sv:695-702` `stall[j]` clock gating
   (`hwCoreStall`), combinational FIFO pop strobes (`popMaskedFifos`), and device writeback
   commits (`applyHwOutToShared`).
2. `PhwClean`, `PhwInv`, `FetchMemInv` (7-node fetch/prefetch DAG invariant), `FetchWbState`,
   `CleanBoundary`, `CoreBoundaryRel`, and `StepPrecond`.
3. Per-`cpu_state` projection lemmas (`stepCpuFsmEval_{fetch,ldRs1,exec,ldmem,stmem,trap}_proj`)
   so downstream refinement shards never unfold dead `cpu_state` branches.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

public section

/-! ## 1. BitVec, Reg & Memory-Address Helpers (`<= std3`) -/

theorem reg_toBitVec5_ofBitVec5 (x : BitVec 5) : (Reg.ofBitVec5 x).toBitVec5 = x := by
  revert x; decide

theorem reg_ofBitVec5_toBitVec5 (r : Reg) : Reg.ofBitVec5 r.toBitVec5 = r := by
  cases r <;> rfl

theorem bv32_even_hi_lo {pc : BitVec 32} (he : pc.getLsbD 0 = false) :
    ((pc.extractLsb' 1 31 ++ 0#1).cast (by decide) : BitVec 32) = pc := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h0 : i = 0
  · subst h0
    have hget : pc[0] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact he
    simp [hget]
  · have hge : ¬(i < 1) := by omega
    have hlt : i - 1 < 31 := by omega
    have hadd : 1 + (i - 1) = i := by omega
    simp [hge, hlt, hadd]

theorem bv32_even_mask_eq {pc : BitVec 32} (he : pc.getLsbD 0 = false) :
    pc &&& ~~~1#32 = pc := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0
    have hget : pc[0] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact he
    simp [hget]
  · have h1 : (1#32 : BitVec 32).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat]
      cases i with
      | zero => exact absurd rfl h0
      | succ k =>
        have hdiv : (1 : Nat) / 2 = 0 := rfl
        simp [Nat.testBit_succ, hdiv]
    simp [h1]

theorem bv32_mask_even_lsb0 (x : BitVec 32) : (x &&& ~~~1#32).getLsbD 0 = false := by
  simp

theorem bv32_hi0_lsb0 (hi : BitVec 31) :
    (((hi ++ 0#1).cast (by decide) : BitVec 32)).getLsbD 0 = false := by
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]; simp

private theorem bv32_lsb0_iff_mod2 (a : BitVec 32) :
    a.getLsbD 0 = false ↔ a.toNat % 2 = 0 := by
  simp only [BitVec.getLsbD, Nat.testBit_zero]
  cases h : a.toNat % 2 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; simp

private theorem bv32_lsb1_eq (a : BitVec 32) :
    a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : (2 ^ 1 : Nat) = 2 := rfl
  rw [h1]
  have hlt : a.toNat / 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (a.toNat / 2) % 2 with
  | zero => simp [h]
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; simp [h]

theorem bv32_even_add_even_lsb0 {a b : BitVec 32}
    (ha : a.getLsbD 0 = false) (hb : b.getLsbD 0 = false) :
    (a + b).getLsbD 0 = false := by
  rw [bv32_lsb0_iff_mod2] at ha hb ⊢
  simp only [BitVec.toNat_add]
  omega

theorem bv32_even_add2_lsb0 {a : BitVec 32} (ha : a.getLsbD 0 = false) :
    (a + 2#32).getLsbD 0 = false :=
  bv32_even_add_even_lsb0 ha (by decide)

theorem bv32_even_add4_lsb0 {a : BitVec 32} (ha : a.getLsbD 0 = false) :
    (a + 4#32).getLsbD 0 = false :=
  bv32_even_add_even_lsb0 ha (by decide)

theorem bv32_even_add2_lsb1 {a : BitVec 32} (ha : a.getLsbD 0 = false) :
    (a + 2#32).getLsbD 1 = !(a.getLsbD 1) := by
  rw [bv32_lsb0_iff_mod2] at ha
  rw [bv32_lsb1_eq, bv32_lsb1_eq]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : a.toNat < 2 ^ 32 := a.isLt
  have hmod : (a.toNat + 2) % 2 ^ 32 / 2 % 2 = (a.toNat / 2 + 1) % 2 := by omega
  rw [hmod]
  have h2 : a.toNat / 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (a.toNat / 2) % 2 with
  | zero => simp [Nat.add_mod, h]
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; simp [Nat.add_mod, h]

theorem bv32_even_add4_lsb1 {a : BitVec 32} (ha : a.getLsbD 0 = false) :
    (a + 4#32).getLsbD 1 = a.getLsbD 1 := by
  have h : a + 4#32 = (a + 2#32) + 2#32 := by rw [BitVec.add_assoc]; rfl
  rw [h, bv32_even_add2_lsb1 (bv32_even_add2_lsb0 ha), bv32_even_add2_lsb1 ha, Bool.not_not]

theorem bv32_align4_eq_extract_app (x : BitVec 32) :
    ((x.extractLsb' 2 30 ++ 0#2).cast (by decide) : BitVec 32) = x &&& ~~~3#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_and,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases h1 : i = 1
    · subst h1; simp
    · have hge : ¬(i < 2) := by omega
      have h3 : (3#32 : BitVec 32).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat]
        cases i with
        | zero => exact absurd rfl h0
        | succ k =>
          cases k with
          | zero => exact absurd rfl h1
          | succ m => simp [Nat.testBit_succ]
      have hlt : i - 2 < 30 := by omega
      have hadd : 2 + (i - 2) = i := by omega
      simp [hge, h3, hlt, hadd]

theorem bv32_word_inc_eq_add2_align4 {pc : BitVec 32}
    (h0 : pc.getLsbD 0 = false) (h1 : pc.getLsbD 1 = true) :
    (((pc.extractLsb' 1 31).extractLsb' 1 30 + (1#1 : BitVec 1).setWidth 30) ++ 0#2).cast
      (by decide) = (pc + 2#32) &&& ~~~3#32 := by
  rw [bv32_lsb0_iff_mod2] at h0
  rw [bv32_lsb1_eq] at h1
  have hpc1 : (pc.toNat / 2) % 2 = 1 := of_decide_eq_true h1
  apply BitVec.eq_of_toNat_eq
  have hlt : pc.toNat < 2 ^ 32 := pc.isLt
  have h4 : (pc + 2#32 &&& ~~~3#32).toNat = ((pc.toNat + 2) % 2 ^ 32) / 4 * 4 := by
    rw [← bv32_align4_eq_extract_app]
    simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
      BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.reducePow, Nat.zero_mod, Nat.or_zero]
    have hlt2 : (pc.toNat + 2) % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
    omega
  rw [h4]
  simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_add,
    BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow, Nat.zero_mod, Nat.or_zero]
  omega

theorem bv32_word_align_hi_eq (pc : BitVec 32) :
    (((pc.extractLsb' 1 31).extractLsb' 1 30 + (0#1 : BitVec 1).setWidth 30) ++ 0#2).cast
      (by decide) = pc &&& ~~~3#32 := by
  have h0 : (0#1 : BitVec 1).setWidth 30 = 0#30 := rfl
  rw [h0, BitVec.add_zero]
  rw [← bv32_align4_eq_extract_app]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have hlt : 1 + i < 31 := by omega
  have hadd : 1 + (1 + i) = 2 + i := by omega
  simp [hlt, hadd]

theorem bv32_extract_align4_hi (a : BitVec 32) :
    (a &&& ~~~3#32).extractLsb' 2 30 = a.extractLsb' 2 30 := by
  rw [← bv32_align4_eq_extract_app, BitVec.cast_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hlt : ¬(2 + i < 2) := by omega
  have hsub : 2 + i - 2 = i := by omega
  simp [hi, hlt, hsub]

theorem bv32_align4_idem (a : BitVec 32) : (a &&& ~~~3#32) &&& ~~~3#32 = a &&& ~~~3#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp

theorem bioReadWord32_align4 (cid : CoreId) (shared : BioSharedState) (a : BitVec 32) :
    bioReadWord32 cid shared (a &&& ~~~3#32) = bioReadWord32 cid shared a := by
  simp only [bioReadWord32, routeAddr, bv32_align4_idem]

theorem bioWriteMasked_align4 (cid : CoreId) (shared : BioSharedState)
    (a wdata : BitVec 32) (wstrb : BitVec 4) :
    bioWriteMasked cid shared (a &&& ~~~3#32) wdata wstrb =
      bioWriteMasked cid shared a wdata wstrb := by
  simp only [bioWriteMasked, routeAddr, bv32_align4_idem]

theorem bioReadWord32_of_extract (cid : CoreId) (shared : BioSharedState) (a : BitVec 32) :
    bioReadWord32 cid shared ((a.extractLsb' 2 30 ++ 0#2).cast (by decide)) =
      bioReadWord32 cid shared a := by
  rw [bv32_align4_eq_extract_app, bioReadWord32_align4]

theorem bioReadHalf_add2_same_word {cid : CoreId} {shared : BioSharedState} {pc : BitVec 32}
    (h0 : pc.getLsbD 0 = false) (h1 : pc.getLsbD 1 = false) :
    bioReadHalf cid shared (pc + 2#32) = (bioReadWord32 cid shared pc).extractLsb' 16 16 := by
  have h1' : (pc + 2#32).getLsbD 1 = true := by
    rw [bv32_even_add2_lsb1 h0, h1]; rfl
  have hsame : (pc + 2#32) &&& ~~~3#32 = pc &&& ~~~3#32 := by
    rw [bv32_lsb0_iff_mod2] at h0
    rw [bv32_lsb1_eq] at h1
    have hpc1 : (pc.toNat / 2) % 2 = 0 := by
      have hne : (pc.toNat / 2) % 2 ≠ 1 := of_decide_eq_false h1
      omega
    apply BitVec.eq_of_toNat_eq
    have hlt : pc.toNat < 2 ^ 32 := pc.isLt
    rw [← bv32_align4_eq_extract_app, ← bv32_align4_eq_extract_app]
    simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
      BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.reducePow, Nat.zero_mod, Nat.or_zero]
    omega
  dsimp only [bioReadHalf]
  rw [h1', ← bioReadWord32_align4 cid shared (pc + 2#32), hsame, bioReadWord32_align4]
  rfl

theorem bioFetchWord32_of_aligned {cid : CoreId} {shared : BioSharedState} {pc : BitVec 32}
    (h0 : pc.getLsbD 0 = false) (h1 : pc.getLsbD 1 = false) :
    bioFetchWord32 cid shared pc = bioReadWord32 cid shared pc := by
  dsimp only [bioFetchWord32]
  have hlo : bioReadHalf cid shared pc = (bioReadWord32 cid shared pc).extractLsb' 0 16 := by
    dsimp only [bioReadHalf]; rw [h1]; rfl
  rw [hlo, bioReadHalf_add2_same_word h0 h1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h16 : i < 16
  · simp [h16]
  · have hlt : i - 16 < 16 := by omega
    have hadd : 16 + (i - 16) = i := by omega
    simp [h16, hlt, hadd]

theorem bioReadHalf_add4_of_unaligned {cid : CoreId} {shared : BioSharedState} {pc : BitVec 32}
    (h0 : pc.getLsbD 0 = false) (h1 : pc.getLsbD 1 = true) :
    bioReadHalf cid shared (pc + 4#32) =
      (bioReadWord32 cid shared (pc + 2#32)).extractLsb' 16 16 := by
  have h2_0 : (pc + 2#32).getLsbD 0 = false := bv32_even_add2_lsb0 h0
  have h2_1 : (pc + 2#32).getLsbD 1 = false := by rw [bv32_even_add2_lsb1 h0, h1]; rfl
  have h4 : pc + 4#32 = (pc + 2#32) + 2#32 := by rw [BitVec.add_assoc]; rfl
  rw [h4]
  exact bioReadHalf_add2_same_word h2_0 h2_1

theorem bioReadHalf_add2_of_unaligned {cid : CoreId} {shared : BioSharedState} {pc : BitVec 32}
    (h0 : pc.getLsbD 0 = false) (h1 : pc.getLsbD 1 = true) :
    bioReadHalf cid shared (pc + 2#32) =
      (bioReadWord32 cid shared (pc + 2#32)).extractLsb' 0 16 := by
  have h2_1 : (pc + 2#32).getLsbD 1 = false := by rw [bv32_even_add2_lsb1 h0, h1]; rfl
  dsimp only [bioReadHalf]; rw [h2_1]; rfl

theorem bioReadHalf_of_unaligned {cid : CoreId} {shared : BioSharedState} {pc : BitVec 32}
    (h1 : pc.getLsbD 1 = true) :
    bioReadHalf cid shared pc = (bioReadWord32 cid shared pc).extractLsb' 16 16 := by
  dsimp only [bioReadHalf]; rw [h1]; rfl

theorem bioReadHalf_of_aligned {cid : CoreId} {shared : BioSharedState} {pc : BitVec 32}
    (h1 : pc.getLsbD 1 = false) :
    bioReadHalf cid shared pc = (bioReadWord32 cid shared pc).extractLsb' 0 16 := by
  dsimp only [bioReadHalf]; rw [h1]; rfl

theorem bioReadWord32_popMaskedFifos (cid : CoreId) (shared : BioSharedState)
    (mask : BitVec 4) (a : BitVec 32) :
    bioReadWord32 cid (popMaskedFifos shared mask) a = bioReadWord32 cid shared a := rfl

theorem bioReadWord32_applyDeviceWrite (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (rd : Reg) (wdata a : BitVec 32) :
    bioReadWord32 cid (applyDeviceWrite core shared rd wdata).2 a = bioReadWord32 cid shared a := by
  cases rd <;> rfl

/-! ## 2. Exact Latched Instruction Word & `bioDecode` Agreement -/

/-- Exact 32-bit word presented on `mem_rdata_latched` when `qPicoRv32` finishes fetching the
instruction at even address `pc32` (`0#16 ++ lo16` for unaligned RV32C, `bioFetchWord32`
otherwise). -/
@[expose] def picoLatchedWord (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32) :
    BitVec 32 :=
  let lo16 := bioFetchHalf cid shared pc32
  if pc32.getLsbD 1 && (lo16.extractLsb' 0 2 != 3#2) then
    (0#16 ++ lo16).cast (by decide)
  else
    bioFetchWord32 cid shared pc32

theorem picoLatchedWord_lo16 (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32) :
    (picoLatchedWord cid shared pc32).extractLsb' 0 16 = bioFetchHalf cid shared pc32 := by
  dsimp only [picoLatchedWord]
  cases (pc32.getLsbD 1 && ((bioFetchHalf cid shared pc32).extractLsb' 0 2 != 3#2))
  · simp only [Bool.false_eq_true, ↓reduceIte, bioFetchWord32]
    exact extract_append_lo _ _
  · simp only [↓reduceIte, BitVec.cast_eq]
    exact extract_append_lo 0#16 _

theorem bioDecode_picoLatchedWord (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32) :
    let w := picoLatchedWord cid shared pc32
    bioDecode (w.extractLsb' 0 16) w =
      bioDecode (bioFetchHalf cid shared pc32) (bioFetchWord32 cid shared pc32) := by
  dsimp only [picoLatchedWord]
  by_cases h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2
  · have hb : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 != 3#2) = false := by
      simp [h32]
    simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hlo : (bioFetchWord32 cid shared pc32).extractLsb' 0 16 = bioFetchHalf cid shared pc32 :=
      extract_append_lo _ _
    rw [hlo]
  · have hb : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = false :=
      beq_false_of_ne h32
    have hlo : (if (pc32.getLsbD 1 &&
          ((bioFetchHalf cid shared pc32).extractLsb' 0 2 != 3#2)) = true then
          (0#16 ++ bioFetchHalf cid shared pc32).cast (by decide)
        else bioFetchWord32 cid shared pc32).extractLsb' 0 16 = bioFetchHalf cid shared pc32 := by
      cases (pc32.getLsbD 1 && ((bioFetchHalf cid shared pc32).extractLsb' 0 2 != 3#2))
      · simp only [Bool.false_eq_true, ↓reduceIte, bioFetchWord32]; exact extract_append_lo _ _
      · simp only [↓reduceIte, BitVec.cast_eq]; exact extract_append_lo 0#16 _
    rw [hlo]
    dsimp only [bioDecode]
    rw [hb]
    rfl

/-! ## 3. Closed-Loop Single-Core Hardware Step (`stepPicoCore` on `qPicoRv32.stepFn`) -/

/-- Wire the external BIO environment `(cid, shared, env, memReady)` into `PicoRv32In` for
core state `q` (`resetn = 1#1`). -/
@[expose] def mkPicoCoreIn (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (memReady : Bool) : PicoRv32In :=
  { resetn            := 1#1
  , mem_ready         := BitVec.ofBool memReady
  , mem_rdata         := bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
  , regfifo_rdata_0   := (shared.fifos.get ⟨0, by decide⟩).peek
  , regfifo_rdata_1   := (shared.fifos.get ⟨1, by decide⟩).peek
  , regfifo_rdata_2   := (shared.fifos.get ⟨2, by decide⟩).peek
  , regfifo_rdata_3   := (shared.fifos.get ⟨3, by decide⟩).peek
  , gpio_pins         := shared.gpio.visibleInPins
  , aggregated_events := shared.aggregatedEvents
  , core_id           := BitVec.ofNat 2 cid.val
  , clk_count         := env.clkCount }

/-- Exact `bio_bdma.sv:695-702` combinational clock-gating stall signal `stall[j]`. -/
@[expose] def hwCoreStall (shared : BioSharedState) (env : BioCoreEnv)
    (out : PicoRv32Out) : Bool :=
  (out.regfifo_rd.getLsbD 0 && !(shared.fifos.get ⟨0, by decide⟩).readable) ||
  (out.regfifo_rd.getLsbD 1 && !(shared.fifos.get ⟨1, by decide⟩).readable) ||
  (out.regfifo_rd.getLsbD 2 && !(shared.fifos.get ⟨2, by decide⟩).readable) ||
  (out.regfifo_rd.getLsbD 3 && !(shared.fifos.get ⟨3, by decide⟩).readable) ||
  (out.regfifo_wr.getLsbD 0 && !(shared.fifos.get ⟨0, by decide⟩).writable) ||
  (out.regfifo_wr.getLsbD 1 && !(shared.fifos.get ⟨1, by decide⟩).writable) ||
  (out.regfifo_wr.getLsbD 2 && !(shared.fifos.get ⟨2, by decide⟩).writable) ||
  (out.regfifo_wr.getLsbD 3 && !(shared.fifos.get ⟨3, by decide⟩).writable) ||
  ((out.quanta_halt != 0#1) && !env.quantum) ||
  (out.stalling_for_event != 0#1)

/-- Convert `PicoRv32Out`'s device-write strobes into `applyHwWriteOutputs` on `shared`. -/
@[expose] def applyHwWriteOutputsFromCore (shared : BioSharedState) (out : PicoRv32Out) :
    BioSharedState :=
  let pushIf (fs : Vec4 BioFifo) (fid : FifoId) : Vec4 BioFifo :=
    if out.regfifo_wr.getLsbD fid.val then fs.set fid ((fs.get fid).push out.regfifo_wdata) else fs
  let fs0 := pushIf shared.fifos ⟨0, by decide⟩
  let fs1 := pushIf fs0 ⟨1, by decide⟩
  let fs2 := pushIf fs1 ⟨2, by decide⟩
  let fs3 := pushIf fs2 ⟨3, by decide⟩
  let gpioOut' :=
    let g1 := if out.gpio_set_valid != 0#1 then shared.gpio.out ||| out.gpio_set
              else shared.gpio.out
    if out.gpio_clr_valid != 0#1 then g1 &&& ~~~out.gpio_clr else g1
  let gpioDir' :=
    let d1 := if out.gpdir_set_valid != 0#1 then shared.gpio.dir ||| out.gpdir_set
              else shared.gpio.dir
    if out.gpdir_clr_valid != 0#1 then d1 &&& ~~~out.gpdir_clr else d1
  let gpio1 :=
    if (out.gpio_set_valid != 0#1) || (out.gpio_clr_valid != 0#1) then
      shared.gpio.withOut gpioOut'
    else shared.gpio
  let gpio2 :=
    if (out.gpdir_set_valid != 0#1) || (out.gpdir_clr_valid != 0#1) then
      gpio1.withDir gpioDir'
    else gpio1
  let ev1 := if out.event_set_valid != 0#1 then shared.eventBits ||| out.event_set
             else shared.eventBits
  let ev2 := if out.event_clr_valid != 0#1 then ev1 &&& ~~~out.event_clr else ev1
  { shared with fifos := fs3, gpio := gpio2, eventBits := ev2 }

/-- Shared-state side effects on one `aclk` edge of core `cid` (`bio_bdma.sv`). -/
@[expose] def applyHwOutToShared (cid : CoreId) (shared : BioSharedState) (out : PicoRv32Out)
    (stalled : Bool) (memReady : Bool) : BioSharedState :=
  if stalled then
    popMaskedFifos shared out.regfifo_rd
  else
    let sh1 :=
      if (out.mem_valid != 0#1) && !(out.mem_instr != 0#1) &&
          (out.mem_wstrb != 0#4) && memReady then
        bioWriteMasked cid shared out.mem_addr out.mem_wdata out.mem_wstrb
      else shared
    let sh2 := popMaskedFifos sh1 out.regfifo_rd
    applyHwWriteOutputsFromCore sh2 out

/-- **Closed-loop single-cycle step of fabricated `qPicoRv32.stepFn` (`1,202` FF)** inside the
BIO core environment `(cid, shared, env, memReady)`. -/
@[expose] def stepPicoCore (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (memReady : Bool) : PicoRv32State × BioSharedState :=
  let inp := mkPicoCoreIn cid q shared env memReady
  let step := qPicoRv32.stepFn q.toQ inp.toQ
  let qNext := PicoRv32State.ofQ step.1
  let out := PicoRv32Out.ofQ step.2
  let stalled := hwCoreStall shared env out
  let q' := if stalled then q else qNext
  let sh' := applyHwOutToShared cid shared out stalled memReady
  (q', sh')

/-- Execute `k` consecutive `aclk` cycles of `stepPicoCore` with `memReady = true`. -/
@[expose] def runPicoCore (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) : Nat → PicoRv32State × BioSharedState
  | 0 => (q, shared)
  | n + 1 =>
    let (q1, sh1) := stepPicoCore cid q shared env true
    runPicoCore cid q1 sh1 env n

/-- Execute a list of `aclk` cycles with arbitrary per-cycle `memReady` wait states. -/
@[expose] def runPicoCoreList (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) : List Bool → PicoRv32State × BioSharedState
  | [] => (q, shared)
  | r :: rs =>
    let (q1, sh1) := stepPicoCore cid q shared env r
    runPicoCoreList cid q1 sh1 env rs

theorem runPicoCore_add (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (a b : Nat) :
    runPicoCore cid q shared env (a + b) =
      let (q1, sh1) := runPicoCore cid q shared env a
      runPicoCore cid q1 sh1 env b := by
  induction a generalizing q shared with
  | zero => simp [runPicoCore]
  | succ k ih =>
    have hsucc : (k + 1) + b = (k + b) + 1 := by omega
    rw [hsucc]
    simp only [runPicoCore]
    exact ih _ _

theorem runPicoCore_one (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) :
    runPicoCore cid q shared env 1 = stepPicoCore cid q shared env true := rfl

/-- Execute `k` consecutive `aclk` cycles starting at cycle index `t0`, driven by arbitrary
per-cycle environments `envs` (e.g., incrementing `clkCount` and 1-cycle `quantum` pulses) and
arbitrary per-cycle bus ready signals `readys` (`mem_ready` wait states). -/
@[expose] def runPicoCoreStream (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat) :
    Nat → PicoRv32State × BioSharedState
  | 0 => (q, shared)
  | n + 1 =>
    let (q1, sh1) := stepPicoCore cid q shared (envs t0) (readys t0)
    runPicoCoreStream cid q1 sh1 envs readys (t0 + 1) n

/-- Bus liveness: from every cycle `t`, `readys` eventually asserts `true` (no permanently hung
bus response). Satisfied by `REGISTER_RAM` (`1`-cycle wait) and finite-latency BDMA accesses. -/
@[expose] def BusLive (readys : Nat → Bool) : Prop :=
  ∀ t : Nat, ∃ d : Nat, readys (t + d) = true

theorem runPicoCoreStream_add (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 a b : Nat) :
    runPicoCoreStream cid q shared envs readys t0 (a + b) =
      let (q1, sh1) := runPicoCoreStream cid q shared envs readys t0 a
      runPicoCoreStream cid q1 sh1 envs readys (t0 + a) b := by
  induction a generalizing q shared t0 with
  | zero => simp [runPicoCoreStream]
  | succ k ih =>
    have hsucc : (k + 1) + b = (k + b) + 1 := by omega
    have ht : t0 + 1 + k = t0 + (k + 1) := by omega
    rw [hsucc]
    simp only [runPicoCoreStream]
    rw [ih _ _ (t0 + 1), ht]

theorem runPicoCoreStream_one (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat) :
    runPicoCoreStream cid q shared envs readys t0 1 =
      stepPicoCore cid q shared (envs t0) (readys t0) := rfl

theorem runPicoCoreStream_const_true (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (t0 k : Nat) :
    runPicoCoreStream cid q shared (fun _ => env) (fun _ => true) t0 k =
      runPicoCore cid q shared env k := by
  induction k generalizing q shared t0 with
  | zero => rfl
  | succ n ih =>
    simp only [runPicoCoreStream, runPicoCore]
    exact ih _ _ (t0 + 1)

theorem stepPicoCore_eq_eval (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (memReady : Bool) :
    stepPicoCore cid q shared env memReady =
      let inp := mkPicoCoreIn cid q shared env memReady
      let ev := picoRv32EvalStep q inp
      let stalled := hwCoreStall shared env ev.2
      (if stalled then q else ev.1, applyHwOutToShared cid shared ev.2 stalled memReady) := by
  dsimp only [stepPicoCore]
  rw [qPicoRv32_stepFn_next, qPicoRv32_stepFn_out]

theorem popMaskedFifos_zero (shared : BioSharedState) :
    popMaskedFifos shared 0#4 = shared := by
  dsimp only [popMaskedFifos]
  simp

theorem popMaskedFifos_of_empty (shared : BioSharedState) (mask : BitVec 4)
    (h0 : mask.getLsbD 0 = true → (shared.fifos.get ⟨0, by decide⟩).readable = false)
    (h1 : mask.getLsbD 1 = true → (shared.fifos.get ⟨1, by decide⟩).readable = false)
    (h2 : mask.getLsbD 2 = true → (shared.fifos.get ⟨2, by decide⟩).readable = false)
    (h3 : mask.getLsbD 3 = true → (shared.fifos.get ⟨3, by decide⟩).readable = false) :
    popMaskedFifos shared mask = shared := by
  have hpopEmpty : ∀ (fs : Vec4 BioFifo) (fid : FifoId),
      (fs.get fid).readable = false → fs.set fid (fs.get fid).pop.2 = fs := by
    intro fs fid hr
    have hpe : (fs.get fid).pop.2 = fs.get fid := by
      cases hf : fs.get fid with
      | mk ents lr =>
        rw [hf] at hr
        cases ents with
        | nil => rfl
        | cons x xs => simp [BioFifo.readable] at hr
    rw [hpe]
    cases fs; cases fid with
    | mk v hv =>
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
  dsimp only [popMaskedFifos]
  have s0 : (if mask.getLsbD 0 = true then
      shared.fifos.set ⟨0, by decide⟩ (shared.fifos.get ⟨0, by decide⟩).pop.2
      else shared.fifos) = shared.fifos := by
    cases hb : mask.getLsbD 0
    · rfl
    · exact hpopEmpty shared.fifos ⟨0, by decide⟩ (h0 hb)
  rw [s0]
  have s1 : (if mask.getLsbD 1 = true then
      shared.fifos.set ⟨1, by decide⟩ (shared.fifos.get ⟨1, by decide⟩).pop.2
      else shared.fifos) = shared.fifos := by
    cases hb : mask.getLsbD 1
    · rfl
    · exact hpopEmpty shared.fifos ⟨1, by decide⟩ (h1 hb)
  rw [s1]
  have s2 : (if mask.getLsbD 2 = true then
      shared.fifos.set ⟨2, by decide⟩ (shared.fifos.get ⟨2, by decide⟩).pop.2
      else shared.fifos) = shared.fifos := by
    cases hb : mask.getLsbD 2
    · rfl
    · exact hpopEmpty shared.fifos ⟨2, by decide⟩ (h2 hb)
  rw [s2]
  have s3 : (if mask.getLsbD 3 = true then
      shared.fifos.set ⟨3, by decide⟩ (shared.fifos.get ⟨3, by decide⟩).pop.2
      else shared.fifos) = shared.fifos := by
    cases hb : mask.getLsbD 3
    · rfl
    · exact hpopEmpty shared.fifos ⟨3, by decide⟩ (h3 hb)
  rw [s3]

theorem applyHwWriteOutputsFromCore_eq_regsOut (shared : BioSharedState)
    (q : PicoRv32State) (inp : PicoRv32In) :
    let ev := picoRv32EvalStep q inp
    let wb := wbCombEval { resetn := inp.resetn, exec := q.core.exec, dec := q.core.dec }
    let regsIn : PicoRegsBioIn :=
      { reset_n := inp.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1
      , ren2 := wb.cpuregs_ren2, waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1
      , raddr2 := wb.cpuregs_raddr2, wdata := wb.cpuregs_wdata
      , regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
      , regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
      , gpio_pins := inp.gpio_pins, aggregated_events := inp.aggregated_events
      , core_id := inp.core_id, clk_count := inp.clk_count }
    applyHwWriteOutputsFromCore shared ev.2 =
      applyHwWriteOutputs shared (picoRegsBioEvalOut q.cpuregs regsIn) := rfl

theorem applyHwWriteOutputs_wen_zero (shared : BioSharedState)
    (rst : PicoRegsBioState) (inp : PicoRegsBioIn) (hwen : inp.wen = 0#1) :
    applyHwWriteOutputs shared (picoRegsBioEvalOut rst inp) = shared := by
  dsimp only [applyHwWriteOutputs, picoRegsBioEvalOut]
  rw [hwen]
  have h0 : (BitVec.ofBool (0#1 != 0#1 && inp.waddr == 19#6) ++
             BitVec.ofBool (0#1 != 0#1 && inp.waddr == 18#6) ++
             BitVec.ofBool (0#1 != 0#1 && inp.waddr == 17#6) ++
             BitVec.ofBool (0#1 != 0#1 && inp.waddr == 16#6) : BitVec 4) = 0#4 := by
    simp
  rw [h0]
  simp

theorem picoRegsBioEvalNext_wen_zero (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 0#1) :
    picoRegsBioEvalNext rst inp = rst := by
  dsimp only [picoRegsBioEvalNext]
  rw [hrst, hwen]
  simp

theorem picoRegsBio_ren_zero_no_read_stall (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hr1 : inp.ren1 = 0#1) (hr2 : inp.ren2 = 0#1) :
    let out := picoRegsBioEvalOut rst inp
    out.regfifo_rd = 0#4 ∧ out.stalling_for_event = 0#1 := by
  dsimp only [picoRegsBioEvalOut]
  rw [hr1, hr2]
  simp [ite_self]

theorem hwCoreStall_wen_zero_ren_zero (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hwen : inp.wen = 0#1) (hr1 : inp.ren1 = 0#1) (hr2 : inp.ren2 = 0#1)
    (hna1 : inp.raddr1 ≠ 20#6) (hna2 : inp.raddr2 ≠ 20#6) :
    let rout := picoRegsBioEvalOut rst inp
    (rout.regfifo_rd = 0#4 ∧ rout.regfifo_wr = 0#4 ∧
     rout.quanta_halt = 0#1 ∧ rout.stalling_for_event = 0#1) := by
  have hb1 : (inp.raddr1 == 20#6) = false := beq_false_of_ne hna1
  have hb2 : (inp.raddr2 == 20#6) = false := beq_false_of_ne hna2
  dsimp only [picoRegsBioEvalOut]
  rw [hwen, hr1, hr2, hb1, hb2]
  simp [ite_self]

theorem regsBioEnvWired_mkPicoCoreIn (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (memReady : Bool)
    (wen ren1 ren2 : BitVec 1) (wa ra1 ra2 : BitVec 6) (wd : BitVec 32) :
    let inp := mkPicoCoreIn cid q shared env memReady
    RegsBioEnvWired cid shared env
      { reset_n := inp.resetn, wen := wen, ren1 := ren1, ren2 := ren2
      , waddr := wa, raddr1 := ra1, raddr2 := ra2, wdata := wd
      , regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
      , regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
      , gpio_pins := inp.gpio_pins, aggregated_events := inp.aggregated_events
      , core_id := inp.core_id, clk_count := inp.clk_count } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. `PhwClean`, `PhwInv`, `FetchMemInv` (7-Node DAG), and `CoreBoundaryRel` -/

/-- Structural invariant of `stepMemIfEval`: `prefetched_high_word = 1` and
`clear_prefetched_high_word_q = 1` can never hold simultaneously. Hence whenever `resetn = 1`
and `latched_branch = 0`, `memCombEval.clear_prefetched_high_word = 0#1`. -/
@[expose] def PhwClean (m : PicoMemState) : Prop :=
  m.prefetched_high_word = 0#1 ∨ m.clear_prefetched_high_word_q = 0#1

theorem stepMemIfEval_phwClean (inp : StepMemIfIn) : PhwClean (stepMemIfEval inp) := by
  dsimp only [PhwClean, stepMemIfEval]
  rcases QuartzSimp.bv1_cases inp.mc.clear_prefetched_high_word with h | h
  · exact Or.inr h
  · exact Or.inl (by simp [h])

theorem memCombEval_clrPhw_zero {inp : MemCombIn}
    (hrst : inp.resetn = 1#1) (hbr : inp.latched_branch = 0#1) (hcl : PhwClean inp.mem) :
    (memCombEval inp).clear_prefetched_high_word = 0#1 := by
  dsimp only [memCombEval]
  rw [hrst, hbr]
  rcases hcl with h0 | h0 <;> simp [h0]

/-- `prefetched_high_word` buffer validity at even address `pc32`: whenever `pc32[1] = 1` and the
buffer is live (`phw = 1`), `mem_16bit_buffer` holds `bioFetchHalf cid shared pc32`.
Vacuous whenever `pc32[1] = 0`. -/
@[expose] def PhwInv (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32)
    (m : PicoMemState) : Prop :=
  PhwClean m ∧
  (pc32.getLsbD 1 = true → m.prefetched_high_word = 1#1 →
    m.mem_16bit_buffer = bioFetchHalf cid shared pc32)

/-- Post-fetch `prefetched_high_word` invariant for the sequential successor of `pc32`: whenever
`nextPc[1] = 1` (either aligned 16-bit or unaligned 32-bit at `pc32`), `s1SaveHi` latched the
high halfword (`prefetched_high_word = 1#1, clear_prefetched_high_word_q = 0#1`). -/
@[expose] def PhwInvNext (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32)
    (m : PicoMemState) : Prop :=
  let lo16 := bioFetchHalf cid shared pc32
  let sz : Nat := if lo16.extractLsb' 0 2 == 3#2 then 4 else 2
  let nextPc := pc32 + BitVec.ofNat 32 sz
  PhwInv cid shared nextPc m ∧
  (nextPc.getLsbD 1 = true →
    m.prefetched_high_word = 1#1 ∧ m.clear_prefetched_high_word_q = 0#1 ∧
    m.mem_16bit_buffer = bioFetchHalf cid shared nextPc)

/-- Exact 7-node DAG capturing every reachable memory-interface / decoder state while fetching or
holding the instruction at even address `pc32`. -/
inductive FetchMemInv (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32)
    (m : PicoMemState) (d : PicoDecState) (pcpiInsn : BitVec 32) : Prop where
  | idle
      (hst : m.mem_state = 0#2) (hval : m.mem_valid = 0#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
      (hdt : d.decoder_trigger = 0#1)
      (hphw : PhwInv cid shared pc32 m)
  | phwPending
      (h1 : pc32.getLsbD 1 = true)
      (hst : m.mem_state = 1#2) (hval : m.mem_valid = 0#1) (hins : m.mem_instr = 1#1)
      (hri : m.mem_do_rinst = 1#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1) (hfw : m.mem_la_firstword_reg = 1#1)
      (hlmv : m.last_mem_valid = 0#1)
      (hphw : m.prefetched_high_word = 1#1) (hclr : m.clear_prefetched_high_word_q = 0#1)
      (hbuf : m.mem_16bit_buffer = bioFetchHalf cid shared pc32)
      (hdt : d.decoder_trigger = 0#1)
  | fetching1
      (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
      (hri : m.mem_do_rinst = 1#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1)
      (hfw : m.mem_la_firstword_reg = BitVec.ofBool (pc32.getLsbD 1))
      (haddr : m.mem_addr_hi = pc32.extractLsb' 2 30)
      (hdt : d.decoder_trigger = 0#1)
      (hcl : PhwClean m)
      (hnophw : pc32.getLsbD 1 = true → m.prefetched_high_word = 0#1)
  | fetching2
      (h1 : pc32.getLsbD 1 = true)
      (h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2)
      (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
      (hri : m.mem_do_rinst = 1#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 1#1)
      (haddr : m.mem_addr_hi = (pc32 + 2#32).extractLsb' 2 30)
      (hbuf : m.mem_16bit_buffer = bioFetchHalf cid shared pc32)
      (hcl : PhwClean m)
      (hdt : d.decoder_trigger = 0#1)
  | prefetchedRaw
      (h1 : pc32.getLsbD 1 = false)
      (hst : m.mem_state = 3#2) (hval : m.mem_valid = 0#1)
      (hri : m.mem_do_rinst = 1#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
      (hrq : m.mem_rdata_q = bioReadWord32 cid shared pc32)
      (hdt : d.decoder_trigger = 0#1)
      (hphw : PhwInvNext cid shared pc32 m)
  | prefetchedStage1
      (hst : m.mem_state = 0#2) (hval : m.mem_valid = 0#1)
      (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
      (hdt : d.decoder_trigger = 1#1) (hdpt : d.decoder_pseudo_trigger = 0#1)
      (hrq : m.mem_rdata_q = picoExpandRvc (picoLatchedWord cid shared pc32))
      (hs1 : DecStage1Agrees d (picoLatchedWord cid shared pc32))
      (hphw : PhwInvNext cid shared pc32 m)
  | prefetchedStage2
      (hst : m.mem_state = 0#2) (hval : m.mem_valid = 0#1)
      (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
      (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
      (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
      (hdt : d.decoder_trigger = 1#1) (hdpt : d.decoder_pseudo_trigger = 1#1)
      (hall : DecAllAgrees d (picoLatchedWord cid shared pc32))
      (hpcpi : pcpiInsn = picoExpandRvc (picoLatchedWord cid shared pc32))
      (hphw : PhwInvNext cid shared pc32 m)

/-- Common architectural register-file & multiplier idle invariant shared by all non-trapped
boundaries. -/
@[expose] def RegsAndMulInv (q : PicoRv32State) (core : BioCoreState) : Prop :=
  absBioRegs q.cpuregs.regs = core.regs ∧
  q.cpuregs.gpio_mask = core.gpioMask ∧
  q.cpuregs.event_mask = core.eventMask ∧
  q.pcpi_mul.active = 0#2 ∧
  q.core.exec.trap = 0#1 ∧
  q.core.exec.pcpi_valid = 0#1 ∧
  q.core.exec.pcpi_timeout_counter ≠ 0#4 ∧
  q.core.exec.pcpi_timeout = 0#1

/-- Non-`x20` read-address guard when sitting in `cpuStateFetch` (`E2`: `quanta_rd` is ungated
by `ren1`/`ren2` in silicon). -/
@[expose] def FetchNoQuantaRd (d : PicoDecState) : Prop :=
  d.decoded_rs1 ≠ 20#5 ∧ d.decoded_rs2 ≠ 20#5

/-- Hardware writeback state at `cpuStateFetch` carrying a latched `(rd, wdata, nextPc)` either
from a normal writeback (`latched_store = 1, latched_branch = 0`), a `JAL` (`latched_branch = 1,
latched_store = 0`), or a `JALR` (`latched_branch = 1, latched_store = 1, latched_stalu = 1`). -/
inductive FetchWbState (cid : CoreId) (shared : BioSharedState)
    (q : PicoRv32State) (rd : Reg) (wdata nextPc : BitVec 32) : Prop where
  | normal
      (hst : q.core.exec.latched_store = 1#1)
      (hbr : q.core.exec.latched_branch = 0#1)
      (hrd : q.core.exec.latched_rd = rd.toBitVec5)
      (hval : (if q.core.exec.latched_stalu != 0#1 then q.core.exec.alu_out_q
               else q.core.exec.reg_out) = wdata)
      (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
      (heven : nextPc.getLsbD 0 = false)
      (hfmi : FetchMemInv cid shared nextPc q.core.mem q.core.dec q.core.exec.pcpi_insn)
  | jal
      (hst : q.core.exec.latched_store = 0#1)
      (hbr : q.core.exec.latched_branch = 1#1)
      (hrd : q.core.exec.latched_rd = rd.toBitVec5)
      (hval : (((q.core.exec.reg_pc_hi ++ 0#1).cast (by decide) : BitVec 32) +
               (if q.core.exec.latched_compr != 0#1 then 2#32 else 4#32)) = wdata)
      (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
      (heven : nextPc.getLsbD 0 = false)
      (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
      (hri : q.core.mem.mem_do_rinst = 1#1) (hpr : q.core.mem.mem_do_prefetch = 0#1)
      (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
      (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
      (hdt : q.core.dec.decoder_trigger = 0#1)
  | jalr
      (hst : q.core.exec.latched_store = 1#1)
      (hbr : q.core.exec.latched_branch = 1#1)
      (hsa : q.core.exec.latched_stalu = 1#1)
      (hrd : q.core.exec.latched_rd = rd.toBitVec5)
      (hval : (((q.core.exec.reg_pc_hi ++ 0#1).cast (by decide) : BitVec 32) +
               (if q.core.exec.latched_compr != 0#1 then 2#32 else 4#32)) = wdata)
      (htgt : (q.core.exec.alu_out_q &&& ~~~1#32) = nextPc)
      (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
      (hri : q.core.mem.mem_do_rinst = 0#1) (hpr : q.core.mem.mem_do_prefetch = 0#1)
      (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
      (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
      (hdt : q.core.dec.decoder_trigger = 0#1)

/-- Clean pre-execution hardware state matching `(core, shared)` (`trapped = false`,
`pendingWb = none`) at `pc32 = core.pc &&& ~~~1#32`. -/
inductive CleanBoundary (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) : Prop where
  /-- Fetching (or pre-fetched) `pc32` in `cpuStateFetch` with no pending writeback. -/
  | fetchWait
      (hrm : RegsAndMulInv q core)
      (hcs : q.core.exec.cpu_state = cpuStateFetch)
      (hst : q.core.exec.latched_store = 0#1)
      (hbr : q.core.exec.latched_branch = 0#1)
      (hnpc : q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
      (hfmi : FetchMemInv cid shared (core.pc &&& ~~~1#32)
        q.core.mem q.core.dec q.core.exec.pcpi_insn)
      (hnqr : FetchNoQuantaRd q.core.dec)
  /-- Decoded non-`JAL` instruction at `pc32`, ready to read operands in `cpuStateLdRs1`. -/
  | readyLdRs1
      (hrm : RegsAndMulInv q core)
      (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
      (hst : q.core.exec.latched_store = 0#1)
      (hsa : q.core.exec.latched_stalu = 0#1)
      (hbr : q.core.exec.latched_branch = 0#1)
      (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
      (hnpc : q.core.exec.reg_next_pc_hi =
        ((core.pc &&& ~~~1#32) +
          (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
      (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
      (hcm : q.core.exec.latched_compr = q.core.dec.compressed_instr)
      (hnoj : q.core.dec.flow.instr_jal = 0#1)
      (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
      (hpcpi : q.core.exec.pcpi_insn =
        picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
      (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
      (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
      (hri : q.core.mem.mem_do_rinst = 0#1)
      (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
      (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
      (hdt : q.core.dec.decoder_trigger = 0#1)
      (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
  /-- Decoded `JAL`/`C.JAL`/`C.J` at `pc32`, ready to commit link register & jump to `jalPc`
  (works for both `rd = x0` and `rd ≠ x0`, including writeback-blocked `rd ∈ x16..x20`). -/
  | readyJal
      (hrm : RegsAndMulInv q core)
      (hcs : q.core.exec.cpu_state = cpuStateFetch)
      (hbr : q.core.exec.latched_branch = 1#1)
      (hnqr : FetchNoQuantaRd q.core.dec)
      {d : DecodedBioInstr} {rd : Reg} {imm64 : Int64}
      (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
        (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
      (hop : d.instr.op = .JAL rd (.int64 imm64))
      (hwb : FetchWbState cid shared q rd
        (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32)
        (((core.pc &&& ~~~1#32) + imm64.toBitVec.setWidth 32) &&& ~~~1#32))
  /-- Pure-read instruction (`hasSideEffectOrVolatileRead = false`, `d.rd = some rd`) stalled at
  `cpuStateFetch` writeback. Because no volatile/shared state was observed, `(rd, wdata, nextPc)`
  is invariant across arbitrary external `shared`/`env` changes. -/
  | stalledPureWb
      (hrm : RegsAndMulInv q core)
      (hcs : q.core.exec.cpu_state = cpuStateFetch)
      (hnqr : FetchNoQuantaRd q.core.dec)
      {d : DecodedBioInstr} {rd : Reg} {wdata nextPc : BitVec 32}
      (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
        (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
      (href : bioRefinableInstr d = true)
      (hpure : hasSideEffectOrVolatileRead d = false)
      (hrdEq : d.rd = some rd)
      (hdp : ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
        execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d)
          (core.pc &&& ~~~1#32) d = some (nextPc, some wdata, sh'))
      (hnpc : q.core.exec.latched_branch = 0#1 →
        nextPc = (core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
      (hwb : FetchWbState cid shared q rd wdata nextPc)

/-- **Master Core Abstraction Relation (`CoreBoundaryRel`):** relates fabricated 1,202-FF
`qPicoRv32` state `q` to `BioIsa` architectural core state `core` and shared state `shared`. -/
inductive CoreBoundaryRel (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) : Prop where
  | clean
      (htrap : core.trapped = false)
      (hpwb : core.pendingWb = none)
      (hcb : CleanBoundary cid q core shared)
  | pendingWb
      (htrap : core.trapped = false)
      {wb : PendingWb}
      (hpwb : core.pendingWb = some wb)
      (hrm : RegsAndMulInv q core)
      (hcs : q.core.exec.cpu_state = cpuStateFetch)
      (hnqr : FetchNoQuantaRd q.core.dec)
      (hwb : FetchWbState cid shared q wb.rd wb.wdata wb.nextPc)
  | trapped
      (htrap : core.trapped = true)
      (hregs : absBioRegs q.cpuregs.regs = core.regs)
      (hgm : q.cpuregs.gpio_mask = core.gpioMask)
      (hem : q.cpuregs.event_mask = core.eventMask)
      (htrapOut : q.core.exec.trap = 1#1)
      (hcs : q.core.exec.cpu_state = cpuStateTrap)
      (hnqr : FetchNoQuantaRd q.core.dec)
      (hmws : q.core.mem.mem_wstrb = 0#4)
      (hri : q.core.mem.mem_do_rinst = 0#1)
      (hmdw : q.core.mem.mem_do_wdata = 0#1)

/-! ## 5. Single-Step Refinement Precondition (`StepPrecond`) -/

/-- No E2 ungated `quanta_rd` (`raddr1/raddr2 = x20`) in the fetched instruction at even `pc32`. -/
@[expose] def NoQuantaRdAt (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32) : Prop :=
  let dec := picoDecodeAll (picoLatchedWord cid shared pc32)
  dec.decoded_rs1 ≠ 20#5 ∧ dec.decoded_rs2 ≠ 20#5

/-- Explicit Wave-2 core refinement precondition on a single architectural step
`(cid, core, shared, env)` (matching `BioMachine.lean` §4):
1. Whenever `core.pendingWb = some wb`: `NoQuantaRdAt cid shared wb.nextPc` (so prefetching
   `wb.nextPc` during writeback commit does not trigger silicon E2 `quanta_rd`).
2. When fetching a legal instruction `d`: `bioRefinableInstr d = true`, plus:
   - `NoQuantaRdAt` on `pc32 + sz` (E2: PicoRV32 prefetches `pc32 + sz` during `ld_rs1`/`exec`/
     `ldmem`/`stmem`, so `pc32 + sz` must not carry `raddr1/raddr2 = x20`);
   - for stores (`SB`/`SH`/`SW`): the store does not overwrite the immediately prefetched next
     instruction word(s) at `pc32 + sz` (no self-modifying sequential prefetch).
3. When fetching an illegal instruction (`bioDecode = none`): phantom operand fields
   `word[19:15]` / `word[24:20]` do not trigger read-phase stalls or pop non-empty FIFOs during
   the 1–17 cycle trap window (`BioMachine.lean` §4 item 2). -/
@[expose] def StepPrecond (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) : Prop :=
  if core.trapped then True
  else
    match core.pendingWb with
    | some wb => NoQuantaRdAt cid shared wb.nextPc
    | none =>
      let pc32 := core.pc &&& ~~~1#32
      let lo16 := bioFetchHalf cid shared pc32
      let full32 := bioFetchWord32 cid shared pc32
      match bioDecode lo16 full32 with
      | some d =>
        bioRefinableInstr d = true ∧
        NoQuantaRdAt cid shared (pc32 + BitVec.ofNat 32 d.size) ∧
        (∀ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64),
          d.instr.op = k.toOp rs1 rs2 imm64 →
          let evalRegs := buildKrakenEvalRegs cid core shared env d
          let sh1 := popMaskedFifos shared (bioFifoRdMask d)
          let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
          let sh2 := match k with
            | .sb => bioWriteByte cid sh1 addr ((evalRegs.get rs2).setWidth 8)
            | .sh => bioWriteHalf cid sh1 addr ((evalRegs.get rs2).setWidth 16)
            | .sw => bioWriteWord32 cid sh1 addr (evalRegs.get rs2)
          let nextPc := pc32 + BitVec.ofNat 32 d.size
          bioReadWord32 cid sh2 nextPc = bioReadWord32 cid sh1 nextPc ∧
          bioReadWord32 cid sh2 (nextPc + 2#32) = bioReadWord32 cid sh1 (nextPc + 2#32) ∧
          bioReadWord32 cid sh2 (nextPc + 4#32) = bioReadWord32 cid sh1 (nextPc + 4#32))
      | none =>
        let dec := picoDecodeAll (picoLatchedWord cid shared pc32)
        let r1 := dec.decoded_rs1
        let r2 := dec.decoded_rs2
        r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧
        r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
        r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
        r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5

theorem stepPicoCore_stalled_freeze (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (memReady : Bool)
    (hstall : hwCoreStall shared env (picoRv32EvalStep q (mkPicoCoreIn cid q shared env memReady)).2
      = true)
    (he0 : (picoRv32EvalStep q (mkPicoCoreIn cid q shared env memReady)).2.regfifo_rd.getLsbD 0
      = true → (shared.fifos.get ⟨0, by decide⟩).readable = false)
    (he1 : (picoRv32EvalStep q (mkPicoCoreIn cid q shared env memReady)).2.regfifo_rd.getLsbD 1
      = true → (shared.fifos.get ⟨1, by decide⟩).readable = false)
    (he2 : (picoRv32EvalStep q (mkPicoCoreIn cid q shared env memReady)).2.regfifo_rd.getLsbD 2
      = true → (shared.fifos.get ⟨2, by decide⟩).readable = false)
    (he3 : (picoRv32EvalStep q (mkPicoCoreIn cid q shared env memReady)).2.regfifo_rd.getLsbD 3
      = true → (shared.fifos.get ⟨3, by decide⟩).readable = false) :
    stepPicoCore cid q shared env memReady = (q, shared) := by
  rw [stepPicoCore_eq_eval]
  dsimp only
  rw [hstall]
  simp only [↓reduceIte, applyHwOutToShared]
  exact congrArg (Prod.mk q) (popMaskedFifos_of_empty shared _ he0 he1 he2 he3)

theorem stepDecodeEval_idle_preserves_all {d : PicoDecState} {m pcpi : BitVec 32}
    {inp : StepDecodeIn}
    (hrst : inp.resetn = 1#1) (hdec : inp.dec = d) (hpcpi : inp.pcpi_insn = pcpi)
    (ht1 : inp.mem_do_rinst_done = 0#1)
    (ht2 : d.decoder_trigger = 0#1 ∨ d.decoder_pseudo_trigger = 1#1)
    (hall : DecAllAgrees d m) :
    let out := stepDecodeEval inp
    DecAllAgrees out.dec m ∧ out.pcpi_insn = pcpi := by
  have hd := stepDecodeEval_derived_agrees inp m hrst ht1
    (by rw [hdec]; exact ht2) (by rw [hdec]; exact hall.toStage2)
  exact ⟨hd.1, hd.2.trans hpcpi⟩

theorem dec_raddr_ne_20_of_stage1 {d : PicoDecState} {m : BitVec 32}
    (hs1 : DecStage1Agrees d m)
    (h1 : (picoDecodeAll m).decoded_rs1 ≠ 20#5)
    (h2 : (picoDecodeAll m).decoded_rs2 ≠ 20#5) :
    FetchNoQuantaRd d := by
  rcases hs1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hr1, hr2, _⟩
  have heq1 : (picoDecodeAll m).decoded_rs1 = (decodeStage1Eval m).decoded_rs1 := by
    rw [picoDecodeAll_eq_direct]; rfl
  have heq2 : (picoDecodeAll m).decoded_rs2 = (decodeStage1Eval m).decoded_rs2 := by
    rw [picoDecodeAll_eq_direct]; rfl
  exact ⟨by rw [hr1, ← heq1]; exact h1, by rw [hr2, ← heq2]; exact h2⟩

theorem dec_raddr_ne_20_of_bioDecode {w : BitVec 32} {d : DecodedBioInstr}
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d)
    (href : bioRefinableInstr d = true) :
    (picoDecodeAll w).decoded_rs1 ≠ 20#5 ∧ (picoDecodeAll w).decoded_rs2 ≠ 20#5 := by
  have hp := picoDecode_ports_eq w hdec
  rcases hp with ⟨_, _, hr1, hr2, _, _, _, _⟩
  have hnq : bioQuantaRd d = false := by
    dsimp only [bioRefinableInstr] at href
    revert href; cases bioQuantaRd d <;> simp
  dsimp only [bioQuantaRd] at hnq
  have h1 : d.raddr1 ≠ .x20 := by
    intro h; rw [h] at hnq
    have ht : (Reg.x20 == Reg.x20) = true := rfl
    rw [ht, Bool.true_or] at hnq
    exact Bool.noConfusion hnq
  have h2 : d.raddr2 ≠ .x20 := by
    intro h; rw [h] at hnq
    have ht : (Reg.x20 == Reg.x20) = true := rfl
    rw [ht, Bool.or_true] at hnq
    exact Bool.noConfusion hnq
  constructor
  · intro he
    apply h1
    rw [← hr1, he]; rfl
  · intro he
    apply h2
    rw [← hr2, he]; rfl

theorem noQuantaRdAt_of_stepPrecond (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hpre : StepPrecond cid core shared env) :
    NoQuantaRdAt cid shared (core.pc &&& ~~~1#32) := by
  dsimp only [StepPrecond, NoQuantaRdAt] at hpre ⊢
  rw [htrap, hpwb] at hpre
  simp only [Bool.false_eq_true, ↓reduceIte] at hpre
  have hbd := bioDecode_picoLatchedWord cid shared (core.pc &&& ~~~1#32)
  cases hd : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) with
  | none =>
    rw [hd] at hpre
    exact ⟨hpre.1, hpre.2.1⟩
  | some d =>
    rw [hd] at hpre hbd
    exact dec_raddr_ne_20_of_bioDecode hbd hpre.1

theorem phwInvNext_of_compressed_aligned (cid : CoreId) (shared : BioSharedState)
    {pc32 : BitVec 32} (h0 : pc32.getLsbD 0 = false) (h1 : pc32.getLsbD 1 = false)
    (hcomp : (bioFetchHalf cid shared pc32).extractLsb' 0 2 ≠ 3#2)
    (m : PicoMemState) (hphw : m.prefetched_high_word = 1#1)
    (hclr : m.clear_prefetched_high_word_q = 0#1)
    (hbuf : m.mem_16bit_buffer = (bioReadWord32 cid shared pc32).extractLsb' 16 16) :
    PhwInvNext cid shared pc32 m := by
  have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = false :=
    beq_false_of_ne hcomp
  dsimp only [PhwInvNext]
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  have hbuf' : m.mem_16bit_buffer = bioFetchHalf cid shared (pc32 + 2#32) := by
    rw [hbuf]; exact (bioReadHalf_add2_same_word h0 h1).symm
  exact ⟨⟨Or.inr hclr, fun _ _ => hbuf'⟩, fun _ => ⟨hphw, hclr, hbuf'⟩⟩

theorem phwInvNext_of_32_aligned (cid : CoreId) (shared : BioSharedState)
    {pc32 : BitVec 32} (h0 : pc32.getLsbD 0 = false) (h1 : pc32.getLsbD 1 = false)
    (h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2)
    (m : PicoMemState) (hcl : PhwClean m) :
    PhwInvNext cid shared pc32 m := by
  have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = true := by simp [h32]
  have h4 : (pc32 + 4#32).getLsbD 1 = false := by rw [bv32_even_add4_lsb1 h0, h1]
  dsimp only [PhwInvNext]
  simp only [hbeq, ↓reduceIte]
  exact ⟨⟨hcl, fun h1' => absurd h1' (by rw [h4]; decide)⟩,
    fun h1' => absurd h1' (by rw [h4]; decide)⟩

theorem phwInvNext_of_compressed_unaligned (cid : CoreId) (shared : BioSharedState)
    {pc32 : BitVec 32} (h0 : pc32.getLsbD 0 = false) (h1 : pc32.getLsbD 1 = true)
    (hcomp : (bioFetchHalf cid shared pc32).extractLsb' 0 2 ≠ 3#2)
    (m : PicoMemState) (hcl : PhwClean m) :
    PhwInvNext cid shared pc32 m := by
  have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = false :=
    beq_false_of_ne hcomp
  have h2 : (pc32 + 2#32).getLsbD 1 = false := by rw [bv32_even_add2_lsb1 h0, h1]; rfl
  dsimp only [PhwInvNext]
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨hcl, fun h1' => absurd h1' (by rw [h2]; decide)⟩,
    fun h1' => absurd h1' (by rw [h2]; decide)⟩

theorem phwInvNext_of_32_unaligned (cid : CoreId) (shared : BioSharedState)
    {pc32 : BitVec 32} (h0 : pc32.getLsbD 0 = false) (h1 : pc32.getLsbD 1 = true)
    (h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2)
    (m : PicoMemState)
    (hphw : m.prefetched_high_word = 1#1) (hclr : m.clear_prefetched_high_word_q = 0#1)
    (hbuf : m.mem_16bit_buffer = (bioReadWord32 cid shared (pc32 + 2#32)).extractLsb' 16 16) :
    PhwInvNext cid shared pc32 m := by
  have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = true := by simp [h32]
  dsimp only [PhwInvNext]
  simp only [hbeq, ↓reduceIte]
  have hbuf' : m.mem_16bit_buffer = bioFetchHalf cid shared (pc32 + 4#32) := by
    rw [hbuf]; exact (bioReadHalf_add4_of_unaligned h0 h1).symm
  exact ⟨⟨Or.inr hclr, fun _ _ => hbuf'⟩, fun _ => ⟨hphw, hclr, hbuf'⟩⟩

theorem phwInv_of_zero (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32)
    (m : PicoMemState) (h : m.prefetched_high_word = 0#1) :
    PhwInv cid shared pc32 m :=
  ⟨Or.inl h, fun _ hphw => absurd (h.symm.trans hphw) (by decide)⟩

theorem decStage1_compressed_iff (d : PicoDecState) (w : BitVec 32)
    (hs1 : DecStage1Agrees d w) :
    (d.compressed_instr != 0#1) = ((w.extractLsb' 0 2) != 3#2) := by
  rcases hs1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hci⟩
  rw [hci]
  dsimp only [decodeStage1Eval]
  simp [QuartzSimp.bv1_ofBool_ne_zero]

theorem decStage1_sz_eq (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32)
    (d : PicoDecState) (hs1 : DecStage1Agrees d (picoLatchedWord cid shared pc32)) :
    (if d.compressed_instr != 0#1 then (2#32 : BitVec 32) else 4#32) =
      BitVec.ofNat 32 (if (bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2 then 4 else 2) := by
  rw [decStage1_compressed_iff d _ hs1]
  have hlo : (picoLatchedWord cid shared pc32).extractLsb' 0 2 =
      (bioFetchHalf cid shared pc32).extractLsb' 0 2 := by
    have h16 := picoLatchedWord_lo16 cid shared pc32
    rw [← h16]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have hlt : i < 16 := by omega
    simp [hlt]
  rw [hlo, bne]
  cases ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) <;> rfl

/-- Termination rank for the 7-node `FetchMemInv` DAG (bounded by 4). -/
@[expose] def fetchRank (m : PicoMemState) (d : PicoDecState) : Nat :=
  if d.decoder_trigger != 0#1 then 0
  else if m.mem_state == 3#2 then 1
  else if m.mem_state == 1#2 then
    if m.mem_la_secondword != 0#1 then 1
    else 2
  else if m.mem_do_rinst == 0#1 then 4
  else 3

/-! ## 6. Per-`cpu_state` Closed-Form FSM Projections (Zero Dead-Branch Explosion) -/

/-- Exact closed-form evaluation of `stepCpuFsmEval` in `cpuStateFetch` with `resetn = 1#1`,
`pcpi_valid = 0#1`, `pcpi_timeout_counter = 0xf#4`. -/
theorem stepCpuFsmEval_fetch_eq (inp : StepFsmIn)
    (hrst : inp.resetn = 1#1) (hcs : inp.exec.cpu_state = cpuStateFetch)
    (hpv : inp.exec.pcpi_valid = 0#1) (hptc : inp.exec.pcpi_timeout_counter ≠ 0#4) :
    let ex := inp.exec; let d := inp.dec; let m := inp.mem
    let f := fsmFetchEval inp
    let defTrig := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (inp.mem_done != 0#1))
    let clr := inp.mem_done != 0#1
    stepCpuFsmEval inp =
      { exec :=
          { reg_pc_hi := f.cur_pc_hi
          , reg_next_pc_hi := f.next_pc_hi
          , reg_op1 := ex.reg_op1
          , reg_op2 := ex.reg_op2
          , reg_out := 0#32
          , reg_sh := 0#5
          , alu_out_q := inp.alu_out
          , dbg_pc_hi := ex.reg_pc_hi.extractLsb' 0 11
          , pcpi_insn := ex.pcpi_insn
          , pcpi_valid := 0#1
          , pcpi_timeout_counter := 0xf#4
          , pcpi_timeout := 0#1
          , trap := 0#1
          , cpu_state := f.cpu_state
          , latched_store := 0#1
          , latched_stalu := 0#1
          , latched_branch := f.jal
          , latched_compr := d.compressed_instr
          , latched_is_lu := 0#1
          , latched_is_lh := 0#1
          , latched_is_lb := 0#1
          , latched_rd := d.decoded_rd }
      , next_mem_wordsize := 0#2
      , next_mem_do_prefetch := if clr then 0#1 else f.do_pref
      , next_mem_do_rinst := if clr then 0#1 else f.do_rinst
      , next_mem_do_rdata := if clr then 0#1 else m.mem_do_rdata
      , next_mem_do_wdata := if clr then 0#1 else m.mem_do_wdata
      , next_decoder_trigger := defTrig
      , next_decoder_pseudo := 0#1 } := by
  dsimp only [stepCpuFsmEval]
  have htcF : (inp.exec.pcpi_timeout_counter == 0#4) = false := beq_false_of_ne hptc
  rw [hrst, hcs, hpv, htcF]
  simp only [cpuStateFetch, cpuStateTrap, cpuStateLdRs1, cpuStateExec, cpuStateStmem,
    cpuStateLdmem, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Exact closed-form evaluation of `stepCpuFsmEval` in `cpuStateLdRs1` with `resetn = 1#1`. -/
theorem stepCpuFsmEval_ldRs1_eq (inp : StepFsmIn)
    (hrst : inp.resetn = 1#1) (hcs : inp.exec.cpu_state = cpuStateLdRs1) :
    let ex := inp.exec; let m := inp.mem
    let l1 := fsmLdRs1Eval inp
    let tcDec :=
      if ex.pcpi_timeout_counter != 0#4 then ex.pcpi_timeout_counter - 1#4
      else ex.pcpi_timeout_counter
    let tcNext :=
      if (ex.pcpi_valid != 0#1) && !(inp.pcpi_mul_wait != 0#1) then tcDec else 0xf#4
    let toNext := BitVec.ofBool (ex.pcpi_timeout_counter == 0#4)
    let defTrig := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (inp.mem_done != 0#1))
    let clr := inp.mem_done != 0#1
    stepCpuFsmEval inp =
      { exec :=
          { reg_pc_hi := ex.reg_pc_hi
          , reg_next_pc_hi := ex.reg_next_pc_hi
          , reg_op1 := l1.reg_op1
          , reg_op2 := l1.reg_op2
          , reg_out := l1.reg_out
          , reg_sh := l1.reg_sh
          , alu_out_q := inp.alu_out
          , dbg_pc_hi := ex.reg_pc_hi.extractLsb' 0 11
          , pcpi_insn := ex.pcpi_insn
          , pcpi_valid := l1.pcpi_valid
          , pcpi_timeout_counter := tcNext
          , pcpi_timeout := toNext
          , trap := 0#1
          , cpu_state := l1.cpu_state
          , latched_store := l1.latched_store
          , latched_stalu := ex.latched_stalu
          , latched_branch := ex.latched_branch
          , latched_compr := ex.latched_compr
          , latched_is_lu := ex.latched_is_lu
          , latched_is_lh := ex.latched_is_lh
          , latched_is_lb := ex.latched_is_lb
          , latched_rd := ex.latched_rd }
      , next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := if clr then 0#1 else m.mem_do_prefetch
      , next_mem_do_rinst := if clr then 0#1 else l1.do_rinst
      , next_mem_do_rdata := if clr then 0#1 else m.mem_do_rdata
      , next_mem_do_wdata := if clr then 0#1 else m.mem_do_wdata
      , next_decoder_trigger := defTrig
      , next_decoder_pseudo := 0#1 } := by
  dsimp only [stepCpuFsmEval]
  rw [hrst, hcs]
  simp only [cpuStateFetch, cpuStateTrap, cpuStateLdRs1, cpuStateExec, cpuStateStmem,
    cpuStateLdmem, QuartzSimp.bv1_one_ne_zero, Bool.true_and, Bool.false_or,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Exact closed-form evaluation of `stepCpuFsmEval` in `cpuStateExec` with `resetn = 1#1`,
`pcpi_valid = 0#1`, `pcpi_timeout_counter = 0xf#4`. -/
theorem stepCpuFsmEval_exec_eq (inp : StepFsmIn)
    (hrst : inp.resetn = 1#1) (hcs : inp.exec.cpu_state = cpuStateExec)
    (hpv : inp.exec.pcpi_valid = 0#1) (hptc : inp.exec.pcpi_timeout_counter ≠ 0#4) :
    let ex := inp.exec; let m := inp.mem
    let em := fsmExecMemEval inp
    let clr := inp.mem_done != 0#1
    stepCpuFsmEval inp =
      { exec :=
          { reg_pc_hi := ex.reg_pc_hi
          , reg_next_pc_hi := ex.reg_next_pc_hi
          , reg_op1 := ex.reg_op1
          , reg_op2 := ex.reg_op2
          , reg_out := em.e_reg_out
          , reg_sh := 0#5
          , alu_out_q := inp.alu_out
          , dbg_pc_hi := ex.reg_pc_hi.extractLsb' 0 11
          , pcpi_insn := ex.pcpi_insn
          , pcpi_valid := 0#1
          , pcpi_timeout_counter := 0xf#4
          , pcpi_timeout := 0#1
          , trap := 0#1
          , cpu_state := em.e_cpu_state
          , latched_store := em.e_lat_store
          , latched_stalu := em.e_lat_stalu
          , latched_branch := em.e_lat_branch
          , latched_compr := ex.latched_compr
          , latched_is_lu := ex.latched_is_lu
          , latched_is_lh := ex.latched_is_lh
          , latched_is_lb := ex.latched_is_lb
          , latched_rd := em.e_lat_rd }
      , next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := if clr then 0#1 else m.mem_do_prefetch
      , next_mem_do_rinst :=
          if em.e_set_rinst != 0#1 then 1#1 else if clr then 0#1 else m.mem_do_rinst
      , next_mem_do_rdata := if clr then 0#1 else m.mem_do_rdata
      , next_mem_do_wdata := if clr then 0#1 else m.mem_do_wdata
      , next_decoder_trigger := em.e_dec_trig
      , next_decoder_pseudo := 0#1 } := by
  dsimp only [stepCpuFsmEval]
  have htcF : (inp.exec.pcpi_timeout_counter == 0#4) = false := beq_false_of_ne hptc
  rw [hrst, hcs, hpv, htcF]
  simp only [cpuStateFetch, cpuStateTrap, cpuStateLdRs1, cpuStateExec, cpuStateStmem,
    cpuStateLdmem, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Exact closed-form evaluation of `stepCpuFsmEval` in `cpuStateLdmem` with `resetn = 1#1`,
`pcpi_valid = 0#1`, `pcpi_timeout_counter = 0xf#4`. -/
theorem stepCpuFsmEval_ldmem_eq (inp : StepFsmIn)
    (hrst : inp.resetn = 1#1) (hcs : inp.exec.cpu_state = cpuStateLdmem)
    (hpv : inp.exec.pcpi_valid = 0#1) (hptc : inp.exec.pcpi_timeout_counter ≠ 0#4) :
    let ex := inp.exec; let m := inp.mem
    let em := fsmExecMemEval inp
    let clr := inp.mem_done != 0#1
    stepCpuFsmEval inp =
      { exec :=
          { reg_pc_hi := ex.reg_pc_hi
          , reg_next_pc_hi := ex.reg_next_pc_hi
          , reg_op1 := em.l_op1
          , reg_op2 := ex.reg_op2
          , reg_out := em.l_reg_out
          , reg_sh := 0#5
          , alu_out_q := inp.alu_out
          , dbg_pc_hi := ex.reg_pc_hi.extractLsb' 0 11
          , pcpi_insn := ex.pcpi_insn
          , pcpi_valid := 0#1
          , pcpi_timeout_counter := 0xf#4
          , pcpi_timeout := 0#1
          , trap := 0#1
          , cpu_state := em.l_cpu_state
          , latched_store := 1#1
          , latched_stalu := ex.latched_stalu
          , latched_branch := ex.latched_branch
          , latched_compr := ex.latched_compr
          , latched_is_lu := em.l_lat_lu
          , latched_is_lh := em.l_lat_lh
          , latched_is_lb := em.l_lat_lb
          , latched_rd := ex.latched_rd }
      , next_mem_wordsize := em.l_ws
      , next_mem_do_prefetch := if clr then 0#1 else m.mem_do_prefetch
      , next_mem_do_rinst := if clr then 0#1 else m.mem_do_rinst
      , next_mem_do_rdata :=
          if em.l_launch != 0#1 then 1#1 else if clr then 0#1 else m.mem_do_rdata
      , next_mem_do_wdata := if clr then 0#1 else m.mem_do_wdata
      , next_decoder_trigger := em.l_dec_trig
      , next_decoder_pseudo := em.l_dec_pseudo } := by
  dsimp only [stepCpuFsmEval]
  have htcF : (inp.exec.pcpi_timeout_counter == 0#4) = false := beq_false_of_ne hptc
  rw [hrst, hcs, hpv, htcF]
  simp only [cpuStateFetch, cpuStateTrap, cpuStateLdRs1, cpuStateExec, cpuStateStmem,
    cpuStateLdmem, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Exact closed-form evaluation of `stepCpuFsmEval` in `cpuStateStmem` with `resetn = 1#1`,
`pcpi_valid = 0#1`, `pcpi_timeout_counter = 0xf#4`. -/
theorem stepCpuFsmEval_stmem_eq (inp : StepFsmIn)
    (hrst : inp.resetn = 1#1) (hcs : inp.exec.cpu_state = cpuStateStmem)
    (hpv : inp.exec.pcpi_valid = 0#1) (hptc : inp.exec.pcpi_timeout_counter ≠ 0#4) :
    let ex := inp.exec; let m := inp.mem
    let em := fsmExecMemEval inp
    let clr := inp.mem_done != 0#1
    stepCpuFsmEval inp =
      { exec :=
          { reg_pc_hi := ex.reg_pc_hi
          , reg_next_pc_hi := ex.reg_next_pc_hi
          , reg_op1 := em.s_op1
          , reg_op2 := ex.reg_op2
          , reg_out := 0#32
          , reg_sh := 0#5
          , alu_out_q := inp.alu_out
          , dbg_pc_hi := ex.reg_pc_hi.extractLsb' 0 11
          , pcpi_insn := ex.pcpi_insn
          , pcpi_valid := 0#1
          , pcpi_timeout_counter := 0xf#4
          , pcpi_timeout := 0#1
          , trap := 0#1
          , cpu_state := em.s_cpu_state
          , latched_store := ex.latched_store
          , latched_stalu := ex.latched_stalu
          , latched_branch := ex.latched_branch
          , latched_compr := ex.latched_compr
          , latched_is_lu := ex.latched_is_lu
          , latched_is_lh := ex.latched_is_lh
          , latched_is_lb := ex.latched_is_lb
          , latched_rd := ex.latched_rd }
      , next_mem_wordsize := em.s_ws
      , next_mem_do_prefetch := if clr then 0#1 else m.mem_do_prefetch
      , next_mem_do_rinst := if clr then 0#1 else m.mem_do_rinst
      , next_mem_do_rdata := if clr then 0#1 else m.mem_do_rdata
      , next_mem_do_wdata :=
          if em.s_launch != 0#1 then 1#1 else if clr then 0#1 else m.mem_do_wdata
      , next_decoder_trigger := em.s_dec_trig
      , next_decoder_pseudo := em.s_dec_pseudo } := by
  dsimp only [stepCpuFsmEval]
  have htcF : (inp.exec.pcpi_timeout_counter == 0#4) = false := beq_false_of_ne hptc
  rw [hrst, hcs, hpv, htcF]
  simp only [cpuStateFetch, cpuStateTrap, cpuStateLdRs1, cpuStateExec, cpuStateStmem,
    cpuStateLdmem, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Exact closed-form evaluation of `stepCpuFsmEval` in `cpuStateTrap` (`cpu_state` stays
`cpuStateTrap`, `trap` becomes `1#1`). -/
theorem stepCpuFsmEval_trap_cpu_state (inp : StepFsmIn)
    (hrst : inp.resetn = 1#1) (hcs : inp.exec.cpu_state = cpuStateTrap) :
    (stepCpuFsmEval inp).exec.cpu_state = cpuStateTrap ∧
    (stepCpuFsmEval inp).exec.trap = 1#1 := by
  dsimp only [stepCpuFsmEval]
  rw [hrst, hcs]
  simp only [cpuStateFetch, cpuStateTrap, cpuStateLdRs1, cpuStateExec, cpuStateStmem,
    cpuStateLdmem, QuartzSimp.bv1_one_ne_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreFromBoot0Core
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Real-Boot Developer-Board M2 Memory, Causal `MmioEnv` Patching & Return-Uniqueness Lemmas
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0RealEnv`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`):
1. `fiveCoreRealBootDmem x` & `fiveCoreRealBootEntryState x`: official `v0.10.0`
   `bao1x-boot0.img` at `0x6000_0000`, real `dev.key`-signed `vexStage1Bytes` at `0x6002_0000`,
   RRAM seed `x` at `0x6002_0500`, developer-board OWC bank (`OWC[58] = 1`, `OWC[59] = 1`,
   `OWC[85] = 15`, all other `125` slots incl. all `8` revocations `= 0`), zeroed 2 MiB SRAM,
   and all other addresses unmapped (`RealUnmappedAddr`).
2. `fiveCoreRealBootDmem_inv`: certifies `FiveCoreRealMemInv`, `MemHasSigHeader`,
   `∀ k, KeyNotRevoked`, and real RFC 8032 `ImageAcceptedUnderKey`.
3. Causal `MmioEnv` prefix-patching (`boot0Steps_tick_eq`, `boot0Steps_env_agree_lt`),
   halt-at-`BOOT1_START` (`boot0Steps_no_step_at_boot1`, `boot0Steps_le_of_halt`), and
   unique-visit / `FirstReturnSteps` (`boot0Steps_unique_visit_of_avoid`,
   `boot0Steps_firstReturn_of_avoid_and_noRevisit`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 1. Real-Boot M2 Memory (`fiveCoreRealBootDmem`) & Invariants -/

@[expose] public section

/-- Addresses strictly outside all 5 mapped M2 regions (`boot0`, `vexStage1Bytes`, RRAM seed,
OWC bank, and 2 MiB Main SRAM). Covers all M0/M1 peripherals, `DATA_SLOTS`, `KEY_SLOTS`, and IFR. -/
def RealUnmappedAddr (a : BitVec 32) : Prop :=
  ¬(BOOT0_START.toNat ≤ a.toNat ∧ a.toNat < BOOT0_START.toNat + bao1xBoot0Size) ∧
  ¬(BOOT1_START.toNat ≤ a.toNat ∧ a.toNat < BOOT1_START.toNat + vexStage1Bytes.size) ∧
  ¬(FIVE_CORE_SEED_ADDR.toNat ≤ a.toNat ∧ a.toNat < FIVE_CORE_SEED_ADDR.toNat + 4) ∧
  ¬(ONEWAY_START.toNat ≤ a.toNat ∧ a.toNat < ONEWAY_START.toNat + 4096) ∧
  ¬(SRAM_BASE.toNat ≤ a.toNat ∧ a.toNat < SRAM_TOP.toNat)

/-- Fast Boolean test for `RealUnmappedAddr`. -/
def realUnmappedAddrB (a : BitVec 32) : Bool :=
  let n := a.toNat
  !(0x6000_0000 ≤ n && n < 0x6000_0000 + 93296) &&
  !(0x6002_0000 ≤ n && n < 0x6002_0000 + 1056) &&
  !(0x6002_0500 ≤ n && n < 0x6002_0504) &&
  !(0x603d_a000 ≤ n && n < 0x603d_b000) &&
  !(0x6100_0000 ≤ n && n < 0x6120_0000)

/-- Exact developer-board OWC bank byte function (`[0x603d_a000, 0x603d_b000)`):
`OWC[58] = 1` (`BOOT0_ARB`), `OWC[59] = 1` (`BOOT1_ARB`), `OWC[85] = 15` (`DEVELOPER_MODE`),
all other bytes `0` (all 8 key-revocation slots `76..79`/`124..127` unrevoked, `AltBoot = 0`). -/
def realOwcByteAt (off : Nat) : UInt8 :=
  if off == 32 * 58 then 1
  else if off == 32 * 59 then 1
  else if off == 32 * 85 then 15
  else 0

/-- Exact developer-board OWC + unmapped-address memory invariant (preserved by `NonSramEq`). -/
def FiveCoreRealMemInv (x : BitVec 32) (dmem : Mem 32) : Prop :=
  Bao1xMmioMemLayout dmem ∧
  SramMapped dmem ∧
  FiveCoreMemLayout dmem x ∧
  (∀ off < 4096, dmem.get? (ONEWAY_START + BitVec.ofNat 32 off) = some (realOwcByteAt off)) ∧
  (∀ a : BitVec 32, RealUnmappedAddr a → dmem.get? a = none)

/-- Concrete developer-board M2 memory for full `0x6000_0000 → 0x6002_0000` real-boot execution:
`fiveCoreConcreteDmem x` with `OWC_BOOT0_ARB (58) := 1`, `OWC_BOOT1_ARB (59) := 1`, and
`OWC_DEVELOPER_MODE (85) := 15` (matching `anti_rollback = 1` and developer board wear-out). -/
def fiveCoreRealBootDmem (x : BitVec 32) : Mem 32 :=
  Mem.storeInt
    (Mem.storeInt
      (Mem.storeInt (fiveCoreConcreteDmem x) (owcAddr OWC_BOOT0_ARB) 4 1)
      (owcAddr OWC_BOOT1_ARB) 4 1)
    (owcAddr OWC_DEVELOPER_MODE) 4 15

/-- Concrete entry state literally at POR reset vector `BOOT0_START = 0x6000_0000` backed by
`fiveCoreRealBootDmem x`. -/
def fiveCoreRealBootEntryState (x : BitVec 32) : MmioState 32 where
  mach := ⟨{ regs := ({} : RegFile 32)
           , dmem := fiveCoreRealBootDmem x
           , csrs := ({ mtvec := BOOT0_START } : CsrFile 32) },
           pc64 PC_ENTRY_TRAMP0⟩
  mmioLog := []
  tick := 0

/-- `Boot0StepsAvoids env P n s0 s1`: `Boot0Steps env n s0 s1` where every strict prefix state
`0 ≤ j < n` satisfies `P (pc32 sj)`. -/
def Boot0StepsAvoids (env : MmioEnv 32) (P : BitVec 32 → Prop) (n : Nat)
    (s0 s1 : MmioState 32) : Prop :=
  Boot0Steps env n s0 s1 ∧
  ∀ j < n, ∀ sj, Boot0Steps env j s0 sj → P (pc32 sj)

end -- @[expose] public section

/-! ## 2. Real-Boot Memory Proofs -/

public section

theorem realUnmappedAddr_of_bool {a : BitVec 32} (h : realUnmappedAddrB a = true) :
    RealUnmappedAddr a := by
  have hSz0 : bao1xBoot0Size = 93296 := rfl
  have hSz1 : vexStage1Bytes.size = 1056 := vexStage1_partition_and_rodata_exact.2.2.2.1
  have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hB1 : BOOT1_START.toNat = 0x6002_0000 := by decide
  have hSd : FIVE_CORE_SEED_ADDR.toNat = 0x6002_0500 := by decide
  have hOw : ONEWAY_START.toNat = 0x603d_a000 := by decide
  have hSr0 : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hSr1 : SRAM_TOP.toNat = 0x6120_0000 := by decide
  unfold realUnmappedAddrB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  unfold RealUnmappedAddr
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · rcases h1 with ha | hb <;> omega
  · rcases h2 with ha | hb <;> omega
  · rcases h3 with ha | hb <;> omega
  · rcases h4 with ha | hb <;> omega
  · rcases h5 with ha | hb <;> omega

theorem realUnmapped_loadInt_none {dmem : Mem 32} {a : BitVec 32} {w : Nat}
    (hUnm : ∀ x, RealUnmappedAddr x → dmem.get? x = none)
    (hA : RealUnmappedAddr a) (hw : 0 < w) :
    Mem.loadInt dmem a w = none := by
  cases w with
  | zero => omega
  | succ k =>
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
    simp only [List.map_cons, BitVec.add_zero, hUnm a hA, List.mapM_cons, id_eq,
      Option.bind_eq_bind]; rfl

theorem nonSramEq_preserves_realMemInv {x : BitVec 32} {d1 d2 : Mem 32}
    (hEq : NonSramEq d1 d2) (hLay2 : Bao1xMmioMemLayout d2) (hSram2 : SramMapped d2)
    (hInv1 : FiveCoreRealMemInv x d1) : FiveCoreRealMemInv x d2 := by
  have ⟨hFc2, _, _, _⟩ := nonSramEq_preserves_fiveCore_and_owc hEq hLay2 hSram2 hInv1.2.2.1
  have hOw : ONEWAY_START.toNat = 0x603d_a000 := by decide
  have hSr0 : SRAM_BASE.toNat = 0x6100_0000 := by decide
  refine ⟨hLay2, hSram2, hFc2, fun off hoff => ?_, fun a ha => ?_⟩
  · rw [hEq _ (fun hc => by rw [bv32_add_ofNat_toNat (by omega)] at hc; omega)]
    exact hInv1.2.2.2.1 off hoff
  · rw [hEq a ha.2.2.2.2]; exact hInv1.2.2.2.2 a ha

end -- public section

private theorem storeInt_disj_get? {m : Mem 32} {a base : BitVec 32} {v : Int}
    (hDisj : ∀ j < 4, a ≠ base + BitVec.ofNat 32 j) :
    (Mem.storeInt m base 4 v).get? a = m.get? a := by
  rw [LeanQbe.T.mem_storeInt_def]
  exact storeBytes_get?_outside (by rw [Int.toBytes_length]; decide)
    (fun j hj => hDisj j (by rw [Int.toBytes_length] at hj; exact hj))

private theorem storeInt_in_get? {m : Mem 32} {base : BitVec 32} {v : Int} {j : Nat} (hj : j < 4) :
    (Mem.storeInt m base 4 v).get? (base + BitVec.ofNat 32 j) =
      some ((Int.toBytes 4 v)[j]'(by rw [Int.toBytes_length]; exact hj)) := by
  rw [LeanQbe.T.mem_storeInt_def]
  exact storeBytes_get?_inside (by rw [Int.toBytes_length]; decide)
    (by rw [Int.toBytes_length]; exact hj)

private theorem fiveCoreConcreteDmem_unmapped (x : BitVec 32) (a : BitVec 32)
    (hUnm : RealUnmappedAddr a) : (fiveCoreConcreteDmem x).get? a = none := by
  have hSz0 : bao1xBoot0Size = 93296 := rfl
  have hSz1 : vexStage1Bytes.size = 1056 := vexStage1_partition_and_rodata_exact.2.2.2.1
  have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hB1 : BOOT1_START.toNat = 0x6002_0000 := by decide
  have hSd : FIVE_CORE_SEED_ADDR.toNat = 0x6002_0500 := by decide
  have hOw : ONEWAY_START.toNat = 0x603d_a000 := by decide
  have hSr0 : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hSr1 : SRAM_TOP.toNat = 0x6120_0000 := by decide
  rcases hUnm with ⟨h0, h1, h2, h3, h4⟩
  unfold fiveCoreConcreteDmem fiveCoreBoot0BaseDmem
  rw [storeInt_disj_get? (fun j hj heq => by
    have hN := congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [storeBytes_get?_outside (by rw [List.length_replicate]; decide) (fun j hj heq => by
    rw [List.length_replicate] at hj
    have hN := congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [storeBytes_get?_outside (by rw [List.length_ofFn, hSz1]; decide) (fun j hj heq => by
    rw [List.length_ofFn, hSz1] at hj
    have hN := congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [storeBytes_get?_outside (by rw [List.length_replicate]; omega) (fun j hj heq => by
    rw [List.length_replicate] at hj
    have hN := congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [storeBytes_get?_outside (by rw [List.length_ofFn, hSz0]; decide) (fun j hj heq => by
    rw [List.length_ofFn, hSz0] at hj
    have hN := congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  simp [Std.ExtHashMap.get?_eq_getElem?]

private theorem fiveCoreConcreteDmem_owc_byte (x : BitVec 32) (off : Nat) (hOff : off < 4096) :
    (fiveCoreConcreteDmem x).get? (ONEWAY_START + BitVec.ofNat 32 off) = some 0 := by
  have hOw : ONEWAY_START.toNat = 0x603d_a000 := by decide
  have hSd : FIVE_CORE_SEED_ADDR.toNat = 0x6002_0500 := by decide
  unfold fiveCoreConcreteDmem
  rw [storeInt_disj_get? (fun j hj heq => by
    have hN := congrArg BitVec.toNat heq
    rw [bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [storeBytes_get?_inside (by rw [List.length_replicate]; decide)
    (by rw [List.length_replicate]; exact hOff), List.getElem_replicate]

private theorem loadInt_of_eq_on_span {d1 d2 : Mem 32} {addr : BitVec 32} {w : Nat}
    (h : ∀ i < w, d2.get? (addr + BitVec.ofNat 32 i) = d1.get? (addr + BitVec.ofNat 32 i)) :
    Mem.loadInt d2 addr w = Mem.loadInt d1 addr w := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
  rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
  apply List.map_congr_left; intro i hi; exact h i (List.mem_range.mp hi)

private theorem fiveCoreRealBootDmem_get?_outside_owc (x : BitVec 32) (a : BitVec 32)
    (hOut : ¬(ONEWAY_START.toNat ≤ a.toNat ∧ a.toNat < ONEWAY_START.toNat + 4096)) :
    (fiveCoreRealBootDmem x).get? a = (fiveCoreConcreteDmem x).get? a := by
  have hOw : ONEWAY_START.toNat = 0x603d_a000 := by decide
  have h58 : (owcAddr OWC_BOOT0_ARB).toNat = 0x603d_a740 := by decide
  have h59 : (owcAddr OWC_BOOT1_ARB).toNat = 0x603d_a760 := by decide
  have h85 : (owcAddr OWC_DEVELOPER_MODE).toNat = 0x603d_aaa0 := by decide
  unfold fiveCoreRealBootDmem
  rw [storeInt_disj_get? (fun j hj heq => by
    have hN := congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [storeInt_disj_get? (fun j hj heq => by
    have hN := congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [storeInt_disj_get? (fun j hj heq => by
    have hN := congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]

public section

/-- Complete memory & RFC 8032 acceptance certificate for `fiveCoreRealBootDmem x`. -/
theorem fiveCoreRealBootDmem_inv (x : BitVec 32) :
    FiveCoreRealMemInv x (fiveCoreRealBootDmem x) ∧
    MemHasSigHeader (fiveCoreRealBootDmem x) BOOT1_START vexStage1SigHeader ∧
    (∀ k : Fin 4, KeyNotRevoked (fiveCoreRealBootDmem x) k) ∧
    ImageAcceptedUnderKey rfc8032Ed25519phStrictOracle (fiveCoreRealBootDmem x)
      BOOT1_START vexStage1SigHeader ⟨3, by decide⟩ ∧
    ImageAcceptedUnderKey rfc8032Ed25519phOracle (fiveCoreRealBootDmem x)
      BOOT1_START vexStage1SigHeader ⟨3, by decide⟩ := by
  have hConc := fiveCoreConcreteDmem_layout x
  have hOw : ONEWAY_START.toNat = 0x603d_a000 := by decide
  have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hB1 : BOOT1_START.toNat = 0x6002_0000 := by decide
  have hSd : FIVE_CORE_SEED_ADDR.toNat = 0x6002_0500 := by decide
  have hSr0 : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hSr1 : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hSz0 : bao1xBoot0Size = 93296 := rfl
  have hSz1 : vexStage1Bytes.size = 1056 := vexStage1_partition_and_rodata_exact.2.2.2.1
  have hUnm : ∀ a, RealUnmappedAddr a → (fiveCoreRealBootDmem x).get? a = none := fun a ha => by
    rw [fiveCoreRealBootDmem_get?_outside_owc x a ha.2.2.2.1]
    exact fiveCoreConcreteDmem_unmapped x a ha
  have hLay : Bao1xMmioMemLayout (fiveCoreRealBootDmem x) := by
    refine ⟨fun a hAp w hw => ?_, fun off ho => ?_, fun off ho => ?_, fun off ho => ?_⟩
    · have hOut : RealUnmappedAddr a := by
        have hNotM2 : a.toNat < 0x6000_0000 ∨ 0x8000_0000 ≤ a.toNat := by
          unfold boot0Aperture at hAp; dsimp only at hAp
          have hDiv : (a.extractLsb' 28 4).toNat = (a.toNat >>> 28) % 16 :=
            BitVec.extractLsb'_toNat ..
          have hLt := a.isLt
          have hMod : a.toNat / 268435456 % 16 = a.toNat / 268435456 := Nat.mod_eq_of_lt (by omega)
          rcases hAp with h | h <;> split at h
          · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with hc | hc
            · have hN := congrArg BitVec.toNat hc
              rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
              change a.toNat / 268435456 % 16 = 4 at hN; rw [hMod] at hN; omega
            · have hN := congrArg BitVec.toNat hc
              rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
              change a.toNat / 268435456 % 16 = 5 at hN; rw [hMod] at hN; omega
          · split at h
            · cases h
            · split at h <;> cases h
          · cases h
          · split at h
            · rename_i hc
              have hN := congrArg BitVec.toNat (beq_iff_eq.mp hc)
              rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
              change a.toNat / 268435456 % 16 = 14 at hN; rw [hMod] at hN; omega
            · split at h <;> cases h
        unfold RealUnmappedAddr; omega
      exact realUnmapped_loadInt_none hUnm hOut hw
    · rw [loadInt_of_eq_on_span (fun i hi => fiveCoreRealBootDmem_get?_outside_owc x _ (fun hc => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)] at hc; omega))]
      exact hConc.1.2.1 off ho
    · rw [loadInt_of_eq_on_span (fun i hi => fiveCoreRealBootDmem_get?_outside_owc x _ (fun hc => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)] at hc; omega))]
      exact hConc.1.2.2.1 off ho
    · rw [loadInt_of_eq_on_span (fun i hi => fiveCoreRealBootDmem_get?_outside_owc x _ (fun hc => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)] at hc; omega))]
      exact hConc.1.2.2.2 off ho
  have hSram : SramMapped (fiveCoreRealBootDmem x) := fun a h1 h2 => by
    rw [fiveCoreRealBootDmem_get?_outside_owc x a (by omega)]; exact hConc.2.1 a h1 h2
  have hFc : FiveCoreMemLayout (fiveCoreRealBootDmem x) x := by
    refine ⟨hLay, fun off ho => ?_, ?_, ?_⟩
    · rw [loadInt_of_eq_on_span (fun i hi => fiveCoreRealBootDmem_get?_outside_owc x _ (fun hc => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)] at hc; omega))]
      exact hConc.2.2.1.2.1 off ho
    · rw [loadInt_of_eq_on_span (fun i hi => fiveCoreRealBootDmem_get?_outside_owc x _ (fun hc => by
        rw [bv32_add_ofNat_toNat (by omega)] at hc; omega))]
      exact hConc.2.2.1.2.2.1
    · exact sram_loadInt_isSome hSram
        (by unfold InSramSpan FIVE_CORE_RESULT_ADDR SRAM_BASE SRAM_TOP; decide)
  have hOwcBytes : ∀ off < 4096,
      (fiveCoreRealBootDmem x).get? (ONEWAY_START + BitVec.ofNat 32 off) =
        some (realOwcByteAt off) := by
    intro off hoff
    have h58 : (owcAddr OWC_BOOT0_ARB).toNat = 0x603d_a740 := by decide
    have h59 : (owcAddr OWC_BOOT1_ARB).toNat = 0x603d_a760 := by decide
    have h85 : (owcAddr OWC_DEVELOPER_MODE).toNat = 0x603d_aaa0 := by decide
    have hOffTo : (ONEWAY_START + BitVec.ofNat 32 off).toNat = 0x603d_a000 + off :=
      bv32_add_ofNat_toNat (by omega)
    unfold fiveCoreRealBootDmem
    by_cases c85 : 32 * 85 ≤ off ∧ off < 32 * 85 + 4
    · have hEq : ONEWAY_START + BitVec.ofNat 32 off =
          owcAddr OWC_DEVELOPER_MODE + BitVec.ofNat 32 (off - 32 * 85) := by
        apply BitVec.eq_of_toNat_eq; rw [hOffTo, bv32_add_ofNat_toNat (by omega)]; omega
      rw [hEq, storeInt_in_get? (by omega)]
      have hB : off = 32 * 85 ∨ off = 32 * 85 + 1 ∨ off = 32 * 85 + 2 ∨ off = 32 * 85 + 3 := by
        omega
      rcases hB with rfl | rfl | rfl | rfl <;> rfl
    · rw [storeInt_disj_get? (fun j hj heq => by
        have hN := congrArg BitVec.toNat heq; rw [hOffTo, bv32_add_ofNat_toNat (by omega)] at hN
        omega)]
      by_cases c59 : 32 * 59 ≤ off ∧ off < 32 * 59 + 4
      · have hEq : ONEWAY_START + BitVec.ofNat 32 off =
            owcAddr OWC_BOOT1_ARB + BitVec.ofNat 32 (off - 32 * 59) := by
          apply BitVec.eq_of_toNat_eq; rw [hOffTo, bv32_add_ofNat_toNat (by omega)]; omega
        rw [hEq, storeInt_in_get? (by omega)]
        have hB : off = 32 * 59 ∨ off = 32 * 59 + 1 ∨ off = 32 * 59 + 2 ∨ off = 32 * 59 + 3 := by
          omega
        rcases hB with rfl | rfl | rfl | rfl <;> rfl
      · rw [storeInt_disj_get? (fun j hj heq => by
          have hN := congrArg BitVec.toNat heq; rw [hOffTo, bv32_add_ofNat_toNat (by omega)] at hN
          omega)]
        by_cases c58 : 32 * 58 ≤ off ∧ off < 32 * 58 + 4
        · have hEq : ONEWAY_START + BitVec.ofNat 32 off =
              owcAddr OWC_BOOT0_ARB + BitVec.ofNat 32 (off - 32 * 58) := by
            apply BitVec.eq_of_toNat_eq; rw [hOffTo, bv32_add_ofNat_toNat (by omega)]; omega
          rw [hEq, storeInt_in_get? (by omega)]
          have hB : off = 32 * 58 ∨ off = 32 * 58 + 1 ∨ off = 32 * 58 + 2 ∨ off = 32 * 58 + 3 := by
            omega
          rcases hB with rfl | rfl | rfl | rfl <;> rfl
        · rw [storeInt_disj_get? (fun j hj heq => by
            have hN := congrArg BitVec.toNat heq; rw [hOffTo, bv32_add_ofNat_toNat (by omega)] at hN
            omega), fiveCoreConcreteDmem_owc_byte x off hoff]
          have hz : realOwcByteAt off = 0 := by
            unfold realOwcByteAt
            simp only [beq_false_of_ne (show off ≠ 32 * 58 by omega),
              beq_false_of_ne (show off ≠ 32 * 59 by omega),
              beq_false_of_ne (show off ≠ 32 * 85 by omega), Bool.false_eq_true, ↓reduceIte]
          rw [hz]
  have hNoRev : ∀ k : Fin 4, KeyNotRevoked (fiveCoreRealBootDmem x) k := by
    have hSlot0 : ∀ idx, idx < 128 → idx ≠ 58 → idx ≠ 59 → idx ≠ 85 →
        memLoadU32 (fiveCoreRealBootDmem x) (owcAddr idx) 0#32 := by
      intro idx hlt h58 h59 h85
      unfold memLoadU32 owcAddr OWC_STRIDE_BYTES
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
      have hG : ∀ j < 4,
          (fiveCoreRealBootDmem x).get? (ONEWAY_START + BitVec.ofNat 32 (32 * idx) +
            BitVec.ofNat 32 j) = some 0 := fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hOwcBytes (32 * idx + j) (by omega)]
        have hz : realOwcByteAt (32 * idx + j) = 0 := by
          unfold realOwcByteAt
          simp only [beq_false_of_ne (show 32 * idx + j ≠ 32 * 58 by omega),
            beq_false_of_ne (show 32 * idx + j ≠ 32 * 59 by omega),
            beq_false_of_ne (show 32 * idx + j ≠ 32 * 85 by omega), Bool.false_eq_true, ↓reduceIte]
        rw [hz]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
        List.map_cons, List.map_nil, hG 0 (by decide), hG 1 (by decide), hG 2 (by decide),
        hG 3 (by decide)]
      rfl
    intro ⟨k, hk⟩
    exact ⟨hSlot0 (OWC_BOOT0_REV_BASE + k) (by unfold OWC_BOOT0_REV_BASE; omega)
        (by unfold OWC_BOOT0_REV_BASE; omega) (by unfold OWC_BOOT0_REV_BASE; omega)
        (by unfold OWC_BOOT0_REV_BASE; omega),
      hSlot0 (OWC_BOOT0_REV_DUPE_BASE + k) (by unfold OWC_BOOT0_REV_DUPE_BASE; omega)
        (by unfold OWC_BOOT0_REV_DUPE_BASE; omega) (by unfold OWC_BOOT0_REV_DUPE_BASE; omega)
        (by unfold OWC_BOOT0_REV_DUPE_BASE; omega)⟩
  have ⟨hAccS, hAccR⟩ := (vexStage1_rfc8032_ed25519ph_valid hFc).2.2.2.2 (hNoRev ⟨3, by decide⟩)
  exact ⟨⟨hLay, hSram, hFc, hOwcBytes, hUnm⟩, fiveCoreMemLayout_has_sigHeader hFc,
    hNoRev, hAccS, hAccR⟩

end -- public section

/-! ## 3. Causal `MmioEnv` Prefix-Patching & Unique-Visit / `FirstReturnSteps` Lemmas -/

private theorem evalEffectsMmio_env_eq (env1 env2 : MmioEnv 32)
    (orig : MachineState 32) (tick : Nat) (log : List (MmioEvent 32)) (e : Effects 32)
    (uCause : Nat) (hR : env2.mmioRead tick = env1.mmioRead tick) :
    evalEffectsMmio bao1xCfg.priv env2 orig tick log e uCause =
      evalEffectsMmio bao1xCfg.priv env1 orig tick log e uCause := by
  induction e generalizing log with
  | done _ | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_rmw _ _ _ _ _ _ | undefined _ => rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () log
  | nonmem_load _ addr bits _ ih =>
    simp only [evalEffectsMmio, hR]; exact ih _ _ _
  | nonmem_store _ _ _ _ ih =>
    simp only [evalEffectsMmio]; exact ih _ _

private theorem mmioByteStep_tick_eq_gen (img : ByteArray) {env : MmioEnv bao1xCfg.bits}
    {s0 s1 : MmioState bao1xCfg.bits}
    (h : MmioByteStep bao1xCfg img BOOT0_START env s0 s1) : s1.tick = s0.tick + 1 := by
  rcases h with ⟨_, hE⟩; dsimp only at hE
  cases hEv : evalEffectsMmio bao1xCfg.priv env _ s0.tick s0.mmioLog _ _ with
  | none => rw [hEv] at hE; exact False.elim hE
  | some p => rw [hEv] at hE; subst hE; rfl

private theorem mmioByteSteps_tick_eq_gen (img : ByteArray) {env : MmioEnv bao1xCfg.bits}
    {n : Nat} {s0 s1 : MmioState bao1xCfg.bits}
    (h : MmioByteSteps bao1xCfg img BOOT0_START env n s0 s1) : s1.tick = s0.tick + n := by
  induction h with
  | refl _ => omega
  | step hs _ ih => rw [ih, mmioByteStep_tick_eq_gen img hs]; omega

private theorem mmioByteSteps_env_agree_lt_gen (img : ByteArray)
    {env1 env2 : MmioEnv bao1xCfg.bits} {n : Nat} {s0 s1 : MmioState bao1xCfg.bits}
    (h : MmioByteSteps bao1xCfg img BOOT0_START env1 n s0 s1)
    (hR : ∀ t, s0.tick ≤ t → t < s0.tick + n → env2.mmioRead t = env1.mmioRead t)
    (hM : ∀ t, s0.tick ≤ t → t < s0.tick + n → env2.extMip t = env1.extMip t) :
    MmioByteSteps bao1xCfg img BOOT0_START env2 n s0 s1 := by
  induction h with
  | refl _ => exact .refl _
  | @step m a b c hs hrest ih =>
    have hTickB := mmioByteStep_tick_eq_gen img hs
    have hs2 : MmioByteStep bao1xCfg img BOOT0_START env2 a b := by
      rcases hs with ⟨hIn, hE⟩; refine ⟨hIn, ?_⟩; dsimp only at hE ⊢
      have hM0 := hM a.tick (Nat.le_refl _) (by omega)
      have hR0 := hR a.tick (Nat.le_refl _) (by omega)
      rw [hM0, evalEffectsMmio_env_eq env1 env2 _ _ _ _ _ hR0]; exact hE
    exact .step hs2 (ih (fun t h1 h2 => hR t (by omega) (by omega))
      (fun t h1 h2 => hM t (by omega) (by omega)))

private theorem mmioByteStep_no_step_at_boot1_gen (img : ByteArray) (hSz : img.size = 93296)
    {env : MmioEnv bao1xCfg.bits} {st st' : MmioState bao1xCfg.bits}
    (hPc : st.mach.pc = pc64 BOOT1_START) :
    ¬ MmioByteStep bao1xCfg img BOOT0_START env st st' := by
  intro ⟨hIn, _⟩
  rw [hPc, hSz] at hIn
  have hF : pcInImage BOOT0_START 93296 (pc64 BOOT1_START) = false := by decide
  rw [hF] at hIn; cases hIn

private theorem mmioByteSteps_split_le_gen (img : ByteArray) {env : MmioEnv bao1xCfg.bits} :
    ∀ {n m : Nat} {s0 s1 s2 : MmioState bao1xCfg.bits},
      m ≤ n → MmioByteSteps bao1xCfg img BOOT0_START env n s0 s1 →
      MmioByteSteps bao1xCfg img BOOT0_START env m s0 s2 →
      MmioByteSteps bao1xCfg img BOOT0_START env (n - m) s2 s1
  | _, 0, _, _, _, _, hN, hM => by cases hM; simpa using hN
  | 0, _ + 1, _, _, _, hLe, _, _ => by omega
  | n + 1, m + 1, _, _, _, hLe, .step h1 hR1, .step h2 hR2 => by
    have hEq := MmioByteStep.deterministic h1 h2; subst hEq
    simpa [Nat.succ_sub_succ] using mmioByteSteps_split_le_gen img (by omega) hR1 hR2

private theorem mmioByteSteps_le_of_halt_gen (img : ByteArray) (hSz : img.size = 93296)
    {env : MmioEnv bao1xCfg.bits} {N n : Nat} {s0 sHalt s' : MmioState bao1xCfg.bits}
    (hN : MmioByteSteps bao1xCfg img BOOT0_START env N s0 sHalt)
    (hHalt : sHalt.mach.pc = pc64 BOOT1_START)
    (hSteps : MmioByteSteps bao1xCfg img BOOT0_START env n s0 s') : n ≤ N := by
  by_cases hLe : n ≤ N
  · exact hLe
  · exfalso
    have hTail := mmioByteSteps_split_le_gen img (show N ≤ n by omega) hSteps hN
    cases hPos : n - N with
    | zero => omega
    | succ k =>
      rw [hPos] at hTail; cases hTail with
      | step hOne _ => exact mmioByteStep_no_step_at_boot1_gen img hSz hHalt hOne

public section

theorem boot0Steps_tick_eq {env : MmioEnv 32} {n : Nat} {s0 s1 : MmioState 32}
    (h : Boot0Steps env n s0 s1) : s1.tick = s0.tick + n :=
  mmioByteSteps_tick_eq_gen bao1xBoot0Bytes h

theorem boot0Steps_env_agree_lt {env1 env2 : MmioEnv 32} {n : Nat} {s0 s1 : MmioState 32}
    (h : Boot0Steps env1 n s0 s1)
    (hR : ∀ t, s0.tick ≤ t → t < s0.tick + n → env2.mmioRead t = env1.mmioRead t)
    (hM : ∀ t, s0.tick ≤ t → t < s0.tick + n → env2.extMip t = env1.extMip t) :
    Boot0Steps env2 n s0 s1 :=
  mmioByteSteps_env_agree_lt_gen bao1xBoot0Bytes h hR hM

theorem boot0Steps_no_step_at_boot1 {env : MmioEnv 32} {st st' : MmioState 32}
    (hPc : st.mach.pc = pc64 BOOT1_START) : ¬ Boot0Step env st st' :=
  mmioByteStep_no_step_at_boot1_gen bao1xBoot0Bytes bao1xBoot0Bytes_size hPc

theorem boot0Steps_split_le {env : MmioEnv 32} {n m : Nat} {s0 s1 s2 : MmioState 32}
    (hLe : m ≤ n) (hN : Boot0Steps env n s0 s1) (hM : Boot0Steps env m s0 s2) :
    Boot0Steps env (n - m) s2 s1 :=
  mmioByteSteps_split_le_gen bao1xBoot0Bytes hLe hN hM

theorem boot0Steps_le_of_halt {env : MmioEnv 32} {N n : Nat} {s0 sHalt s' : MmioState 32}
    (hN : Boot0Steps env N s0 sHalt) (hHalt : sHalt.mach.pc = pc64 BOOT1_START)
    (hSteps : Boot0Steps env n s0 s') : n ≤ N :=
  mmioByteSteps_le_of_halt_gen bao1xBoot0Bytes bao1xBoot0Bytes_size hN hHalt hSteps

theorem boot0StepsAvoids_trans {env : MmioEnv 32} {P : BitVec 32 → Prop} {n1 n2 : Nat}
    {s0 s1 s2 : MmioState 32}
    (h1 : Boot0StepsAvoids env P n1 s0 s1) (h2 : Boot0StepsAvoids env P n2 s1 s2) :
    Boot0StepsAvoids env P (n1 + n2) s0 s2 := by
  refine ⟨boot0Steps_trans h1.1 h2.1, fun j hj sj hsj => ?_⟩
  by_cases hlt : j < n1
  · exact h1.2 j hlt sj hsj
  · have hRem := boot0Steps_split_le (show n1 ≤ j by omega) hsj h1.1
    exact h2.2 (j - n1) (by omega) sj hRem

theorem boot0Steps_unique_visit_of_avoid {env : MmioEnv 32} {n1 n2 : Nat}
    {targetPc : BitVec 32} {s0 sMid sHalt : MmioState 32}
    (hPre : Boot0StepsAvoids env (fun p => p ≠ targetPc) n1 s0 sMid)
    (_hMidPc : sMid.mach.pc = pc64 targetPc)
    (hPost : Boot0Steps env n2 sMid sHalt)
    (hPostAvoid : ∀ j, 0 < j → j ≤ n2 → ∀ sj, Boot0Steps env j sMid sj → pc32 sj ≠ targetPc)
    (hHalt : sHalt.mach.pc = pc64 BOOT1_START) :
    ∀ n st', Boot0Steps env n s0 st' → st'.mach.pc = pc64 targetPc →
      n = n1 ∧ st' = sMid := by
  intro n st' hSt hPc'
  have hLeAll : n ≤ n1 + n2 := boot0Steps_le_of_halt (boot0Steps_trans hPre.1 hPost) hHalt hSt
  have hPc32 : pc32 st' = targetPc := by unfold pc32; rw [hPc', pc32_pc64]
  by_cases hlt : n < n1
  · exact absurd hPc32 (hPre.2 n hlt st' hSt)
  · by_cases hgt : n1 < n
    · have hRem := boot0Steps_split_le (show n1 ≤ n by omega) hSt hPre.1
      exact absurd hPc32 (hPostAvoid (n - n1) (by omega) (by omega) st' hRem)
    · have hEq : n = n1 := by omega
      subst hEq; exact ⟨rfl, MmioByteSteps.deterministic hSt hPre.1⟩

theorem boot0Steps_firstReturn_of_avoid_and_noRevisit {env : MmioEnv 32} {n1 n2 : Nat}
    {retPc : BitVec 32} {sCall sRet sHalt : MmioState 32}
    (hPre : Boot0StepsAvoids env (fun p => p ≠ retPc) n1 sCall sRet)
    (hRetPc : sRet.mach.pc = pc64 retPc)
    (hPost : Boot0Steps env n2 sRet sHalt)
    (hPostAvoid : ∀ j, 0 < j → j ≤ n2 → ∀ sj, Boot0Steps env j sRet sj → pc32 sj ≠ retPc)
    (hHalt : sHalt.mach.pc = pc64 BOOT1_START) :
    FirstReturnSteps env n1 retPc sCall sRet ∧
    ∀ n st', Boot0Steps env n sCall st' → st'.mach.pc = pc64 retPc →
      FirstReturnSteps env n retPc sCall st' := by
  have hFirst : FirstReturnSteps env n1 retPc sCall sRet :=
    ⟨hPre.1, hRetPc, fun j hj sj hsj hEq =>
      hPre.2 j hj sj hsj (by unfold pc32; rw [hEq, pc32_pc64])⟩
  refine ⟨hFirst, fun n st' hSt hPc => ?_⟩
  obtain ⟨rfl, rfl⟩ := boot0Steps_unique_visit_of_avoid hPre hRetPc hPost hPostAvoid hHalt n st'
    hSt hPc
  exact hFirst

end -- public section

/-! ## 4. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreRealBootDmem_inv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCoreRealBootDmem_inv

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.boot0Steps_env_agree_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boot0Steps_env_agree_lt

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.boot0Steps_firstReturn_of_avoid_and_noRevisit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boot0Steps_firstReturn_of_avoid_and_noRevisit

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioIsaProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreVexStage1Proof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Bao1xBoot0EndToEnd
import LeanQbe.T.OpsLemmas

/-!
# End-to-End 5-Core `boot0 → Vex Stage-1 → AmbaBus → 4 BIO Cores → Vex Readback` Composition
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Handoff`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`)
composition of `Bao1xBoot0EndToEnd` (`v0.10.0` `bao1x-boot0.img`), Wave 2A (`FiveCoreBioIsaProof`),
and Wave 2B (`FiveCoreVexStage1Proof`) into the complete 5-core Baochip-1x ISA handoff theorems:

1. **Wave 2A ↔ Wave 2B Contract Closure:**
   - `fiveCoreBioInv_done_mono`: DONE (`event[0] = 1`) is monotonic under all non-host BIO steps.
   - `fiveCoreBioPipelineContract`: instantiates `BioPipelineContract x (FiveCoreBioInv x)`.
   - `fiveCoreBioProgressWitness`: instantiates `BioProgressWitness x` from
     `fiveCore_bioSystem_reaches_ready_and_done`.
2. **Unified 5-Core M2 Memory & Concrete States:**
   - `fiveCoreConcreteDmem (x : BitVec 32)`: places `bao1x-boot0.img` (`93,296` B) at
     `BOOT0_START = 0x6000_0000`, `vexStage1Bytes` (`284` B) at `BOOT1_START = 0x6002_0000`,
     2 MiB zeroed Main SRAM at `[SRAM_BASE, SRAM_TOP)`, and little-endian `x` at
     `FIVE_CORE_SEED_ADDR = 0x6101_0000`, with all M0/M1 addresses unmapped.
   - `fiveCoreConcreteDmem_layout`: satisfies `Bao1xMmioMemLayout`, `SramMapped`,
     `FiveCoreMemLayout`, and `memLoadU32 _ FIVE_CORE_SEED_ADDR x`.
   - `fiveCoreConcreteJumpState (x : BitVec 32)`: concrete `PC_JUMP_TO_ENTRY` (`0x6000_6a54`)
     state backed by `fiveCoreConcreteDmem x`.
3. **End-to-End 5-Core Composition & Concrete Adversarial Non-Vacuity Witness:**
   - `bao1xBoot0_jumpTo_exec_exact`: exact `8`-step `v0.10.0` `boot0::jump_to` machine-code
     execution preserving `dmem` and `mmioLog` and landing at `pc64 BOOT1_START`.
   - `fiveCore_boot0_handoff_safety` & `fiveCore_rustEntry_to_fiveCore_safety`: universal safety
     from any `JumpedToBoot1 stBoot1 BOOT1_START` (or `RustEntryBootRun`) across all `FiveCoreSteps`
     reaching `VEX_DONE_PC`.
   - `fiveCore_boot0_jumpTo_all5Cores_endToEnd`: unified parametric composition for ANY `env`,
     `oracle`, symbolic `x`, arbitrary `initRams`, arbitrary `initLatch`, and arbitrary
     `initPclkSnap`, combining `bao1xBoot0_v0100_verified_endToEnd`, `8` real `Boot0Steps` lifted
     into `FiveCoreSteps`, zero-state-patching continuation through Vex Stage-1 + all 4 BIO cores
     to `VEX_DONE_PC`, and universal adversarial safety from `stBoot1`.
   - `fiveCore_boot0_handoff_witness_10`: zero-hypothesis concrete adversarial non-vacuity witness
     (`x = 10#32 → 435#32`) with dirty `0xDEAD_BEEF` IMEMs, dirty `0xCAFE_BABE` `imemLatch`,
     dirty `0xFFFF_FFFF` / `0xFFFF` / `0xBAD0_0BAD` `pclkSnap`, and 4-core necessity
     (`fiveCore_bioSystem_requires_all_4_cores`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Private Helpers for Wave 2A ↔ Wave 2B Closure & Unified M2 Memory -/

private theorem bioLoadedReadyState_restart_idem {bio : BioSystem}
    (hR : BioLoadedReadyState bio) :
    applyHostAction bio (.setCoreCtrl (packCoreEn bio.coreEnabled) 0xF#4) = bio := by
  rcases bio with ⟨cores, en, qe, ⟨fifos, gpio, ev, fe, im, ext, flt, irq⟩⟩
  rcases hR with ⟨hEn, hC, hF, _⟩
  dsimp only at hEn hC hF
  subst hEn; subst hC; subst hF
  simp only [applyHostAction, Vec4.get, Vec4.replicate, BioCoreState.reset,
    BioFifo.clear, BioFifo.peek]
  rfl

private theorem fin4_cases_local (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private theorem releaseQuantumCore_noop_of_not_waiting_local (sys : BioSystem)
    (mask : BitVec 4) (clkCounts : Vec4 (BitVec 30)) (cid : CoreId)
    (hnowait : isWaitingQuantum cid (sys.cores.get cid) sys.shared = false) :
    let s' := releaseQuantumCore sys mask clkCounts cid
    s'.cores = sys.cores ∧ s'.coreEnabled = sys.coreEnabled ∧ s'.shared = sys.shared := by
  unfold releaseQuantumCore
  cases hm : mask.getLsbD cid.val
  · simp only [Bool.not_false, ↓reduceIte, and_self]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases he : sys.coreEnabled.get cid
    · simp only [Bool.not_false, ↓reduceIte, and_self]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnowait, and_self]

private theorem done_stage_extract {x : BitVec 32} {sys : BioSystem}
    (hInv : FiveCoreBioInv x true sys)
    (hDone : sys.shared.eventBits.getLsbD 0 = true) :
    sys.coreEnabled = Vec4.replicate true ∧
    AllBioProgsLoaded sys.shared.imems ∧
    (∀ c : CoreId, (sys.cores.get c).trapped = false ∧ (sys.cores.get c).pendingWb = none) ∧
    (sys.cores.get 0).pc = 24#32 ∧ (sys.cores.get 1).pc = 12#32 ∧
    (sys.cores.get 2).pc = 20#32 ∧
    ((sys.cores.get 3).pc = 24#32 ∨ (sys.cores.get 3).pc = 28#32) ∧
    sys.shared.eventBits = 3#24 := by
  rcases hInv with ⟨hBase, ph, hPh⟩
  have htr : ∀ c : CoreId,
      (sys.cores.get c).trapped = false ∧ (sys.cores.get c).pendingWb = none :=
    fun c => ⟨(hBase.2.2 c).1, (hBase.2.2 c).2.1⟩
  cases ph with
  | core0 s =>
    rcases s with ⟨sv, hsv⟩; rcases hPh with ⟨_, _, _, _, _, _, _, hst⟩
    match sv, hsv with
    | 0, _ | 1, _ => rw [hst.2.1] at hDone; cases hDone
    | 2, _ | 4, _ | 5, _ => rw [hst.2.2.2.1] at hDone; cases hDone
    | 3, _ => rw [hst.2.2.2.2.1] at hDone; cases hDone
  | core1 _ => rw [hPh.2.2.2.2.2.2.2.1] at hDone; cases hDone
  | core2 _ => rw [hPh.2.2.2.2.2.2.2.1] at hDone; cases hDone
  | core3 s =>
    rcases s with ⟨sv, hsv⟩; rcases hPh.2 with ⟨hp0, hp1, hp2, _, _, hst⟩
    match sv, hsv with
    | 0, _ | 5, _ => rw [hst.2.2.2.1] at hDone; cases hDone
    | 1, _ | 4, _ => rw [hst.2.2.2.2.1] at hDone; cases hDone
    | 2, _ | 3, _ => rw [hst.2.2.2.2.2.1] at hDone; cases hDone
    | 6, _ =>
      exact ⟨hBase.1, hBase.2.1, htr, hp0, hp1, hp2, Or.inl hst.1, hst.2.2.2.1⟩
    | 7, _ =>
      exact ⟨hBase.1, hBase.2.1, htr, hp0, hp1, hp2, Or.inr hst.1, hst.2.2.2.1⟩

private theorem shift_or_eq_add_local (a b m : Nat) (hb : b < 2 ^ m) :
    (a <<< m) ||| b = a * 2 ^ m + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]
  by_cases hi : i < m
  · have hge : ¬(m ≤ i) := by omega
    simp [hi, hge]
  · have hge : m ≤ i := by omega
    have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    simp [hi, hge, hb0]

private theorem bv_append_toNat_add_local {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  rw [BitVec.toNat_append]; exact shift_or_eq_add_local x.toNat y.toNat m y.isLt

private theorem ofBytes_u16_eq_local (b0 b1 : UInt8) :
    Int.ofBytes [b0, b1] = ((b1.toBitVec ++ b0.toBitVec).toNat : Int) := by
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
  rw [bv_append_toNat_add_local]
  have h0 : b0.toBitVec.toNat = b0.toNat := rfl
  have h1 : b1.toBitVec.toNat = b1.toNat := rfl
  rw [h0, h1]; omega

private theorem ofBytes_u32_eq_local (b0 b1 b2 b3 : UInt8) :
    Int.ofBytes [b0, b1, b2, b3] =
      ((b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec))).toNat : Int) := by
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
  rw [bv_append_toNat_add_local, bv_append_toNat_add_local, bv_append_toNat_add_local]
  have h0 : b0.toBitVec.toNat = b0.toNat := rfl
  have h1 : b1.toBitVec.toNat = b1.toNat := rfl
  have h2 : b2.toBitVec.toNat = b2.toNat := rfl
  have h3 : b3.toBitVec.toNat = b3.toNat := rfl
  rw [h0, h1, h2, h3]; omega

private theorem int_ofBytes_toBytes4_bv32_local (v : BitVec 32) :
    Int.ofBytes (Int.toBytes 4 v.toInt) = (v.toNat : Int) := by
  rw [ofBytes_toBytes]
  simp only [Int.take, BitVec.toInt]
  have hlt := v.isLt
  split <;> omega

private theorem mem_loadBytes_eq_some_of_get?_local {dmem : Mem 32} {addr : BitVec 32}
    {bs : List UInt8}
    (hAt : ∀ i (hi : i < bs.length), dmem.get? (addr + BitVec.ofNat 32 i) = some bs[i]) :
    Mem.loadBytes dmem addr bs.length = some bs := by
  rw [LeanQbe.T.mem_loadBytes_def]
  have hAux : ∀ (k : Nat), k ≤ bs.length →
      ((List.range k).map (fun i => dmem.get? (addr + BitVec.ofNat 32 i))).mapM id =
        some (bs.take k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.mapM_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [hAt k (by omega)]
      simp only [Option.bind_some, Option.some.injEq]
      exact (List.take_succ_eq_append_getElem (by omega)).symm
  simpa using hAux bs.length (Nat.le_refl _)

private theorem loadInt_storeBytes_disjoint_local {dmem : Mem 32}
    {a1 a2 : BitVec 32} {n1 : Nat} {bs : List UInt8} (hlen : bs.length ≤ 2 ^ 32)
    (hDisj : ∀ i < n1, ∀ j < bs.length, a1 + BitVec.ofNat 32 i ≠ a2 + BitVec.ofNat 32 j) :
    Mem.loadInt (Mem.storeBytes dmem a2 bs) a1 n1 = Mem.loadInt dmem a1 n1 := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]
  congr 1; rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  congr 1; apply List.map_congr_left; intro i hi
  exact storeBytes_get?_outside hlen (fun j hj => hDisj i (List.mem_range.mp hi) j hj)

private theorem list_lookup_map_const_local {α β : Type} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) (v : β) (hMem : a ∈ l) :
    List.lookup a (l.map fun x => (x, v)) = some v := by
  induction l with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup]
    by_cases h : a == hd
    · simp [h]
    · simp only [h]
      rcases List.mem_cons.mp hMem with rfl | hTl
      · exact absurd (beq_self_eq_true a) h
      · exact ih hTl

private theorem aperture_m0_m1_not_m2 {a : BitVec 32}
    (hAp : boot0Aperture a = .m0 ∨ boot0Aperture a = .m1) :
    a.toNat < 0x6000_0000 ∨ 0x8000_0000 ≤ a.toNat := by
  have hHi4 : a.extractLsb' 28 4 = 0x4#4 ∨ a.extractLsb' 28 4 = 0x5#4 ∨
      a.extractLsb' 28 4 = 0xE#4 := by
    unfold boot0Aperture at hAp; dsimp only at hAp
    rcases hAp with h | h <;> split at h
    · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with hc | hc; exact Or.inl hc; exact Or.inr (Or.inl hc)
    · split at h
      · cases h
      · split at h <;> cases h
    · cases h
    · split at h
      · rename_i hc; exact Or.inr (Or.inr (beq_iff_eq.mp hc))
      · split at h <;> cases h
  have hDiv : (a.extractLsb' 28 4).toNat = (a.toNat >>> 28) % 16 := by
    rw [BitVec.extractLsb'_toNat]
  have hLt := a.isLt
  have hMod : a.toNat / 268435456 % 16 = a.toNat / 268435456 := Nat.mod_eq_of_lt (by omega)
  rcases hHi4 with h | h | h
  · have hN := congrArg BitVec.toNat h; rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
    change a.toNat / 268435456 % 16 = 4 at hN; rw [hMod] at hN; omega
  · have hN := congrArg BitVec.toNat h; rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
    change a.toNat / 268435456 % 16 = 5 at hN; rw [hMod] at hN; omega
  · have hN := congrArg BitVec.toNat h; rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
    change a.toNat / 268435456 % 16 = 14 at hN; rw [hMod] at hN; omega

private abbrev romBytesList_local : List UInt8 :=
  List.ofFn fun i : Fin bao1xBoot0Size => boot0ByteAt i.val

private theorem romBytesList_len : romBytesList_local.length = 93296 := by
  rw [List.length_ofFn]; rfl

private theorem romBytesList_get (i : Nat) (hi : i < romBytesList_local.length) :
    romBytesList_local[i] = boot0ByteAt i :=
  List.getElem_ofFn hi

private theorem boot0BaseDmem_sramMapped_local :
    let m : Mem 32 :=
      Mem.storeBytes
        (Mem.storeBytes (∅ : Mem 32) BOOT0_START
          (List.ofFn fun i : Fin bao1xBoot0Size => boot0ByteAt i.val))
        SRAM_BASE (List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) 0)
    SramMapped m := by
  intro m addr hLo hHi
  let bsSram := List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) (0 : UInt8)
  have hLen : bsSram.length = SRAM_TOP.toNat - SRAM_BASE.toNat := List.length_replicate
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  let idx := addr.toNat - SRAM_BASE.toNat
  have hIdxLt : idx < bsSram.length := by rw [hLen]; omega
  have hAddrEq : addr = SRAM_BASE + BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨bsSram[idx], ?_⟩
  rw [hAddrEq]; dsimp only [m]
  exact storeBytes_get?_inside (by rw [hLen]; omega) hIdxLt

private theorem boot0BaseDmem_rom_get_local (off : Nat) (hOff : off < bao1xBoot0Size) :
    let m : Mem 32 :=
      Mem.storeBytes
        (Mem.storeBytes (∅ : Mem 32) BOOT0_START
          (List.ofFn fun i : Fin bao1xBoot0Size => boot0ByteAt i.val))
        SRAM_BASE (List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) 0)
    m.get? (BOOT0_START + BitVec.ofNat 32 off) = some (boot0ByteAt off) := by
  intro m
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hBoot0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  let bsSram := List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) (0 : UInt8)
  have hSramLen : bsSram.length = SRAM_TOP.toNat - SRAM_BASE.toNat := List.length_replicate
  have hOutSram : ∀ j < bsSram.length,
      BOOT0_START + BitVec.ofNat 32 off ≠ SRAM_BASE + BitVec.ofNat 32 j := by
    intro j hj heq
    have hNat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
    rw [hSramLen] at hj; omega
  dsimp only [m]
  rw [storeBytes_get?_outside (by rw [hSramLen]; omega) hOutSram]
  have hInRom : off < romBytesList_local.length := by rw [romBytesList_len]; omega
  rw [storeBytes_get?_inside (by rw [romBytesList_len]; omega) hInRom,
      romBytesList_get off hInRom]

private theorem boot0BaseDmem_layout_local :
    let m : Mem 32 :=
      Mem.storeBytes
        (Mem.storeBytes (∅ : Mem 32) BOOT0_START
          (List.ofFn fun i : Fin bao1xBoot0Size => boot0ByteAt i.val))
        SRAM_BASE (List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) 0)
    Bao1xMmioMemLayout m := by
  intro m
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hBoot0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  let bsSram := List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) (0 : UInt8)
  have hSramLen : bsSram.length = SRAM_TOP.toNat - SRAM_BASE.toNat := List.length_replicate
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro addr hAp wBytes hw
    have hNotM2 := aperture_m0_m1_not_m2 hAp
    have hNone : m.get? addr = none := by
      dsimp only [m]
      rw [storeBytes_get?_outside (by rw [hSramLen]; omega) (fun j hj heq => by
            have hN := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; rw [hSramLen] at hj; omega),
          storeBytes_get?_outside (by rw [romBytesList_len]; omega) (fun j hj heq => by
            have hN := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hN
            rw [romBytesList_len] at hj; omega)]
      simp [Std.ExtHashMap.get?_eq_getElem?]
    cases wBytes with
    | zero => omega
    | succ _ =>
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
      simp only [List.map_cons, BitVec.add_zero, hNone, List.mapM_cons, id_eq,
        Option.bind_eq_bind]
      rfl
  · intro off hOff
    have hB : Mem.loadBytes m (BOOT0_START + BitVec.ofNat 32 off) 1 =
        some [boot0ByteAt off] :=
      mem_loadBytes_eq_some_of_get?_local (bs := [boot0ByteAt off]) (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using boot0BaseDmem_rom_get_local off hOff)
    rw [LeanQbe.T.mem_loadInt_def, hB]; simp [Int.ofBytes]
  · intro off hOff
    have hAdd : ∀ j : Nat, j < 2 →
        BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 j =
          BOOT0_START + BitVec.ofNat 32 (off + j) := fun j _ => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hB : Mem.loadBytes m (BOOT0_START + BitVec.ofNat 32 off) 2 =
        some [boot0ByteAt off, boot0ByteAt (off + 1)] :=
      mem_loadBytes_eq_some_of_get?_local
        (bs := [boot0ByteAt off, boot0ByteAt (off + 1)]) (fun i hi => by
        have hLt : i < 2 := by simpa using hi
        rw [hAdd i hLt]
        match i, hLt with
        | 0, _ => exact boot0BaseDmem_rom_get_local off (by omega)
        | 1, _ => exact boot0BaseDmem_rom_get_local (off + 1) (by omega))
    rw [LeanQbe.T.mem_loadInt_def, hB]; simp only [Option.map_some, Option.some.injEq]
    exact ofBytes_u16_eq_local _ _
  · intro off hOff
    have hAdd : ∀ j : Nat, j < 4 →
        BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 j =
          BOOT0_START + BitVec.ofNat 32 (off + j) := fun j _ => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hB : Mem.loadBytes m (BOOT0_START + BitVec.ofNat 32 off) 4 =
        some [boot0ByteAt off, boot0ByteAt (off + 1),
              boot0ByteAt (off + 2), boot0ByteAt (off + 3)] :=
      mem_loadBytes_eq_some_of_get?_local
        (bs := [boot0ByteAt off, boot0ByteAt (off + 1),
                boot0ByteAt (off + 2), boot0ByteAt (off + 3)]) (fun i hi => by
        have hLt : i < 4 := by simpa using hi
        rw [hAdd i hLt]
        match i, hLt with
        | 0, _ => exact boot0BaseDmem_rom_get_local off (by omega)
        | 1, _ => exact boot0BaseDmem_rom_get_local (off + 1) (by omega)
        | 2, _ => exact boot0BaseDmem_rom_get_local (off + 2) (by omega)
        | 3, _ => exact boot0BaseDmem_rom_get_local (off + 3) (by omega))
    rw [LeanQbe.T.mem_loadInt_def, hB]; simp only [Option.map_some, Option.some.injEq]
    exact ofBytes_u32_eq_local _ _ _ _

private abbrev byteArrayToListFn (ba : ByteArray) : List UInt8 :=
  List.ofFn fun i : Fin ba.size => ba.get i.val i.isLt

private theorem byteArrayToListFn_len (ba : ByteArray) :
    (byteArrayToListFn ba).length = ba.size :=
  List.length_ofFn

private theorem byteArrayToListFn_get (ba : ByteArray) (i : Nat) (hi : i < ba.size) :
    (byteArrayToListFn ba)[i]'(by rw [byteArrayToListFn_len]; exact hi) = ba.get i hi :=
  List.getElem_ofFn (by rw [byteArrayToListFn_len]; exact hi)

private theorem storeBytes_byteArray_loadU32LE (m : Mem 32) (base : BitVec 32)
    (ba : ByteArray) (hLen : ba.size ≤ 2 ^ 32) (off : Nat) (hoff : off + 4 ≤ ba.size) :
    Mem.loadInt (Mem.storeBytes m base (byteArrayToListFn ba))
      (base + BitVec.ofNat 32 off) 4 =
      some ((FiveCore.readU32LE ba off).toNat : Int) := by
  have h0 : off + 0 < ba.size := by omega
  have h1 : off + 1 < ba.size := by omega
  have h2 : off + 2 < ba.size := by omega
  have h3 : off + 3 < ba.size := by omega
  have hGet : ∀ (k : Nat) (hk : k < 4),
      (Mem.storeBytes m base (byteArrayToListFn ba)).get?
        (base + BitVec.ofNat 32 off + BitVec.ofNat 32 k) =
        some (ba.get (off + k) (by omega)) := by
    intro k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hIn : off + k < (byteArrayToListFn ba).length := by rw [byteArrayToListFn_len]; omega
    rw [storeBytes_get?_inside (by rw [byteArrayToListFn_len]; exact hLen) hIn]
    exact congrArg some (byteArrayToListFn_get ba (off + k) (by omega))
  have hB : Mem.loadBytes (Mem.storeBytes m base (byteArrayToListFn ba))
      (base + BitVec.ofNat 32 off) 4 =
      some [ba.get (off + 0) h0, ba.get (off + 1) h1,
            ba.get (off + 2) h2, ba.get (off + 3) h3] :=
    mem_loadBytes_eq_some_of_get?_local
      (bs := [ba.get (off + 0) h0, ba.get (off + 1) h1,
              ba.get (off + 2) h2, ba.get (off + 3) h3]) (fun i hi => by
      have hlt : i < 4 := by simpa using hi
      match i, hlt with
      | 0, _ => exact hGet 0 (by decide)
      | 1, _ => exact hGet 1 (by decide)
      | 2, _ => exact hGet 2 (by decide)
      | 3, _ => exact hGet 3 (by decide))
  rw [LeanQbe.T.mem_loadInt_def, hB]
  simp only [Option.map_some, Option.some.injEq]
  rw [ofBytes_u32_eq_local]
  unfold FiveCore.readU32LE
  simp only [h0, h1, h2, h3, ↓reduceDIte]

/-! ## 2. Unified 5-Core M2 Memory & Concrete Adversarial States (`@[expose] public`) -/

@[expose] public section

/-- Base M2 memory (`bao1x-boot0.img` at `BOOT0_START` + zeroed 2 MiB SRAM, M0/M1 unmapped),
definitionally equal to `Boot0.boot0ConcreteDmem` without pulling `Bao1xBoot0EndToEnd`. -/
def fiveCoreBoot0BaseDmem : Mem 32 :=
  Mem.storeBytes
    (Mem.storeBytes (∅ : Mem 32) BOOT0_START
      (List.ofFn fun i : Fin bao1xBoot0Size => boot0ByteAt i.val))
    SRAM_BASE (List.replicate (SRAM_TOP.toNat - SRAM_BASE.toNat) 0)

/-- Concrete non-BIO `MmioEnv 32` for 5-core witnesses, definitionally equal to
`Boot0.boot0ConcreteEnv` without pulling `Bao1xBoot0EndToEnd`. -/
def fiveCoreConcreteEnv : MmioEnv 32 where
  mmioRead _ addr w :=
    if addr == HW_SYSCTRL_BASE + 0x010#32 then BitVec.ofNat w 1
    else if addr == HW_COMBOHASH_BASE + 0x00c#32 then BitVec.ofNat w 1
    else if addr == HW_TIMER0_BASE + 0x18#32 then BitVec.ofNat w 1
    else BitVec.ofNat w 0
  extMip _ := 0#32

/-- Unified 5-core Baochip-1x M2 memory (`fiveCoreConcreteDmem x`):
- `bao1x-boot0.img` (`93,296` B) at `BOOT0_START = 0x6000_0000`,
- `vexStage1Bytes` (`284` B) at `BOOT1_START = 0x6002_0000`,
- 2 MiB zeroed Main SRAM at `[SRAM_BASE, SRAM_TOP)`,
- Little-endian 32-bit seed `x` at `FIVE_CORE_SEED_ADDR = 0x6101_0000`,
- All M0 (`0x4000_0000..0x5FFF_FFFF`) and M1 (`0xE000_0000..0xEFFF_FFFF`) addresses unmapped. -/
def fiveCoreConcreteDmem (x : BitVec 32) : Mem 32 :=
  Mem.storeInt
    (Mem.storeBytes fiveCoreBoot0BaseDmem BOOT1_START
      (List.ofFn fun i : Fin vexStage1Bytes.size => vexStage1Bytes.get i.val i.isLt))
    FIVE_CORE_SEED_ADDR 4 x.toInt

/-- Concrete `MmioState 32` at `PC_JUMP_TO_ENTRY` (`0x6000_6a54`) carrying masked `BOOT1_START`,
burned-in slot `0` (`"bao1"`) tag, and unified 5-core M2 memory `fiveCoreConcreteDmem x`. -/
def fiveCoreConcreteJumpState (x : BitVec 32) : MmioState 32 :=
  let tag0 := (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag
  { mach := ⟨{ regs := (({} : RegFile 32).set .s3 (BOOT1_START ^^^ tag0)).set .s4 tag0
             , dmem := fiveCoreConcreteDmem x
             , csrs := ({} : CsrFile 32) },
             pc64 PC_JUMP_TO_ENTRY⟩
  , mmioLog := []
  , tick := 0 }

/-- Adversarial dirty 4 KiB BIO IMEM: every one of the `1,024` 32-bit words reads `0xDEAD_BEEF`. -/
def fiveCoreAdvImem : Imem :=
  ⟨((List.range 1024).map (BitVec.ofNat 10)).map fun w => (w, 0xDEAD_BEEF#32)⟩

/-- Adversarial dirty power-on BIO RAM contents across all 4 BIO cores (`0xDEAD_BEEF`). -/
def fiveCoreAdvInitRams : Vec4 Imem :=
  Vec4.replicate fiveCoreAdvImem

/-- Adversarial dirty unreset `pclkSnap` (`eventStatus = 0xFFFF_FFFF`, `flevel = 0xFFFF`,
`fdout = fun _ => 0xBAD0_0BAD`). -/
def fiveCoreAdvPclkSnap : PclkSnap where
  eventStatus := 0xFFFF_FFFF#32
  flevel      := 0xFFFF#16
  fdout       := fun _ => 0xBAD0_0BAD#32

/-- Adversarial dirty `AmbaBusState.Init` bus state
(`imemLatch = 0xCAFE_BABE`, dirty `pclkSnap`). -/
def fiveCoreAdvBusInit : AmbaBusState where
  wq            := []
  next          := 0
  pclkCtrlEn    := 0#4
  pclkSnap      := fiveCoreAdvPclkSnap
  imemLatch     := 0xCAFE_BABE#32
  restartActive := 0#4

/-- Adversarial dirty post-reset `BioSystem` with all 4 IMEMs filled with `0xDEAD_BEEF`. -/
def fiveCoreAdvBioInit : BioSystem :=
  { BioSystem.init with shared := { BioSystem.init.shared with imems := fiveCoreAdvInitRams } }

end -- @[expose] public section

/-! ## 3. Wave 2A ↔ Wave 2B Contract Closure (`fiveCoreBioPipelineContract`, `ProgressWitness`) -/

public section

/-- **DONE Monotonicity (`fiveCoreBioInv_done_mono`):**
Once seeded (`FiveCoreBioInv x true sys`) and Core 3 has asserted DONE (`event[0] = 1`),
DONE remains asserted (`= true`) across EVERY legal non-host `BioEvent` step
(`coreStep`, `quantumTick`, `pinChange`). -/
theorem fiveCoreBioInv_done_mono {x : BitVec 32} {bio : BioSystem} {ev : BioEvent}
    (hInv : FiveCoreBioInv x true bio) (hEnv : IsActiveEnvBioEvent ev)
    (hDone : bio.shared.eventBits.getLsbD 0 = true) :
    (stepSystem bio ev).1.shared.eventBits.getLsbD 0 = true := by
  obtain ⟨hEn, hIm, hTr, hp0, hp1, hp2, hp3, hEv⟩ := done_stage_extract hInv hDone
  rcases hEnv with ⟨b, hEnvB⟩
  cases ev with
  | pinChange _ =>
    change bio.shared.eventBits.getLsbD 0 = true; exact hDone
  | dmaReqSet _ | host _ =>
    exact False.elim hEnvB
  | coreStep cid clk =>
    have hEnC : bio.coreEnabled.get cid = true := by
      rw [hEn]; rcases fin4_cases_local cid with rfl | rfl | rfl | rfl <;> rfl
    unfold stepSystem
    simp only [hEnC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases fin4_cases_local cid with rfl | rfl | rfl | rfl
    · rw [bioProg0_step_pc24 _ _ _ (hIm 0) (hTr 0).1 (hTr 0).2 hp0]; exact hDone
    · rw [bioProg1_step_pc12 _ _ _ (hIm 1) (hTr 1).1 (hTr 1).2 hp1]; exact hDone
    · rw [bioProg2_step_pc20 _ _ _ (hIm 2) (hTr 2).1 (hTr 2).2 hp2]; exact hDone
    · rcases hp3 with hp3_24 | hp3_28
      · rw [bioProg3_step_pc24 _ _ _ (hIm 3) (hTr 3).1 (hTr 3).2 hp3_24]; exact hDone
      · rw [bioProg3_step_pc28 _ _ _ (hIm 3) (hTr 3).1 (hTr 3).2 hp3_28]; exact hDone
  | quantumTick mask clkCounts =>
    let gpio' := updateGpioSnap bio.shared.gpio mask
    let s0 : BioSystem := { bio with shared := { bio.shared with gpio := gpio' } }
    have hnw0 : isWaitingQuantum 0 (s0.cores.get 0) s0.shared = false := by
      unfold isWaitingQuantum
      rw [bioProg0_step_pc24 (s0.cores.get 0) s0.shared _ (hIm 0) (hTr 0).1 (hTr 0).2 hp0]
    have hnw1 : isWaitingQuantum 1 (s0.cores.get 1) s0.shared = false := by
      unfold isWaitingQuantum
      rw [bioProg1_step_pc12 (s0.cores.get 1) s0.shared _ (hIm 1) (hTr 1).1 (hTr 1).2 hp1]
    have hnw2 : isWaitingQuantum 2 (s0.cores.get 2) s0.shared = false := by
      unfold isWaitingQuantum
      rw [bioProg2_step_pc20 (s0.cores.get 2) s0.shared _ (hIm 2) (hTr 2).1 (hTr 2).2 hp2]
    have hnw3 : isWaitingQuantum 3 (s0.cores.get 3) s0.shared = false := by
      unfold isWaitingQuantum
      rcases hp3 with hp3_24 | hp3_28
      · rw [bioProg3_step_pc24 (s0.cores.get 3) s0.shared _ (hIm 3) (hTr 3).1 (hTr 3).2 hp3_24]
      · rw [bioProg3_step_pc28 (s0.cores.get 3) s0.shared _ (hIm 3) (hTr 3).1 (hTr 3).2 hp3_28]
    let s1 := releaseQuantumCore s0 mask clkCounts 0
    have h1 := releaseQuantumCore_noop_of_not_waiting_local s0 mask clkCounts 0 hnw0
    let s2 := releaseQuantumCore s1 mask clkCounts 1
    have h2 := releaseQuantumCore_noop_of_not_waiting_local s1 mask clkCounts 1
      (by rw [h1.1, h1.2.2]; exact hnw1)
    let s3 := releaseQuantumCore s2 mask clkCounts 2
    have h3 := releaseQuantumCore_noop_of_not_waiting_local s2 mask clkCounts 2
      (by rw [h2.1, h1.1, h2.2.2, h1.2.2]; exact hnw2)
    let s4 := releaseQuantumCore s3 mask clkCounts 3
    have h4 := releaseQuantumCore_noop_of_not_waiting_local s3 mask clkCounts 3
      (by rw [h3.1, h2.1, h1.1, h3.2.2, h2.2.2, h1.2.2]; exact hnw3)
    have hSh : s4.shared = s0.shared := h4.2.2.trans (h3.2.2.trans (h2.2.2.trans h1.2.2))
    change s4.shared.eventBits.getLsbD 0 = true
    rw [hSh]; exact hDone

/-- **Wave 2A ↔ Wave 2B Safety Contract Closure (`fiveCoreBioPipelineContract`):**
Discharges all `6` obligations of Wave 2B's `BioPipelineContract x (FiveCoreBioInv x)`
(`init_ok`, `env_preserved`, `pre_seed_no_done`, `push_seed`, `done_implies_result`, `done_mono`)
using Wave 2A's exported `fiveCoreBioInv_*` theorems. -/
theorem fiveCoreBioPipelineContract (x : BitVec 32) :
    BioPipelineContract x (FiveCoreBioInv x) where
  init_ok bio hR := by
    have hInit := fiveCoreBioInv_init x bio
      hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hR.1 hR.2.2.2.1 hR.2.2.2.2.2.2.2.2.1
    rwa [bioLoadedReadyState_restart_idem hR] at hInit
  env_preserved seeded bio ev hInv hEnv := by
    rcases hEnv with ⟨b, hEnvB⟩
    exact (fiveCoreBioInv_env_preserved hInv hEnvB).1
  pre_seed_no_done bio hInv :=
    let h := fiveCoreBioInv_pre_seed_no_done hInv
    ⟨h.1, h.2.2.2.1⟩
  push_seed bio hInv :=
    fiveCoreBioInv_push_seed hInv
  done_implies_result bio hInv hDone :=
    let h := fiveCoreBioInv_done_implies_result hInv hDone
    ⟨h.2.1, h.2.2.2.2.1⟩
  done_mono bio ev hInv hEnv hDone :=
    fiveCoreBioInv_done_mono hInv hEnv hDone

/-- **Wave 2A ↔ Wave 2B Liveness Witness Closure (`fiveCoreBioProgressWitness`):**
Discharges Wave 2B's `BioProgressWitness x` directly from Wave 2A's constructive multi-core
reachability theorem `fiveCore_bioSystem_reaches_ready_and_done`. -/
theorem fiveCoreBioProgressWitness (x : BitVec 32) :
    BioProgressWitness x where
  pipeline_runs bio1 hR := by
    have hIdem := bioLoadedReadyState_restart_idem hR
    obtain ⟨_, _, hEv1, _, hF0Empty, hEv0, _, _, hF0Done, _⟩ :=
      fiveCore_bioSystem_reaches_ready_and_done x bio1
        hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hR.1 hR.2.2.2.1 hR.2.2.2.2.2.2.2.2.1
    rw [hIdem] at hEv1 hF0Empty hEv0 hF0Done
    have ⟨hEvsR, hEvsD⟩ := fiveCoreEvs_isEnv fiveCoreAdvBusInit rfl
    refine ⟨fiveCoreReadyEvs, fiveCoreDoneEvs,
      fun ev hev => ⟨fiveCoreAdvBusInit, hEvsR ev hev⟩,
      fun ev hev => ⟨fiveCoreAdvBusInit, hEvsD ev hev⟩,
      hEv1, ?_, hEv0, hF0Done⟩
    change ((runTrace bio1 fiveCoreReadyEvs).shared.fifos.get 0).writable = true
    unfold BioFifo.writable; rw [hF0Empty]; decide

/-! ## 4. Unified 5-Core M2 Memory Layout & Adversarial Dirty-RAM Proofs -/

/-- Every 32-bit word (`w : BitVec 10`) in `fiveCoreAdvImem` reads `0xDEAD_BEEF#32`. -/
theorem fiveCoreAdvImem_readWord (w : BitVec 10) :
    fiveCoreAdvImem.readWord w = 0xDEAD_BEEF#32 := by
  have hOf : BitVec.ofNat 10 w.toNat = w :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])
  have hMem : w ∈ (List.range 1024).map (BitVec.ofNat 10) :=
    List.mem_map.mpr ⟨w.toNat, List.mem_range.mpr w.isLt, hOf⟩
  unfold WordMem.readWord fiveCoreAdvImem
  rw [list_lookup_map_const_local _ w 0xDEAD_BEEF#32 hMem]

/-- **Unified 5-Core M2 Memory Certificate (`fiveCoreConcreteDmem_layout`):**
For ANY symbolic seed `x : BitVec 32`, `fiveCoreConcreteDmem x` simultaneously satisfies:
1. `Boot0.Bao1xMmioMemLayout` (`bao1x-boot0.img` exact at `0x6000_0000`, M0 & M1 unmapped),
2. `Boot0.SramMapped` (full 2 MiB Main SRAM `[0x6100_0000, 0x6120_0000)` mapped),
3. `FiveCoreMemLayout _ x` (`vexStage1Bytes` at `0x6002_0000`, seed `x` at `0x6101_0000`, result
   slot `0x6101_0004` mapped & writable), and
4. `memLoadU32 (fiveCoreConcreteDmem x) FIVE_CORE_SEED_ADDR x`. -/
theorem fiveCoreConcreteDmem_layout (x : BitVec 32) :
    Boot0.Bao1xMmioMemLayout (fiveCoreConcreteDmem x) ∧
    Boot0.SramMapped (fiveCoreConcreteDmem x) ∧
    FiveCoreMemLayout (fiveCoreConcreteDmem x) x ∧
    memLoadU32 (fiveCoreConcreteDmem x) FIVE_CORE_SEED_ADDR x := by
  have hBoot0Lay : Bao1xMmioMemLayout fiveCoreBoot0BaseDmem := boot0BaseDmem_layout_local
  have hBoot0Sram : SramMapped fiveCoreBoot0BaseDmem := boot0BaseDmem_sramMapped_local
  let m1 : Mem 32 :=
    Mem.storeBytes fiveCoreBoot0BaseDmem BOOT1_START (byteArrayToListFn vexStage1Bytes)
  have hSz : vexStage1Bytes.size = 284 := vexStage1_partition_and_rodata_exact.2.2.2.1
  have hLen : (byteArrayToListFn vexStage1Bytes).length = 284 := by
    rw [byteArrayToListFn_len, hSz]
  have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hB1 : BOOT1_START.toNat = 0x6002_0000 := by decide
  have hRomSz : bao1xBoot0Size = 93296 := rfl
  have hSramLo : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hSramHi : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hSeed : FIVE_CORE_SEED_ADDR.toNat = 0x6101_0000 := by decide
  have hSeedSpan : InSramSpan FIVE_CORE_SEED_ADDR 4 := by
    unfold InSramSpan FIVE_CORE_SEED_ADDR SRAM_BASE SRAM_TOP; decide
  -- Step 1: `m1` preserves `Bao1xMmioMemLayout` and `SramMapped`.
  have hM1Lay : Bao1xMmioMemLayout m1 := by
    have hRomDisj : ∀ (off w : Nat), off + w ≤ bao1xBoot0Size →
        Mem.loadInt m1 (BOOT0_START + BitVec.ofNat 32 off) w =
          Mem.loadInt fiveCoreBoot0BaseDmem (BOOT0_START + BitVec.ofNat 32 off) w := by
      intro off w hw
      apply loadInt_storeBytes_disjoint_local (by omega)
      intro i hi j hj hEq
      have hN := congrArg BitVec.toNat hEq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega),
          bv32_add_ofNat_toNat (by omega)] at hN
      omega
    refine ⟨?_,
      fun off h => by rw [hRomDisj off 1 (by omega)]; exact hBoot0Lay.2.1 off h,
      fun off h => by rw [hRomDisj off 2 h]; exact hBoot0Lay.2.2.1 off h,
      fun off h => by rw [hRomDisj off 4 h]; exact hBoot0Lay.2.2.2 off h⟩
    intro a hAp wBytes hw
    have hNotM2 := aperture_m0_m1_not_m2 hAp
    have h1 := hBoot0Lay.1 a hAp 1 (by decide)
    have hNone0 : fiveCoreBoot0BaseDmem.get? a = none := by
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h1
      simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
        id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at h1
      cases hg : fiveCoreBoot0BaseDmem.get? a with
      | none => rfl
      | some _ => rw [hg] at h1; simp at h1
    have hNone1 : m1.get? a = none := by
      rw [storeBytes_get?_outside (by omega) (fun j hj hEq => by
        have hN := congrArg BitVec.toNat hEq
        rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
      exact hNone0
    cases wBytes with
    | zero => omega
    | succ _ =>
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
      simp only [List.map_cons, BitVec.add_zero, hNone1, List.mapM_cons, id_eq,
        Option.bind_eq_bind]; rfl
  have hM1Sram : SramMapped m1 := by
    intro a hLo hHi
    rw [storeBytes_get?_outside (by omega) (fun j hj hEq => by
      have hN := congrArg BitVec.toNat hEq
      rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
    exact hBoot0Sram a hLo hHi
  -- Step 2: `m1` maps every 4-byte window of `vexStage1Bytes` at `BOOT1_START`.
  have hM1Stage1 : ∀ off, off + 4 ≤ vexStage1Bytes.size →
      Mem.loadInt m1 (BOOT1_START + BitVec.ofNat 32 off) 4 =
        some ((FiveCore.readU32LE vexStage1Bytes off).toNat : Int) := fun off hoff =>
    storeBytes_byteArray_loadU32LE fiveCoreBoot0BaseDmem BOOT1_START vexStage1Bytes
      (by omega) off hoff
  -- Step 3: Storing seed `x` at `FIVE_CORE_SEED_ADDR` preserves everything and sets seed = `x`.
  have hLay : Bao1xMmioMemLayout (fiveCoreConcreteDmem x) :=
    sram_storeInt_preserves_layout hM1Lay hSeedSpan x.toInt
  have hSram : SramMapped (fiveCoreConcreteDmem x) :=
    sram_storeInt_preserves_sramMapped hM1Sram FIVE_CORE_SEED_ADDR 4 (by decide) x.toInt
  have hStage1 : ∀ off, off + 4 ≤ vexStage1Bytes.size →
      Mem.loadInt (fiveCoreConcreteDmem x) (BOOT1_START + BitVec.ofNat 32 off) 4 =
        some ((FiveCore.readU32LE vexStage1Bytes off).toNat : Int) := by
    intro off hoff
    unfold fiveCoreConcreteDmem
    rw [loadInt_storeInt_disjoint_by_pred (by decide)]
    · exact hM1Stage1 off hoff
    · intro i hi j hj hEq
      have hN := congrArg BitVec.toNat hEq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega),
          bv32_add_ofNat_toNat (by omega)] at hN
      omega
  have hSeedLoad : memLoadU32 (fiveCoreConcreteDmem x) FIVE_CORE_SEED_ADDR x := by
    unfold memLoadU32 fiveCoreConcreteDmem
    rw [mem_loadInt_storeInt_self (by decide), int_ofBytes_toBytes4_bv32_local]
  have hResMapped : ∃ r0 : Int, Mem.loadInt (fiveCoreConcreteDmem x) FIVE_CORE_RESULT_ADDR 4 =
      some r0 :=
    sram_loadInt_isSome hSram
      (by unfold InSramSpan FIVE_CORE_RESULT_ADDR SRAM_BASE SRAM_TOP; decide)
  exact ⟨hLay, hSram, ⟨hLay, hStage1, hSeedLoad, hResMapped⟩, hSeedLoad⟩

/-! ## 5. Exact 8-Step `v0.10.0` `boot0::jump_to` & End-to-End 5-Core Composition Theorems -/

/-- **Exact 8-Step `v0.10.0` `boot0::jump_to` Execution (`bao1xBoot0_jumpTo_exec_exact`):**
Executes the exact `8` instructions of `bao1x-boot0.img`'s `jump_to` (`0x6000_6a54..0x6000_6a68:
c.jr t0`) under `Boot0Steps` for ANY `env`, ANY `target ∈ {BOOT1_START, LOADER_START}`, and ANY
32-bit XOR mask `tag`, preserving `dmem` and `mmioLog` verbatim and landing directly at
`pc = pc64 target` with `JumpedToBoot1 st' target` (`a0 = KERNEL_START`, `a1 = 0`). -/
theorem bao1xBoot0_jumpTo_exec_exact (env : MmioEnv 32) (st : MmioState 32)
    (target tag : BitVec 32)
    (hTgt : target = BOOT1_START ∨ target = LOADER_START)
    (hPc : st.mach.pc = pc64 PC_JUMP_TO_ENTRY)
    (hS3 : st.mach.data.regs.get .s3 = target ^^^ tag)
    (hS4 : st.mach.data.regs.get .s4 = tag) :
    ∃ st', Boot0Steps env 8 st st' ∧
      st'.mach.pc = pc64 target ∧
      JumpedToBoot1 st' target ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  have hd0 : boot0FetchDecode 0x6000_6a54#32 = some (4, ⟨.LUI .a0 (.int64 0x600a0)⟩) := by decide
  have hd1 : boot0FetchDecode 0x6000_6a58#32 = some (4, ⟨.ADDI .a0 .a0 (.int64 (-768))⟩) := by
    decide
  have hd2 : boot0FetchDecode 0x6000_6a5c#32 = some (2, ⟨.ADD .t0 .x0 .s3⟩) := by decide
  have hd3 : boot0FetchDecode 0x6000_6a5e#32 = some (2, ⟨.ADD .t1 .x0 .s4⟩) := by decide
  have hd4 : boot0FetchDecode 0x6000_6a60#32 = some (2, ⟨.ADD .a0 .x0 .a0⟩) := by decide
  have hd5 : boot0FetchDecode 0x6000_6a62#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩) := by decide
  have hd6 : boot0FetchDecode 0x6000_6a64#32 = some (4, ⟨.XOR .t0 .t1 .t0⟩) := by decide
  have hd7 : boot0FetchDecode 0x6000_6a68#32 = some (2, ⟨.JALR .x0 .t0 (.int64 0)⟩) := by decide
  have hAl : target.toNat % 2 = 0 := by rcases hTgt with rfl | rfl <;> decide
  have hXor : tag ^^^ (target ^^^ tag) = target := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases tag.getLsbD i <;> cases target.getLsbD i <;> rfl
  have hMask : (target + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = target := by
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    rw [h0, BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
      have hz : target.getLsbD 0 = false := by
        change Nat.testBit target.toNat 0 = false; rw [Nat.testBit_zero, hAl]; rfl
      rw [hz]; rfl
    | succ k =>
      have h1 : (1#32).getLsbD (k + 1) = false := by
        change Nat.testBit (1#32).toNat (k + 1) = false
        rw [show (1#32).toNat = 1 from rfl, Nat.testBit_succ]; exact Nat.zero_testBit k
      rw [h1]; simp
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lui hPc hd0
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ :=
    step_addi (v1 := 0x600a_0000#32) hPc1
      (by rw [hR1, regFile_get_set_same _ (by decide)]; decide) hd1
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ :=
    step_add (v1 := 0#32) (v2 := target ^^^ tag) hPc2 (regFile_get_x0 _)
      (by rw [hR2, regFile_get_set_of_ne _ (by decide), hR1,
              regFile_get_set_of_ne _ (by decide), hS3]) hd2
  obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ :=
    step_add (v1 := 0#32) (v2 := tag) hPc3 (regFile_get_x0 _)
      (by rw [hR3, regFile_get_set_of_ne _ (by decide), hR2,
              regFile_get_set_of_ne _ (by decide), hR1,
              regFile_get_set_of_ne _ (by decide), hS4]) hd3
  have hK : 0x600a_0000#32 + (-768 : Int64).toBitVec.setWidth 32 = KERNEL_START := by decide
  obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ :=
    step_add (v1 := 0#32) (v2 := KERNEL_START) hPc4 (regFile_get_x0 _)
      (by rw [hR4, regFile_get_set_of_ne _ (by decide), hR3,
              regFile_get_set_of_ne _ (by decide), hR2,
              regFile_get_set_same _ (by decide), hK]) hd4
  obtain ⟨s6, h6, hPc6, hR6, hD6, hL6⟩ :=
    step_addi (v1 := 0#32) hPc5 (regFile_get_x0 _) hd5
  obtain ⟨s7, h7, hPc7, hR7, hD7, hL7⟩ :=
    step_xor (v1 := tag) (v2 := target ^^^ tag) hPc6
      (by rw [hR6, regFile_get_set_of_ne _ (by decide), hR5,
              regFile_get_set_of_ne _ (by decide), hR4,
              regFile_get_set_same _ (by decide), BitVec.zero_add])
      (by rw [hR6, regFile_get_set_of_ne _ (by decide), hR5,
              regFile_get_set_of_ne _ (by decide), hR4,
              regFile_get_set_of_ne _ (by decide), hR3,
              regFile_get_set_same _ (by decide), BitVec.zero_add]) hd6
  obtain ⟨s8, h8, hPc8, hR8, hD8, hL8⟩ :=
    step_jalr (v1 := target) hPc7
      (by rw [hR7, regFile_get_set_same _ (by decide), hXor])
      (by rw [hMask]; exact hAl) hd7
  rw [hMask] at hPc8
  have hA0 : s8.mach.data.regs.get .a0 = KERNEL_START := by
    rw [hR8, regFile_set_x0, hR7, regFile_get_set_of_ne _ (by decide), hR6,
        regFile_get_set_of_ne _ (by decide), hR5, regFile_get_set_same _ (by decide),
        BitVec.zero_add]
  have hA1 : s8.mach.data.regs.get .a1 = 0#32 := by
    rw [hR8, regFile_set_x0, hR7, regFile_get_set_of_ne _ (by decide), hR6,
        regFile_get_set_same _ (by decide)]; decide
  refine ⟨s8,
    .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8 (.refl _)))))))),
    hPc8, ⟨hTgt, by unfold pc32; rw [hPc8, pc32_pc64], hA0, hA1⟩,
    hD8.trans (hD7.trans (hD6.trans (hD5.trans (hD4.trans (hD3.trans (hD2.trans hD1)))))),
    hL8.trans (hL7.trans (hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1))))))⟩

/-- **Universal `boot0 → 5-Core` Handoff Safety Theorem (`fiveCore_boot0_handoff_safety`):**
From ANY `JumpedToBoot1 stBoot1 BOOT1_START` state (with `FiveCoreMemLayout`, seed `x` at
`FIVE_CORE_SEED_ADDR`, and ANY arbitrary power-on `initRams`, ANY unreset `bus0.imemLatch`,
ANY unreset `bus0.pclkSnap`, and ANY `bus0.next` satisfying `AmbaBusState.Init bus0`), across
ALL possible `FiveCoreSteps` executions reaching `VEX_DONE_PC`:
`a0 = fiveCoreSpec x ∧ memLoadU32 dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
 FiveCoreMemLayout dmem x`. -/
theorem fiveCore_boot0_handoff_safety {env : MmioEnv 32}
    {x : BitVec 32} {initRams : Vec4 Imem}
    {stBoot1 : MmioState 32} {bus0 : AmbaBusState} {bio0 : BioSystem} {fc : FiveCoreState}
    (hJumped : Boot0.JumpedToBoot1 stBoot1 BOOT1_START)
    (hLayout : FiveCoreMemLayout stBoot1.mach.data.dmem x)
    (hBusInit : AmbaBusState.Init bus0)
    (hBioInit : bio0 =
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRams } })
    (hSteps : FiveCoreSteps env (stBoot1, bus0, bio0) fc)
    (hDone : fc.1.mach.pc = pc64 VEX_DONE_PC) :
    fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
    memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
    FiveCoreMemLayout fc.1.mach.data.dmem x := by
  have hInit : FiveCoreStage1Init initRams x (stBoot1, bus0, bio0) :=
    ⟨hJumped, hLayout, hBusInit, hBioInit⟩
  have ⟨hL', hRes⟩ := fiveCore_vexStage1_safety (fiveCoreBioPipelineContract x) hInit hSteps
  have ⟨hA0, hMem⟩ := hRes hDone
  exact ⟨hA0, hMem, hL'⟩

/-- **`rust_entry → validate_image → jump_to → 5-Core` Composed Safety
(`fiveCore_rustEntry_to_fiveCore_safety`):**
Composes `bao1xBoot0_rustEntry_boot_policy` directly with `fiveCore_boot0_handoff_safety`:
every verified `RustEntryBootRun` targeting `BOOT1_START` produces a continuous `Boot0Steps`
trace to `stBoot1` (`JumpedToBoot1`, `ImageAcceptedUnderKey`, developer `SecretsWipedStrongSpec`)
and guarantees that EVERY subsequent `FiveCoreSteps` execution reaching `VEX_DONE_PC` outputs
`fiveCoreSpec x` in both `a0` and `FIVE_CORE_RESULT_ADDR`. -/
theorem fiveCore_rustEntry_to_fiveCore_safety {env : MmioEnv 32} {oracle : SigCheckOracle}
    {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spMain spVal x : BitVec 32}
    {dmem0 : Mem 32} {st0 stBoot1 : MmioState 32} {initRams : Vec4 Imem}
    {bus0 : AmbaBusState} {bio0 : BioSystem}
    (hCfg : cfg.imgBase = BOOT1_START)
    (hRun : RustEntryBootRun env cfg hdr spMain spVal dmem0 st0 stBoot1)
    (hSig : SigCheckRunContract env oracle hRun.valRun)
    (hLayout : FiveCoreMemLayout stBoot1.mach.data.dmem x)
    (hBusInit : AmbaBusState.Init bus0)
    (hBioInit : bio0 =
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRams } }) :
    (∃ N, Boot0Steps env N st0 stBoot1) ∧
    JumpedToBoot1 stBoot1 BOOT1_START ∧
    (∃ k : Fin 4, ImageAcceptedUnderKey oracle dmem0 BOOT1_START hdr k ∧
      (k.val = DEVELOPER_KEY_SLOT →
        SecretsWipedStrongSpec stBoot1.mmioLog ∧ SecretsWipedSpec stBoot1.mmioLog)) ∧
    (∀ fc : FiveCoreState,
      FiveCoreSteps env (stBoot1, bus0, bio0) fc →
      fc.1.mach.pc = pc64 VEX_DONE_PC →
      fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
      memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
      FiveCoreMemLayout fc.1.mach.data.dmem x) := by
  obtain ⟨hStepsB0, hJmp, hKey⟩ := (bao1xBoot0_rustEntry_boot_policy env oracle).1
    cfg hdr spMain spVal dmem0 st0 stBoot1 hRun hSig
  rw [hCfg] at hJmp hKey
  exact ⟨hStepsB0, hJmp, hKey, fun _ hSt hDone =>
    fiveCore_boot0_handoff_safety hJmp hLayout hBusInit hBioInit hSt hDone⟩

/-- **Core 5-Core `boot0::jump_to → Vex Stage-1 → AmbaBus → 4 BIO Cores → Readback` Execution
& Universal Safety Theorem (`fiveCore_boot0_jumpTo_all5Cores_core`):**
Self-contained 5-core machine-code handoff & universal adversarial safety theorem (zero dependency
on `Boot0Sha512*`/`Boot0Ed25519*` private closures, enabling fast `--strict-std3` auditing):
executes `8` real `Boot0Steps` of `v0.10.0` `bao1x-boot0.img` (`0x6000_6a54 → 0x6000_6a68`) lifted
into `FiveCoreSteps`, continues with zero state patching through Vex Stage-1 + all 4 BIO cores to
`VEX_DONE_PC` with `a0 = fiveCoreSpec x` and `memLoadU32 dmem FIVE_CORE_RESULT_ADDR
(fiveCoreSpec x)`, AND proves universal adversarial safety across ALL reachable states from
`stBoot1` reaching `VEX_DONE_PC`. -/
theorem fiveCore_boot0_jumpTo_all5Cores_core
    (env : MmioEnv 32)
    (x : BitVec 32) (initRams : Vec4 Imem) (initLatch : BitVec 32) (initPclkSnap : PclkSnap) :
    let st0 : MmioState 32 := fiveCoreConcreteJumpState x
    let bus0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4,
        pclkSnap := initPclkSnap, imemLatch := initLatch, restartActive := 0#4 }
    let bio0 : BioSystem :=
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRams } }
    ∃ stBoot1 : MmioState 32,
      Boot0Steps env 8 st0 stBoot1 ∧
      FiveCoreSteps env (st0, bus0, bio0) (stBoot1, bus0, bio0) ∧
      stBoot1.mach.pc = pc64 BOOT1_START ∧
      JumpedToBoot1 stBoot1 BOOT1_START ∧
      FiveCoreMemLayout stBoot1.mach.data.dmem x ∧
      (∃ fcDone : FiveCoreState,
        FiveCoreSteps env (stBoot1, bus0, bio0) fcDone ∧
        FiveCoreSteps env (st0, bus0, bio0) fcDone ∧
        fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
        fcDone.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
        memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
        FiveCoreMemLayout fcDone.1.mach.data.dmem x) ∧
      (∀ fc : FiveCoreState,
        FiveCoreSteps env (stBoot1, bus0, bio0) fc →
        FiveCoreMemLayout fc.1.mach.data.dmem x ∧
        (fc.1.mach.pc = pc64 VEX_DONE_PC →
          fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
          memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x))) := by
  intro st0 bus0 bio0
  have hLay0 : FiveCoreMemLayout st0.mach.data.dmem x := (fiveCoreConcreteDmem_layout x).2.2.1
  let tag0 := (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag
  obtain ⟨stBoot1, hB0Steps, hPcB1, hJmp, hDmemEq, hLogEq⟩ :=
    bao1xBoot0_jumpTo_exec_exact env st0 BOOT1_START tag0 (Or.inl rfl) rfl
      (by dsimp only [st0, fiveCoreConcreteJumpState]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (by dsimp only [st0, fiveCoreConcreteJumpState]
          exact RegFile.get_set_same _ (by decide) _)
  have hFcB0 : FiveCoreSteps env (st0, bus0, bio0) (stBoot1, bus0, bio0) :=
    fiveCoreSteps_of_boot0Steps hB0Steps (fun pfx hPfx ev hev => by
      have hLen := congrArg List.length (hLogEq.symm.trans hPfx)
      rw [List.length_append] at hLen
      have hNil : pfx = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hNil] at hev; cases hev)
  have hLayB1 : FiveCoreMemLayout stBoot1.mach.data.dmem x := by rw [hDmemEq]; exact hLay0
  have hBusInit : AmbaBusState.Init bus0 := ⟨rfl, rfl, rfl⟩
  have hStage1Init : FiveCoreStage1Init initRams x (stBoot1, bus0, bio0) :=
    ⟨hJmp, hLayB1, hBusInit, rfl⟩
  obtain ⟨fcDone, hRunS1, hDonePc, hA0, hRes, hLayDone⟩ :=
    fiveCore_vexStage1_reaches_done (env := env) hStage1Init hPcB1 (fiveCoreBioProgressWitness x)
  exact ⟨stBoot1, hB0Steps, hFcB0, hPcB1, hJmp, hLayB1,
    ⟨fcDone, hRunS1, hFcB0.trans hRunS1, hDonePc, hA0, hRes, hLayDone⟩,
    fun fc hSteps => fiveCore_vexStage1_safety (fiveCoreBioPipelineContract x) hStage1Init hSteps⟩

/-- **HEADLINE END-TO-END 5-CORE COMPOSITION THEOREM
(`fiveCore_boot0_jumpTo_all5Cores_endToEnd`):**
For ANY `env : MmioEnv 32`, ANY `oracle : SigCheckOracle`, ANY symbolic seed `x : BitVec 32`,
ANY arbitrary power-on BIO RAM contents `initRams : Vec4 Imem`, ANY arbitrary unreset
`initLatch : BitVec 32`, and ANY arbitrary unreset `initPclkSnap : PclkSnap`:
1. Official `v0.10.0` `bao1x-boot0.img` SHA-512 digests & complete security pillars hold
   (`Boot0V0100Sha512Certified` + `Boot0SiliconResetCaveatsEarlyInit` +
   `Boot0NonCryptoSecurityEndToEnd` incl. `bao1xBoot0_rustEntry_boot_policy` +
   `Boot0CryptoKatEd25519AndBoot1Abi` + `Boot0EndToEndNonVacuityWitness`),
2. Executes `8` real `Boot0Steps` of `v0.10.0` `bao1x-boot0.img` (`0x6000_6a54 → 0x6000_6a68:
   c.jr t0`) lifted directly into `FiveCoreSteps`, landing in `JumpedToBoot1 stBoot1 BOOT1_START`
   (`pc = pc64 BOOT1_START`, `a0 = KERNEL_START`, `a1 = 0`),
3. Immediately continues with ZERO state patching via `FiveCoreSteps` over the conservative
   asynchronous `AmbaBusStep` through Vex Stage-1 + all 4 BIO cores (`bioProg0..3Words`) to
   `VEX_DONE_PC`, arriving with `a0 = fiveCoreSpec x` AND
   `memLoadU32 dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)` (yielding both the Stage-1 segment
   and a single continuous `FiveCoreSteps` run from `fiveCoreConcreteJumpState x`), AND
4. Across ALL reachable states from `(stBoot1, bus0, bio0)` under ANY adversarial AMBA bus /
   4-core BIO schedule that reach `VEX_DONE_PC`: `a0 = fiveCoreSpec x` AND
   `memLoadU32 dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)`! -/
theorem fiveCore_boot0_jumpTo_all5Cores_endToEnd
    (env : MmioEnv 32) (oracle : SigCheckOracle)
    (x : BitVec 32) (initRams : Vec4 Imem) (initLatch : BitVec 32) (initPclkSnap : PclkSnap) :
    let st0 : MmioState 32 := fiveCoreConcreteJumpState x
    let bus0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4,
        pclkSnap := initPclkSnap, imemLatch := initLatch, restartActive := 0#4 }
    let bio0 : BioSystem :=
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRams } }
    (Boot0V0100Sha512Certified ∧
     Boot0SiliconResetCaveatsEarlyInit env ∧
     Boot0NonCryptoSecurityEndToEnd env oracle ∧
     Boot0CryptoKatEd25519AndBoot1Abi env ∧
     Boot0EndToEndNonVacuityWitness) ∧
    (∃ stBoot1 : MmioState 32,
      Boot0Steps env 8 st0 stBoot1 ∧
      FiveCoreSteps env (st0, bus0, bio0) (stBoot1, bus0, bio0) ∧
      stBoot1.mach.pc = pc64 BOOT1_START ∧
      JumpedToBoot1 stBoot1 BOOT1_START ∧
      FiveCoreMemLayout stBoot1.mach.data.dmem x ∧
      (∃ fcDone : FiveCoreState,
        FiveCoreSteps env (stBoot1, bus0, bio0) fcDone ∧
        FiveCoreSteps env (st0, bus0, bio0) fcDone ∧
        fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
        fcDone.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
        memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
        FiveCoreMemLayout fcDone.1.mach.data.dmem x) ∧
      (∀ fc : FiveCoreState,
        FiveCoreSteps env (stBoot1, bus0, bio0) fc →
        FiveCoreMemLayout fc.1.mach.data.dmem x ∧
        (fc.1.mach.pc = pc64 VEX_DONE_PC →
          fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
          memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)))) :=
  ⟨bao1xBoot0_v0100_verified_endToEnd env oracle,
   fiveCore_boot0_jumpTo_all5Cores_core env x initRams initLatch initPclkSnap⟩

/-- **Zero-Hypothesis Concrete Adversarial Execution & 4-Core Necessity Core Witness
(`fiveCore_boot0_handoff_witness_10_core`):**
Self-contained zero-hypothesis concrete witness (`x = 10#32 → 435#32`) with all three unreset
hardware stores adversarially dirty (`0xDEAD_BEEF` IMEMs, `0xCAFE_BABE` `imemLatch`,
`0xFFFF_FFFF`/`0xFFFF`/`0xBAD0_0BAD` `pclkSnap`), unified M2 layout, `8`-step `boot0::jump_to`
+ continuous `FiveCoreSteps` to `a0 = 435` & `SRAM = 435`, universal adversarial safety, and
`fiveCore_bioSystem_requires_all_4_cores` (fast `--strict-std3` auditable!). -/
theorem fiveCore_boot0_handoff_witness_10_core :
    let st0 : MmioState 32 := fiveCoreConcreteJumpState 10#32
    ((∀ (cid : CoreId) (w : BitVec 10),
        (fiveCoreAdvInitRams.get cid).readWord w = 0xDEAD_BEEF#32) ∧
     fiveCoreAdvBusInit.imemLatch = 0xCAFE_BABE#32 ∧
     fiveCoreAdvBusInit.pclkSnap.eventStatus = 0xFFFF_FFFF#32 ∧
     fiveCoreAdvBusInit.pclkSnap.flevel = 0xFFFF#16 ∧
     (∀ fid : FifoId, fiveCoreAdvBusInit.pclkSnap.fdout fid = 0xBAD0_0BAD#32)) ∧
    (Bao1xMmioMemLayout (fiveCoreConcreteDmem 10#32) ∧
     SramMapped (fiveCoreConcreteDmem 10#32) ∧
     FiveCoreMemLayout (fiveCoreConcreteDmem 10#32) 10#32 ∧
     memLoadU32 (fiveCoreConcreteDmem 10#32) FIVE_CORE_SEED_ADDR 10#32) ∧
    (∃ stBoot1 : MmioState 32,
      Boot0Steps fiveCoreConcreteEnv 8 st0 stBoot1 ∧
      FiveCoreSteps fiveCoreConcreteEnv
        (st0, fiveCoreAdvBusInit, fiveCoreAdvBioInit)
        (stBoot1, fiveCoreAdvBusInit, fiveCoreAdvBioInit) ∧
      stBoot1.mach.pc = pc64 BOOT1_START ∧
      JumpedToBoot1 stBoot1 BOOT1_START ∧
      (∃ fcDone : FiveCoreState,
        FiveCoreSteps fiveCoreConcreteEnv
          (st0, fiveCoreAdvBusInit, fiveCoreAdvBioInit) fcDone ∧
        fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
        fcDone.1.mach.data.regs.get .a0 = 435#32 ∧
        memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR 435#32 ∧
        FiveCoreMemLayout fcDone.1.mach.data.dmem 10#32) ∧
      (∀ fc : FiveCoreState,
        FiveCoreSteps fiveCoreConcreteEnv (stBoot1, fiveCoreAdvBusInit, fiveCoreAdvBioInit) fc →
        fc.1.mach.pc = pc64 VEX_DONE_PC →
        fc.1.mach.data.regs.get .a0 = 435#32 ∧
        memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR 435#32)) ∧
    (∀ (j : CoreId) (evts : List BioEvent),
      (∀ ev ∈ evts, IsEnvBioEvent fiveCoreAdvBusInit ev) →
      let sysDis : BioSystem :=
        { BioSystem.init with
          coreEnabled := (Vec4.replicate true).set j false
          shared := { BioSystem.init.shared with
            imems := loadAllBioProgsImems fiveCoreAdvInitRams
            fifos := (Vec4.replicate {}).set 0 { entries := [10#32], lastRead := 0#32 } } }
      (runTrace sysDis evts).shared.eventBits.getLsbD 0 = false ∧
      (runTrace sysDis evts).shared.gpio.out.getLsbD 0 = false) := by
  intro st0
  obtain ⟨stBoot1, hB0, hFcB0, hPcB1, hJmp, _,
      ⟨fcDone, _, hFcAll, hDonePc, hA0, hRes, hLayDone⟩, hSafe⟩ :=
    fiveCore_boot0_jumpTo_all5Cores_core fiveCoreConcreteEnv
      10#32 fiveCoreAdvInitRams 0xCAFE_BABE#32 fiveCoreAdvPclkSnap
  rw [fiveCoreSpec_10] at hA0 hRes hSafe
  refine ⟨⟨fun cid w => by
        rcases fin4_cases_local cid with rfl | rfl | rfl | rfl <;>
          exact fiveCoreAdvImem_readWord w,
      rfl, rfl, rfl, fun _ => rfl⟩,
    fiveCoreConcreteDmem_layout 10#32,
    ⟨stBoot1, hB0, hFcB0, hPcB1, hJmp,
      ⟨fcDone, hFcAll, hDonePc, hA0, hRes, hLayDone⟩,
      fun fc hSt hD => (hSafe fc hSt).2 hD⟩,
    fun j evts hEnv => ?_⟩
  exact fiveCore_bioSystem_requires_all_4_cores j 10#32 fiveCoreAdvBusInit _ evts
    rfl (allBioProgsLoaded_loadAll fiveCoreAdvInitRams)
    (fun c => by
      rcases fin4_cases_local c with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    rfl rfl rfl rfl rfl rfl hEnv

/-- **ZERO-HYPOTHESIS CONCRETE ADVERSARIAL NON-VACUITY WITNESS
(`fiveCore_boot0_handoff_witness_10`):**
Packages `fiveCore_boot0_handoff_witness_10_core` (`x = 10#32 → 435#32`, dirty `0xDEAD_BEEF`
IMEMs, dirty `0xCAFE_BABE` `imemLatch`, dirty `0xFFFF_FFFF`/`0xFFFF`/`0xBAD0_0BAD` `pclkSnap`,
and `fiveCore_bioSystem_requires_all_4_cores`) together with `Boot0V0100Sha512Certified`. -/
theorem fiveCore_boot0_handoff_witness_10 :
    let st0 : MmioState 32 := fiveCoreConcreteJumpState 10#32
    ((∀ (cid : CoreId) (w : BitVec 10),
        (fiveCoreAdvInitRams.get cid).readWord w = 0xDEAD_BEEF#32) ∧
     fiveCoreAdvBusInit.imemLatch = 0xCAFE_BABE#32 ∧
     fiveCoreAdvBusInit.pclkSnap.eventStatus = 0xFFFF_FFFF#32 ∧
     fiveCoreAdvBusInit.pclkSnap.flevel = 0xFFFF#16 ∧
     (∀ fid : FifoId, fiveCoreAdvBusInit.pclkSnap.fdout fid = 0xBAD0_0BAD#32)) ∧
    Boot0V0100Sha512Certified ∧
    (Bao1xMmioMemLayout (fiveCoreConcreteDmem 10#32) ∧
     SramMapped (fiveCoreConcreteDmem 10#32) ∧
     FiveCoreMemLayout (fiveCoreConcreteDmem 10#32) 10#32 ∧
     memLoadU32 (fiveCoreConcreteDmem 10#32) FIVE_CORE_SEED_ADDR 10#32) ∧
    (∃ stBoot1 : MmioState 32,
      Boot0Steps boot0ConcreteEnv 8 st0 stBoot1 ∧
      FiveCoreSteps boot0ConcreteEnv
        (st0, fiveCoreAdvBusInit, fiveCoreAdvBioInit)
        (stBoot1, fiveCoreAdvBusInit, fiveCoreAdvBioInit) ∧
      stBoot1.mach.pc = pc64 BOOT1_START ∧
      JumpedToBoot1 stBoot1 BOOT1_START ∧
      (∃ fcDone : FiveCoreState,
        FiveCoreSteps boot0ConcreteEnv
          (st0, fiveCoreAdvBusInit, fiveCoreAdvBioInit) fcDone ∧
        fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
        fcDone.1.mach.data.regs.get .a0 = 435#32 ∧
        memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR 435#32 ∧
        FiveCoreMemLayout fcDone.1.mach.data.dmem 10#32) ∧
      (∀ fc : FiveCoreState,
        FiveCoreSteps boot0ConcreteEnv (stBoot1, fiveCoreAdvBusInit, fiveCoreAdvBioInit) fc →
        fc.1.mach.pc = pc64 VEX_DONE_PC →
        fc.1.mach.data.regs.get .a0 = 435#32 ∧
        memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR 435#32)) ∧
    (∀ (j : CoreId) (evts : List BioEvent),
      (∀ ev ∈ evts, IsEnvBioEvent fiveCoreAdvBusInit ev) →
      let sysDis : BioSystem :=
        { BioSystem.init with
          coreEnabled := (Vec4.replicate true).set j false
          shared := { BioSystem.init.shared with
            imems := loadAllBioProgsImems fiveCoreAdvInitRams
            fifos := (Vec4.replicate {}).set 0 { entries := [10#32], lastRead := 0#32 } } }
      (runTrace sysDis evts).shared.eventBits.getLsbD 0 = false ∧
      (runTrace sysDis evts).shared.gpio.out.getLsbD 0 = false) :=
  let h := fiveCore_boot0_handoff_witness_10_core
  ⟨h.1, (bao1xBoot0_v0100_verified_endToEnd boot0ConcreteEnv rfc8032Ed25519phStrictOracle).1,
   h.2.1, h.2.2.1, h.2.2.2⟩

end -- public section

/-! ## 6. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_done_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_done_mono

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioPipelineContract'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioPipelineContract

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioProgressWitness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioProgressWitness

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreConcreteDmem_layout'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreConcreteDmem_layout

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bao1xBoot0_jumpTo_exec_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bao1xBoot0_jumpTo_exec_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_handoff_safety'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_handoff_safety

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_rustEntry_to_fiveCore_safety'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_rustEntry_to_fiveCore_safety

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreAdvImem_readWord'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCoreAdvImem_readWord

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_jumpTo_all5Cores_core'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_boot0_jumpTo_all5Cores_core

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_jumpTo_all5Cores_endToEnd'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_boot0_jumpTo_all5Cores_endToEnd

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_handoff_witness_10_core'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_boot0_handoff_witness_10_core

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_handoff_witness_10'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_handoff_witness_10

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

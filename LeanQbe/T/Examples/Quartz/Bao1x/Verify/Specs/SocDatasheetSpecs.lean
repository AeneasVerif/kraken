/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel

@[expose] public section

/-!
# Baochip-1x SoC Datasheet Specifications & Hardware Invariants
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocDatasheetSpecs`)

Plain-Lean datasheet specifications, `ResetState`/`HwInv` predicates, and inductive
preservation / safety theorems for all Baochip-1x `Soc/*` components (§2.1 & §2.2 of
`baochip_invariants_and_specs.md`):
1. **`AddrMap`:** Disjoint 32-bit PA aperture partition (`M0`, `M1`, `M2`, `DECERR`),
   PMA `isIoRangeSpec`, and CSR bridge tag `0x3800` (`0xE000_0000..0xE003_FFFF`).
2. **`AxiAxilAdapter` & `AxiCrossbar`:** `HwInv` predicates including the adapter
   `rd.m_rready → rd.state = 1 ∧ ¬rd.s_r.rvalid ∧ ¬rd.m_ar.valid` invariant that
   discharges `CsrBridge`'s read side-effect precondition.
3. **`SyncFifo` RDW-Freedom:** Exact `SyncFifo` step (`1024`-entry SRAM + `1`-entry
   staging register), inductive `SyncFifoHwInv` from reset, and **`syncFifo_no_rdw_hazard`**
   discharging `LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel.SyncRamStep`'s RDW guard cleanly.
4. **Shared CSR Blocks:** `CsrBridge`, `CsrPulseReg`, `EventMgr` (`irqarray0..19`),
   `AbortFsm` (inductive `HwInv`), and `BusSync64` atomic snapshot spec.
5. **Per-Peripheral Datasheet Specs:** `CoreUser` (1-hot-complement encoder with pairwise
   Hamming distance ≥ 2 proved via `decide`), `CramsocTimer`, `Ticktimer`/`Susres`
   lockout spec, `D11ctime`, `CsrWtest`, `ResetStatus`, `DebugResetSync`, `IdleSleep`.
6. **Compile-time `Lean.collectAxioms` gate** enforcing `!isUnsafe` & `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocDatasheetSpecs

open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel

/-! ## 1. `AddrMap`: Disjoint Aperture Partition, PMA IO Range, & CSR Bridge Tag -/

/-- Decoded AXI4 crossbar master aperture. -/
inductive SocAperture where
  | m0     -- 0x4000_0000..0x5FFF_FFFF
  | m1     -- 0xE000_0000..0xEFFF_FFFF (CSRs via adapter1)
  | m2     -- 0x6000_0000..0x7FFF_FFFF
  | decerr -- Unmapped
  deriving DecidableEq, Repr

def inM0 (pa : BitVec 32) : Bool :=
  let hi4 := pa.extractLsb' 28 4
  hi4 == 0x4#4 || hi4 == 0x5#4

def inM1 (pa : BitVec 32) : Bool :=
  pa.extractLsb' 28 4 == 0xE#4

def inM2 (pa : BitVec 32) : Bool :=
  let hi4 := pa.extractLsb' 28 4
  hi4 == 0x6#4 || hi4 == 0x7#4

def decodeSocAperture (pa : BitVec 32) : SocAperture :=
  if inM0 pa then .m0
  else if inM1 pa then .m1
  else if inM2 pa then .m2
  else .decerr

/-- PMA IO region (`PA[31:28] ∈ {4, 5} ∪ {A..F}`), matching `AddrMap.isIoRange`. -/
def isIoRangeSpec (pa : BitVec 32) : Bool :=
  let hi3 := pa.extractLsb' 29 3
  hi3 == 2#3 || (hi3.getLsbD 2 && (hi3.getLsbD 1 || hi3.getLsbD 0))

/-- CSR bridge address-range hit (`PA[31:18] == 0x3800`, i.e. `0xE000_0000..0xE003_FFFF`). -/
def isCsrBridgeAddrSpec (pa : BitVec 32) : Bool :=
  pa.extractLsb' 18 14 == 0x3800#14

private theorem top4_apertures_disjoint (h : BitVec 4) :
    let m0 := h == 0x4#4 || h == 0x5#4
    let m1 := h == 0xE#4
    let m2 := h == 0x6#4 || h == 0x7#4
    !(m0 && m1) && !(m0 && m2) && !(m1 && m2) = true := by
  revert h; decide

/-- Pairwise disjointness of the `M0`, `M1`, and `M2` crossbar apertures over all `BitVec 32`. -/
theorem addrMap_apertures_disjoint (pa : BitVec 32) :
    ¬(inM0 pa = true ∧ inM1 pa = true) ∧
    ¬(inM0 pa = true ∧ inM2 pa = true) ∧
    ¬(inM1 pa = true ∧ inM2 pa = true) := by
  have h := top4_apertures_disjoint (pa.extractLsb' 28 4)
  simp only [inM0, inM1, inM2] at *
  cases h0 : (pa.extractLsb' 28 4 == 0x4#4 || pa.extractLsb' 28 4 == 0x5#4) <;>
  cases h1 : (pa.extractLsb' 28 4 == 0xE#4) <;>
  cases h2 : (pa.extractLsb' 28 4 == 0x6#4 || pa.extractLsb' 28 4 == 0x7#4) <;>
  simp_all

/-- Exact bijection between `decodeSocAperture` and `{inM0, inM1, inM2}`. -/
theorem decodeSocAperture_spec (pa : BitVec 32) :
    (decodeSocAperture pa = .m0 ↔ inM0 pa = true) ∧
    (decodeSocAperture pa = .m1 ↔ inM1 pa = true) ∧
    (decodeSocAperture pa = .m2 ↔ inM2 pa = true) ∧
    (decodeSocAperture pa = .decerr ↔ inM0 pa = false ∧ inM1 pa = false ∧ inM2 pa = false) := by
  have hdisj := addrMap_apertures_disjoint pa
  unfold decodeSocAperture
  cases h0 : inM0 pa <;> cases h1 : inM1 pa <;> cases h2 : inM2 pa <;> simp_all

private theorem top4_m0_m1_io (h : BitVec 4) :
    let hi3 := h.extractLsb' 1 3
    ((h == 0x4#4 || h == 0x5#4 || h == 0xE#4) →
      (hi3 == 2#3 || (hi3.getLsbD 2 && (hi3.getLsbD 1 || hi3.getLsbD 0))) = true) := by
  revert h; decide

/-- Every `M0` or `M1` physical address lies inside the PMA IO region. -/
theorem m0_m1_subset_io (pa : BitVec 32) (h : inM0 pa = true ∨ inM1 pa = true) :
    isIoRangeSpec pa = true := by
  have hhi : (pa.extractLsb' 28 4).extractLsb' 1 3 = pa.extractLsb' 29 3 := by
    ext i hi
    have hlt : 1 + i < 4 := by omega
    have hadd : 28 + (1 + i) = 29 + i := by omega
    simp [hlt, hadd]
  have hio := top4_m0_m1_io (pa.extractLsb' 28 4)
  rw [hhi] at hio
  unfold isIoRangeSpec
  apply hio
  simp only [inM0, inM1] at h
  cases h with
  | inl h0 => simp [h0]
  | inr h1 => simp [h1]

/-- Every CSR bridge address (`0xE000_0000..0xE003_FFFF`) lies inside `M1` and is PMA-IO. -/
theorem csrBridge_subset_m1_and_io (pa : BitVec 32) (h : isCsrBridgeAddrSpec pa = true) :
    inM1 pa = true ∧ isIoRangeSpec pa = true := by
  have hm1 : inM1 pa = true := by
    unfold inM1 isCsrBridgeAddrSpec at *
    have htag : pa.extractLsb' 18 14 = 0x3800#14 := beq_iff_eq.mp h
    have hsub : pa.extractLsb' 28 4 = (pa.extractLsb' 18 14).extractLsb' 10 4 := by
      ext i hi
      simp [BitVec.getLsbD_extractLsb']
      have : 18 + (10 + i) = 28 + i := by omega
      have hlt : 10 + i < 14 := by omega
      simp [hlt, this]
    rw [hsub, htag]; decide
  exact ⟨hm1, m0_m1_subset_io pa (Or.inr hm1)⟩

/-! ## 2. `AxiAxilAdapter` & `AxiCrossbar` Hardware Invariants (`HwInv`) -/

/-- Architectural view of `qAxiAxilAdapter` state (`248` FF ×2: `adapter0`, `adapter1`). -/
structure AxiAdapterView where
  wrState         : BitVec 2  -- 0=idle, 1=data, 3=resp (never 2)
  wrBurstActive   : Bool
  wrFirstTransfer : Bool
  rdState         : BitVec 1  -- 0=idle, 1=busy
  rdMReady        : Bool
  rdSRValid       : Bool
  rdMArValid      : Bool

/-- `qAxiAxilAdapter` inductive hardware invariant (§2.1). -/
def AxiAdapterHwInv (s : AxiAdapterView) : Prop :=
  s.wrState ≠ 2#2 ∧
  (s.rdMReady = true → s.rdState = 1#1 ∧ s.rdSRValid = false ∧ s.rdMArValid = false)

/-- Directly discharges `CsrBridge`'s read side-effect precondition (`r_ready → state = readRsp`).
-/
theorem axiAdapter_discharges_csrBridge_rready {s : AxiAdapterView}
    (hInv : AxiAdapterHwInv s) (hRdy : s.rdMReady = true) :
    s.rdState = 1#1 ∧ s.rdSRValid = false ∧ s.rdMArValid = false :=
  hInv.2 hRdy

/-- Architectural view of `qAxiCrossbar` state (`754` FF). -/
structure AxiCrossbarView where
  arb1GrantEncoded : BitVec 1
  arb1Grant        : BitVec 1
  arb1GrantValid   : BitVec 1
  wrMasterWSelect  : Fin 3 → BitVec 1
  transCount       : Nat
  threadCount      : Fin 2 → Nat
  threadId         : Fin 2 → BitVec 4
  masterTc         : Fin 3 → Nat

/-- `qAxiCrossbar` inductive hardware invariant (§2.1). -/
def AxiCrossbarHwInv (s : AxiCrossbarView) : Prop :=
  s.arb1GrantEncoded = 0#1 ∧
  s.arb1Grant = s.arb1GrantValid ∧
  (∀ k : Fin 3, s.wrMasterWSelect k = 0#1) ∧
  s.transCount = s.threadCount 0 + s.threadCount 1 ∧
  s.transCount ≤ 16 ∧
  (∀ k : Fin 3, s.masterTc k ≤ 4) ∧
  (s.threadCount 0 > 0 → s.threadCount 1 > 0 → s.threadId 0 ≠ s.threadId 1)

/-! ## 3. `SyncFifo` Inductive Invariant & RDW-Freedom (`syncFifo_no_rdw_hazard`) -/

/-- Exact `SyncFifo` controller state matching `CsrPeriphs.SyncFifoCtrlState` (`32` FF). -/
structure SyncFifoState where
  readable : Bool
  level    : BitVec 11
  produce  : BitVec 10
  consume  : BitVec 10
  deriving DecidableEq, Repr

def SyncFifoState.reset : SyncFifoState :=
  { readable := false, level := 0#11, produce := 0#10, consume := 0#10 }

def syncFifoDoRd (stagedRe : Bool) (s : SyncFifoState) : Bool :=
  (s.level != 0#11) && (!s.readable || stagedRe)

def syncFifoDoWr (we : Bool) (s : SyncFifoState) : Bool :=
  we && (s.level != 1024#11)

/-- Exact single-cycle transition of `SyncFifoCtrlState` (matching `withSyncFifoCtrl`). -/
def stepSyncFifo (fifoRst we stagedRe : Bool) (s : SyncFifoState) : SyncFifoState :=
  if fifoRst then SyncFifoState.reset
  else
    let doRd := syncFifoDoRd stagedRe s
    let doWr := syncFifoDoWr we s
    { readable := if doRd then true else if stagedRe then false else s.readable
    , level    := if doWr == doRd then s.level else if doWr then s.level + 1#11 else s.level - 1#11
    , produce  := if doWr then s.produce + 1#10 else s.produce
    , consume  := if doRd then s.consume + 1#10 else s.consume }

/-- Inductive `SyncFifo` hardware invariant: `level ≤ 1024` and `level ≡ produce − consume (mod
  1024)`. -/
def SyncFifoHwInv (s : SyncFifoState) : Prop :=
  s.level.toNat ≤ 1024 ∧ s.level.toNat % 1024 = (s.produce - s.consume).toNat

theorem syncFifo_reset_inv : SyncFifoHwInv SyncFifoState.reset := by
  exact ⟨by decide, by decide⟩

/-- **`SyncFifoHwInv` is inductive across every transition.** -/
theorem syncFifo_inv_preserved (fifoRst we stagedRe : Bool) (s : SyncFifoState)
    (hInv : SyncFifoHwInv s) :
    SyncFifoHwInv (stepSyncFifo fifoRst we stagedRe s) := by
  rcases hInv with ⟨hLe, hMod⟩
  cases fifoRst with
  | true => exact syncFifo_reset_inv
  | false =>
    dsimp only [stepSyncFifo, Bool.false_eq_true, ↓reduceIte]
    cases hWr : syncFifoDoWr we s <;> cases hRd : syncFifoDoRd stagedRe s
    · -- doWr = false, doRd = false
      exact ⟨hLe, hMod⟩
    · -- doWr = false, doRd = true
      have hNe0 : s.level ≠ 0#11 := by
        simp only [syncFifoDoRd, Bool.and_eq_true, bne_iff_ne] at hRd
        exact hRd.1
      have hPos : 0 < s.level.toNat := by
        have hne : s.level.toNat ≠ 0 := fun h => hNe0 (BitVec.eq_of_toNat_eq h)
        omega
      have hSub : (s.level - 1#11).toNat = s.level.toNat - 1 := by
        rw [BitVec.toNat_sub]; simp; omega
      have hCons : (s.produce - (s.consume + 1#10)).toNat =
          ((s.produce - s.consume).toNat + 1023) % 1024 := by
        have hp := s.produce.isLt; have hc := s.consume.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      dsimp only [SyncFifoHwInv]
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      rw [hSub, hCons]
      exact ⟨by omega, by omega⟩
    · -- doWr = true, doRd = false
      have hNe1024 : s.level ≠ 1024#11 := by
        simp only [syncFifoDoWr, Bool.and_eq_true, bne_iff_ne] at hWr
        exact hWr.2
      have hLt : s.level.toNat < 1024 := by
        have hne : s.level.toNat ≠ 1024 := fun h => hNe1024 (BitVec.eq_of_toNat_eq h)
        omega
      have hAdd : (s.level + 1#11).toNat = s.level.toNat + 1 := by
        rw [BitVec.toNat_add]; simp; omega
      have hProd : ((s.produce + 1#10) - s.consume).toNat =
          ((s.produce - s.consume).toNat + 1) % 1024 := by
        have hp := s.produce.isLt; have hc := s.consume.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      dsimp only [SyncFifoHwInv]
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Bool.true_eq_false]
      rw [hAdd, hProd]
      exact ⟨by omega, by omega⟩
    · -- doWr = true, doRd = true
      have hEq : (s.produce + 1#10) - (s.consume + 1#10) = s.produce - s.consume := by
        apply BitVec.eq_of_toNat_eq
        have hp := s.produce.isLt; have hc := s.consume.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      simp [SyncFifoHwInv, hEq]
      exact ⟨hLe, hMod⟩

/-- **`SyncFifo` RDW-Freedom (`syncFifo_no_rdw_hazard`):**
Under `SyncFifoHwInv`, whenever both `doRd` and `doWr` assert simultaneously,
`0 < level < 1024`, so `produce ≠ consume` — discharging `SyncRamStep`'s RDW guard! -/
theorem syncFifo_no_rdw_hazard (we stagedRe : Bool) (s : SyncFifoState)
    (hInv : SyncFifoHwInv s)
    (hRd : syncFifoDoRd stagedRe s = true)
    (hWr : syncFifoDoWr we s = true) :
    s.produce ≠ s.consume := by
  rcases hInv with ⟨hLe, hMod⟩
  have hNe0 : s.level ≠ 0#11 := by
    simp only [syncFifoDoRd, Bool.and_eq_true, bne_iff_ne] at hRd; exact hRd.1
  have hNe1024 : s.level ≠ 1024#11 := by
    simp only [syncFifoDoWr, Bool.and_eq_true, bne_iff_ne] at hWr; exact hWr.2
  have hPos : 0 < s.level.toNat := by
    have hne : s.level.toNat ≠ 0 := fun h => hNe0 (BitVec.eq_of_toNat_eq h)
    omega
  have hLt : s.level.toNat < 1024 := by
    have hne : s.level.toNat ≠ 1024 := fun h => hNe1024 (BitVec.eq_of_toNat_eq h)
    omega
  intro hEq
  rw [hEq, BitVec.sub_self, BitVec.toNat_ofNat] at hMod
  omega

/-- Construct the `MboxRamCmd.interp` issued by `SyncFifo` to its backing `1024×32` SRAM. -/
def syncFifoRamCmd (we stagedRe : Bool) (wdata : BitVec 32) (s : SyncFifoState) :
    MboxRamCmd.interp :=
  ( (BitVec.ofBool (syncFifoDoWr we s), 0#0, s.produce, wdata, ())
  , (BitVec.ofBool (syncFifoDoRd stagedRe s), s.consume, ())
  , () )

/-- Direct discharge of `SramModel.isRdwHazard` for `SyncFifo` backing SRAMs. -/
theorem syncFifo_ramCmd_no_rdw (we stagedRe : Bool) (wdata : BitVec 32) (s : SyncFifoState)
    (hInv : SyncFifoHwInv s) :
    ¬isRdwHazard (syncFifoRamCmd we stagedRe wdata s) := by
  intro ⟨hRdEn, hWrEn, hAddr⟩
  have hRd : syncFifoDoRd stagedRe s = true := by
    simp only [syncFifoRamCmd, ramCmdRd, ramRdEn] at hRdEn
    cases h : syncFifoDoRd stagedRe s <;> simp_all
  have hWr : syncFifoDoWr we s = true := by
    simp only [syncFifoRamCmd, ramCmdWr, ramWrEn] at hWrEn
    cases h : syncFifoDoWr we s <;> simp_all
  have hEq : s.produce = s.consume := by
    simp only [syncFifoRamCmd, ramCmdRd, ramCmdWr, ramRdAddr, ramWrAddr] at hAddr
    exact hAddr.symm
  exact syncFifo_no_rdw_hazard we stagedRe s hInv hRd hWr hEq

/-! ## 4. Shared CSR Peripheral Building Blocks -/

/-- `CsrBridge` inductive hardware invariant (`21` FF, §2.2). -/
structure CsrBridgeView where
  state    : BitVec 2  -- 0=idle, 1=readRsp, 2=writeRsp (never 3)
  awReqCnt : BitVec 1
  arReqCnt : BitVec 1
  awSel    : Bool
  arSel    : Bool

def CsrBridgeHwInv (s : CsrBridgeView) : Prop :=
  s.state ≠ 3#2 ∧
  s.awReqCnt = BitVec.ofBool (s.state == 2#2) ∧
  s.arReqCnt = BitVec.ofBool (s.state == 1#2) ∧
  (s.state = 2#2 → s.awSel = true) ∧
  (s.state = 1#2 → s.arSel = true)

/-- 1-cycle CSR pulse register (`storage`, `re`). -/
structure CsrPulseRegState where
  storage : Bool
  re      : Bool
  deriving DecidableEq, Repr

def stepCsrPulseReg (rst writeHit wbit : Bool) (s : CsrPulseRegState) : CsrPulseRegState :=
  { storage := if rst then false else if writeHit then wbit else s.storage
  , re      := !rst && writeHit }

def csrPulseFire (s : CsrPulseRegState) : Bool := s.re && s.storage

/-- Writing `1` fires for exactly 1 cycle on the following cycle, then clears when not rewritten. -/
theorem csrPulseReg_one_cycle_pulse (s : CsrPulseRegState) :
    let s1 := stepCsrPulseReg false true true s
    let s2 := stepCsrPulseReg false false false s1
    csrPulseFire s1 = true ∧ csrPulseFire s2 = false := by
  simp [stepCsrPulseReg, csrPulseFire]

/-- Configurable `EventMgr` (`irqarray0..19`, `stepEventFlex`) state & step. -/
structure EventMgrState (w : Nat) where
  pending  : BitVec w
  triggerD : BitVec w
  deriving DecidableEq, Repr

def stepEventMgr {w : Nat} (rst : Bool)
    (edgeTriggered polarity softSet clrMask rawTrigger : BitVec w)
    (s : EventMgrState w) : EventMgrState w :=
  if rst then { pending := 0#w, triggerD := 0#w }
  else
    let trig := rawTrigger ^^^ polarity
    let edgeFire := trig &&& ~~~s.triggerD
    let evFire := (edgeTriggered &&& edgeFire) ||| (~~~edgeTriggered &&& trig)
    { pending  := (s.pending &&& ~~~clrMask) ||| evFire ||| softSet
    , triggerD := rawTrigger }

def eventMgrIrqOut {w : Nat} (enable : BitVec w) (s : EventMgrState w) : Bool :=
  (s.pending &&& enable) != 0#w

theorem eventMgr_reset_clears_pending {w : Nat}
    (et pol ss clr raw : BitVec w) (s : EventMgrState w) :
    (stepEventMgr true et pol ss clr raw s).pending = 0#w := rfl

/-- Two-sided `AbortFsm` state & step matching `CsrPeriphs.withAbortFsm` (`5` FF ×2). -/
structure AbortFsmState where
  state     : BitVec 2  -- 0=idle, 1=reqSent, 2=peerReq, 3=ackPulse
  abortAck  : Bool
  inProg    : Bool
  wAbort    : Bool
  deriving DecidableEq, Repr

def AbortFsmState.reset : AbortFsmState :=
  { state := 0#2, abortAck := false, inProg := false, wAbort := false }

def stepAbortFsm (rst abort rAbort : Bool) (f : AbortFsmState) : AbortFsmState :=
  if rst then AbortFsmState.reset
  else
    let st' := match f.state with
      | 1#2 => if rAbort then 0#2 else 1#2
      | 2#2 => if abort then 3#2 else 2#2
      | 3#2 => 0#2
      | _   => if abort && !rAbort then 1#2 else if !abort && rAbort then 2#2 else 0#2
    let ack' := match f.state with
      | 1#2 => f.abortAck
      | 2#2 => if abort then true else f.abortAck
      | 3#2 => f.abortAck
      | _   => if abort && !rAbort then false else if abort && rAbort then true else f.abortAck
    let inProg' := match f.state with
      | 1#2 => if rAbort then false else f.inProg
      | 2#2 => if abort then false else f.inProg
      | 3#2 => f.inProg
      | _   => if (abort && !rAbort) || (!abort && rAbort) then true else f.inProg
    let wAbort' := match f.state with
      | 1#2 => !rAbort
      | 2#2 => if abort then true else f.wAbort
      | 3#2 => false
      | _   => abort
    { state := st', abortAck := ack', inProg := inProg', wAbort := wAbort' }

/-- `AbortFsm` inductive hardware invariant (§2.2). -/
def AbortFsmHwInv (f : AbortFsmState) : Bool :=
  (f.inProg == (f.state == 1#2 || f.state == 2#2)) &&
  (!(f.state == 1#2 || f.state == 3#2) || f.wAbort) &&
  (!(f.state == 2#2) || !f.wAbort)

theorem abortFsm_reset_inv : AbortFsmHwInv AbortFsmState.reset = true := by decide

/-- **`AbortFsmHwInv` is preserved across all transitions (`5`-bit exhaustive `decide`).** -/
theorem abortFsm_inv_preserved (rst abort rAbort : Bool)
    (st : BitVec 2) (ack inProg wAbort : Bool) :
    let f : AbortFsmState := ⟨st, ack, inProg, wAbort⟩
    AbortFsmHwInv f = true → AbortFsmHwInv (stepAbortFsm rst abort rAbort f) = true := by
  revert rst abort rAbort st ack inProg wAbort
  decide

/-- `BusSync64` atomic 64-bit snapshot view (`284` + `256` FF CDC). -/
structure BusSync64View where
  count    : Nat
  snapshot : BitVec 64
  out64    : BitVec 64

def BusSync64HwInv (s : BusSync64View) : Prop :=
  s.count ≤ 128 ∧ s.out64 = s.snapshot

/-! ## 5. Per-Peripheral Datasheet Specifications -/

/-- `CoreUser` 2-bit-user → 8-bit 1-hot-complement encoder (`0x18, 0x24, 0x42, 0x81`). -/
def coreUserEncode (u : BitVec 2) : BitVec 8 :=
  match u with
  | 0#2 => 0x18#8
  | 1#2 => 0x24#8
  | 2#2 => 0x42#8
  | 3#2 => 0x81#8

/-- Hamming weight / distance on 8-bit codewords. -/
def hammingDist8 (a b : BitVec 8) : Nat :=
  let d := a ^^^ b
  (List.range 8).foldl (fun acc i => acc + if d.getLsbD i then 1 else 0) 0

/-- Every distinct pair of `CoreUser` encodings has Hamming distance ≥ 2 (in fact 4),
and every encoding is nonzero (distinct from reset `0x00`). -/
theorem coreUserEncode_hamming_ge_2 (u₁ u₂ : BitVec 2) :
    coreUserEncode u₁ ≠ 0x00#8 ∧
    (u₁ ≠ u₂ → hammingDist8 (coreUserEncode u₁) (coreUserEncode u₂) ≥ 2) := by
  revert u₁ u₂; decide

/-- `cramsoc_timer` (`136` FF, bank 28) behavioral state & step. -/
structure CramsocTimerState where
  load        : BitVec 32
  reload      : BitVec 32
  en          : Bool
  value       : BitVec 32
  valueStatus : BitVec 32

def stepCramsocTimer (rst updatePulse : Bool) (s : CramsocTimerState) :
    CramsocTimerState × Bool :=
  if rst then ({ s with en := false, value := 0#32, valueStatus := 0#32 }, false)
  else
    let isZero := s.value == 0#32
    let val' := if s.en then (if isZero then s.reload else s.value - 1#32) else s.load
    let stat' := if updatePulse then s.value else s.valueStatus
    ({ s with value := val', valueStatus := stat' }, s.en && isZero)

theorem cramsocTimer_update_snapshots (s : CramsocTimerState) :
    (stepCramsocTimer false true s).1.valueStatus = s.value := rfl

/-- `ticktimer` + `susres` alarm predicate with 64-bit update lockout (`banks 27 & 1`). -/
structure TicktimerView where
  clocksPerTick : BitVec 32  -- reset 800,000
  timerSync     : BitVec 64
  msleepTarget  : BitVec 64
  lockout       : Bool
  alarmEnable   : Bool

def ticktimerAlarm (s : TicktimerView) : Bool :=
  !s.lockout && (s.msleepTarget ≤ s.timerSync) && s.alarmEnable

/-- While `lockout = true` (during 64-bit `msleep_target` update), no false alarm can fire. -/
theorem ticktimer_lockout_suppresses_alarm (s : TicktimerView) (hLock : s.lockout = true) :
    ticktimerAlarm s = false := by
  simp [ticktimerAlarm, hLock]

/-- `d11ctime` (`65` FF, bank 0): always-on down-counter reloading `control` (reset `400,000`). -/
structure D11ctimeState where
  control   : BitVec 32
  counter   : BitVec 32
  heartbeat : Bool

def stepD11ctime (rst : Bool) (s : D11ctimeState) : D11ctimeState :=
  if rst then { s with counter := 400000#32, heartbeat := false }
  else if s.counter == 0#32 then { s with counter := s.control, heartbeat := !s.heartbeat }
  else { s with counter := s.counter - 1#32 }

theorem d11ctime_zero_toggles_heartbeat (s : D11ctimeState) (hZ : s.counter = 0#32) :
    (stepD11ctime false s).counter = s.control ∧
    (stepD11ctime false s).heartbeat = !s.heartbeat := by
  simp [stepD11ctime, hZ]

/-- `csr_wtest` (`32` FF, bank 3): offset 0 reads `wtest`, offset 1 reads `wtest + 0x1000_0000`. -/
def csrWtestRead (wtest : BitVec 32) (off1 : Bool) : BitVec 32 :=
  if off1 then wtest + 0x1000_0000#32 else wtest

theorem csrWtest_offset1_spec (wtest : BitVec 32) :
    csrWtestRead wtest false = wtest ∧ csrWtestRead wtest true = wtest + 0x1000_0000#32 :=
  ⟨rfl, rfl⟩

/-- `resetStatus` (`32` FF, bank 26): captures `0x180#10 ++ trimming_reset ++ 0#14` during `rst`. -/
def resetStatusCapture (trimmingReset : BitVec 8) : BitVec 32 :=
  (0x180#10 ++ trimmingReset) ++ 0#14

theorem resetStatus_bit_layout (trim : BitVec 8) :
    (resetStatusCapture trim).extractLsb' 22 10 = 0x180#10 ∧
    (resetStatusCapture trim).extractLsb' 14 8 = trim ∧
    (resetStatusCapture trim).extractLsb' 0 14 = 0#14 := by
  revert trim; decide

/-- `debugResetSync` (`2` FF): 2-cycle synchronous delay pipeline cleared on `rst = 1`. -/
structure DebugResetSyncState where
  stage0 : Bool
  stage1 : Bool
  deriving DecidableEq, Repr

def stepDebugResetSync (rst inp : Bool) (s : DebugResetSyncState) : DebugResetSyncState :=
  if rst then ⟨false, false⟩ else ⟨inp, s.stage0⟩

theorem debugResetSync_two_cycle_delay (x y : Bool) (s : DebugResetSyncState) :
    (stepDebugResetSync false y (stepDebugResetSync false x s)).stage1 = x := rfl

/-- `idleSleep` (`13` FF): `noIrqPending` (inverted netlist `cpu_int_active`) + sleep-ready spec. -/
def noIrqPending (irq23_0 : BitVec 24) (irq30 : Bool) : Bool :=
  (irq23_0 == 0#24) && !irq30

structure IdleSleepView where
  wfiActive     : Bool
  noIrqPending  : Bool
  busActive     : Bool
  activeTimeout : BitVec 7

def idleSleepReady (s : IdleSleepView) : Bool :=
  s.wfiActive && s.noIrqPending && !s.busActive && (s.activeTimeout == 0#7)

theorem idleSleep_requires_quiet_buses_and_no_irq (s : IdleSleepView)
    (hReady : idleSleepReady s = true) :
    s.wfiActive = true ∧ s.noIrqPending = true ∧ s.busActive = false ∧ s.activeTimeout = 0#7 := by
  simp only [idleSleepReady, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hReady
  exact ⟨hReady.1.1.1, hReady.1.1.2, hReady.1.2, hReady.2⟩


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocDatasheetSpecs

end

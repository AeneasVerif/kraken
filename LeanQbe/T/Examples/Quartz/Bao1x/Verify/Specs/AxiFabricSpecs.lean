/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

@[expose] public section

/-!
# Functional Specifications & Inductive Invariants for `AxiFabric` (`1,250` FF)
  (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs`)

Plain-Lean specifications and zero-sorry (`<= std3`) proofs targeting the CEC-verified AXI4
fabric in `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric` (`754`-FF `qAxiCrossbar` + `248`-FF
`qAxiAxilAdapter`):

1. **`adapter_reset_establishes`:** `rst = 1#1` clears all `248` FF of `qAxiAxilAdapter`
   (`wr.state = AdapterWrFsm.idle`, `rd.state = 0#1`, all valids/readys `0#1`).
2. **`adapter_rd_mRready_inv_preserved`:** proves directly on live `stepAdapterRd` (and lifted
   to `qAxiAxilAdapter`) that `rd.mRready = 1#1 → rd.state = 1#1 ∧ rd.sR.rvalid = 0#1 ∧
   rd.mAr.valid = 0#1` holds after reset and is inductively preserved by every cycle (discharging
   `CsrBridge`'s read side-effect precondition on live RTL).
3. **`adapter_wr_state_isArch`:** `wr.state ≠ AdapterWrFsm.reserved2` (`AdapterWrFsm.isArch`)
   holds after reset and is inductively preserved by every cycle of `stepAdapterWr` /
   `qAxiAxilAdapter`.
4. **`crossbar_asyncRst_exact_partition`:** proves directly on live `crossbarAsyncRst` that:
   - all `3` `wr.masters[k].own.wSelectNew = 1#1`,
     - all `38` sync-only arbiter flops (`rd.rArb`, `rd.masters[k].arb`, `wr.bArb`,
     `wr.masters[k].arb`)
     are preserved identically,
     - all remaining `713` async-clear flops (addr routers, slices, decerr, `transCount`, `s0`,
     `mWcValid`)
     are cleared to `0` (`713 + 3 + 38 = 754` FF).
5. **`crossbar_sync_reset_establishes`:** `rst = 1#1` on `qAxiCrossbar` clears all
   counters/valids/arbiters and sets all 3 `wr.masters[k].own.wSelectNew = 1#1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric

/-! ## 1. `qAxiAxilAdapter` (`248` FF) Reset, `mRready` Invariant & `AdapterWrFsm.isArch` -/

/-- Read-adapter invariant discharging `CsrBridge`'s read side-effect precondition:
whenever `rd.mRready = 1#1`, the read adapter is active (`state = 1#1`), the slave R buffer is
empty (`sR.rvalid = 0#1`), and no AR request is pending (`mAr.valid = 0#1`). -/
def AdapterRdMRreadyInv (rd : AdapterRdState.qtype.interp) : Prop :=
  qget(rd.mRready) = 1#1 →
    qget(rd.state) = 1#1 ∧
    qget(rd.sR.rvalid) = 0#1 ∧
    qget(rd.mAr.valid) = 0#1

/-- Architectural-state predicate on `AdapterWrState.state` (`≠ AdapterWrFsm.reserved2`). -/
def AdapterWrStateIsArch (wr : AdapterWrState.qtype.interp) : Prop :=
  (AdapterWrFsm.ofQ qget(wr.state)).isArch

/-- **Theorem 1 (`adapter_reset_establishes`):** `rst = 1#1` clears all `248` FF of
`qAxiAxilAdapter` (`wr.state = AdapterWrFsm.idle`, `rd.state = 0#1`, all valids/readys `0#1`),
establishing both `AdapterRdMRreadyInv` and `AdapterWrStateIsArch`. -/
theorem adapter_reset_establishes
    (st : AxiAxilAdapterState.qtype.interp) (inp : AxiAxilAdapterIn.qtype.interp)
    (hRst : qget(inp.rst) = 1#1) :
    let st' := (qAxiAxilAdapter.stepFn st inp).1
    st' = AxiAxilAdapterState.qtype.default ∧
    qget(st'.rd.state) = 0#1 ∧
    qget(st'.rd.sArready) = 0#1 ∧
    qget(st'.rd.sR.rvalid) = 0#1 ∧
    qget(st'.rd.mAr.valid) = 0#1 ∧
    qget(st'.rd.mRready) = 0#1 ∧
    qget(st'.wr.state) = AdapterWrFsm.idle.toQ ∧
    qget(st'.wr.sOut) = AxiWrSlaveOut.qtype.default ∧
    qget(st'.wr.mAw.valid) = 0#1 ∧
    qget(st'.wr.mW.valid) = 0#1 ∧
    qget(st'.wr.mBready) = 0#1 ∧
    AdapterRdMRreadyInv qget(st'.rd) ∧
    AdapterWrStateIsArch qget(st'.wr) := by
  rcases st with ⟨rd, wr, ⟨⟩⟩
  rcases inp with ⟨rst, sAw, sW, sBr, sAr, sRr, mAwr, mWr, mB, mArr, mR, ⟨⟩⟩
  change rst = 1#1 at hRst
  subst hRst
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro h; change 0#1 = 1#1 at h; exact absurd h (by decide)

/-- **Theorem 2a (`stepAdapterRd_mRready_inv`):** directly on live `AxiFabric.stepAdapterRd`,
`AdapterRdMRreadyInv` holds after EVERY cycle (from any state, including reset and normal cycles).
-/
theorem stepAdapterRd_mRready_inv
    (rst : BitVec 1) (sAr : AxiAdapterAddrChan.qtype.interp)
    (sRready mArready : BitVec 1) (mR : AxiLiteR.qtype.interp)
    (rd : AdapterRdState.qtype.interp) :
    AdapterRdMRreadyInv
      (stepAdapterRd (var := QType.interp) (fn := QType.interpFn)
        (.const rst) (.const sAr) (.const sRready) (.const mArready) (.const mR) (.const rd)).interp
          := by
  rcases rd with ⟨stReg, id, addr, burst, bSz, sArr,
                  ⟨rid, rdata, rresp, rlast, rval, ⟨⟩⟩,
                  ⟨arAddr, arProt, arVal, ⟨⟩⟩, mRr, ⟨⟩⟩
  rcases sAr with ⟨aId, aAddr, aLen, aSz, aBurst, aLock, aCache, aProt, aVal, ⟨⟩⟩
  rcases mR with ⟨mrData, mrResp, mrVal, ⟨⟩⟩
  intro hMrr
  rcases QType.bool_cases rst with rfl | rfl
  · let arAccept : BitVec 1 := sArr &&& aVal
    let rAccept  : BitVec 1 := mRr &&& mrVal
    let burstZ   : BitVec 1 := BitVec.ofBool (burst == 0#8)
    let notMAr   : BitVec 1 := BitVec.ofBool (arVal == 0#1)
    have hAux : ∀ (sReg : BitVec 1),
        (if (BitVec.ofBool (sReg == 1#1)) != 0#1 then
           (if rAccept != 0#1 then 0#1 else BitVec.ofBool (rval == 0#1) &&& notMAr)
         else 0#1) = 1#1 →
        (if (BitVec.ofBool (sReg == 1#1)) != 0#1 then
           (if rAccept != 0#1 then (if burstZ != 0#1 then 0#1 else 1#1) else 1#1)
         else (if arAccept != 0#1 then 1#1 else 0#1)) = 1#1 ∧
        (if (BitVec.ofBool (sReg == 1#1) &&& rAccept) != 0#1 then 1#1
         else rval &&& BitVec.ofBool (sRready == 0#1)) = 0#1 ∧
        (if ((BitVec.ofBool (sReg == 1#1) &&& rAccept &&& BitVec.ofBool (burstZ == 0#1)) |||
             (BitVec.ofBool (sReg == 0#1) &&& arAccept)) != 0#1 then 1#1
         else arVal &&& BitVec.ofBool (mArready == 0#1)) = 0#1 := by
      intro sReg hMrr'
      dsimp only [arAccept, rAccept, burstZ, notMAr] at hMrr' ⊢
      rcases QType.bool_cases sReg with rfl | rfl
      · simp at hMrr'
      · rcases QType.bool_cases mRr with rfl | rfl <;>
        rcases QType.bool_cases mrVal with rfl | rfl <;>
        rcases QType.bool_cases rval with rfl | rfl <;>
        rcases QType.bool_cases arVal with rfl | rfl <;>
        simp at hMrr' ⊢
    exact hAux stReg hMrr
  · change 0#1 = 1#1 at hMrr; exact absurd hMrr (by decide)

/-- **Theorem 2b (`adapter_rd_mRready_inv_preserved`):** `AdapterRdMRreadyInv` is inductively
preserved by every step of `qAxiAxilAdapter`. -/
theorem adapter_rd_mRready_inv_preserved
    (st : AxiAxilAdapterState.qtype.interp) (inp : AxiAxilAdapterIn.qtype.interp)
    (_hInv : AdapterRdMRreadyInv st.1) :
    AdapterRdMRreadyInv (qAxiAxilAdapter.stepFn st inp).1.1 := by
  rcases st with ⟨rd, wr, ⟨⟩⟩
  rcases inp with ⟨rst, sAw, sW, sBr, sAr, sRr, mAwr, mWr, mB, mArr, mR, ⟨⟩⟩
  exact stepAdapterRd_mRready_inv rst sAr sRr mArr mR rd

/-- **Theorem 3a (`stepAdapterWr_state_isArch`):** directly on live `AxiFabric.stepAdapterWr`,
`wr'.state` is ALWAYS an architectural `AdapterWrFsm` state (`≠ AdapterWrFsm.reserved2`), even
starting from `reserved2` (silicon fallback to `idle`). -/
theorem stepAdapterWr_state_isArch
    (rst : BitVec 1) (sAw : AxiAdapterAddrChan.qtype.interp)
    (sW : AxiAdapterWChan.qtype.interp) (sBready mAwready mWready : BitVec 1)
    (mB : AxiLiteB.qtype.interp) (wr : AdapterWrState.qtype.interp) :
    AdapterWrStateIsArch
      (stepAdapterWr (var := QType.interp) (fn := QType.interpFn)
        (.const rst) (.const sAw) (.const sW) (.const sBready)
        (.const mAwready) (.const mWready) (.const mB) (.const wr)).interp := by
  rcases wr with ⟨stReg, id, addr, burst, bSz, bAct, fXfer,
                  ⟨awRdy, wRdy, bid, bresp, bval, ⟨⟩⟩, mAw, mW, mBr, ⟨⟩⟩
  rcases sAw with ⟨aId, aAddr, aLen, aSz, aBurst, aLock, aCache, aProt, aVal, ⟨⟩⟩
  rcases sW with ⟨wData, wStrb, wLast, wVal, ⟨⟩⟩
  rcases mB with ⟨mbResp, mbVal, ⟨⟩⟩
  rcases QType.bool_cases rst with rfl | rfl
  · let sReg  : BitVec 2 := stReg
    let awAcc : BitVec 1 := awRdy &&& aVal
    let wAcc  : BitVec 1 := wRdy &&& wVal
    let bAcc  : BitVec 1 := mBr &&& mbVal
    let nxt : BitVec 2 :=
      if (BitVec.ofBool (sReg == 0#2)) != 0#1 then (if awAcc != 0#1 then 1#2 else 0#2)
      else if (BitVec.ofBool (sReg == 1#2)) != 0#1 then (if wAcc != 0#1 then 3#2 else 1#2)
      else if (BitVec.ofBool (sReg ==
        3#2)) != 0#1 then (if bAcc != 0#1 then (if bAct != 0#1 then 1#2 else 0#2) else 3#2)
      else if (BitVec.ofBool (sReg == 2#2)) != 0#1 then 0#2
      else 0#2
    change (AdapterWrFsm.ofQ nxt).isArch
    have hClosed : ∀ (s : BitVec 2) (a w b ba : BitVec 1),
        (AdapterWrFsm.ofQ
          (if (BitVec.ofBool (s == 0#2)) != 0#1 then (if a != 0#1 then 1#2 else 0#2)
           else if (BitVec.ofBool (s == 1#2)) != 0#1 then (if w != 0#1 then 3#2 else 1#2)
           else if (BitVec.ofBool (s ==
             3#2)) != 0#1 then (if b != 0#1 then (if ba != 0#1 then 1#2 else 0#2) else 3#2)
           else if (BitVec.ofBool (s == 2#2)) != 0#1 then 0#2
           else 0#2)).isArch := by
      intro s a w b ba
      have hBv2 : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide
      rcases hBv2 s with rfl | rfl | rfl | rfl
      · rcases QType.bool_cases a with rfl | rfl <;> trivial
      · rcases QType.bool_cases w with rfl | rfl <;> trivial
      · trivial
      · rcases QType.bool_cases b with rfl | rfl <;>
        rcases QType.bool_cases ba with rfl | rfl <;> trivial
    exact hClosed sReg awAcc wAcc bAcc bAct
  · change (AdapterWrFsm.ofQ 0#2).isArch; trivial

/-- **Theorem 3b (`adapter_wr_state_isArch`):** `AdapterWrStateIsArch` holds after reset and is
inductively preserved by every cycle of `qAxiAxilAdapter`. -/
theorem adapter_wr_state_isArch
    (st : AxiAxilAdapterState.qtype.interp) (inp : AxiAxilAdapterIn.qtype.interp)
    (_hArch : AdapterWrStateIsArch st.2.1) :
    AdapterWrStateIsArch (qAxiAxilAdapter.stepFn st inp).1.2.1 := by
  rcases st with ⟨rd, wr, ⟨⟩⟩
  rcases inp with ⟨rst, sAw, sW, sBr, sAr, sRr, mAwr, mWr, mB, mArr, mR, ⟨⟩⟩
  exact stepAdapterWr_state_isArch rst sAw sW sBr mAwr mWr mB wr

/-! ## 2. `qAxiCrossbar` (`754` FF) Async-Reset Exact Partition & Sync-Reset Theorems -/

/-- Reset value of `CrossbarWrMasterOwnState` (`wSelectNew = 1#1`, others `0`). -/
abbrev wrMasterOwnReset : CrossbarWrMasterOwnState.qtype.interp :=
  (0#3, 1#1, 0#1, 0#1, ())

/-- Exact flop-count arithmetic of the silicon async-reset partition (`713 + 3 + 38 = 754` FF). -/
theorem crossbar_asyncRst_flop_budget :
    -- 38 sync-reset-only arbiter flops: rArb (10) + 3×rd.arb (9) + bArb (10) + 3×wr.arb (9)
    Arbiter4State.qtype.size + 3 * Arbiter1State.qtype.size +
    Arbiter4State.qtype.size + 3 * Arbiter1State.qtype.size = 38 ∧
    -- 3 async-set wSelectNew flops + 38 sync-only + 713 async-clear = 754 FF
    713 + 3 + 38 = CrossbarState.qtype.size := by
  decide

/-- **Theorem 4 (`crossbar_asyncRst_exact_partition`):** directly on live
`AxiFabric.crossbarAsyncRst`:
  - all `3` `wr.masters[k].own.wSelectNew = 1#1` (with `transCount = 0#3, wSelect = 0#1,
  wSelectValid = 0#1`),
- all `38` sync-only arbiter flops (`rd.rArb`, `rd.masters[k].arb`, `wr.bArb`, `wr.masters[k].arb`)
  are preserved identically,
- all remaining `713` async-clear flops (`rd.addr`, `rd.decerr`, `rd.masters[k].{tc, ar}`,
  `wr.addr`, `wr.mWcValid`, `wr.s0`, `wr.masters[k].{aw, w}`) are cleared to `0` (`.default`). -/
theorem crossbar_asyncRst_exact_partition (st : CrossbarState.qtype.interp) :
    let st' := (crossbarAsyncRst (var := QType.interp) (fn := QType.interpFn) (.const st)).interp
    match st.1.2.2.2.1, st'.1.2.2.2.1, st.2.1.2.2.2.2.1, st'.2.1.2.2.2.2.1 with
    | .cons rm0 (.cons rm1 (.cons rm2 .nil)),
      .cons rm0' (.cons rm1' (.cons rm2' .nil)),
      .cons wm0 (.cons wm1 (.cons wm2 .nil)),
      .cons wm0' (.cons wm1' (.cons wm2' .nil)) =>
      -- (a) All 3 `wr.masters[k].own` async-set `wSelectNew = 1#1` and async-clear rest
      wm0'.1 = wrMasterOwnReset ∧ wm1'.1 = wrMasterOwnReset ∧ wm2'.1 = wrMasterOwnReset ∧
      -- (b) All 38 sync-only arbiter flops preserved identically
      st'.1.2.1 = st.1.2.1 ∧
      rm0'.2.1 = rm0.2.1 ∧ rm1'.2.1 = rm1.2.1 ∧ rm2'.2.1 = rm2.2.1 ∧
      st'.2.1.2.2.1 = st.2.1.2.2.1 ∧
      wm0'.2.1 = wm0.2.1 ∧ wm1'.2.1 = wm1.2.1 ∧ wm2'.2.1 = wm2.2.1 ∧
      -- (c) All remaining 713 async-clear flops cleared to 0 (`.default`)
      st'.1.1 = CrossbarAddrRouterState.qtype.default ∧
      st'.1.2.2.1 = CrossbarRdDecerrState.qtype.default ∧
      rm0'.1 = 0#3 ∧ rm0'.2.2.1 = AxiAddrSliceState.qtype.default ∧
      rm1'.1 = 0#3 ∧ rm1'.2.2.1 = AxiAddrSliceState.qtype.default ∧
      rm2'.1 = 0#3 ∧ rm2'.2.2.1 = AxiAddrSliceState.qtype.default ∧
      st'.2.1.1 = CrossbarAddrRouterState.qtype.default ∧
      st'.2.1.2.1 = 0#1 ∧
      st'.2.1.2.2.2.1 = CrossbarWrSlaveState.qtype.default ∧
      wm0'.2.2.1 = AxiAddrSliceState.qtype.default ∧
        wm0'.2.2.2.1 = AxiWSkidSliceState.qtype.default ∧
      wm1'.2.2.1 = AxiAddrSliceState.qtype.default ∧
        wm1'.2.2.2.1 = AxiWSkidSliceState.qtype.default ∧
      wm2'.2.2.1 = AxiAddrSliceState.qtype.default ∧
        wm2'.2.2.2.1 = AxiWSkidSliceState.qtype.default := by
  rcases st with ⟨⟨rdAddr, rdRarb, rdDec, rdMs, ⟨⟩⟩,
                  ⟨wrAddr, wrMwc, wrBarb, wrS0, wrMs, ⟨⟩⟩, ⟨⟩⟩
  cases rdMs with | cons rm0 rtl1 => cases rtl1 with | cons rm1 rtl2 =>
  cases rtl2 with | cons rm2 rtl3 => cases rtl3 with | nil =>
  cases wrMs with | cons wm0 wtl1 => cases wtl1 with | cons wm1 wtl2 =>
  cases wtl2 with | cons wm2 wtl3 => cases wtl3 with | nil =>
  exact ⟨rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 5 (`crossbar_sync_reset_establishes`):** `rst = 1#1` on `qAxiCrossbar` clears
every counter, valid, slice, router, decerr sink, and arbiter across all `754` FF, and sets all
`3` `wr.masters[k].own.wSelectNew = 1#1`. -/
theorem crossbar_sync_reset_establishes
    (st : CrossbarState.qtype.interp) (inp : CrossbarIn.qtype.interp)
    (hRst : inp.1 = 1#1) :
    let st' := (qAxiCrossbar.stepFn st inp).1
    st'.1 = CrossbarRdState.qtype.default ∧
    st'.2.1.1 = CrossbarAddrRouterState.qtype.default ∧
    st'.2.1.2.1 = 0#1 ∧
    st'.2.1.2.2.1 = Arbiter4State.qtype.default ∧
    st'.2.1.2.2.2.1 = CrossbarWrSlaveState.qtype.default ∧
    match st'.2.1.2.2.2.2.1 with
    | .cons wm0' (.cons wm1' (.cons wm2' .nil)) =>
      wm0' = (wrMasterOwnReset, Arbiter1State.qtype.default, AxiAddrSliceState.qtype.default,
        AxiWSkidSliceState.qtype.default, ()) ∧
      wm1' = (wrMasterOwnReset, Arbiter1State.qtype.default, AxiAddrSliceState.qtype.default,
        AxiWSkidSliceState.qtype.default, ()) ∧
      wm2' = (wrMasterOwnReset, Arbiter1State.qtype.default, AxiAddrSliceState.qtype.default,
        AxiWSkidSliceState.qtype.default, ()) := by
  rcases st with ⟨⟨rdAddr, rdRarb, rdDec, rdMs, ⟨⟩⟩,
                  ⟨wrAddr, wrMwc, wrBarb, wrS0, wrMs, ⟨⟩⟩, ⟨⟩⟩
  cases rdMs with | cons rm0 rtl1 => cases rtl1 with | cons rm1 rtl2 =>
  cases rtl2 with | cons rm2 rtl3 => cases rtl3 with | nil =>
  cases wrMs with | cons wm0 wtl1 => cases wtl1 with | cons wm1 wtl2 =>
  cases wtl2 with | cons wm2 wtl3 => cases wtl3 with | nil =>
  rcases inp with ⟨rst, sAw, sW, sBr, sAr, sRr, mWr, mRd, ⟨⟩⟩
  change rst = 1#1 at hRst
  subst hRst
  exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs

end

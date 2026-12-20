/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreLockstepNS
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Baochip-1x `5,803`-FF `cram_axi` SoC CT Data-Independence Lockstep (100% Kraken-Free)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtSocLockstep`)

**100% Kraken-free** (`0` `Kraken.*` imports, `0` `import all`, `<= std3`, `0` `sorry`,
`0` `native_decide`, `0` `bv_decide`, `0` warnings) live-RTL 1-cycle constant-time data-independence
lockstep for the `cram_axi` SoC (`5,803` FF = `754`-FF `AxiCrossbar` + `2×248`-FF `AxiAxilAdapter`
+ `4,424`-FF `CsrSubsys` + `129`-FF wrappers):

- **Whole-SoC `AxiFabric` + `CramAxiSoc` Data-Independence (`CrossbarPubEq`, `SocPubEq`,
  `CrossbarChipInv`, `BusEnvChipPubEq`, `stepCrossbarRdFn_pubEq`, `stepCrossbarWrFn_pubEq`,
  `qCramAxiSoc_pubEq_step`):**
  Excludes secret AXI `W` data payloads and `R` read words, proving exact preservation of all
  public crossbar, adapter, CSR-subsystem, mailbox, and bus-FSM state.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AddrMap AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs DatapathIsaSpecs CoreStageSpecs
  CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs Rv32DatapathRef
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete CoreInvPreservation CoreRefinesStep Baochip1xRefinesRv32 Baochip1xChipRams18

theorem bv1_and_z_l (x : BitVec 1) : (0#1 &&& x) = 0#1 := BitVec.zero_and
theorem bv1_and_z_r (x : BitVec 1) : (x &&& 0#1) = 0#1 := BitVec.and_zero
private theorem bv1_and_o_l (x : BitVec 1) : (1#1 &&& x) = x := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_and_o_r (x : BitVec 1) : (x &&& 1#1) = x := by
  rcases bv1_cases x with rfl | rfl <;> decide
theorem bv1_or_z_l (x : BitVec 1) : (0#1 ||| x) = x := BitVec.zero_or
private theorem bv1_or_z_r (x : BitVec 1) : (x ||| 0#1) = x := BitVec.or_zero
private theorem bv1_or_o_l (x : BitVec 1) : (1#1 ||| x) = 1#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_or_o_r (x : BitVec 1) : (x ||| 1#1) = 1#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
theorem bv1_ofBool_t : BitVec.ofBool true = 1#1 := rfl
theorem bv1_ofBool_f : BitVec.ofBool false = 0#1 := rfl
private theorem bv1_eq_one_of_ne_zero {x : BitVec 1} (h : (x != 0#1) = true) : x = 1#1 := by
  rcases bv1_cases x with rfl | rfl
  · cases h
  · rfl

/-! ## 1. Whole-SoC `AxiFabric` & `CramAxiSoc` Data-Independence (`5,803` FF) -/

/-- Public partition of `AxiAddrSliceState` (`64` FF): `mValid` & `sReady` match unconditionally,
and `payload` matches whenever `mValid = 1#1` (excluding stale latched payloads when idle). -/
def AxiAddrSlicePubEq (a₁ a₂ : AxiAddrSliceState.qtype.interp) : Prop :=
  qget(a₁.mValid) = qget(a₂.mValid) ∧
  qget(a₁.sReady) = qget(a₂.sReady) ∧
  (qget(a₁.mValid) = 1#1 → qget(a₁.payload) = qget(a₂.payload))

/-- Public partition of `AxiWPayload` (`37` FF): `strb` and `last` match (excludes secret 32-bit
`data`!). -/
@[expose] def AxiWPayPubEq (p₁ p₂ : AxiWPayload.qtype.interp) : Prop :=
  qget(p₁.strb) = qget(p₂.strb) ∧ qget(p₁.last) = qget(p₂.last)

/-- Public partition of `AxiWSkidSliceState` (`77` FF): excludes secret `main.payload.data`,
`temp.payload.data`, and invalid stage payloads. -/
def AxiWSkidSlicePubEq (w₁ w₂ : AxiWSkidSliceState.qtype.interp) : Prop :=
  qget(w₁.sReady) = qget(w₂.sReady) ∧
  qget(w₁.main.valid) = qget(w₂.main.valid) ∧
  (qget(w₁.main.valid) = 1#1 → AxiWPayPubEq qget(w₁.main.payload) qget(w₂.main.payload)) ∧
  qget(w₁.temp.valid) = qget(w₂.temp.valid) ∧
  (qget(w₁.temp.valid) = 1#1 → AxiWPayPubEq qget(w₁.temp.payload) qget(w₂.temp.payload))

/-- Public partition of `CrossbarRdMasterState` (`70` FF). -/
def RdMasterPubEq (m₁ m₂ : CrossbarRdMasterState.qtype.interp) : Prop :=
  qget(m₁.tc) = qget(m₂.tc) ∧ qget(m₁.arb) = qget(m₂.arb) ∧
  AxiAddrSlicePubEq qget(m₁.ar) qget(m₂.ar)

/-- Public partition of `CrossbarWrMasterState` (`150` FF). -/
def WrMasterPubEq (m₁ m₂ : CrossbarWrMasterState.qtype.interp) : Prop :=
  qget(m₁.own) = qget(m₂.own) ∧ qget(m₁.arb) = qget(m₂.arb) ∧
  AxiAddrSlicePubEq qget(m₁.aw) qget(m₂.aw) ∧ AxiWSkidSlicePubEq qget(m₁.w) qget(m₂.w)

/-- Public partition of `CrossbarRdState` (`259` FF). -/
def CrossbarRdPubEq (rd₁ rd₂ : CrossbarRdState.qtype.interp) : Prop :=
  qget(rd₁.addr) = qget(rd₂.addr) ∧ qget(rd₁.rArb) = qget(rd₂.rArb) ∧
  qget(rd₁.decerr) = qget(rd₂.decerr) ∧
  ∀ i : Fin 3, RdMasterPubEq (qvec3Get qget(rd₁.masters) i) (qvec3Get qget(rd₂.masters) i)

/-- Public partition of `CrossbarWrState` (`495` FF). -/
def CrossbarWrPubEq (wr₁ wr₂ : CrossbarWrState.qtype.interp) : Prop :=
  qget(wr₁.addr) = qget(wr₂.addr) ∧ qget(wr₁.mWcValid) = qget(wr₂.mWcValid) ∧
  qget(wr₁.bArb) = qget(wr₂.bArb) ∧ qget(wr₁.s0) = qget(wr₂.s0) ∧
  ∀ i : Fin 3, WrMasterPubEq (qvec3Get qget(wr₁.masters) i) (qvec3Get qget(wr₂.masters) i)

/-- Public partition of `CrossbarState` (`754` FF). -/
def CrossbarPubEq (cb₁ cb₂ : CrossbarState.qtype.interp) : Prop :=
  CrossbarRdPubEq qget(cb₁.rd) qget(cb₂.rd) ∧ CrossbarWrPubEq qget(cb₁.wr) qget(cb₂.wr)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Public partition of the entire `5,803`-FF `cram_axi` SoC (`CramAxiSocState`): excludes ONLY
secret write data & stale idle address payloads inside `crossbar`; `adapter0`, `adapter1`,
`fdreCosim`, `mboxSram0`, `mboxSram1`, and all `4,424` FFs of `csrSubsys` remain bit-exact `=`. -/
structure SocPubEq (s₁ s₂ : CramAxiSocState.interp) : Prop where
  crossbarPub : CrossbarPubEq qget(s₁.crossbar) qget(s₂.crossbar)
  adapter0Eq  : qget(s₁.adapter0) = qget(s₂.adapter0)
  adapter1Eq  : qget(s₁.adapter1) = qget(s₂.adapter1)
  fdreCosimEq : qget(s₁.fdreCosim) = qget(s₂.fdreCosim)
  mboxSram0Eq : qget(s₁.mboxSram0) = qget(s₂.mboxSram0)
  mboxSram1Eq : qget(s₁.mboxSram1) = qget(s₂.mboxSram1)
  csrSubsysEq : qget(s₁.csrSubsys) = qget(s₂.csrSubsys)

theorem SocPubEq.of_eq {s₁ s₂ : CramAxiSocState.interp} (h : s₁ = s₂) : SocPubEq s₁ s₂ := by
  subst h
  exact ⟨⟨⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩,
          ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ⟨rfl, rfl, fun _ => rfl⟩,
            ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩⟩⟩,
         rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Whole-chip AXI4 valid-held & M0/M1 write-unused invariant linking `DbusAxiState` to
`CrossbarState`:
- `rdCtrlInv`/`wrCtrlInv`: while the crossbar address router holds an active `mAvalid` or
  `mRcValid` cycle (`sAready = 0#1`), `DbusAxi` is stalled holding the same valid `s2m` request,
- `wrM01Unused`: all writes target M2 (`InM2Addr`), so M0 (`p_axi`) and M1 (`CsrSubsys`) adapters
  never receive write `AW`/`W` valids (preventing secret write data from entering `adapter0/1`). -/
structure CrossbarChipInv (axi : DbusAxi.DbusAxiState.interp)
    (cb : CrossbarState.qtype.interp) : Prop where
  rdCtrlInv :
    (qget(cb.rd.addr.ctrl.mAvalid) = 1#1 ∨ qget(cb.rd.addr.ctrl.mRcValid) = 1#1) →
      qget(cb.rd.addr.ctrl.state) = 1#1 ∧ qget(cb.rd.addr.ctrl.sAready) = 0#1 ∧
      qget(axi.s2m.valid) = 1#1 ∧ qget(axi.s2m.payload.wr) = 0#1 ∧
      qget(axi.forkAddrEn) = 1#1 ∧ qget(axi.inBurst) = 0#1
  wrCtrlInv :
    (qget(cb.wr.addr.ctrl.mAvalid) = 1#1 ∨ qget(cb.wr.addr.ctrl.mRcValid) = 1#1) →
      qget(cb.wr.addr.ctrl.state) = 1#1 ∧ qget(cb.wr.addr.ctrl.sAready) = 0#1 ∧
      qget(axi.s2m.valid) = 1#1 ∧ qget(axi.s2m.payload.wr) = 1#1 ∧
      qget(axi.forkAddrEn) = 1#1 ∧ qget(axi.inBurst) = 0#1
  wrM01Unused :
    (qget(cb.wr.addr.ctrl.mAvalid) = 1#1 → qget(cb.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
    (qget(cb.wr.mWcValid) = 1#1 →
      qget(cb.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(cb.wr.addr.ctrl.mDecerr) = 0#1) ∧
    (qget(cb.wr.s0.wSelectValid) = 1#1 → qget(cb.wr.s0.wSelect) = AxiAperture.m2.toQ) ∧
    (∀ i : Fin 3, i.val < 2 →
      qget((qvec3Get qget(cb.wr.masters) i) .aw.mValid) = 0#1 ∧
      qget((qvec3Get qget(cb.wr.masters) i) .w.main.valid) = 0#1 ∧
      qget((qvec3Get qget(cb.wr.masters) i) .w.temp.valid) = 0#1)

theorem CrossbarChipInv.of_fabricIdle (axi : DbusAxi.DbusAxiState.interp)
    {soc : CramAxiSocState.interp} (hIdle : CramAxiSocFabricIdle soc) :
    CrossbarChipInv axi qget(soc.crossbar) := by
  rcases soc with ⟨⟨rd, wr, ⟨⟩⟩, ad0, ad1, fd, m0, m1, csr, ⟨⟩⟩
  rcases hIdle with ⟨hRd, hWr, _, _⟩
  change CrossbarChipInv axi (rd, wr, ())
  refine ⟨fun h => ?_, fun h => ?_, ⟨fun hA => ?_, fun hW => ?_, fun hS => ?_, fun i _ => ?_⟩⟩
  · rcases h with hA | hR
    · exact absurd (hA.symm.trans hRd.2.2.1) (by decide)
    · exact absurd (hR.symm.trans hRd.2.2.2.2.1) (by decide)
  · rcases h with hA | hR
    · exact absurd (hA.symm.trans hWr.2.2.1) (by decide)
    · exact absurd (hR.symm.trans hWr.2.2.2.2.1) (by decide)
  · exact absurd (hA.symm.trans hWr.2.2.1) (by decide)
  · exact absurd (hW.symm.trans hWr.2.2.2.2.2.2.1) (by decide)
  · exact absurd (hS.symm.trans hWr.2.2.2.2.2.2.2.2.2.2.1) (by decide)
  · have hm := hWr.2.2.2.2.2.2.2.2.2.2.2.2 i
    have hGet : qvec3Get qget(wr.masters) i = qvecGet qget(wr.masters) i := by
      rcases i with ⟨k, hk⟩
      match qget(wr.masters) with
      | .cons _ (.cons _ (.cons _ .nil)) =>
        match k, hk with | 0, _ | 1, _ | 2, _ => rfl
    change qget((qvec3Get qget(wr.masters) i) .aw.mValid) = 0#1 ∧
           qget((qvec3Get qget(wr.masters) i) .w.main.valid) = 0#1 ∧
           qget((qvec3Get qget(wr.masters) i) .w.temp.valid) = 0#1
    rw [hGet]; exact ⟨hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩

/-- Whole-chip public agreement on `Bao1xBusEnvState`: strengthens `BusEnvPubEq` with exact
agreement on `rRem`, `rId`, `bId` (making `env₁.m2WrIn = env₂.m2WrIn` exact `=` and `env₁.m2RdIn`
identical on every non-`rdata` wire even when `rValid = 0#1`). -/
@[expose] def BusEnvChipPubEq (env₁ env₂ : Bao1xBusEnvState) : Prop :=
  BusEnvPubEq env₁ env₂ ∧ env₁.rRem = env₂.rRem ∧ env₁.rId = env₂.rId ∧ env₁.bId = env₂.bId

theorem busEnvChipPubEq_step {env₁ env₂ : Bao1xBusEnvState} {c₁ c₂ : Bao1xBusCmd}
    (hEnv : BusEnvChipPubEq env₁ env₂)
    (hIbV : c₁.ibusCmdValid = c₂.ibusCmdValid) (hIbA : c₁.ibusCmdAddr = c₂.ibusCmdAddr)
    (hAwV : c₁.awValid = c₂.awValid)
    (hAwP : c₁.awValid = 1#1 → c₁.awAddr = c₂.awAddr ∧ c₁.awId = c₂.awId)
    (hWV : c₁.wValid = c₂.wValid) (hBr : c₁.bReady = c₂.bReady)
    (hArV : c₁.arValid = c₂.arValid)
    (hArP : c₁.arValid = 1#1 → c₁.arAddr = c₂.arAddr ∧ c₁.arLen = c₂.arLen ∧ c₁.arId = c₂.arId)
    (hRr : c₁.rReady = c₂.rReady) :
    BusEnvChipPubEq (env₁.step c₁) (env₂.step c₂) := by
  have hBase := busEnvStep_pubEq hEnv.1 ⟨hIbV, fun _ => hIbA⟩ ⟨hAwV, hAwP⟩ hWV hBr ⟨hArV, hArP⟩ hRr
  rcases hEnv with ⟨⟨_, _, _, hAwPnd, hAwPndEq, hRV, _, hBV, _⟩, hRRem, hRId, hBId⟩
  refine ⟨hBase, ?_, ?_, ?_⟩
  · unfold Bao1xBusEnvState.step; dsimp only; rw [← hRV, ← hRr, ← hRRem, ← hArV]
    by_cases hr1 : (env₁.rValid == 1#1) = true <;> simp only [hr1, Bool.false_eq_true, ↓reduceIte]
    · by_cases hrr0 : (c₁.rReady == 0#1) = true <;> simp only [hrr0, Bool.false_eq_true, ↓reduceIte]
      by_cases hrm : (env₁.rRem != 0#8) = true <;> simp only [hrm, Bool.false_eq_true, ↓reduceIte]
      by_cases har : (c₁.arValid == 1#1) = true <;> simp only [har, Bool.false_eq_true, ↓reduceIte]
      exact (hArP (beq_iff_eq.mp har)).2.1
    · by_cases har : (c₁.arValid == 1#1) = true <;> simp only [har, Bool.false_eq_true, ↓reduceIte]
      exact (hArP (beq_iff_eq.mp har)).2.1
  · unfold Bao1xBusEnvState.step; dsimp only; rw [← hRV, ← hRr, ← hRRem, ← hRId, ← hArV]
    by_cases hr1 : (env₁.rValid == 1#1) = true <;> simp only [hr1, Bool.false_eq_true, ↓reduceIte]
    · by_cases hrr0 : (c₁.rReady == 0#1) = true <;> simp only [hrr0, Bool.false_eq_true, ↓reduceIte]
      by_cases hrm : (env₁.rRem != 0#8) = true <;> simp only [hrm, Bool.false_eq_true, ↓reduceIte]
      by_cases har : (c₁.arValid == 1#1) = true <;> simp only [har, Bool.false_eq_true, ↓reduceIte]
      exact (hArP (beq_iff_eq.mp har)).2.2
    · by_cases har : (c₁.arValid == 1#1) = true <;> simp only [har, Bool.false_eq_true, ↓reduceIte]
      exact (hArP (beq_iff_eq.mp har)).2.2
  · unfold Bao1xBusEnvState.step; dsimp only; rw [← hWV, ← hAwV, ← hAwPnd, ← hBId]
    by_cases hwf : ((c₁.wValid == 1#1) && ((c₁.awValid == 1#1) || env₁.awPending)) = true
    · simp only [hwf, ↓reduceIte]
      cases hAp : env₁.awPending
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [hAp, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hwf; exact (hAwP hwf.2).2
      · simp only [↓reduceIte]; exact (hAwPndEq hAp).2
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte]

/-- Live `DbusAxi.dbusAxiNext` holds `s2m`, `forkAddrEn = 1#1`, and `inBurst = 0#1` unconditionally
whenever `rst = 0#1`, `s2m.valid = 1#1`, `forkAddrEn = 1#1`, `inBurst = 0#1`, and the matching
address channel (`arReady` for reads, `awReady` for writes) is `0#1`. -/
theorem dbusAxiNext_holds_s2m_of_not_ready
    (st : DbusAxi.DbusAxiState.interp) (inp : DbusAxi.DbusAxiIn.interp)
    (hS2mV : qget(st.s2m.valid) = 1#1) (hForkA : qget(st.forkAddrEn) = 1#1)
    (hInB : qget(st.inBurst) = 0#1)
    (hNotRdy : (qget(st.s2m.payload.wr) = 0#1 ∧ qget(inp.arReady) = 0#1) ∨
               (qget(st.s2m.payload.wr) = 1#1 ∧ qget(inp.awReady) = 0#1)) :
    let _st' := DbusAxi.dbusAxiNext.eval (0#1, (st, inp))
    qget(_st'.s2m.valid) = 1#1 ∧ qget(_st'.s2m.payload.wr) = qget(st.s2m.payload.wr) ∧
    qget(_st'.forkAddrEn) = 1#1 ∧ qget(_st'.inBurst) = 0#1 := by
  rcases st with ⟨m2s, ⟨s2mV, ⟨wr, addr, data, mask, sz, last, ⟨⟩⟩, ⟨⟩⟩,
                  pend, inB, fA, fD, rsp, ⟨⟩⟩
  rcases inp with ⟨cmdV, cmdP, awR, wR, bV, arR, rV, rResp, rData, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hS2mV hForkA hInB hNotRdy
  subst hS2mV; subst hForkA; subst hInB
  rcases hNotRdy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · dsimp only [DbusAxi.dbusAxiNext, QCombModule.eval, mkCombE, DbusAxi.dbusAxiNextBody,
      DbusAxi.haltWhen, DbusAxi.stepFork2, DbusAxi.stepM2sPipe, DbusAxi.stepS2mPipe, qStepUpDown,
      DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype, DbusAxi.DbusAxiIn,
      DbusAxi.DbusAxiInRec.qtype, DbusAxi.DbusCmdStage, DbusAxi.DbusCmdStageRec.qtype,
      DbusAxi.DbusCmdPayload, DbusAxi.DbusCmdPayloadRec.qtype, DbusAxi.DbusRsp,
      DbusAxi.DbusRspRec.qtype, DbusAxi.Fork2StepOut, DbusAxi.Fork2StepOutRec.qtype,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
      QExpr.interp, QUnop.interp, QBinop.interp, QExpr.btrue, QExpr.bfalse,
      QType.default, QType.defaultStruct, AxiResp.toQ]
    simp only [bv1_and_z_l, bv1_and_z_r, bv1_and_o_l, bv1_or_z_l, bv1_or_o_l, bv1_or_o_r,
      show ((0#1 : BitVec 1) == 0#1) = true by decide,
      show ((1#1 : BitVec 1) == 0#1) = false by decide,
      show ((0#1 : BitVec 1) != 0#1) = false by decide,
      show ((1#1 : BitVec 1) != 0#1) = true by decide,
      bv1_ofBool_t, bv1_ofBool_f, Bool.false_eq_true, ↓reduceIte]
    trivial

/-- `dbusAxiFullOut` validity implies `s2m.valid = 1#1`, `forkAddrEn = 1#1`, `inBurst = 0#1`,
and matching `s2m.payload.wr`; and when `s2m.valid = 1#1`, `DbusAxiPubEq` implies full exact
equality on `axiAr` and `axiAw`! -/
private theorem dbusAxiFullOut_chan_eq
    (m1 m2 : DbusAxi.DbusCmdStage.interp) (sv swr : BitVec 1) (sad sda1 sda2 : BitVec 32)
    (smk : BitVec 4) (ssz : BitVec 3) (sls : BitVec 1) (pw : BitVec 3) (ib fa fd : BitVec 1)
    (rsp1 rsp2 : DbusAxi.DbusRsp.interp) :
    let _o1 := DbusAxi.dbusAxiFullOut.eval
      (m1, (sv, (swr, sad, sda1, smk, ssz, sls, ()), ()), pw, ib, fa, fd, rsp1, ())
    let _o2 := DbusAxi.dbusAxiFullOut.eval
      (m2, (sv, (swr, sad, sda2, smk, ssz, sls, ()), ()), pw, ib, fa, fd, rsp2, ())
    (qget(_o1.axiAr.valid) = 1#1 → sv = 1#1 ∧ swr = 0#1 ∧ fa = 1#1 ∧ ib = 0#1) ∧
    (qget(_o1.axiAw.valid) = 1#1 → sv = 1#1 ∧ swr = 1#1 ∧ fa = 1#1 ∧ ib = 0#1) ∧
    qget(_o1.axiAr) = qget(_o2.axiAr) ∧ qget(_o1.axiAw) = qget(_o2.axiAw) := by
  dsimp only
  generalize ho1 : DbusAxi.dbusAxiFullOut.eval
    (m1, (sv, (swr, sad, sda1, smk, ssz, sls, ()), ()), pw, ib, fa, fd, rsp1, ()) = o1
  generalize ho2 : DbusAxi.dbusAxiFullOut.eval
    (m2, (sv, (swr, sad, sda2, smk, ssz, sls, ()), ()), pw, ib, fa, fd, rsp2, ()) = o2
  dsimp only [DbusAxi.dbusAxiFullOut, QCombModule.eval, mkCombE, DbusAxi.dbusAxiFullOutBody,
    DbusAxi.haltWhen, DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
    DbusAxi.DbusAxiOut, DbusAxi.DbusAxiOutRec.qtype, DbusAxi.DbusCmdStage,
    DbusAxi.DbusCmdStageRec.qtype, DbusAxi.DbusCmdPayload, DbusAxi.DbusCmdPayloadRec.qtype,
    DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype, AxiSlaveAddrChan.qtype, AxiWChan.qtype,
    AxiWPayload.qtype, AxiBurst.toQ, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct] at ho1 ho2
  refine ⟨fun hAr => ?_, fun hAw => ?_, by rw [← ho1, ← ho2]; rfl, by rw [← ho1, ← ho2]; rfl⟩
  · rw [← ho1] at hAr; dsimp only [QPath.get, QType.structGetAt] at hAr
    rcases bv1_cases sv with rfl | rfl
    · simp only [bv1_and_z_l] at hAr; exact absurd hAr (by decide)
    rcases bv1_cases swr with rfl | rfl
    · rcases bv1_cases fa with rfl | rfl
      · simp only [bv1_and_z_l, bv1_and_z_r] at hAr; exact absurd hAr (by decide)
      rcases bv1_cases ib with rfl | rfl
      · exact ⟨rfl, rfl, rfl, rfl⟩
      simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f,
        bv1_and_z_l, bv1_and_z_r] at hAr; exact absurd hAr (by decide)
    simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f,
      bv1_and_z_r] at hAr; exact absurd hAr (by decide)
  · rw [← ho1] at hAw; dsimp only [QPath.get, QType.structGetAt] at hAw
    rcases bv1_cases sv with rfl | rfl
    · simp only [bv1_and_z_l] at hAw; exact absurd hAw (by decide)
    rcases bv1_cases swr with rfl | rfl
    · simp only [bv1_and_z_r] at hAw; exact absurd hAw (by decide)
    rcases bv1_cases fa with rfl | rfl
    · simp only [bv1_and_z_l, bv1_and_z_r] at hAw; exact absurd hAw (by decide)
    rcases bv1_cases ib with rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f,
      bv1_and_z_l, bv1_and_z_r] at hAw; exact absurd hAw (by decide)

theorem dbusAxiFullOut_chan_props {a₁ a₂ : DbusAxi.DbusAxiState.interp}
    (hPub : DbusAxiPubEq a₁ a₂) :
    let _o₁ := DbusAxi.dbusAxiFullOut.eval a₁
    let _o₂ := DbusAxi.dbusAxiFullOut.eval a₂
    (qget(_o₁.axiAr.valid) = 1#1 →
      qget(a₁.s2m.valid) = 1#1 ∧ qget(a₁.s2m.payload.wr) = 0#1 ∧
      qget(a₁.forkAddrEn) = 1#1 ∧ qget(a₁.inBurst) = 0#1) ∧
    (qget(_o₁.axiAw.valid) = 1#1 →
      qget(a₁.s2m.valid) = 1#1 ∧ qget(a₁.s2m.payload.wr) = 1#1 ∧
      qget(a₁.forkAddrEn) = 1#1 ∧ qget(a₁.inBurst) = 0#1) ∧
    (qget(a₁.s2m.valid) = 1#1 →
      qget(_o₁.axiAr) = qget(_o₂.axiAr) ∧ qget(_o₁.axiAw) = qget(_o₂.axiAw))
    := by
  rcases a₁ with ⟨m1, ⟨sv1, ⟨swr1, sad1, sda1, smk1, ssz1, sls1, ⟨⟩⟩, ⟨⟩⟩,
                  pw1, ib1, fa1, fd1, rsp1, ⟨⟩⟩
  rcases a₂ with ⟨m2, ⟨sv2, ⟨swr2, sad2, sda2, smk2, ssz2, sls2, ⟨⟩⟩, ⟨⟩⟩,
                  pw2, ib2, fa2, fd2, rsp2, ⟨⟩⟩
  rcases hPub with ⟨_, _, hSv, hSp, hPw, hIb, hFa, hFd, _, _⟩
  dsimp only [DbusAxi.DbusAxiStateRec.ofQ, DbusAxi.DbusCmdStageRec.ofQ,
    DbusAxi.DbusCmdPayloadRec.ofQ, DbusCmdPayloadPubEq, QPath.get, QType.structGetAt] at *
  subst hSv hPw hIb hFa hFd
  have h1 := dbusAxiFullOut_chan_eq m1 m2 sv1 swr1 sad1 sda1 sda2 smk1 ssz1 sls1 pw1 ib1 fa1 fd1
    rsp1 rsp2
  refine ⟨h1.1, h1.2.1, fun hSv1 => ?_⟩
  subst hSv1; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hSp rfl
  exact (dbusAxiFullOut_chan_eq m1 m2 1#1 swr1 sad1 sda1 sda2 smk1 ssz1 sls1 pw1 ib1 fa1 fd1
    rsp1 rsp2).2.2

/-- `addrRouterEval` data-independence: when `sAvalid = 0#1`, `sAid` and `top4` are masked out. -/
private theorem addrRouterEval_pubEq (rst sAid₁ sAid₂ : BitVec 1) (top4₁ top4₂ : BitVec 4)
    (sAvalid mAready extraHold mRcReady sCplId sCplValid : BitVec 1)
    (st : CrossbarAddrRouterState.qtype.interp)
    (hVal : sAvalid = 1#1 → sAid₁ = sAid₂ ∧ top4₁ = top4₂) :
    addrRouterEval rst sAid₁ top4₁ sAvalid mAready extraHold mRcReady sCplId sCplValid st =
    addrRouterEval rst sAid₂ top4₂ sAvalid mAready extraHold mRcReady sCplId sCplValid st := by
  rcases bv1_cases sAvalid with rfl | rfl
  · rcases st with ⟨⟨stR, sAr, mAv, mSel, mDec, mRc, ⟨⟩⟩, ⟨tc, thr, ⟨⟩⟩, ⟨⟩⟩
    dsimp only [addrRouterEval, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
      CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
      AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [bv1_and_z_l, bv1_and_z_r, bv1_or_z_r,
      show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨hI, hT⟩ := hVal rfl; subst hI; subst hT; rfl

private theorem and_drop4 {A B C D E : Prop} (h : A ∧ B ∧ C ∧ D ∧ E) : E := h.2.2.2.2

private theorem lift_ctrl_inv {ca cb : CrossbarAddrCtrl.qtype.interp}
    {rdy sA : BitVec 1} {P : Prop} (h : ca = cb) (hr : rdy = sA)
    (hb : (qget(cb.mAvalid) = 1#1 ∨ qget(cb.mRcValid) = 1#1) →
      qget(cb.state) = 1#1 ∧ qget(cb.sAready) = 0#1 ∧ sA = 0#1 ∧ P) :
    (qget(ca.mAvalid) = 1#1 ∨ qget(ca.mRcValid) = 1#1) →
      qget(ca.state) = 1#1 ∧ qget(ca.sAready) = 0#1 ∧ rdy = 0#1 ∧ P := by
  subst h hr; exact hb

private theorem lift_wr_m2 {a b : CrossbarWrState.qtype.interp} (h : a = b)
    (hb : (qget(b.addr.ctrl.mAvalid) = 1#1 → qget(b.addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
      (qget(b.mWcValid) = 1#1 →
        qget(b.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(b.addr.ctrl.mDecerr) = 0#1) ∧
      (qget(b.s0.wSelectValid) = 1#1 → qget(b.s0.wSelect) = AxiAperture.m2.toQ) ∧
      (∀ i : Fin 3, i.val < 2 →
        qget((qvec3Get qget(b.masters) i) .aw.mValid) = 0#1 ∧
        qget((qvec3Get qget(b.masters) i) .w.main.valid) = 0#1 ∧
        qget((qvec3Get qget(b.masters) i) .w.temp.valid) = 0#1)) :
    (qget(a.addr.ctrl.mAvalid) = 1#1 → qget(a.addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
    (qget(a.mWcValid) = 1#1 →
      qget(a.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(a.addr.ctrl.mDecerr) = 0#1) ∧
    (qget(a.s0.wSelectValid) = 1#1 → qget(a.s0.wSelect) = AxiAperture.m2.toQ) ∧
    (∀ i : Fin 3, i.val < 2 →
      qget((qvec3Get qget(a.masters) i) .aw.mValid) = 0#1 ∧
      qget((qvec3Get qget(a.masters) i) .w.main.valid) = 0#1 ∧
      qget((qvec3Get qget(a.masters) i) .w.temp.valid) = 0#1) := by
  subst h; exact hb

private theorem qeexpr_letE_congr {α β : QType} {nm : String}
    {e₁ e₂ : QExpr QType.interp QType.interpFn α}
    {k₁ k₂ : α.interp → QEExpr QType.interp QType.interpFn β}
    (he : e₁.interp = e₂.interp) (hk : ∀ x, (k₁ x).interp = (k₂ x).interp) :
    (QEExpr.letE nm e₁ k₁).interp = (QEExpr.letE nm e₂ k₂).interp := by
  dsimp only [QEExpr.interp]; rw [he]; exact hk _

private theorem qeexpr_letE_val {α β : QType} {nm : String}
    {e₁ e₂ : QExpr QType.interp QType.interpFn α}
    {k₁ k₂ : α.interp → QEExpr QType.interp QType.interpFn β}
    (v : α.interp) (h1 : e₁.interp = v) (h2 : e₂.interp = v)
    (hk : (k₁ v).interp = (k₂ v).interp) :
    (QEExpr.letE nm e₁ k₁).interp = (QEExpr.letE nm e₂ k₂).interp := by
  dsimp only [QEExpr.interp]; rw [h1, h2]; exact hk

private theorem qeexpr_letE_same {α β : QType} {nm : String}
    {e₁ e₂ : QExpr QType.interp QType.interpFn α}
    {k₁ k₂ : α.interp → QEExpr QType.interp QType.interpFn β}
    (hk : ∀ x y, x = e₁.interp → y = e₂.interp → (k₁ x).interp = (k₂ y).interp) :
    (QEExpr.letE nm e₁ k₁).interp = (QEExpr.letE nm e₂ k₂).interp :=
  hk e₁.interp e₂.interp rfl rfl

private theorem qeexpr_letE_elim {α β : QType} {nm : String} {P : β.interp → Prop}
    {e : QExpr QType.interp QType.interpFn α}
    {k : α.interp → QEExpr QType.interp QType.interpFn β}
    (h : ∀ x, x = e.interp → P (k x).interp) : P (QEExpr.letE nm e k).interp :=
  h e.interp rfl

private theorem qeexpr_bind_elim {α β : QType} {nm : String} {P : β.interp → Prop}
    {e : QEExpr QType.interp QType.interpFn α}
    {k : α.interp → QEExpr QType.interp QType.interpFn β}
    (h : ∀ x, x = e.interp → P (k x).interp) : P (QEExpr.bind nm e k).interp :=
  h e.interp rfl

private def addrCtrlStep (stR sAr mAv : BitVec 1) (mSel : BitVec 2)
    (mDec mRc sAv mAr exH mRr hit canAcc : BitVec 1) (sel : BitVec 2) :
    CrossbarAddrCtrl.qtype.interp × BitVec 1 :=
  let idleReq := BitVec.ofBool (stR == 0#1) &&& (sAv &&& BitVec.ofBool (sAr == 0#1))
  let idleHit := idleReq &&& hit
  let idleMiss := idleReq &&& BitVec.ofBool (hit == 0#1)
  let tStart := idleHit &&& canAcc
  let startTxn := idleMiss ||| tStart
  let mAvalHold := mAv &&& BitVec.ofBool (mAr == 0#1)
  let mRcHold := mRc &&& BitVec.ofBool (mRr == 0#1)
  let allDone := BitVec.ofBool (mAvalHold == 0#1) &&&
    (BitVec.ofBool (exH == 0#1) &&& BitVec.ofBool (mRcHold == 0#1))
  ((if (stR != 0#1) = true then BitVec.ofBool (allDone == 0#1) else startTxn,
    stR &&& allDone,
    if (idleMiss != 0#1) = true then 0#1 else if (tStart != 0#1) = true then 1#1 else mAvalHold,
    if (idleHit != 0#1) = true then sel else mSel,
    if (idleMiss != 0#1) = true then 1#1 else if (tStart != 0#1) = true then 0#1 else mDec,
    if (idleMiss != 0#1) = true then 1#1 else if (tStart != 0#1) = true then 0#1 else mRcHold, ()),
   startTxn)

private theorem addrRouterEval_ctrl_eq (sAid : BitVec 1) (top4 : BitVec 4)
    (sAvalid mAready extraHold mRcReady sCplId sCplValid : BitVec 1)
    (st : CrossbarAddrRouterState.qtype.interp) :
    ∃ canAcc : BitVec 1,
      let d := (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
        (.var top4)).interp
      let r := addrRouterEval 0#1 sAid top4 sAvalid mAready extraHold mRcReady sCplId sCplValid st
      (qget(r.1 .ctrl), r.2) =
        addrCtrlStep qget(st.ctrl.state) qget(st.ctrl.sAready) qget(st.ctrl.mAvalid)
          qget(st.ctrl.mSelect) qget(st.ctrl.mDecerr) qget(st.ctrl.mRcValid)
          sAvalid mAready extraHold mRcReady d.1 canAcc d.2 := by
  let P : (CrossbarAddrRouterState.qtype.interp × BitVec 1) → Prop := fun r =>
    ∃ canAcc : BitVec 1,
      let d := (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
        (.var top4)).interp
      (qget(r.1 .ctrl), r.2) =
        addrCtrlStep qget(st.ctrl.state) qget(st.ctrl.sAready) qget(st.ctrl.mAvalid)
          qget(st.ctrl.mSelect) qget(st.ctrl.mDecerr) qget(st.ctrl.mRcValid)
          sAvalid mAready extraHold mRcReady d.1 canAcc d.2
  change P (addrRouterEval 0#1 sAid top4 sAvalid mAready extraHold mRcReady sCplId sCplValid st)
  unfold addrRouterEval stepCrossbarAddrRouter
  apply qeexpr_letE_elim; intro s hs
  apply qeexpr_letE_elim; intro ctrl hctrl
  apply qeexpr_letE_elim; intro trk _; apply qeexpr_letE_elim; intro t0 _
  apply qeexpr_letE_elim; intro t1 _; apply qeexpr_letE_elim; intro sCplV _
  apply qeexpr_letE_elim; intro sCplI _; apply qeexpr_letE_elim; intro stateReg hstR
  apply qeexpr_letE_elim; intro dec hdec
  apply qeexpr_letE_elim; intro hit hhit
  apply qeexpr_letE_elim; intro selComb hsel
  apply qeexpr_letE_elim; intro idleReq hIdleReq
  apply qeexpr_letE_elim; intro idleHit hIdleHit
  apply qeexpr_letE_elim; intro idleMiss hIdleMiss
  apply qeexpr_letE_elim; intro act0 _; apply qeexpr_letE_elim; intro act1 _
  apply qeexpr_letE_elim; intro m0 _; apply qeexpr_letE_elim; intro m1 _
  apply qeexpr_letE_elim; intro anyM _; apply qeexpr_letE_elim; intro canAcc _
  apply qeexpr_letE_elim; intro tStart htStart
  apply qeexpr_letE_elim; intro startTxn hStartTxn
  apply qeexpr_letE_elim; intro inc0 _; apply qeexpr_letE_elim; intro inc1 _
  apply qeexpr_bind_elim; intro t0N _; apply qeexpr_bind_elim; intro t1N _
  apply qeexpr_bind_elim; intro thr2 _; apply qeexpr_bind_elim; intro trkN _
  apply qeexpr_letE_elim; intro mAvalHold hmAvH
  apply qeexpr_letE_elim; intro mRcHold hmRcH
  apply qeexpr_letE_elim; intro allDone hAllDone
  apply qeexpr_bind_elim; intro ctrlNext hCtrlN
  apply qeexpr_bind_elim; intro routerNext hRouterN
  refine ⟨canAcc, ?_⟩
  dsimp only [P, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
    QType.structGetAt] at *
  have hRnC : routerNext.1 = ctrlNext := by rw [hRouterN]; rfl
  refine Prod.ext (hRnC.trans ?_) ?_
  · rw [hCtrlN]
    dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QExpr.btrue, QExpr.bfalse,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, CrossbarAddrCtrl.qtype, addrCtrlStep]
    rw [hStartTxn, htStart, hIdleMiss, hIdleHit, hIdleReq, hAllDone, hmAvH, hmRcH, hstR, hhit, hsel,
      hdec, hctrl, hs]; rfl
  · dsimp only [addrCtrlStep]
    rw [hStartTxn, htStart, hIdleMiss, hIdleHit, hIdleReq, hstR, hhit, hdec, hctrl, hs]; rfl

/-- Generic address-router control invariant preservation (`rst = 0#1`): whenever `mAvalid' = 1#1`
or `mRcValid' = 1#1`, the router has `state' = 1#1`, `sAready' = 0#1`, and the current cycle
satisfied `ctrl.sAready = 0#1 ∧ P`. -/
private theorem addrRouterEval_ctrlInv {P : Prop}
    (sAid : BitVec 1) (top4 : BitVec 4)
    (sAvalid mAready extraHold mRcReady sCplId sCplValid : BitVec 1)
    (st : CrossbarAddrRouterState.qtype.interp)
    (hCur : (qget(st.ctrl.mAvalid) = 1#1 ∨ qget(st.ctrl.mRcValid) = 1#1) →
      qget(st.ctrl.state) = 1#1 ∧ qget(st.ctrl.sAready) = 0#1 ∧ P)
    (hNew : sAvalid = 1#1 → P) :
    let res := addrRouterEval 0#1 sAid top4 sAvalid mAready extraHold mRcReady sCplId sCplValid st
    (qget(res.1 .ctrl.mAvalid) = 1#1 ∨ qget(res.1 .ctrl.mRcValid) = 1#1) →
      qget(res.1 .ctrl.state) = 1#1 ∧ qget(res.1 .ctrl.sAready) = 0#1 ∧
      qget(st.ctrl.sAready) = 0#1 ∧ P := by
  dsimp only
  obtain ⟨canAcc, hEq⟩ :=
    addrRouterEval_ctrl_eq sAid top4 sAvalid mAready extraHold mRcReady sCplId sCplValid st
  generalize hr :
    addrRouterEval 0#1 sAid top4 sAvalid mAready extraHold mRcReady sCplId sCplValid st = res
    at hEq ⊢
  rcases res with ⟨⟨c, trk', ⟨⟩⟩, sOut⟩
  rcases st with ⟨⟨stR, sAr, mAv, mSel, mDec, mRc, ⟨⟩⟩, trk, ⟨⟩⟩
  have hC : c = (addrCtrlStep stR sAr mAv mSel mDec mRc sAvalid mAready extraHold mRcReady
      (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn) (.var top4)).interp.1
      canAcc
      (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn) (.var top4)).interp.2
      ).1 := congrArg Prod.fst hEq
  subst hC; intro hOut
  dsimp only [addrCtrlStep, QPath.get, QType.structGetAt] at hCur hOut ⊢
  generalize (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
    (.var top4)).interp.1 = hit at hOut ⊢
  rcases bv1_cases stR with rfl | rfl
  · have hMAv0 : mAv = 0#1 := by
      rcases bv1_cases mAv with rfl | rfl; rfl; exact absurd (hCur (Or.inl rfl)).1 (by decide)
    have hMRc0 : mRc = 0#1 := by
      rcases bv1_cases mRc with rfl | rfl; rfl; exact absurd (hCur (Or.inr rfl)).1 (by decide)
    subst hMAv0 hMRc0
    rcases bv1_cases sAvalid with rfl | rfl
    · simp only [bv1_and_z_l, bv1_and_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hOut
      rcases hOut with h | h <;> cases h
    · rcases bv1_cases sAr with rfl | rfl
      · rcases bv1_cases hit with rfl | rfl <;> rcases bv1_cases canAcc with rfl | rfl
        all_goals first
          | exact ⟨rfl, bv1_and_z_l _, rfl, hNew rfl⟩
          | (simp only [bv1_and_z_l, bv1_and_z_r,
               show ((0#1 : BitVec 1) == 0#1) = true by decide,
               show ((1#1 : BitVec 1) == 0#1) = false by decide,
               show ((0#1 : BitVec 1) != 0#1) = false by decide,
               bv1_ofBool_t, bv1_ofBool_f, Bool.false_eq_true, ↓reduceIte] at hOut
             rcases hOut with h | h <;> cases h)
      · simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f,
          bv1_and_z_r, bv1_and_z_l, show ((0#1 : BitVec 1) != 0#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte] at hOut
        rcases hOut with h | h <;> cases h
  · simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f, bv1_and_z_l,
      show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hOut
    rcases hOut with h1 | h2
    · rcases bv1_cases mAv with rfl | rfl
      · rw [bv1_and_z_l] at h1; cases h1
      · have hc := hCur (Or.inl rfl)
        rcases bv1_cases mAready with rfl | rfl
        · exact ⟨by simp, by simp, hc.2.1, hc.2.2⟩
        · simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f,
            bv1_and_z_r] at h1; cases h1
    · rcases bv1_cases mRc with rfl | rfl
      · rw [bv1_and_z_l] at h2; cases h2
      · have hc := hCur (Or.inr rfl)
        rcases bv1_cases mRcReady with rfl | rfl
        · exact ⟨by simp, by simp, hc.2.1, hc.2.2⟩
        · simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f,
            bv1_and_z_r] at h2; cases h2

/-- Write-channel M2 aperture preservation on `addrRouterEval` (`rst = 0#1`): whenever every valid
write address targets M2 (`decodeCrossbarAperture = (1#1, m2)`), `mAvalid' = 1 → mSelect' = m2`,
`startTxn = 1 → mSelect' = m2 ∧ mDecerr' = 0`, and held `mWcValid` preserves `mSelect' = m2 ∧
mDecerr' = 0`. -/
private theorem addrRouterEval_wrM2
    (sAid : BitVec 1) (top4 : BitVec 4)
    (sAvalid mAready extraHold mRcReady sCplId sCplValid : BitVec 1)
    (st : CrossbarAddrRouterState.qtype.interp)
    (hM2 : sAvalid = 1#1 →
      (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn) (.var top4)).interp =
        (1#1, AxiAperture.m2.toQ))
    (hMAv : qget(st.ctrl.mAvalid) = 1#1 → qget(st.ctrl.mSelect) = AxiAperture.m2.toQ) :
    let res := addrRouterEval 0#1 sAid top4 sAvalid mAready extraHold mRcReady sCplId sCplValid st
    (qget(res.1 .ctrl.mAvalid) = 1#1 → qget(res.1 .ctrl.mSelect) = AxiAperture.m2.toQ) ∧
    (res.2 = 1#1 →
      qget(res.1 .ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(res.1 .ctrl.mDecerr) = 0#1) ∧
    (qget(st.ctrl.mSelect) = AxiAperture.m2.toQ → qget(st.ctrl.mDecerr) = 0#1 →
      qget(res.1 .ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(res.1 .ctrl.mDecerr) = 0#1) := by
  obtain ⟨canAcc, hEq⟩ :=
    addrRouterEval_ctrl_eq sAid top4 sAvalid mAready extraHold mRcReady sCplId sCplValid st
  generalize hr :
    addrRouterEval 0#1 sAid top4 sAvalid mAready extraHold mRcReady sCplId sCplValid st = res
    at hEq ⊢
  rcases res with ⟨⟨c, trk', ⟨⟩⟩, sOut⟩
  rcases st with ⟨⟨stR, sAr, mAv, mSel, mDec, mRc, ⟨⟩⟩, trk, ⟨⟩⟩
  have hC : c = (addrCtrlStep stR sAr mAv mSel mDec mRc sAvalid mAready extraHold mRcReady
      (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn) (.var top4)).interp.1
      canAcc
      (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn) (.var top4)).interp.2
      ).1 := congrArg Prod.fst hEq
  have hS : sOut = (addrCtrlStep stR sAr mAv mSel mDec mRc sAvalid mAready extraHold mRcReady
      (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn) (.var top4)).interp.1
      canAcc
      (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn) (.var top4)).interp.2
      ).2 := congrArg Prod.snd hEq
  subst hC hS
  dsimp only [addrCtrlStep, QPath.get, QType.structGetAt] at hMAv ⊢
  rcases bv1_cases sAvalid with rfl | rfl
  · simp only [bv1_and_z_l, bv1_and_z_r, bv1_or_z_r,
      show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => ?_, fun h => (by cases h), fun hS hD => ⟨hS, hD⟩⟩
    rcases bv1_cases mAv with rfl | rfl
    · rw [bv1_and_z_l] at h; cases h
    · exact hMAv rfl
  · rw [hM2 rfl]
    generalize (BitVec.ofBool (stR == 0#1) &&& (1#1 &&& BitVec.ofBool (sAr == 0#1))) = idleReq
    rcases bv1_cases idleReq with rfl | rfl
    · simp only [bv1_and_z_l, bv1_or_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => ?_, fun h => (by cases h), fun hS hD => ⟨hS, hD⟩⟩
      rcases bv1_cases mAv with rfl | rfl
      · rw [bv1_and_z_l] at h; cases h
      · exact hMAv rfl
    · rcases bv1_cases canAcc with rfl | rfl
      · exact ⟨fun _ => rfl, fun h => (by cases h), fun _ hD => ⟨rfl, hD⟩⟩
      · exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem stepAddrSimpleSlice_pubEq (rst sV : BitVec 1)
    (pay1 pay2 : AxiAddrPayload.qtype.interp) (mR : BitVec 1)
    (p1 p2 : AxiAddrPayload.qtype.interp) (mv sr : BitVec 1)
    (hPay : mv = 1#1 → p1 = p2) (hIn : sV = 1#1 → pay1 = pay2) :
    AxiAddrSlicePubEq
      (stepAddrSimpleSlice (var := QType.interp) (fn := QType.interpFn)
        (.var rst) (.var sV) (.var pay1) (.var mR) (.var (p1, mv, sr, ()))).interp
      (stepAddrSimpleSlice (var := QType.interp) (fn := QType.interpFn)
        (.var rst) (.var sV) (.var pay2) (.var mR) (.var (p2, mv, sr, ()))).interp := by
  dsimp only [stepAddrSimpleSlice, qResetIf, AxiAddrSlicePubEq, AxiAddrSliceState.qtype,
    QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct]
  rcases bv1_cases rst with rfl | rfl
  · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rfl, rfl, fun hV' => ?_⟩
    rcases bv1_cases sr with rfl | rfl
    · rcases bv1_cases mR with rfl | rfl
      · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true,
          ↓reduceIte] at hV' ⊢; exact hPay hV'
      · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide,
          show ((1#1 : BitVec 1) != 0#1) = true by decide, Bool.false_eq_true, ↓reduceIte] at hV'
        exact absurd hV' (by decide)
    · simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte] at hV' ⊢
      exact hIn hV'
  · simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]; trivial

/-- `rdMasterEval` preserves `RdMasterPubEq` and emits identical public master outputs. -/
private theorem rdMasterEval_pubEq
    {m₁ m₂ : CrossbarRdMasterState.qtype.interp} (hPub : RdMasterPubEq m₁ m₂)
    (rst : BitVec 1) (sAr₁ sAr₂ : AxiSlaveAddrChan.qtype.interp)
    (intArV intRr mArr mRlast mRval : BitVec 1)
    (hSAr : intArV = 1#1 → sAr₁ = sAr₂) :
    let r₁ := rdMasterEval (m₁, mkRdIn rst sAr₁ intArV intRr mArr mRlast mRval)
    let r₂ := rdMasterEval (m₂, mkRdIn rst sAr₂ intArV intRr mArr mRlast mRval)
    RdMasterPubEq r₁.1 r₂.1 ∧
    qget(r₁.2 .intArready) = qget(r₂.2 .intArready) ∧
    qget(r₁.2 .mAr.valid) = qget(r₂.2 .mAr.valid) ∧
    (qget(r₁.2 .mAr.valid) = 1#1 → qget(r₁.2 .mAr) = qget(r₂.2 .mAr)) := by
  rcases m₁ with ⟨tc1, arb1, ⟨p1, mv1, sr1, ⟨⟩⟩, ⟨⟩⟩
  rcases m₂ with ⟨tc2, arb2, ⟨p2, mv2, sr2, ⟨⟩⟩, ⟨⟩⟩
  rcases hPub with ⟨hTc, hArb, hMv, hSr, hPay⟩
  dsimp only [QPath.get, QType.structGetAt] at hTc hArb hMv hSr hPay
  subst hTc hArb hMv hSr
  have hAr := stepAddrSimpleSlice_pubEq rst (arb1.2.1 &&& intArV)
    (mkCrossbarAddrPayload (var := QType.interp) (fn := QType.interpFn)
      (.var sAr₁) (.var (BitVec.ofBool (arb1.2.2.1 == 0#1) &&& qget(sAr₁.id)))).interp
    (mkCrossbarAddrPayload (var := QType.interp) (fn := QType.interpFn)
      (.var sAr₂) (.var (BitVec.ofBool (arb1.2.2.1 == 0#1) &&& qget(sAr₂.id)))).interp
    mArr p1 p2 mv1 sr1 hPay (fun h => by
      rcases bv1_cases intArV with rfl | rfl
      · rw [bv1_and_z_r] at h; exact absurd h (by decide)
      · rw [hSAr rfl])
  dsimp only [rdMasterEval, mkRdIn, stepCrossbarRdMaster, stepArbiter1, qResetIf, qStepUpDown,
    RdMasterPubEq, CrossbarRdMasterState.qtype, Arbiter1State.qtype, AxiAddrSliceState.qtype,
    QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct]
  exact ⟨⟨rfl, rfl, hAr⟩, rfl, rfl, fun hV => by rw [hPay hV]⟩

private theorem stepWSkidSlice_pubEq (rst sV mWr wmv wsr wtv : BitVec 1)
    (sP1 sP2 mP1 mP2 tP1 tP2 : AxiWPayload.qtype.interp)
    (hS : sV = 1#1 → AxiWPayPubEq sP1 sP2)
    (hM : wmv = 1#1 → AxiWPayPubEq mP1 mP2)
    (hT : wtv = 1#1 → AxiWPayPubEq tP1 tP2) :
    AxiWSkidSlicePubEq
      (stepWSkidSlice (var := QType.interp) (fn := QType.interpFn) (.var rst) (.var sV) (.var sP1)
        (.var mWr) (.var ((mP1, wmv, ()), wsr, (tP1, wtv, ()), ()))).interp
      (stepWSkidSlice (var := QType.interp) (fn := QType.interpFn) (.var rst) (.var sV) (.var sP2)
        (.var mWr) (.var ((mP2, wmv, ()), wsr, (tP2, wtv, ()), ()))).interp := by
  rcases bv1_cases rst with rfl | rfl
  · have hEq : ∀ (sP mP tP : AxiWPayload.qtype.interp),
        (stepWSkidSlice (var := QType.interp) (fn := QType.interpFn) (.var 0#1) (.var sV) (.var sP)
          (.var mWr) (.var ((mP, wmv, ()), wsr, (tP, wtv, ()), ()))).interp =
        let toOut := wsr &&& (mWr ||| BitVec.ofBool (wmv == 0#1))
        let toTemp := wsr &&& (BitVec.ofBool (mWr == 0#1) &&& wmv)
        let xfer := BitVec.ofBool (wsr == 0#1) &&& mWr
        ((if (toOut != 0#1) = true then sP else if (xfer != 0#1) = true then tP else mP,
          if (toOut != 0#1) = true then sV else if (xfer != 0#1) = true then wtv else wmv, ()),
         mWr ||| (BitVec.ofBool (wtv == 0#1) &&&
           (BitVec.ofBool (wmv == 0#1) ||| BitVec.ofBool (sV == 0#1))),
         (if (toTemp != 0#1) = true then sP else tP,
          if (toTemp != 0#1) = true then sV else if (xfer != 0#1) = true then 0#1 else wtv, ()),
         ()) := fun sP mP tP => by
      dsimp only [stepWSkidSlice, qResetIf, AxiWSkidSliceState.qtype, AxiWSliceStage.qtype,
        AxiWPayload.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
        QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct]; rfl
    rw [hEq sP1 mP1 tP1, hEq sP2 mP2 tP2]
    dsimp only [AxiWSkidSlicePubEq, QPath.get, QType.structGetAt]
    generalize (wsr &&& (mWr ||| BitVec.ofBool (wmv == 0#1))) = toOut
    generalize (wsr &&& (BitVec.ofBool (mWr == 0#1) &&& wmv)) = toTemp
    generalize (BitVec.ofBool (wsr == 0#1) &&& mWr) = xfer
    refine ⟨rfl, rfl, fun hM' => ?_, rfl, fun hT' => ?_⟩
    · rcases bv1_cases toOut with rfl | rfl
      · rcases bv1_cases xfer with rfl | rfl
        · exact hM hM'
        · exact hT hM'
      · exact hS hM'
    · rcases bv1_cases toTemp with rfl | rfl
      · rcases bv1_cases xfer with rfl | rfl
        · exact hT hT'
        · cases hT'
      · exact hS hT'
  · dsimp only [stepWSkidSlice, qResetIf, AxiWSkidSlicePubEq, AxiWSkidSliceState.qtype,
      AxiWSliceStage.qtype, AxiWPayload.qtype, QEExpr.interp, QExpr.interp, QPath.get,
      QType.structGetAt, QType.default, QType.defaultStruct]
    simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]
    exact ⟨trivial, trivial, fun _ => ⟨rfl, rfl⟩, trivial, fun _ => ⟨rfl, rfl⟩⟩

/-- `wrMasterEval` preserves `WrMasterPubEq` (excluding secret `W` data words!) and emits identical
public `intAwready`, `intWready`, valid-gated `mAw`, and valid-gated `mW.{strb, last}`. -/
private theorem wrMasterEval_pubEq
    {m₁ m₂ : CrossbarWrMasterState.qtype.interp} (hPub : WrMasterPubEq m₁ m₂)
    (rst : BitVec 1) (sAw₁ sAw₂ : AxiSlaveAddrChan.qtype.interp)
    (sWpay₁ sWpay₂ : AxiWPayload.qtype.interp)
    (intAwV intWV intBr mAwr mWr mBv : BitVec 1)
    (hSAw : intAwV = 1#1 → sAw₁ = sAw₂)
    (hSW : intWV = 1#1 → AxiWPayPubEq sWpay₁ sWpay₂) :
    let r₁ := wrMasterEval (m₁, mkWrIn rst sAw₁ sWpay₁ intAwV intWV intBr mAwr mWr mBv)
    let r₂ := wrMasterEval (m₂, mkWrIn rst sAw₂ sWpay₂ intAwV intWV intBr mAwr mWr mBv)
    WrMasterPubEq r₁.1 r₂.1 ∧
    qget(r₁.2 .intAwready) = qget(r₂.2 .intAwready) ∧
    qget(r₁.2 .intWready) = qget(r₂.2 .intWready) ∧
    qget(r₁.2 .mAw.valid) = qget(r₂.2 .mAw.valid) ∧
    (qget(r₁.2 .mAw.valid) = 1#1 → qget(r₁.2 .mAw) = qget(r₂.2 .mAw)) ∧
    qget(r₁.2 .mW.valid) = qget(r₂.2 .mW.valid) ∧
    (qget(r₁.2 .mW.valid) = 1#1 → AxiWPayPubEq qget(r₁.2 .mW.payload) qget(r₂.2 .mW.payload)) := by
  rcases m₁ with ⟨own1, arb1, ⟨ap1, amv1, asr1, ⟨⟩⟩,
                  ⟨⟨⟨md1, ms1, ml1, ⟨⟩⟩, wmv1, ⟨⟩⟩, wsr1,
                   ⟨⟨td1, ts1, tl1, ⟨⟩⟩, wtv1, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  rcases m₂ with ⟨own2, arb2, ⟨ap2, amv2, asr2, ⟨⟩⟩,
                  ⟨⟨⟨md2, ms2, ml2, ⟨⟩⟩, wmv2, ⟨⟩⟩, wsr2,
                   ⟨⟨td2, ts2, tl2, ⟨⟩⟩, wtv2, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  rcases sWpay₁ with ⟨wd1, ws1, wl1, ⟨⟩⟩
  rcases sWpay₂ with ⟨wd2, ws2, wl2, ⟨⟩⟩
  rcases hPub with ⟨hOwn, hArb, ⟨hAmv, hAsr, hAp⟩, ⟨hWsr, hWmv, hWmP, hWtv, hWtP⟩⟩
  dsimp only [AxiWPayPubEq, QPath.get, QType.structGetAt] at hOwn hArb hAmv hAsr hAp
  dsimp only [AxiWPayPubEq, QPath.get, QType.structGetAt] at hWsr hWmv hWmP hWtv hWtP hSAw hSW
  subst hOwn; subst hArb; subst hAmv; subst hAsr; subst hWsr; subst hWmv; subst hWtv
  have hAWSub := stepAddrSimpleSlice_pubEq rst (arb1.2.1 &&& intAwV)
    (mkCrossbarAddrPayload (var := QType.interp) (fn := QType.interpFn)
      (.var sAw₁) (.var (BitVec.ofBool (arb1.2.2.1 == 0#1) &&& qget(sAw₁.id)))).interp
    (mkCrossbarAddrPayload (var := QType.interp) (fn := QType.interpFn)
      (.var sAw₂) (.var (BitVec.ofBool (arb1.2.2.1 == 0#1) &&& qget(sAw₂.id)))).interp
    mAwr ap1 ap2 amv1 asr1 hAp (fun h => by
      rcases bv1_cases intAwV with rfl | rfl
      · rw [bv1_and_z_r] at h; exact absurd h (by decide)
      · rw [hSAw rfl])
  have hWVal : (intWV &&& own1.2.2.2.1) = 1#1 → ws1 = ws2 ∧ wl1 = wl2 := by
    intro h
    rcases bv1_cases intWV with rfl | rfl
    · simp only [bv1_and_z_l] at h; exact absurd h (by decide)
    · exact hSW rfl
  have hWlEq : ((intWV &&& own1.2.2.2.1) &&& (wsr1 &&& wl1)) =
               ((intWV &&& own1.2.2.2.1) &&& (wsr1 &&& wl2)) := by
    rcases bv1_cases (intWV &&& own1.2.2.2.1) with h0 | h1
    · rw [h0]; simp only [bv1_and_z_l]
    · rw [h1, (hWVal h1).2]
  have hWNext := stepWSkidSlice_pubEq rst (intWV &&& own1.2.2.2.1) mWr wmv1 wsr1 wtv1
    (wd1, ws1, wl1, ()) (wd2, ws2, wl2, ()) (md1, ms1, ml1, ()) (md2, ms2, ml2, ())
    (td1, ts1, tl1, ()) (td2, ts2, tl2, ()) hWVal hWmP hWtP
  have hUnf : ∀ (aw : AxiSlaveAddrChan.qtype.interp) (wd : BitVec 32) (ws : BitVec 4)
      (wl : BitVec 1) (ap : AxiAddrPayload.qtype.interp) (md td : BitVec 32)
      (ms ts : BitVec 4) (ml tl : BitVec 1),
      let m : CrossbarWrMasterState.qtype.interp :=
        (own1, arb1, (ap, amv1, asr1, ()),
         (((md, ms, ml, ()), wmv1, ()), wsr1, ((td, ts, tl, ()), wtv1, ()), ()), ())
      let res := wrMasterEval (m, mkWrIn rst aw (wd, ws, wl, ()) intAwV intWV intBr mAwr mWr mBv)
      let gVal := arb1.2.1; let gEnc := arb1.2.2.1
      let pay := (mkCrossbarAddrPayload (var := QType.interp) (fn := QType.interpFn)
        (.var aw) (.var (BitVec.ofBool (gEnc == 0#1) &&& qget(aw.id)))).interp
      qget(res.1 .aw) =
        (stepAddrSimpleSlice (var := QType.interp) (fn := QType.interpFn)
          (.var rst) (.var (gVal &&& intAwV)) (.var pay) (.var mAwr)
          (.var (ap, amv1, asr1, ()))).interp ∧
      qget(res.1 .w) =
        (stepWSkidSlice (var := QType.interp) (fn := QType.interpFn)
          (.var rst) (.var (intWV &&& own1.2.2.2.1)) (.var (wd, ws, wl, ())) (.var mWr)
          (.var (((md, ms, ml, ()), wmv1, ()), wsr1, ((td, ts, tl, ()), wtv1, ()), ()))).interp ∧
      qget(res.2 .intAwready) = (BitVec.ofBool (gEnc == 0#1) &&& (gVal &&& asr1)) ∧
      qget(res.2 .intWready) = (BitVec.ofBool (own1.2.2.1 == 0#1) &&& (own1.2.2.2.1 &&& wsr1)) ∧
      qget(res.2 .mAw) = (ap, 0#1, amv1, ()) ∧
      qget(res.2 .mW) = ((md, ms, ml, ()), 0#1, wmv1, ()) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 := hUnf sAw₁ wd1 ws1 wl1 ap1 md1 td1 ms1 ts1 ml1 tl1
  have h2 := hUnf sAw₂ wd2 ws2 wl2 ap2 md2 td2 ms2 ts2 ml2 tl2
  have hOwnArb :
      let m1 : CrossbarWrMasterState.qtype.interp :=
        (own1, arb1, (ap1, amv1, asr1, ()),
         (((md1, ms1, ml1, ()), wmv1, ()), wsr1, ((td1, ts1, tl1, ()), wtv1, ()), ()), ())
      let m2 : CrossbarWrMasterState.qtype.interp :=
        (own1, arb1, (ap2, amv1, asr1, ()),
         (((md2, ms2, ml2, ()), wmv1, ()), wsr1, ((td2, ts2, tl2, ()), wtv1, ()), ()), ())
      qget((wrMasterEval
        (m1, mkWrIn rst sAw₁ (wd1, ws1, wl1, ()) intAwV intWV intBr mAwr mWr mBv)).1 .own) =
      qget((wrMasterEval
        (m2, mkWrIn rst sAw₂ (wd2, ws2, wl2, ()) intAwV intWV intBr mAwr mWr mBv)).1 .own) ∧
      qget((wrMasterEval
        (m1, mkWrIn rst sAw₁ (wd1, ws1, wl1, ()) intAwV intWV intBr mAwr mWr mBv)).1 .arb) =
      qget((wrMasterEval
        (m2, mkWrIn rst sAw₂ (wd2, ws2, wl2, ()) intAwV intWV intBr mAwr mWr mBv)).1 .arb) := by
    dsimp only [wrMasterEval, mkWrIn, stepCrossbarWrMaster, stepArbiter1, qResetIf, qStepUpDown,
      CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype, Arbiter1State.qtype,
      QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    rw [hWlEq]; exact ⟨rfl, rfl⟩
  dsimp only [WrMasterPubEq] at h1 h2 hOwnArb ⊢
  generalize hr1 : wrMasterEval ((own1, arb1, (ap1, amv1, asr1, ()),
    (((md1, ms1, ml1, ()), wmv1, ()), wsr1, ((td1, ts1, tl1, ()), wtv1, ()), ()), ()),
    mkWrIn rst sAw₁ (wd1, ws1, wl1, ()) intAwV intWV intBr mAwr mWr mBv) = r1
  generalize hr2 : wrMasterEval ((own1, arb1, (ap2, amv1, asr1, ()),
    (((md2, ms2, ml2, ()), wmv1, ()), wsr1, ((td2, ts2, tl2, ()), wtv1, ()), ()), ()),
    mkWrIn rst sAw₂ (wd2, ws2, wl2, ()) intAwV intWV intBr mAwr mWr mBv) = r2
  rw [hr1] at h1 hOwnArb; rw [hr2] at h2 hOwnArb
  refine ⟨⟨hOwnArb.1, hOwnArb.2, ?_, ?_⟩, ?_, ?_, ?_, fun hV => ?_, ?_, fun hV => ?_⟩
  · rw [h1.1, h2.1]; exact hAWSub
  · rw [h1.2.1, h2.2.1]; exact hWNext
  · rw [h1.2.2.1, h2.2.2.1]
  · rw [h1.2.2.2.1, h2.2.2.2.1]
  · exact (congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) h1.2.2.2.2.1).trans
      (congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) h2.2.2.2.2.1).symm
  · rw [h1.2.2.2.2.1, h2.2.2.2.2.1]
    rw [hAp ((congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid))
      h1.2.2.2.2.1).symm.trans hV)]
  · exact (congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) h1.2.2.2.2.2).trans
      (congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) h2.2.2.2.2.2).symm
  · have hV' : wmv1 = 1#1 :=
      (congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) h1.2.2.2.2.2).symm.trans hV
    have hp1 := congrArg (fun c : AxiWChan.qtype.interp => qget(c.payload)) h1.2.2.2.2.2
    have hp2 := congrArg (fun c : AxiWChan.qtype.interp => qget(c.payload)) h2.2.2.2.2.2
    exact ⟨(congrArg (fun p : AxiWPayload.qtype.interp => qget(p.strb)) hp1).trans
        ((hWmP hV').1.trans (congrArg (fun p : AxiWPayload.qtype.interp => qget(p.strb)) hp2).symm),
      (congrArg (fun p : AxiWPayload.qtype.interp => qget(p.last)) hp1).trans
        ((hWmP hV').2.trans (congrArg (fun p : AxiWPayload.qtype.interp => qget(p.last)) hp2).symm)⟩

/-- An unused write master port (`intAwvalid = 0#1`, `intWvalid = 0#1`, all slice valids `0#1`)
keeps all 3 slice valids `0#1`. -/
private theorem wrMasterEval_unused_pres
    (m : CrossbarWrMasterState.qtype.interp) (rst : BitVec 1)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sWpay : AxiWPayload.qtype.interp)
    (intBr mAwr mWr mBv : BitVec 1)
    (hAw0 : qget(m.aw.mValid) = 0#1) (hWm0 : qget(m.w.main.valid) = 0#1)
    (hWt0 : qget(m.w.temp.valid) = 0#1) :
    let _m' := (wrMasterEval (m, mkWrIn rst sAw sWpay 0#1 0#1 intBr mAwr mWr mBv)).1
    qget(_m'.aw.mValid) = 0#1 ∧ qget(_m'.w.main.valid) = 0#1 ∧ qget(_m'.w.temp.valid) = 0#1 := by
  rcases m with ⟨⟨otc, owsn, ows, owsv, ⟨⟩⟩, ⟨ag, agv, age, ⟨⟩⟩, ⟨ap, amv, asr, ⟨⟩⟩,
                 ⟨⟨mp, wmv, ⟨⟩⟩, wsr, ⟨tp, wtv, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hAw0 hWm0 hWt0
  subst hAw0; subst hWm0; subst hWt0
  dsimp only [wrMasterEval, mkWrIn, stepCrossbarWrMaster, stepAddrSimpleSlice, stepWSkidSlice,
    qResetIf, CrossbarWrMasterState.qtype, AxiAddrSliceState.qtype, AxiWSkidSliceState.qtype,
    AxiWSliceStage.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct]
  rcases bv1_cases rst with rfl | rfl
  · simp only [bv1_and_z_l, bv1_and_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rcases bv1_cases asr with rfl | rfl <;> rcases bv1_cases mAwr with rfl | rfl <;> rfl,
           by rcases bv1_cases wsr with rfl | rfl <;> rcases bv1_cases mWr with rfl | rfl <;> rfl,
           by rcases bv1_cases wsr with rfl | rfl <;> rcases bv1_cases mWr with rfl | rfl <;> rfl⟩
  · simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]; trivial

private theorem stepAdapterRd_eq_var
    (rst : QExpr QType.interp QType.interpFn (QType.bits 1))
    (sAr : QExpr QType.interp QType.interpFn AxiAdapterAddrChan.qtype)
    (sRr mArr : QExpr QType.interp QType.interpFn (QType.bits 1))
    (mR : QExpr QType.interp QType.interpFn AxiLiteR.qtype)
    (rd : QExpr QType.interp QType.interpFn AdapterRdState.qtype) :
    (stepAdapterRd (var := QType.interp) (fn := QType.interpFn) rst sAr sRr mArr mR rd).interp =
    (stepAdapterRd (var := QType.interp) (fn := QType.interpFn)
      (.var rst.interp) (.var sAr.interp) (.var sRr.interp)
      (.var mArr.interp) (.var mR.interp) (.var rd.interp)).interp := by
  dsimp only [stepAdapterRd, qResetIf, qBurstStepBytes, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  rfl

/-- `qAxiAxilAdapter.stepFn` data-independence when write channels are idle (`sAw.valid = 0#1 ∧
sW.valid = 0#1`): if `sAr.valid` agrees and `sAr` agrees when valid, the entire `248`-FF next state
is **bit-for-bit identical (`=`)** regardless of secret `sW.data` or stale `sAw`/`sAr` payloads! -/
private theorem qAxiAxilAdapter_stepFn_wrIdle_pubEq
    (ad : AxiAxilAdapterState.qtype.interp)
    (inp₁ inp₂ : AxiAxilAdapterIn.qtype.interp)
    (hRst : qget(inp₁.rst) = qget(inp₂.rst))
    (hAw0₁ : qget(inp₁.sAw.valid) = 0#1) (hAw0₂ : qget(inp₂.sAw.valid) = 0#1)
    (hW0₁ : qget(inp₁.sW.valid) = 0#1) (hW0₂ : qget(inp₂.sW.valid) = 0#1)
    (hSBr : qget(inp₁.sBready) = qget(inp₂.sBready))
    (hArV : qget(inp₁.sAr.valid) = qget(inp₂.sAr.valid))
    (hArP : qget(inp₁.sAr.valid) = 1#1 → qget(inp₁.sAr) = qget(inp₂.sAr))
    (hSRr : qget(inp₁.sRready) = qget(inp₂.sRready))
    (hMAwr : qget(inp₁.mAwready) = qget(inp₂.mAwready))
    (hMWr : qget(inp₁.mWready) = qget(inp₂.mWready))
    (hMB : qget(inp₁.mB) = qget(inp₂.mB))
    (hMArr : qget(inp₁.mArready) = qget(inp₂.mArready))
    (hMR : qget(inp₁.mR) = qget(inp₂.mR)) :
    (qAxiAxilAdapter.stepFn ad inp₁).1 = (qAxiAxilAdapter.stepFn ad inp₂).1 := by
  rcases ad with ⟨rd, wr, ⟨⟩⟩
  rcases inp₁ with ⟨rst1, sAw1, sW1, sBr1, sAr1, sRr1, mAwr1, mWr1, mB1, mArr1, mR1, ⟨⟩⟩
  rcases inp₂ with ⟨rst2, sAw2, sW2, sBr2, sAr2, sRr2, mAwr2, mWr2, mB2, mArr2, mR2, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at *
  subst hRst hSBr hSRr hMAwr hMWr hMB hMArr hMR
  dsimp only [QSeqModule.stepFn, qAxiAxilAdapter, mkSeq, AxiAxilAdapterState.qtype,
    AxiAxilAdapterIn.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rcases bv1_cases qget(sAr1.valid) with h0 | h1
    · have h0' : qget(sAr2.valid) = 0#1 := hArV.symm.trans h0
      rw [stepAdapterRd_eq_var]; symm; rw [stepAdapterRd_eq_var]; symm
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt] at h0 h0' ⊢
      unfold stepAdapterRd
      apply qeexpr_letE_congr rfl; intro s; apply qeexpr_letE_same; intro ar1 ar2 har1 har2
      dsimp only [QExpr.interp] at har1 har2; subst har1 har2
      apply qeexpr_letE_congr rfl; intro isIdle; apply qeexpr_letE_congr rfl; intro isBurst
      refine qeexpr_letE_val 0#1
        (by dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
            rw [h0]; exact bv1_and_z_r _)
        (by dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
            rw [h0']; exact bv1_and_z_r _) ?_
      apply qeexpr_letE_congr rfl; intro rAcc; apply qeexpr_letE_congr rfl; intro bZero
      apply qeexpr_letE_congr rfl; intro aIncr
      refine qeexpr_letE_val 0#1 (bv1_and_z_r _) (bv1_and_z_r _) rfl
    · rw [stepAdapterRd_eq_var]; symm; rw [stepAdapterRd_eq_var]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt]; rw [hArP h1]
  · change (stepAdapterWr (var := QType.interp) (fn := QType.interpFn)
        (.var rst1) (.var sAw1) (.var sW1) (.var sBr1) (.var mAwr1) (.var mWr1) (.var mB1)
        (.var wr)).interp =
      (stepAdapterWr (var := QType.interp) (fn := QType.interpFn)
        (.var rst1) (.var sAw2) (.var sW2) (.var sBr1) (.var mAwr1) (.var mWr1) (.var mB1)
        (.var wr)).interp
    unfold stepAdapterWr
    apply qeexpr_letE_congr rfl; intro s; apply qeexpr_letE_same; intro aw1 aw2 haw1 haw2
    apply qeexpr_letE_same; intro w1 w2 hw1 hw2
    dsimp only [QExpr.interp] at haw1 haw2 hw1 hw2; subst haw1 haw2 hw1 hw2
    apply qeexpr_letE_congr rfl; intro isIdle; apply qeexpr_letE_congr rfl; intro isData
    apply qeexpr_letE_congr rfl; intro isResp
    refine qeexpr_letE_val 0#1
      (by dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
          rw [hAw0₁]; exact bv1_and_z_r _)
      (by dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
          rw [hAw0₂]; exact bv1_and_z_r _) ?_
    refine qeexpr_letE_val 0#1
      (by dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
          rw [hW0₁]; exact bv1_and_z_r _)
      (by dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
          rw [hW0₂]; exact bv1_and_z_r _) ?_
    apply qeexpr_letE_congr rfl; intro bAcc
    exact qeexpr_letE_val 0#1 (bv1_and_z_r _) (bv1_and_z_r _)
      (qeexpr_letE_val 0#1 (bv1_and_z_r _) (bv1_and_z_r _) rfl)

private theorem eq_trans_congr2 {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β} {c : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h : f a₂ b₂ = c) : f a₁ b₁ = c := by subst ha hb; exact h

private theorem qvec3_eq {α : Type} (v : QVec α 3) :
    v = qv3 (qvec3Get v ⟨0, by decide⟩) (qvec3Get v ⟨1, by decide⟩)
      (qvec3Get v ⟨2, by decide⟩) := by
  match v with | .cons _ (.cons _ (.cons _ .nil)) => rfl

private theorem rdMasterEval_pubEq_p {m₁ m₂ : CrossbarRdMasterState.qtype.interp}
    (hPub : RdMasterPubEq m₁ m₂) (rst : BitVec 1) (sAr₁ sAr₂ : AxiSlaveAddrChan.qtype.interp)
    (intArV intRr a1 l1 v1 a2 l2 v2 : BitVec 1)
    (ha : a1 = a2) (hl : l1 = l2) (hv : v1 = v2) (hSAr : intArV = 1#1 → sAr₁ = sAr₂) :
    let r₁ := rdMasterEval (m₁, mkRdIn rst sAr₁ intArV intRr a1 l1 v1)
    let r₂ := rdMasterEval (m₂, mkRdIn rst sAr₂ intArV intRr a2 l2 v2)
    RdMasterPubEq r₁.1 r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧
    qget(r₁.2.2.1 .valid) = qget(r₂.2.2.1 .valid) ∧
    (qget(r₁.2.2.1 .valid) = 1#1 → r₁.2.2.1 = r₂.2.2.1) := by
  subst ha hl hv; exact rdMasterEval_pubEq hPub rst sAr₁ sAr₂ intArV intRr a1 l1 v1 hSAr

private theorem wrMasterEval_pubEq_w {m₁ m₂ : CrossbarWrMasterState.qtype.interp}
    (hPub : WrMasterPubEq m₁ m₂) (rst : BitVec 1) (sAw₁ sAw₂ : AxiSlaveAddrChan.qtype.interp)
    (sWpay₁ sWpay₂ : AxiWPayload.qtype.interp) (intAwV w1 w2 intBr mAwr mWr mBv : BitVec 1)
    (hw : w1 = w2) (hSAw : intAwV = 1#1 → sAw₁ = sAw₂)
    (hSW : w1 = 1#1 → AxiWPayPubEq sWpay₁ sWpay₂) :
    let r₁ := wrMasterEval (m₁, mkWrIn rst sAw₁ sWpay₁ intAwV w1 intBr mAwr mWr mBv)
    let r₂ := wrMasterEval (m₂, mkWrIn rst sAw₂ sWpay₂ intAwV w2 intBr mAwr mWr mBv)
    WrMasterPubEq r₁.1 r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧ r₁.2.2.1 = r₂.2.2.1 ∧
    qget(r₁.2.2.2.1 .valid) = qget(r₂.2.2.2.1 .valid) ∧
    (qget(r₁.2.2.2.1 .valid) = 1#1 → r₁.2.2.2.1 = r₂.2.2.2.1) ∧
    qget(r₁.2.2.2.2.1 .valid) = qget(r₂.2.2.2.2.1 .valid) ∧
    (qget(r₁.2.2.2.2.1 .valid) = 1#1 →
      AxiWPayPubEq qget(r₁.2.2.2.2.1 .payload) qget(r₂.2.2.2.2.1 .payload)) := by
  subst hw
  exact wrMasterEval_pubEq hPub rst sAw₁ sAw₂ sWpay₁ sWpay₂ intAwV w1 intBr mAwr mWr mBv hSAw hSW

private theorem stepCrossbarRdFn_sArready (rd : CrossbarRdState.qtype.interp) (rst : BitVec 1)
    (sAr : AxiSlaveAddrChan.qtype.interp) (sRr : BitVec 1)
    (mRd : AxiMasterRdInArray3.qtype.interp) :
    qget((stepCrossbarRdFn rd rst sAr sRr mRd).2 .sArready) = qget(rd.addr.ctrl.sAready) := by
  rcases rd with ⟨addr, ⟨rg, rgv, rge, rmk, ⟨⟩⟩, ⟨dr, dl, dv, dln, ⟨⟩⟩, ms, ⟨⟩⟩
  rcases mRd with ⟨ps, ⟨⟩⟩
  match ms, ps with
  | .cons m0 (.cons m1 (.cons m2 .nil)), .cons p0 (.cons p1 (.cons p2 .nil)) =>
    have hD := stepCrossbarRdFn_decompose addr rg rgv rge rmk dr dl dv dln m0 m1 m2 rst sAr sRr
      p0 p1 p2
    dsimp only [mkRdSt, mkArb4, mkRdDec, qv3] at hD
    exact congrArg (fun x : CrossbarRdState.qtype.interp × CrossbarRdOut.qtype.interp =>
      qget(x.2 .sArready)) hD

private theorem stepCrossbarWrFn_sAwready (wr : CrossbarWrState.qtype.interp) (rst : BitVec 1)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp) (sBr : BitVec 1)
    (mWr : AxiMasterWrInArray3.qtype.interp) :
    qget((stepCrossbarWrFn wr rst sAw sW sBr mWr).2 .sAwready) = qget(wr.addr.ctrl.sAready) := by
  rcases wr with ⟨addr, mwc, ⟨bg, bgv, bge, bmk, ⟨⟩⟩, ⟨sws, swd, swv, sbid, sbv, ⟨⟩⟩, ms, ⟨⟩⟩
  rcases mWr with ⟨ps, ⟨⟩⟩
  match ms, ps with
  | .cons m0 (.cons m1 (.cons m2 .nil)), .cons p0 (.cons p1 (.cons p2 .nil)) =>
    have hD := stepCrossbarWrFn_decompose addr mwc bg bgv bge bmk sws swd swv sbid sbv m0 m1 m2
      rst sAw sW sBr p0 p1 p2
    dsimp only [mkWrSt, mkArb4, mkWrS0, qv3] at hD
    exact congrArg (fun x : CrossbarWrState.qtype.interp × CrossbarWrOut.qtype.interp =>
      qget(x.2 .sAwready)) hD

private abbrev RdMasterStepPubEq
    (r₁ r₂ : CrossbarRdMasterState.qtype.interp × RdMasterStepOut.qtype.interp) : Prop :=
  RdMasterPubEq r₁.1 r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧
  qget(r₁.2.2.1 .valid) = qget(r₂.2.2.1 .valid) ∧
  (qget(r₁.2.2.1 .valid) = 1#1 → r₁.2.2.1 = r₂.2.2.1)

private theorem stepCrossbarRd_assemble
    {addr1 : CrossbarAddrRouterState.qtype.interp} {sAr₁ : AxiSlaveAddrChan.qtype.interp}
    {r1 r2 : CrossbarRdState.qtype.interp × CrossbarRdOut.qtype.interp}
    {addr1' addr2' : CrossbarAddrRouterState.qtype.interp}
    {arb1' arb2' : Arbiter4State.qtype.interp}
    {dec1' dec2' : CrossbarRdDecerrState.qtype.interp}
    {rm0_1 rm1_1 rm2_1 rm0_2 rm1_2 rm2_2 :
      CrossbarRdMasterState.qtype.interp × RdMasterStepOut.qtype.interp}
    {sArRdy : BitVec 1} {rc1 rc2 : AxiRChan.qtype.interp} {mrdy : QVec (BitVec 1) 3}
    (hD1 : r1 = (mkRdSt addr1' arb1' dec1' rm0_1.1 rm1_1.1 rm2_1.1,
      (sArRdy, rc1, (qv3 rm0_1.2.2.1 rm1_1.2.2.1 rm2_1.2.2.1, ()), mrdy, ())))
    (hD2 : r2 = (mkRdSt addr2' arb2' dec2' rm0_2.1 rm1_2.1 rm2_2.1,
      (sArRdy, rc2, (qv3 rm0_2.2.2.1 rm1_2.2.2.1 rm2_2.2.2.1, ()), mrdy, ())))
    (hAddrEq : addr1' = addr2') (hArbEq : arb1' = arb2') (hDecEq : dec1' = dec2')
    (hM0 : RdMasterStepPubEq rm0_1 rm0_2) (hM1 : RdMasterStepPubEq rm1_1 rm1_2)
    (hM2 : RdMasterStepPubEq rm2_1 rm2_2)
    (hCtrl : ∀ P : Prop,
      ((qget(addr1.ctrl.mAvalid) = 1#1 ∨ qget(addr1.ctrl.mRcValid) = 1#1) →
        qget(addr1.ctrl.state) = 1#1 ∧ qget(addr1.ctrl.sAready) = 0#1 ∧ P) →
      (qget(sAr₁.valid) = 1#1 → P) →
      (qget(addr1'.ctrl.mAvalid) = 1#1 ∨ qget(addr1'.ctrl.mRcValid) = 1#1) →
        qget(addr1'.ctrl.state) = 1#1 ∧ qget(addr1'.ctrl.sAready) = 0#1 ∧
        qget(addr1.ctrl.sAready) = 0#1 ∧ P) :
    CrossbarRdPubEq r1.1 r2.1 ∧ qget(r1.2 .sArready) = qget(r2.2 .sArready) ∧
    qget(r1.2 .mRready) = qget(r2.2 .mRready) ∧
    (∀ i : Fin 3,
      qget((qvec3Get qget(r1.2 .mAr.ports) i) .valid) =
        qget((qvec3Get qget(r2.2 .mAr.ports) i) .valid) ∧
      (qget((qvec3Get qget(r1.2 .mAr.ports) i) .valid) = 1#1 →
        qvec3Get qget(r1.2 .mAr.ports) i = qvec3Get qget(r2.2 .mAr.ports) i)) ∧
    (∀ P : Prop,
      ((qget(addr1.ctrl.mAvalid) = 1#1 ∨ qget(addr1.ctrl.mRcValid) = 1#1) →
        qget(addr1.ctrl.state) = 1#1 ∧ qget(addr1.ctrl.sAready) = 0#1 ∧ P) →
      (qget(sAr₁.valid) = 1#1 → P) →
      (qget(r1.1 .addr.ctrl.mAvalid) = 1#1 ∨ qget(r1.1 .addr.ctrl.mRcValid) = 1#1) →
        qget(r1.1 .addr.ctrl.state) = 1#1 ∧ qget(r1.1 .addr.ctrl.sAready) = 0#1 ∧
        qget(addr1.ctrl.sAready) = 0#1 ∧ P) := by
  subst hD1 hD2
  refine ⟨⟨hAddrEq, hArbEq, hDecEq, fun ⟨k, hk⟩ => ?_⟩, rfl, rfl, fun ⟨k, hk⟩ => ?_, hCtrl⟩
  · match k, hk with | 0, _ => exact hM0.1 | 1, _ => exact hM1.1 | 2, _ => exact hM2.1
  · match k, hk with
    | 0, _ => exact ⟨hM0.2.2.1, hM0.2.2.2⟩
    | 1, _ => exact ⟨hM1.2.2.1, hM1.2.2.2⟩
    | 2, _ => exact ⟨hM2.2.2.1, hM2.2.2.2⟩

/-- Read-channel crossbar (`259` FF) 1-cycle data-independence (`rst = 0#1`):
preserves `CrossbarRdPubEq`, emits identical `sArready`, `mRready`, and valid-gated `mAr` ports,
completely independent of secret `mRd[*].rdata` and stale `sAr` payloads! -/
private theorem stepCrossbarRdFn_pubEq
    {rd₁ rd₂ : CrossbarRdState.qtype.interp} (hPub : CrossbarRdPubEq rd₁ rd₂)
    {sAr₁ sAr₂ : AxiSlaveAddrChan.qtype.interp} (sRready : BitVec 1)
    {mRd₁ mRd₂ : AxiMasterRdInArray3.qtype.interp}
    (hArV : qget(sAr₁.valid) = qget(sAr₂.valid))
    (hArP : (qget(sAr₁.valid) = 1#1 ∨ qget(rd₁.addr.ctrl.mAvalid) = 1#1 ∨
             qget(rd₁.addr.ctrl.mRcValid) = 1#1) → sAr₁ = sAr₂)
    (hMRd : ∀ i : Fin 3,
      let _p₁ := qvec3Get qget(mRd₁.ports) i; let _p₂ := qvec3Get qget(mRd₂.ports) i
      qget(_p₁.arready) = qget(_p₂.arready) ∧ qget(_p₁.rid) = qget(_p₂.rid) ∧
      qget(_p₁.rresp) = qget(_p₂.rresp) ∧ qget(_p₁.rlast) = qget(_p₂.rlast) ∧
      qget(_p₁.ruser) = qget(_p₂.ruser) ∧ qget(_p₁.rvalid) = qget(_p₂.rvalid)) :
    let r₁ := stepCrossbarRdFn rd₁ 0#1 sAr₁ sRready mRd₁
    let r₂ := stepCrossbarRdFn rd₂ 0#1 sAr₂ sRready mRd₂
    CrossbarRdPubEq r₁.1 r₂.1 ∧
    qget(r₁.2 .sArready) = qget(r₂.2 .sArready) ∧
    qget(r₁.2 .mRready) = qget(r₂.2 .mRready) ∧
    (∀ i : Fin 3,
      qget((qvec3Get qget(r₁.2 .mAr.ports) i) .valid) =
        qget((qvec3Get qget(r₂.2 .mAr.ports) i) .valid) ∧
      (qget((qvec3Get qget(r₁.2 .mAr.ports) i) .valid) = 1#1 →
        qvec3Get qget(r₁.2 .mAr.ports) i = qvec3Get qget(r₂.2 .mAr.ports) i)) ∧
    (∀ P : Prop,
      ((qget(rd₁.addr.ctrl.mAvalid) = 1#1 ∨ qget(rd₁.addr.ctrl.mRcValid) = 1#1) →
        qget(rd₁.addr.ctrl.state) = 1#1 ∧ qget(rd₁.addr.ctrl.sAready) = 0#1 ∧ P) →
      (qget(sAr₁.valid) = 1#1 → P) →
      (qget(r₁.1 .addr.ctrl.mAvalid) = 1#1 ∨ qget(r₁.1 .addr.ctrl.mRcValid) = 1#1) →
        qget(r₁.1 .addr.ctrl.state) = 1#1 ∧ qget(r₁.1 .addr.ctrl.sAready) = 0#1 ∧
        qget(rd₁.addr.ctrl.sAready) = 0#1 ∧ P) := by
  rcases rd₁ with ⟨addr1, ⟨rg1, rgv1, rge1, rmk1, ⟨⟩⟩, ⟨dr1, dl1, dv1, dln1, ⟨⟩⟩, ms1, ⟨⟩⟩
  rcases rd₂ with ⟨addr2, ⟨rg2, rgv2, rge2, rmk2, ⟨⟩⟩, ⟨dr2, dl2, dv2, dln2, ⟨⟩⟩, ms2, ⟨⟩⟩
  rcases mRd₁ with ⟨ps1, ⟨⟩⟩; rcases mRd₂ with ⟨ps2, ⟨⟩⟩
  rcases hPub with ⟨hAddr, hArb, hDec, hMs⟩
  dsimp only [QPath.get, QType.structGetAt] at hAddr hArb hDec hMs
  injection hArb with hRg hArb; injection hArb with hRgv hArb
  injection hArb with hRge hArb; injection hArb with hRmk _
  injection hDec with hDr hDec; injection hDec with hDl hDec
  injection hDec with hDv hDec; injection hDec with hDln _
  subst hAddr hRg hRgv hRge hRmk hDr hDl hDv hDln
  let m0_1 := qvec3Get ms1 ⟨0, by decide⟩; let m1_1 := qvec3Get ms1 ⟨1, by decide⟩
  let m2_1 := qvec3Get ms1 ⟨2, by decide⟩; let m0_2 := qvec3Get ms2 ⟨0, by decide⟩
  let m1_2 := qvec3Get ms2 ⟨1, by decide⟩; let m2_2 := qvec3Get ms2 ⟨2, by decide⟩
  let p0_1 := qvec3Get ps1 ⟨0, by decide⟩; let p1_1 := qvec3Get ps1 ⟨1, by decide⟩
  let p2_1 := qvec3Get ps1 ⟨2, by decide⟩; let p0_2 := qvec3Get ps2 ⟨0, by decide⟩
  let p1_2 := qvec3Get ps2 ⟨1, by decide⟩; let p2_2 := qvec3Get ps2 ⟨2, by decide⟩
  have hP0 := hMRd ⟨0, by decide⟩; have hP1 := hMRd ⟨1, by decide⟩; have hP2 := hMRd ⟨2, by decide⟩
  have hri0 : qget(p0_1.rid) = qget(p0_2.rid) := hP0.2.1
  have hrl0 : qget(p0_1.rlast) = qget(p0_2.rlast) := hP0.2.2.2.1
  have hrv0 : qget(p0_1.rvalid) = qget(p0_2.rvalid) := hP0.2.2.2.2.2
  have hri1 : qget(p1_1.rid) = qget(p1_2.rid) := hP1.2.1
  have hrl1 : qget(p1_1.rlast) = qget(p1_2.rlast) := hP1.2.2.2.1
  have hrv1 : qget(p1_1.rvalid) = qget(p1_2.rvalid) := hP1.2.2.2.2.2
  have hri2 : qget(p2_1.rid) = qget(p2_2.rid) := hP2.2.1
  have hrl2 : qget(p2_1.rlast) = qget(p2_2.rlast) := hP2.2.2.2.1
  have hrv2 : qget(p2_1.rvalid) = qget(p2_2.rvalid) := hP2.2.2.2.2.2
  have hSArOf : ∀ b : BitVec 1, (qget(addr1.ctrl.mAvalid) &&& b) = 1#1 → sAr₁ = sAr₂ := by
    intro b h; rcases bv1_cases qget(addr1.ctrl.mAvalid) with h0 | h1
    · rw [h0, bv1_and_z_l] at h; exact absurd h (by decide)
    · exact hArP (Or.inr (Or.inl h1))
  let mSel : BitVec 2 := qget(addr1.ctrl.mSelect); let fire : BitVec 1 := rgv1 &&& sRready
  let mRdy0 := fire &&& BitVec.ofBool (rge1 == 0#2)
  let mRdy1 := fire &&& BitVec.ofBool (rge1 == 1#2)
  let mRdy2 := fire &&& BitVec.ofBool (rge1 == 2#2)
  let rm0_1 := rdMasterEval (m0_1, mkRdIn 0#1 sAr₁
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
    mRdy0 qget(p0_1.arready) qget(p0_1.rlast) qget(p0_1.rvalid))
  let rm1_1 := rdMasterEval (m1_1, mkRdIn 0#1 sAr₁
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
    mRdy1 qget(p1_1.arready) qget(p1_1.rlast) qget(p1_1.rvalid))
  let rm2_1 := rdMasterEval (m2_1, mkRdIn 0#1 sAr₁
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
    mRdy2 qget(p2_1.arready) qget(p2_1.rlast) qget(p2_1.rvalid))
  let rm0_2 := rdMasterEval (m0_2, mkRdIn 0#1 sAr₂
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
    mRdy0 qget(p0_2.arready) qget(p0_2.rlast) qget(p0_2.rvalid))
  let rm1_2 := rdMasterEval (m1_2, mkRdIn 0#1 sAr₂
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
    mRdy1 qget(p1_2.arready) qget(p1_2.rlast) qget(p1_2.rvalid))
  let rm2_2 := rdMasterEval (m2_2, mkRdIn 0#1 sAr₂
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
    mRdy2 qget(p2_2.arready) qget(p2_2.rlast) qget(p2_2.rvalid))
  have hM0 := rdMasterEval_pubEq_p (hMs ⟨0, by decide⟩) 0#1 sAr₁ sAr₂
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2)) mRdy0
    qget(p0_1.arready) qget(p0_1.rlast) qget(p0_1.rvalid)
    qget(p0_2.arready) qget(p0_2.rlast) qget(p0_2.rvalid)
    hP0.1 hP0.2.2.2.1 hP0.2.2.2.2.2 (hSArOf _)
  have hM1 := rdMasterEval_pubEq_p (hMs ⟨1, by decide⟩) 0#1 sAr₁ sAr₂
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2)) mRdy1
    qget(p1_1.arready) qget(p1_1.rlast) qget(p1_1.rvalid)
    qget(p1_2.arready) qget(p1_2.rlast) qget(p1_2.rvalid)
    hP1.1 hP1.2.2.2.1 hP1.2.2.2.2.2 (hSArOf _)
  have hM2 := rdMasterEval_pubEq_p (hMs ⟨2, by decide⟩) 0#1 sAr₁ sAr₂
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2)) mRdy2
    qget(p2_1.arready) qget(p2_1.rlast) qget(p2_1.rvalid)
    qget(p2_2.arready) qget(p2_2.rlast) qget(p2_2.rvalid)
    hP2.1 hP2.2.2.2.1 hP2.2.2.2.2.2 (hSArOf _)
  have hD1 := eq_trans_congr2 (fun ms ps => stepCrossbarRdFn (addr1,
      (rg1, rgv1, rge1, rmk1, ()), (dr1, dl1, dv1, dln1, ()), ms, ()) 0#1 sAr₁ sRready (ps, ()))
    (qvec3_eq ms1) (qvec3_eq ps1) (stepCrossbarRdFn_decompose addr1 rg1 rgv1 rge1 rmk1 dr1 dl1
      dv1 dln1 m0_1 m1_1 m2_1 0#1 sAr₁ sRready p0_1 p1_1 p2_1)
  have hD2 := eq_trans_congr2 (fun ms ps => stepCrossbarRdFn (addr1,
      (rg1, rgv1, rge1, rmk1, ()), (dr1, dl1, dv1, dln1, ()), ms, ()) 0#1 sAr₂ sRready (ps, ()))
    (qvec3_eq ms2) (qvec3_eq ps2) (stepCrossbarRdFn_decompose addr1 rg1 rgv1 rge1 rmk1 dr1 dl1
      dv1 dln1 m0_2 m1_2 m2_2 0#1 sAr₂ sRready p0_2 p1_2 p2_2)
  refine stepCrossbarRd_assemble
    (rm0_1 := rm0_1) (rm1_1 := rm1_1) (rm2_1 := rm2_1)
    (rm0_2 := rm0_2) (rm1_2 := rm1_2) (rm2_2 := rm2_2)
    hD1 hD2 ?_ ?_ ?_ hM0 hM1 hM2 ?_
  · rw [← hM0.2.1, ← hM1.2.1, ← hM2.2.1, ← hri0, ← hri1, ← hri2, ← hrl0, ← hrl1, ← hrl2,
        ← hrv0, ← hrv1, ← hrv2, ← hArV]
    exact congrArg Prod.fst (addrRouterEval_pubEq 0#1 qget(sAr₁.id) qget(sAr₂.id)
      (qget(sAr₁.addr).extractLsb' 28 4) (qget(sAr₂.addr).extractLsb' 28 4)
      qget(sAr₁.valid) _ 0#1 _ _ _ addr1 fun hv => by rw [hArP (Or.inl hv)]; exact ⟨rfl, rfl⟩)
  · rw [← hrl0, ← hrl1, ← hrl2, ← hrv0, ← hrv1, ← hrv2]
  · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rcases bv1_cases qget(addr1.ctrl.mRcValid) with h0 | h1
    · simp only [h0, bv1_and_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]; rfl
    · rw [hArP (Or.inr (Or.inr h1))]
  · intro P hCur hNew
    exact addrRouterEval_ctrlInv qget(sAr₁.id) (qget(sAr₁.addr).extractLsb' 28 4)
      qget(sAr₁.valid) _ 0#1 _ _ _ addr1 hCur hNew

private abbrev WrMasterStepPubEq
    (r₁ r₂ : CrossbarWrMasterState.qtype.interp × WrMasterStepOut.qtype.interp) : Prop :=
  WrMasterPubEq r₁.1 r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧ r₁.2.2.1 = r₂.2.2.1 ∧
  qget(r₁.2.2.2.1 .valid) = qget(r₂.2.2.2.1 .valid) ∧
  (qget(r₁.2.2.2.1 .valid) = 1#1 → r₁.2.2.2.1 = r₂.2.2.2.1) ∧
  qget(r₁.2.2.2.2.1 .valid) = qget(r₂.2.2.2.2.1 .valid) ∧
  (qget(r₁.2.2.2.2.1 .valid) = 1#1 →
    AxiWPayPubEq qget(r₁.2.2.2.2.1 .payload) qget(r₂.2.2.2.2.1 .payload))

private theorem stepCrossbarWr_assemble
    {addr1 : CrossbarAddrRouterState.qtype.interp} {sAw₁ : AxiSlaveAddrChan.qtype.interp}
    {r1 r2 : CrossbarWrState.qtype.interp × CrossbarWrOut.qtype.interp}
    {addr1' addr2' : CrossbarAddrRouterState.qtype.interp} {mwc1' mwc2' : BitVec 1}
    {arb' : Arbiter4State.qtype.interp} {s0_1' s0_2' : CrossbarWrSlaveState.qtype.interp}
    {wm0_1 wm1_1 wm2_1 wm0_2 wm1_2 wm2_2 :
      CrossbarWrMasterState.qtype.interp × WrMasterStepOut.qtype.interp}
    {sAwRdy sWr1 sWr2 : BitVec 1} {sBOut : AxiBChan.qtype.interp} {mrdy : QVec (BitVec 1) 3}
    (hD1 : r1 = (mkWrSt addr1' mwc1' arb' s0_1' wm0_1.1 wm1_1.1 wm2_1.1,
      (sAwRdy, sWr1, sBOut, (qv3 wm0_1.2.2.2.1 wm1_1.2.2.2.1 wm2_1.2.2.2.1, ()),
       (qv3 wm0_1.2.2.2.2.1 wm1_1.2.2.2.2.1 wm2_1.2.2.2.2.1, mrdy, ()), ())))
    (hD2 : r2 = (mkWrSt addr2' mwc2' arb' s0_2' wm0_2.1 wm1_2.1 wm2_2.1,
      (sAwRdy, sWr2, sBOut, (qv3 wm0_2.2.2.2.1 wm1_2.2.2.2.1 wm2_2.2.2.2.1, ()),
       (qv3 wm0_2.2.2.2.2.1 wm1_2.2.2.2.2.1 wm2_2.2.2.2.2.1, mrdy, ()), ())))
    (hAddrEq : addr1' = addr2') (hMwcEq : mwc1' = mwc2') (hS0Eq : s0_1' = s0_2')
    (hSWrEq : sWr1 = sWr2) (hM0 : WrMasterStepPubEq wm0_1 wm0_2)
    (hM1 : WrMasterStepPubEq wm1_1 wm1_2) (hM2 : WrMasterStepPubEq wm2_1 wm2_2)
    (hZ0 : qget(wm0_1.2.2.2.1 .valid) = 0#1 ∧ qget(wm0_1.2.2.2.2.1 .valid) = 0#1)
    (hZ1 : qget(wm1_1.2.2.2.1 .valid) = 0#1 ∧ qget(wm1_1.2.2.2.2.1 .valid) = 0#1)
    (hU' :
      (qget(addr1'.ctrl.mAvalid) = 1#1 → qget(addr1'.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
      (mwc1' = 1#1 →
        qget(addr1'.ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(addr1'.ctrl.mDecerr) = 0#1) ∧
      (qget(s0_1'.wSelectValid) = 1#1 → qget(s0_1'.wSelect) = AxiAperture.m2.toQ))
    (hUn0 : qget(wm0_1.1 .aw.mValid) = 0#1 ∧ qget(wm0_1.1 .w.main.valid) = 0#1 ∧
      qget(wm0_1.1 .w.temp.valid) = 0#1)
    (hUn1 : qget(wm1_1.1 .aw.mValid) = 0#1 ∧ qget(wm1_1.1 .w.main.valid) = 0#1 ∧
      qget(wm1_1.1 .w.temp.valid) = 0#1)
    (hCtrl : ∀ P : Prop,
      ((qget(addr1.ctrl.mAvalid) = 1#1 ∨ qget(addr1.ctrl.mRcValid) = 1#1) →
        qget(addr1.ctrl.state) = 1#1 ∧ qget(addr1.ctrl.sAready) = 0#1 ∧ P) →
      (qget(sAw₁.valid) = 1#1 → P) →
      (qget(addr1'.ctrl.mAvalid) = 1#1 ∨ qget(addr1'.ctrl.mRcValid) = 1#1) →
        qget(addr1'.ctrl.state) = 1#1 ∧ qget(addr1'.ctrl.sAready) = 0#1 ∧
        qget(addr1.ctrl.sAready) = 0#1 ∧ P) :
    CrossbarWrPubEq r1.1 r2.1 ∧ qget(r1.2 .sAwready) = qget(r2.2 .sAwready) ∧
    qget(r1.2 .sWready) = qget(r2.2 .sWready) ∧ qget(r1.2 .sB) = qget(r2.2 .sB) ∧
    qget(r1.2 .mWb.bready) = qget(r2.2 .mWb.bready) ∧
    (∀ i : Fin 3,
      qget((qvec3Get qget(r1.2 .mAw.ports) i) .valid) =
        qget((qvec3Get qget(r2.2 .mAw.ports) i) .valid) ∧
      (qget((qvec3Get qget(r1.2 .mAw.ports) i) .valid) = 1#1 →
        qvec3Get qget(r1.2 .mAw.ports) i = qvec3Get qget(r2.2 .mAw.ports) i) ∧
      qget((qvec3Get qget(r1.2 .mWb.w) i) .valid) =
        qget((qvec3Get qget(r2.2 .mWb.w) i) .valid) ∧
      (qget((qvec3Get qget(r1.2 .mWb.w) i) .valid) = 1#1 →
        AxiWPayPubEq qget((qvec3Get qget(r1.2 .mWb.w) i) .payload)
                     qget((qvec3Get qget(r2.2 .mWb.w) i) .payload))) ∧
    (∀ i : Fin 3, i.val < 2 →
      qget((qvec3Get qget(r1.2 .mAw.ports) i) .valid) = 0#1 ∧
      qget((qvec3Get qget(r1.2 .mWb.w) i) .valid) = 0#1) ∧
    ((qget(r1.1 .addr.ctrl.mAvalid) = 1#1 → qget(r1.1 .addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
     (qget(r1.1 .mWcValid) = 1#1 →
       qget(r1.1 .addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(r1.1 .addr.ctrl.mDecerr) = 0#1) ∧
     (qget(r1.1 .s0.wSelectValid) = 1#1 → qget(r1.1 .s0.wSelect) = AxiAperture.m2.toQ) ∧
     (∀ i : Fin 3, i.val < 2 →
       qget((qvec3Get qget(r1.1 .masters) i) .aw.mValid) = 0#1 ∧
       qget((qvec3Get qget(r1.1 .masters) i) .w.main.valid) = 0#1 ∧
       qget((qvec3Get qget(r1.1 .masters) i) .w.temp.valid) = 0#1)) ∧
    (∀ P : Prop,
      ((qget(addr1.ctrl.mAvalid) = 1#1 ∨ qget(addr1.ctrl.mRcValid) = 1#1) →
        qget(addr1.ctrl.state) = 1#1 ∧ qget(addr1.ctrl.sAready) = 0#1 ∧ P) →
      (qget(sAw₁.valid) = 1#1 → P) →
      (qget(r1.1 .addr.ctrl.mAvalid) = 1#1 ∨ qget(r1.1 .addr.ctrl.mRcValid) = 1#1) →
        qget(r1.1 .addr.ctrl.state) = 1#1 ∧ qget(r1.1 .addr.ctrl.sAready) = 0#1 ∧
        qget(addr1.ctrl.sAready) = 0#1 ∧ P) := by
  subst hD1 hD2
  refine ⟨⟨hAddrEq, hMwcEq, rfl, hS0Eq, fun ⟨k, hk⟩ => ?_⟩, rfl, hSWrEq, rfl, rfl,
    fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ hi => ?_, ⟨hU'.1, hU'.2.1, hU'.2.2, fun ⟨k, hk⟩ hi => ?_⟩, hCtrl⟩
  · match k, hk with | 0, _ => exact hM0.1 | 1, _ => exact hM1.1 | 2, _ => exact hM2.1
  · match k, hk with
    | 0, _ => exact ⟨hM0.2.2.2.1, hM0.2.2.2.2.1, hM0.2.2.2.2.2.1, hM0.2.2.2.2.2.2⟩
    | 1, _ => exact ⟨hM1.2.2.2.1, hM1.2.2.2.2.1, hM1.2.2.2.2.2.1, hM1.2.2.2.2.2.2⟩
    | 2, _ => exact ⟨hM2.2.2.2.1, hM2.2.2.2.2.1, hM2.2.2.2.2.2.1, hM2.2.2.2.2.2.2⟩
  · match k, hk with
    | 0, _ => exact hZ0 | 1, _ => exact hZ1
    | 2, _ => exact absurd hi (Nat.not_lt_of_ge (Nat.le_refl 2))
  · match k, hk with
    | 0, _ => exact hUn0 | 1, _ => exact hUn1
    | 2, _ => exact absurd hi (Nat.not_lt_of_ge (Nat.le_refl 2))

/-- Write-channel crossbar (`495` FF) 1-cycle data-independence (`rst = 0#1`):
preserves `CrossbarWrPubEq` and M0/M1 write-unused (`wrM01Unused`), emitting identical `sAwready`,
`sWready`, `sB`, `mWb.bready`, valid-gated `mAw`, valid-gated `mW.{strb, last}`, and `0#1`
valids on M0/M1 `mAw`/`mW`! -/
private theorem stepCrossbarWrFn_pubEq
    {wr₁ wr₂ : CrossbarWrState.qtype.interp} (hPub : CrossbarWrPubEq wr₁ wr₂)
    {sAw₁ sAw₂ : AxiSlaveAddrChan.qtype.interp} {sW₁ sW₂ : AxiWChan.qtype.interp}
    (sBready : BitVec 1) (mWr : AxiMasterWrInArray3.qtype.interp)
    (hAwV : qget(sAw₁.valid) = qget(sAw₂.valid))
    (hAwP : (qget(sAw₁.valid) = 1#1 ∨ qget(wr₁.addr.ctrl.mAvalid) = 1#1 ∨
             qget(wr₁.addr.ctrl.mRcValid) = 1#1) → sAw₁ = sAw₂)
    (hAwM2 : qget(sAw₁.valid) = 1#1 → InM2Addr qget(sAw₁.addr))
    (hWV : qget(sW₁.valid) = qget(sW₂.valid))
    (hWP : qget(sW₁.valid) = 1#1 → AxiWPayPubEq qget(sW₁.payload) qget(sW₂.payload))
    (hU :
      (qget(wr₁.addr.ctrl.mAvalid) = 1#1 → qget(wr₁.addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
      (qget(wr₁.mWcValid) = 1#1 →
        qget(wr₁.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(wr₁.addr.ctrl.mDecerr) = 0#1) ∧
      (qget(wr₁.s0.wSelectValid) = 1#1 → qget(wr₁.s0.wSelect) = AxiAperture.m2.toQ) ∧
      (∀ i : Fin 3, i.val < 2 →
        qget((qvec3Get qget(wr₁.masters) i) .aw.mValid) = 0#1 ∧
        qget((qvec3Get qget(wr₁.masters) i) .w.main.valid) = 0#1 ∧
        qget((qvec3Get qget(wr₁.masters) i) .w.temp.valid) = 0#1)) :
    let r₁ := stepCrossbarWrFn wr₁ 0#1 sAw₁ sW₁ sBready mWr
    let r₂ := stepCrossbarWrFn wr₂ 0#1 sAw₂ sW₂ sBready mWr
    CrossbarWrPubEq r₁.1 r₂.1 ∧
    qget(r₁.2 .sAwready) = qget(r₂.2 .sAwready) ∧
    qget(r₁.2 .sWready) = qget(r₂.2 .sWready) ∧
    qget(r₁.2 .sB) = qget(r₂.2 .sB) ∧
    qget(r₁.2 .mWb.bready) = qget(r₂.2 .mWb.bready) ∧
    (∀ i : Fin 3,
      qget((qvec3Get qget(r₁.2 .mAw.ports) i) .valid) =
        qget((qvec3Get qget(r₂.2 .mAw.ports) i) .valid) ∧
      (qget((qvec3Get qget(r₁.2 .mAw.ports) i) .valid) = 1#1 →
        qvec3Get qget(r₁.2 .mAw.ports) i = qvec3Get qget(r₂.2 .mAw.ports) i) ∧
      qget((qvec3Get qget(r₁.2 .mWb.w) i) .valid) =
        qget((qvec3Get qget(r₂.2 .mWb.w) i) .valid) ∧
      (qget((qvec3Get qget(r₁.2 .mWb.w) i) .valid) = 1#1 →
        AxiWPayPubEq qget((qvec3Get qget(r₁.2 .mWb.w) i) .payload)
                     qget((qvec3Get qget(r₂.2 .mWb.w) i) .payload))) ∧
    (∀ i : Fin 3, i.val < 2 →
      qget((qvec3Get qget(r₁.2 .mAw.ports) i) .valid) = 0#1 ∧
      qget((qvec3Get qget(r₁.2 .mWb.w) i) .valid) = 0#1) ∧
    ((qget(r₁.1 .addr.ctrl.mAvalid) = 1#1 → qget(r₁.1 .addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
     (qget(r₁.1 .mWcValid) = 1#1 →
       qget(r₁.1 .addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(r₁.1 .addr.ctrl.mDecerr) = 0#1) ∧
     (qget(r₁.1 .s0.wSelectValid) = 1#1 → qget(r₁.1 .s0.wSelect) = AxiAperture.m2.toQ) ∧
     (∀ i : Fin 3, i.val < 2 →
       qget((qvec3Get qget(r₁.1 .masters) i) .aw.mValid) = 0#1 ∧
       qget((qvec3Get qget(r₁.1 .masters) i) .w.main.valid) = 0#1 ∧
       qget((qvec3Get qget(r₁.1 .masters) i) .w.temp.valid) = 0#1)) ∧
    (∀ P : Prop,
      ((qget(wr₁.addr.ctrl.mAvalid) = 1#1 ∨ qget(wr₁.addr.ctrl.mRcValid) = 1#1) →
        qget(wr₁.addr.ctrl.state) = 1#1 ∧ qget(wr₁.addr.ctrl.sAready) = 0#1 ∧ P) →
      (qget(sAw₁.valid) = 1#1 → P) →
      (qget(r₁.1 .addr.ctrl.mAvalid) = 1#1 ∨ qget(r₁.1 .addr.ctrl.mRcValid) = 1#1) →
        qget(r₁.1 .addr.ctrl.state) = 1#1 ∧ qget(r₁.1 .addr.ctrl.sAready) = 0#1 ∧
        qget(wr₁.addr.ctrl.sAready) = 0#1 ∧ P) := by
  rcases wr₁ with ⟨addr1, mwc1, ⟨bg1, bgv1, bge1, bmk1, ⟨⟩⟩,
                   ⟨s0ws1, s0wd1, s0wv1, s0bid1, s0bv1, ⟨⟩⟩, ms1, ⟨⟩⟩
  rcases wr₂ with ⟨addr2, mwc2, ⟨bg2, bgv2, bge2, bmk2, ⟨⟩⟩,
                   ⟨s0ws2, s0wd2, s0wv2, s0bid2, s0bv2, ⟨⟩⟩, ms2, ⟨⟩⟩
  rcases mWr with ⟨ps, ⟨⟩⟩
  rcases hPub with ⟨hAddr, hMwc, hArb, hS0, hMs⟩
  rcases hU with ⟨hUMa, hUMwc, hUWs, hUMs⟩
  dsimp only [QPath.get, QType.structGetAt] at hAddr hMwc hArb hS0 hMs hUMs
  injection hArb with hBg hArb; injection hArb with hBgv hArb
  injection hArb with hBge hArb; injection hArb with hBmk _
  injection hS0 with hWs hS0; injection hS0 with hWd hS0
  injection hS0 with hWv hS0; injection hS0 with hBid hS0; injection hS0 with hBv _
  subst hAddr hMwc hBg hBgv hBge hBmk hWs hWd hWv hBid hBv
  let m0_1 := qvec3Get ms1 ⟨0, by decide⟩; let m1_1 := qvec3Get ms1 ⟨1, by decide⟩
  let m2_1 := qvec3Get ms1 ⟨2, by decide⟩; let m0_2 := qvec3Get ms2 ⟨0, by decide⟩
  let m1_2 := qvec3Get ms2 ⟨1, by decide⟩; let m2_2 := qvec3Get ms2 ⟨2, by decide⟩
  let p0 := qvec3Get ps ⟨0, by decide⟩; let p1 := qvec3Get ps ⟨1, by decide⟩
  let p2 := qvec3Get ps ⟨2, by decide⟩
  have hSAwOf : ∀ b : BitVec 1, (qget(addr1.ctrl.mAvalid) &&& b) = 1#1 → sAw₁ = sAw₂ := by
    intro b h; rcases bv1_cases qget(addr1.ctrl.mAvalid) with h0 | h1
    · rw [h0, bv1_and_z_l] at h; exact absurd h (by decide)
    · exact hAwP (Or.inr (Or.inl h1))
  have hSWOf : ∀ b : BitVec 1,
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& b) = 1#1 →
        AxiWPayPubEq qget(sW₁.payload) qget(sW₂.payload) := fun b h => by
    rcases bv1_cases qget(sW₁.valid) with h0 | h1
    · rw [h0, bv1_and_z_l, bv1_and_z_l] at h; exact absurd h (by decide)
    · exact hWP h1
  let mSel : BitVec 2 := qget(addr1.ctrl.mSelect); let ws2 : BitVec 2 := s0ws1
  let wFwd1 : BitVec 1 := qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1))
  let wFwd2 : BitVec 1 := qget(sW₂.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1))
  have hwFwd : wFwd1 = wFwd2 := by dsimp only [wFwd1, wFwd2]; rw [hWV]
  let fire : BitVec 1 := bgv1 &&& sBready
  let mRdy0 := fire &&& BitVec.ofBool (bge1 == 0#2)
  let mRdy1 := fire &&& BitVec.ofBool (bge1 == 1#2)
  let mRdy2 := fire &&& BitVec.ofBool (bge1 == 2#2)
  let wm0_1 := wrMasterEval (m0_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
    (wFwd1 &&& BitVec.ofBool (ws2 == 0#2)) mRdy0 qget(p0.awready) qget(p0.wready) qget(p0.bvalid))
  let wm1_1 := wrMasterEval (m1_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
    (wFwd1 &&& BitVec.ofBool (ws2 == 1#2)) mRdy1 qget(p1.awready) qget(p1.wready) qget(p1.bvalid))
  let wm2_1 := wrMasterEval (m2_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
    (wFwd1 &&& BitVec.ofBool (ws2 == 2#2)) mRdy2 qget(p2.awready) qget(p2.wready) qget(p2.bvalid))
  let wm0_2 := wrMasterEval (m0_2, mkWrIn 0#1 sAw₂ qget(sW₂.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
    (wFwd2 &&& BitVec.ofBool (ws2 == 0#2)) mRdy0 qget(p0.awready) qget(p0.wready) qget(p0.bvalid))
  let wm1_2 := wrMasterEval (m1_2, mkWrIn 0#1 sAw₂ qget(sW₂.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
    (wFwd2 &&& BitVec.ofBool (ws2 == 1#2)) mRdy1 qget(p1.awready) qget(p1.wready) qget(p1.bvalid))
  let wm2_2 := wrMasterEval (m2_2, mkWrIn 0#1 sAw₂ qget(sW₂.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
    (wFwd2 &&& BitVec.ofBool (ws2 == 2#2)) mRdy2 qget(p2.awready) qget(p2.wready) qget(p2.bvalid))
  have hAw0Z : (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2)) = 0#1 := by
    rcases bv1_cases qget(addr1.ctrl.mAvalid) with h0 | h1
    · rw [h0, bv1_and_z_l]
    · have hm : mSel = AxiAperture.m2.toQ := hUMa h1; rw [h1, hm]; decide
  have hAw1Z : (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2)) = 0#1 := by
    rcases bv1_cases qget(addr1.ctrl.mAvalid) with h0 | h1
    · rw [h0, bv1_and_z_l]
    · have hm : mSel = AxiAperture.m2.toQ := hUMa h1; rw [h1, hm]; decide
  have hW0Z : (wFwd1 &&& BitVec.ofBool (ws2 == 0#2)) = 0#1 := by
    dsimp only [wFwd1]; rcases bv1_cases s0wv1 with h0 | h1
    · rw [h0, bv1_and_z_l, bv1_and_z_r, bv1_and_z_l]
    · have hw : ws2 = 2#2 := hUWs h1
      rw [hw, show BitVec.ofBool ((2#2 : BitVec 2) == 0#2) = 0#1 by decide, bv1_and_z_r]
  have hW1Z : (wFwd1 &&& BitVec.ofBool (ws2 == 1#2)) = 0#1 := by
    dsimp only [wFwd1]; rcases bv1_cases s0wv1 with h0 | h1
    · rw [h0, bv1_and_z_l, bv1_and_z_r, bv1_and_z_l]
    · have hw : ws2 = 2#2 := hUWs h1
      rw [hw, show BitVec.ofBool ((2#2 : BitVec 2) == 1#2) = 0#1 by decide, bv1_and_z_r]
  have hM0 := wrMasterEval_pubEq_w (hMs ⟨0, by decide⟩) 0#1 sAw₁ sAw₂
    qget(sW₁.payload) qget(sW₂.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
    (wFwd1 &&& BitVec.ofBool (ws2 == 0#2)) (wFwd2 &&& BitVec.ofBool (ws2 == 0#2)) mRdy0
    qget(p0.awready) qget(p0.wready) qget(p0.bvalid) (congrArg (· &&& _) hwFwd) (hSAwOf _) (hSWOf _)
  have hM1 := wrMasterEval_pubEq_w (hMs ⟨1, by decide⟩) 0#1 sAw₁ sAw₂
    qget(sW₁.payload) qget(sW₂.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
    (wFwd1 &&& BitVec.ofBool (ws2 == 1#2)) (wFwd2 &&& BitVec.ofBool (ws2 == 1#2)) mRdy1
    qget(p1.awready) qget(p1.wready) qget(p1.bvalid) (congrArg (· &&& _) hwFwd) (hSAwOf _) (hSWOf _)
  have hM2 := wrMasterEval_pubEq_w (hMs ⟨2, by decide⟩) 0#1 sAw₁ sAw₂
    qget(sW₁.payload) qget(sW₂.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
    (wFwd1 &&& BitVec.ofBool (ws2 == 2#2)) (wFwd2 &&& BitVec.ofBool (ws2 == 2#2)) mRdy2
    qget(p2.awready) qget(p2.wready) qget(p2.bvalid) (congrArg (· &&& _) hwFwd) (hSAwOf _) (hSWOf _)
  have hU0 := hUMs ⟨0, by decide⟩ (by decide); have hU1 := hUMs ⟨1, by decide⟩ (by decide)
  have hUn0 : qget(wm0_1.1 .aw.mValid) = 0#1 ∧ qget(wm0_1.1 .w.main.valid) = 0#1 ∧
      qget(wm0_1.1 .w.temp.valid) = 0#1 := by
    dsimp only [wm0_1]; rw [hAw0Z, hW0Z]
    exact wrMasterEval_unused_pres m0_1 0#1 sAw₁ qget(sW₁.payload) mRdy0
      qget(p0.awready) qget(p0.wready) qget(p0.bvalid) hU0.1 hU0.2.1 hU0.2.2
  have hUn1 : qget(wm1_1.1 .aw.mValid) = 0#1 ∧ qget(wm1_1.1 .w.main.valid) = 0#1 ∧
      qget(wm1_1.1 .w.temp.valid) = 0#1 := by
    dsimp only [wm1_1]; rw [hAw1Z, hW1Z]
    exact wrMasterEval_unused_pres m1_1 0#1 sAw₁ qget(sW₁.payload) mRdy1
      qget(p1.awready) qget(p1.wready) qget(p1.bvalid) hU1.1 hU1.2.1 hU1.2.2
  let sWready1 := s0wd1 ||| (qMux3 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
    (.var ws2) (.var wm0_1.2.2.1) (.var wm1_1.2.2.1) (.var wm2_1.2.2.1)).interp
  let sWready2 := s0wd1 ||| (qMux3 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
    (.var ws2) (.var wm0_2.2.2.1) (.var wm1_2.2.2.1) (.var wm2_2.2.2.1)).interp
  have hSWrEq : sWready1 = sWready2 := by
    dsimp only [sWready1, sWready2]; rw [hM0.2.2.1, hM1.2.2.1, hM2.2.2.1]
  let addrMReady1 := (qMux3 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
    (.var mSel) (.var wm0_1.2.1) (.var wm1_1.2.1) (.var wm2_1.2.1)).interp
  let addrMReady2 := (qMux3 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
    (.var mSel) (.var wm0_2.2.1) (.var wm1_2.2.1) (.var wm2_2.2.1)).interp
  have hAMREq : addrMReady1 = addrMReady2 := by
    dsimp only [addrMReady1, addrMReady2]; rw [hM0.2.1, hM1.2.1, hM2.2.1]
  let selId := (qMux4 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
    (.var bge1) (.var qget(p0.bid)) (.var qget(p1.bid)) (.var qget(p2.bid)) (.var s0bid1)).interp
  let selVal := bgv1 &&& (qMux4 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
    (.var bge1) (.var qget(p0.bvalid)) (.var qget(p1.bvalid)) (.var qget(p2.bvalid))
    (.var s0bv1)).interp
  let addrRes1 := addrRouterEval 0#1 qget(sAw₁.id) (qget(sAw₁.addr).extractLsb' 28 4)
    qget(sAw₁.valid) addrMReady1 (mwc1 &&& s0wv1) (BitVec.ofBool (s0bv1 == 0#1))
    selId (selVal &&& sBready) addr1
  let addrRes2 := addrRouterEval 0#1 qget(sAw₂.id) (qget(sAw₂.addr).extractLsb' 28 4)
    qget(sAw₂.valid) addrMReady2 (mwc1 &&& s0wv1) (BitVec.ofBool (s0bv1 == 0#1))
    selId (selVal &&& sBready) addr1
  have hAddrResEq : addrRes1 = addrRes2 := by
    dsimp only [addrRes1, addrRes2]; rw [← hAMREq, ← hAwV]
    exact addrRouterEval_pubEq 0#1 qget(sAw₁.id) qget(sAw₂.id)
      (qget(sAw₁.addr).extractLsb' 28 4) (qget(sAw₂.addr).extractLsb' 28 4)
      qget(sAw₁.valid) _ _ _ _ _ addr1 fun hv => by rw [hAwP (Or.inl hv)]; exact ⟨rfl, rfl⟩
  have hWrM2 := addrRouterEval_wrM2 qget(sAw₁.id) (qget(sAw₁.addr).extractLsb' 28 4)
    qget(sAw₁.valid) addrMReady1 (mwc1 &&& s0wv1) (BitVec.ofBool (s0bv1 == 0#1))
    selId (selVal &&& sBready) addr1
    (fun hv => by have hm := hAwM2 hv; exact m2Aperture_routes_m2 qget(sAw₁.addr) hm.1 hm.2) hUMa
  have hD1 := eq_trans_congr2 (fun ms p => stepCrossbarWrFn (addr1, mwc1,
      (bg1, bgv1, bge1, bmk1, ()), (s0ws1, s0wd1, s0wv1, s0bid1, s0bv1, ()), ms, ())
      0#1 sAw₁ sW₁ sBready (p, ())) (qvec3_eq ms1) (qvec3_eq ps)
    (stepCrossbarWrFn_decompose addr1 mwc1 bg1 bgv1 bge1 bmk1 s0ws1 s0wd1 s0wv1 s0bid1 s0bv1
      m0_1 m1_1 m2_1 0#1 sAw₁ sW₁ sBready p0 p1 p2)
  have hD2 := eq_trans_congr2 (fun ms p => stepCrossbarWrFn (addr1, mwc1,
      (bg1, bgv1, bge1, bmk1, ()), (s0ws1, s0wd1, s0wv1, s0bid1, s0bv1, ()), ms, ())
      0#1 sAw₂ sW₂ sBready (p, ())) (qvec3_eq ms2) (qvec3_eq ps)
    (stepCrossbarWrFn_decompose addr1 mwc1 bg1 bgv1 bge1 bmk1 s0ws1 s0wd1 s0wv1 s0bid1 s0bv1
      m0_2 m1_2 m2_2 0#1 sAw₂ sW₂ sBready p0 p1 p2)
  refine stepCrossbarWr_assemble
    (addr1' := addrRes1.1) (addr2' := addrRes2.1)
    (wm0_1 := wm0_1) (wm1_1 := wm1_1) (wm2_1 := wm2_1)
    (wm0_2 := wm0_2) (wm1_2 := wm1_2) (wm2_2 := wm2_2)
    (sWr1 := sWready1) (sWr2 := sWready2) hD1 hD2
    (congrArg Prod.fst hAddrResEq) ?_ ?_ hSWrEq hM0 hM1 hM2
    ⟨hU0.1, hU0.2.1⟩ ⟨hU1.1, hU1.2.1⟩ ⟨hWrM2.1, ?_, ?_⟩ hUn0 hUn1
    (fun P hCur hNew => addrRouterEval_ctrlInv qget(sAw₁.id) (qget(sAw₁.addr).extractLsb' 28 4)
      qget(sAw₁.valid) addrMReady1 (mwc1 &&& s0wv1) (BitVec.ofBool (s0bv1 == 0#1))
      selId (selVal &&& sBready) addr1 hCur hNew)
  · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [congrArg Prod.snd hAddrResEq]
  · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hWBeatEq :
        (qget(sW₁.valid) &&& (sWready1 &&& qget(sW₁.payload.last))) =
        (qget(sW₂.valid) &&& (sWready2 &&& qget(sW₂.payload.last))) := by
      rw [← hWV, ← hSWrEq]
      rcases bv1_cases qget(sW₁.valid) with h0 | h1
      · rw [h0, bv1_and_z_l, bv1_and_z_l]
      · have hl : qget(sW₁.payload.last) = qget(sW₂.payload.last) := (hWP h1).2
        rw [h1, hl]
    have hDecBidEq :
        (if (BitVec.ofBool (s0bv1 == 0#1) &&& qget(addr1.ctrl.mRcValid) != 0#1) = true
         then qget(sAw₁.id) else s0bid1) =
        (if (BitVec.ofBool (s0bv1 == 0#1) &&& qget(addr1.ctrl.mRcValid) != 0#1) = true
         then qget(sAw₂.id) else s0bid1) := by
      rcases bv1_cases qget(addr1.ctrl.mRcValid) with h0 | h1
      · simp only [h0, bv1_and_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
      · rw [hAwP (Or.inr (Or.inr h1))]
    rw [hWBeatEq, hDecBidEq]
  · intro hMwc'
    simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      at hMwc'
    by_cases hSt : (addrRes1.2 != 0#1) = true
    · exact hWrM2.2.1 (bv1_eq_one_of_ne_zero hSt)
    · rw [ite_eq_right hSt] at hMwc'
      rcases bv1_cases mwc1 with rfl | rfl
      · simp only [bv1_and_z_l] at hMwc'; exact absurd hMwc' (by decide)
      · have hm := hUMwc rfl; exact hWrM2.2.2 hm.1 hm.2
  · intro hWs'
    simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      at hWs' ⊢
    dsimp only [QPath.get, QType.structGetAt] at hWs' ⊢
    by_cases hLd : ((mwc1 &&& BitVec.ofBool (s0wv1 == 0#1)) != 0#1) = true
    · simp only [hLd, ↓reduceIte]
      rcases bv1_cases mwc1 with rfl | rfl
      · simp only [bv1_and_z_l] at hLd; cases hLd
      · exact (hUMwc rfl).1
    · simp only [hLd, Bool.false_eq_true, ↓reduceIte] at hWs' ⊢
      rcases bv1_cases s0wv1 with rfl | rfl
      · rw [bv1_and_z_l] at hWs'; exact absurd hWs' (by decide)
      · exact hUWs rfl

private theorem addrToAdapter_valid (c : AxiAddrChan.qtype.interp) :
    qget((addrToAdapter (var := QType.interp) (fn := QType.interpFn) (.var c)).interp .valid) =
      qget(c.valid) := rfl

private theorem wToAdapter_valid (c : AxiWChan.qtype.interp) :
    qget((wToAdapter (var := QType.interp) (fn := QType.interpFn) (.var c)).interp .valid) =
      qget(c.valid) := rfl

private theorem qvec3_getD_soc {α : Type} (d : α) (v : QVec α 3) :
    v.getD d (0#2).toNat = qvec3Get v ⟨0, by decide⟩ ∧
    v.getD d (1#2).toNat = qvec3Get v ⟨1, by decide⟩ ∧
    v.getD d (2#2).toNat = qvec3Get v ⟨2, by decide⟩ := by
  match v with | .cons _ (.cons _ (.cons _ .nil)) => exact ⟨rfl, rfl, rfl⟩

private theorem addrToAdapter_eq_var (c : QExpr QType.interp QType.interpFn AxiAddrChan.qtype) :
    (addrToAdapter (var := QType.interp) (fn := QType.interpFn) c).interp =
    (addrToAdapter (var := QType.interp) (fn := QType.interpFn) (.var c.interp)).interp := rfl

private theorem wToAdapter_eq_var (c : QExpr QType.interp QType.interpFn AxiWChan.qtype) :
    (wToAdapter (var := QType.interp) (fn := QType.interpFn) c).interp =
    (wToAdapter (var := QType.interp) (fn := QType.interpFn) (.var c.interp)).interp := rfl

private theorem mkMboxRamCmd_eq_var
    (fifo : QExpr QType.interp QType.interpFn Mailbox.SyncFifoState.qtype)
    (we re : QExpr QType.interp QType.interpFn .bool)
    (wdata : QExpr QType.interp QType.interpFn (.bits 32)) :
    (mkMboxRamCmd (var := QType.interp) (fn := QType.interpFn) fifo we re wdata).interp =
    (mkMboxRamCmd (var := QType.interp) (fn := QType.interpFn)
      (.var fifo.interp) (.var we.interp) (.var re.interp) (.var wdata.interp)).interp := rfl

private abbrev NonCbCoreFn : Type :=
  AxiAxilAdapterState.qtype.interp → AxiAxilAdapterState.qtype.interp →
  SramWrappers.FdreState.qtype.interp →
  (SramWrappers.RamObsState SramWrappers.geom1024x32.dataW).interp →
  (SramWrappers.RamObsState SramWrappers.geom1024x32.dataW).interp →
  CsrSubsys.CsrSubsysState.interp →
  SocClockTicks.qtype.interp → BitVec 1 → CramAxiSoc.AxiLiteRsp.qtype.interp →
  BitVec 1 → BitVec 1 → BitVec 1 → (QType.array (.bits 16) 20).interp →
  SocExtMboxIn.qtype.interp → SocCoreUserExtIn.qtype.interp → BitVec 8 → BitVec 1 →
  SocIdleExtIn.qtype.interp → MboxSramExtIn.qtype.interp →
  BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 →
  CsrSubsys.CsrSubsysOut.qtype.interp × SramWrappers.FdreState.qtype.interp ×
  (SramWrappers.RamObsState SramWrappers.geom1024x32.dataW).interp ×
  (SramWrappers.RamObsState SramWrappers.geom1024x32.dataW).interp ×
  CsrSubsys.CsrSubsysState.interp × BitVec 32 × BitVec 1 × BitVec 1 × BitVec 32 ×
  (SramWrappers.RamOut SramWrappers.geom1024x32).interp ×
  (SramWrappers.RamOut SramWrappers.geom1024x32).interp

private abbrev mkAdInOfCb (i : Fin 3) (cbo : CrossbarOut.qtype.interp)
    (awr wr : BitVec 1) (b : AxiLiteB.qtype.interp) (arr : BitVec 1) (r : AxiLiteR.qtype.interp) :
    AxiAxilAdapterIn.qtype.interp :=
  (0#1,
   (addrToAdapter (var := QType.interp) (fn := QType.interpFn)
     (.var (qvec3Get qget(cbo.mAw.ports) i))).interp,
   (wToAdapter (var := QType.interp) (fn := QType.interpFn)
     (.var (qvec3Get qget(cbo.mWb.w) i))).interp,
   qvec3Get qget(cbo.mWb.bready) i,
   (addrToAdapter (var := QType.interp) (fn := QType.interpFn)
     (.var (qvec3Get qget(cbo.mAr.ports) i))).interp,
   qvec3Get qget(cbo.mRready) i, awr, wr, b, arr, r, ())

private theorem mkAdInOfCb_projs (i : Fin 3) (cbo : CrossbarOut.qtype.interp)
    (awr wr : BitVec 1) (b : AxiLiteB.qtype.interp) (arr : BitVec 1) (r : AxiLiteR.qtype.interp) :
    let _m := mkAdInOfCb i cbo awr wr b arr r
    qget(_m.rst) = 0#1 ∧
    qget(_m.sAw.valid) = qget((qvec3Get qget(cbo.mAw.ports) i) .valid) ∧
    qget(_m.sW.valid) = qget((qvec3Get qget(cbo.mWb.w) i) .valid) ∧
    qget(_m.sBready) = qvec3Get qget(cbo.mWb.bready) i ∧
    qget(_m.sAr.valid) = qget((qvec3Get qget(cbo.mAr.ports) i) .valid) ∧
    qget(_m.sAr) = (addrToAdapter (var := QType.interp) (fn := QType.interpFn)
      (.var (qvec3Get qget(cbo.mAr.ports) i))).interp ∧
    qget(_m.sRready) = qvec3Get qget(cbo.mRready) i ∧
    qget(_m.mAwready) = awr ∧ qget(_m.mWready) = wr ∧ qget(_m.mB) = b ∧
    qget(_m.mArready) = arr ∧ qget(_m.mR) = r :=
  ⟨rfl, addrToAdapter_valid _, wToAdapter_valid _, rfl, addrToAdapter_valid _, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl⟩

private abbrev RamFnT : Type :=
  (SramWrappers.RamObsState SramWrappers.geom1024x32.dataW).interp ×
    (SramWrappers.RamIn SramWrappers.geom1024x32).interp →
  (SramWrappers.RamObsState SramWrappers.geom1024x32.dataW).interp ×
    (SramWrappers.RamOut SramWrappers.geom1024x32).interp
private abbrev CsrFnT : Type :=
  CsrSubsys.CsrSubsysState.interp × CsrSubsys.CsrSubsysIn.qtype.interp →
  CsrSubsys.CsrSubsysState.interp × CsrSubsys.CsrSubsysOut.qtype.interp
private abbrev FdFnT : Type :=
  SramWrappers.FdreState.qtype.interp × SramWrappers.FdreIn.qtype.interp →
  SramWrappers.FdreState.qtype.interp × BitVec 1
private abbrev BrFnT : Type :=
  CsrBus.CsrBridgeStepIn.qtype.interp → CsrBus.CsrBridgeStepOut.qtype.interp

private noncomputable def nonCbCoreStep (ramFn : RamFnT) (csrFn : CsrFnT) (fdFn : FdFnT)
    (fd0 : SramWrappers.FdreState.qtype.interp)
    (ms0 ms1 : (SramWrappers.RamObsState SramWrappers.geom1024x32.dataW).interp)
    (csr0 : CsrSubsys.CsrSubsysState.interp) (tkNeg jTr : BitVec 1) (trim : BitVec 8)
    (ram0In ram1In : (SramWrappers.RamIn SramWrappers.geom1024x32).interp)
    (csrIn : CsrSubsys.CsrSubsysIn.qtype.interp) :=
  let ram0Pair := ramFn (ms0, ram0In); let ram1Pair := ramFn (ms1, ram1In)
  let csrPair := csrFn (csr0, csrIn)
  let fdRun := (fdFn (fd0, (0#1, qget(csrPair.2 .coreuserProtectCe), 1#1, ()))).1
  let ms0Nxt := if (tkNeg != 0#1) = true then ram0Pair.1 else ms0
  let ms1Nxt := if (tkNeg != 0#1) = true then ram1Pair.1 else ms1
  let cpuIrq := BitVec.cast (Nat.add_comm 1 ((24 + 6) + 1))
    (0#1 ++ BitVec.cast (Nat.add_comm 1 (24 + 6))
      (qget(csrPair.2 .extIrq30) ++ BitVec.cast (Nat.add_comm 6 24)
        (0#6 ++ qget(csrPair.2 .extIrq23_0))))
  let extRst := BitVec.cast (Nat.add_comm 10 (14 + 8))
    (0x180#10 ++ BitVec.cast (Nat.add_comm 8 14) (trim ++ 0#14))
  (csrPair.2, fdRun, ms0Nxt, ms1Nxt, csrPair.1, cpuIrq, qget(csrPair.2 .vexReset),
   BitVec.ofBool (jTr == 0#1), extRst, ram0Pair.2, ram1Pair.2)

private abbrev csrBusInExpr (ad1Out : AxiAxilAdapterOut.qtype.interp) :
    CsrBus.CsrBusCore.qtype.interp :=
  (qget(ad1Out.mAw.valid), qget(ad1Out.mW.valid), qget(ad1Out.mBready),
   qget(ad1Out.mAr.valid), qget(ad1Out.mRready),
   qget(ad1Out.mAw.addr).extractLsb' 2 30, qget(ad1Out.mAr.addr).extractLsb' 2 30,
   qget(ad1Out.mW.strb), qget(ad1Out.mW.data), ())

private abbrev txCmdExpr (csr0 : CsrSubsys.CsrSubsysState.interp)
    (brPre : CsrBus.CsrBridgeStepOut.qtype.interp) (eMb : SocExtMboxIn.qtype.interp) :
    MboxRamCmd.interp :=
  (mkMboxRamCmd (var := QType.interp) (fn := QType.interpFn)
    (.var qget(csr0.mailbox.mailbox.txFifo))
    (.var (qget(csr0.mailbox.mailbox.endpoint.csr.wdata.re) &&&
      (BitVec.ofBool (BitVec.ofBool (qget(csr0.mailbox.mailbox.txFifo.level) == 1024#11) == 0#1) &&&
      BitVec.ofBool (qget(csr0.mailbox.mailbox.endpoint.fsm.abortInProgress) == 0#1))))
    (.var (BitVec.ofBool (BitVec.ofBool
        (qget(csr0.mailbox.mailbox.txFifo.level) == 0#11) == 0#1) &&&
      (BitVec.ofBool (qget(csr0.mailbox.mailbox.txFifo.readable) == 0#1) |||
        (if (qget(csr0.mailbox.mailbox.loopback) != 0#1) = true then
          (CsrBus.csrHitRe (var := QType.interp) (fn := QType.interpFn)
            (.var qget(brPre.txn)) AddrMap.bankMbClient Mailbox.offRdata).interp
         else qget(eMb.rReady)))))
    (.var qget(csr0.mailbox.mailbox.endpoint.csr.wdata.storage))).interp

private abbrev rxCmdExpr (csr0 : CsrSubsys.CsrSubsysState.interp)
    (brPre : CsrBus.CsrBridgeStepOut.qtype.interp) (eMb : SocExtMboxIn.qtype.interp) :
    MboxRamCmd.interp :=
  (mkMboxRamCmd (var := QType.interp) (fn := QType.interpFn)
    (.var qget(csr0.mailbox.mailbox.rxFifo))
    (.var ((BitVec.ofBool (BitVec.ofBool (qget(csr0.mailbox.mailbox.rxFifo.level) == 1024#11) ==
      0#1) &&&
      (if (qget(csr0.mailbox.mailbox.loopback) != 0#1) = true then
        (qget(csr0.mailbox.mbClient.endpoint.csr.wdata.re) ||| qget(csr0.mailbox.mbClient.wPending))
       else qget(eMb.wValid))) &&&
      BitVec.ofBool (qget(csr0.mailbox.mailbox.endpoint.fsm.abortInProgress) == 0#1)))
    (.var (BitVec.ofBool (BitVec.ofBool
        (qget(csr0.mailbox.mailbox.rxFifo.level) == 0#11) == 0#1) &&&
      (BitVec.ofBool (qget(csr0.mailbox.mailbox.rxFifo.readable) == 0#1) |||
        (CsrBus.csrHitRe (var := QType.interp) (fn := QType.interpFn)
          (.var qget(brPre.txn)) AddrMap.bankMailbox Mailbox.offRdata).interp)))
    (.var (if (qget(csr0.mailbox.mailbox.loopback) != 0#1) = true then
      qget(csr0.mailbox.mbClient.endpoint.csr.wdata.storage) else qget(eMb.wDat)))).interp

private abbrev ram0InExpr (tkNeg : BitVec 1) (mbSr : MboxSramExtIn.qtype.interp)
    (txCmd : MboxRamCmd.interp) : (SramWrappers.RamIn SramWrappers.geom1024x32).interp :=
  (tkNeg, 0#1, qget(mbSr.aclk), txCmd, qget(mbSr.sramTrm),
   (qget(mbSr.rbif0Ramclk), qget(mbSr.rbif0.ramcen), qget(mbSr.rbif0.ramaddr), 0#32, 0#1, 0#32, ()),
   (qget(mbSr.rbif0Ramclkb), qget(mbSr.rbif0.ramcenb), qget(mbSr.rbif0.ramaddrb),
    qget(mbSr.rbif0.ramwenb), 0#1, qget(mbSr.rbif0.ramwdatab), ()),
   qget(mbSr.rbif0.ramtrm), qget(mbSr.cmBist), qget(mbSr.cmAtpg), qget(mbSr.bbOutQa0), ())

private abbrev ram1InExpr (tkNeg : BitVec 1) (mbSr : MboxSramExtIn.qtype.interp)
    (rxCmd : MboxRamCmd.interp) : (SramWrappers.RamIn SramWrappers.geom1024x32).interp :=
  (tkNeg, 0#1, qget(mbSr.aclk), rxCmd, qget(mbSr.sramTrm),
   (qget(mbSr.rbif0Ramclk), qget(mbSr.rbif1.ramcen), qget(mbSr.rbif1.ramaddr), 0#32, 0#1, 0#32, ()),
   (qget(mbSr.rbif0Ramclkb), qget(mbSr.rbif1.ramcenb), qget(mbSr.rbif1.ramaddrb),
    qget(mbSr.rbif1.ramwenb), 0#1, qget(mbSr.rbif1.ramwdatab), ()),
   qget(mbSr.rbif1.ramtrm), qget(mbSr.cmBist), qget(mbSr.cmAtpg), qget(mbSr.bbOutQa1), ())

private abbrev idleMonInExpr (idle : SocIdleExtIn.qtype.interp)
    (ad0Out : AxiAxilAdapterOut.qtype.interp) (pRsp : CramAxiSoc.AxiLiteRsp.qtype.interp)
    (ar2V rr2 aw2V w2V br2 m2Wb m2Rv m2Rl : BitVec 1) : CsrSubsys.CsrIdleMonIn.qtype.interp :=
  (qget(idle.wfiActive),
   (qget(idle.ibusArValid), qget(idle.ibusRValid), qget(idle.ibusRReady), qget(idle.ibusRLast), ()),
   (ar2V, m2Rv, rr2, m2Rl, ()), (aw2V, w2V, m2Wb, br2, ()),
   (qget(ad0Out.mAr.valid), qget(pRsp.r.valid), qget(ad0Out.mRready), ()),
   (qget(ad0Out.mAw.valid), qget(ad0Out.mW.valid), qget(pRsp.b.valid), qget(ad0Out.mBready), ()),
   ())

private noncomputable def nonCbCoreAbs (ramFn : RamFnT) (csrFn : CsrFnT) (fdFn : FdFnT)
    (brFn : BrFnT)
    (ad0 ad1 : AxiAxilAdapterState.qtype.interp) (fd0 : SramWrappers.FdreState.qtype.interp)
    (ms0 ms1 : (SramWrappers.RamObsState SramWrappers.geom1024x32.dataW).interp)
    (csr0 : CsrSubsys.CsrSubsysState.interp) (tks : SocClockTicks.qtype.interp) (jTr : BitVec 1)
    (pRsp : CramAxiSoc.AxiLiteRsp.qtype.interp) (m2Wb m2Rv m2Rl : BitVec 1)
    (irq : (QType.array (.bits 16) 20).interp) (eMb : SocExtMboxIn.qtype.interp)
    (cuE : SocCoreUserExtIn.qtype.interp) (trim : BitVec 8) (dbgO : BitVec 1)
    (idle : SocIdleExtIn.qtype.interp) (mbSr : MboxSramExtIn.qtype.interp)
    (ar2V rr2 aw2V w2V br2 : BitVec 1) :=
  let ad0Out := (adapterCombOut (var := QType.interp) (fn := QType.interpFn) (.var ad0)).interp
  let ad1Out := (adapterCombOut (var := QType.interp) (fn := QType.interpFn) (.var ad1)).interp
  let csrBusIn := csrBusInExpr ad1Out
  let brPre := brFn (0#1, qget(csr0.bridge), csrBusIn, 0#32, ())
  let ram0In := ram0InExpr qget(tks.tickAclkNeg) mbSr (txCmdExpr csr0 brPre eMb)
  let ram1In := ram1InExpr qget(tks.tickAclkNeg) mbSr (rxCmdExpr csr0 brPre eMb)
  let mboxSideIn : Mailbox.MailboxSideIn.qtype.interp :=
    (qget(eMb.wValid), qget(eMb.wDone), qget(eMb.wAbort), qget(eMb.rReady),
     qget((ramFn (ms1, ram1In)).2 .rdData), qget((ramFn (ms0, ram0In)).2 .rdData), ())
  let cuSideIn : CoreUser.CoreUserSideIn.qtype.interp :=
    (qget(fd0.q), qget(cuE.satpAsid), qget(cuE.privilege), qget(cuE.defaultUser),
     qget(cuE.defaultMm), ())
  let idleMonIn := idleMonInExpr idle ad0Out pRsp ar2V rr2 aw2V w2V br2 m2Wb m2Rv m2Rl
  let csrIn : CsrSubsys.CsrSubsysIn.qtype.interp :=
    ((1#1, qget(tks.tickAonPos), ()), 0#1, csrBusIn, irq, mboxSideIn, cuSideIn,
     trim, dbgO, idleMonIn, ())
  nonCbCoreStep ramFn csrFn fdFn fd0 ms0 ms1 csr0 qget(tks.tickAclkNeg) jTr trim ram0In ram1In csrIn

private noncomputable def nonCbCoreFn : NonCbCoreFn :=
  nonCbCoreAbs
    (SramWrappers.qRam1024x32Unmasked.step QType.interp QType.interpFn).interp
    (CsrSubsys.qCsrSubsys.step QType.interp QType.interpFn).interp
    (SramWrappers.qFdreCosim.step QType.interp QType.interpFn).interp
    (CsrBus.csrBridgeFn QType.interp QType.interpFn).interp

private theorem nonCbCoreAbs_eq_step
    {ramFn : RamFnT} {csrFn : CsrFnT} {fdFn : FdFnT} {brFn : BrFnT}
    {ad0 ad1 : AxiAxilAdapterState.qtype.interp} {fd0 : SramWrappers.FdreState.qtype.interp}
    {ms0 ms1 : (SramWrappers.RamObsState SramWrappers.geom1024x32.dataW).interp}
    {csr0 : CsrSubsys.CsrSubsysState.interp} {tks : SocClockTicks.qtype.interp} {jTr : BitVec 1}
    {pRsp : CramAxiSoc.AxiLiteRsp.qtype.interp} {m2Wb m2Rv m2Rl : BitVec 1}
    {irq : (QType.array (.bits 16) 20).interp} {eMb : SocExtMboxIn.qtype.interp}
    {cuE : SocCoreUserExtIn.qtype.interp} {trim : BitVec 8} {dbgO : BitVec 1}
    {idle : SocIdleExtIn.qtype.interp} {mbSr : MboxSramExtIn.qtype.interp}
    {ar2V rr2 aw2V w2V br2 : BitVec 1} {ad0Out ad1Out : AxiAxilAdapterOut.qtype.interp}
    {csrBusIn : CsrBus.CsrBusCore.qtype.interp} {brPre : CsrBus.CsrBridgeStepOut.qtype.interp}
    {txCmd rxCmd : MboxRamCmd.interp}
    {ram0In ram1In : (SramWrappers.RamIn SramWrappers.geom1024x32).interp}
    {mboxSideIn : Mailbox.MailboxSideIn.qtype.interp}
    {cuSideIn : CoreUser.CoreUserSideIn.qtype.interp}
    {idleMonIn : CsrSubsys.CsrIdleMonIn.qtype.interp} {csrIn : CsrSubsys.CsrSubsysIn.qtype.interp}
    (h1 : ad0Out = (adapterCombOut (var := QType.interp) (fn := QType.interpFn) (.var ad0)).interp)
    (h2 : ad1Out = (adapterCombOut (var := QType.interp) (fn := QType.interpFn) (.var ad1)).interp)
    (h3 : csrBusIn = csrBusInExpr ad1Out)
    (h4 : brPre = brFn (0#1, qget(csr0.bridge), csrBusIn, 0#32, ()))
    (h5 : txCmd = txCmdExpr csr0 brPre eMb) (h6 : rxCmd = rxCmdExpr csr0 brPre eMb)
    (h7 : ram0In = ram0InExpr qget(tks.tickAclkNeg) mbSr txCmd)
    (h8 : ram1In = ram1InExpr qget(tks.tickAclkNeg) mbSr rxCmd)
    (h9 : mboxSideIn = (qget(eMb.wValid), qget(eMb.wDone), qget(eMb.wAbort), qget(eMb.rReady),
      qget((ramFn (ms1, ram1In)).2 .rdData), qget((ramFn (ms0, ram0In)).2 .rdData), ()))
    (h10 : cuSideIn = (qget(fd0.q), qget(cuE.satpAsid), qget(cuE.privilege),
      qget(cuE.defaultUser), qget(cuE.defaultMm), ()))
    (h11 : idleMonIn = idleMonInExpr idle ad0Out pRsp ar2V rr2 aw2V w2V br2 m2Wb m2Rv m2Rl)
    (h12 : csrIn = ((1#1, qget(tks.tickAonPos), ()), 0#1, csrBusIn, irq, mboxSideIn, cuSideIn,
      trim, dbgO, idleMonIn, ())) :
    nonCbCoreAbs ramFn csrFn fdFn brFn ad0 ad1 fd0 ms0 ms1 csr0 tks jTr pRsp m2Wb m2Rv m2Rl irq eMb
      cuE trim dbgO idle mbSr ar2V rr2 aw2V w2V br2 =
    nonCbCoreStep ramFn csrFn fdFn fd0 ms0 ms1 csr0 qget(tks.tickAclkNeg) jTr trim ram0In ram1In
      csrIn := by subst h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1; rfl

private theorem bindQFns7_elim
    {fa1 fb1 fa2 fb2 fa3 fb3 fa4 fb4 fa5 fb5 fa6 fb6 fa7 fb7 a b : QType} {P : b.interp → Prop}
    (s1 : QFns QType.interp QType.interpFn fa1 fb1) (s2 : QFns QType.interp QType.interpFn fa2 fb2)
    (s3 : QFns QType.interp QType.interpFn fa3 fb3) (s4 : QFns QType.interp QType.interpFn fa4 fb4)
    (s5 : QFns QType.interp QType.interpFn fa5 fb5) (s6 : QFns QType.interp QType.interpFn fa6 fb6)
    (s7 : QFns QType.interp QType.interpFn fa7 fb7)
    (body : QType.interpFn fa1 fb1 → QType.interpFn fa2 fb2 → QType.interpFn fa3 fb3 →
            QType.interpFn fa4 fb4 → QType.interpFn fa5 fb5 → QType.interpFn fa6 fb6 →
            QType.interpFn fa7 fb7 → QFns QType.interp QType.interpFn a b) (x : a.interp)
    (h : ∀ f1 f2 f3 f4 f5 f6 f7, f1 = s1.interp → f2 = s2.interp → f3 = s3.interp → f4 = s4.interp →
      f5 = s5.interp → f6 = s6.interp → f7 = s7.interp →
      P ((body f1 f2 f3 f4 f5 f6 f7).interp x)) :
    P ((FastWf.bindQFns s1 fun f1 => FastWf.bindQFns s2 fun f2 => FastWf.bindQFns s3 fun f3 =>
        FastWf.bindQFns s4 fun f4 => FastWf.bindQFns s5 fun f5 => FastWf.bindQFns s6 fun f6 =>
        FastWf.bindQFns s7 fun f7 => body f1 f2 f3 f4 f5 f6 f7).interp x) := by
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp]
  exact h _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl

/-- Single-run O(N) DAG-preserving peel of `qCramAxiSoc.stepFn` under
`tickAclkPos = 1#1 ∧ rst = 0#1` expressing all non-crossbar next states and public outputs via
shared non-crossbar inputs + 5 M2 tap bits + M0/M1 crossbar outputs. -/
private theorem qCramAxiSoc_nonCb_peel :
    ∃ (fCore : NonCbCoreFn),
      ∀ (s : CramAxiSocState.interp) (i : CramAxiSocIn.interp) (cbo : CrossbarOut.qtype.interp),
        qget(i.ticks.tickAclkPos) = 1#1 → qget(i.rst) = 0#1 →
        (qAxiCrossbar.stepFn qget(s.crossbar) (cbInOfSoc s i)).2 = cbo →
        let res := qCramAxiSoc.stepFn s i
        let w := fCore qget(s.adapter0) qget(s.adapter1) qget(s.fdreCosim)
          qget(s.mboxSram0) qget(s.mboxSram1) qget(s.csrSubsys)
          qget(i.ticks) qget(i.jtagTrstN) qget(i.pAxiRsp)
          qget(i.m2WrIn.bvalid) qget(i.m2RdIn.rvalid) qget(i.m2RdIn.rlast)
          qget(i.irqBanks) qget(i.extMbox) qget(i.coreUserExt) qget(i.trimmingReset)
          qget(i.debugResetOut) qget(i.idleExt) qget(i.mboxSram)
          qget((qvec3Get qget(cbo.mAr.ports) ⟨2, by decide⟩) .valid)
          (qvec3Get qget(cbo.mRready) ⟨2, by decide⟩)
          qget((qvec3Get qget(cbo.mAw.ports) ⟨2, by decide⟩) .valid)
          qget((qvec3Get qget(cbo.mWb.w) ⟨2, by decide⟩) .valid)
          (qvec3Get qget(cbo.mWb.bready) ⟨2, by decide⟩)
        (qget(res.1 .fdreCosim), qget(res.1 .mboxSram0), qget(res.1 .mboxSram1),
         qget(res.1 .csrSubsys), qget(res.2 .cpuIrq), qget(res.2 .vexReset),
         qget(res.2 .vexDebugReset), qget(res.2 .externalResetVector),
         qget(res.2 .mboxRam0), qget(res.2 .mboxRam1)) = w.2 ∧
        qget(res.1 .adapter0) = (qAxiAxilAdapter.stepFn qget(s.adapter0)
          (mkAdInOfCb ⟨0, by decide⟩ cbo qget(i.pAxiRsp.awready) qget(i.pAxiRsp.wready)
            qget(i.pAxiRsp.b) qget(i.pAxiRsp.arready) qget(i.pAxiRsp.r))).1 ∧
        qget(res.1 .adapter1) = (qAxiAxilAdapter.stepFn qget(s.adapter1)
          (mkAdInOfCb ⟨1, by decide⟩ cbo qget(w.1 .csrRsp.awReady) qget(w.1 .csrRsp.wReady)
            (qget(w.1 .csrRsp.bResp), qget(w.1 .csrRsp.bValid), ()) qget(w.1 .csrRsp.arReady)
            (qget(w.1 .csrRsp.rData), qget(w.1 .csrRsp.rResp),
             qget(w.1 .csrRsp.rValid), ()))).1 := by
  refine ⟨nonCbCoreFn, fun s i cbo hP hR hCbo => ?_⟩
  rcases s with ⟨cb0, ad0, ad1, fd0, ms0, ms1, csr0, ⟨⟩⟩
  rcases i with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rst0, jTr, dAw, dW, dBr, dAr, dRr, pRsp,
    m2W, m2R, irq, eMb, cuE, trim, dbgO, idle, mbSr, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hP hR; subst hP hR
  let w0 := nonCbCoreFn ad0 ad1 fd0 ms0 ms1 csr0 (1#1, tkAon, tkNeg, ()) jTr pRsp
    qget(m2W.bvalid) qget(m2R.rvalid) qget(m2R.rlast) irq eMb cuE trim dbgO idle mbSr
    qget((qvec3Get qget(cbo.mAr.ports) ⟨2, by decide⟩) .valid)
    (qvec3Get qget(cbo.mRready) ⟨2, by decide⟩)
    qget((qvec3Get qget(cbo.mAw.ports) ⟨2, by decide⟩) .valid)
    qget((qvec3Get qget(cbo.mWb.w) ⟨2, by decide⟩) .valid)
    (qvec3Get qget(cbo.mWb.bready) ⟨2, by decide⟩)
  let P : CramAxiSocState.interp × CramAxiSocOut.interp → Prop := fun res =>
    (qget(res.1 .fdreCosim), qget(res.1 .mboxSram0), qget(res.1 .mboxSram1),
     qget(res.1 .csrSubsys), qget(res.2 .cpuIrq), qget(res.2 .vexReset),
     qget(res.2 .vexDebugReset), qget(res.2 .externalResetVector),
     qget(res.2 .mboxRam0), qget(res.2 .mboxRam1)) = w0.2 ∧
    qget(res.1 .adapter0) = (qAxiAxilAdapter.stepFn ad0
      (mkAdInOfCb ⟨0, by decide⟩ cbo qget(pRsp.awready) qget(pRsp.wready)
        qget(pRsp.b) qget(pRsp.arready) qget(pRsp.r))).1 ∧
    qget(res.1 .adapter1) = (qAxiAxilAdapter.stepFn ad1
      (mkAdInOfCb ⟨1, by decide⟩ cbo qget(w0.1 .csrRsp.awReady) qget(w0.1 .csrRsp.wReady)
        (qget(w0.1 .csrRsp.bResp), qget(w0.1 .csrRsp.bValid), ()) qget(w0.1 .csrRsp.arReady)
        (qget(w0.1 .csrRsp.rData), qget(w0.1 .csrRsp.rResp), qget(w0.1 .csrRsp.rValid), ()))).1
  change P (qCramAxiSoc.stepFn _ _)
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  apply bindQFns7_elim
  intro cbFn cbAsyncFn adFn fdFn ramFn brFn csrFn hCbFn _ hAdFn hFdFn hRmFn hBrFn hCsFn
  dsimp only [QFns.interp]
  apply qeexpr_bind_elim; intro ad0Out hAd0Out; apply qeexpr_bind_elim; intro ad1Out hAd1Out
  apply qeexpr_bind_elim; intro m0Wr hM0Wr; apply qeexpr_bind_elim; intro m1Wr hM1Wr
  apply qeexpr_bind_elim; intro m0Rd hM0Rd; apply qeexpr_bind_elim; intro m1Rd hM1Rd
  apply qeexpr_bind_elim; intro mWrArr hMWrArr; apply qeexpr_bind_elim; intro mRdArr hMRdArr
  apply qeexpr_bind_elim; intro cbIn hCbIn; apply qeexpr_bind_elim; intro csrBusIn hCsrBusIn
  apply qeexpr_bind_elim; intro brPre hBrPre; apply qeexpr_bind_elim; intro txCmd hTxCmd
  apply qeexpr_bind_elim; intro rxCmd hRxCmd; apply qeexpr_bind_elim; intro ram0In hRam0In
  apply qeexpr_bind_elim; intro ram1In hRam1In; apply qeexpr_bind_elim; intro mboxSideIn hMbSide
  apply qeexpr_bind_elim; intro cuSideIn hCuSide; apply qeexpr_bind_elim; intro idleMonIn hIdleMon
  apply qeexpr_bind_elim; intro csrIn hCsrIn; apply qeexpr_bind_elim; intro ad0SAw hAd0SAw
  apply qeexpr_bind_elim; intro ad0SW hAd0SW; apply qeexpr_bind_elim; intro ad0SAr hAd0SAr
  apply qeexpr_bind_elim; intro ad0In hAd0In; apply qeexpr_bind_elim; intro ad1SAw hAd1SAw
  apply qeexpr_bind_elim; intro ad1SW hAd1SW; apply qeexpr_bind_elim; intro ad1SAr hAd1SAr
  apply qeexpr_bind_elim; intro ad1In hAd1In; apply qeexpr_bind_elim; intro fdRes hFdRes
  apply qeexpr_bind_elim; intro fdNxt hFdNxt; apply qeexpr_bind_elim; intro st' hSt'
  apply qeexpr_bind_elim; intro pAxiReq _; apply qeexpr_bind_elim; intro out hOut
  change P (st', out)
  have hCbInEq : cbIn = (0#1, dAw, dW, dBr, dAr, dRr,
      (QVec.cons (adWrIn ad0Out) (QVec.cons (adWrIn ad1Out) (QVec.cons m2W QVec.nil)), ()),
      (QVec.cons (adRdIn ad0Out) (QVec.cons (adRdIn ad1Out) (QVec.cons m2R QVec.nil)), ()),
      ()) := by rw [hCbIn, hMWrArr, hMRdArr, hM0Wr, hM1Wr, hM0Rd, hM1Rd]; rfl
  let cbPair := cbFn (cb0, cbIn)
  have hCbPairEq : cbo = cbPair.2 := by
    rw [← hCbo]; dsimp only [cbPair, QSeqModule.stepFn, cbInOfSoc, QPath.get, QType.structGetAt]
    rw [hCbFn, hCbInEq, hAd0Out, hAd1Out]; rfl
  have hCsrBusEq : csrBusIn = csrBusInExpr ad1Out := by rw [hCsrBusIn]; rfl
  have hBrPreEq : brPre = brFn (0#1, qget(csr0.bridge), csrBusIn, 0#32, ()) := by rw [hBrPre]; rfl
  have hRam0Eq : ram0In = ram0InExpr tkNeg mbSr txCmd := by rw [hRam0In]; rfl
  have hRam1Eq : ram1In = ram1InExpr tkNeg mbSr rxCmd := by rw [hRam1In]; rfl
  have hMbSideEq : mboxSideIn = (qget(eMb.wValid), qget(eMb.wDone), qget(eMb.wAbort),
      qget(eMb.rReady), qget((ramFn (ms1, ram1In)).2 .rdData),
      qget((ramFn (ms0, ram0In)).2 .rdData), ()) := by rw [hMbSide]; rfl
  have hCuSideEq : cuSideIn = (qget(fd0.q), qget(cuE.satpAsid), qget(cuE.privilege),
      qget(cuE.defaultUser), qget(cuE.defaultMm), ()) := by rw [hCuSide]; rfl
  have hIdleEq : idleMonIn = idleMonInExpr idle ad0Out pRsp
      qget((qvec3Get qget(cbPair.2 .mAr.ports) ⟨2, by decide⟩) .valid)
      (qvec3Get qget(cbPair.2 .mRready) ⟨2, by decide⟩)
      qget((qvec3Get qget(cbPair.2 .mAw.ports) ⟨2, by decide⟩) .valid)
      qget((qvec3Get qget(cbPair.2 .mWb.w) ⟨2, by decide⟩) .valid)
      (qvec3Get qget(cbPair.2 .mWb.bready) ⟨2, by decide⟩)
      qget(m2W.bvalid) qget(m2R.rvalid) qget(m2R.rlast) := by
    rw [hIdleMon]
    dsimp only [idleMonInExpr, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    rw [(qvec3_getD_soc _ _).2.2, (qvec3_getD_soc _ _).2.2, (qvec3_getD_soc _ _).2.2,
        (qvec3_getD_soc _ _).2.2, (qvec3_getD_soc _ _).2.2]; rfl
  have hCsrInEq : csrIn = ((1#1, tkAon, ()), 0#1, csrBusIn, irq, mboxSideIn, cuSideIn,
      trim, dbgO, idleMonIn, ()) := by rw [hCsrIn]; rfl
  let csrPair := csrFn (csr0, csrIn)
  have hAd0InEq : ad0In = mkAdInOfCb ⟨0, by decide⟩ cbPair.2
      qget(pRsp.awready) qget(pRsp.wready) qget(pRsp.b) qget(pRsp.arready) qget(pRsp.r) := by
    have hA := (hAd0SAw.trans (addrToAdapter_eq_var _)).trans
      (congrArg (fun x => (addrToAdapter (.var x)).interp) (qvec3_getD_soc _ _).1)
    have hW := (hAd0SW.trans (wToAdapter_eq_var _)).trans
      (congrArg (fun x => (wToAdapter (.var x)).interp) (qvec3_getD_soc _ _).1)
    have hR := (hAd0SAr.trans (addrToAdapter_eq_var _)).trans
      (congrArg (fun x => (addrToAdapter (.var x)).interp) (qvec3_getD_soc _ _).1)
    rw [hAd0In, hA, hW, hR]
    dsimp only [mkAdInOfCb, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
      QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct]
    rw [(qvec3_getD_soc _ _).1, (qvec3_getD_soc _ _).1]; rfl
  have hAd1InEq : ad1In = mkAdInOfCb ⟨1, by decide⟩ cbPair.2
      qget(csrPair.2 .csrRsp.awReady) qget(csrPair.2 .csrRsp.wReady)
      (qget(csrPair.2 .csrRsp.bResp), qget(csrPair.2 .csrRsp.bValid), ())
      qget(csrPair.2 .csrRsp.arReady)
      (qget(csrPair.2 .csrRsp.rData), qget(csrPair.2 .csrRsp.rResp),
       qget(csrPair.2 .csrRsp.rValid), ()) := by
    have hA := (hAd1SAw.trans (addrToAdapter_eq_var _)).trans
      (congrArg (fun x => (addrToAdapter (.var x)).interp) (qvec3_getD_soc _ _).2.1)
    have hW := (hAd1SW.trans (wToAdapter_eq_var _)).trans
      (congrArg (fun x => (wToAdapter (.var x)).interp) (qvec3_getD_soc _ _).2.1)
    have hR := (hAd1SAr.trans (addrToAdapter_eq_var _)).trans
      (congrArg (fun x => (addrToAdapter (.var x)).interp) (qvec3_getD_soc _ _).2.1)
    rw [hAd1In, hA, hW, hR]
    dsimp only [mkAdInOfCb, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
      QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct]
    rw [(qvec3_getD_soc _ _).2.1, (qvec3_getD_soc _ _).2.1]; rfl
  have hFdNxtEq : fdNxt = (fdFn (fd0,
      (0#1, qget(csrPair.2 .coreuserProtectCe), 1#1, ()))).1 := by rw [hFdNxt, hFdRes]; rfl
  have hSt'Projs :
      qget(st'.adapter0) = (adFn (ad0, ad0In)).1 ∧ qget(st'.adapter1) = (adFn (ad1, ad1In)).1 ∧
      qget(st'.fdreCosim) = fdNxt ∧
      qget(st'.mboxSram0) = (if (tkNeg != 0#1) = true then (ramFn (ms0, ram0In)).1 else ms0) ∧
      qget(st'.mboxSram1) = (if (tkNeg != 0#1) = true then (ramFn (ms1, ram1In)).1 else ms1) ∧
      qget(st'.csrSubsys) = csrPair.1 := by rw [hSt']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hOutProjs :
      qget(out.cpuIrq) = BitVec.cast (Nat.add_comm 1 ((24 + 6) + 1))
        (0#1 ++ BitVec.cast (Nat.add_comm 1 (24 + 6))
          (qget(csrPair.2 .extIrq30) ++ BitVec.cast (Nat.add_comm 6 24)
            (0#6 ++ qget(csrPair.2 .extIrq23_0)))) ∧
      qget(out.vexReset) = qget(csrPair.2 .vexReset) ∧
      qget(out.vexDebugReset) = BitVec.ofBool (jTr == 0#1) ∧
      qget(out.externalResetVector) = BitVec.cast (Nat.add_comm 10 (14 + 8))
        (0x180#10 ++ BitVec.cast (Nat.add_comm 8 14) (trim ++ 0#14)) ∧
      qget(out.mboxRam0) = (ramFn (ms0, ram0In)).2 ∧
      qget(out.mboxRam1) = (ramFn (ms1, ram1In)).2 := by
    rw [hOut]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTxEq : txCmd = txCmdExpr csr0 brPre eMb := by
    rw [hTxCmd, mkMboxRamCmd_eq_var]
    dsimp only [txCmdExpr, CsrBus.csrHitRe, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.plug, QType.structGetAt]; rfl
  have hRxEq : rxCmd = rxCmdExpr csr0 brPre eMb := by
    rw [hRxCmd, mkMboxRamCmd_eq_var]
    dsimp only [rxCmdExpr, CsrBus.csrHitRe, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.plug, QType.structGetAt]; rfl
  have hW : w0 = nonCbCoreStep ramFn csrFn fdFn fd0 ms0 ms1 csr0 tkNeg jTr trim ram0In ram1In
      csrIn := by
    dsimp only [w0, nonCbCoreFn]
    rw [← hRmFn, ← hCsFn, ← hFdFn, ← hBrFn, hCbPairEq]
    exact nonCbCoreAbs_eq_step hAd0Out hAd1Out hCsrBusEq hBrPreEq hTxEq hRxEq hRam0Eq hRam1Eq
      hMbSideEq hCuSideEq hIdleEq hCsrInEq
  refine ⟨?_, ?_, ?_⟩
  · change _ = w0.2; rw [hW]
    dsimp only [nonCbCoreStep, QPath.get, QPath.plug, QType.structGetAt] at hSt'Projs hOutProjs ⊢
    rw [hSt'Projs.2.2.1, hSt'Projs.2.2.2.1, hSt'Projs.2.2.2.2.1, hSt'Projs.2.2.2.2.2,
        hOutProjs.1, hOutProjs.2.1, hOutProjs.2.2.1, hOutProjs.2.2.2.1,
        hOutProjs.2.2.2.2.1, hOutProjs.2.2.2.2.2, hFdNxtEq]; rfl
  · change qget(st'.adapter0) = _; dsimp only [QSeqModule.stepFn]
    rw [← hAdFn, hSt'Projs.1, hAd0InEq, hCbPairEq]
  · change qget(st'.adapter1) = _; dsimp only [QSeqModule.stepFn]
    rw [← hAdFn, hSt'Projs.2.1, hAd1InEq, hCbPairEq, hW]; rfl

/-- Fast O(N) 2-run congruence for the non-crossbar components of `qCramAxiSoc.stepFn`
(`adapter0`, `adapter1`, `fdreCosim`, `mboxSram0/1`, `4,424`-FF `csrSubsys`, and public outputs),
derived directly from the single-run `qCramAxiSoc_nonCb_peel` (`0` `maxHeartbeats`!). -/
private theorem qCramAxiSoc_step_ct_congr
    (soc₁ soc₂ : CramAxiSocState.interp) (inp₁ inp₂ : CramAxiSocIn.interp)
    (hPos : qget(inp₁.ticks.tickAclkPos) = 1#1) (hRst₁ : qget(inp₁.rst) = 0#1)
    (hAd0 : qget(soc₁.adapter0) = qget(soc₂.adapter0))
    (hAd1 : qget(soc₁.adapter1) = qget(soc₂.adapter1))
    (hFd : qget(soc₁.fdreCosim) = qget(soc₂.fdreCosim))
    (hMs0 : qget(soc₁.mboxSram0) = qget(soc₂.mboxSram0))
    (hMs1 : qget(soc₁.mboxSram1) = qget(soc₂.mboxSram1))
    (hCsr : qget(soc₁.csrSubsys) = qget(soc₂.csrSubsys))
    (hTks : qget(inp₁.ticks) = qget(inp₂.ticks)) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hJTr : qget(inp₁.jtagTrstN) = qget(inp₂.jtagTrstN))
    (hPRsp : qget(inp₁.pAxiRsp) = qget(inp₂.pAxiRsp))
    (hM2W : qget(inp₁.m2WrIn) = qget(inp₂.m2WrIn))
    (hM2Rv : qget(inp₁.m2RdIn.rvalid) = qget(inp₂.m2RdIn.rvalid))
    (hM2Rl : qget(inp₁.m2RdIn.rlast) = qget(inp₂.m2RdIn.rlast))
    (hIrq : qget(inp₁.irqBanks) = qget(inp₂.irqBanks))
    (hEMb : qget(inp₁.extMbox) = qget(inp₂.extMbox))
    (hCuE : qget(inp₁.coreUserExt) = qget(inp₂.coreUserExt))
    (hTrim : qget(inp₁.trimmingReset) = qget(inp₂.trimmingReset))
    (hDbgO : qget(inp₁.debugResetOut) = qget(inp₂.debugResetOut))
    (hIdle : qget(inp₁.idleExt) = qget(inp₂.idleExt))
    (hMbSr : qget(inp₁.mboxSram) = qget(inp₂.mboxSram))
    (hCbTap :
      let _cb1 := (qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
      let _cb2 := (qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
      qget((qvec3Get qget(_cb1.mAr.ports) ⟨2, by decide⟩) .valid) =
        qget((qvec3Get qget(_cb2.mAr.ports) ⟨2, by decide⟩) .valid) ∧
      qvec3Get qget(_cb1.mRready) ⟨2, by decide⟩ = qvec3Get qget(_cb2.mRready) ⟨2, by decide⟩ ∧
      qget((qvec3Get qget(_cb1.mAw.ports) ⟨2, by decide⟩) .valid) =
        qget((qvec3Get qget(_cb2.mAw.ports) ⟨2, by decide⟩) .valid) ∧
      qget((qvec3Get qget(_cb1.mWb.w) ⟨2, by decide⟩) .valid) =
        qget((qvec3Get qget(_cb2.mWb.w) ⟨2, by decide⟩) .valid) ∧
      qvec3Get qget(_cb1.mWb.bready) ⟨2, by decide⟩ = qvec3Get qget(_cb2.mWb.bready) ⟨2, by decide⟩)
    (hM01 :
      let _cb1 := (qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
      let _cb2 := (qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
      ∀ i : Fin 3, i.val < 2 →
        qget((qvec3Get qget(_cb1.mAw.ports) i) .valid) = 0#1 ∧
        qget((qvec3Get qget(_cb2.mAw.ports) i) .valid) = 0#1 ∧
        qget((qvec3Get qget(_cb1.mWb.w) i) .valid) = 0#1 ∧
        qget((qvec3Get qget(_cb2.mWb.w) i) .valid) = 0#1 ∧
        qvec3Get qget(_cb1.mWb.bready) i = qvec3Get qget(_cb2.mWb.bready) i ∧
        qget((qvec3Get qget(_cb1.mAr.ports) i) .valid) =
          qget((qvec3Get qget(_cb2.mAr.ports) i) .valid) ∧
        (qget((qvec3Get qget(_cb1.mAr.ports) i) .valid) = 1#1 →
          qvec3Get qget(_cb1.mAr.ports) i = qvec3Get qget(_cb2.mAr.ports) i) ∧
        qvec3Get qget(_cb1.mRready) i = qvec3Get qget(_cb2.mRready) i) :
    let r₁ := qCramAxiSoc.stepFn soc₁ inp₁; let r₂ := qCramAxiSoc.stepFn soc₂ inp₂
    qget(r₁.1 .adapter0) = qget(r₂.1 .adapter0) ∧ qget(r₁.1 .adapter1) = qget(r₂.1 .adapter1) ∧
    qget(r₁.1 .fdreCosim) = qget(r₂.1 .fdreCosim) ∧ qget(r₁.1 .mboxSram0) = qget(r₂.1 .mboxSram0) ∧
    qget(r₁.1 .mboxSram1) = qget(r₂.1 .mboxSram1) ∧ qget(r₁.1 .csrSubsys) = qget(r₂.1 .csrSubsys) ∧
    qget(r₁.2 .cpuIrq) = qget(r₂.2 .cpuIrq) ∧ qget(r₁.2 .vexReset) = qget(r₂.2 .vexReset) ∧
    qget(r₁.2 .vexDebugReset) = qget(r₂.2 .vexDebugReset) ∧
    qget(r₁.2 .externalResetVector) = qget(r₂.2 .externalResetVector) ∧
    qget(r₁.2 .mboxRam0) = qget(r₂.2 .mboxRam0) ∧ qget(r₁.2 .mboxRam1) = qget(r₂.2 .mboxRam1) := by
  have hPos₂ : qget(inp₂.ticks.tickAclkPos) = 1#1 :=
    (congrArg (fun t : SocClockTicks.qtype.interp => qget(t.tickAclkPos)) hTks).symm.trans hPos
  obtain ⟨fCore, hPeel⟩ := qCramAxiSoc_nonCb_peel
  dsimp only at hCbTap hM01 ⊢
  generalize hC1 : (qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 = cb1
    at hCbTap hM01
  generalize hC2 : (qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 = cb2
    at hCbTap hM01
  obtain ⟨hW1, hAd0_1, hAd1_1⟩ := hPeel soc₁ inp₁ cb1 hPos hRst₁ hC1
  obtain ⟨hW2, hAd0_2, hAd1_2⟩ := hPeel soc₂ inp₂ cb2 hPos₂ hRst₂ hC2
  generalize hR1 : qCramAxiSoc.stepFn soc₁ inp₁ = r1 at hW1 hAd0_1 hAd1_1 ⊢
  generalize hR2 : qCramAxiSoc.stepFn soc₂ inp₂ = r2 at hW2 hAd0_2 hAd1_2 ⊢
  have hM2Wb : qget(inp₁.m2WrIn.bvalid) = qget(inp₂.m2WrIn.bvalid) :=
    congrArg (fun w : AxiMasterWrIn.qtype.interp => qget(w.bvalid)) hM2W
  have hWEq :
      fCore qget(soc₁.adapter0) qget(soc₁.adapter1) qget(soc₁.fdreCosim) qget(soc₁.mboxSram0)
        qget(soc₁.mboxSram1) qget(soc₁.csrSubsys) qget(inp₁.ticks) qget(inp₁.jtagTrstN)
        qget(inp₁.pAxiRsp) qget(inp₁.m2WrIn.bvalid) qget(inp₁.m2RdIn.rvalid) qget(inp₁.m2RdIn.rlast)
        qget(inp₁.irqBanks) qget(inp₁.extMbox) qget(inp₁.coreUserExt) qget(inp₁.trimmingReset)
        qget(inp₁.debugResetOut) qget(inp₁.idleExt) qget(inp₁.mboxSram)
        qget((qvec3Get qget(cb1.mAr.ports) ⟨2, by decide⟩) .valid)
        (qvec3Get qget(cb1.mRready) ⟨2, by decide⟩)
        qget((qvec3Get qget(cb1.mAw.ports) ⟨2, by decide⟩) .valid)
        qget((qvec3Get qget(cb1.mWb.w) ⟨2, by decide⟩) .valid)
        (qvec3Get qget(cb1.mWb.bready) ⟨2, by decide⟩) =
      fCore qget(soc₂.adapter0) qget(soc₂.adapter1) qget(soc₂.fdreCosim) qget(soc₂.mboxSram0)
        qget(soc₂.mboxSram1) qget(soc₂.csrSubsys) qget(inp₂.ticks) qget(inp₂.jtagTrstN)
        qget(inp₂.pAxiRsp) qget(inp₂.m2WrIn.bvalid) qget(inp₂.m2RdIn.rvalid) qget(inp₂.m2RdIn.rlast)
        qget(inp₂.irqBanks) qget(inp₂.extMbox) qget(inp₂.coreUserExt) qget(inp₂.trimmingReset)
        qget(inp₂.debugResetOut) qget(inp₂.idleExt) qget(inp₂.mboxSram)
        qget((qvec3Get qget(cb2.mAr.ports) ⟨2, by decide⟩) .valid)
        (qvec3Get qget(cb2.mRready) ⟨2, by decide⟩)
        qget((qvec3Get qget(cb2.mAw.ports) ⟨2, by decide⟩) .valid)
        qget((qvec3Get qget(cb2.mWb.w) ⟨2, by decide⟩) .valid)
        (qvec3Get qget(cb2.mWb.bready) ⟨2, by decide⟩) := by
    rw [hAd0, hAd1, hFd, hMs0, hMs1, hCsr, hTks, hJTr, hPRsp, hM2Wb, hM2Rv, hM2Rl, hIrq, hEMb,
        hCuE, hTrim, hDbgO, hIdle, hMbSr, hCbTap.1, hCbTap.2.1, hCbTap.2.2.1, hCbTap.2.2.2.1,
        hCbTap.2.2.2.2]
  have hTupleEq := hW1.trans ((congrArg Prod.snd hWEq).trans hW2.symm)
  have hCsrOutEq := congrArg Prod.fst hWEq
  have hP0 := hM01 ⟨0, by decide⟩ (by decide); have hP1 := hM01 ⟨1, by decide⟩ (by decide)
  have hAdHelper : ∀ (ad : AxiAxilAdapterState.qtype.interp) (i : Fin 3)
      (awr wr : BitVec 1) (b : AxiLiteB.qtype.interp) (arr : BitVec 1) (r : AxiLiteR.qtype.interp),
      qget((qvec3Get qget(cb1.mAw.ports) i) .valid) = 0#1 ∧
      qget((qvec3Get qget(cb2.mAw.ports) i) .valid) = 0#1 ∧
      qget((qvec3Get qget(cb1.mWb.w) i) .valid) = 0#1 ∧
      qget((qvec3Get qget(cb2.mWb.w) i) .valid) = 0#1 ∧
      qvec3Get qget(cb1.mWb.bready) i = qvec3Get qget(cb2.mWb.bready) i ∧
      qget((qvec3Get qget(cb1.mAr.ports) i) .valid) =
        qget((qvec3Get qget(cb2.mAr.ports) i) .valid) ∧
      (qget((qvec3Get qget(cb1.mAr.ports) i) .valid) = 1#1 →
        qvec3Get qget(cb1.mAr.ports) i = qvec3Get qget(cb2.mAr.ports) i) ∧
      qvec3Get qget(cb1.mRready) i = qvec3Get qget(cb2.mRready) i →
      (qAxiAxilAdapter.stepFn ad (mkAdInOfCb i cb1 awr wr b arr r)).1 =
      (qAxiAxilAdapter.stepFn ad (mkAdInOfCb i cb2 awr wr b arr r)).1 := by
    intro ad i awr wr b arr r hP
    have p1 := mkAdInOfCb_projs i cb1 awr wr b arr r; have p1_4 := and_drop4 p1
    have p1_8 := and_drop4 p1_4
    have p2 := mkAdInOfCb_projs i cb2 awr wr b arr r; have p2_4 := and_drop4 p2
    have p2_8 := and_drop4 p2_4; have hP4 := and_drop4 hP
    exact qAxiAxilAdapter_stepFn_wrIdle_pubEq ad _ _
      (p1.1.trans p2.1.symm) (p1.2.1.trans hP.1) (p2.2.1.trans hP.2.1)
      (p1.2.2.1.trans hP.2.2.1) (p2.2.2.1.trans hP.2.2.2.1)
      (p1.2.2.2.1.trans (hP4.1.trans p2.2.2.2.1.symm))
      (p1_4.1.trans (hP4.2.1.trans p2_4.1.symm))
      (fun hv => p1_4.2.1.trans ((congrArg (fun c => (addrToAdapter (.var c)).interp)
        (hP4.2.2.1 (p1_4.1.symm.trans hv))).trans p2_4.2.1.symm))
      (p1_4.2.2.1.trans (hP4.2.2.2.trans p2_4.2.2.1.symm))
      (p1_4.2.2.2.1.trans p2_4.2.2.2.1.symm) (p1_8.1.trans p2_8.1.symm)
      (p1_8.2.1.trans p2_8.2.1.symm) (p1_8.2.2.1.trans p2_8.2.2.1.symm)
      (p1_8.2.2.2.trans p2_8.2.2.2.symm)
  have hAd0Eq : qget(r1.1 .adapter0) = qget(r2.1 .adapter0) := by
    have hPAw : qget(inp₁.pAxiRsp.awready) = qget(inp₂.pAxiRsp.awready) :=
      congrArg (fun x : CramAxiSoc.AxiLiteRsp.qtype.interp => qget(x.awready)) hPRsp
    have hPW : qget(inp₁.pAxiRsp.wready) = qget(inp₂.pAxiRsp.wready) :=
      congrArg (fun x : CramAxiSoc.AxiLiteRsp.qtype.interp => qget(x.wready)) hPRsp
    have hPB : qget(inp₁.pAxiRsp.b) = qget(inp₂.pAxiRsp.b) :=
      congrArg (fun x : CramAxiSoc.AxiLiteRsp.qtype.interp => qget(x.b)) hPRsp
    have hPAr : qget(inp₁.pAxiRsp.arready) = qget(inp₂.pAxiRsp.arready) :=
      congrArg (fun x : CramAxiSoc.AxiLiteRsp.qtype.interp => qget(x.arready)) hPRsp
    have hPR : qget(inp₁.pAxiRsp.r) = qget(inp₂.pAxiRsp.r) :=
      congrArg (fun x : CramAxiSoc.AxiLiteRsp.qtype.interp => qget(x.r)) hPRsp
    rw [hAd0_1, hAd0_2, hAd0, hPAw, hPW, hPB, hPAr, hPR]
    exact hAdHelper qget(soc₂.adapter0) ⟨0, by decide⟩ _ _ _ _ _ hP0
  have hAd1Eq : qget(r1.1 .adapter1) = qget(r2.1 .adapter1) := by
    rw [hAd1_1, hAd1_2, hCsrOutEq, hAd1]
    exact hAdHelper qget(soc₂.adapter1) ⟨1, by decide⟩ _ _ _ _ _ hP1
  simp only [Prod.mk.injEq] at hTupleEq
  have hT4 := and_drop4 hTupleEq; have hT8 := and_drop4 hT4
  exact ⟨hAd0Eq, hAd1Eq, hTupleEq.1, hTupleEq.2.1, hTupleEq.2.2.1, hTupleEq.2.2.2.1,
    hT4.1, hT4.2.1, hT4.2.2.1, hT4.2.2.2.1, hT8.1, hT8.2⟩

/-- **Whole-SoC (`5,803` FF) 1-Cycle Data-Independence Theorem (`qCramAxiSoc_pubEq_step`):**
When `tickAclkPos = 1#1 ∧ rst = 0#1`, stepping `qCramAxiSoc` on two `SocPubEq` states preserves
`SocPubEq` (`CrossbarPubEq` + bit-exact `adapter0/1`, `fdreCosim`, `mboxSram0/1`, `csrSubsys`),
preserves `wrM01Unused`, and emits bit-exact public outputs (`vexReset`, `vexDebugReset`,
`externalResetVector`, `cpuIrq`, `mboxRam0`, `mboxRam1`, `m2Bready`, `m2Rready`, valid-gated
`m2Aw`, valid-gated `m2Ar`, and valid-gated `m2W.{strb, last}`)! -/
theorem qCramAxiSoc_pubEq_step
    {soc₁ soc₂ : CramAxiSocState.interp} (hPub : SocPubEq soc₁ soc₂)
    {inp₁ inp₂ : CramAxiSocIn.interp}
    (hPos : qget(inp₁.ticks.tickAclkPos) = 1#1) (hRst₁ : qget(inp₁.rst) = 0#1)
    (hTks : qget(inp₁.ticks) = qget(inp₂.ticks)) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hJTr : qget(inp₁.jtagTrstN) = qget(inp₂.jtagTrstN))
    (hBBr : qget(inp₁.dbusBready) = qget(inp₂.dbusBready))
    (hBRr : qget(inp₁.dbusRready) = qget(inp₂.dbusRready))
    (hPRsp : qget(inp₁.pAxiRsp) = qget(inp₂.pAxiRsp))
    (hM2W : qget(inp₁.m2WrIn) = qget(inp₂.m2WrIn))
    (hM2R :
      qget(inp₁.m2RdIn.arready) = qget(inp₂.m2RdIn.arready) ∧
      qget(inp₁.m2RdIn.rid) = qget(inp₂.m2RdIn.rid) ∧
      qget(inp₁.m2RdIn.rresp) = qget(inp₂.m2RdIn.rresp) ∧
      qget(inp₁.m2RdIn.rlast) = qget(inp₂.m2RdIn.rlast) ∧
      qget(inp₁.m2RdIn.ruser) = qget(inp₂.m2RdIn.ruser) ∧
      qget(inp₁.m2RdIn.rvalid) = qget(inp₂.m2RdIn.rvalid))
    (hIrq : qget(inp₁.irqBanks) = qget(inp₂.irqBanks))
    (hEMb : qget(inp₁.extMbox) = qget(inp₂.extMbox))
    (hCuE : qget(inp₁.coreUserExt) = qget(inp₂.coreUserExt))
    (hTrim : qget(inp₁.trimmingReset) = qget(inp₂.trimmingReset))
    (hDbgO : qget(inp₁.debugResetOut) = qget(inp₂.debugResetOut))
    (hIdle : qget(inp₁.idleExt) = qget(inp₂.idleExt))
    (hMbSr : qget(inp₁.mboxSram) = qget(inp₂.mboxSram))
    (hAwV : qget(inp₁.dbusAw.valid) = qget(inp₂.dbusAw.valid))
    (hAwP : (qget(inp₁.dbusAw.valid) = 1#1 ∨ qget(soc₁.crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
             qget(soc₁.crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
               qget(inp₁.dbusAw) = qget(inp₂.dbusAw))
    (hAwM2 : qget(inp₁.dbusAw.valid) = 1#1 → InM2Addr qget(inp₁.dbusAw.addr))
    (hWV : qget(inp₁.dbusW.valid) = qget(inp₂.dbusW.valid))
    (hWP : qget(inp₁.dbusW.valid) = 1#1 →
      AxiWPayPubEq qget(inp₁.dbusW.payload) qget(inp₂.dbusW.payload))
    (hArV : qget(inp₁.dbusAr.valid) = qget(inp₂.dbusAr.valid))
    (hArP : (qget(inp₁.dbusAr.valid) = 1#1 ∨ qget(soc₁.crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
             qget(soc₁.crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
               qget(inp₁.dbusAr) = qget(inp₂.dbusAr))
    (hU :
      (qget(soc₁.crossbar.wr.addr.ctrl.mAvalid) = 1#1 →
        qget(soc₁.crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
      (qget(soc₁.crossbar.wr.mWcValid) = 1#1 →
        qget(soc₁.crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
        qget(soc₁.crossbar.wr.addr.ctrl.mDecerr) = 0#1) ∧
      (qget(soc₁.crossbar.wr.s0.wSelectValid) = 1#1 →
        qget(soc₁.crossbar.wr.s0.wSelect) = AxiAperture.m2.toQ) ∧
      (∀ i : Fin 3, i.val < 2 →
        qget((qvec3Get qget(soc₁.crossbar.wr.masters) i) .aw.mValid) = 0#1 ∧
        qget((qvec3Get qget(soc₁.crossbar.wr.masters) i) .w.main.valid) = 0#1 ∧
        qget((qvec3Get qget(soc₁.crossbar.wr.masters) i) .w.temp.valid) = 0#1)) :
    let r₁ := qCramAxiSoc.stepFn soc₁ inp₁
    let r₂ := qCramAxiSoc.stepFn soc₂ inp₂
    SocPubEq r₁.1 r₂.1 ∧
    qget(r₁.2 .vexReset) = qget(r₂.2 .vexReset) ∧
    qget(r₁.2 .vexDebugReset) = qget(r₂.2 .vexDebugReset) ∧
    qget(r₁.2 .externalResetVector) = qget(r₂.2 .externalResetVector) ∧
    qget(r₁.2 .cpuIrq) = qget(r₂.2 .cpuIrq) ∧
    qget(r₁.2 .mboxRam0) = qget(r₂.2 .mboxRam0) ∧
    qget(r₁.2 .mboxRam1) = qget(r₂.2 .mboxRam1) ∧
    qget(r₁.2 .m2Bready) = qget(r₂.2 .m2Bready) ∧
    qget(r₁.2 .m2Rready) = qget(r₂.2 .m2Rready) ∧
    qget(r₁.2 .m2Aw.valid) = qget(r₂.2 .m2Aw.valid) ∧
    (qget(r₁.2 .m2Aw.valid) = 1#1 → qget(r₁.2 .m2Aw) = qget(r₂.2 .m2Aw)) ∧
    qget(r₁.2 .m2W.valid) = qget(r₂.2 .m2W.valid) ∧
    (qget(r₁.2 .m2W.valid) = 1#1 → AxiWPayPubEq qget(r₁.2 .m2W.payload) qget(r₂.2 .m2W.payload)) ∧
    qget(r₁.2 .m2Ar.valid) = qget(r₂.2 .m2Ar.valid) ∧
    (qget(r₁.2 .m2Ar.valid) = 1#1 → qget(r₁.2 .m2Ar) = qget(r₂.2 .m2Ar)) ∧
    ((qget(r₁.1 .crossbar.wr.addr.ctrl.mAvalid) = 1#1 →
        qget(r₁.1 .crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
     (qget(r₁.1 .crossbar.wr.mWcValid) = 1#1 →
        qget(r₁.1 .crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
        qget(r₁.1 .crossbar.wr.addr.ctrl.mDecerr) = 0#1) ∧
     (qget(r₁.1 .crossbar.wr.s0.wSelectValid) = 1#1 →
        qget(r₁.1 .crossbar.wr.s0.wSelect) = AxiAperture.m2.toQ) ∧
     (∀ i : Fin 3, i.val < 2 →
        qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .aw.mValid) = 0#1 ∧
        qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .w.main.valid) = 0#1 ∧
        qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .w.temp.valid) = 0#1)) ∧
    (∀ P : Prop,
      ((qget(soc₁.crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
        qget(soc₁.crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
          qget(soc₁.crossbar.rd.addr.ctrl.state) = 1#1 ∧
          qget(soc₁.crossbar.rd.addr.ctrl.sAready) = 0#1 ∧ P) →
      (qget(inp₁.dbusAr.valid) = 1#1 → P) →
      (qget(r₁.1 .crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
       qget(r₁.1 .crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
        qget(r₁.1 .crossbar.rd.addr.ctrl.state) = 1#1 ∧
        qget(r₁.1 .crossbar.rd.addr.ctrl.sAready) = 0#1 ∧
        qget(r₁.2 .dbusArready) = 0#1 ∧ P) ∧
    (∀ P : Prop,
      ((qget(soc₁.crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
        qget(soc₁.crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
          qget(soc₁.crossbar.wr.addr.ctrl.state) = 1#1 ∧
          qget(soc₁.crossbar.wr.addr.ctrl.sAready) = 0#1 ∧ P) →
      (qget(inp₁.dbusAw.valid) = 1#1 → P) →
      (qget(r₁.1 .crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
       qget(r₁.1 .crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
        qget(r₁.1 .crossbar.wr.addr.ctrl.state) = 1#1 ∧
        qget(r₁.1 .crossbar.wr.addr.ctrl.sAready) = 0#1 ∧
        qget(r₁.2 .dbusAwready) = 0#1 ∧ P) := by
  have hPos₂ : qget(inp₂.ticks.tickAclkPos) = 1#1 :=
    (congrArg (fun t : SocClockTicks.qtype.interp => qget(t.tickAclkPos)) hTks).symm.trans hPos
  have hE1 := qCramAxiSoc_step_crossbar_and_adapters soc₁ inp₁ hPos hRst₁
  have hE2 := qCramAxiSoc_step_crossbar_and_adapters soc₂ inp₂ hPos₂ hRst₂
  have hSp1 := qAxiCrossbar_stepFn_split qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)
  have hSp2 := qAxiCrossbar_stepFn_split qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)
  have hCbWrIn : qget((cbInOfSoc soc₁ inp₁) .mWr) = qget((cbInOfSoc soc₂ inp₂) .mWr) := by
    dsimp only [cbInOfSoc]; rw [hPub.adapter0Eq, hPub.adapter1Eq, hM2W]
    rfl
  have hCbRdIn : ∀ i : Fin 3,
      let p₁ := qvec3Get qget((cbInOfSoc soc₁ inp₁) .mRd.ports) i
      let p₂ := qvec3Get qget((cbInOfSoc soc₂ inp₂) .mRd.ports) i
      qget(p₁.arready) = qget(p₂.arready) ∧ qget(p₁.rid) = qget(p₂.rid) ∧
      qget(p₁.rresp) = qget(p₂.rresp) ∧ qget(p₁.rlast) = qget(p₂.rlast) ∧
      qget(p₁.ruser) = qget(p₂.ruser) ∧ qget(p₁.rvalid) = qget(p₂.rvalid) := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      have h0 : qvec3Get qget((cbInOfSoc soc₁ inp₁) .mRd.ports) ⟨0, by decide⟩ =
                qvec3Get qget((cbInOfSoc soc₂ inp₂) .mRd.ports) ⟨0, by decide⟩ := by
        dsimp only [cbInOfSoc, qvec3Get, qvecHead, qvecTail]; rw [hPub.adapter0Eq]; rfl
      rw [h0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | 1, _ =>
      have h1 : qvec3Get qget((cbInOfSoc soc₁ inp₁) .mRd.ports) ⟨1, by decide⟩ =
                qvec3Get qget((cbInOfSoc soc₂ inp₂) .mRd.ports) ⟨1, by decide⟩ := by
        dsimp only [cbInOfSoc, qvec3Get, qvecHead, qvecTail]; rw [hPub.adapter1Eq]; rfl
      rw [h1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | 2, _ => exact hM2R
  have hRd := stepCrossbarRdFn_pubEq hPub.crossbarPub.1 qget(inp₁.dbusRready) hArV hArP hCbRdIn
  have hWr := stepCrossbarWrFn_pubEq hPub.crossbarPub.2 qget(inp₁.dbusBready)
    qget((cbInOfSoc soc₁ inp₁) .mWr) hAwV hAwP hAwM2 hWV hWP hU
  have hCbRd1 : qget((cbInOfSoc soc₁ inp₁) .rst) = 0#1 := hRst₁
  have hCbRd2 : qget((cbInOfSoc soc₂ inp₂) .rst) = 0#1 := hRst₂
  have hCbB2 : qget((cbInOfSoc soc₂ inp₂) .sBready) = qget(inp₁.dbusBready) := hBBr.symm
  have hCbR2 : qget((cbInOfSoc soc₂ inp₂) .sRready) = qget(inp₁.dbusRready) := hBRr.symm
  rw [hCbRd1] at hSp1
  rw [hCbRd2, hCbB2, hCbR2, ← hCbWrIn] at hSp2
  have hCbPub : CrossbarPubEq qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar)
                              qget((qCramAxiSoc.stepFn soc₂ inp₂).1 .crossbar) := by
    rw [hE1.1, hE2.1]
    exact ⟨by rw [hSp1.1, hSp2.1]; exact hRd.1, by rw [hSp1.2.1, hSp2.2.1]; exact hWr.1⟩
  have hSp1_4 := and_drop4 hSp1; have hSp1_8 := and_drop4 hSp1_4
  have hSp2_4 := and_drop4 hSp2; have hSp2_8 := and_drop4 hSp2_4
  have hWr_4 := and_drop4 hWr
  let c1 := (qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
  let c2 := (qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
  let rd1' := (stepCrossbarRdFn qget(soc₁.crossbar.rd) 0#1 qget(inp₁.dbusAr) qget(inp₁.dbusRready)
    qget((cbInOfSoc soc₁ inp₁) .mRd)).2
  let rd2' := (stepCrossbarRdFn qget(soc₂.crossbar.rd) 0#1 qget(inp₂.dbusAr) qget(inp₁.dbusRready)
    qget((cbInOfSoc soc₂ inp₂) .mRd)).2
  let wr1' := (stepCrossbarWrFn qget(soc₁.crossbar.wr) 0#1 qget(inp₁.dbusAw) qget(inp₁.dbusW)
    qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).2
  let wr2' := (stepCrossbarWrFn qget(soc₂.crossbar.wr) 0#1 qget(inp₂.dbusAw) qget(inp₂.dbusW)
    qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).2
  have hSp1MAr : qget(c1.mAr.ports) = qget(rd1'.mAr.ports) :=
    congrArg (fun a : AxiMasterAddrArray3.qtype.interp => qget(a.ports)) hSp1_4.1
  have hSp2MAr : qget(c2.mAr.ports) = qget(rd2'.mAr.ports) :=
    congrArg (fun a : AxiMasterAddrArray3.qtype.interp => qget(a.ports)) hSp2_4.1
  have hSp1MAw : qget(c1.mAw.ports) = qget(wr1'.mAw.ports) :=
    congrArg (fun a : AxiMasterAddrArray3.qtype.interp => qget(a.ports)) hSp1_8.2.1
  have hSp2MAw : qget(c2.mAw.ports) = qget(wr2'.mAw.ports) :=
    congrArg (fun a : AxiMasterAddrArray3.qtype.interp => qget(a.ports)) hSp2_8.2.1
  have hSp1MW : qget(c1.mWb.w) = qget(wr1'.mWb.w) :=
    congrArg (fun wb : AxiMasterWArray3.qtype.interp => qget(wb.w)) hSp1_8.2.2
  have hSp2MW : qget(c2.mWb.w) = qget(wr2'.mWb.w) :=
    congrArg (fun wb : AxiMasterWArray3.qtype.interp => qget(wb.w)) hSp2_8.2.2
  have hSp1MBr : qget(c1.mWb.bready) = qget(wr1'.mWb.bready) :=
    congrArg (fun wb : AxiMasterWArray3.qtype.interp => qget(wb.bready)) hSp1_8.2.2
  have hSp2MBr : qget(c2.mWb.bready) = qget(wr2'.mWb.bready) :=
    congrArg (fun wb : AxiMasterWArray3.qtype.interp => qget(wb.bready)) hSp2_8.2.2
  have hMArEq : ∀ i : Fin 3,
      let c1 := (qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
      let c2 := (qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
      qget((qvec3Get qget(c1.mAr.ports) i) .valid) =
        qget((qvec3Get qget(c2.mAr.ports) i) .valid) ∧
      (qget((qvec3Get qget(c1.mAr.ports) i) .valid) = 1#1 →
        qvec3Get qget(c1.mAr.ports) i = qvec3Get qget(c2.mAr.ports) i) := by
    intro i; dsimp only; rw [hSp1MAr, hSp2MAr]; exact hRd.2.2.2.1 i
  have hMAwEq : ∀ i : Fin 3,
      let c1 := (qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
      let c2 := (qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
      qget((qvec3Get qget(c1.mAw.ports) i) .valid) =
        qget((qvec3Get qget(c2.mAw.ports) i) .valid) ∧
      (qget((qvec3Get qget(c1.mAw.ports) i) .valid) = 1#1 →
        qvec3Get qget(c1.mAw.ports) i = qvec3Get qget(c2.mAw.ports) i) := by
    intro i; dsimp only; rw [hSp1MAw, hSp2MAw]; exact ⟨(hWr_4.2.1 i).1, (hWr_4.2.1 i).2.1⟩
  have hMWEq : ∀ i : Fin 3,
      let c1 := (qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
      let c2 := (qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
      qget((qvec3Get qget(c1.mWb.w) i) .valid) = qget((qvec3Get qget(c2.mWb.w) i) .valid) ∧
      (qget((qvec3Get qget(c1.mWb.w) i) .valid) = 1#1 →
        AxiWPayPubEq qget((qvec3Get qget(c1.mWb.w) i) .payload)
                     qget((qvec3Get qget(c2.mWb.w) i) .payload)) := by
    intro i; dsimp only; rw [hSp1MW, hSp2MW]; exact ⟨(hWr_4.2.1 i).2.2.1, (hWr_4.2.1 i).2.2.2⟩
  have hMRrEq :
      qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 .mRready) =
      qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 .mRready) := by
    rw [hSp1_4.2.1, hSp2_4.2.1]; exact hRd.2.2.1
  have hMBrEq :
      qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 .mWb.bready) =
      qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 .mWb.bready) := by
    rw [hSp1MBr, hSp2MBr]; exact hWr_4.1
  have hCongr := qCramAxiSoc_step_ct_congr soc₁ soc₂ inp₁ inp₂ hPos hRst₁
    hPub.adapter0Eq hPub.adapter1Eq hPub.fdreCosimEq hPub.mboxSram0Eq hPub.mboxSram1Eq
    hPub.csrSubsysEq hTks hRst₂ hJTr hPRsp hM2W hM2R.2.2.2.2.2 hM2R.2.2.2.1
    hIrq hEMb hCuE hTrim hDbgO hIdle hMbSr
    ⟨(hMArEq ⟨2, by decide⟩).1, congrArg (fun v => qvec3Get v ⟨2, by decide⟩) hMRrEq,
     (hMAwEq ⟨2, by decide⟩).1, (hMWEq ⟨2, by decide⟩).1,
     congrArg (fun v => qvec3Get v ⟨2, by decide⟩) hMBrEq⟩
    (fun i hi => by
      have hZi := hWr_4.2.2.1 i hi
      have hAw1 : qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₁.crossbar)
          (cbInOfSoc soc₁ inp₁)).2 .mAw.ports) i) .valid) = 0#1 := by rw [hSp1MAw]; exact hZi.1
      have hW1 : qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₁.crossbar)
          (cbInOfSoc soc₁ inp₁)).2 .mWb.w) i) .valid) = 0#1 := by rw [hSp1MW]; exact hZi.2
      exact ⟨hAw1, (hMAwEq i).1.symm.trans hAw1, hW1, (hMWEq i).1.symm.trans hW1,
        congrArg (fun v => qvec3Get v i) hMBrEq, (hMArEq i).1, (hMArEq i).2,
        congrArg (fun v => qvec3Get v i) hMRrEq⟩)
  have hC4 := and_drop4 hCongr; have hC8 := and_drop4 hC4
  have hE1_4 := and_drop4 hE1; have hE1_8 := and_drop4 hE1_4
  have hE2_4 := and_drop4 hE2; have hE2_8 := and_drop4 hE2_4
  have hE1M2Aw := hE1_4.2.2.1; have hE2M2Aw := hE2_4.2.2.1
  have hE1M2W := hE1_4.2.2.2.1; have hE2M2W := hE2_4.2.2.2.1
  have hE1M2Br := hE1_8.1; have hE2M2Br := hE2_8.1
  have hE1M2Ar := hE1_8.2.1; have hE2M2Ar := hE2_8.2.1
  have hE1M2Rr := hE1_8.2.2.1; have hE2M2Rr := hE2_8.2.2.1
  have hLiftAddr : ∀ {a1 a2 b1 b2 : AxiAddrChan.qtype.interp}, a1 = b1 → a2 = b2 →
      (qget(b1.valid) = qget(b2.valid) ∧ (qget(b1.valid) = 1#1 → b1 = b2)) →
      qget(a1.valid) = qget(a2.valid) ∧ (qget(a1.valid) = 1#1 → a1 = a2) := by
    intro _ _ _ _ h1 h2 h; subst h1 h2; exact h
  have hLiftW : ∀ {a1 a2 b1 b2 : AxiWChan.qtype.interp}, a1 = b1 → a2 = b2 →
      (qget(b1.valid) = qget(b2.valid) ∧
        (qget(b1.valid) = 1#1 → AxiWPayPubEq qget(b1.payload) qget(b2.payload))) →
      qget(a1.valid) = qget(a2.valid) ∧
        (qget(a1.valid) = 1#1 → AxiWPayPubEq qget(a1.payload) qget(a2.payload)) := by
    intro _ _ _ _ h1 h2 h; subst h1 h2; exact h
  have hM2Aw := hLiftAddr hE1M2Aw hE2M2Aw (hMAwEq ⟨2, by decide⟩)
  have hM2W' := hLiftW hE1M2W hE2M2W (hMWEq ⟨2, by decide⟩)
  have hM2Ar := hLiftAddr hE1M2Ar hE2M2Ar (hMArEq ⟨2, by decide⟩)
  refine ⟨⟨hCbPub, hCongr.1, hCongr.2.1, hCongr.2.2.1, hCongr.2.2.2.1, hC4.1, hC4.2.1⟩,
    hC4.2.2.2.1, hC8.1, hC8.2.1, hC4.2.2.1, hC8.2.2.1, hC8.2.2.2,
    by rw [hE1M2Br, hE2M2Br, hMBrEq], by rw [hE1M2Rr, hE2M2Rr, hMRrEq],
    hM2Aw.1, hM2Aw.2, hM2W'.1, hM2W'.2, hM2Ar.1, hM2Ar.2, ?_, ?_, ?_⟩
  · generalize hR1 : qCramAxiSoc.stepFn soc₁ inp₁ = r1 at hE1 ⊢
    exact lift_wr_m2
      ((congrArg (fun cb : CrossbarState.qtype.interp => qget(cb.wr)) hE1.1).trans hSp1.2.1)
      hWr_4.2.2.2.1
  · intro P hCur hNew
    generalize hR1 : qCramAxiSoc.stepFn soc₁ inp₁ = r1 at hE1 hE1_4 ⊢
    exact lift_ctrl_inv
      (congrArg (fun rd : CrossbarRdState.qtype.interp => qget(rd.addr.ctrl))
        ((congrArg (fun cb : CrossbarState.qtype.interp => qget(cb.rd)) hE1.1).trans hSp1.1))
      (hE1_4.1.trans (hSp1.2.2.1.trans (stepCrossbarRdFn_sArready _ _ _ _ _)))
      (hRd.2.2.2.2 P hCur hNew)
  · intro P hCur hNew
    generalize hR1 : qCramAxiSoc.stepFn soc₁ inp₁ = r1 at hE1 ⊢
    exact lift_ctrl_inv
      (congrArg (fun wr : CrossbarWrState.qtype.interp => qget(wr.addr.ctrl))
        ((congrArg (fun cb : CrossbarState.qtype.interp => qget(cb.wr)) hE1.1).trans hSp1.2.1))
      (hE1.2.1.trans (hSp1_4.2.2.1.trans (stepCrossbarWrFn_sAwready _ _ _ _ _ _)))
      (hWr_4.2.2.2.2 P hCur hNew)

/-! ## 2. Axiom Hygiene Audit (`<= std3`, ZERO `Kraken.*`) -/

section AxiomAudit

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.qCramAxiSoc_pubEq_step'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms qCramAxiSoc_pubEq_step

end AxiomAudit

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

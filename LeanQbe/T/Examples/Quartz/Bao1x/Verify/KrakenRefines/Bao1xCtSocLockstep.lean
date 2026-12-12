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
set_option maxRecDepth 200000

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

private theorem bv1_and_z_l (x : BitVec 1) : (0#1 &&& x) = 0#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_and_z_r (x : BitVec 1) : (x &&& 0#1) = 0#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_and_o_l (x : BitVec 1) : (1#1 &&& x) = x := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_and_o_r (x : BitVec 1) : (x &&& 1#1) = x := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_or_z_l (x : BitVec 1) : (0#1 ||| x) = x := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_or_z_r (x : BitVec 1) : (x ||| 0#1) = x := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_or_o_l (x : BitVec 1) : (1#1 ||| x) = 1#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_or_o_r (x : BitVec 1) : (x ||| 1#1) = 1#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_ofBool_t : BitVec.ofBool true = 1#1 := rfl
private theorem bv1_ofBool_f : BitVec.ofBool false = 0#1 := rfl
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
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, fun i _ => ?_⟩
  · rcases h with hA | hR
    · exact absurd (hA.symm.trans hRd.2.2.1) (by decide)
    · exact absurd (hR.symm.trans hRd.2.2.2.2.1) (by decide)
  · rcases h with hA | hR
    · exact absurd (hA.symm.trans hWr.2.2.1) (by decide)
    · exact absurd (hR.symm.trans hWr.2.2.2.2.1) (by decide)
  · intro hA; exact absurd (hA.symm.trans hWr.2.2.1) (by decide)
  · intro hW; exact absurd (hW.symm.trans hWr.2.2.2.2.2.2.1) (by decide)
  · intro hS; exact absurd (hS.symm.trans hWr.2.2.2.2.2.2.2.2.2.2.1) (by decide)
  · have hm := hWr.2.2.2.2.2.2.2.2.2.2.2.2 i
    have hGet : qvec3Get qget(wr.masters) i = qvecGet qget(wr.masters) i := by
      rcases i with ⟨k, hk⟩
      match qget(wr.masters) with
      | .cons _ (.cons _ (.cons _ .nil)) =>
        match k, hk with | 0, _ | 1, _ | 2, _ => rfl
    change qget((qvec3Get qget(wr.masters) i) .aw.mValid) = 0#1 ∧
           qget((qvec3Get qget(wr.masters) i) .w.main.valid) = 0#1 ∧
           qget((qvec3Get qget(wr.masters) i) .w.temp.valid) = 0#1
    rw [hGet]
    exact ⟨hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩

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
  · unfold Bao1xBusEnvState.step
    dsimp only
    rw [← hRV, ← hRr, ← hRRem, ← hArV]
    by_cases hr1 : (env₁.rValid == 1#1) = true
    · simp only [hr1, ↓reduceIte]
      by_cases hrr0 : (c₁.rReady == 0#1) = true
      · simp only [hrr0, ↓reduceIte]
      · simp only [hrr0, Bool.false_eq_true, ↓reduceIte]
        by_cases hrm : (env₁.rRem != 0#8) = true
        · simp only [hrm, ↓reduceIte]
        · simp only [hrm, Bool.false_eq_true, ↓reduceIte]
          by_cases har : (c₁.arValid == 1#1) = true
          · simp only [har, ↓reduceIte, (hArP (beq_iff_eq.mp har)).2.1]
          · simp only [har, Bool.false_eq_true, ↓reduceIte]
    · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
      by_cases har : (c₁.arValid == 1#1) = true
      · simp only [har, ↓reduceIte, (hArP (beq_iff_eq.mp har)).2.1]
      · simp only [har, Bool.false_eq_true, ↓reduceIte]
  · unfold Bao1xBusEnvState.step
    dsimp only
    rw [← hRV, ← hRr, ← hRRem, ← hRId, ← hArV]
    by_cases hr1 : (env₁.rValid == 1#1) = true
    · simp only [hr1, ↓reduceIte]
      by_cases hrr0 : (c₁.rReady == 0#1) = true
      · simp only [hrr0, ↓reduceIte]
      · simp only [hrr0, Bool.false_eq_true, ↓reduceIte]
        by_cases hrm : (env₁.rRem != 0#8) = true
        · simp only [hrm, ↓reduceIte]
        · simp only [hrm, Bool.false_eq_true, ↓reduceIte]
          by_cases har : (c₁.arValid == 1#1) = true
          · simp only [har, ↓reduceIte, (hArP (beq_iff_eq.mp har)).2.2]
          · simp only [har, Bool.false_eq_true, ↓reduceIte]
    · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
      by_cases har : (c₁.arValid == 1#1) = true
      · simp only [har, ↓reduceIte, (hArP (beq_iff_eq.mp har)).2.2]
      · simp only [har, Bool.false_eq_true, ↓reduceIte]
  · unfold Bao1xBusEnvState.step
    dsimp only
    rw [← hWV, ← hAwV, ← hAwPnd, ← hBId]
    by_cases hwf : ((c₁.wValid == 1#1) && ((c₁.awValid == 1#1) || env₁.awPending)) = true
    · simp only [hwf, ↓reduceIte]
      cases hAp : env₁.awPending
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [hAp, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hwf
        exact (hAwP hwf.2).2
      · simp only [↓reduceIte]
        exact (hAwPndEq hAp).2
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
  subst hSv; subst hPw; subst hIb; subst hFa; subst hFd
  refine ⟨?_, ?_, ?_⟩
  · intro hAr
    dsimp only [DbusAxi.dbusAxiFullOut, QCombModule.eval, mkCombE, DbusAxi.dbusAxiFullOutBody,
      DbusAxi.haltWhen, DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
      DbusAxi.DbusAxiOut, DbusAxi.DbusAxiOutRec.qtype, DbusAxi.DbusCmdStage,
      DbusAxi.DbusCmdStageRec.qtype, DbusAxi.DbusCmdPayload, DbusAxi.DbusCmdPayloadRec.qtype,
      DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype, AxiSlaveAddrChan.qtype, AxiWChan.qtype,
      AxiWPayload.qtype, AxiBurst.toQ, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct] at hAr
    rcases bv1_cases sv1 with rfl | rfl
    · simp only [bv1_and_z_l] at hAr; exact absurd hAr (by decide)
    · rcases bv1_cases swr1 with rfl | rfl
      · rcases bv1_cases fa1 with rfl | rfl
        · simp only [bv1_and_z_l, bv1_and_z_r] at hAr; exact absurd hAr (by decide)
        · rcases bv1_cases ib1 with rfl | rfl
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f,
              bv1_and_z_l, bv1_and_z_r] at hAr; exact absurd hAr (by decide)
      · simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f,
          bv1_and_z_r] at hAr; exact absurd hAr (by decide)
  · intro hAw
    dsimp only [DbusAxi.dbusAxiFullOut, QCombModule.eval, mkCombE, DbusAxi.dbusAxiFullOutBody,
      DbusAxi.haltWhen, DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
      DbusAxi.DbusAxiOut, DbusAxi.DbusAxiOutRec.qtype, DbusAxi.DbusCmdStage,
      DbusAxi.DbusCmdStageRec.qtype, DbusAxi.DbusCmdPayload, DbusAxi.DbusCmdPayloadRec.qtype,
      DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype, AxiSlaveAddrChan.qtype, AxiWChan.qtype,
      AxiWPayload.qtype, AxiBurst.toQ, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct] at hAw
    rcases bv1_cases sv1 with rfl | rfl
    · simp only [bv1_and_z_l] at hAw; exact absurd hAw (by decide)
    · rcases bv1_cases swr1 with rfl | rfl
      · simp only [bv1_and_z_r] at hAw; exact absurd hAw (by decide)
      · rcases bv1_cases fa1 with rfl | rfl
        · simp only [bv1_and_z_l, bv1_and_z_r] at hAw; exact absurd hAw (by decide)
        · rcases bv1_cases ib1 with rfl | rfl
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · simp only [show ((1#1 : BitVec 1) == 0#1) = false by decide, bv1_ofBool_f,
              bv1_and_z_l, bv1_and_z_r] at hAw; exact absurd hAw (by decide)
  · intro hSv1
    subst hSv1
    obtain ⟨hWr, hAd, hMk, hSz, hLs⟩ := hSp rfl
    subst hWr; subst hAd; subst hMk; subst hSz; subst hLs
    dsimp only [DbusAxi.dbusAxiFullOut, QCombModule.eval, mkCombE, DbusAxi.dbusAxiFullOutBody,
      DbusAxi.haltWhen, DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
      DbusAxi.DbusAxiOut, DbusAxi.DbusAxiOutRec.qtype, DbusAxi.DbusCmdStage,
      DbusAxi.DbusCmdStageRec.qtype, DbusAxi.DbusCmdPayload, DbusAxi.DbusCmdPayloadRec.qtype,
      DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype, AxiSlaveAddrChan.qtype, AxiWChan.qtype,
      AxiWPayload.qtype, AxiBurst.toQ, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct]
    exact ⟨rfl, rfl⟩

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
  rcases st with ⟨⟨stR, sAr, mAv, mSel, mDec, mRc, ⟨⟩⟩, ⟨tc, thr, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hCur ⊢
  dsimp only [addrRouterEval, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
    CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
    AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct]
  rcases bv1_cases stR with rfl | rfl
  · have hMAv0 : mAv = 0#1 := by
      rcases bv1_cases mAv with rfl | rfl; rfl; cases (hCur (Or.inl rfl)).1
    have hMRc0 : mRc = 0#1 := by
      rcases bv1_cases mRc with rfl | rfl; rfl; cases (hCur (Or.inr rfl)).1
    subst hMAv0; subst hMRc0
    rcases bv1_cases sAvalid with rfl | rfl <;> rcases bv1_cases sAr with rfl | rfl
    · simp
    · simp
    · intro hOut
      have hP := hNew rfl
      refine ⟨?_, by simp, rfl, hP⟩
      generalize (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
        (.var top4)).interp = d at hOut ⊢
      rcases d with ⟨hit, sel⟩
      rcases bv1_cases hit with rfl | rfl
      · simp only [bv1_and_z_r, bv1_and_o_l, bv1_or_o_l,
          show ((0#1 : BitVec 1) == 0#1) = true by decide,
          show ((0#1 : BitVec 1) != 0#1) = false by decide,
          bv1_ofBool_t, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
      · simp only [bv1_and_z_r, bv1_and_o_l, bv1_or_z_l,
          show ((0#1 : BitVec 1) == 0#1) = true by decide,
          show ((1#1 : BitVec 1) == 0#1) = false by decide,
          show ((0#1 : BitVec 1) != 0#1) = false by decide,
          bv1_ofBool_t, bv1_ofBool_f, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
        rcases hOut with h1 | h2
        · split at h1
          · rename_i hc; exact bv1_eq_one_of_ne_zero hc
          · simp at h1
        · simp at h2
    · simp
  · intro hOut
    simp only [bv1_and_z_l, bv1_and_o_l,
      show ((0#1 : BitVec 1) == 0#1) = true by decide,
      show ((1#1 : BitVec 1) == 0#1) = false by decide,
      show ((0#1 : BitVec 1) != 0#1) = false by decide,
      show ((1#1 : BitVec 1) != 0#1) = true by decide,
      bv1_ofBool_t, bv1_ofBool_f, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
    rcases bv1_cases mAv with rfl | rfl <;> rcases bv1_cases mRc with rfl | rfl <;>
    rcases bv1_cases mAready with rfl | rfl <;> rcases bv1_cases mRcReady with rfl | rfl <;>
    simp only [bv1_and_z_l, bv1_and_z_r, bv1_and_o_l,
      show ((0#1 : BitVec 1) == 0#1) = true by decide,
      show ((1#1 : BitVec 1) == 0#1) = false by decide,
      bv1_ofBool_t, bv1_ofBool_f] at hOut ⊢
    all_goals first
      | (rcases hOut with h | h <;> exact absurd h (by decide))
      | (have hc := hCur (Or.inl rfl); exact ⟨trivial, trivial, hc.2.1, hc.2.2⟩)
      | (have hc := hCur (Or.inr rfl); exact ⟨trivial, trivial, hc.2.1, hc.2.2⟩)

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
  rcases st with ⟨⟨stR, sAr, mAv, mSel, mDec, mRc, ⟨⟩⟩, ⟨tc, thr, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hMAv ⊢
  dsimp only [addrRouterEval, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
    CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
    AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct]
  rcases bv1_cases sAvalid with rfl | rfl
  · simp only [bv1_and_z_l, bv1_and_z_r, bv1_or_z_r,
      show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => ?_, fun h => absurd h (by decide), fun hS hD => ⟨hS, hD⟩⟩
    rcases bv1_cases mAv with rfl | rfl
    · simp only [bv1_and_z_l] at h; exact absurd h (by decide)
    · exact hMAv rfl
  · rw [hM2 rfl]
    rcases bv1_cases stR with rfl | rfl <;> rcases bv1_cases sAr with rfl | rfl <;>
    simp only [bv1_and_z_l, bv1_and_z_r, bv1_and_o_l, bv1_or_z_l, bv1_or_z_r,
      show ((0#1 : BitVec 1) == 0#1) = true by decide,
      show ((1#1 : BitVec 1) == 0#1) = false by decide,
      show ((0#1 : BitVec 1) != 0#1) = false by decide,
      show ((1#1 : BitVec 1) != 0#1) = true by decide,
      bv1_ofBool_t, bv1_ofBool_f, Bool.false_eq_true, ↓reduceIte]
    · refine ⟨fun _ => trivial, fun h => ⟨trivial, ?_⟩, fun _ hD => ⟨trivial, ?_⟩⟩
      · simp only [h, show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]
      · split <;> simp [hD]
    · refine ⟨fun h => ?_, fun h => absurd h (by decide), fun hS hD => ⟨hS, hD⟩⟩
      rcases bv1_cases mAv with rfl | rfl
      · simp only [bv1_and_z_l] at h; exact absurd h (by decide)
      · exact hMAv rfl
    · refine ⟨fun h => ?_, fun h => absurd h (by decide), fun hS hD => ⟨hS, hD⟩⟩
      rcases bv1_cases mAv with rfl | rfl
      · simp only [bv1_and_z_l] at h; exact absurd h (by decide)
      · exact hMAv rfl
    · refine ⟨fun h => ?_, fun h => absurd h (by decide), fun hS hD => ⟨hS, hD⟩⟩
      rcases bv1_cases mAv with rfl | rfl
      · simp only [bv1_and_z_l] at h; exact absurd h (by decide)
      · exact hMAv rfl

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
  subst hTc; subst hArb; subst hMv; subst hSr
  rcases bv1_cases intArV with rfl | rfl
  · rcases bv1_cases rst with rfl | rfl
    · dsimp only [rdMasterEval, mkRdIn, stepCrossbarRdMaster, stepArbiter1, stepAddrSimpleSlice,
        mkCrossbarAddrPayload, qResetIf, qStepUpDown, RdMasterPubEq, AxiAddrSlicePubEq,
        AxiAddrSliceState.qtype, CrossbarRdMasterState.qtype,
        QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
        QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct]
      simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨trivial, rfl, rfl, rfl, fun hV' => ?_⟩, rfl, rfl, fun hV => by rw [hPay hV]⟩
      rcases bv1_cases sr1 with rfl | rfl
      · rcases bv1_cases mArr with rfl | rfl
        · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true,
            ↓reduceIte] at hV' ⊢
          exact hPay hV'
        · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide,
            show ((1#1 : BitVec 1) != 0#1) = true by decide, Bool.false_eq_true, ↓reduceIte] at hV'
          exact absurd hV' (by decide)
      · simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte] at hV'
        exact absurd ((bv1_and_z_r _).symm.trans hV') (by decide)
    · dsimp only [rdMasterEval, mkRdIn, stepCrossbarRdMaster, stepArbiter1, stepAddrSimpleSlice,
        mkCrossbarAddrPayload, qResetIf, qStepUpDown, RdMasterPubEq, AxiAddrSlicePubEq,
        AxiAddrSliceState.qtype, CrossbarRdMasterState.qtype,
        QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
        QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct]
      simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]
      exact ⟨⟨trivial, trivial, trivial, trivial, fun _ => trivial⟩, rfl, rfl,
        fun hV => by rw [hPay hV]⟩
  · rw [hSAr rfl]
    rcases bv1_cases rst with rfl | rfl
    · dsimp only [rdMasterEval, mkRdIn, stepCrossbarRdMaster, stepArbiter1, stepAddrSimpleSlice,
        mkCrossbarAddrPayload, qResetIf, qStepUpDown, RdMasterPubEq, AxiAddrSlicePubEq,
        AxiAddrSliceState.qtype, CrossbarRdMasterState.qtype,
        QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
        QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct]
      simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨trivial, rfl, rfl, rfl, fun hV' => ?_⟩, rfl, rfl, fun hV => by rw [hPay hV]⟩
      rcases bv1_cases sr1 with rfl | rfl
      · rcases bv1_cases mArr with rfl | rfl
        · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true,
            ↓reduceIte] at hV' ⊢
          exact hPay hV'
        · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide,
            show ((1#1 : BitVec 1) != 0#1) = true by decide, Bool.false_eq_true, ↓reduceIte] at hV'
          exact absurd hV' (by decide)
      · simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]
        rfl
    · dsimp only [rdMasterEval, mkRdIn, stepCrossbarRdMaster, stepArbiter1, stepAddrSimpleSlice,
        mkCrossbarAddrPayload, qResetIf, qStepUpDown, RdMasterPubEq, AxiAddrSlicePubEq,
        AxiAddrSliceState.qtype, CrossbarRdMasterState.qtype,
        QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
        QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct]
      simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]
      exact ⟨⟨trivial, trivial, trivial, trivial, fun _ => trivial⟩, rfl, rfl,
        fun hV => by rw [hPay hV]⟩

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
  have hAW : ∀ (aw1 aw2 : AxiSlaveAddrChan.qtype.interp) (iAw : BitVec 1),
      (iAw = 1#1 → aw1 = aw2) →
      let gVal := arb1.2.1; let gEnc := arb1.2.2.1
      let pay1 := (mkCrossbarAddrPayload (var := QType.interp) (fn := QType.interpFn)
        (.var aw1) (.var (BitVec.ofBool (gEnc == 0#1) &&& qget(aw1.id)))).interp
      let pay2 := (mkCrossbarAddrPayload (var := QType.interp) (fn := QType.interpFn)
        (.var aw2) (.var (BitVec.ofBool (gEnc == 0#1) &&& qget(aw2.id)))).interp
      AxiAddrSlicePubEq
        (stepAddrSimpleSlice (var := QType.interp) (fn := QType.interpFn)
          (.var rst) (.var (gVal &&& iAw)) (.var pay1) (.var mAwr)
          (.var (ap1, amv1, asr1, ()))).interp
        (stepAddrSimpleSlice (var := QType.interp) (fn := QType.interpFn)
          (.var rst) (.var (gVal &&& iAw)) (.var pay2) (.var mAwr)
          (.var (ap2, amv1, asr1, ()))).interp := by
    intro aw1 aw2 iAw hEq
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases iAw with rfl | rfl
      · dsimp only [stepAddrSimpleSlice, qResetIf, AxiAddrSlicePubEq, AxiAddrSliceState.qtype,
          QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
          QType.defaultStruct]
        simp only [bv1_and_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, trivial, fun hV' => ?_⟩
        rcases bv1_cases asr1 with rfl | rfl
        · rcases bv1_cases mAwr with rfl | rfl
          · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true,
              ↓reduceIte] at hV' ⊢
            exact hAp hV'
          · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide,
              show ((1#1 : BitVec 1) != 0#1) = true by decide,
              Bool.false_eq_true, ↓reduceIte] at hV'
            exact absurd hV' (by decide)
        · simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte] at hV'
          exact absurd hV' (by decide)
      · rw [hEq rfl]
        dsimp only [stepAddrSimpleSlice, qResetIf, AxiAddrSlicePubEq, AxiAddrSliceState.qtype,
          QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
          QType.defaultStruct]
        simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, rfl, fun hV' => ?_⟩
        rcases bv1_cases asr1 with rfl | rfl
        · rcases bv1_cases mAwr with rfl | rfl
          · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true,
              ↓reduceIte] at hV' ⊢
            exact hAp hV'
          · simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide,
              show ((1#1 : BitVec 1) != 0#1) = true by decide,
              Bool.false_eq_true, ↓reduceIte] at hV'
            exact absurd hV' (by decide)
        · simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]
    · dsimp only [stepAddrSimpleSlice, qResetIf, AxiAddrSlicePubEq, AxiAddrSliceState.qtype,
        QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
        QType.defaultStruct]
      simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]
      trivial
  have hAWSub := hAW sAw₁ sAw₂ intAwV hSAw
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
  have hWNext :
      AxiWSkidSlicePubEq
        (stepWSkidSlice (var := QType.interp) (fn := QType.interpFn)
          (.var rst) (.var (intWV &&& own1.2.2.2.1)) (.var (wd1, ws1, wl1, ())) (.var mWr)
          (.var (((md1, ms1, ml1, ()), wmv1, ()), wsr1,
            ((td1, ts1, tl1, ()), wtv1, ()), ()))).interp
        (stepWSkidSlice (var := QType.interp) (fn := QType.interpFn)
          (.var rst) (.var (intWV &&& own1.2.2.2.1)) (.var (wd2, ws2, wl2, ())) (.var mWr)
          (.var (((md2, ms2, ml2, ()), wmv1, ()), wsr1,
            ((td2, ts2, tl2, ()), wtv1, ()), ()))).interp
      := by
    rcases bv1_cases rst with rfl | rfl
    · dsimp only [stepWSkidSlice, qResetIf, AxiWSkidSlicePubEq, AxiWPayPubEq,
        AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiWPayload.qtype,
        QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct]
      simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, trivial, fun hM' => ?_, trivial, fun hT' => ?_⟩
      · rcases bv1_cases wsr1 with rfl | rfl <;> rcases bv1_cases mWr with rfl | rfl <;>
        rcases bv1_cases wmv1 with rfl | rfl <;>
        simp only [bv1_and_z_l, bv1_and_o_l, bv1_and_o_r, bv1_or_z_r, bv1_or_o_r,
          show ((0#1 : BitVec 1) == 0#1) = true by decide,
          show ((1#1 : BitVec 1) == 0#1) = false by decide,
          show ((0#1 : BitVec 1) != 0#1) = false by decide,
          show ((1#1 : BitVec 1) != 0#1) = true by decide,
          bv1_ofBool_t, bv1_ofBool_f, Bool.false_eq_true, ↓reduceIte] at hM' ⊢
        all_goals first
          | exact hWVal hM' | exact hWtP hM' | exact hWmP rfl | exact absurd hM' (by decide)
      · rcases bv1_cases wsr1 with rfl | rfl <;> rcases bv1_cases mWr with rfl | rfl <;>
        rcases bv1_cases wmv1 with rfl | rfl <;>
        simp only [bv1_and_z_l, bv1_and_o_l, bv1_and_o_r,
          show ((0#1 : BitVec 1) == 0#1) = true by decide,
          show ((1#1 : BitVec 1) == 0#1) = false by decide,
          show ((0#1 : BitVec 1) != 0#1) = false by decide,
          show ((1#1 : BitVec 1) != 0#1) = true by decide,
          bv1_ofBool_t, bv1_ofBool_f, Bool.false_eq_true, ↓reduceIte] at hT' ⊢
        all_goals first | exact hWVal hT' | exact hWtP hT' | exact absurd hT' (by decide)
    · dsimp only [stepWSkidSlice, qResetIf, AxiWSkidSlicePubEq, AxiWPayPubEq,
        AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiWPayload.qtype,
        QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct]
      simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]
      trivial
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
  dsimp only [WrMasterPubEq]
  refine ⟨⟨hOwnArb.1, hOwnArb.2, ?_, ?_⟩, ?_, ?_, ?_, fun hV => ?_, ?_, fun hV => ?_⟩
  · rw [h1.1, h2.1]; exact hAWSub
  · rw [h1.2.1, h2.2.1]; exact hWNext
  · rw [h1.2.2.1, h2.2.2.1]
  · rw [h1.2.2.2.1, h2.2.2.2.1]
  · exact (congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) h1.2.2.2.2.1).trans
      (congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) h2.2.2.2.2.1).symm
  · rw [h1.2.2.2.2.1, h2.2.2.2.2.1]
    have hV' : amv1 = 1#1 :=
      (congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) h1.2.2.2.2.1).symm.trans hV
    rw [hAp hV']
  · exact (congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) h1.2.2.2.2.2).trans
      (congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) h2.2.2.2.2.2).symm
  · have hV' : wmv1 = 1#1 :=
      (congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) h1.2.2.2.2.2).symm.trans hV
    have hp1 := congrArg (fun c : AxiWChan.qtype.interp => qget(c.payload)) h1.2.2.2.2.2
    have hp2 := congrArg (fun c : AxiWChan.qtype.interp => qget(c.payload)) h2.2.2.2.2.2
    dsimp only [AxiWPayPubEq]
    have hStrb :
        qget((wrMasterEval ((own1, arb1, (ap1, amv1, asr1, ()),
          (((md1, ms1, ml1, ()), wmv1, ()), wsr1, ((td1, ts1, tl1, ()), wtv1, ()), ()), ()),
          mkWrIn rst sAw₁ (wd1, ws1, wl1, ()) intAwV intWV intBr mAwr mWr mBv)).2
          .mW.payload.strb) =
        qget((wrMasterEval ((own1, arb1, (ap2, amv1, asr1, ()),
          (((md2, ms2, ml2, ()), wmv1, ()), wsr1, ((td2, ts2, tl2, ()), wtv1, ()), ()), ()),
          mkWrIn rst sAw₂ (wd2, ws2, wl2, ()) intAwV intWV intBr mAwr mWr mBv)).2
          .mW.payload.strb) :=
      (congrArg (fun p : AxiWPayload.qtype.interp => qget(p.strb)) hp1).trans
        ((hWmP hV').1.trans (congrArg (fun p : AxiWPayload.qtype.interp => qget(p.strb)) hp2).symm)
    have hLast :
        qget((wrMasterEval ((own1, arb1, (ap1, amv1, asr1, ()),
          (((md1, ms1, ml1, ()), wmv1, ()), wsr1, ((td1, ts1, tl1, ()), wtv1, ()), ()), ()),
          mkWrIn rst sAw₁ (wd1, ws1, wl1, ()) intAwV intWV intBr mAwr mWr mBv)).2
          .mW.payload.last) =
        qget((wrMasterEval ((own1, arb1, (ap2, amv1, asr1, ()),
          (((md2, ms2, ml2, ()), wmv1, ()), wsr1, ((td2, ts2, tl2, ()), wtv1, ()), ()), ()),
          mkWrIn rst sAw₂ (wd2, ws2, wl2, ()) intAwV intWV intBr mAwr mWr mBv)).2
          .mW.payload.last) :=
      (congrArg (fun p : AxiWPayload.qtype.interp => qget(p.last)) hp1).trans
        ((hWmP hV').2.trans (congrArg (fun p : AxiWPayload.qtype.interp => qget(p.last)) hp2).symm)
    exact ⟨hStrb, hLast⟩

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
  rcases bv1_cases rst with rfl | rfl
  · dsimp only [wrMasterEval, mkWrIn, stepCrossbarWrMaster, stepAddrSimpleSlice, stepWSkidSlice,
      qResetIf, CrossbarWrMasterState.qtype, AxiAddrSliceState.qtype, AxiWSkidSliceState.qtype,
      AxiWSliceStage.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [bv1_and_z_l, bv1_and_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rcases bv1_cases asr with rfl | rfl <;> rcases bv1_cases mAwr with rfl | rfl <;> rfl,
           by rcases bv1_cases wsr with rfl | rfl <;> rcases bv1_cases mWr with rfl | rfl <;> rfl,
           by rcases bv1_cases wsr with rfl | rfl <;> rcases bv1_cases mWr with rfl | rfl <;> rfl⟩
  · dsimp only [wrMasterEval, mkWrIn, stepCrossbarWrMaster, stepAddrSimpleSlice, stepWSkidSlice,
      qResetIf, CrossbarWrMasterState.qtype, AxiAddrSliceState.qtype, AxiWSkidSliceState.qtype,
      AxiWSliceStage.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]
    trivial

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
  rcases ad with ⟨⟨rSt, rId, rAd, rBu, rSz, rArr, ⟨rRi, rRd, rRr, rRl, rRv, ⟨⟩⟩,
                   ⟨rMa, rMp, rMv, ⟨⟩⟩, rMRr, ⟨⟩⟩,
                  ⟨wSt, wId, wAd, wBu, wSz, wBa, wFt, ⟨wAw, wWr, wBi, wBr, wBv, ⟨⟩⟩,
                   ⟨wMa, wMp, wMv, ⟨⟩⟩, ⟨wMd, wMs, wMv2, ⟨⟩⟩, wMBr, ⟨⟩⟩, ⟨⟩⟩
  rcases inp₁ with ⟨rst1, ⟨awI1, awA1, awL1, awS1, awB1, awK1, awC1, awP1, awV1, ⟨⟩⟩,
                    ⟨wD1, wS1, wL1, wV1, ⟨⟩⟩, sBr1,
                    ⟨arI1, arA1, arL1, arS1, arB1, arK1, arC1, arP1, arV1, ⟨⟩⟩, sRr1,
                    mAwr1, mWr1, ⟨mBr1, mBv1, ⟨⟩⟩, mArr1, ⟨mRd1, mRr1, mRv1, ⟨⟩⟩, ⟨⟩⟩
  rcases inp₂ with ⟨rst2, ⟨awI2, awA2, awL2, awS2, awB2, awK2, awC2, awP2, awV2, ⟨⟩⟩,
                    ⟨wD2, wS2, wL2, wV2, ⟨⟩⟩, sBr2,
                    ⟨arI2, arA2, arL2, arS2, arB2, arK2, arC2, arP2, arV2, ⟨⟩⟩, sRr2,
                    mAwr2, mWr2, ⟨mBr2, mBv2, ⟨⟩⟩, mArr2, ⟨mRd2, mRr2, mRv2, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at *
  injection hMB with hMBr hMB; injection hMB with hMBv _
  injection hMR with hMRd hMR; injection hMR with hMRr hMR; injection hMR with hMRv _
  subst hRst; subst hAw0₁; subst hAw0₂; subst hW0₁; subst hW0₂
  subst hSBr; subst hArV; subst hSRr; subst hMAwr; subst hMWr; subst hMBr; subst hMBv
  subst hMArr; subst hMRd; subst hMRr; subst hMRv
  rcases bv1_cases arV1 with rfl | rfl
  · dsimp only [QSeqModule.stepFn, qAxiAxilAdapter, mkSeq, stepAdapterRd, stepAdapterWr, qResetIf,
      AxiAxilAdapterState.qtype, AxiAxilAdapterIn.qtype, AdapterRdState.qtype, AdapterWrState.qtype,
      AxiAdapterAddrChan.qtype, AxiAdapterWChan.qtype, AxiWrSlaveOut.qtype, AxiRNoUserChan.qtype,
      AxiLiteAddr.qtype, AxiLiteW.qtype, AxiLiteB.qtype, AxiLiteR.qtype,
      AdapterRdFsm.idle, AdapterRdFsm.burst, AdapterRdFsm.toQ, AdapterWrFsm.idle, AdapterWrFsm.data,
      AdapterWrFsm.resp, AdapterWrFsm.reserved2, AdapterWrFsm.toQ, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct]
    simp only [bv1_and_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · have hEq := hArP rfl
    injection hEq with h1 hEq; injection hEq with h2 hEq; injection hEq with h3 hEq
    injection hEq with h4 hEq; injection hEq with h5 hEq; injection hEq with h6 hEq
    injection hEq with h7 hEq; injection hEq with h8 _
    subst h1 h2 h3 h4 h5 h6 h7 h8
    dsimp only [QSeqModule.stepFn, qAxiAxilAdapter, mkSeq, stepAdapterRd, stepAdapterWr, qResetIf,
      AxiAxilAdapterState.qtype, AxiAxilAdapterIn.qtype, AdapterRdState.qtype, AdapterWrState.qtype,
      AxiAdapterAddrChan.qtype, AxiAdapterWChan.qtype, AxiWrSlaveOut.qtype, AxiRNoUserChan.qtype,
      AxiLiteAddr.qtype, AxiLiteW.qtype, AxiLiteB.qtype, AxiLiteR.qtype,
      AdapterRdFsm.idle, AdapterRdFsm.burst, AdapterRdFsm.toQ, AdapterWrFsm.idle, AdapterWrFsm.data,
      AdapterWrFsm.resp, AdapterWrFsm.reserved2, AdapterWrFsm.toQ, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct]
    simp only [bv1_and_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem qv3_get_cases {α : Type} (x0 x1 x2 : α) (i : Fin 3) :
    match i.val with
    | 0 => qvec3Get (qv3 x0 x1 x2) i = x0
    | 1 => qvec3Get (qv3 x0 x1 x2) i = x1
    | _ => qvec3Get (qv3 x0 x1 x2) i = x2 := by
  rcases i with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ => rfl

private theorem qget_rdSt (a : CrossbarAddrRouterState.qtype.interp)
    (b : Arbiter4State.qtype.interp) (c : CrossbarRdDecerrState.qtype.interp)
    (m0 m1 m2 : CrossbarRdMasterState.qtype.interp) :
    let _s := mkRdSt a b c m0 m1 m2
    qget(_s.addr) = a ∧ qget(_s.rArb) = b ∧ qget(_s.decerr) = c ∧
    qget(_s.masters) = qv3 m0 m1 m2 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem qget_wrSt (a : CrossbarAddrRouterState.qtype.interp) (w : BitVec 1)
    (b : Arbiter4State.qtype.interp) (s0 : CrossbarWrSlaveState.qtype.interp)
    (m0 m1 m2 : CrossbarWrMasterState.qtype.interp) :
    let _s := mkWrSt a w b s0 m0 m1 m2
    qget(_s.addr) = a ∧ qget(_s.mWcValid) = w ∧ qget(_s.bArb) = b ∧ qget(_s.s0) = s0 ∧
    qget(_s.masters) = qv3 m0 m1 m2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem qget_wrSt_s0 (a : CrossbarAddrRouterState.qtype.interp) (w : BitVec 1)
    (b : Arbiter4State.qtype.interp) (s0 : CrossbarWrSlaveState.qtype.interp)
    (m0 m1 m2 : CrossbarWrMasterState.qtype.interp) :
    let _s := mkWrSt a w b s0 m0 m1 m2
    qget(_s.s0.wSelectValid) = qget(s0.wSelectValid) ∧
    qget(_s.s0.wSelect) = qget(s0.wSelect) :=
  ⟨rfl, rfl⟩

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
  match ms1, ms2, ps1, ps2 with
  | .cons m0_1 (.cons m1_1 (.cons m2_1 .nil)), .cons m0_2 (.cons m1_2 (.cons m2_2 .nil)),
    .cons p0_1 (.cons p1_1 (.cons p2_1 .nil)), .cons p0_2 (.cons p1_2 (.cons p2_2 .nil)) =>
  rcases hPub with ⟨hAddr, hArb, hDec, hMs⟩
  dsimp only [QPath.get, QType.structGetAt] at hAddr hArb hDec
  injection hArb with hRg hArb; injection hArb with hRgv hArb
  injection hArb with hRge hArb; injection hArb with hRmk _
  injection hDec with hDr hDec; injection hDec with hDl hDec
  injection hDec with hDv hDec; injection hDec with hDln _
  subst hAddr hRg hRgv hRge hRmk hDr hDl hDv hDln
  obtain ⟨ha0, hri0, hrr0, hrl0, hru0, hrv0⟩ := hMRd ⟨0, by decide⟩
  obtain ⟨ha1, hri1, hrr1, hrl1, hru1, hrv1⟩ := hMRd ⟨1, by decide⟩
  obtain ⟨ha2, hri2, hrr2, hrl2, hru2, hrv2⟩ := hMRd ⟨2, by decide⟩
  have ha0' : qget(p0_1.arready) = qget(p0_2.arready) := ha0
  have hri0' : qget(p0_1.rid) = qget(p0_2.rid) := hri0
  have hrl0' : qget(p0_1.rlast) = qget(p0_2.rlast) := hrl0
  have hrv0' : qget(p0_1.rvalid) = qget(p0_2.rvalid) := hrv0
  have ha1' : qget(p1_1.arready) = qget(p1_2.arready) := ha1
  have hri1' : qget(p1_1.rid) = qget(p1_2.rid) := hri1
  have hrl1' : qget(p1_1.rlast) = qget(p1_2.rlast) := hrl1
  have hrv1' : qget(p1_1.rvalid) = qget(p1_2.rvalid) := hrv1
  have ha2' : qget(p2_1.arready) = qget(p2_2.arready) := ha2
  have hri2' : qget(p2_1.rid) = qget(p2_2.rid) := hri2
  have hrl2' : qget(p2_1.rlast) = qget(p2_2.rlast) := hrl2
  have hrv2' : qget(p2_1.rvalid) = qget(p2_2.rvalid) := hrv2
  have hD1 := stepCrossbarRdFn_decompose addr1 rg1 rgv1 rge1 rmk1 dr1 dl1 dv1 dln1
    m0_1 m1_1 m2_1 0#1 sAr₁ sRready p0_1 p1_1 p2_1
  have hD2 := stepCrossbarRdFn_decompose addr1 rg1 rgv1 rge1 rmk1 dr1 dl1 dv1 dln1
    m0_2 m1_2 m2_2 0#1 sAr₂ sRready p0_2 p1_2 p2_2
  have hSArOf : ∀ b : BitVec 1, (qget(addr1.ctrl.mAvalid) &&& b) = 1#1 → sAr₁ = sAr₂ := by
    intro b h
    rcases bv1_cases qget(addr1.ctrl.mAvalid) with h0 | h1
    · rw [h0, bv1_and_z_l] at h; exact absurd h (by decide)
    · exact hArP (Or.inr (Or.inl h1))
  let mSel : BitVec 2 := qget(addr1.ctrl.mSelect)
  have hm0 : RdMasterPubEq m0_1 m0_2 := by
    have h := hMs ⟨0, by decide⟩
    dsimp only [qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt] at h; exact h
  have hm1 : RdMasterPubEq m1_1 m1_2 := by
    have h := hMs ⟨1, by decide⟩
    dsimp only [qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt] at h; exact h
  have hm2 : RdMasterPubEq m2_1 m2_2 := by
    have h := hMs ⟨2, by decide⟩
    dsimp only [qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt] at h; exact h
  have hM0 := rdMasterEval_pubEq hm0 0#1 sAr₁ sAr₂
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
    (rgv1 &&& sRready &&& BitVec.ofBool (rge1 == 0#2))
    qget(p0_1.arready) qget(p0_1.rlast) qget(p0_1.rvalid) (hSArOf _)
  have hM1 := rdMasterEval_pubEq hm1 0#1 sAr₁ sAr₂
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
    (rgv1 &&& sRready &&& BitVec.ofBool (rge1 == 1#2))
    qget(p1_1.arready) qget(p1_1.rlast) qget(p1_1.rvalid) (hSArOf _)
  have hM2 := rdMasterEval_pubEq hm2 0#1 sAr₁ sAr₂
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
    (rgv1 &&& sRready &&& BitVec.ofBool (rge1 == 2#2))
    qget(p2_1.arready) qget(p2_1.rlast) qget(p2_1.rvalid) (hSArOf _)
  have hDecEq :
      (if (BitVec.ofBool (dv1 == 0#1) &&& qget(addr1.ctrl.mRcValid) != 0#1) = true
       then qget(sAr₁.id) else dr1) =
      (if (BitVec.ofBool (dv1 == 0#1) &&& qget(addr1.ctrl.mRcValid) != 0#1) = true
       then qget(sAr₂.id) else dr1) ∧
      (if (qget(addr1.ctrl.mRcValid) != 0#1) = true then BitVec.ofBool (qget(sAr₁.len) == 0#8)
       else dl1) =
      (if (qget(addr1.ctrl.mRcValid) != 0#1) = true then BitVec.ofBool (qget(sAr₂.len) == 0#8)
       else dl1) ∧
      (if (qget(addr1.ctrl.mRcValid) != 0#1) = true then qget(sAr₁.len) else dln1) =
      (if (qget(addr1.ctrl.mRcValid) != 0#1) = true then qget(sAr₂.len) else dln1) := by
    rcases bv1_cases qget(addr1.ctrl.mRcValid) with h0 | h1
    · simp only [h0, bv1_and_z_r, show ((0#1 : BitVec 1) != 0#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]; trivial
    · rw [hArP (Or.inr (Or.inr h1))]; exact ⟨rfl, rfl, rfl⟩
  dsimp only [mkArb4, mkRdDec, qv3] at hD1 hD2
  have hL1 : ((addr1, (rg1, rgv1, rge1, rmk1, PUnit.unit), (dr1, dl1, dv1, dln1, PUnit.unit),
      QVec.cons m0_1 (QVec.cons m1_1 (QVec.cons m2_1 QVec.nil)), PUnit.unit) :
      CrossbarRdState.qtype.interp) =
      mkRdSt addr1 (rg1, rgv1, rge1, rmk1, ()) (dr1, dl1, dv1, dln1, ()) m0_1 m1_1 m2_1 := rfl
  have hL2 : ((addr1, (rg1, rgv1, rge1, rmk1, PUnit.unit), (dr1, dl1, dv1, dln1, PUnit.unit),
      QVec.cons m0_2 (QVec.cons m1_2 (QVec.cons m2_2 QVec.nil)), PUnit.unit) :
      CrossbarRdState.qtype.interp) =
      mkRdSt addr1 (rg1, rgv1, rge1, rmk1, ()) (dr1, dl1, dv1, dln1, ()) m0_2 m1_2 m2_2 := rfl
  change CrossbarRdPubEq (stepCrossbarRdFn _ _ _ _ _).1 (stepCrossbarRdFn _ _ _ _ _).1 ∧ _
  rw [hL1, hL2, hD1, hD2]
  have hr0' : (rdMasterEval (m0_1, mkRdIn 0#1 sAr₁ (qget(addr1.ctrl.mAvalid) &&&
      BitVec.ofBool (mSel == 0#2)) (rgv1 &&& sRready &&& BitVec.ofBool (rge1 == 0#2))
      qget(p0_1.arready) qget(p0_1.rlast) qget(p0_1.rvalid))).2.1 =
      (rdMasterEval (m0_2, mkRdIn 0#1 sAr₂ (qget(addr1.ctrl.mAvalid) &&&
      BitVec.ofBool (mSel == 0#2)) (rgv1 &&& sRready &&& BitVec.ofBool (rge1 == 0#2))
      qget(p0_1.arready) qget(p0_1.rlast) qget(p0_1.rvalid))).2.1 := hM0.2.1
  have hr1' : (rdMasterEval (m1_1, mkRdIn 0#1 sAr₁ (qget(addr1.ctrl.mAvalid) &&&
      BitVec.ofBool (mSel == 1#2)) (rgv1 &&& sRready &&& BitVec.ofBool (rge1 == 1#2))
      qget(p1_1.arready) qget(p1_1.rlast) qget(p1_1.rvalid))).2.1 =
      (rdMasterEval (m1_2, mkRdIn 0#1 sAr₂ (qget(addr1.ctrl.mAvalid) &&&
      BitVec.ofBool (mSel == 1#2)) (rgv1 &&& sRready &&& BitVec.ofBool (rge1 == 1#2))
      qget(p1_1.arready) qget(p1_1.rlast) qget(p1_1.rvalid))).2.1 := hM1.2.1
  have hr2' : (rdMasterEval (m2_1, mkRdIn 0#1 sAr₁ (qget(addr1.ctrl.mAvalid) &&&
      BitVec.ofBool (mSel == 2#2)) (rgv1 &&& sRready &&& BitVec.ofBool (rge1 == 2#2))
      qget(p2_1.arready) qget(p2_1.rlast) qget(p2_1.rvalid))).2.1 =
      (rdMasterEval (m2_2, mkRdIn 0#1 sAr₂ (qget(addr1.ctrl.mAvalid) &&&
      BitVec.ofBool (mSel == 2#2)) (rgv1 &&& sRready &&& BitVec.ofBool (rge1 == 2#2))
      qget(p2_1.arready) qget(p2_1.rlast) qget(p2_1.rvalid))).2.1 := hM2.2.1
  dsimp only [CrossbarRdPubEq]
  refine ⟨⟨?_, ?_, ?_, fun i => ?_⟩, rfl, rfl, fun i => ?_, fun P hCur hNew => ?_⟩
  · rw [(qget_rdSt _ _ _ _ _ _).1, (qget_rdSt _ _ _ _ _ _).1]
    rw [← ha0', ← hri0', ← hrl0', ← hrv0', ← ha1', ← hri1', ← hrl1', ← hrv1',
        ← ha2', ← hri2', ← hrl2', ← hrv2', hr0', hr1', hr2', ← hArV]
    exact congrArg Prod.fst (addrRouterEval_pubEq 0#1 qget(sAr₁.id) qget(sAr₂.id)
      (qget(sAr₁.addr).extractLsb' 28 4) (qget(sAr₂.addr).extractLsb' 28 4)
      qget(sAr₁.valid) _ 0#1 _ _ _ addr1 fun hv => by rw [hArP (Or.inl hv)]; exact ⟨rfl, rfl⟩)
  · rw [(qget_rdSt _ _ _ _ _ _).2.1, (qget_rdSt _ _ _ _ _ _).2.1]
    rw [← hrl0', ← hrv0', ← hrl1', ← hrv1', ← hrl2', ← hrv2']
  · rw [(qget_rdSt _ _ _ _ _ _).2.2.1, (qget_rdSt _ _ _ _ _ _).2.2.1]
    simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hDecEq.1, hDecEq.2.1, hDecEq.2.2]
  · rw [(qget_rdSt _ _ _ _ _ _).2.2.2, (qget_rdSt _ _ _ _ _ _).2.2.2]
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => rw [← ha0', ← hrl0', ← hrv0']; exact hM0.1
    | 1, _ => rw [← ha1', ← hrl1', ← hrv1']; exact hM1.1
    | 2, _ => rw [← ha2', ← hrl2', ← hrv2']; exact hM2.1
  · rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => rw [← ha0', ← hrl0', ← hrv0']; exact ⟨hM0.2.2.1, hM0.2.2.2⟩
    | 1, _ => rw [← ha1', ← hrl1', ← hrv1']; exact ⟨hM1.2.2.1, hM1.2.2.2⟩
    | 2, _ => rw [← ha2', ← hrl2', ← hrv2']; exact ⟨hM2.2.2.1, hM2.2.2.2⟩
  · exact addrRouterEval_ctrlInv qget(sAr₁.id) (qget(sAr₁.addr).extractLsb' 28 4)
      qget(sAr₁.valid) _ 0#1 _ _ _ addr1 hCur hNew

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
  match ms1, ms2, ps with
  | .cons m0_1 (.cons m1_1 (.cons m2_1 .nil)), .cons m0_2 (.cons m1_2 (.cons m2_2 .nil)),
    .cons p0 (.cons p1 (.cons p2 .nil)) =>
  rcases hPub with ⟨hAddr, hMwc, hArb, hS0, hMs⟩
  rcases hU with ⟨hUMa, hUMwc, hUWs, hUMs⟩
  dsimp only [QPath.get, QType.structGetAt] at hAddr hMwc hArb hS0
  injection hArb with hBg hArb; injection hArb with hBgv hArb
  injection hArb with hBge hArb; injection hArb with hBmk _
  injection hS0 with hWs hS0; injection hS0 with hWd hS0
  injection hS0 with hWv hS0; injection hS0 with hBid hS0; injection hS0 with hBv _
  subst hAddr hMwc hBg hBgv hBge hBmk hWs hWd hWv hBid hBv
  have hD1 := stepCrossbarWrFn_decompose addr1 mwc1 bg1 bgv1 bge1 bmk1
    s0ws1 s0wd1 s0wv1 s0bid1 s0bv1 m0_1 m1_1 m2_1 0#1 sAw₁ sW₁ sBready p0 p1 p2
  have hD2 := stepCrossbarWrFn_decompose addr1 mwc1 bg1 bgv1 bge1 bmk1
    s0ws1 s0wd1 s0wv1 s0bid1 s0bv1 m0_2 m1_2 m2_2 0#1 sAw₂ sW₂ sBready p0 p1 p2
  have hSAwOf : ∀ b : BitVec 1, (qget(addr1.ctrl.mAvalid) &&& b) = 1#1 → sAw₁ = sAw₂ := by
    intro b h
    rcases bv1_cases qget(addr1.ctrl.mAvalid) with h0 | h1
    · rw [h0, bv1_and_z_l] at h; exact absurd h (by decide)
    · exact hAwP (Or.inr (Or.inl h1))
  have hSWOf : ∀ b : BitVec 1,
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& b) = 1#1 →
        AxiWPayPubEq qget(sW₁.payload) qget(sW₂.payload) := by
    intro b h
    rcases bv1_cases qget(sW₁.valid) with h0 | h1
    · rw [h0, bv1_and_z_l, bv1_and_z_l] at h; exact absurd h (by decide)
    · exact hWP h1
  let mSel : BitVec 2 := qget(addr1.ctrl.mSelect)
  let ws2 : BitVec 2 := s0ws1
  have hAw0Z : (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2)) = 0#1 := by
    rcases bv1_cases qget(addr1.ctrl.mAvalid) with h0 | h1
    · rw [h0, bv1_and_z_l]
    · have hm : mSel = AxiAperture.m2.toQ := hUMa h1
      rw [h1, hm]; decide
  have hAw1Z : (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2)) = 0#1 := by
    rcases bv1_cases qget(addr1.ctrl.mAvalid) with h0 | h1
    · rw [h0, bv1_and_z_l]
    · have hm : mSel = AxiAperture.m2.toQ := hUMa h1
      rw [h1, hm]; decide
  have hW0Z :
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&&
        BitVec.ofBool (ws2 == 0#2)) = 0#1 := by
    rcases bv1_cases s0wv1 with h0 | h1
    · rw [h0, bv1_and_z_l, bv1_and_z_r, bv1_and_z_l]
    · have hw : ws2 = 2#2 := hUWs h1
      rw [hw, show BitVec.ofBool ((2#2 : BitVec 2) == 0#2) = 0#1 by decide, bv1_and_z_r]
  have hW1Z :
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&&
        BitVec.ofBool (ws2 == 1#2)) = 0#1 := by
    rcases bv1_cases s0wv1 with h0 | h1
    · rw [h0, bv1_and_z_l, bv1_and_z_r, bv1_and_z_l]
    · have hw : ws2 = 2#2 := hUWs h1
      rw [hw, show BitVec.ofBool ((2#2 : BitVec 2) == 1#2) = 0#1 by decide, bv1_and_z_r]
  have hm0 : WrMasterPubEq m0_1 m0_2 := by
    have h := hMs ⟨0, by decide⟩
    dsimp only [qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt] at h; exact h
  have hm1 : WrMasterPubEq m1_1 m1_2 := by
    have h := hMs ⟨1, by decide⟩
    dsimp only [qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt] at h; exact h
  have hm2 : WrMasterPubEq m2_1 m2_2 := by
    have h := hMs ⟨2, by decide⟩
    dsimp only [qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt] at h; exact h
  have hM0 := wrMasterEval_pubEq hm0 0#1 sAw₁ sAw₂
    qget(sW₁.payload) qget(sW₂.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
    (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 0#2))
    (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 0#2))
    qget(p0.awready) qget(p0.wready) qget(p0.bvalid) (hSAwOf _) (hSWOf _)
  have hM1 := wrMasterEval_pubEq hm1 0#1 sAw₁ sAw₂
    qget(sW₁.payload) qget(sW₂.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
    (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 1#2))
    (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 1#2))
    qget(p1.awready) qget(p1.wready) qget(p1.bvalid) (hSAwOf _) (hSWOf _)
  have hM2 := wrMasterEval_pubEq hm2 0#1 sAw₁ sAw₂
    qget(sW₁.payload) qget(sW₂.payload)
    (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
    (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 2#2))
    (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 2#2))
    qget(p2.awready) qget(p2.wready) qget(p2.bvalid) (hSAwOf _) (hSWOf _)
  have hU0 := hUMs ⟨0, by decide⟩ (by decide)
  have hU1 := hUMs ⟨1, by decide⟩ (by decide)
  have hUn0 := wrMasterEval_unused_pres m0_1 0#1 sAw₁ qget(sW₁.payload)
    (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 0#2)) qget(p0.awready) qget(p0.wready)
    qget(p0.bvalid) hU0.1 hU0.2.1 hU0.2.2
  have hUn1 := wrMasterEval_unused_pres m1_1 0#1 sAw₁ qget(sW₁.payload)
    (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 1#2)) qget(p1.awready) qget(p1.wready)
    qget(p1.bvalid) hU1.1 hU1.2.1 hU1.2.2
  have hM2Dec : qget(sAw₁.valid) = 1#1 →
      (decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
        (.var (qget(sAw₁.addr).extractLsb' 28 4))).interp = (1#1, AxiAperture.m2.toQ) := by
    intro hv; have hm := hAwM2 hv; exact m2Aperture_routes_m2 qget(sAw₁.addr) hm.1 hm.2
  have hWrM2 := addrRouterEval_wrM2 qget(sAw₁.id) (qget(sAw₁.addr).extractLsb' 28 4)
    qget(sAw₁.valid)
    (qMux3 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
      (.var mSel)
      (.var (wrMasterEval (m0_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
        (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
        (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&&
          BitVec.ofBool (ws2 == 0#2))
        (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 0#2))
        qget(p0.awready) qget(p0.wready) qget(p0.bvalid))).2.1)
      (.var (wrMasterEval (m1_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
        (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
        (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&&
          BitVec.ofBool (ws2 == 1#2))
        (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 1#2))
        qget(p1.awready) qget(p1.wready) qget(p1.bvalid))).2.1)
      (.var (wrMasterEval (m2_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
        (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
        (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&&
          BitVec.ofBool (ws2 == 2#2))
        (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 2#2))
        qget(p2.awready) qget(p2.wready) qget(p2.bvalid))).2.1)).interp
    (mwc1 &&& s0wv1) (BitVec.ofBool (s0bv1 == 0#1))
    ((qMux4 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
      (.var bge1) (.var qget(p0.bid)) (.var qget(p1.bid)) (.var qget(p2.bid)) (.var s0bid1)).interp)
    ((bgv1 &&& (qMux4 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
      (.var bge1) (.var qget(p0.bvalid)) (.var qget(p1.bvalid)) (.var qget(p2.bvalid))
      (.var s0bv1)).interp) &&& sBready)
    addr1 hM2Dec hUMa
  have hWLastEq : ∀ rdy : BitVec 1,
      (qget(sW₁.valid) &&& (rdy &&& qget(sW₁.payload.last))) =
      (qget(sW₂.valid) &&& (rdy &&& qget(sW₂.payload.last))) := by
    intro rdy
    rw [← hWV]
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
  dsimp only [mkArb4, mkWrS0, qv3] at hD1 hD2
  have hL1 : ((addr1, mwc1, (bg1, bgv1, bge1, bmk1, PUnit.unit),
      (s0ws1, s0wd1, s0wv1, s0bid1, s0bv1, PUnit.unit),
      QVec.cons m0_1 (QVec.cons m1_1 (QVec.cons m2_1 QVec.nil)), PUnit.unit) :
      CrossbarWrState.qtype.interp) =
      mkWrSt addr1 mwc1 (bg1, bgv1, bge1, bmk1, ())
        (s0ws1, s0wd1, s0wv1, s0bid1, s0bv1, ()) m0_1 m1_1 m2_1 := rfl
  have hL2 : ((addr1, mwc1, (bg1, bgv1, bge1, bmk1, PUnit.unit),
      (s0ws1, s0wd1, s0wv1, s0bid1, s0bv1, PUnit.unit),
      QVec.cons m0_2 (QVec.cons m1_2 (QVec.cons m2_2 QVec.nil)), PUnit.unit) :
      CrossbarWrState.qtype.interp) =
      mkWrSt addr1 mwc1 (bg1, bgv1, bge1, bmk1, ())
        (s0ws1, s0wd1, s0wv1, s0bid1, s0bv1, ()) m0_2 m1_2 m2_2 := rfl
  change CrossbarWrPubEq (stepCrossbarWrFn _ _ _ _ _ _).1 (stepCrossbarWrFn _ _ _ _ _ _).1 ∧ _
  rw [hL1, hL2, hD1, hD2]
  have hA0 : (wrMasterEval (m0_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 0#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 0#2))
      qget(p0.awready) qget(p0.wready) qget(p0.bvalid))).2.1 =
      (wrMasterEval (m0_2, mkWrIn 0#1 sAw₂ qget(sW₂.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 0#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 0#2))
      qget(p0.awready) qget(p0.wready) qget(p0.bvalid))).2.1 := hM0.2.1
  have hA1 : (wrMasterEval (m1_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 1#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 1#2))
      qget(p1.awready) qget(p1.wready) qget(p1.bvalid))).2.1 =
      (wrMasterEval (m1_2, mkWrIn 0#1 sAw₂ qget(sW₂.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 1#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 1#2))
      qget(p1.awready) qget(p1.wready) qget(p1.bvalid))).2.1 := hM1.2.1
  have hA2 : (wrMasterEval (m2_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 2#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 2#2))
      qget(p2.awready) qget(p2.wready) qget(p2.bvalid))).2.1 =
      (wrMasterEval (m2_2, mkWrIn 0#1 sAw₂ qget(sW₂.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 2#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 2#2))
      qget(p2.awready) qget(p2.wready) qget(p2.bvalid))).2.1 := hM2.2.1
  have hW0 : (wrMasterEval (m0_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 0#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 0#2))
      qget(p0.awready) qget(p0.wready) qget(p0.bvalid))).2.2.1 =
      (wrMasterEval (m0_2, mkWrIn 0#1 sAw₂ qget(sW₂.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 0#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 0#2))
      qget(p0.awready) qget(p0.wready) qget(p0.bvalid))).2.2.1 := hM0.2.2.1
  have hW1 : (wrMasterEval (m1_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 1#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 1#2))
      qget(p1.awready) qget(p1.wready) qget(p1.bvalid))).2.2.1 =
      (wrMasterEval (m1_2, mkWrIn 0#1 sAw₂ qget(sW₂.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 1#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 1#2))
      qget(p1.awready) qget(p1.wready) qget(p1.bvalid))).2.2.1 := hM1.2.2.1
  have hW2 : (wrMasterEval (m2_1, mkWrIn 0#1 sAw₁ qget(sW₁.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 2#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 2#2))
      qget(p2.awready) qget(p2.wready) qget(p2.bvalid))).2.2.1 =
      (wrMasterEval (m2_2, mkWrIn 0#1 sAw₂ qget(sW₂.payload)
      (qget(addr1.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
      (qget(sW₁.valid) &&& (s0wv1 &&& BitVec.ofBool (s0wd1 == 0#1)) &&& BitVec.ofBool (ws2 == 2#2))
      (bgv1 &&& sBready &&& BitVec.ofBool (bge1 == 2#2))
      qget(p2.awready) qget(p2.wready) qget(p2.bvalid))).2.2.1 := hM2.2.2.1
  dsimp only [CrossbarWrPubEq]
  refine ⟨⟨?_, ?_, ?_, ?_, fun i => ?_⟩, ?_, ?_, ?_, ?_,
          fun i => ?_, fun i hi => ?_, ⟨hWrM2.1, ?_, ?_, fun i hi => ?_⟩, fun P hCur hNew => ?_⟩
  · rw [(qget_wrSt _ _ _ _ _ _ _).1, (qget_wrSt _ _ _ _ _ _ _).1]
    rw [← hWV, hA0, hA1, hA2, ← hAwV]
    exact congrArg Prod.fst (addrRouterEval_pubEq 0#1 qget(sAw₁.id) qget(sAw₂.id)
      (qget(sAw₁.addr).extractLsb' 28 4) (qget(sAw₂.addr).extractLsb' 28 4)
      qget(sAw₁.valid) _ _ _ _ _ addr1 fun hv => by rw [hAwP (Or.inl hv)]; exact ⟨rfl, rfl⟩)
  · rw [(qget_wrSt _ _ _ _ _ _ _).2.1, (qget_wrSt _ _ _ _ _ _ _).2.1]
    simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [← hWV, hA0, hA1, hA2, ← hAwV]
    rw [congrArg Prod.snd (addrRouterEval_pubEq 0#1 qget(sAw₁.id) qget(sAw₂.id)
      (qget(sAw₁.addr).extractLsb' 28 4) (qget(sAw₂.addr).extractLsb' 28 4)
      qget(sAw₁.valid) _ _ _ _ _ addr1 fun hv => by rw [hAwP (Or.inl hv)]; exact ⟨rfl, rfl⟩)]
  · rw [(qget_wrSt _ _ _ _ _ _ _).2.2.1, (qget_wrSt _ _ _ _ _ _ _).2.2.1]
  · rw [(qget_wrSt _ _ _ _ _ _ _).2.2.2.1, (qget_wrSt _ _ _ _ _ _ _).2.2.2.1]
    simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hWLastEq' : ∀ rdy : BitVec 1,
        (qget(sW₁.valid) &&& (rdy &&& qget(sW₁.payload.last))) =
        (qget(sW₁.valid) &&& (rdy &&& qget(sW₂.payload.last))) := fun rdy =>
      (hWLastEq rdy).trans (by rw [← hWV])
    rw [← hWV, hW0, hW1, hW2, hWLastEq', hDecBidEq]
  · rw [(qget_wrSt _ _ _ _ _ _ _).2.2.2.2, (qget_wrSt _ _ _ _ _ _ _).2.2.2.2]
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => rw [← hWV]; exact hM0.1
    | 1, _ => rw [← hWV]; exact hM1.1
    | 2, _ => rw [← hWV]; exact hM2.1
  · change qget(addr1.ctrl.sAready) = qget(addr1.ctrl.sAready); rfl
  · change (s0wd1 ||| _) = (s0wd1 ||| _)
    rw [← hWV, hW0, hW1, hW2]
  · change (_, _, 0#1, _, ()) = (_, _, 0#1, _, ()); rfl
  · change qv3 _ _ _ = qv3 _ _ _; rfl
  · rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => rw [← hWV]; exact ⟨hM0.2.2.2.1, hM0.2.2.2.2.1, hM0.2.2.2.2.2.1, hM0.2.2.2.2.2.2⟩
    | 1, _ => rw [← hWV]; exact ⟨hM1.2.2.2.1, hM1.2.2.2.2.1, hM1.2.2.2.2.2.1, hM1.2.2.2.2.2.2⟩
    | 2, _ => rw [← hWV]; exact ⟨hM2.2.2.2.1, hM2.2.2.2.2.1, hM2.2.2.2.2.2.1, hM2.2.2.2.2.2.2⟩
  · rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact ⟨hU0.1, hU0.2.1⟩
    | 1, _ => exact ⟨hU1.1, hU1.2.1⟩
    | 2, _ => exact absurd hi (Nat.not_lt_of_ge (Nat.le_refl 2))
  · intro hMwc'
    rw [(qget_wrSt _ _ _ _ _ _ _).2.1] at hMwc'
    simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      at hMwc'
    split at hMwc'
    · rename_i hSt; exact hWrM2.2.1 (bv1_eq_one_of_ne_zero hSt)
    · rcases bv1_cases mwc1 with rfl | rfl
      · simp only [bv1_and_z_l] at hMwc'; exact absurd hMwc' (by decide)
      · have hm := hUMwc rfl; exact hWrM2.2.2 hm.1 hm.2
  · intro hWs'
    rw [(qget_wrSt_s0 _ _ _ _ _ _ _).1] at hWs'
    rw [(qget_wrSt_s0 _ _ _ _ _ _ _).2]
    dsimp only [QPath.get, QType.structGetAt] at hWs' ⊢
    simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      at hWs' ⊢
    by_cases hLd : ((mwc1 &&& BitVec.ofBool (s0wv1 == 0#1)) != 0#1) = true
    · simp only [hLd, ↓reduceIte]
      rcases bv1_cases mwc1 with rfl | rfl
      · simp only [bv1_and_z_l] at hLd; cases hLd
      · exact (hUMwc rfl).1
    · simp only [hLd, Bool.false_eq_true, ↓reduceIte] at hWs' ⊢
      rcases bv1_cases s0wv1 with rfl | rfl
      · dsimp only [QType.structGetAt] at hWs'
        rw [bv1_and_z_l] at hWs'; exact absurd hWs' (by decide)
      · exact hUWs rfl
  · rw [(qget_wrSt _ _ _ _ _ _ _).2.2.2.2]
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => change qget((wrMasterEval _).1 .aw.mValid) = 0#1 ∧ _; rw [hAw0Z, hW0Z]; exact hUn0
    | 1, _ => change qget((wrMasterEval _).1 .aw.mValid) = 0#1 ∧ _; rw [hAw1Z, hW1Z]; exact hUn1
    | 2, _ => exact absurd hi (Nat.not_lt_of_ge (Nat.le_refl 2))
  · exact addrRouterEval_ctrlInv qget(sAw₁.id) (qget(sAw₁.addr).extractLsb' 28 4)
      qget(sAw₁.valid) _ (mwc1 &&& s0wv1) (BitVec.ofBool (s0bv1 == 0#1)) _ _ addr1 hCur hNew

private theorem addrToAdapter_valid (c : AxiAddrChan.qtype.interp) :
    qget((addrToAdapter (var := QType.interp) (fn := QType.interpFn) (.var c)).interp .valid) =
      qget(c.valid) := rfl

private theorem wToAdapter_valid (c : AxiWChan.qtype.interp) :
    qget((wToAdapter (var := QType.interp) (fn := QType.interpFn) (.var c)).interp .valid) =
      qget(c.valid) := rfl

private theorem qeexpr_bind_elim_soc {α β : QType} {name : String} {P : β.interp → Prop}
    (e : QEExpr QType.interp QType.interpFn α)
    (f : α.interp → QEExpr QType.interp QType.interpFn β)
    (h : ∀ v : α.interp, v = e.interp → P (f v).interp) :
    P (QEExpr.bind name e f).interp := h e.interp rfl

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
  let mkF : NonCbCoreFn :=
    fun ad0 ad1 fd0 ms0 ms1 csr0 tks jTr pRsp m2Wb m2Rv m2Rl irq eMb cuE trim dbgO
      idle mbSr ar2V rr2 aw2V w2V br2 =>
    let ad0Out := (adapterCombOut (var := QType.interp) (fn := QType.interpFn) (.var ad0)).interp
    let ad1Out := (adapterCombOut (var := QType.interp) (fn := QType.interpFn) (.var ad1)).interp
    let csrBusIn : CsrBus.CsrBusCore.qtype.interp :=
      (qget(ad1Out.mAw.valid), qget(ad1Out.mW.valid), qget(ad1Out.mBready),
       qget(ad1Out.mAr.valid), qget(ad1Out.mRready),
       qget(ad1Out.mAw.addr).extractLsb' 2 30, qget(ad1Out.mAr.addr).extractLsb' 2 30,
       qget(ad1Out.mW.strb), qget(ad1Out.mW.data), ())
    let brPre := (CsrBus.csrBridgeFn QType.interp QType.interpFn).interp
      (0#1, qget(csr0.bridge), csrBusIn, 0#32, ())
    let csrTxn := qget(brPre.txn)
    let mbSt := qget(csr0.mailbox.mailbox); let mcSt := qget(csr0.mailbox.mbClient)
    let txFifo := qget(mbSt.txFifo); let rxFifo := qget(mbSt.rxFifo)
    let lb := qget(mbSt.loopback)
    let mAbInProg := qget(mbSt.endpoint.fsm.abortInProgress)
    let mWdataRe := qget(mbSt.endpoint.csr.wdata.re)
    let mcWdataRe := qget(mcSt.endpoint.csr.wdata.re)
    let txWritable := BitVec.ofBool (BitVec.ofBool (qget(txFifo.level) == 1024#11) == 0#1)
    let rxWritable := BitVec.ofBool (BitVec.ofBool (qget(rxFifo.level) == 1024#11) == 0#1)
    let mbRValid := if (lb != 0#1) = true then (mcWdataRe ||| qget(mcSt.wPending))
      else qget(eMb.wValid)
    let mbRReady := rxWritable &&& mbRValid
    let mcRdataWe := (CsrBus.csrHitRe (var := QType.interp) (fn := QType.interpFn) (.var csrTxn)
      AddrMap.bankMbClient Mailbox.offRdata).interp
    let mRdataWe := (CsrBus.csrHitRe (var := QType.interp) (fn := QType.interpFn) (.var csrTxn)
      AddrMap.bankMailbox Mailbox.offRdata).interp
    let mbWReady := if (lb != 0#1) = true then mcRdataWe else qget(eMb.rReady)
    let txDoWr := mWdataRe &&& (txWritable &&& BitVec.ofBool (mAbInProg == 0#1))
    let txDoRd := BitVec.ofBool (BitVec.ofBool (qget(txFifo.level) == 0#11) == 0#1) &&&
      (BitVec.ofBool (qget(txFifo.readable) == 0#1) ||| mbWReady)
    let rxDoWr := mbRReady &&& BitVec.ofBool (mAbInProg == 0#1)
    let rxDoRd := BitVec.ofBool (BitVec.ofBool (qget(rxFifo.level) == 0#11) == 0#1) &&&
      (BitVec.ofBool (qget(rxFifo.readable) == 0#1) ||| mRdataWe)
    let rxWData := if (lb != 0#1) = true then qget(mcSt.endpoint.csr.wdata.storage)
      else qget(eMb.wDat)
    let txCmd := (mkMboxRamCmd (var := QType.interp) (fn := QType.interpFn) (.var txFifo)
      (.var txDoWr) (.var txDoRd) (.var qget(mbSt.endpoint.csr.wdata.storage))).interp
    let rxCmd := (mkMboxRamCmd (var := QType.interp) (fn := QType.interpFn) (.var rxFifo)
      (.var rxDoWr) (.var rxDoRd) (.var rxWData)).interp
    let rb0 := qget(mbSr.rbif0); let rb1 := qget(mbSr.rbif1)
    let ram0In : (SramWrappers.RamIn SramWrappers.geom1024x32).interp :=
      (qget(tks.tickAclkNeg), 0#1, qget(mbSr.aclk), txCmd, qget(mbSr.sramTrm),
       (qget(mbSr.rbif0Ramclk), qget(rb0.ramcen), qget(rb0.ramaddr), 0#32, 0#1, 0#32, ()),
       (qget(mbSr.rbif0Ramclkb), qget(rb0.ramcenb), qget(rb0.ramaddrb), qget(rb0.ramwenb),
        0#1, qget(rb0.ramwdatab), ()),
       qget(rb0.ramtrm), qget(mbSr.cmBist), qget(mbSr.cmAtpg), qget(mbSr.bbOutQa0), ())
    let ram1In : (SramWrappers.RamIn SramWrappers.geom1024x32).interp :=
      (qget(tks.tickAclkNeg), 0#1, qget(mbSr.aclk), rxCmd, qget(mbSr.sramTrm),
       (qget(mbSr.rbif0Ramclk), qget(rb1.ramcen), qget(rb1.ramaddr), 0#32, 0#1, 0#32, ()),
       (qget(mbSr.rbif0Ramclkb), qget(rb1.ramcenb), qget(rb1.ramaddrb), qget(rb1.ramwenb),
        0#1, qget(rb1.ramwdatab), ()),
       qget(rb1.ramtrm), qget(mbSr.cmBist), qget(mbSr.cmAtpg), qget(mbSr.bbOutQa1), ())
    let ram0Pair := SramWrappers.qRam1024x32Unmasked.stepFn ms0 ram0In
    let ram1Pair := SramWrappers.qRam1024x32Unmasked.stepFn ms1 ram1In
    let mboxSideIn : Mailbox.MailboxSideIn.qtype.interp :=
      (qget(eMb.wValid), qget(eMb.wDone), qget(eMb.wAbort), qget(eMb.rReady),
       qget(ram1Pair.2 .rdData), qget(ram0Pair.2 .rdData), ())
    let cuSideIn : CoreUser.CoreUserSideIn.qtype.interp :=
      (qget(fd0.q), qget(cuE.satpAsid), qget(cuE.privilege), qget(cuE.defaultUser),
       qget(cuE.defaultMm), ())
    let idleMonIn : CsrSubsys.CsrIdleMonIn.qtype.interp :=
      (qget(idle.wfiActive),
       (qget(idle.ibusArValid), qget(idle.ibusRValid), qget(idle.ibusRReady),
        qget(idle.ibusRLast), ()),
       (ar2V, m2Rv, rr2, m2Rl, ()),
       (aw2V, w2V, m2Wb, br2, ()),
       (qget(ad0Out.mAr.valid), qget(pRsp.r.valid), qget(ad0Out.mRready), ()),
       (qget(ad0Out.mAw.valid), qget(ad0Out.mW.valid), qget(pRsp.b.valid),
        qget(ad0Out.mBready), ()), ())
    let csrIn : CsrSubsys.CsrSubsysIn.qtype.interp :=
      ((1#1, qget(tks.tickAonPos), ()), 0#1, csrBusIn, irq, mboxSideIn, cuSideIn,
       trim, dbgO, idleMonIn, ())
    let csrPair := CsrSubsys.qCsrSubsys.stepFn csr0 csrIn
    let fdRun := (SramWrappers.qFdreCosim.stepFn fd0
      (0#1, qget(csrPair.2 .coreuserProtectCe), 1#1, ())).1
    let ms0Nxt := if (qget(tks.tickAclkNeg) != 0#1) = true then ram0Pair.1 else ms0
    let ms1Nxt := if (qget(tks.tickAclkNeg) != 0#1) = true then ram1Pair.1 else ms1
    let cpuIrq := BitVec.cast (Nat.add_comm 1 ((24 + 6) + 1))
      (0#1 ++ BitVec.cast (Nat.add_comm 1 (24 + 6))
        (qget(csrPair.2 .extIrq30) ++ BitVec.cast (Nat.add_comm 6 24)
          (0#6 ++ qget(csrPair.2 .extIrq23_0))))
    let extRst := BitVec.cast (Nat.add_comm 10 (14 + 8))
      (0x180#10 ++ BitVec.cast (Nat.add_comm 8 14) (trim ++ 0#14))
    (csrPair.2, fdRun, ms0Nxt, ms1Nxt, csrPair.1, cpuIrq, qget(csrPair.2 .vexReset),
     BitVec.ofBool (jTr == 0#1), extRst, ram0Pair.2, ram1Pair.2)
  refine ⟨mkF, fun s i cbo hP hR hCbo => ?_⟩
  subst hCbo
  rcases s with ⟨cb0, ad0, ad1, fd0, ms0, ms1, csr0, ⟨⟩⟩
  rcases i with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rst0, jTr, dAw, dW, dBr, dAr, dRr, pRsp,
    m2W, m2R, irq, eMb, cuE, trim, dbgO, idle, mbSr, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hP hR; subst hP hR
  let P : CramAxiSocState.interp × CramAxiSocOut.interp → Prop := fun res =>
    let s : CramAxiSocState.interp := (cb0, ad0, ad1, fd0, ms0, ms1, csr0, ())
    let i : CramAxiSocIn.interp :=
      ((1#1, tkAon, tkNeg, ()), 0#1, jTr, dAw, dW, dBr, dAr, dRr, pRsp,
       m2W, m2R, irq, eMb, cuE, trim, dbgO, idle, mbSr, ())
    let cbo := (qAxiCrossbar.stepFn qget(s.crossbar) (cbInOfSoc s i)).2
    let w := mkF qget(s.adapter0) qget(s.adapter1) qget(s.fdreCosim)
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
        (qget(w.1 .csrRsp.rData), qget(w.1 .csrRsp.rResp), qget(w.1 .csrRsp.rValid), ()))).1
  change P (qCramAxiSoc.stepFn _ _)
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp]; dsimp only [QFns.interp]
  generalize hCbFn : (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
  generalize (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
  generalize hAdFn : (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
  generalize hFdFn : (SramWrappers.qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
  generalize hRmFn : (SramWrappers.qRam1024x32Unmasked.step QType.interp QType.interpFn).interp =
    ramFn
  generalize hBrFn : (CsrBus.csrBridgeFn QType.interp QType.interpFn).interp = brFn
  generalize hCsFn : (CsrSubsys.qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
  apply qeexpr_bind_elim_soc; intro ad0Out hAd0Out; apply qeexpr_bind_elim_soc; intro ad1Out hAd1Out
  apply qeexpr_bind_elim_soc; intro m0Wr hM0Wr; apply qeexpr_bind_elim_soc; intro m1Wr hM1Wr
  apply qeexpr_bind_elim_soc; intro m0Rd hM0Rd; apply qeexpr_bind_elim_soc; intro m1Rd hM1Rd
  apply qeexpr_bind_elim_soc; intro mWrArr hMWrArr; apply qeexpr_bind_elim_soc; intro mRdArr hMRdArr
  apply qeexpr_bind_elim_soc; intro cbIn hCbIn; apply qeexpr_bind_elim_soc; intro csrBusIn hCsrBusIn
  apply qeexpr_bind_elim_soc; intro brPre hBrPre; apply qeexpr_bind_elim_soc; intro txCmd hTxCmd
  apply qeexpr_bind_elim_soc; intro rxCmd hRxCmd; apply qeexpr_bind_elim_soc; intro ram0In hRam0In
  apply qeexpr_bind_elim_soc; intro ram1In hRam1In
  apply qeexpr_bind_elim_soc; intro mboxSideIn hMbSide
  apply qeexpr_bind_elim_soc; intro cuSideIn hCuSide
  apply qeexpr_bind_elim_soc; intro idleMonIn hIdleMon
  apply qeexpr_bind_elim_soc; intro csrIn hCsrIn; apply qeexpr_bind_elim_soc; intro ad0SAw hAd0SAw
  apply qeexpr_bind_elim_soc; intro ad0SW hAd0SW; apply qeexpr_bind_elim_soc; intro ad0SAr hAd0SAr
  apply qeexpr_bind_elim_soc; intro ad0In hAd0In; apply qeexpr_bind_elim_soc; intro ad1SAw hAd1SAw
  apply qeexpr_bind_elim_soc; intro ad1SW hAd1SW; apply qeexpr_bind_elim_soc; intro ad1SAr hAd1SAr
  apply qeexpr_bind_elim_soc; intro ad1In hAd1In; apply qeexpr_bind_elim_soc; intro fdRes hFdRes
  apply qeexpr_bind_elim_soc; intro fdNxt hFdNxt; apply qeexpr_bind_elim_soc; intro st' hSt'
  apply qeexpr_bind_elim_soc; intro pAxiReq _; apply qeexpr_bind_elim_soc; intro out hOut
  change P (st', out)
  dsimp only [P, mkF, mkAdInOfCb, QSeqModule.stepFn, cbInOfSoc]
  rw [hCbFn, hAdFn, hFdFn, hRmFn, hBrFn, hCsFn]
  have hCbInEq : cbIn = (0#1, dAw, dW, dBr, dAr, dRr,
      (QVec.cons (adWrIn ad0Out) (QVec.cons (adWrIn ad1Out) (QVec.cons m2W QVec.nil)), ()),
      (QVec.cons (adRdIn ad0Out) (QVec.cons (adRdIn ad1Out) (QVec.cons m2R QVec.nil)), ()),
      ()) := by
    rw [hCbIn, hMWrArr, hMRdArr, hM0Wr, hM1Wr, hM0Rd, hM1Rd]; rfl
  let cbPair := cbFn (cb0, cbIn)
  have hCsrBusEq : csrBusIn = (qget(ad1Out.mAw.valid), qget(ad1Out.mW.valid), qget(ad1Out.mBready),
      qget(ad1Out.mAr.valid), qget(ad1Out.mRready), qget(ad1Out.mAw.addr).extractLsb' 2 30,
      qget(ad1Out.mAr.addr).extractLsb' 2 30, qget(ad1Out.mW.strb), qget(ad1Out.mW.data), ()) := by
    rw [hCsrBusIn]; rfl
  have hBrPreEq : brPre = brFn (0#1, qget(csr0.bridge), csrBusIn, 0#32, ()) := by
    rw [hBrPre]; rfl
  have hRam0Eq : ram0In = (tkNeg, 0#1, qget(mbSr.aclk), txCmd, qget(mbSr.sramTrm),
      (qget(mbSr.rbif0Ramclk), qget(mbSr.rbif0.ramcen), qget(mbSr.rbif0.ramaddr),
       0#32, 0#1, 0#32, ()),
      (qget(mbSr.rbif0Ramclkb), qget(mbSr.rbif0.ramcenb), qget(mbSr.rbif0.ramaddrb),
       qget(mbSr.rbif0.ramwenb), 0#1, qget(mbSr.rbif0.ramwdatab), ()),
      qget(mbSr.rbif0.ramtrm), qget(mbSr.cmBist), qget(mbSr.cmAtpg), qget(mbSr.bbOutQa0), ()) := by
    rw [hRam0In]; rfl
  have hRam1Eq : ram1In = (tkNeg, 0#1, qget(mbSr.aclk), rxCmd, qget(mbSr.sramTrm),
      (qget(mbSr.rbif0Ramclk), qget(mbSr.rbif1.ramcen), qget(mbSr.rbif1.ramaddr),
       0#32, 0#1, 0#32, ()),
      (qget(mbSr.rbif0Ramclkb), qget(mbSr.rbif1.ramcenb), qget(mbSr.rbif1.ramaddrb),
       qget(mbSr.rbif1.ramwenb), 0#1, qget(mbSr.rbif1.ramwdatab), ()),
      qget(mbSr.rbif1.ramtrm), qget(mbSr.cmBist), qget(mbSr.cmAtpg), qget(mbSr.bbOutQa1), ()) := by
    rw [hRam1In]; rfl
  have hMbSideEq : mboxSideIn = (qget(eMb.wValid), qget(eMb.wDone), qget(eMb.wAbort),
      qget(eMb.rReady), qget((ramFn (ms1, ram1In)).2 .rdData),
      qget((ramFn (ms0, ram0In)).2 .rdData), ()) := by
    rw [hMbSide]; rfl
  have hCuSideEq : cuSideIn = (qget(fd0.q), qget(cuE.satpAsid), qget(cuE.privilege),
      qget(cuE.defaultUser), qget(cuE.defaultMm), ()) := by
    rw [hCuSide]; rfl
  have hIdleEq : idleMonIn = (qget(idle.wfiActive),
      (qget(idle.ibusArValid), qget(idle.ibusRValid), qget(idle.ibusRReady),
       qget(idle.ibusRLast), ()),
      (qget((qvec3Get qget(cbPair.2 .mAr.ports) ⟨2, by decide⟩) .valid), qget(m2R.rvalid),
       qvec3Get qget(cbPair.2 .mRready) ⟨2, by decide⟩, qget(m2R.rlast), ()),
      (qget((qvec3Get qget(cbPair.2 .mAw.ports) ⟨2, by decide⟩) .valid),
       qget((qvec3Get qget(cbPair.2 .mWb.w) ⟨2, by decide⟩) .valid), qget(m2W.bvalid),
       qvec3Get qget(cbPair.2 .mWb.bready) ⟨2, by decide⟩, ()),
      (qget(ad0Out.mAr.valid), qget(pRsp.r.valid), qget(ad0Out.mRready), ()),
      (qget(ad0Out.mAw.valid), qget(ad0Out.mW.valid), qget(pRsp.b.valid),
       qget(ad0Out.mBready), ()), ()) := by
    rw [hIdleMon]
    dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    rw [(qvec3_getD_soc _ _).2.2, (qvec3_getD_soc _ _).2.2, (qvec3_getD_soc _ _).2.2,
        (qvec3_getD_soc _ _).2.2, (qvec3_getD_soc _ _).2.2]
    rfl
  have hCsrInEq : csrIn = ((1#1, tkAon, ()), 0#1, csrBusIn, irq, mboxSideIn, cuSideIn,
      trim, dbgO, idleMonIn, ()) := by
    rw [hCsrIn]; rfl
  let csrPair := csrFn (csr0, csrIn)
  have hAd0InEq : ad0In = mkAdInOfCb ⟨0, by decide⟩ cbPair.2
      qget(pRsp.awready) qget(pRsp.wready) qget(pRsp.b) qget(pRsp.arready) qget(pRsp.r) := by
    have hA : ad0SAw = (addrToAdapter (var := QType.interp) (fn := QType.interpFn)
        (.var (qvec3Get qget(cbPair.2 .mAw.ports) ⟨0, by decide⟩))).interp := by
      rw [hAd0SAw, addrToAdapter_eq_var]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
      exact congrArg (fun x =>
        (addrToAdapter (var := QType.interp) (fn := QType.interpFn) (.var x)).interp)
        (qvec3_getD_soc _ _).1
    have hW : ad0SW = (wToAdapter (var := QType.interp) (fn := QType.interpFn)
        (.var (qvec3Get qget(cbPair.2 .mWb.w) ⟨0, by decide⟩))).interp := by
      rw [hAd0SW, wToAdapter_eq_var]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
      exact congrArg (fun x =>
        (wToAdapter (var := QType.interp) (fn := QType.interpFn) (.var x)).interp)
        (qvec3_getD_soc _ _).1
    have hR : ad0SAr = (addrToAdapter (var := QType.interp) (fn := QType.interpFn)
        (.var (qvec3Get qget(cbPair.2 .mAr.ports) ⟨0, by decide⟩))).interp := by
      rw [hAd0SAr, addrToAdapter_eq_var]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
      exact congrArg (fun x =>
        (addrToAdapter (var := QType.interp) (fn := QType.interpFn) (.var x)).interp)
        (qvec3_getD_soc _ _).1
    rw [hAd0In, hA, hW, hR]; generalize AxiAxilAdapterIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    dsimp only [mkAdInOfCb, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
    rw [(qvec3_getD_soc _ _).1, (qvec3_getD_soc _ _).1]
  have hAd1InEq : ad1In = mkAdInOfCb ⟨1, by decide⟩ cbPair.2
      qget(csrPair.2 .csrRsp.awReady) qget(csrPair.2 .csrRsp.wReady)
      (qget(csrPair.2 .csrRsp.bResp), qget(csrPair.2 .csrRsp.bValid), ())
      qget(csrPair.2 .csrRsp.arReady)
      (qget(csrPair.2 .csrRsp.rData), qget(csrPair.2 .csrRsp.rResp),
       qget(csrPair.2 .csrRsp.rValid), ()) := by
    have hA : ad1SAw = (addrToAdapter (var := QType.interp) (fn := QType.interpFn)
        (.var (qvec3Get qget(cbPair.2 .mAw.ports) ⟨1, by decide⟩))).interp := by
      rw [hAd1SAw, addrToAdapter_eq_var]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
      exact congrArg (fun x =>
        (addrToAdapter (var := QType.interp) (fn := QType.interpFn) (.var x)).interp)
        (qvec3_getD_soc _ _).2.1
    have hW : ad1SW = (wToAdapter (var := QType.interp) (fn := QType.interpFn)
        (.var (qvec3Get qget(cbPair.2 .mWb.w) ⟨1, by decide⟩))).interp := by
      rw [hAd1SW, wToAdapter_eq_var]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
      exact congrArg (fun x =>
        (wToAdapter (var := QType.interp) (fn := QType.interpFn) (.var x)).interp)
        (qvec3_getD_soc _ _).2.1
    have hR : ad1SAr = (addrToAdapter (var := QType.interp) (fn := QType.interpFn)
        (.var (qvec3Get qget(cbPair.2 .mAr.ports) ⟨1, by decide⟩))).interp := by
      rw [hAd1SAr, addrToAdapter_eq_var]
      dsimp only [QExpr.interp, QPath.get, QType.structGetAt]
      exact congrArg (fun x =>
        (addrToAdapter (var := QType.interp) (fn := QType.interpFn) (.var x)).interp)
        (qvec3_getD_soc _ _).2.1
    rw [hAd1In, hA, hW, hR]; generalize AxiAxilAdapterIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    generalize AxiLiteB.qtype.default = db; rcases db with ⟨_, _, ⟨⟩⟩
    generalize AxiLiteR.qtype.default = dr; rcases dr with ⟨_, _, _, ⟨⟩⟩
    dsimp only [mkAdInOfCb, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
    rw [(qvec3_getD_soc _ _).2.1, (qvec3_getD_soc _ _).2.1]; rfl
  have hFdNxtEq : fdNxt = (fdFn (fd0,
      (0#1, qget(csrPair.2 .coreuserProtectCe), 1#1, ()))).1 := by
    rw [hFdNxt, hFdRes]; rfl
  have hSt'Projs :
      qget(st'.adapter0) = (adFn (ad0, ad0In)).1 ∧
      qget(st'.adapter1) = (adFn (ad1, ad1In)).1 ∧
      qget(st'.fdreCosim) = fdNxt ∧
      qget(st'.mboxSram0) = (if (tkNeg != 0#1) = true then (ramFn (ms0, ram0In)).1 else ms0) ∧
      qget(st'.mboxSram1) = (if (tkNeg != 0#1) = true then (ramFn (ms1, ram1In)).1 else ms1) ∧
      qget(st'.csrSubsys) = csrPair.1 := by
    rw [hSt']
    generalize CramAxiSocStateRec.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, ⟨⟩⟩
    dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    rw [hOut]
    generalize CramAxiSocOutRec.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTxEq : txCmd = (mkMboxRamCmd (var := QType.interp) (fn := QType.interpFn)
      (.var qget(csr0.mailbox.mailbox.txFifo))
      (.var (qget(csr0.mailbox.mailbox.endpoint.csr.wdata.re) &&&
        (BitVec.ofBool (BitVec.ofBool (qget(csr0.mailbox.mailbox.txFifo.level) ==
          1024#11) == 0#1) &&&
        BitVec.ofBool (qget(csr0.mailbox.mailbox.endpoint.fsm.abortInProgress) == 0#1))))
      (.var (BitVec.ofBool (BitVec.ofBool (qget(csr0.mailbox.mailbox.txFifo.level) ==
          0#11) == 0#1) &&&
        (BitVec.ofBool (qget(csr0.mailbox.mailbox.txFifo.readable) == 0#1) |||
          (if (qget(csr0.mailbox.mailbox.loopback) != 0#1) = true then
            (CsrBus.csrHitRe (var := QType.interp) (fn := QType.interpFn)
              (.var qget(brPre.txn)) AddrMap.bankMbClient Mailbox.offRdata).interp
           else qget(eMb.rReady)))))
      (.var qget(csr0.mailbox.mailbox.endpoint.csr.wdata.storage))).interp := by
    rw [hTxCmd, mkMboxRamCmd_eq_var]
    dsimp only [CsrBus.csrHitRe, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.plug, QType.structGetAt]; rfl
  have hRxEq : rxCmd = (mkMboxRamCmd (var := QType.interp) (fn := QType.interpFn)
      (.var qget(csr0.mailbox.mailbox.rxFifo))
      (.var ((BitVec.ofBool (BitVec.ofBool (qget(csr0.mailbox.mailbox.rxFifo.level) ==
          1024#11) == 0#1) &&&
        (if (qget(csr0.mailbox.mailbox.loopback) != 0#1) = true then
          (qget(csr0.mailbox.mbClient.endpoint.csr.wdata.re) |||
            qget(csr0.mailbox.mbClient.wPending))
         else qget(eMb.wValid))) &&&
        BitVec.ofBool (qget(csr0.mailbox.mailbox.endpoint.fsm.abortInProgress) == 0#1)))
      (.var (BitVec.ofBool (BitVec.ofBool (qget(csr0.mailbox.mailbox.rxFifo.level) ==
          0#11) == 0#1) &&&
        (BitVec.ofBool (qget(csr0.mailbox.mailbox.rxFifo.readable) == 0#1) |||
          (CsrBus.csrHitRe (var := QType.interp) (fn := QType.interpFn)
            (.var qget(brPre.txn)) AddrMap.bankMailbox Mailbox.offRdata).interp)))
      (.var (if (qget(csr0.mailbox.mailbox.loopback) != 0#1) = true then
        qget(csr0.mailbox.mbClient.endpoint.csr.wdata.storage)
        else qget(eMb.wDat)))).interp := by
    rw [hRxCmd, mkMboxRamCmd_eq_var]
    dsimp only [CsrBus.csrHitRe, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.plug, QType.structGetAt]; rfl
  have hAd0OutEq : ad0Out =
      (adapterCombOut (var := QType.interp) (fn := QType.interpFn) (.var ad0)).interp := hAd0Out
  have hAd1OutEq : ad1Out =
      (adapterCombOut (var := QType.interp) (fn := QType.interpFn) (.var ad1)).interp := hAd1Out
  dsimp only [cbPair, csrPair, mkAdInOfCb, QPath.get, QPath.plug, QType.structGetAt]
    at hIdleEq hAd0InEq hAd1InEq hFdNxtEq hSt'Projs hOutProjs ⊢
  rw [hSt'Projs.1, hSt'Projs.2.1, hSt'Projs.2.2.1, hSt'Projs.2.2.2.1, hSt'Projs.2.2.2.2.1,
      hSt'Projs.2.2.2.2.2, hOutProjs.1, hOutProjs.2.1, hOutProjs.2.2.1, hOutProjs.2.2.2.1,
      hOutProjs.2.2.2.2.1, hOutProjs.2.2.2.2.2, hFdNxtEq, hAd0InEq, hAd1InEq, hCsrInEq,
      hIdleEq, hCuSideEq, hMbSideEq, hRam0Eq, hRam1Eq, hTxEq, hRxEq,
      hBrPreEq, hCsrBusEq, hCbInEq, hAd0OutEq, hAd1OutEq]
  exact ⟨rfl, rfl, rfl⟩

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
    let r₁ := qCramAxiSoc.stepFn soc₁ inp₁
    let r₂ := qCramAxiSoc.stepFn soc₂ inp₂
    qget(r₁.1 .adapter0) = qget(r₂.1 .adapter0) ∧
    qget(r₁.1 .adapter1) = qget(r₂.1 .adapter1) ∧
    qget(r₁.1 .fdreCosim) = qget(r₂.1 .fdreCosim) ∧
    qget(r₁.1 .mboxSram0) = qget(r₂.1 .mboxSram0) ∧
    qget(r₁.1 .mboxSram1) = qget(r₂.1 .mboxSram1) ∧
    qget(r₁.1 .csrSubsys) = qget(r₂.1 .csrSubsys) ∧
    qget(r₁.2 .cpuIrq) = qget(r₂.2 .cpuIrq) ∧
    qget(r₁.2 .vexReset) = qget(r₂.2 .vexReset) ∧
    qget(r₁.2 .vexDebugReset) = qget(r₂.2 .vexDebugReset) ∧
    qget(r₁.2 .externalResetVector) = qget(r₂.2 .externalResetVector) ∧
    qget(r₁.2 .mboxRam0) = qget(r₂.2 .mboxRam0) ∧
    qget(r₁.2 .mboxRam1) = qget(r₂.2 .mboxRam1) := by
  have hPos₂ : qget(inp₂.ticks.tickAclkPos) = 1#1 :=
    (congrArg (fun t : SocClockTicks.qtype.interp => qget(t.tickAclkPos)) hTks).symm.trans hPos
  obtain ⟨fCore, hPeel⟩ := qCramAxiSoc_nonCb_peel
  dsimp only at hCbTap hM01
  generalize hC1 : (qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 = cb1
    at hCbTap hM01
  generalize hC2 : (qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 = cb2
    at hCbTap hM01
  obtain ⟨hW1, hAd0_1, hAd1_1⟩ := hPeel soc₁ inp₁ cb1 hPos hRst₁ hC1
  obtain ⟨hW2, hAd0_2, hAd1_2⟩ := hPeel soc₂ inp₂ cb2 hPos₂ hRst₂ hC2
  have hM2Wb : qget(inp₁.m2WrIn.bvalid) = qget(inp₂.m2WrIn.bvalid) :=
    congrArg (fun w : AxiMasterWrIn.qtype.interp => qget(w.bvalid)) hM2W
  have hWEq :
      fCore qget(soc₁.adapter0) qget(soc₁.adapter1) qget(soc₁.fdreCosim)
        qget(soc₁.mboxSram0) qget(soc₁.mboxSram1) qget(soc₁.csrSubsys)
        qget(inp₁.ticks) qget(inp₁.jtagTrstN) qget(inp₁.pAxiRsp)
        qget(inp₁.m2WrIn.bvalid) qget(inp₁.m2RdIn.rvalid) qget(inp₁.m2RdIn.rlast)
        qget(inp₁.irqBanks) qget(inp₁.extMbox) qget(inp₁.coreUserExt) qget(inp₁.trimmingReset)
        qget(inp₁.debugResetOut) qget(inp₁.idleExt) qget(inp₁.mboxSram)
        qget((qvec3Get qget(cb1.mAr.ports) ⟨2, by decide⟩) .valid)
        (qvec3Get qget(cb1.mRready) ⟨2, by decide⟩)
        qget((qvec3Get qget(cb1.mAw.ports) ⟨2, by decide⟩) .valid)
        qget((qvec3Get qget(cb1.mWb.w) ⟨2, by decide⟩) .valid)
        (qvec3Get qget(cb1.mWb.bready) ⟨2, by decide⟩) =
      fCore qget(soc₂.adapter0) qget(soc₂.adapter1) qget(soc₂.fdreCosim)
        qget(soc₂.mboxSram0) qget(soc₂.mboxSram1) qget(soc₂.csrSubsys)
        qget(inp₂.ticks) qget(inp₂.jtagTrstN) qget(inp₂.pAxiRsp)
        qget(inp₂.m2WrIn.bvalid) qget(inp₂.m2RdIn.rvalid) qget(inp₂.m2RdIn.rlast)
        qget(inp₂.irqBanks) qget(inp₂.extMbox) qget(inp₂.coreUserExt) qget(inp₂.trimmingReset)
        qget(inp₂.debugResetOut) qget(inp₂.idleExt) qget(inp₂.mboxSram)
        qget((qvec3Get qget(cb2.mAr.ports) ⟨2, by decide⟩) .valid)
        (qvec3Get qget(cb2.mRready) ⟨2, by decide⟩)
        qget((qvec3Get qget(cb2.mAw.ports) ⟨2, by decide⟩) .valid)
        qget((qvec3Get qget(cb2.mWb.w) ⟨2, by decide⟩) .valid)
        (qvec3Get qget(cb2.mWb.bready) ⟨2, by decide⟩) := by
    rw [hAd0, hAd1, hFd, hMs0, hMs1, hCsr, hTks, hJTr, hPRsp, hM2Wb, hM2Rv, hM2Rl,
        hIrq, hEMb, hCuE, hTrim, hDbgO, hIdle, hMbSr,
        hCbTap.1, hCbTap.2.1, hCbTap.2.2.1, hCbTap.2.2.2.1, hCbTap.2.2.2.2]
  have hTupleEq := hW1.trans ((congrArg Prod.snd hWEq).trans hW2.symm)
  have hCsrOutEq := congrArg Prod.fst hWEq
  have hP0 := hM01 ⟨0, by decide⟩ (by decide)
  have hP1 := hM01 ⟨1, by decide⟩ (by decide)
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
    let aw1 := qvec3Get qget(cb1.mAw.ports) i; let aw2 := qvec3Get qget(cb2.mAw.ports) i
    let w1 := qvec3Get qget(cb1.mWb.w) i; let w2 := qvec3Get qget(cb2.mWb.w) i
    let ar1 := qvec3Get qget(cb1.mAr.ports) i; let ar2 := qvec3Get qget(cb2.mAr.ports) i
    exact qAxiAxilAdapter_stepFn_wrIdle_pubEq ad
      (mkAdInOfCb i cb1 awr wr b arr r) (mkAdInOfCb i cb2 awr wr b arr r)
      (rfl : (0#1 : BitVec 1) = 0#1)
      ((addrToAdapter_valid aw1).trans hP.1) ((addrToAdapter_valid aw2).trans hP.2.1)
      ((wToAdapter_valid w1).trans hP.2.2.1) ((wToAdapter_valid w2).trans hP.2.2.2.1)
      hP.2.2.2.2.1
      ((addrToAdapter_valid ar1).trans (hP.2.2.2.2.2.1.trans (addrToAdapter_valid ar2).symm))
      (fun hv => congrArg (fun c =>
        (addrToAdapter (var := QType.interp) (fn := QType.interpFn) (.var c)).interp)
        (hP.2.2.2.2.2.2.1 ((addrToAdapter_valid ar1).symm.trans hv)))
      hP.2.2.2.2.2.2.2
      (rfl : awr = awr) (rfl : wr = wr) (rfl : b = b) (rfl : arr = arr) (rfl : r = r)
  have hAd0Eq : qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .adapter0) =
                qget((qCramAxiSoc.stepFn soc₂ inp₂).1 .adapter0) := by
    rw [hAd0_1, hAd0_2, hAd0, hPAw, hPW, hPB, hPAr, hPR]
    exact hAdHelper qget(soc₂.adapter0) ⟨0, by decide⟩ _ _ _ _ _ hP0
  have hAd1Eq : qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .adapter1) =
                qget((qCramAxiSoc.stepFn soc₂ inp₂).1 .adapter1) := by
    rw [hAd1_1, hAd1_2, hCsrOutEq, hAd1]
    exact hAdHelper qget(soc₂.adapter1) ⟨1, by decide⟩ _ _ _ _ _ hP1
  exact ⟨hAd0Eq, hAd1Eq,
    congrArg Prod.fst hTupleEq,
    congrArg (fun x => x.2.1) hTupleEq,
    congrArg (fun x => x.2.2.1) hTupleEq,
    congrArg (fun x => x.2.2.2.1) hTupleEq,
    congrArg (fun x => x.2.2.2.2.1) hTupleEq,
    congrArg (fun x => x.2.2.2.2.2.1) hTupleEq,
    congrArg (fun x => x.2.2.2.2.2.2.1) hTupleEq,
    congrArg (fun x => x.2.2.2.2.2.2.2.1) hTupleEq,
    congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hTupleEq,
    congrArg (fun x => x.2.2.2.2.2.2.2.2.2) hTupleEq⟩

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
  have hSp1MAr :
      qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 .mAr.ports) =
      qget((stepCrossbarRdFn qget(soc₁.crossbar.rd) 0#1 qget(inp₁.dbusAr) qget(inp₁.dbusRready)
        qget((cbInOfSoc soc₁ inp₁) .mRd)).2 .mAr.ports) :=
    congrArg (fun a : AxiMasterAddrArray3.qtype.interp => qget(a.ports)) hSp1.2.2.2.2.1
  have hSp2MAr :
      qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 .mAr.ports) =
      qget((stepCrossbarRdFn qget(soc₂.crossbar.rd) 0#1 qget(inp₂.dbusAr) qget(inp₁.dbusRready)
        qget((cbInOfSoc soc₂ inp₂) .mRd)).2 .mAr.ports) :=
    congrArg (fun a : AxiMasterAddrArray3.qtype.interp => qget(a.ports)) hSp2.2.2.2.2.1
  have hSp1MAw :
      qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 .mAw.ports) =
      qget((stepCrossbarWrFn qget(soc₁.crossbar.wr) 0#1 qget(inp₁.dbusAw) qget(inp₁.dbusW)
        qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).2 .mAw.ports) :=
    congrArg (fun a : AxiMasterAddrArray3.qtype.interp => qget(a.ports)) hSp1.2.2.2.2.2.2.2.2.2.1
  have hSp2MAw :
      qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 .mAw.ports) =
      qget((stepCrossbarWrFn qget(soc₂.crossbar.wr) 0#1 qget(inp₂.dbusAw) qget(inp₂.dbusW)
        qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).2 .mAw.ports) :=
    congrArg (fun a : AxiMasterAddrArray3.qtype.interp => qget(a.ports)) hSp2.2.2.2.2.2.2.2.2.2.1
  have hSp1MW :
      qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 .mWb.w) =
      qget((stepCrossbarWrFn qget(soc₁.crossbar.wr) 0#1 qget(inp₁.dbusAw) qget(inp₁.dbusW)
        qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).2 .mWb.w) :=
    congrArg (fun wb : AxiMasterWArray3.qtype.interp => qget(wb.w)) hSp1.2.2.2.2.2.2.2.2.2.2
  have hSp2MW :
      qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 .mWb.w) =
      qget((stepCrossbarWrFn qget(soc₂.crossbar.wr) 0#1 qget(inp₂.dbusAw) qget(inp₂.dbusW)
        qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).2 .mWb.w) :=
    congrArg (fun wb : AxiMasterWArray3.qtype.interp => qget(wb.w)) hSp2.2.2.2.2.2.2.2.2.2.2
  have hSp1MBr :
      qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 .mWb.bready) =
      qget((stepCrossbarWrFn qget(soc₁.crossbar.wr) 0#1 qget(inp₁.dbusAw) qget(inp₁.dbusW)
        qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).2 .mWb.bready) :=
    congrArg (fun wb : AxiMasterWArray3.qtype.interp => qget(wb.bready)) hSp1.2.2.2.2.2.2.2.2.2.2
  have hSp2MBr :
      qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 .mWb.bready) =
      qget((stepCrossbarWrFn qget(soc₂.crossbar.wr) 0#1 qget(inp₂.dbusAw) qget(inp₂.dbusW)
        qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).2 .mWb.bready) :=
    congrArg (fun wb : AxiMasterWArray3.qtype.interp => qget(wb.bready)) hSp2.2.2.2.2.2.2.2.2.2.2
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
    intro i; dsimp only; rw [hSp1MAw, hSp2MAw]
    exact ⟨(hWr.2.2.2.2.2.1 i).1, (hWr.2.2.2.2.2.1 i).2.1⟩
  have hMWEq : ∀ i : Fin 3,
      let c1 := (qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
      let c2 := (qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
      qget((qvec3Get qget(c1.mWb.w) i) .valid) = qget((qvec3Get qget(c2.mWb.w) i) .valid) ∧
      (qget((qvec3Get qget(c1.mWb.w) i) .valid) = 1#1 →
        AxiWPayPubEq qget((qvec3Get qget(c1.mWb.w) i) .payload)
                     qget((qvec3Get qget(c2.mWb.w) i) .payload)) := by
    intro i; dsimp only; rw [hSp1MW, hSp2MW]
    exact ⟨(hWr.2.2.2.2.2.1 i).2.2.1, (hWr.2.2.2.2.2.1 i).2.2.2⟩
  have hMRrEq :
      qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 .mRready) =
      qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 .mRready) := by
    rw [hSp1.2.2.2.2.2.1, hSp2.2.2.2.2.2.1]; exact hRd.2.2.1
  have hMBrEq :
      qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2 .mWb.bready) =
      qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2 .mWb.bready) := by
    rw [hSp1MBr, hSp2MBr]; exact hWr.2.2.2.2.1
  have hCongr := qCramAxiSoc_step_ct_congr soc₁ soc₂ inp₁ inp₂ hPos hRst₁
    hPub.adapter0Eq hPub.adapter1Eq hPub.fdreCosimEq hPub.mboxSram0Eq hPub.mboxSram1Eq
    hPub.csrSubsysEq hTks hRst₂ hJTr hPRsp hM2W hM2R.2.2.2.2.2 hM2R.2.2.2.1
    hIrq hEMb hCuE hTrim hDbgO hIdle hMbSr
    ⟨(hMArEq ⟨2, by decide⟩).1, congrArg (fun v => qvec3Get v ⟨2, by decide⟩) hMRrEq,
     (hMAwEq ⟨2, by decide⟩).1, (hMWEq ⟨2, by decide⟩).1,
     congrArg (fun v => qvec3Get v ⟨2, by decide⟩) hMBrEq⟩
    (fun i hi => by
      have hZi := hWr.2.2.2.2.2.2.1 i hi
      have hAw1 : qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₁.crossbar)
          (cbInOfSoc soc₁ inp₁)).2 .mAw.ports) i) .valid) = 0#1 := by rw [hSp1MAw]; exact hZi.1
      have hW1 : qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₁.crossbar)
          (cbInOfSoc soc₁ inp₁)).2 .mWb.w) i) .valid) = 0#1 := by rw [hSp1MW]; exact hZi.2
      exact ⟨hAw1, (hMAwEq i).1.symm.trans hAw1, hW1, (hMWEq i).1.symm.trans hW1,
        congrArg (fun v => qvec3Get v i) hMBrEq, (hMArEq i).1, (hMArEq i).2,
        congrArg (fun v => qvec3Get v i) hMRrEq⟩)
  obtain ⟨hAd0Eq, hAd1Eq, hFd', hMs0', hMs1', hCsr', hIrq', hVRst', hVDrst', hRv', hMb0', hMb1'⟩ :=
    hCongr
  obtain ⟨hE1Cb, hE1AwR, _, _, hE1ArR, _, hE1M2Aw, hE1M2W, hE1M2Br, hE1M2Ar, hE1M2Rr, _, _⟩ := hE1
  obtain ⟨hE2Cb, _, _, _, _, _, hE2M2Aw, hE2M2W, hE2M2Br, hE2M2Ar, hE2M2Rr, _, _⟩ := hE2
  have hE1M2AwV : qget((qCramAxiSoc.stepFn soc₁ inp₁).2 .m2Aw.valid) =
      qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
        .mAw.ports) ⟨2, by decide⟩) .valid) :=
    congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) hE1M2Aw
  have hE2M2AwV : qget((qCramAxiSoc.stepFn soc₂ inp₂).2 .m2Aw.valid) =
      qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
        .mAw.ports) ⟨2, by decide⟩) .valid) :=
    congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) hE2M2Aw
  have hE1M2WV : qget((qCramAxiSoc.stepFn soc₁ inp₁).2 .m2W.valid) =
      qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
        .mWb.w) ⟨2, by decide⟩) .valid) :=
    congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) hE1M2W
  have hE2M2WV : qget((qCramAxiSoc.stepFn soc₂ inp₂).2 .m2W.valid) =
      qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
        .mWb.w) ⟨2, by decide⟩) .valid) :=
    congrArg (fun c : AxiWChan.qtype.interp => qget(c.valid)) hE2M2W
  have hE1M2WP : qget((qCramAxiSoc.stepFn soc₁ inp₁).2 .m2W.payload) =
      qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
        .mWb.w) ⟨2, by decide⟩) .payload) :=
    congrArg (fun c : AxiWChan.qtype.interp => qget(c.payload)) hE1M2W
  have hE2M2WP : qget((qCramAxiSoc.stepFn soc₂ inp₂).2 .m2W.payload) =
      qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
        .mWb.w) ⟨2, by decide⟩) .payload) :=
    congrArg (fun c : AxiWChan.qtype.interp => qget(c.payload)) hE2M2W
  have hE1M2ArV : qget((qCramAxiSoc.stepFn soc₁ inp₁).2 .m2Ar.valid) =
      qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₁.crossbar) (cbInOfSoc soc₁ inp₁)).2
        .mAr.ports) ⟨2, by decide⟩) .valid) :=
    congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) hE1M2Ar
  have hE2M2ArV : qget((qCramAxiSoc.stepFn soc₂ inp₂).2 .m2Ar.valid) =
      qget((qvec3Get qget((qAxiCrossbar.stepFn qget(soc₂.crossbar) (cbInOfSoc soc₂ inp₂)).2
        .mAr.ports) ⟨2, by decide⟩) .valid) :=
    congrArg (fun c : AxiAddrChan.qtype.interp => qget(c.valid)) hE2M2Ar
  refine ⟨⟨hCbPub, hAd0Eq, hAd1Eq, hFd', hMs0', hMs1', hCsr'⟩,
    hVRst', hVDrst', hRv', hIrq', hMb0', hMb1',
    by rw [hE1M2Br, hE2M2Br, hMBrEq],
    by rw [hE1M2Rr, hE2M2Rr, hMRrEq],
    by rw [hE1M2AwV, hE2M2AwV]; exact (hMAwEq ⟨2, by decide⟩).1,
    fun hv => by
      rw [hE1M2Aw, hE2M2Aw]
      rw [hE1M2AwV] at hv; exact (hMAwEq ⟨2, by decide⟩).2 hv,
    by rw [hE1M2WV, hE2M2WV]; exact (hMWEq ⟨2, by decide⟩).1,
    fun hv => by
      rw [hE1M2WP, hE2M2WP]
      rw [hE1M2WV] at hv; exact (hMWEq ⟨2, by decide⟩).2 hv,
    by rw [hE1M2ArV, hE2M2ArV]; exact (hMArEq ⟨2, by decide⟩).1,
    fun hv => by
      rw [hE1M2Ar, hE2M2Ar]
      rw [hE1M2ArV] at hv; exact (hMArEq ⟨2, by decide⟩).2 hv,
    ?_, ?_, ?_⟩
  · have hCbSt : qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr) =
        (stepCrossbarWrFn qget(soc₁.crossbar.wr) 0#1 qget(inp₁.dbusAw) qget(inp₁.dbusW)
          qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).1 :=
      (congrArg (fun cb : CrossbarState.qtype.interp => qget(cb.wr)) hE1Cb).trans hSp1.2.1
    have hLift : ∀ (w : CrossbarWrState.qtype.interp),
        qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr) = w →
        ((qget(w.addr.ctrl.mAvalid) = 1#1 → qget(w.addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
         (qget(w.mWcValid) = 1#1 →
           qget(w.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧ qget(w.addr.ctrl.mDecerr) = 0#1) ∧
         (qget(w.s0.wSelectValid) = 1#1 → qget(w.s0.wSelect) = AxiAperture.m2.toQ) ∧
         (∀ i : Fin 3, i.val < 2 →
           qget((qvec3Get qget(w.masters) i) .aw.mValid) = 0#1 ∧
           qget((qvec3Get qget(w.masters) i) .w.main.valid) = 0#1 ∧
           qget((qvec3Get qget(w.masters) i) .w.temp.valid) = 0#1)) →
        ((qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.addr.ctrl.mAvalid) = 1#1 →
            qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.addr.ctrl.mSelect) =
              AxiAperture.m2.toQ) ∧
         (qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.mWcValid) = 1#1 →
            qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.addr.ctrl.mSelect) =
              AxiAperture.m2.toQ ∧
            qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.addr.ctrl.mDecerr) = 0#1) ∧
         (qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.s0.wSelectValid) = 1#1 →
            qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.s0.wSelect) =
              AxiAperture.m2.toQ) ∧
         (∀ i : Fin 3, i.val < 2 →
            qget((qvec3Get qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.masters) i)
              .aw.mValid) = 0#1 ∧
            qget((qvec3Get qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.masters) i)
              .w.main.valid) = 0#1 ∧
            qget((qvec3Get qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.masters) i)
              .w.temp.valid) = 0#1)) := by
      intro w hw h; rw [← hw] at h; exact h
    exact hLift _ hCbSt hWr.2.2.2.2.2.2.2.1
  · intro P hCur hNew
    have hCbRdSt : qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.rd) =
        (stepCrossbarRdFn qget(soc₁.crossbar.rd) 0#1 qget(inp₁.dbusAr) qget(inp₁.dbusRready)
          qget((cbInOfSoc soc₁ inp₁) .mRd)).1 :=
      (congrArg (fun cb : CrossbarState.qtype.interp => qget(cb.rd)) hE1Cb).trans hSp1.1
    have hArRdy : qget((qCramAxiSoc.stepFn soc₁ inp₁).2 .dbusArready) =
        qget(soc₁.crossbar.rd.addr.ctrl.sAready) :=
      hE1ArR.trans (hSp1.2.2.1.trans rfl)
    have hBase := hRd.2.2.2.2 P hCur hNew
    have hLift : ∀ (rd : CrossbarRdState.qtype.interp),
        qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.rd) = rd →
        ((qget(rd.addr.ctrl.mAvalid) = 1#1 ∨ qget(rd.addr.ctrl.mRcValid) = 1#1) →
          qget(rd.addr.ctrl.state) = 1#1 ∧ qget(rd.addr.ctrl.sAready) = 0#1 ∧
          qget(soc₁.crossbar.rd.addr.ctrl.sAready) = 0#1 ∧ P) →
        (qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
         qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
          qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.rd.addr.ctrl.state) = 1#1 ∧
          qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.rd.addr.ctrl.sAready) = 0#1 ∧
          qget((qCramAxiSoc.stepFn soc₁ inp₁).2 .dbusArready) = 0#1 ∧ P := by
      intro rd hrd h hIn; rw [← hrd] at h
      obtain ⟨h1, h2, h3, h4⟩ := h hIn
      exact ⟨h1, h2, hArRdy.trans h3, h4⟩
    exact hLift _ hCbRdSt hBase
  · intro P hCur hNew
    have hCbWrSt : qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr) =
        (stepCrossbarWrFn qget(soc₁.crossbar.wr) 0#1 qget(inp₁.dbusAw) qget(inp₁.dbusW)
          qget(inp₁.dbusBready) qget((cbInOfSoc soc₁ inp₁) .mWr)).1 :=
      (congrArg (fun cb : CrossbarState.qtype.interp => qget(cb.wr)) hE1Cb).trans hSp1.2.1
    have hAwRdy : qget((qCramAxiSoc.stepFn soc₁ inp₁).2 .dbusAwready) =
        qget(soc₁.crossbar.wr.addr.ctrl.sAready) :=
      hE1AwR.trans (hSp1.2.2.2.2.2.2.1.trans rfl)
    have hBase := hWr.2.2.2.2.2.2.2.2 P hCur hNew
    have hLift : ∀ (wr : CrossbarWrState.qtype.interp),
        qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr) = wr →
        ((qget(wr.addr.ctrl.mAvalid) = 1#1 ∨ qget(wr.addr.ctrl.mRcValid) = 1#1) →
          qget(wr.addr.ctrl.state) = 1#1 ∧ qget(wr.addr.ctrl.sAready) = 0#1 ∧
          qget(soc₁.crossbar.wr.addr.ctrl.sAready) = 0#1 ∧ P) →
        (qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
         qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
          qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.addr.ctrl.state) = 1#1 ∧
          qget((qCramAxiSoc.stepFn soc₁ inp₁).1 .crossbar.wr.addr.ctrl.sAready) = 0#1 ∧
          qget((qCramAxiSoc.stepFn soc₁ inp₁).2 .dbusAwready) = 0#1 ∧ P := by
      intro wr hwr h hIn; rw [← hwr] at h
      obtain ⟨h1, h2, h3, h4⟩ := h hIn
      exact ⟨h1, h2, hAwRdy.trans h3, h4⟩
    exact hLift _ hCbWrSt hBase

/-! ## 2. Axiom Hygiene Audit (`<= std3`, ZERO `Kraken.*`) -/

section AxiomAudit

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.qCramAxiSoc_pubEq_step'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms qCramAxiSoc_pubEq_step

end AxiomAudit

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

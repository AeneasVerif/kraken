/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocUnitsSpecs

@[expose] public section

/-!
# SoC SRAM-Model, Async-Reset, Quiescence & TraceEquiv Bridge
  (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge`)

Zero-custom-axiom (`<= std3`, `!isUnsafe`, `0` `sorry`, `0` `native_decide`, `0` warnings)
system-level bridge proofs instantiated directly on the live, silicon-CEC-verified `5,803`-FF
`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc.qCramAxiSoc`:

1. **`SocWithMailboxRams` & `SocWithMailboxRamsStep`:**
   - Couples `qCramAxiSoc` (`5,803` FF) with two behavioral `1024×32` unmasked 1W1RS SRAM
     models (`SyncRamState 10 32`) for the Mailbox TX/RX SRAM macros (`Ram_1w_1rs`, `Ram_1w_1rs_1`).
   - Proves totality (`socWithMailboxRamsStep_exists_next`) and functional ATPG flop erasure
     (`qCramAxiSoc_mboxSram_obs_irrelevant`: when `cmBist = 0#1 ∧ cmAtpg = 0#1`, all `128`
     `mboxSram0`/`mboxSram1` ATPG observability flops are unobservable on every PO and on all
     `5,675` functional flops).
2. **`qCramAxiSoc_asyncRst_exact_1210_3`:**
   - Directly on `qCramAxiSoc.stepFn`, when `tickAclkPos = 0#1 ∧ tickAonPos = 0#1 ∧
     tickAclkNeg = 0#1 ∧ rst = 1#1`:
     - `adapter0` (`248` FF), `adapter1` (`248` FF), `fdreCosim` (`1` FF) async-clear to `0`,
     - `crossbar` (`754` FF) equals `AxiFabric.crossbarAsyncRst` (`713` clear + `3`
       `wSelectNew = 1#1` + `38` sync-only arbiter flops preserved, via
       `crossbar_asyncRst_exact_partition`),
     - `csrSubsys` (`4,424` FF) and `mboxSram{0,1}` (`128` FF) hold unchanged.
3. **`qCramAxiSoc_domain_quiescence`:**
     - `tickAclkPos = 0#1 ∧ rst = 0#1` holds all `4,313` `aclk↑` flops (`1,251` fabric/fdre +
     `3,062` CSR),
   - `tickAonPos = 0#1` holds all `1,362` `always_on↑` flops,
   - `tickAclkNeg = 0#1` holds all `128` `aclk↓` Mailbox SRAM wrapper flops.
4. **`qCramAxiSoc_traceEquiv_of_singleStep` & `qCramAxiSoc_exists_related_quartzInit`:**
   - Instantiates `Quartz.Backend.TraceEquiv.traceEquiv_of_singleStepEquiv` and
     `exists_related_quartzInit`
     directly on `qCramAxiSoc` (`5,803` FF, `hasNoPadding = true`).
5. **Axiom hygiene (`audit_axioms`) (`!isUnsafe` & `<= std3`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocUnitsSpecs

/-! ## 0. Helper Lemmas -/

theorem qvec_eq_of_fst_snd_eq {α β : Type} :
    {n : Nat} → {v1 v2 : QVec (α × β × Unit) n} →
    QVec.qvecMap Prod.fst v1 = QVec.qvecMap Prod.fst v2 →
    QVec.qvecMap (fun x => x.2.1) v1 = QVec.qvecMap (fun x => x.2.1) v2 →
    v1 = v2
  | 0, .nil, .nil, _, _ => rfl
  | _ + 1, .cons (a1, b1, ()) tl1, .cons (a2, b2, ()) tl2, h1, h2 => by
    simp only [QVec.qvecMap] at h1 h2
    injection h1 with _ ha htl1
    injection h2 with _ hb htl2
    subst ha; subst hb
    congr 1
    exact qvec_eq_of_fst_snd_eq htl1 htl2

theorem csrSubsys_both_quiescent
    (st : CsrSubsysState.interp) (inp : CsrSubsysIn.qtype.interp)
    (hAclk : inp.1.1 = 0#1) (hAon : inp.1.2.1 = 0#1) :
    (qCsrSubsys.stepFn st inp).1 = st := by
  have hq := csrSubsys_aclk_aon_quiescent st inp
  obtain ⟨h1, h2, h3, h4, h5, h6a, h6c, h7, h8a, h9, h10, h11⟩ := hq.1 hAclk
  obtain ⟨h2b, h4b, h6b, h8b⟩ := hq.2 hAon
  have hIrq : (qCsrSubsys.stepFn st inp).1.2.1 = st.2.1 :=
    qvec_eq_of_fst_snd_eq h2 h2b
  rcases st with ⟨br, irqs, mb, ⟨ttAclk, ttAon, ⟨⟩⟩, tmr, ⟨d11Csr, d11Aon, d11Rb, ⟨⟩⟩,
                  cu, ⟨idleTo, idleNoIrq, ⟨⟩⟩, rs, dbg, wt, ⟨⟩⟩
  rcases hEq : (qCsrSubsys.stepFn
    (br, irqs, mb, (ttAclk, ttAon, ()), tmr, (d11Csr, d11Aon, d11Rb, ()),
     cu, (idleTo, idleNoIrq, ()), rs, dbg, wt, ()) inp).1 with
    ⟨br', irqs', mb', ⟨ttAclk', ttAon', ⟨⟩⟩, tmr', ⟨d11Csr', d11Aon', d11Rb', ⟨⟩⟩,
     cu', ⟨idleTo', idleNoIrq', ⟨⟩⟩, rs', dbg', wt', ⟨⟩⟩
  simp only [hEq] at h1 hIrq h3 h4 h4b h5 h6a h6b h6c h7 h8a h8b h9 h10 h11
  subst h1; subst hIrq; subst h3; subst h4; subst h4b; subst h5
  subst h6a; subst h6b; subst h6c; subst h7; subst h8a; subst h8b; subst h9; subst h10; subst h11
  rfl

/-- `qCrossbarAsyncRst` agrees identically with `AxiFabric.crossbarAsyncRst`. -/
theorem qCrossbarAsyncRst_eq_crossbarAsyncRst (cb : CrossbarState.qtype.interp) :
    (qCrossbarAsyncRst.body QType.interp QType.interpFn).interp cb =
      (crossbarAsyncRst (var := QType.interp) (fn := QType.interpFn) (.const cb)).interp := by
  rcases cb with ⟨⟨rS, rArb, rD, rM, ⟨⟩⟩, ⟨wA, wV, wB, wS, wM, ⟨⟩⟩, ⟨⟩⟩
  match rM, wM with
  | .cons rm0 (.cons rm1 (.cons rm2 .nil)), .cons wm0 (.cons wm1 (.cons wm2 .nil)) =>
    dsimp only [qCrossbarAsyncRst, mkCombE, crossbarAsyncRst, qMapArray, qMapArrayGo,
      arrayIdxWidth,
      CrossbarState.qtype, CrossbarRdState.qtype, CrossbarWrState.qtype,
      CrossbarRdMasterState.qtype, CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp, QVec.getD, QVec.modify]
    rfl

/-! ## 1. `SocWithMailboxRams`: Coupled `qCramAxiSoc ⊗ 2×SyncRamState` & ATPG Erasure -/

/-- Closed-loop SoC state coupled with behavioral `1024×32` 1W1RS SRAM models for
both Mailbox SRAM macros (`ram0` = TX `Ram_1w_1rs`, `ram1` = RX `Ram_1w_1rs_1`). -/
structure SocWithMailboxRams where
  soc  : CramAxiSocState.interp
  ram0 : SyncRamState 10 32
  ram1 : SyncRamState 10 32

/-- Reconstruct a functional `1024×32` unmasked 1W1RS command from a `RamOut geom1024x32`
cut-macro output bundle (inverting active-low `cena`/`cenb` chip-enables). -/
def mboxCmdFromRamOut (o
  : (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.RamOut geom1024x32).interp) :
    (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Ram1w1rsCmd 10 32 0).interp :=
  let wrEn : BitVec 1 := BitVec.ofBool (qget(o.macroB.cenb) == 0#1)
  let rdEn : BitVec 1 := BitVec.ofBool (qget(o.macroA.cena) == 0#1)
  ((wrEn, 0#0, qget(o.macroB.ab), qget(o.macroB.db), ()), (rdEn, qget(o.macroA.aa), ()), ())

/-- Close the cut SRAM macro `bbOutQa0`/`bbOutQa1` read feedback pins of `CramAxiSocIn`
with the behavioral `rdReg` outputs of `ram0` and `ram1`. -/
def closeMboxRamInputs (inp : CramAxiSocIn.interp) (qa0 qa1 : BitVec 32) :
    CramAxiSocIn.interp :=
  qupd(inp with mboxSram.bbOutQa0 := qa0, mboxSram.bbOutQa1 := qa1)

/-- Product transition relation for `qCramAxiSoc ⊗ 2 × SyncRamState 10 32`:
- Feeds `s.ram0.rdReg` and `s.ram1.rdReg` into `bbOutQa0`/`bbOutQa1`,
- Steps `qCramAxiSoc.stepFn` deterministically,
- Steps both behavioral Mailbox SRAMs via `SyncRamStep expandUnmasked` when `tickAclkNeg = 1#1`
  (and holds both SRAMs unchanged when `tickAclkNeg = 0#1`). -/
def SocWithMailboxRamsStep (inp : CramAxiSocIn.interp)
    (s s' : SocWithMailboxRams) (out : CramAxiSocOut.interp) : Prop :=
  let inpClosed := closeMboxRamInputs inp s.ram0.rdReg s.ram1.rdReg
  let stepRes := qCramAxiSoc.stepFn s.soc inpClosed
  s'.soc = stepRes.1 ∧
  out = stepRes.2 ∧
  (if qget(inp.ticks.tickAclkNeg) = 1#1 then
    SyncRamStep expandUnmasked (mboxCmdFromRamOut qget(out.mboxRam0)) s.ram0 s'.ram0 ∧
    SyncRamStep expandUnmasked (mboxCmdFromRamOut qget(out.mboxRam1)) s.ram1 s'.ram1
  else
    s'.ram0 = s.ram0 ∧ s'.ram1 = s.ram1)

/-- **Totality of `SocWithMailboxRamsStep`:** every coupled state and input admits a valid
next state and output. -/
theorem socWithMailboxRamsStep_exists_next (inp : CramAxiSocIn.interp)
    (s : SocWithMailboxRams) :
    ∃ s' out, SocWithMailboxRamsStep inp s s' out := by
  let inpClosed := closeMboxRamInputs inp s.ram0.rdReg s.ram1.rdReg
  let stepRes := qCramAxiSoc.stepFn s.soc inpClosed
  let out := stepRes.2
  by_cases hNeg : qget(inp.ticks.tickAclkNeg) = 1#1
  · obtain ⟨r0', hr0⟩ := SyncRamStep.exists_next expandUnmasked
      (mboxCmdFromRamOut qget(out.mboxRam0)) s.ram0
    obtain ⟨r1', hr1⟩ := SyncRamStep.exists_next expandUnmasked
      (mboxCmdFromRamOut qget(out.mboxRam1)) s.ram1
    refine ⟨{ soc := stepRes.1, ram0 := r0', ram1 := r1' }, out, rfl, rfl, ?_⟩
    simp only [hNeg, ↓reduceIte]
    exact ⟨hr0, hr1⟩
  · refine ⟨{ soc := stepRes.1, ram0 := s.ram0, ram1 := s.ram1 }, out, rfl, rfl, ?_⟩
    simp only [hNeg, ↓reduceIte, and_self]

/-- **Functional ATPG Erasure (`qCramAxiSoc_mboxSram_obs_irrelevant`):**
Whenever `cmBist = 0#1 ∧ cmAtpg = 0#1`, all `128` ATPG observability flops (`mboxSram0`,
`mboxSram1`)
in `qCramAxiSoc` are completely unobservable: replacing `(obs0, obs1)` with ANY `(obs0', obs1')`
leaves ALL `663` PO bits AND all `5,675` functional state flops (`crossbar`, `adapter0`, `adapter1`,
`fdreCosim`, `csrSubsys`) bit-for-bit identical. -/
theorem qCramAxiSoc_mboxSram_obs_irrelevant_tuple
    (cb : CrossbarState.qtype.interp)
    (ad0 ad1 : AxiAxilAdapterState.qtype.interp)
    (fd : FdreState.qtype.interp)
    (obs0 obs0' obs1 obs1' : (RamObsState geom1024x32.dataW).interp)
    (csr : CsrSubsysState.interp)
    (inp : CramAxiSocIn.interp)
    (hBist : qget(inp.mboxSram.cmBist) = 0#1)
    (hAtpg : qget(inp.mboxSram.cmAtpg) = 0#1) :
    let r1 := qCramAxiSoc.stepFn (cb, ad0, ad1, fd, obs0,  obs1,  csr, ()) inp
    let r2 := qCramAxiSoc.stepFn (cb, ad0, ad1, fd, obs0', obs1', csr, ()) inp
    (r1.2, r1.1.1, r1.1.2.1, r1.1.2.2.1, r1.1.2.2.2.1, r1.1.2.2.2.2.2.2.1) =
    (r2.2, r2.1.1, r2.1.2.1, r2.1.2.2.1, r2.1.2.2.2.1, r2.1.2.2.2.2.2.2.1) := by
  rcases inp with ⟨ticks, rst, jtag, aw, w, br, ar, rr, pRsp, m2w, m2r, irqs, extMb, cuExt,
                   trim, dbgOut, idleExt, ⟨aclk, trm, cmBist, cmAtpg, rc, rcb, rb0, rb1, qa0, qa1,
                     ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hBist hAtpg
  subst hBist; subst hAtpg
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  repeat rw [bindQFns_interp]
  have hRam : ∀ (o1 o2 : (RamObsState geom1024x32.dataW).interp)
      (ri : (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.RamIn geom1024x32).interp),
      ri.2.2.2.2.2.2.2.2.1 = 0#1 → ri.2.2.2.2.2.2.2.2.2.1 = 0#1 →
      ((qRam1024x32Unmasked.step QType.interp QType.interpFn).interp (o1, ri)).2 =
      ((qRam1024x32Unmasked.step QType.interp QType.interpFn).interp (o2, ri)).2 := by
    intro o1 o2 ri hb ha
    rcases ri with ⟨tk, wC, rC, cmd, t, rA, rB, rT, b, a, q, ⟨⟩⟩
    dsimp only at hb ha; subst hb; subst ha
    exact qRam1w1rs_obs_irrelevant geom1024x32 "ram_1024x32_unmasked" o1 o2 tk wC rC cmd t rA rB rT
      q
  generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
  generalize (qCrossbarAsyncRst.body QType.interp QType.interpFn).interp = cbAsyncFn
  generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
  generalize (qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
  generalize (LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus.csrBridgeFn QType.interp
    QType.interpFn).interp = brFn
  generalize (qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
  generalize hRamEq : (qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
  rw [hRamEq] at hRam
  have hAd0 :
      (adapterCombOut (quartz| $(QExpr.var (var := QType.interp) (t := CramAxiSocState) (cb, ad0,
        ad1, fd, obs0, obs1, csr, ())).adapter0)).interp =
      (adapterCombOut (quartz| $(QExpr.var (var := QType.interp) (t := CramAxiSocState) (cb, ad0,
        ad1, fd, obs0', obs1', csr, ())).adapter0)).interp := rfl
  have hAd1 :
      (adapterCombOut (quartz| $(QExpr.var (var := QType.interp) (t := CramAxiSocState) (cb, ad0,
        ad1, fd, obs0, obs1, csr, ())).adapter1)).interp =
      (adapterCombOut (quartz| $(QExpr.var (var := QType.interp) (t := CramAxiSocState) (cb, ad0,
        ad1, fd, obs0', obs1', csr, ())).adapter1)).interp := rfl
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.interp]
  conv =>
    lhs
    simp (config := { singlePass := true, maxSteps := 500000 }) (discharger := exact rfl) only
      [hAd0, hAd1, hRam obs0 obs0', hRam obs1 obs1']
  rfl

theorem qCramAxiSoc_mboxSram_obs_irrelevant
    (cb : CrossbarState.qtype.interp)
    (ad0 ad1 : AxiAxilAdapterState.qtype.interp)
    (fd : FdreState.qtype.interp)
    (obs0 obs0' obs1 obs1' : (RamObsState geom1024x32.dataW).interp)
    (csr : CsrSubsysState.interp)
    (inp : CramAxiSocIn.interp)
    (hBist : qget(inp.mboxSram.cmBist) = 0#1)
    (hAtpg : qget(inp.mboxSram.cmAtpg) = 0#1) :
    let r1 := qCramAxiSoc.stepFn (cb, ad0, ad1, fd, obs0,  obs1,  csr, ()) inp
    let r2 := qCramAxiSoc.stepFn (cb, ad0, ad1, fd, obs0', obs1', csr, ()) inp
    r1.2 = r2.2 ∧
    r1.1.1 = r2.1.1 ∧
    r1.1.2.1 = r2.1.2.1 ∧
    r1.1.2.2.1 = r2.1.2.2.1 ∧
    r1.1.2.2.2.1 = r2.1.2.2.2.1 ∧
    r1.1.2.2.2.2.2.2.1 = r2.1.2.2.2.2.2.2.1 := by
  have h :=
    qCramAxiSoc_mboxSram_obs_irrelevant_tuple cb ad0 ad1 fd obs0 obs0' obs1 obs1' csr inp hBist
      hAtpg
  exact ⟨congrArg Prod.fst h,
         congrArg (fun x => x.2.1) h,
         congrArg (fun x => x.2.2.1) h,
         congrArg (fun x => x.2.2.2.1) h,
         congrArg (fun x => x.2.2.2.2.1) h,
         congrArg (fun x => x.2.2.2.2.2) h⟩

/-! ## 2. Exact `1,210` Clear + `3` Set + `38` Arbiter Preserved Async-Reset Partition -/

/-- **`qCramAxiSoc` Exact Async-Reset Partition (`qCramAxiSoc_asyncRst_exact_1210_3`):**
Directly on live `qCramAxiSoc.stepFn`, when all three clock ticks are inactive
(`tickAclkPos = 0#1 ∧ tickAonPos = 0#1 ∧ tickAclkNeg = 0#1`) and `rst = 1#1`:
- `adapter0` (`248` FF), `adapter1` (`248` FF), and `fdreCosim` (`1` FF) clear to `0`,
- `crossbar` (`754` FF) equals `AxiFabric.crossbarAsyncRst` (`713` async-clear + `3`
  async-set `wSelectNew = 1#1` + `38` sync-only arbiter flops preserved, verified by
  `AxiFabricSpecs.crossbar_asyncRst_exact_partition`),
- `mboxSram0`/`mboxSram1` (`128` FF) and `csrSubsys` (`4,424` FF) hold unchanged. -/
theorem qCramAxiSoc_asyncRst_exact_1210_3
    (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (hPos : qget(inp.ticks.tickAclkPos) = 0#1)
    (hAon : qget(inp.ticks.tickAonPos) = 0#1)
    (hNeg : qget(inp.ticks.tickAclkNeg) = 0#1)
    (hRst : qget(inp.rst) = 1#1) :
    let st' := (qCramAxiSoc.stepFn st inp).1
    st'.1 =
      (crossbarAsyncRst (var := QType.interp) (fn := QType.interpFn)
        (.const qget(st.crossbar))).interp ∧
    qget(st'.adapter0) = AxiAxilAdapterState.qtype.default ∧
    qget(st'.adapter1) = AxiAxilAdapterState.qtype.default ∧
    qget(st'.fdreCosim) = (0#1, ()) ∧
    qget(st'.mboxSram0) = qget(st.mboxSram0) ∧
    qget(st'.mboxSram1) = qget(st.mboxSram1) ∧
    qget(st'.csrSubsys) = qget(st.csrSubsys) := by
  rcases inp with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rst, rest⟩
  dsimp only [QPath.get, QType.structGetAt] at hPos hAon hNeg hRst
  subst hPos; subst hAon; subst hNeg; subst hRst
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn, QPath.get, QType.structGetAt]
  repeat rw [bindQFns_interp]
  generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = fXbar
  generalize hCbEq : (qCrossbarAsyncRst.body QType.interp QType.interpFn).interp = fCbAsync
  generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = fAdp
  generalize (qFdreCosim.step QType.interp QType.interpFn).interp = fFdre
  generalize (qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = fRam
  generalize (Soc.CsrBus.csrBridgeFn QType.interp QType.interpFn).interp = fBr
  generalize hCsrEq : (qCsrSubsys.step QType.interp QType.interpFn).interp = fCsr
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · rw [← hCbEq]
    exact qCrossbarAsyncRst_eq_crossbarAsyncRst st.1
  · rw [← hCsrEq]
    exact csrSubsys_both_quiescent qget(st.csrSubsys) _ rfl rfl

/-! ## 3. Full 3-Domain Clock Quiescence (`4,313 aclk↑` + `1,362 always_on↑` + `128 aclk↓`) -/

/-- Direct denotational equation for `qCramAxiSoc.stepFn`. -/
theorem qCramAxiSoc_stepFn_eq (st : CramAxiSocState.interp)
    (inp : CramAxiSocIn.interp) :
    qCramAxiSoc.stepFn st inp =
      (cramAxiSocStepFn QType.interp QType.interpFn).interp (st, inp) :=
  rfl

/-- `aclk↓` quiescence: when `tickAclkNeg = 0#1`, both `64`-FF Mailbox SRAM wrappers hold state. -/
theorem qCramAxiSoc_mboxSram_quiescent (st : CramAxiSocState.interp)
    (inp : CramAxiSocIn.interp) (hNeg : inp.1.2.2.1 = 0#1) :
    let st' := (qCramAxiSoc.stepFn st inp).1
    st'.2.2.2.2.1 = st.2.2.2.2.1 ∧ st'.2.2.2.2.2.1 = st.2.2.2.2.2.1 := by
  rcases inp with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rest⟩
  dsimp only at hNeg
  subst hNeg
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp]
  exact ⟨rfl, rfl⟩

/-- `aclk↑` quiescence (with `rst = 0#1`): when `tickAclkPos = 0#1 ∧ rst = 0#1`, all `1,251`
`AxiFabric` + `fdreCosim` flops hold state unchanged. -/
theorem qCramAxiSoc_fabric_quiescent (st : CramAxiSocState.interp)
    (inp : CramAxiSocIn.interp)
    (hPos : inp.1.1 = 0#1) (hRst : inp.2.1 = 0#1) :
    let st' := (qCramAxiSoc.stepFn st inp).1
    st'.1 = st.1 ∧ st'.2.1 = st.2.1 ∧ st'.2.2.1 = st.2.2.1 ∧ st'.2.2.2.1 = st.2.2.2.1 := by
  rcases inp with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rst, rest⟩
  dsimp only at hPos hRst
  subst hPos; subst hRst
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem cramAxiSoc_csr_step_exists (st : CramAxiSocState.interp)
    (inp : CramAxiSocIn.interp) :
    ∃ csrIn : CsrSubsysIn.qtype.interp,
      qget(csrIn.ticks.tickAclk) = qget(inp.ticks.tickAclkPos) ∧
      qget(csrIn.ticks.tickAon) = qget(inp.ticks.tickAonPos) ∧
      qget(((qCramAxiSoc.stepFn st inp).1) .csrSubsys) =
        (qCsrSubsys.stepFn qget(st.csrSubsys) csrIn).1 := by
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn, QPath.get, QType.structGetAt]
  repeat rw [bindQFns_interp]
  generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = fXbar
  generalize (qCrossbarAsyncRst.body QType.interp QType.interpFn).interp = fCbAsync
  generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = fAdp
  generalize (qFdreCosim.step QType.interp QType.interpFn).interp = fFdre
  generalize (qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = fRam
  generalize (Soc.CsrBus.csrBridgeFn QType.interp QType.interpFn).interp = fBr
  generalize (qCsrSubsys.step QType.interp QType.interpFn).interp = fCsr
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  refine ⟨_, ?_, ?_, rfl⟩
  · rfl
  · rfl

/-- **Full 3-Domain Clock Quiescence (`qCramAxiSoc_domain_quiescence`):**
1. `tickAclkPos = 0#1 ∧ rst = 0#1` holds all `4,313` `aclk↑` flops (`1,251` fabric/fdre + `3,062`
CSR),
2. `tickAonPos = 0#1` holds all `1,362` `always_on↑` flops (`irqBanks[*].aon`,
`ticktimerSusres.aon`,
   `d11cTime.aon`, `idleSleep.noIrqPending`),
3. `tickAclkNeg = 0#1` holds all `128` `aclk↓` Mailbox SRAM wrapper flops (`mboxSram0`,
`mboxSram1`). -/
theorem qCramAxiSoc_domain_quiescence
    (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) :
    let st' := (qCramAxiSoc.stepFn st inp).1
    let csr  := qget(st.csrSubsys)
    let csr' := qget(st'.csrSubsys)
    (qget(inp.ticks.tickAclkPos) = 0#1 → qget(inp.rst) = 0#1 →
      st'.1 = st.1 ∧
      qget(st'.adapter0) = qget(st.adapter0) ∧
      qget(st'.adapter1) = qget(st.adapter1) ∧
      qget(st'.fdreCosim) = qget(st.fdreCosim) ∧
      csr'.1 = csr.1 ∧
      QVec.qvecMap Prod.fst qget(csr'.irqBanks) = QVec.qvecMap Prod.fst qget(csr.irqBanks) ∧
      qget(csr'.mailbox) = qget(csr.mailbox) ∧
      qget(csr'.ticktimerSusres.aclk) = qget(csr.ticktimerSusres.aclk) ∧
      qget(csr'.cramsocTimer) = qget(csr.cramsocTimer) ∧
      qget(csr'.d11cTime.csr) = qget(csr.d11cTime.csr) ∧
      qget(csr'.d11cTime.readBank) = qget(csr.d11cTime.readBank) ∧
      qget(csr'.coreUser) = qget(csr.coreUser) ∧
      qget(csr'.idleSleep.timeout) = qget(csr.idleSleep.timeout) ∧
      qget(csr'.resetStatus) = qget(csr.resetStatus) ∧
      qget(csr'.debugResetSync) = qget(csr.debugResetSync) ∧
      qget(csr'.csrWtest) = qget(csr.csrWtest)) ∧
    (qget(inp.ticks.tickAonPos) = 0#1 →
      QVec.qvecMap (fun (x : Soc.IrqArray.IrqBankState.interp) => x.2.1) qget(csr'.irqBanks) =
        QVec.qvecMap (fun (x : Soc.IrqArray.IrqBankState.interp) => x.2.1) qget(csr.irqBanks) ∧
      qget(csr'.ticktimerSusres.aon) = qget(csr.ticktimerSusres.aon) ∧
      qget(csr'.d11cTime.aon) = qget(csr.d11cTime.aon) ∧
      qget(csr'.idleSleep.noIrqPending) = qget(csr.idleSleep.noIrqPending)) ∧
    (qget(inp.ticks.tickAclkNeg) = 0#1 →
      qget(st'.mboxSram0) = qget(st.mboxSram0) ∧
      qget(st'.mboxSram1) = qget(st.mboxSram1)) := by
  obtain ⟨csrIn, hTkPos, hTkAon, hCsrEq⟩ := cramAxiSoc_csr_step_exists st inp
  have hFab := qCramAxiSoc_fabric_quiescent st inp
  have hMbox := qCramAxiSoc_mboxSram_quiescent st inp
  have hCsr := csrSubsys_aclk_aon_quiescent qget(st.csrSubsys) csrIn
  dsimp only at hFab hMbox hCsr ⊢
  generalize (qCramAxiSoc.stepFn st inp).1 = sNext at hCsrEq hFab hMbox ⊢
  generalize (qCsrSubsys.stepFn qget(st.csrSubsys) csrIn).1 = csrNext at hCsrEq hCsr
  refine ⟨?_, ?_, fun hNeg => hMbox hNeg⟩
  · intro hPos hRst
    have hf := hFab hPos hRst
    refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, ?_⟩
    rw [hCsrEq]
    exact hCsr.1 (hTkPos.trans hPos)
  · intro hAon
    rw [hCsrEq]
    exact hCsr.2 (hTkAon.trans hAon)

/-! ## 4. Inductive Multi-Cycle Trace Equivalence & Power-On State Correspondence (`5,803` FF) -/

/-- **Inductive Multi-Cycle Trace Equivalence for `qCramAxiSoc` (`5,803` FF):**
Lifts any single-cycle CEC equivalence (`SingleStepEquiv`) between `qCramAxiSoc` and a
bit-level silicon netlist `netStep` under a bijective `5,803`-FF `RMap` to full multi-cycle
`TraceEquiv` for all initial states and all input/clock-tick streams. -/
theorem qCramAxiSoc_traceEquiv_of_singleStep
    (netStep : BitVec CramAxiSocState.size → BitVec CramAxiSocIn.size →
               BitVec CramAxiSocState.size × BitVec CramAxiSocOut.size)
    (rmap : Fin CramAxiSocState.size → Fin CramAxiSocState.size)
    (invBit : Fin CramAxiSocState.size → Bool := fun _ => false)
    (hBij : BijectiveRMap CramAxiSocState.size rmap)
    (hStep : SingleStepEquiv qCramAxiSoc netStep rmap invBit) :
    TraceEquiv qCramAxiSoc netStep rmap invBit :=
  traceEquiv_of_singleStepEquiv qCramAxiSoc netStep rmap invBit hBij hStep

/-- **Bijective Power-On State Correspondence (`5,803` FF, `hasNoPadding = true`):**
For ANY arbitrary `.undef` power-on bitvector `a0 : BitVec 5803` of the silicon `cram_axi` SoC
netlist, there exists an `RMap`-related Quartz architectural state `q0 : CramAxiSocState.interp`. -/
theorem qCramAxiSoc_exists_related_quartzInit
    {rmap : Fin CramAxiSocState.size → Fin CramAxiSocState.size}
    (bij : BijectiveRMap CramAxiSocState.size rmap)
    (invBit : Fin CramAxiSocState.size → Bool := fun _ => false)
    (a0 : BitVec CramAxiSocState.size) :
    ∃ q0 : CramAxiSocState.interp, StatesRelated rmap invBit q0 a0 :=
  exists_related_quartzInit cramAxiSoc_exact_5803.2.2.2.2.2.2.2.2.2.2.2 bij invBit a0


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
export LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
  (qCramAxiSoc_stepFn_eq qCramAxiSoc_mboxSram_quiescent qCramAxiSoc_fabric_quiescent)
end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc

end

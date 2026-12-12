/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO DMA Ownership Arbitration & Adapter Mux Glue
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue`)

Models the DMA ownership FSM and `picorv32_axi_adapter` input muxing in
`bio_bdma.sv:1076-1138, 1175-1182` under the silicon configuration (`REGISTER_RAM` defined,
`PIPELINE_AXI_WR` undefined), clocked in `aclk` with **synchronous active-low `reset_n`**
(**`3` FF** exact):

- `dma_owner` (`2` FF, sync active-low reset → `2'h0`): currently owning core (`0..3`).
- `dma_active` (`1` FF, sync active-low reset → `1'b0`): whether an external DMA transaction
  is currently in flight.

Arbitration semantics (`bio_bdma.sv:1107-1129`, `REGISTER_RAM` defined):
- On `!reset_n`: `dma_owner <= 0`, `dma_active <= 0`.
- When `dma_active == 0`: fixed priority Core 0 > Core 1 > Core 2 > Core 3 on
  `req[j] = mem_valid[j] && !mem_ready[j] && ext_addr[j]`; if none requests, holds
  `(dma_owner, 0)`.
- When `dma_active == 1`: holds `(dma_owner, 1)` until `dma_ready == 1`, at which point
  `dma_owner <= 0` and `dma_active <= 0`.

Adapter mux outputs (`bio_bdma.sv:1176-1181`, `PIPELINE_AXI_WR` undefined):
- `adapter_mem_valid = mem_valid[dma_owner] && dma_active`
- `adapter_mem_{instr,addr,wdata,wstrb} = mem_{instr,addr,wdata,wstrb}[dma_owner]`.

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Hardware Struct Schemas (`3` FF, `aclk`, sync active-low `reset_n`) -/

-- State of `DmaArbGlue` (`3` FF exact: `dma_owner` 2b + `dma_active` 1b, sync active-low reset).
quartz_struct! DmaArbState where
  dma_owner  : BitVec 2
  dma_active : BitVec 1

-- Input bundle of `DmaArbGlue` (4 cores' memory requests + `ext_addr` + `dma_ready`).
quartz_struct! DmaArbIn where
  reset_n   : BitVec 1
  mem_valid : BitVec 4
  mem_ready : BitVec 4
  ext_addr  : BitVec 4
  mem_instr : BitVec 4
  mem_addr  : QVec (BitVec 32) 4
  mem_wdata : QVec (BitVec 32) 4
  mem_wstrb : QVec (BitVec 4) 4
  dma_ready : BitVec 1

-- Output bundle of `DmaArbGlue` (`dma_owner`/`dma_active` + `prv_axil` adapter inputs).
quartz_struct! DmaArbOut where
  dma_owner         : BitVec 2
  dma_active        : BitVec 1
  adapter_mem_valid : BitVec 1
  adapter_mem_instr : BitVec 1
  adapter_mem_addr  : BitVec 32
  adapter_mem_wdata : BitVec 32
  adapter_mem_wstrb : BitVec 4

/-! ## 2. `aclk` Step Function & `QSeqModule` -/

/-- `aclk` step for `DmaArbGlue` (`3` FF, synchronous active-low `reset_n`). -/
@[expose] def stepDmaArbGlue {var fn}
    (st : QExpr var fn DmaArbState.qtype) (inp : QExpr var fn DmaArbIn.qtype) :
    QEExpr var fn (.pair DmaArbState.qtype DmaArbOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let req0 := inp.mem_valid[0] && !inp.mem_ready[0] && inp.ext_addr[0]
    let req1 := inp.mem_valid[1] && !inp.mem_ready[1] && inp.ext_addr[1]
    let req2 := inp.mem_valid[2] && !inp.mem_ready[2] && inp.ext_addr[2]
    let req3 := inp.mem_valid[3] && !inp.mem_ready[3] && inp.ext_addr[3]
    let anyReq := req0 || req1 || req2 || req3
    let winOwner :=
      if req0 then 0#2
      else if req1 then 1#2
      else if req2 then 2#2
      else if req3 then 3#2
      else st.dma_owner
    let ownerNext :=
      if !inp.reset_n then 0#2
      else if !st.dma_active then winOwner
      else if inp.dma_ready then 0#2
      else st.dma_owner
    let activeNext :=
      if !inp.reset_n then 0#1
      else if !st.dma_active then anyReq
      else if inp.dma_ready then 0#1
      else st.dma_active
    let selValid := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_valid[0]) (quartz| inp.mem_valid[1])
      (quartz| inp.mem_valid[2]) (quartz| inp.mem_valid[3]))
    let selInstr := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_instr[0]) (quartz| inp.mem_instr[1])
      (quartz| inp.mem_instr[2]) (quartz| inp.mem_instr[3]))
    let selAddr := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_addr[0]) (quartz| inp.mem_addr[1])
      (quartz| inp.mem_addr[2]) (quartz| inp.mem_addr[3]))
    let selWdata := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_wdata[0]) (quartz| inp.mem_wdata[1])
      (quartz| inp.mem_wdata[2]) (quartz| inp.mem_wdata[3]))
    let selWstrb := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_wstrb[0]) (quartz| inp.mem_wstrb[1])
      (quartz| inp.mem_wstrb[2]) (quartz| inp.mem_wstrb[3]))
    let st' : DmaArbState := { dma_owner := ownerNext, dma_active := activeNext }
    let out : DmaArbOut := {
      dma_owner         := st.dma_owner,
      dma_active        := st.dma_active,
      adapter_mem_valid := selValid && st.dma_active,
      adapter_mem_instr := selInstr,
      adapter_mem_addr  := selAddr,
      adapter_mem_wdata := selWdata,
      adapter_mem_wstrb := selWstrb
    }
    (st', out))

/-- Tier-3 `QFns` kernel for `DmaArbGlue` (`3` FF). -/
@[expose] def dmaArbStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair DmaArbState.qtype DmaArbIn.qtype)
      (.pair DmaArbState.qtype DmaArbOut.qtype) :=
  (quartz|
    fn step_dma_arb_glue (arg : .pair DmaArbState.qtype DmaArbIn.qtype) :
        .pair DmaArbState.qtype DmaArbOut.qtype :=
      $(stepDmaArbGlue (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `DmaArbGlue` (`3` FF, `aclk`, synchronous active-low `reset_n`). -/
@[expose] def qDmaArbGlue : QSeqModule DmaArbIn.qtype DmaArbState.qtype DmaArbOut.qtype :=
  mkSeq "bio_dma_arb_glue" (dmaArbStepFn _ _)

/-! ## 3. One-Hot Ownership Indicator & State-Size / Well-Formedness (`<= std3`) -/

/-- Whether core `j` currently owns the external DMA path (`dma_active == 1 ∧ dma_owner == j`). -/
@[expose] def ownsDma (st : DmaArbState) (j : BitVec 2) : Bool :=
  st.dma_active == 1#1 && st.dma_owner == j

theorem dmaArbGlue_layout_checks :
    DmaArbState.qtype.size = 3 ∧ DmaArbState.qtype.hasNoPadding = true := by
  decide

theorem qDmaArbGlue_wf : qDmaArbGlue.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-! ## 4. Functional Theorems: Mutual Exclusion, Hold-Until-Ready, & Priority Order (`<= std3`) -/

/-- Exact DMA request predicate for core `j ∈ 0..3` (`REGISTER_RAM` defined, L1108-1117). -/
@[expose] def dmaReqOf (inp : DmaArbIn) (j : Nat) : Bool :=
  inp.mem_valid.getLsbD j && !inp.mem_ready.getLsbD j && inp.ext_addr.getLsbD j

/-- **Mutual exclusion:** at most one core owns the external DMA path in any state. -/
theorem dmaArb_at_most_one_owner (st : DmaArbState) (j1 j2 : BitVec 2)
    (h1 : ownsDma st j1 = true) (h2 : ownsDma st j2 = true) : j1 = j2 := by
  simp only [ownsDma, Bool.and_eq_true, beq_iff_eq] at h1 h2
  exact h1.2.symm.trans h2.2

/-- Synchronous active-low reset clears `dma_active` and `dma_owner` to `0`. -/
theorem dmaArb_reset (st : DmaArbState) (inp : DmaArbIn) (hrst : inp.reset_n = 0#1) :
    let next := DmaArbState.ofQ
      (qDmaArbGlue.stepFn (DmaArbState.toQ st) (DmaArbIn.toQ inp)).1
    next.dma_active = 0#1 ∧ next.dma_owner = 0#2 ∧ ∀ j, ownsDma next j = false := by
  cases st with
  | mk owner active =>
    cases inp with
    | mk reset_n mv mr ea mi ma mw ms dr =>
      dsimp only at hrst; subst hrst
      refine ⟨rfl, rfl, fun j => rfl⟩

/-- **Hold-until-completion:** while `dma_active = 1` and `reset_n = 1`, ownership is held
unchanged while `dma_ready = 0` and released to `(0, 0)` on the cycle `dma_ready = 1`. -/
theorem dmaArb_hold_until_ready (st : DmaArbState) (inp : DmaArbIn)
    (hrst : inp.reset_n = 1#1) (hact : st.dma_active = 1#1) :
    let next := DmaArbState.ofQ
      (qDmaArbGlue.stepFn (DmaArbState.toQ st) (DmaArbIn.toQ inp)).1
    (inp.dma_ready = 0#1 → next.dma_active = 1#1 ∧ next.dma_owner = st.dma_owner) ∧
    (inp.dma_ready = 1#1 → next.dma_active = 0#1 ∧ next.dma_owner = 0#2) := by
  cases st with
  | mk owner active =>
    cases inp with
    | mk reset_n mv mr ea mi ma mw ms dr =>
      dsimp only at hrst hact
      subst hrst; subst hact
      constructor
      · intro hdr; subst hdr; exact ⟨rfl, rfl⟩
      · intro hdr; subst hdr; exact ⟨rfl, rfl⟩

/-- **Fixed-priority arbitration order (`0 > 1 > 2 > 3`):** when idle (`dma_active = 0`) and
`reset_n = 1`, the lowest-numbered requesting core acquires DMA ownership; if no core requests,
`dma_active` remains `0` and `dma_owner` holds. -/
theorem dmaArb_arbitration_order (st : DmaArbState) (inp : DmaArbIn)
    (hrst : inp.reset_n = 1#1) (hidle : st.dma_active = 0#1) :
    let next := DmaArbState.ofQ
      (qDmaArbGlue.stepFn (DmaArbState.toQ st) (DmaArbIn.toQ inp)).1
    next.dma_active =
      BitVec.ofBool (dmaReqOf inp 0 || dmaReqOf inp 1 || dmaReqOf inp 2 || dmaReqOf inp 3) ∧
    next.dma_owner =
      (if dmaReqOf inp 0 then 0#2
       else if dmaReqOf inp 1 then 1#2
       else if dmaReqOf inp 2 then 2#2
       else if dmaReqOf inp 3 then 3#2
       else st.dma_owner) := by
  cases st with
  | mk owner active =>
    cases inp with
    | mk reset_n mv mr ea mi ma mw ms dr =>
      dsimp only at hrst hidle
      subst hrst; subst hidle
      let r0 := mv.extractLsb' 0 1 &&& (BitVec.ofBool (mr.extractLsb' 0 1 == 0#1) &&&
        ea.extractLsb' 0 1)
      let r1 := mv.extractLsb' 1 1 &&& (BitVec.ofBool (mr.extractLsb' 1 1 == 0#1) &&&
        ea.extractLsb' 1 1)
      let r2 := mv.extractLsb' 2 1 &&& (BitVec.ofBool (mr.extractLsb' 2 1 == 0#1) &&&
        ea.extractLsb' 2 1)
      let r3 := mv.extractLsb' 3 1 &&& (BitVec.ofBool (mr.extractLsb' 3 1 == 0#1) &&&
        ea.extractLsb' 3 1)
      let st0 := DmaArbState.mk owner 0#1
      let inp0 := DmaArbIn.mk 1#1 mv mr ea mi ma mw ms dr
      have hactEq :
          (DmaArbState.ofQ (qDmaArbGlue.stepFn (DmaArbState.toQ st0)
            (DmaArbIn.toQ inp0)).1).dma_active = (r0 ||| (r1 ||| (r2 ||| r3))) := rfl
      have hownEq :
          (DmaArbState.ofQ (qDmaArbGlue.stepFn (DmaArbState.toQ st0)
            (DmaArbIn.toQ inp0)).1).dma_owner =
          (if (r0 != 0#1) = true then 0#2
           else if (r1 != 0#1) = true then 1#2
           else if (r2 != 0#1) = true then 2#2
           else if (r3 != 0#1) = true then 3#2
           else owner) := rfl
      dsimp only [st0, inp0] at hactEq hownEq
      refine ⟨?_, ?_⟩
      · rw [hactEq]; dsimp only [dmaReqOf, r0, r1, r2, r3]
        have h : ∀ (a b c : BitVec 4),
            let q (k : Nat) :=
              a.extractLsb' k 1 &&& (BitVec.ofBool (b.extractLsb' k 1 == 0#1) &&& c.extractLsb' k 1)
            (q 0 ||| (q 1 ||| (q 2 ||| q 3))) =
            BitVec.ofBool
              ((a.getLsbD 0 && !b.getLsbD 0 && c.getLsbD 0) ||
               (a.getLsbD 1 && !b.getLsbD 1 && c.getLsbD 1) ||
               (a.getLsbD 2 && !b.getLsbD 2 && c.getLsbD 2) ||
               (a.getLsbD 3 && !b.getLsbD 3 && c.getLsbD 3)) := by decide
        exact h mv mr ea
      · rw [hownEq]; dsimp only [dmaReqOf, r0, r1, r2, r3]
        have h : ∀ (ow : BitVec 2) (a b c : BitVec 4),
            let q (k : Nat) :=
              a.extractLsb' k 1 &&& (BitVec.ofBool (b.extractLsb' k 1 == 0#1) &&& c.extractLsb' k 1)
            (if (q 0 != 0#1) = true then 0#2
             else if (q 1 != 0#1) = true then 1#2
             else if (q 2 != 0#1) = true then 2#2
             else if (q 3 != 0#1) = true then 3#2
             else ow) =
            (if (a.getLsbD 0 && !b.getLsbD 0 && c.getLsbD 0) = true then 0#2
             else if (a.getLsbD 1 && !b.getLsbD 1 && c.getLsbD 1) = true then 1#2
             else if (a.getLsbD 2 && !b.getLsbD 2 && c.getLsbD 2) = true then 2#2
             else if (a.getLsbD 3 && !b.getLsbD 3 && c.getLsbD 3) = true then 3#2
             else ow) := by decide
        exact h owner mv mr ea

/-- **Mutual exclusion on `qDmaArbGlue.stepFn`:** after any `aclk` step from any state and input,
at most one core owns the external DMA path (`ownsDma next j1 ∧ ownsDma next j2 → j1 = j2`). -/
theorem dmaArb_step_at_most_one_owner (st : DmaArbState) (inp : DmaArbIn) (j1 j2 : BitVec 2) :
    let next := DmaArbState.ofQ
      (qDmaArbGlue.stepFn (DmaArbState.toQ st) (DmaArbIn.toQ inp)).1
    ownsDma next j1 = true → ownsDma next j2 = true → j1 = j2 :=
  fun h1 h2 => dmaArb_at_most_one_owner _ j1 j2 h1 h2

/-- **Adapter path muxing (all 5 signals):** when idle (`dma_active = 0`), `adapter_mem_valid = 0`;
when core `j` owns DMA (`ownsDma st j = true`), `prv_axil` receives core `j`'s `mem_valid`,
`mem_instr`, `mem_addr`, `mem_wdata`, and `mem_wstrb`. -/
theorem dmaArb_adapter_mux (st : DmaArbState) (inp : DmaArbIn) :
    let out := DmaArbOut.ofQ
      (qDmaArbGlue.stepFn (DmaArbState.toQ st) (DmaArbIn.toQ inp)).2
    (st.dma_active = 0#1 → out.adapter_mem_valid = 0#1) ∧
    (∀ (a0 a1 a2 a3 w0 w1 w2 w3 : BitVec 32) (s0 s1 s2 s3 : BitVec 4),
      inp.mem_addr = .cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))) →
      inp.mem_wdata = .cons w0 (.cons w1 (.cons w2 (.cons w3 .nil))) →
      inp.mem_wstrb = .cons s0 (.cons s1 (.cons s2 (.cons s3 .nil))) →
      (ownsDma st 0#2 = true →
        out.adapter_mem_valid = BitVec.ofBool (inp.mem_valid.getLsbD 0) ∧
        out.adapter_mem_instr = BitVec.ofBool (inp.mem_instr.getLsbD 0) ∧
        out.adapter_mem_addr = a0 ∧ out.adapter_mem_wdata = w0 ∧ out.adapter_mem_wstrb = s0) ∧
      (ownsDma st 1#2 = true →
        out.adapter_mem_valid = BitVec.ofBool (inp.mem_valid.getLsbD 1) ∧
        out.adapter_mem_instr = BitVec.ofBool (inp.mem_instr.getLsbD 1) ∧
        out.adapter_mem_addr = a1 ∧ out.adapter_mem_wdata = w1 ∧ out.adapter_mem_wstrb = s1) ∧
      (ownsDma st 2#2 = true →
        out.adapter_mem_valid = BitVec.ofBool (inp.mem_valid.getLsbD 2) ∧
        out.adapter_mem_instr = BitVec.ofBool (inp.mem_instr.getLsbD 2) ∧
        out.adapter_mem_addr = a2 ∧ out.adapter_mem_wdata = w2 ∧ out.adapter_mem_wstrb = s2) ∧
      (ownsDma st 3#2 = true →
        out.adapter_mem_valid = BitVec.ofBool (inp.mem_valid.getLsbD 3) ∧
        out.adapter_mem_instr = BitVec.ofBool (inp.mem_instr.getLsbD 3) ∧
        out.adapter_mem_addr = a3 ∧ out.adapter_mem_wdata = w3 ∧ out.adapter_mem_wstrb = s3)) := by
  cases st with
  | mk owner active =>
    cases inp with
    | mk reset_n mv mr ea mi ma mw ms dr =>
      constructor
      · intro h0; dsimp only at h0; subst h0
        exact BitVec.and_zero
      · intro a0 a1 a2 a3 w0 w1 w2 w3 s0 s1 s2 s3 hma hmw hms
        dsimp only at hma hmw hms; subst hma; subst hmw; subst hms
        let st0 := DmaArbState.mk owner active
        let inp0 := DmaArbIn.mk reset_n mv mr ea mi
          (.cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))))
          (.cons w0 (.cons w1 (.cons w2 (.cons w3 .nil))))
          (.cons s0 (.cons s1 (.cons s2 (.cons s3 .nil)))) dr
        let mux4 {w : Nat} (v0 v1 v2 v3 : BitVec w) : BitVec w :=
          if (owner.extractLsb' 1 1 != 0#1) = true then
            (if (owner.extractLsb' 0 1 != 0#1) = true then v3 else v2)
          else (if (owner.extractLsb' 0 1 != 0#1) = true then v1 else v0)
        have hval :
            (DmaArbOut.ofQ (qDmaArbGlue.stepFn (DmaArbState.toQ st0)
              (DmaArbIn.toQ inp0)).2).adapter_mem_valid =
            (mux4 (mv.extractLsb' 0 1) (mv.extractLsb' 1 1)
              (mv.extractLsb' 2 1) (mv.extractLsb' 3 1) &&& active) := rfl
        have hins :
            (DmaArbOut.ofQ (qDmaArbGlue.stepFn (DmaArbState.toQ st0)
              (DmaArbIn.toQ inp0)).2).adapter_mem_instr =
            mux4 (mi.extractLsb' 0 1) (mi.extractLsb' 1 1)
              (mi.extractLsb' 2 1) (mi.extractLsb' 3 1) := rfl
        have haddr :
            (DmaArbOut.ofQ (qDmaArbGlue.stepFn (DmaArbState.toQ st0)
              (DmaArbIn.toQ inp0)).2).adapter_mem_addr = mux4 a0 a1 a2 a3 := rfl
        have hwdat :
            (DmaArbOut.ofQ (qDmaArbGlue.stepFn (DmaArbState.toQ st0)
              (DmaArbIn.toQ inp0)).2).adapter_mem_wdata = mux4 w0 w1 w2 w3 := rfl
        have hwstb :
            (DmaArbOut.ofQ (qDmaArbGlue.stepFn (DmaArbState.toQ st0)
              (DmaArbIn.toQ inp0)).2).adapter_mem_wstrb = mux4 s0 s1 s2 s3 := rfl
        have hex (x : BitVec 4) (k : Nat) :
            (x.extractLsb' k 1 &&& 1#1) = BitVec.ofBool (x.getLsbD k) ∧
            x.extractLsb' k 1 = BitVec.ofBool (x.getLsbD k) := by
          have h1 : x.extractLsb' k 1 = BitVec.ofBool (x.getLsbD k) := by
            apply BitVec.eq_of_getLsbD_eq; intro j hj
            have hj0 : j = 0 := by omega
            subst hj0; simp
          rw [h1]
          exact ⟨by cases x.getLsbD k <;> decide, rfl⟩
        dsimp only [st0, inp0] at hval hins haddr hwdat hwstb
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; simp only [ownsDma, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨h1, h2⟩; subst h1; subst h2
          dsimp only; rw [hval, hins, haddr, hwdat, hwstb]
          dsimp only [mux4]
          have b1 : ((0#2).extractLsb' 1 1 != 0#1) = false := by decide
          have b0 : ((0#2).extractLsb' 0 1 != 0#1) = false := by decide
          simp only [b1, b0, Bool.false_eq_true, ↓reduceIte, and_true]
          exact ⟨(hex mv 0).1, (hex mi 0).2⟩
        · intro h; simp only [ownsDma, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨h1, h2⟩; subst h1; subst h2
          dsimp only; rw [hval, hins, haddr, hwdat, hwstb]
          dsimp only [mux4]
          have b1 : ((1#2).extractLsb' 1 1 != 0#1) = false := by decide
          have b0 : ((1#2).extractLsb' 0 1 != 0#1) = true := by decide
          simp only [b1, b0, Bool.false_eq_true, ↓reduceIte, and_true]
          exact ⟨(hex mv 1).1, (hex mi 1).2⟩
        · intro h; simp only [ownsDma, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨h1, h2⟩; subst h1; subst h2
          dsimp only; rw [hval, hins, haddr, hwdat, hwstb]
          dsimp only [mux4]
          have b1 : ((2#2).extractLsb' 1 1 != 0#1) = true := by decide
          have b0 : ((2#2).extractLsb' 0 1 != 0#1) = false := by decide
          simp only [b1, b0, Bool.false_eq_true, ↓reduceIte, and_true]
          exact ⟨(hex mv 2).1, (hex mi 2).2⟩
        · intro h; simp only [ownsDma, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨h1, h2⟩; subst h1; subst h2
          dsimp only; rw [hval, hins, haddr, hwdat, hwstb]
          dsimp only [mux4]
          have b1 : ((3#2).extractLsb' 1 1 != 0#1) = true := by decide
          have b0 : ((3#2).extractLsb' 0 1 != 0#1) = true := by decide
          simp only [b1, b0, ↓reduceIte, and_true]
          exact ⟨(hex mv 3).1, (hex mi 3).2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue

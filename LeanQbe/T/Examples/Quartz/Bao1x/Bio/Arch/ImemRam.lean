/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Baochip-1x BIO Instruction Memory Wrapper (`Ram_1rw_s` + `rbspmux`) & `bioram1kx32` Model
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam`)

Cycle-exact, register-exact Quartz architectural specification of the instruction-memory wrapper
`Ram_1rw_s` + `rbspmux` (`baochip-1x` @ `86d5293`, `rtl/modules/bio_bdma/rtl/ram_1rw_s.sv`,
CERN-OHL-W-2.0) instantiated four times as `mach_0__imem .. mach_3__imem` in `bio_bdma`
(silicon parameters: `ramname = "RAM_SP_1024_32"`, `wordCount = 1024`, `wordWidth = 32`,
`AddressWidth = 10`, `DataWidth = 32`, `wrMaskWidth = 4`, `wrMaskEnable = 1`, `FPGA` undefined),
together with the external `bioram1kx32` synchronous-memory interface and behavioural reference
model derived from `rtl/modules/bio_bdma/lib/bioram1kx32.v`.

## Active Logic with BIST / ATPG Inactive (`cmbist = 0`, `cmatpg = 0`)
When `cmbist = 0` and `cmatpg = 0` (with `rbif_*` BIST pins tied off; `rbs_ramtrm` is exposed as
an input field so the composer may either tie it to `0#16` or wire the top-level trim pins):
- Byte-mask expansion: `wenb[i] = wr_mask_n[i / 8]` for `i ∈ 0..31` (active-low per-bit write
  enable mask).
- `rbspmux` forwards `(rb_cen = ce_n, rb_gwen = wr_n, rb_wen = wenb, rb_a = addr, rb_d = d)`
  transparently to the hard macro `bioram1kx32`, and returns `q = rb_q`.
- The clock gate `ICG(.CK(clk), .EN(~ce_n), .SE(0), .CKG(clk_gate))` passes `clk` when
  `ce_n = 0`.
- The 32 ATPG observability flops `rbmux.undft_q[31:0]` update on `negedge clk_gate`
  (`tick_clk_neg && !ce_n`) to `zext(32, ce_n) ^ zext(32, wr_n) ^ wenb ^ zext(32, addr) ^ d ^
  zext(32, rbs_ramtrm)`. With `cmatpg = 0`, `undft_q` does not affect any functional output.

## Clocking & Reset
- Wrapper flops (`rbmux.undft_q[31:0]`): **falling edge** (`negedge`) of gated `aclk`
  (`tick_clk_neg && !ce_n`), **no reset**.
- External `bioram1kx32` reference model (`bioram1kx32.v`): **rising edge** (`posedge`) of
  `rb_clk` (`aclk` when `!cen`), **no reset**, **1-cycle registered-output latency**,
  **Read-First** semantics on write cycles:
  - When `cen = 0`: `q' = mem[a]`, and simultaneously for each bit `i ∈ 0..31`, if
    `gwen = 0 ∧ wen[i] = 0` then `mem'[a][i] = d[i]`, else `mem'[a][i] = mem[a][i]`.
  - When `cen = 1`: `q' = q` and `mem' = mem` (hold).

## State Reconciliation (`32` FF bits per instance)
| RTL register | Submodule | Width | Netlist FFs | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `undft_q` | `rbmux` (`rbspmux`) | 32 | 32 | negedge-clocked ATPG observability flops |
| **Total** | | **32** | **32** | Exact 1:1 match with `mach_0..3__imem` |
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv1_ofBool_eq0)

/-! ## 1. RTL Wrapper & External `bioram1kx32` Port / State Schemas (`quartz_struct!`) -/

public section

-- External synchronous-memory command pins driven by `Ram_1rw_s` to hard macro `bioram1kx32`
-- (active-low `cen`, `gwen`, `wen`; word address `a`; write data `d`).
quartz_struct! Bioram1kx32Cmd where
  cen  : BitVec 1
  gwen : BitVec 1
  wen  : BitVec 32
  a    : BitVec 10
  d    : BitVec 32

-- External synchronous-memory read response returned by `bioram1kx32` (`rb_q`).
quartz_struct! Bioram1kx32Resp where
  q : BitVec 32

-- `Ram_1rw_s` wrapper input bundle (BIST/ATPG inactive: `cmbist = 0`, `cmatpg = 0`).
-- Mirrors RTL ports `(addr, d, wr_n, ce_n, wr_mask_n)` plus `tick_clk_neg` (falling-edge clock tick
-- for `rbmux.undft_q`), `rbs_ramtrm` (tie to `0#16` when `rbif_*` tied off), and external RAM read
-- return `rb_q`.
quartz_struct! ImemRamIn where
  tick_clk_neg : BitVec 1
  addr         : BitVec 10
  d            : BitVec 32
  wr_n         : BitVec 1
  ce_n         : BitVec 1
  wr_mask_n    : BitVec 4
  rbs_ramtrm   : BitVec 16
  rb_q         : BitVec 32

-- `Ram_1rw_s` wrapper fabricated flip-flop state (`32` FF bits, all in `rbmux.undft_q`).
quartz_struct! ImemRamState where
  undft_q : BitVec 32

-- `Ram_1rw_s` wrapper output bundle: functional read data `q` and external macro command `mem`.
quartz_struct! ImemRamOut where
  q   : BitVec 32
  mem : Bioram1kx32Cmd

/-! ## 2. Quartz Transition Function & Module (`qImemRam`) -/

/-- Single-step combinational output and negedge observability update of `Ram_1rw_s` + `rbspmux`
with `cmbist = 0`, `cmatpg = 0`. -/
@[expose] def stepImemRam {var fn}
    (st : QExpr var fn ImemRamState.qtype) (inp : QExpr var fn ImemRamIn.qtype) :
    QEExpr var fn (.pair ImemRamState.qtype ImemRamOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let wenb := $qByteExpand4(inp.wr_mask_n)
    let flopEn := inp.tick_clk_neg && !inp.ce_n
    let obsCone :=
      zext(32, inp.ce_n) ^^^ zext(32, inp.wr_n) ^^^ wenb ^^^
        zext(32, inp.addr) ^^^ inp.d ^^^ zext(32, inp.rbs_ramtrm)
    let st_next : ImemRamState := {
      undft_q := if flopEn then obsCone else st.undft_q
    }
    let cmd : Bioram1kx32Cmd := {
      cen  := inp.ce_n,
      gwen := inp.wr_n,
      wen  := wenb,
      a    := inp.addr,
      d    := inp.d
    }
    let out : ImemRamOut := {
      q   := inp.rb_q,
      mem := cmd
    }
    (st_next, out))

/-- Sequential Quartz module for `Ram_1rw_s` + `rbspmux` (`32` FF bits). -/
@[expose] def qImemRam : QSeqModule ImemRamIn.qtype ImemRamState.qtype ImemRamOut.qtype :=
  mkSeq "Ram_1rw_s" (quartz|
    fn step_imem_ram (arg : .pair ImemRamState.qtype ImemRamIn.qtype) :
        .pair ImemRamState.qtype ImemRamOut.qtype :=
      $(stepImemRam (quartz| arg.1) (quartz| arg.2)))

/-! ## 3. Reference Behavioural `bioram1kx32` Synchronous Memory Model -/

/-- Plain-Lean behavioural state of the `1024 × 32` single-port synchronous macro `bioram1kx32`:
word array `mem` (`2^10 = 1024` words of 32 bits) and 1-cycle registered read output `q`. -/
structure Bioram1kx32State where
  mem : BitVec 10 → BitVec 32
  q   : BitVec 32

/-- Single rising-edge transition of `bioram1kx32` matching `bio_bdma/lib/bioram1kx32.v`:
- When `cmd.cen = 0#1`: `q` registers the pre-edge word `s.mem cmd.a` (Read-First), and each bit
  `i` with `cmd.gwen = 0#1` and `cmd.wen[i] = 0` is updated to `cmd.d[i]`.
- When `cmd.cen = 1#1`: both `mem` and `q` hold. -/
@[expose] def bioram1kx32Step (s : Bioram1kx32State) (cmd : Bioram1kx32Cmd) :
    Bioram1kx32State × Bioram1kx32Resp :=
  if cmd.cen = 0#1 then
    let writeMask : BitVec 32 := if cmd.gwen = 0#1 then ~~~cmd.wen else 0#32
    let mem' : BitVec 10 → BitVec 32 := fun idx =>
      if idx = cmd.a then
        (cmd.d &&& writeMask) ||| (s.mem idx &&& ~~~writeMask)
      else
        s.mem idx
    ({ mem := mem', q := s.mem cmd.a }, { q := s.q })
  else
    (s, { q := s.q })

/-! ## 4. Layout, State Size, and Well-Formedness Proofs -/

theorem imemRamState_size : ImemRamState.qtype.size = 32 := rfl

theorem imemRamState_hasNoPadding : ImemRamState.qtype.hasNoPadding = true := rfl

theorem imemRam_layout_checks :
    Bioram1kx32Cmd.qtype.size = 76 ∧ Bioram1kx32Cmd.qtype.hasNoPadding = true ∧
    Bioram1kx32Resp.qtype.size = 32 ∧ Bioram1kx32Resp.qtype.hasNoPadding = true ∧
    ImemRamIn.qtype.size = 97 ∧ ImemRamIn.qtype.hasNoPadding = true ∧
    ImemRamOut.qtype.size = 108 ∧ ImemRamOut.qtype.hasNoPadding = true ∧
    ImemRamState.qtype.size = 32 ∧ ImemRamState.qtype.hasNoPadding = true := by
  decide

theorem qImemRam_wf : qImemRam.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-! ## 5. Wrapper Transparency, Closed-Loop Composition & Simple Memory Equivalence -/

/-- Expand a 4-bit active-low byte write mask into a 32-bit active-low bit mask
(`wenb[i] = wr_mask_n[i / 8]`), matching `Ram_1rw_s` and `qByteExpand4`. -/
@[expose] def expandByteMask4 (m : BitVec 4) : BitVec 32 :=
  let b (i : Nat) : BitVec 8 := if m.getLsbD i then 0xff#8 else 0x00#8
  ((b 3 ++ b 2) ++ b 1) ++ b 0

/-- Plain-Lean step specification equivalent to `qImemRam.stepFn`. -/
@[expose] def imemRamStepSpec (st : ImemRamState) (inp : ImemRamIn) :
    ImemRamState × ImemRamOut :=
  let wenb := expandByteMask4 inp.wr_mask_n
  let flopEn := inp.tick_clk_neg &&& ~~~inp.ce_n
  let obsCone :=
    inp.ce_n.setWidth 32 ^^^ inp.wr_n.setWidth 32 ^^^ wenb ^^^
      inp.addr.setWidth 32 ^^^ inp.d ^^^ inp.rbs_ramtrm.setWidth 32
  let st' : ImemRamState := {
    undft_q := if flopEn != 0#1 then obsCone else st.undft_q
  }
  let out : ImemRamOut := {
    q   := inp.rb_q,
    mem := { cen := inp.ce_n, gwen := inp.wr_n, wen := wenb, a := inp.addr, d := inp.d }
  }
  (st', out)

private theorem qByteExpand4_val_eq (m : BitVec 4) :
    QBinop.app.interp
      (QBinop.app.interp
        (QBinop.app.interp
          (if BitVec.extractLsb' 0 1 m != 0#1 then 255#8 else 0#8)
          (if BitVec.extractLsb' 1 1 m != 0#1 then 255#8 else 0#8))
        (if BitVec.extractLsb' 2 1 m != 0#1 then 255#8 else 0#8))
      (if BitVec.extractLsb' 3 1 m != 0#1 then 255#8 else 0#8) =
    expandByteMask4 m := by
  revert m; decide

/-- Exact denotational bridge between `qImemRam.stepFn` and `imemRamStepSpec`. -/
theorem qImemRam_stepFn_eq (st : ImemRamState) (inp : ImemRamIn) :
    let res := qImemRam.stepFn st.toQ inp.toQ
    (ImemRamState.ofQ res.1, ImemRamOut.ofQ res.2) = imemRamStepSpec st inp := by
  rcases st with ⟨uq⟩
  rcases inp with ⟨tkn, addr, d, wrn, cen, wmn, trm, rbq⟩
  let wenb := QBinop.app.interp
    (QBinop.app.interp
      (QBinop.app.interp
        (if BitVec.extractLsb' 0 1 wmn != 0#1 then 255#8 else 0#8)
        (if BitVec.extractLsb' 1 1 wmn != 0#1 then 255#8 else 0#8))
      (if BitVec.extractLsb' 2 1 wmn != 0#1 then 255#8 else 0#8))
    (if BitVec.extractLsb' 3 1 wmn != 0#1 then 255#8 else 0#8)
  have h1 :
      (ImemRamState.ofQ (qImemRam.stepFn
          ({ undft_q := uq } : ImemRamState).toQ
          ({ tick_clk_neg := tkn, addr := addr, d := d, wr_n := wrn, ce_n := cen,
             wr_mask_n := wmn, rbs_ramtrm := trm, rb_q := rbq } : ImemRamIn).toQ).1,
       ImemRamOut.ofQ (qImemRam.stepFn
          ({ undft_q := uq } : ImemRamState).toQ
          ({ tick_clk_neg := tkn, addr := addr, d := d, wr_n := wrn, ce_n := cen,
             wr_mask_n := wmn, rbs_ramtrm := trm, rb_q := rbq } : ImemRamIn).toQ).2) =
      ({ undft_q := if (tkn &&& BitVec.ofBool (cen == 0#1)) != 0#1 then
            cen.setWidth 32 ^^^ wrn.setWidth 32 ^^^ wenb ^^^ addr.setWidth 32 ^^^ d ^^^
              trm.setWidth 32
          else uq },
       { q := rbq, mem := { cen := cen, gwen := wrn, wen := wenb, a := addr, d := d } }) := rfl
  dsimp only [imemRamStepSpec]
  rw [h1]
  dsimp only [wenb]
  rw [qByteExpand4_val_eq, bv1_ofBool_eq0]

/-- Wrapper transparency: with BIST/ATPG inactive, `qImemRam` forwards `rb_q` to `q` and
`(ce_n, wr_n, expandByteMask4 wr_mask_n, addr, d)` to `bioram1kx32`. -/
theorem qImemRam_transparent (st : ImemRamState) (inp : ImemRamIn) :
    let out := ImemRamOut.ofQ (qImemRam.stepFn st.toQ inp.toQ).2
    out.q = inp.rb_q ∧
    out.mem.cen = inp.ce_n ∧
    out.mem.gwen = inp.wr_n ∧
    out.mem.wen = expandByteMask4 inp.wr_mask_n ∧
    out.mem.a = inp.addr ∧
    out.mem.d = inp.d := by
  have h := congrArg Prod.snd (qImemRam_stepFn_eq st inp)
  dsimp only at h
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete ATPG observability irrelevance: all 32 `rbmux.undft_q` wrapper flops have zero
effect on `qImemRam`'s outputs when `cmatpg = 0`. -/
theorem qImemRam_obs_irrelevant (st₁ st₂ : ImemRamState) (inp : ImemRamIn) :
    (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2 := by
  have h1 := congrArg Prod.snd (qImemRam_stepFn_eq st₁ inp)
  have h2 := congrArg Prod.snd (qImemRam_stepFn_eq st₂ inp)
  dsimp only [imemRamStepSpec] at h1 h2
  have hof : ImemRamOut.ofQ (qImemRam.stepFn st₁.toQ inp.toQ).2 =
      ImemRamOut.ofQ (qImemRam.stepFn st₂.toQ inp.toQ).2 := h1.trans h2.symm
  have hto := congrArg ImemRamOut.toQ hof
  rw [ImemRamOut.toQ_ofQ, ImemRamOut.toQ_ofQ] at hto
  exact hto

/-- Functional single-port access request presented to `Ram_1rw_s` (BIST/ATPG inactive). -/
structure ImemAccess where
  addr      : BitVec 10
  d         : BitVec 32
  wr_n      : BitVec 1
  ce_n      : BitVec 1
  wr_mask_n : BitVec 4

/-- Closed-loop state combining the `qImemRam` Quartz wrapper (`32` FF) and the external
`bioram1kx32` reference memory model. -/
structure ImemClosedState where
  wrap : ImemRamState
  ram  : Bioram1kx32State

/-- Single cycle of the closed loop `qImemRam ⊗ bioram1kx32`: feeds `cs.ram.q` into `rb_q` of
`qImemRam.stepFn` and passes the wrapper's `out.mem` command into `bioram1kx32Step`. -/
@[expose] def imemClosedStep (tickNeg : BitVec 1) (ramtrm : BitVec 16)
    (cs : ImemClosedState) (acc : ImemAccess) : ImemClosedState × BitVec 32 :=
  let inp : ImemRamIn := {
    tick_clk_neg := tickNeg,
    addr         := acc.addr,
    d            := acc.d,
    wr_n         := acc.wr_n,
    ce_n         := acc.ce_n,
    wr_mask_n    := acc.wr_mask_n,
    rbs_ramtrm   := ramtrm,
    rb_q         := cs.ram.q
  }
  let res := qImemRam.stepFn cs.wrap.toQ inp.toQ
  let wrap' := ImemRamState.ofQ res.1
  let out := ImemRamOut.ofQ res.2
  let (ram', _resp) := bioram1kx32Step cs.ram out.mem
  ({ wrap := wrap', ram := ram' }, out.q)

/-- Simple synchronous byte-masked `1024 × 32` memory specification (no `rbspmux`, no `undft_q`,
no BIST/trim pins, 1-cycle registered Read-First latency). -/
structure SimpleImemState where
  mem : BitVec 10 → BitVec 32
  q   : BitVec 32

/-- Single cycle of `SimpleImemState`. -/
@[expose] def simpleImemStep (s : SimpleImemState) (acc : ImemAccess) :
    SimpleImemState × BitVec 32 :=
  if acc.ce_n = 0#1 then
    let writeMask : BitVec 32 :=
      if acc.wr_n = 0#1 then ~~~(expandByteMask4 acc.wr_mask_n) else 0#32
    let mem' : BitVec 10 → BitVec 32 := fun idx =>
      if idx = acc.addr then
        (acc.d &&& writeMask) ||| (s.mem idx &&& ~~~writeMask)
      else
        s.mem idx
    ({ mem := mem', q := s.mem acc.addr }, s.q)
  else
    (s, s.q)

/-- Project closed-loop state to `SimpleImemState`, erasing the 32 unobservable `undft_q` flops. -/
@[expose] def ImemClosedState.toSimple (cs : ImemClosedState) : SimpleImemState :=
  { mem := cs.ram.mem, q := cs.ram.q }

/-- Multi-cycle state evolution of the closed loop `qImemRam ⊗ bioram1kx32`. -/
@[expose] def imemClosedStateAt (tickNegs : Nat → BitVec 1) (ramtrms : Nat → BitVec 16)
    (accs : Nat → ImemAccess) (cs0 : ImemClosedState) : Nat → ImemClosedState
  | 0 => cs0
  | k + 1 =>
    (imemClosedStep (tickNegs k) (ramtrms k)
      (imemClosedStateAt tickNegs ramtrms accs cs0 k) (accs k)).1

/-- Output `q` on cycle `k` of the closed loop `qImemRam ⊗ bioram1kx32`. -/
@[expose] def imemClosedOutAt (tickNegs : Nat → BitVec 1) (ramtrms : Nat → BitVec 16)
    (accs : Nat → ImemAccess) (cs0 : ImemClosedState) (k : Nat) : BitVec 32 :=
  (imemClosedStep (tickNegs k) (ramtrms k)
    (imemClosedStateAt tickNegs ramtrms accs cs0 k) (accs k)).2

/-- Multi-cycle state evolution of `SimpleImemState`. -/
@[expose] def simpleImemStateAt (accs : Nat → ImemAccess) (s0 : SimpleImemState) :
    Nat → SimpleImemState
  | 0 => s0
  | k + 1 => (simpleImemStep (simpleImemStateAt accs s0 k) (accs k)).1

/-- Output `q` on cycle `k` of `SimpleImemState`. -/
@[expose] def simpleImemOutAt (accs : Nat → ImemAccess) (s0 : SimpleImemState) (k : Nat) :
    BitVec 32 :=
  (simpleImemStep (simpleImemStateAt accs s0 k) (accs k)).2

/-- **Single-step closed-loop equivalence:** erasing `undft_q` is an exact simulation between
`qImemRam ⊗ bioram1kx32` and `simpleImemStep` for arbitrary `tickNeg`, `ramtrm`, `wrap`, `ram`,
and `acc`. -/
theorem imemClosedStep_equiv_simple (tickNeg : BitVec 1) (ramtrm : BitVec 16)
    (cs : ImemClosedState) (acc : ImemAccess) :
    (imemClosedStep tickNeg ramtrm cs acc).1.toSimple =
      (simpleImemStep cs.toSimple acc).1 ∧
    (imemClosedStep tickNeg ramtrm cs acc).2 =
      (simpleImemStep cs.toSimple acc).2 := by
  dsimp only [imemClosedStep, ImemClosedState.toSimple, simpleImemStep, bioram1kx32Step]
  have htr := qImemRam_transparent cs.wrap
    { tick_clk_neg := tickNeg, addr := acc.addr, d := acc.d, wr_n := acc.wr_n,
      ce_n := acc.ce_n, wr_mask_n := acc.wr_mask_n, rbs_ramtrm := ramtrm, rb_q := cs.ram.q }
  rcases htr with ⟨hq, hcen, hgwen, hwen, ha, hd⟩
  dsimp only at hq hcen hgwen hwen ha hd
  rw [hq, hcen, hgwen, hwen, ha, hd]
  by_cases hc : acc.ce_n = 0#1 <;> simp [hc]

/-- **Multi-cycle closed-loop equivalence:** for every `k : Nat`, arbitrary negedge ticks,
trim pins, and initial `undft_q`, `qImemRam ⊗ bioram1kx32` matches `SimpleImemState` on both
memory/output state and cycle-`k` read output `q`. -/
theorem imemClosedRun_equiv_simple (tickNegs : Nat → BitVec 1) (ramtrms : Nat → BitVec 16)
    (accs : Nat → ImemAccess) (cs0 : ImemClosedState) (k : Nat) :
    (imemClosedStateAt tickNegs ramtrms accs cs0 k).toSimple =
      simpleImemStateAt accs cs0.toSimple k ∧
    imemClosedOutAt tickNegs ramtrms accs cs0 k = simpleImemOutAt accs cs0.toSimple k := by
  have hst : ∀ n,
      (imemClosedStateAt tickNegs ramtrms accs cs0 n).toSimple =
        simpleImemStateAt accs cs0.toSimple n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [imemClosedStateAt, simpleImemStateAt]
      have hstep := imemClosedStep_equiv_simple (tickNegs n) (ramtrms n)
        (imemClosedStateAt tickNegs ramtrms accs cs0 n) (accs n)
      rw [hstep.1, ih]
  refine ⟨hst k, ?_⟩
  simp only [imemClosedOutAt, simpleImemOutAt]
  have hstep := imemClosedStep_equiv_simple (tickNegs k) (ramtrms k)
    (imemClosedStateAt tickNegs ramtrms accs cs0 k) (accs k)
  rw [hstep.2, hst k]

theorem expandByteMask4_zero : expandByteMask4 0#4 = 0#32 := by decide

/-- **Read-after-write (masked) through `qImemRam ⊗ bioram1kx32` with 1-cycle registered-output
latency:**
- Cycle 0: write `wdata` with active-low byte mask `wmask_n` at address `a`.
- Cycle 1: read at address `a` (`ce_n = 0, wr_n = 1`); cycle 1's combinational output `q` is
  the pre-write word `cs0.ram.mem a` (Read-First registered output of cycle 0).
- Cycle 2: output `q` equals the newly written byte-masked word at `a`, while all other
  addresses `a' ≠ a` retain their original values. -/
theorem imemClosed_read_after_write_masked
    (tk0 tk1 tk2 : BitVec 1) (trm0 trm1 trm2 : BitVec 16)
    (cs0 : ImemClosedState) (a : BitVec 10) (wdata : BitVec 32) (wmask_n : BitVec 4)
    (acc2 : ImemAccess) :
    let wrAcc : ImemAccess :=
      { addr := a, d := wdata, wr_n := 0#1, ce_n := 0#1, wr_mask_n := wmask_n }
    let rdAcc : ImemAccess :=
      { addr := a, d := 0#32, wr_n := 1#1, ce_n := 0#1, wr_mask_n := 0xf#4 }
    let step0 := imemClosedStep tk0 trm0 cs0 wrAcc
    let step1 := imemClosedStep tk1 trm1 step0.1 rdAcc
    let step2 := imemClosedStep tk2 trm2 step1.1 acc2
    let mask := ~~~(expandByteMask4 wmask_n)
    let expected := (wdata &&& mask) ||| (cs0.ram.mem a &&& ~~~mask)
    step1.2 = cs0.ram.mem a ∧
    step2.2 = expected ∧
    (∀ a', a' ≠ a → step1.1.ram.mem a' = cs0.ram.mem a') := by
  let wrAcc : ImemAccess :=
    { addr := a, d := wdata, wr_n := 0#1, ce_n := 0#1, wr_mask_n := wmask_n }
  let rdAcc : ImemAccess :=
    { addr := a, d := 0#32, wr_n := 1#1, ce_n := 0#1, wr_mask_n := 0xf#4 }
  have h0 := imemClosedStep_equiv_simple tk0 trm0 cs0 wrAcc
  have h1 := imemClosedStep_equiv_simple tk1 trm1 (imemClosedStep tk0 trm0 cs0 wrAcc).1 rdAcc
  have h2 := imemClosedStep_equiv_simple tk2 trm2
    (imemClosedStep tk1 trm1 (imemClosedStep tk0 trm0 cs0 wrAcc).1 rdAcc).1 acc2
  have h1s :
      (imemClosedStep tk0 trm0 cs0 wrAcc).1.ram.mem = (fun idx =>
        if idx = a then
          (wdata &&& ~~~expandByteMask4 wmask_n) |||
            (cs0.ram.mem idx &&& ~~~(~~~expandByteMask4 wmask_n))
        else cs0.ram.mem idx) ∧
      (imemClosedStep tk0 trm0 cs0 wrAcc).1.ram.q = cs0.ram.mem a := by
    have h0' := h0.1
    dsimp only [ImemClosedState.toSimple, simpleImemStep, wrAcc] at h0'
    simp only [↓reduceIte, SimpleImemState.mk.injEq] at h0'
    exact h0'
  have h2s :
      (imemClosedStep tk1 trm1 (imemClosedStep tk0 trm0 cs0 wrAcc).1 rdAcc).1.ram.mem =
        (fun idx =>
          if idx = a then
            (0#32 &&& 0#32) ||| ((imemClosedStep tk0 trm0 cs0 wrAcc).1.ram.mem idx &&& ~~~0#32)
          else (imemClosedStep tk0 trm0 cs0 wrAcc).1.ram.mem idx) ∧
      (imemClosedStep tk1 trm1 (imemClosedStep tk0 trm0 cs0 wrAcc).1 rdAcc).1.ram.q =
        (imemClosedStep tk0 trm0 cs0 wrAcc).1.ram.mem a := by
    have h1' := h1.1
    dsimp only [ImemClosedState.toSimple, simpleImemStep, rdAcc] at h1'
    simp only [↓reduceIte, BitVec.reduceEq, SimpleImemState.mk.injEq] at h1'
    exact h1'
  have hq1 :
      (imemClosedStep tk1 trm1 (imemClosedStep tk0 trm0 cs0 wrAcc).1 rdAcc).2 =
        cs0.ram.mem a := by
    have h1q := h1.2
    dsimp only [ImemClosedState.toSimple, simpleImemStep, rdAcc] at h1q
    simp only [↓reduceIte] at h1q
    rw [h1q, h1s.2]
  have hq2 :
      (imemClosedStep tk2 trm2
        (imemClosedStep tk1 trm1 (imemClosedStep tk0 trm0 cs0 wrAcc).1 rdAcc).1 acc2).2 =
      (wdata &&& ~~~expandByteMask4 wmask_n) |||
        (cs0.ram.mem a &&& ~~~(~~~expandByteMask4 wmask_n)) := by
    have h2q := h2.2
    dsimp only [ImemClosedState.toSimple, simpleImemStep] at h2q
    by_cases hc : acc2.ce_n = 0#1
    · simp only [hc, ↓reduceIte] at h2q
      rw [h2q, h2s.2, h1s.1]
      simp
    · simp only [hc, ↓reduceIte] at h2q
      rw [h2q, h2s.2, h1s.1]
      simp
  refine ⟨hq1, hq2, ?_⟩
  intro a' hne
  rw [h2s.1, h1s.1]
  simp [hne]

private theorem mask_full_word_eq (w old : BitVec 32) :
    (w &&& ~~~0#32) ||| (old &&& ~~~(~~~0#32)) = w := by
  have h1 : ~~~(0#32 : BitVec 32) = BitVec.allOnes 32 := rfl
  have h2 : ~~~(~~~(0#32 : BitVec 32)) = 0#32 := rfl
  rw [h2, h1, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

/-- **Full-word read-after-write** (`wr_mask_n = 0#4`) returns `wdata` verbatim after 1-cycle
registered read latency. -/
theorem imemClosed_read_after_write_full
    (tk0 tk1 tk2 : BitVec 1) (trm0 trm1 trm2 : BitVec 16)
    (cs0 : ImemClosedState) (a : BitVec 10) (wdata : BitVec 32) (acc2 : ImemAccess) :
    let wrAcc : ImemAccess :=
      { addr := a, d := wdata, wr_n := 0#1, ce_n := 0#1, wr_mask_n := 0#4 }
    let rdAcc : ImemAccess :=
      { addr := a, d := 0#32, wr_n := 1#1, ce_n := 0#1, wr_mask_n := 0xf#4 }
    let step0 := imemClosedStep tk0 trm0 cs0 wrAcc
    let step1 := imemClosedStep tk1 trm1 step0.1 rdAcc
    let step2 := imemClosedStep tk2 trm2 step1.1 acc2
    step1.2 = cs0.ram.mem a ∧ step2.2 = wdata ∧
    (∀ a', a' ≠ a → step1.1.ram.mem a' = cs0.ram.mem a') := by
  have h := imemClosed_read_after_write_masked tk0 tk1 tk2 trm0 trm1 trm2 cs0 a wdata 0#4 acc2
  dsimp only at h
  rw [expandByteMask4_zero, mask_full_word_eq] at h
  exact h

/-- Chip-disable hold: when `ce_n = 1#1`, both the RAM array and registered output `q` hold. -/
theorem imemClosed_chip_disable_holds
    (tk : BitVec 1) (trm : BitVec 16) (cs : ImemClosedState) (acc : ImemAccess)
    (hce : acc.ce_n = 1#1) :
    (imemClosedStep tk trm cs acc).1.ram = cs.ram ∧
    (imemClosedStep tk trm cs acc).2 = cs.ram.q := by
  have h := imemClosedStep_equiv_simple tk trm cs acc
  dsimp only [ImemClosedState.toSimple, simpleImemStep] at h
  have hne : acc.ce_n ≠ 0#1 := by rw [hce]; decide
  simp only [hne, ↓reduceIte, SimpleImemState.mk.injEq] at h
  rcases h with ⟨⟨hm, hq⟩, ho⟩
  refine ⟨?_, ho⟩
  rcases cs with ⟨w, ⟨m, q⟩⟩
  cases hram : (imemClosedStep tk trm { wrap := w, ram := { mem := m, q := q } } acc).1.ram
  simp only [hram] at hm hq
  subst hm; subst hq; rfl

/-- Concrete non-vacuity witness: write `0xdeadbeef` to address `42`, read back after 1 cycle. -/
theorem imemClosed_raw_witness :
    let cs0 : ImemClosedState :=
      { wrap := { undft_q := 0#32 }, ram := { mem := fun _ => 0x11223344#32, q := 0#32 } }
    let wr : ImemAccess :=
      { addr := 42#10, d := 0xdeadbeef#32, wr_n := 0#1, ce_n := 0#1, wr_mask_n := 0#4 }
    let rd : ImemAccess :=
      { addr := 42#10, d := 0#32, wr_n := 1#1, ce_n := 0#1, wr_mask_n := 0xf#4 }
    let step0 := imemClosedStep 1#1 0#16 cs0 wr
    let step1 := imemClosedStep 1#1 0#16 step0.1 rd
    let step2 := imemClosedStep 1#1 0#16 step1.1 rd
    step1.2 = 0x11223344#32 ∧ step2.2 = 0xdeadbeef#32 := by
  have h := imemClosed_read_after_write_full 1#1 1#1 1#1 0#16 0#16 0#16
    { wrap := { undft_q := 0#32 }, ram := { mem := fun _ => 0x11223344#32, q := 0#32 } }
    42#10 0xdeadbeef#32
    { addr := 42#10, d := 0#32, wr_n := 1#1, ce_n := 0#1, wr_mask_n := 0xf#4 }
  exact ⟨h.1, h.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam

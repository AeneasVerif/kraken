/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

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
    let st' : ImemRamState := {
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
    (st', out))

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

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam

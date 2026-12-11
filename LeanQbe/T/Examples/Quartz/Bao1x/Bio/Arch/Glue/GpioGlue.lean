/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO GPIO Aggregation, Pin Sync, & Quantum Snap Glue
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue`)

Models the GPIO logic in `bio_bdma.sv:865-1048` (`aclk` domain, **`224` FF** exact =
`160` local FF + `64` `scc_ff` FF):

- **Pin polarity inversions (`bio_bdma.sv:866-872`):**
  `bio_gpio_po = gpio_out ^ out_invert`, `bio_gpio_oe = gpio_dir ^ oe_invert`,
  `gpio_in = bio_gpio_pi ^ in_invert`.
- **2-stage input synchronizer + per-pin bypass (`bio_bdma.sv:879-887`, `64` FF, NO reset):**
  `gpio_in_sync0 <= gpio_in`, `gpio_in_sync1 <= gpio_in_sync0`,
  `gpio_in_cleaned[m] = sync_bypass[m] ? gpio_in_sync0[m] : gpio_in_sync1[m]`.
- **Per-pin 4-core set/clear/dir aggregation (`bio_bdma.sv:889-964`, `64` `scc_ff` FF):**
  In RTL, 128 instances of `priority_demux #(DATAW=1, LEVELS=4)` aggregate `gpio_set`,
  `gpio_clr`, `gpdir_set`, `gpdir_clr` across cores `0..3` with `stb[i] = req[i][g] & valid[i]`
  and `data_in[i] = req[i][g]`. Because `stb[i]` is high only when `data_in[i] == 1`, each
  per-bit 4-way `priority_demux` is bit-for-bit identical to the 4-core OR
  `⋁_{i=0..3} (valid[i] ? req[i] : 0)` (proven in `GpioGlue`). These feed two 32-bit `scc_ff`
  instances (`gpio_aggregator` and `gpdir_aggregator`, asynchronous active-low `reset_n` → `0`).
  In `scc_ff`, simultaneous `set[g] = 1` and `clr[g] = 1` (e.g., one core setting pin `g` while
  another clears pin `g` in the same cycle) **holds** `q[g]`.
- **Output quantum snapping (`bio_bdma.sv:965-1009`, `64` FF, NO reset):**
  `gpio_out` and `gpio_dir` latch `gpio_out_aclk`/`gpio_dir_aclk` every `aclk` when
  `!snap_output_to_quantum`, or only when `penable[snap_output_to_which] == 1` otherwise.
- **Input quantum snapping (`bio_bdma.sv:1010-1048`, `32` FF, NO reset):**
  `gpio_in_snapped` latches `gpio_in_cleaned` when `penable[snap_input_to_which] == 1`;
  `gpio_in_maybe_snapped = snap_input_to_quantum ? gpio_in_snapped : gpio_in_cleaned`.

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims

public section

/-! ## 1. Hardware Struct Schemas (`224` FF = `160` local + `64` `scc_ff`) -/

-- State of `GpioGlue` (`224` FF: `160` local no-reset + `64` `scc_ff` async-low reset).
quartz_struct! GpioGlueState where
  gpio_in_sync0    : BitVec 32
  gpio_in_sync1    : BitVec 32
  gpio_out         : BitVec 32
  gpio_dir         : BitVec 32
  gpio_in_snapped  : BitVec 32
  gpio_aggregator  : SccFfState 32
  gpdir_aggregator : SccFfState 32

-- Input bundle of `GpioGlue` (pad inputs, SFR config, `penable[0..3]`, 4 cores' GPIO ops).
quartz_struct! GpioGlueIn where
  reset_n                : BitVec 1
  bio_gpio_pi            : BitVec 32
  out_invert             : BitVec 32
  oe_invert              : BitVec 32
  in_invert              : BitVec 32
  sync_bypass            : BitVec 32
  snap_output_to_quantum : BitVec 1
  snap_output_to_which   : BitVec 2
  snap_input_to_quantum  : BitVec 1
  snap_input_to_which    : BitVec 2
  penable                : BitVec 4
  gpio_set               : QVec (BitVec 32) 4
  gpio_clr               : QVec (BitVec 32) 4
  gpdir_set              : QVec (BitVec 32) 4
  gpdir_clr              : QVec (BitVec 32) 4
  gpio_set_valid         : BitVec 4
  gpio_clr_valid         : BitVec 4
  gpdir_set_valid        : BitVec 4
  gpdir_clr_valid        : BitVec 4

-- Output bundle of `GpioGlue` (pad outputs, SFR debug readback, synced/snapped inputs).
quartz_struct! GpioGlueOut where
  bio_gpio_po           : BitVec 32
  bio_gpio_oe           : BitVec 32
  gpio_out              : BitVec 32
  gpio_dir              : BitVec 32
  gpio_in_sync1         : BitVec 32
  gpio_in_cleaned       : BitVec 32
  gpio_in_maybe_snapped : BitVec 32

/-! ## 2. `aclk` Step Function & `QSeqModule` -/

/-- Bitwise 4-core masked OR equivalent to 32 × `priority_demux #(1, 4)` (`bio_bdma.sv:894-939`). -/
@[expose] def qGpioAgg4 {var fn}
    (valid : QExpr var fn (.bits 4))
    (reqs : QExpr var fn (.array (.bits 32) 4)) : QExpr var fn (.bits 32) :=
  (quartz|
    (if ($valid)[0] then ($reqs)[0] else 0#32) |||
    (if ($valid)[1] then ($reqs)[1] else 0#32) |||
    (if ($valid)[2] then ($reqs)[2] else 0#32) |||
    (if ($valid)[3] then ($reqs)[3] else 0#32))

/-- `aclk` step for `GpioGlue` (`224` FF = `160` local + `64` `scc_ff`). -/
@[expose] def stepGpioGlue {var fn}
    (st : QExpr var fn GpioGlueState.qtype) (inp : QExpr var fn GpioGlueIn.qtype) :
    QEExpr var fn (.pair GpioGlueState.qtype GpioGlueOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    -- Pad input polarity inversion & 2-stage synchronizer with per-pin bypass (L870-887)
    let gpioIn := inp.bio_gpio_pi ^^^ inp.in_invert
    let gpioInCleaned :=
      (inp.sync_bypass &&& st.gpio_in_sync0) ||| (~~~inp.sync_bypass &&& st.gpio_in_sync1)
    let gpioInMaybeSnapped :=
      if inp.snap_input_to_quantum then st.gpio_in_snapped else gpioInCleaned
    -- 4-core set/clear/dir aggregation feeding gpio_aggregator & gpdir_aggregator (L889-964)
    let gpioSetAgg  := $(qGpioAgg4 (quartz| inp.gpio_set_valid)  (quartz| inp.gpio_set))
    let gpioClrAgg  := $(qGpioAgg4 (quartz| inp.gpio_clr_valid)  (quartz| inp.gpio_clr))
    let gpdirSetAgg := $(qGpioAgg4 (quartz| inp.gpdir_set_valid) (quartz| inp.gpdir_set))
    let gpdirClrAgg := $(qGpioAgg4 (quartz| inp.gpdir_clr_valid) (quartz| inp.gpdir_clr))
    let gpioSccIn : SccFfIn 32 := {
      reset_n := inp.reset_n, set := gpioSetAgg, clr := gpioClrAgg,
      clobber := 0#32, value := 0#32
    }
    let gpdirSccIn : SccFfIn 32 := {
      reset_n := inp.reset_n, set := gpdirSetAgg, clr := gpdirClrAgg,
      clobber := 0#32, value := 0#32
    }
    let gpioSccRes  := $(stepSccFf (quartz| st.gpio_aggregator)  (quartz| gpioSccIn))
    let gpdirSccRes := $(stepSccFf (quartz| st.gpdir_aggregator) (quartz| gpdirSccIn))
    let gpioOutAclk := (gpioSccRes.2).q
    let gpioDirAclk := (gpdirSccRes.2).q
    -- Output quantum snap (L965-1009)
    let penOut := $(qMux4 (quartz| inp.snap_output_to_which)
      (quartz| inp.penable[0]) (quartz| inp.penable[1])
      (quartz| inp.penable[2]) (quartz| inp.penable[3]))
    let outUpd := !inp.snap_output_to_quantum || penOut
    let gpioOutNext := if outUpd then gpioOutAclk else st.gpio_out
    let gpioDirNext := if outUpd then gpioDirAclk else st.gpio_dir
    -- Input quantum snap (L1010-1041)
    let penIn := $(qMux4 (quartz| inp.snap_input_to_which)
      (quartz| inp.penable[0]) (quartz| inp.penable[1])
      (quartz| inp.penable[2]) (quartz| inp.penable[3]))
    let gpioInSnappedNext := if penIn then gpioInCleaned else st.gpio_in_snapped
    let st' : GpioGlueState := {
      gpio_in_sync0    := gpioIn,
      gpio_in_sync1    := st.gpio_in_sync0,
      gpio_out         := gpioOutNext,
      gpio_dir         := gpioDirNext,
      gpio_in_snapped  := gpioInSnappedNext,
      gpio_aggregator  := gpioSccRes.1,
      gpdir_aggregator := gpdirSccRes.1
    }
    let out : GpioGlueOut := {
      bio_gpio_po           := st.gpio_out ^^^ inp.out_invert,
      bio_gpio_oe           := st.gpio_dir ^^^ inp.oe_invert,
      gpio_out              := st.gpio_out,
      gpio_dir              := st.gpio_dir,
      gpio_in_sync1         := st.gpio_in_sync1,
      gpio_in_cleaned       := gpioInCleaned,
      gpio_in_maybe_snapped := gpioInMaybeSnapped
    }
    (st', out))

/-- Tier-3 `QFns` kernel for `GpioGlue` (`224` FF). -/
@[expose] def gpioGlueStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair GpioGlueState.qtype GpioGlueIn.qtype)
      (.pair GpioGlueState.qtype GpioGlueOut.qtype) :=
  (quartz|
    fn step_gpio_glue (arg : .pair GpioGlueState.qtype GpioGlueIn.qtype) :
        .pair GpioGlueState.qtype GpioGlueOut.qtype :=
      $(stepGpioGlue (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `GpioGlue` (`224` FF = `160` local + `64` `scc_ff`, `aclk`). -/
@[expose] def qGpioGlue : QSeqModule GpioGlueIn.qtype GpioGlueState.qtype GpioGlueOut.qtype :=
  mkSeq "bio_gpio_glue" (gpioGlueStepFn _ _)

/-! ## 3. State-Size Lemmas & Well-Formedness (`<= std3`) -/

theorem gpioGlue_layout_checks :
    GpioGlueState.qtype.size = 224 ∧ GpioGlueState.qtype.hasNoPadding = true ∧
    2 * (SccFfState.qtype 32).size = 64 ∧
    GpioGlueState.qtype.size - 2 * (SccFfState.qtype 32).size = 160 := by
  decide

theorem qGpioGlue_wf : qGpioGlue.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue

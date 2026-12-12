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

/-! ## 4. Functional Theorems: Pin Drive, Same-Cycle Conflict, & Input Sync Latency (`<= std3`) -/

/-- Pure 4-core masked OR matching `qGpioAgg4` and 32 × `priority_demux #(1, 4)`. -/
@[expose] def gpioAgg4Spec (valid : BitVec 4) (r0 r1 r2 r3 : BitVec 32) : BitVec 32 :=
  (if valid.getLsbD 0 then r0 else 0#32) |||
  (if valid.getLsbD 1 then r1 else 0#32) |||
  (if valid.getLsbD 2 then r2 else 0#32) |||
  (if valid.getLsbD 3 then r3 else 0#32)

/-- Bitwise equivalence between `gpioAgg4Spec` and the 32 synthesized instances of
`priority_demux #(DATAW=1, LEVELS=4)` (`bio_bdma.sv:894-939`), for every pin `g < 32`. -/
theorem gpioAgg4_eq_priorityDemux1x4 (valid : BitVec 4) (r0 r1 r2 r3 : BitVec 32)
    (g : Nat) (_hg : g < 32) :
    let v0 := valid.getLsbD 0; let v1 := valid.getLsbD 1
    let v2 := valid.getLsbD 2; let v3 := valid.getLsbD 3
    let b0 := r0.getLsbD g; let b1 := r1.getLsbD g
    let b2 := r2.getLsbD g; let b3 := r3.getLsbD g
    let stb : BitVec 4 :=
      BitVec.ofBool (v3 && b3) ++ BitVec.ofBool (v2 && b2) ++
      BitVec.ofBool (v1 && b1) ++ BitVec.ofBool (v0 && b0)
    let pIn : PriorityDemux4In 1 := {
      stb := stb,
      data_in := .cons (BitVec.ofBool b0) (.cons (BitVec.ofBool b1)
        (.cons (BitVec.ofBool b2) (.cons (BitVec.ofBool b3) .nil)))
    }
    BitVec.ofBool ((gpioAgg4Spec valid r0 r1 r2 r3).getLsbD g) =
      (PriorityDemuxOut.ofQ 1
        (evalQFns qPriorityDemux1x4.body (PriorityDemux4In.toQ 1 pIn))).data_out := by
  dsimp only
  rw [priorityDemux1x4_selfStrobe_eq_or]
  simp only [gpioAgg4Spec, BitVec.getLsbD_or]
  cases valid.getLsbD 0 <;> cases valid.getLsbD 1 <;>
    cases valid.getLsbD 2 <;> cases valid.getLsbD 3 <;>
    simp [BitVec.getLsbD_zero]

/-- Asynchronous active-low reset clears `gpio_aggregator` and `gpdir_aggregator` to `0#32`. -/
theorem gpioGlue_reset_agg (st : GpioGlueState) (inp : GpioGlueIn)
    (hrst : inp.reset_n = 0#1) :
    let next := GpioGlueState.ofQ
      (qGpioGlue.stepFn (GpioGlueState.toQ st) (GpioGlueIn.toQ inp)).1
    next.gpio_aggregator.q = 0#32 ∧ next.gpdir_aggregator.q = 0#32 := by
  cases inp with
  | mk reset_n pi oi oei ii sb soq sow siq siw pen gs gc ds dc gsv gcv dsv dcv =>
    dsimp only at hrst; subst hrst
    exact ⟨rfl, rfl⟩

/-- Per-pin 1-cycle update of `gpio_aggregator` and `gpdir_aggregator` (`reset_n = 1`)
as a function of all four cores' set/clear/direction requests and valid strobes. -/
theorem gpioGlue_step_agg_bit (st : GpioGlueState) (inp : GpioGlueIn)
    (hrst : inp.reset_n = 1#1)
    (gs0 gs1 gs2 gs3 gc0 gc1 gc2 gc3 ds0 ds1 ds2 ds3 dc0 dc1 dc2 dc3 : BitVec 32)
    (hgs : inp.gpio_set = .cons gs0 (.cons gs1 (.cons gs2 (.cons gs3 .nil))))
    (hgc : inp.gpio_clr = .cons gc0 (.cons gc1 (.cons gc2 (.cons gc3 .nil))))
    (hds : inp.gpdir_set = .cons ds0 (.cons ds1 (.cons ds2 (.cons ds3 .nil))))
    (hdc : inp.gpdir_clr = .cons dc0 (.cons dc1 (.cons dc2 (.cons dc3 .nil))))
    (g : Nat) (hg : g < 32) :
    let next := GpioGlueState.ofQ
      (qGpioGlue.stepFn (GpioGlueState.toQ st) (GpioGlueIn.toQ inp)).1
    let gSet := (gpioAgg4Spec inp.gpio_set_valid gs0 gs1 gs2 gs3).getLsbD g
    let gClr := (gpioAgg4Spec inp.gpio_clr_valid gc0 gc1 gc2 gc3).getLsbD g
    let dSet := (gpioAgg4Spec inp.gpdir_set_valid ds0 ds1 ds2 ds3).getLsbD g
    let dClr := (gpioAgg4Spec inp.gpdir_clr_valid dc0 dc1 dc2 dc3).getLsbD g
    next.gpio_aggregator.q.getLsbD g =
      (if gSet && !gClr then true
       else if !gSet && gClr then false
       else st.gpio_aggregator.q.getLsbD g) ∧
    next.gpdir_aggregator.q.getLsbD g =
      (if dSet && !dClr then true
       else if !dSet && dClr then false
       else st.gpdir_aggregator.q.getLsbD g) := by
  cases st with
  | mk s0 s1 gout gdir gsnap gagg dagg =>
    cases gagg with
    | mk gq =>
      cases dagg with
      | mk dq =>
        cases inp with
        | mk reset_n pi oi oei ii sb soq sow siq siw pen gs gc ds dc gsv gcv dsv dcv =>
          dsimp only at hrst hgs hgc hds hdc
          subst hrst; subst hgs; subst hgc; subst hds; subst hdc
          let gSetV :=
            (((if (gsv.extractLsb' 0 1 != 0#1) = true then gs0 else 0#32) |||
              (if (gsv.extractLsb' 1 1 != 0#1) = true then gs1 else 0#32)) |||
              (if (gsv.extractLsb' 2 1 != 0#1) = true then gs2 else 0#32)) |||
              (if (gsv.extractLsb' 3 1 != 0#1) = true then gs3 else 0#32)
          let gClrV :=
            (((if (gcv.extractLsb' 0 1 != 0#1) = true then gc0 else 0#32) |||
              (if (gcv.extractLsb' 1 1 != 0#1) = true then gc1 else 0#32)) |||
              (if (gcv.extractLsb' 2 1 != 0#1) = true then gc2 else 0#32)) |||
              (if (gcv.extractLsb' 3 1 != 0#1) = true then gc3 else 0#32)
          let dSetV :=
            (((if (dsv.extractLsb' 0 1 != 0#1) = true then ds0 else 0#32) |||
              (if (dsv.extractLsb' 1 1 != 0#1) = true then ds1 else 0#32)) |||
              (if (dsv.extractLsb' 2 1 != 0#1) = true then ds2 else 0#32)) |||
              (if (dsv.extractLsb' 3 1 != 0#1) = true then ds3 else 0#32)
          let dClrV :=
            (((if (dcv.extractLsb' 0 1 != 0#1) = true then dc0 else 0#32) |||
              (if (dcv.extractLsb' 1 1 != 0#1) = true then dc1 else 0#32)) |||
              (if (dcv.extractLsb' 2 1 != 0#1) = true then dc2 else 0#32)) |||
              (if (dcv.extractLsb' 3 1 != 0#1) = true then dc3 else 0#32)
          let st0 := GpioGlueState.mk s0 s1 gout gdir gsnap (SccFfState.mk gq) (SccFfState.mk dq)
          let inp0 := GpioGlueIn.mk 1#1 pi oi oei ii sb soq sow siq siw pen
            (.cons gs0 (.cons gs1 (.cons gs2 (.cons gs3 .nil))))
            (.cons gc0 (.cons gc1 (.cons gc2 (.cons gc3 .nil))))
            (.cons ds0 (.cons ds1 (.cons ds2 (.cons ds3 .nil))))
            (.cons dc0 (.cons dc1 (.cons dc2 (.cons dc3 .nil))))
            gsv gcv dsv dcv
          have hgEq :
              (GpioGlueState.ofQ (qGpioGlue.stepFn (GpioGlueState.toQ st0)
                (GpioGlueIn.toQ inp0)).1).gpio_aggregator.q =
              ((0#32 &&& 0#32) ||| (~~~0#32 &&&
                ((gSetV &&& ~~~gClrV) ||| (gq &&& ~~~(gSetV ^^^ gClrV))))) := rfl
          have hdEq :
              (GpioGlueState.ofQ (qGpioGlue.stepFn (GpioGlueState.toQ st0)
                (GpioGlueIn.toQ inp0)).1).gpdir_aggregator.q =
              ((0#32 &&& 0#32) ||| (~~~0#32 &&&
                ((dSetV &&& ~~~dClrV) ||| (dq &&& ~~~(dSetV ^^^ dClrV))))) := rfl
          have hagg (v : BitVec 4) (x0 x1 x2 x3 : BitVec 32) :
              ((((if (v.extractLsb' 0 1 != 0#1) = true then x0 else 0#32) |||
                 (if (v.extractLsb' 1 1 != 0#1) = true then x1 else 0#32)) |||
                 (if (v.extractLsb' 2 1 != 0#1) = true then x2 else 0#32)) |||
                 (if (v.extractLsb' 3 1 != 0#1) = true then x3 else 0#32)) =
              gpioAgg4Spec v x0 x1 x2 x3 := by
            simp only [gpioAgg4Spec, extractLsb1_ne_zero]
          dsimp only [st0, inp0] at hgEq hdEq
          dsimp only
          rw [hgEq, hdEq]
          dsimp only [gSetV, gClrV, dSetV, dClrV]
          rw [hagg gsv gs0 gs1 gs2 gs3, hagg gcv gc0 gc1 gc2 gc3,
              hagg dsv ds0 ds1 ds2 ds3, hagg dcv dc0 dc1 dc2 dc3]
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
            BitVec.getLsbD_xor, BitVec.getLsbD_zero, hg, decide_true, Bool.true_and,
            Bool.false_and, Bool.false_or, Bool.not_false]
          constructor
          · cases (gpioAgg4Spec gsv gs0 gs1 gs2 gs3).getLsbD g <;>
            cases (gpioAgg4Spec gcv gc0 gc1 gc2 gc3).getLsbD g <;>
            cases gq.getLsbD g <;> rfl
          · cases (gpioAgg4Spec dsv ds0 ds1 ds2 ds3).getLsbD g <;>
            cases (gpioAgg4Spec dcv dc0 dc1 dc2 dc3).getLsbD g <;>
            cases dq.getLsbD g <;> rfl

/-- **Same-cycle multi-core conflict semantics:** if any active core sets pin `g` AND any active
core clears pin `g` in the same `aclk` cycle, `gpio_aggregator.q[g]` **holds** its previous value
(neither core wins; identical for `gpdir_aggregator`). -/
theorem gpioGlue_same_cycle_conflict_holds (st : GpioGlueState) (inp : GpioGlueIn)
    (hrst : inp.reset_n = 1#1)
    (gs0 gs1 gs2 gs3 gc0 gc1 gc2 gc3 ds0 ds1 ds2 ds3 dc0 dc1 dc2 dc3 : BitVec 32)
    (hgs : inp.gpio_set = .cons gs0 (.cons gs1 (.cons gs2 (.cons gs3 .nil))))
    (hgc : inp.gpio_clr = .cons gc0 (.cons gc1 (.cons gc2 (.cons gc3 .nil))))
    (hds : inp.gpdir_set = .cons ds0 (.cons ds1 (.cons ds2 (.cons ds3 .nil))))
    (hdc : inp.gpdir_clr = .cons dc0 (.cons dc1 (.cons dc2 (.cons dc3 .nil))))
    (g : Nat) (hg : g < 32)
    (hSet : (gpioAgg4Spec inp.gpio_set_valid gs0 gs1 gs2 gs3).getLsbD g = true)
    (hClr : (gpioAgg4Spec inp.gpio_clr_valid gc0 gc1 gc2 gc3).getLsbD g = true) :
    let next := GpioGlueState.ofQ
      (qGpioGlue.stepFn (GpioGlueState.toQ st) (GpioGlueIn.toQ inp)).1
    next.gpio_aggregator.q.getLsbD g = st.gpio_aggregator.q.getLsbD g := by
  have h := (gpioGlue_step_agg_bit st inp hrst
    gs0 gs1 gs2 gs3 gc0 gc1 gc2 gc3 ds0 ds1 ds2 ds3 dc0 dc1 dc2 dc3
    hgs hgc hds hdc g hg).1
  dsimp only
  rw [h, hSet, hClr]
  rfl

/-- **Masked single-core direct GPIO write (`x21` encoding):** when cores drive `gpio_set[c] =
mask[c] & wdata[c]` and `gpio_clr[c] = mask[c] & ~wdata[c]`, if core 0 drives pin `g` unmasked
(`mask0[g] = true`, `valid[0] = true`) and cores 1..3 mask pin `g` out, then after 1 `aclk`
cycle `next.gpio_aggregator.q[g] = wdata0[g]`. -/
theorem gpioGlue_masked_core0_write (st : GpioGlueState) (inp : GpioGlueIn)
    (hrst : inp.reset_n = 1#1)
    (m0 m1 m2 m3 w0 w1 w2 w3 ds0 ds1 ds2 ds3 dc0 dc1 dc2 dc3 : BitVec 32)
    (hgs : inp.gpio_set = .cons (m0 &&& w0) (.cons (m1 &&& w1)
      (.cons (m2 &&& w2) (.cons (m3 &&& w3) .nil))))
    (hgc : inp.gpio_clr = .cons (m0 &&& ~~~w0) (.cons (m1 &&& ~~~w1)
      (.cons (m2 &&& ~~~w2) (.cons (m3 &&& ~~~w3) .nil))))
    (hds : inp.gpdir_set = .cons ds0 (.cons ds1 (.cons ds2 (.cons ds3 .nil))))
    (hdc : inp.gpdir_clr = .cons dc0 (.cons dc1 (.cons dc2 (.cons dc3 .nil))))
    (g : Nat) (hg : g < 32)
    (hv0s : inp.gpio_set_valid.getLsbD 0 = true)
    (hv0c : inp.gpio_clr_valid.getLsbD 0 = true)
    (hm0 : m0.getLsbD g = true)
    (hm1 : m1.getLsbD g = false) (hm2 : m2.getLsbD g = false) (hm3 : m3.getLsbD g = false) :
    let next := GpioGlueState.ofQ
      (qGpioGlue.stepFn (GpioGlueState.toQ st) (GpioGlueIn.toQ inp)).1
    next.gpio_aggregator.q.getLsbD g = w0.getLsbD g := by
  have h := (gpioGlue_step_agg_bit st inp hrst
    (m0 &&& w0) (m1 &&& w1) (m2 &&& w2) (m3 &&& w3)
    (m0 &&& ~~~w0) (m1 &&& ~~~w1) (m2 &&& ~~~w2) (m3 &&& ~~~w3)
    ds0 ds1 ds2 ds3 dc0 dc1 dc2 dc3 hgs hgc hds hdc g hg).1
  dsimp only
  rw [h]
  simp only [gpioAgg4Spec, hv0s, hv0c, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, hg, decide_true, Bool.true_and, hm0]
  have hzero (v : Bool) (x : BitVec 32) (m : BitVec 32) (hm : m.getLsbD g = false) :
      (if v = true then m &&& x else 0#32).getLsbD g = false := by
    cases v <;> simp [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm]
  rw [hzero _ w1 m1 hm1, hzero _ w2 m2 hm2, hzero _ w3 m3 hm3,
      hzero _ (~~~w1) m1 hm1, hzero _ (~~~w2) m2 hm2, hzero _ (~~~w3) m3 hm3]
  cases w0.getLsbD g <;> rfl

/-- **Pin output/enable values & quantum-snap gating:**
1. Pad outputs: `bio_gpio_po = st.gpio_out ^^^ out_invert`,
   `bio_gpio_oe = st.gpio_dir ^^^ oe_invert`.
2. When `snap_output_to_quantum = 0#1`, `gpio_out`/`gpio_dir` latch
   `gpio_aggregator`/`gpdir_aggregator` every `aclk` cycle.
3. When `snap_output_to_quantum = 1#1`, they latch iff `penable[snap_output_to_which] = true`. -/
theorem gpioGlue_pin_output_enable_step (st : GpioGlueState) (inp : GpioGlueIn) :
    let res := qGpioGlue.stepFn (GpioGlueState.toQ st) (GpioGlueIn.toQ inp)
    let next := GpioGlueState.ofQ res.1
    let out := GpioGlueOut.ofQ res.2
    out.bio_gpio_po = (st.gpio_out ^^^ inp.out_invert) ∧
    out.bio_gpio_oe = (st.gpio_dir ^^^ inp.oe_invert) ∧
    (inp.snap_output_to_quantum = 0#1 →
      next.gpio_out = st.gpio_aggregator.q ∧ next.gpio_dir = st.gpdir_aggregator.q) ∧
    (inp.snap_output_to_quantum = 1#1 →
      let en := inp.penable.getLsbD inp.snap_output_to_which.toNat
      next.gpio_out = (if en then st.gpio_aggregator.q else st.gpio_out) ∧
      next.gpio_dir = (if en then st.gpdir_aggregator.q else st.gpio_dir)) := by
  cases st with
  | mk s0 s1 gout gdir gsnap gagg dagg =>
    cases gagg with
    | mk gq =>
      cases dagg with
      | mk dq =>
        cases inp with
        | mk reset_n pi oi oei ii sb soq sow siq siw pen gs gc ds dc gsv gcv dsv dcv =>
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro h0; dsimp only at h0; subst h0
            let st0 := GpioGlueState.mk s0 s1 gout gdir gsnap (SccFfState.mk gq) (SccFfState.mk dq)
            let inp0 := GpioGlueIn.mk reset_n pi oi oei ii sb 0#1 sow siq siw pen
              gs gc ds dc gsv gcv dsv dcv
            let penOut :=
              if (sow.extractLsb' 1 1 != 0#1) = true then
                if (sow.extractLsb' 0 1 != 0#1) = true then pen.extractLsb' 3 1
                else pen.extractLsb' 2 1
              else if (sow.extractLsb' 0 1 != 0#1) = true then pen.extractLsb' 1 1
              else pen.extractLsb' 0 1
            have ho :
                (GpioGlueState.ofQ (qGpioGlue.stepFn (GpioGlueState.toQ st0)
                  (GpioGlueIn.toQ inp0)).1).gpio_out =
                (if ((1#1 ||| penOut) != 0#1) = true then gq else gout) := rfl
            have hd :
                (GpioGlueState.ofQ (qGpioGlue.stepFn (GpioGlueState.toQ st0)
                  (GpioGlueIn.toQ inp0)).1).gpio_dir =
                (if ((1#1 ||| penOut) != 0#1) = true then dq else gdir) := rfl
            dsimp only [st0, inp0] at ho hd
            have h1 : ∀ x : BitVec 1, ((1#1 ||| x) != 0#1) = true := by decide
            rw [ho, hd, h1]; exact ⟨rfl, rfl⟩
          · intro h1; dsimp only at h1; subst h1
            let st0 := GpioGlueState.mk s0 s1 gout gdir gsnap (SccFfState.mk gq) (SccFfState.mk dq)
            let inp0 := GpioGlueIn.mk reset_n pi oi oei ii sb 1#1 sow siq siw pen
              gs gc ds dc gsv gcv dsv dcv
            let penOut :=
              if (sow.extractLsb' 1 1 != 0#1) = true then
                if (sow.extractLsb' 0 1 != 0#1) = true then pen.extractLsb' 3 1
                else pen.extractLsb' 2 1
              else if (sow.extractLsb' 0 1 != 0#1) = true then pen.extractLsb' 1 1
              else pen.extractLsb' 0 1
            have ho :
                (GpioGlueState.ofQ (qGpioGlue.stepFn (GpioGlueState.toQ st0)
                  (GpioGlueIn.toQ inp0)).1).gpio_out =
                (if ((0#1 ||| penOut) != 0#1) = true then gq else gout) := rfl
            have hd :
                (GpioGlueState.ofQ (qGpioGlue.stepFn (GpioGlueState.toQ st0)
                  (GpioGlueIn.toQ inp0)).1).gpio_dir =
                (if ((0#1 ||| penOut) != 0#1) = true then dq else gdir) := rfl
            dsimp only [st0, inp0] at ho hd
            have hpen : ∀ (s : BitVec 2) (p : BitVec 4),
                ((0#1 |||
                  if (s.extractLsb' 1 1 != 0#1) = true then
                    if (s.extractLsb' 0 1 != 0#1) = true then p.extractLsb' 3 1
                    else p.extractLsb' 2 1
                  else if (s.extractLsb' 0 1 != 0#1) = true then p.extractLsb' 1 1
                  else p.extractLsb' 0 1) != 0#1) =
                p.getLsbD s.toNat := by decide
            dsimp only [penOut] at ho hd
            rw [ho, hd, hpen sow pen]; exact ⟨rfl, rfl⟩

/-- **Input synchronizer latency (1-cycle with `sync_bypass[m] = 1`, 2-cycle with
`sync_bypass[m] = 0`; minimum 1-cycle hardening always enforced):**
Starting from arbitrary state `st0`, applying cycle-0 pad input `(pi0, in_inv0)` followed by
arbitrary cycle-1 and cycle-2 inputs (`snap_input_to_quantum = 0#1`):
1. Cycle-1 output sees `(pi0 ^^^ in_inv0)[m]` whenever `sync_bypass[m] = true` (1-cycle latency).
2. Cycle-2 output sees `(pi0 ^^^ in_inv0)[m]` whenever `sync_bypass[m] = false` (2-cycle). -/
theorem gpioGlue_input_sync_latency
    (st0 : GpioGlueState) (inp0 inp1 inp2 : GpioGlueIn)
    (hnosnap1 : inp1.snap_input_to_quantum = 0#1)
    (hnosnap2 : inp2.snap_input_to_quantum = 0#1) (m : Nat) (hm : m < 32) :
    let r0 := qGpioGlue.stepFn (GpioGlueState.toQ st0) (GpioGlueIn.toQ inp0)
    let r1 := qGpioGlue.stepFn r0.1 (GpioGlueIn.toQ inp1)
    let r2 := qGpioGlue.stepFn r1.1 (GpioGlueIn.toQ inp2)
    let out1 := GpioGlueOut.ofQ r1.2
    let out2 := GpioGlueOut.ofQ r2.2
    (inp1.sync_bypass.getLsbD m = true →
      out1.gpio_in_maybe_snapped.getLsbD m = (inp0.bio_gpio_pi ^^^ inp0.in_invert).getLsbD m) ∧
    (inp2.sync_bypass.getLsbD m = false →
      out2.gpio_in_maybe_snapped.getLsbD m = (inp0.bio_gpio_pi ^^^ inp0.in_invert).getLsbD m) := by
  cases inp1 with
  | mk rn1 pi1 oi1 oei1 ii1 sb1 soq1 sow1 siq1 siw1 pen1 gs1 gc1 ds1 dc1 gsv1 gcv1 dsv1 dcv1 =>
    cases inp2 with
    | mk rn2 pi2 oi2 oei2 ii2 sb2 soq2 sow2 siq2 siw2 pen2 gs2 gc2 ds2 dc2 gsv2 gcv2 dsv2 dcv2 =>
      dsimp only at hnosnap1 hnosnap2
      subst hnosnap1; subst hnosnap2
      let i1 := GpioGlueIn.mk rn1 pi1 oi1 oei1 ii1 sb1 soq1 sow1 0#1 siw1 pen1
        gs1 gc1 ds1 dc1 gsv1 gcv1 dsv1 dcv1
      let i2 := GpioGlueIn.mk rn2 pi2 oi2 oei2 ii2 sb2 soq2 sow2 0#1 siw2 pen2
        gs2 gc2 ds2 dc2 gsv2 gcv2 dsv2 dcv2
      constructor
      · intro hsb
        have h1 :
            (GpioGlueOut.ofQ (qGpioGlue.stepFn
              (qGpioGlue.stepFn (GpioGlueState.toQ st0) (GpioGlueIn.toQ inp0)).1
              (GpioGlueIn.toQ i1)).2).gpio_in_maybe_snapped =
            ((sb1 &&& (inp0.bio_gpio_pi ^^^ inp0.in_invert)) ||| (~~~sb1 &&& st0.gpio_in_sync0)) :=
          rfl
        rw [h1]
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hm, decide_true,
          Bool.true_and, hsb, Bool.not_true, Bool.false_and, Bool.or_false]
      · intro hsb
        have h2 :
            (GpioGlueOut.ofQ (qGpioGlue.stepFn
              (qGpioGlue.stepFn
                (qGpioGlue.stepFn (GpioGlueState.toQ st0) (GpioGlueIn.toQ inp0)).1
                (GpioGlueIn.toQ i1)).1
              (GpioGlueIn.toQ i2)).2).gpio_in_maybe_snapped =
            ((sb2 &&& (pi1 ^^^ ii1)) ||| (~~~sb2 &&& (inp0.bio_gpio_pi ^^^ inp0.in_invert))) :=
          rfl
        rw [h2]
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hm, decide_true,
          Bool.true_and, hsb, Bool.not_false, Bool.false_and, Bool.false_or]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue

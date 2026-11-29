/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import Kraken.Separation

/-!
# Pure Configuration Definitions & Watermark Interface (`Spec.Config.Base`)

Shared pure `BitVec 64` preset definitions, watermark encoding/decoding helpers, and
small-footprint `wmMem` / `wmGetSpec` / `wmSetSpec` contracts (`0` `Src.*` imports, `0` `FullMem`
or `HdrRecord` dependency).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Config

open LeanQbe.T
open Std.ExtHashMap

public section

/-! ## 1. `M6HdrExt` Config Storage Slot & Option-Bit Constants -/

/-- Extended `M6HdrExt` `u64` word count (`288` words). -/
@[expose] def m6ExtWords : Nat := 288

/-- Extended `M6HdrExt` byte size (`2,304` bytes). -/
@[expose] def m6ExtBytes : Nat := 2304

/-- Initialization magic stored at `M6HdrExt` word `0` (`"M6HDREX1"`). -/
@[expose] def m6ExtMagic : BitVec 64 := 0x4D36484452455831#64

/-- `M6HdrExt` word index base for `watermarks[8]` (`24`). -/
@[expose] def m6WWmBase : Nat := 24

/-- `M6HdrExt.watermarks` index (`4`, word `28`) storing config flags in bits `18..63`. -/
@[expose] def m6WmCfg : Nat := 4

/-- Absolute `M6HdrExt` `u64` word index for the configuration watermark (`28`). -/
@[expose] def m6WmCfgIdx : Nat := m6WWmBase + m6WmCfg

/-- Byte offset of `FullHdr.switched` (`70 * 8 = 560`), read only on cold `M6HdrExt` init. -/
@[expose] def m6SwitchedOff : BitVec 64 := 560#64

/-- Bit shift for logical option bits `0..18` inside `watermarks[4]`. -/
@[expose] def m6WmCfgShift : Nat := 18

/-- Low-bit preservation mask for `watermarks[4]` (`bits 0..17`). -/
@[expose] def m6WmCfgLoMask : BitVec 64 := 0x000000000003FFFF#64

/-- Payload bit mask for logical option bits `0..18`. -/
@[expose] def m6WmCfgBitsMask : BitVec 64 := 0x000000000007FFFF#64

/-- Upstream `config.c` preset identifiers (`0..4`). -/
@[expose] def cfgIdDefault : BitVec 64 := 0#64
@[expose] def cfgIdPlain : BitVec 64 := 1#64
@[expose] def cfgIdBasic : BitVec 64 := 2#64
@[expose] def cfgIdSat : BitVec 64 := 3#64
@[expose] def cfgIdUnsat : BitVec 64 := 4#64

/-- Bit positions in the `u64` configuration flag word (`0..18`, plus init bit `63`). -/
@[expose] def cfgBitBumpReasons : Nat := 0
@[expose] def cfgBitChrono : Nat := 1
@[expose] def cfgBitCompact : Nat := 2
@[expose] def cfgBitEagerSubsume : Nat := 3
@[expose] def cfgBitJumpReasons : Nat := 4
@[expose] def cfgBitOtfs : Nat := 5
@[expose] def cfgBitPreprocess : Nat := 6
@[expose] def cfgBitReorder : Nat := 7
@[expose] def cfgBitRephase : Nat := 8
@[expose] def cfgBitRestartReuseTrail : Nat := 9
@[expose] def cfgBitSimplify : Nat := 10
@[expose] def cfgBitTumble : Nat := 11
@[expose] def cfgBitStableOnly : Nat := 12
@[expose] def cfgBitRestart : Nat := 13
@[expose] def cfgBitReduce : Nat := 14
@[expose] def cfgBitMinimize : Nat := 15
@[expose] def cfgBitFocusedOnly : Nat := 16
@[expose] def cfgBitTargetSat : Nat := 17
@[expose] def cfgBitRestartintSat : Nat := 18
@[expose] def cfgBitInit : Nat := 63

/-- Single-bit masks for the configuration flags. -/
@[expose] def cfgFlagBumpReasons : BitVec 64 := 1#64 <<< cfgBitBumpReasons
@[expose] def cfgFlagChrono : BitVec 64 := 1#64 <<< cfgBitChrono
@[expose] def cfgFlagCompact : BitVec 64 := 1#64 <<< cfgBitCompact
@[expose] def cfgFlagEagerSubsume : BitVec 64 := 1#64 <<< cfgBitEagerSubsume
@[expose] def cfgFlagJumpReasons : BitVec 64 := 1#64 <<< cfgBitJumpReasons
@[expose] def cfgFlagOtfs : BitVec 64 := 1#64 <<< cfgBitOtfs
@[expose] def cfgFlagPreprocess : BitVec 64 := 1#64 <<< cfgBitPreprocess
@[expose] def cfgFlagReorder : BitVec 64 := 1#64 <<< cfgBitReorder
@[expose] def cfgFlagRephase : BitVec 64 := 1#64 <<< cfgBitRephase
@[expose] def cfgFlagRestartReuseTrail : BitVec 64 := 1#64 <<< cfgBitRestartReuseTrail
@[expose] def cfgFlagSimplify : BitVec 64 := 1#64 <<< cfgBitSimplify
@[expose] def cfgFlagTumble : BitVec 64 := 1#64 <<< cfgBitTumble
@[expose] def cfgFlagStableOnly : BitVec 64 := 1#64 <<< cfgBitStableOnly
@[expose] def cfgFlagRestart : BitVec 64 := 1#64 <<< cfgBitRestart
@[expose] def cfgFlagReduce : BitVec 64 := 1#64 <<< cfgBitReduce
@[expose] def cfgFlagMinimize : BitVec 64 := 1#64 <<< cfgBitMinimize
@[expose] def cfgFlagFocusedOnly : BitVec 64 := 1#64 <<< cfgBitFocusedOnly
@[expose] def cfgFlagTargetSat : BitVec 64 := 1#64 <<< cfgBitTargetSat
@[expose] def cfgFlagRestartintSat : BitVec 64 := 1#64 <<< cfgBitRestartintSat
@[expose] def cfgFlagInit : BitVec 64 := 1#64 <<< cfgBitInit

/-- Upstream `options.h` target/stable/restartint preset values. -/
@[expose] def cfgTargetDefault : BitVec 64 := 1#64
@[expose] def cfgTargetSatVal : BitVec 64 := 2#64
@[expose] def cfgStableUnsatVal : BitVec 64 := 0#64
@[expose] def cfgStableDefaultVal : BitVec 64 := 1#64
@[expose] def cfgStablePlainVal : BitVec 64 := 2#64
@[expose] def cfgRestartintDefault : BitVec 64 := 1#64
@[expose] def cfgRestartintSatVal : BitVec 64 := 50#64

/-- Bitmask of the `12` options disabled by `set_plain_options` (bits `0..11`). -/
@[expose] def cfgPlainDisableMask : BitVec 64 := 0x0000000000000FFF#64

/-- Bitmask of all `13` options modified by `set_plain_options` (bits `0..12`). -/
@[expose] def cfgPlain13Mask : BitVec 64 := 0x0000000000001FFF#64

/-- Bitmask of the `3` additional core CDCL options disabled by `--basic` (bits `13..15`). -/
@[expose] def cfgBasicExtraMask : BitVec 64 := 0x000000000000E000#64

/-- Exact `config.c` `"default"` preset flags. -/
@[expose] def cfgDefault : BitVec 64 := cfgFlagInit ||| cfgPlainDisableMask ||| cfgBasicExtraMask

/-- Exact `config.c` `"plain"` preset flags (`set_plain_options`: 12 off + `stable=2`). -/
@[expose] def cfgPlain : BitVec 64 := cfgFlagInit ||| cfgFlagStableOnly ||| cfgBasicExtraMask

/-- Exact `config.c` `"basic"` preset flags (`plain` + `restart=0`, `reduce=0`, `minimize=0`). -/
@[expose] def cfgBasic : BitVec 64 := cfgFlagInit ||| cfgFlagStableOnly

/-- Exact `config.c` `"sat"` preset flags (`default` + `target=2`, `restartint=50`). -/
@[expose] def cfgSat : BitVec 64 := cfgDefault ||| cfgFlagTargetSat ||| cfgFlagRestartintSat

/-- Exact `config.c` `"unsat"` preset flags (`default` + `stable=0`). -/
@[expose] def cfgUnsat : BitVec 64 := cfgDefault ||| cfgFlagFocusedOnly

/-! ## 2. Pure Config Decoding / Encoding Helpers -/

/-- Test whether `flag` bit is set in a configuration word (treating uninitialized as default). -/
@[expose] def cfgHasFlag (w flag : BitVec 64) : Bool :=
  let eff := if (w &&& cfgFlagInit) == 0#64 then cfgDefault else w
  (eff &&& flag) != 0#64

/-- Upstream `options.stable` (`0`, `1`, `2`) decoded from a configuration word. -/
@[expose] def cfgStableVal (w : BitVec 64) : BitVec 64 :=
  if cfgHasFlag w cfgFlagStableOnly then cfgStablePlainVal
  else if cfgHasFlag w cfgFlagFocusedOnly then cfgStableUnsatVal
  else cfgStableDefaultVal

/-- Upstream `options.target` (`1`, `2`) decoded from a configuration word. -/
@[expose] def cfgTargetVal (w : BitVec 64) : BitVec 64 :=
  if cfgHasFlag w cfgFlagTargetSat then cfgTargetSatVal else cfgTargetDefault

/-- Upstream `options.restartint` (`1`, `50`) decoded from a configuration word. -/
@[expose] def cfgRestartintVal (w : BitVec 64) : BitVec 64 :=
  if cfgHasFlag w cfgFlagRestartintSat then cfgRestartintSatVal else cfgRestartintDefault

/-- Map a preset identifier (`0..4`) to its exact preset bitmask. -/
@[expose] def cfgOfId? (id : BitVec 64) : Option (BitVec 64) :=
  if id == cfgIdDefault then some cfgDefault
  else if id == cfgIdPlain then some cfgPlain
  else if id == cfgIdBasic then some cfgBasic
  else if id == cfgIdSat then some cfgSat
  else if id == cfgIdUnsat then some cfgUnsat
  else none

/-- Decode raw `watermarks[4]` word `wm4` into the logical config bitmask. -/
@[expose] def cfgDecodeWm4 (wm4 : BitVec 64) : BitVec 64 :=
  if (wm4 &&& cfgFlagInit) == 0#64 then cfgDefault
  else cfgFlagInit ||| ((wm4 >>> m6WmCfgShift) &&& m6WmCfgBitsMask)

/-- Pack preset `preset` into `watermarks[4]`, preserving low `0..17` bits of `oldWm4`. -/
@[expose] def cfgEncodeWm4 (oldWm4 preset : BitVec 64) : BitVec 64 :=
  (oldWm4 &&& m6WmCfgLoMask) |||
    ((preset &&& m6WmCfgBitsMask) <<< m6WmCfgShift) ||| cfgFlagInit

/-- Predicate characterizing preset bitmasks representable inside `watermarks[4]`. -/
@[expose] def CfgPresetOk (preset : BitVec 64) : Prop :=
  (preset &&& (m6WmCfgBitsMask ||| cfgFlagInit)) = preset ∧
  (preset &&& cfgFlagInit) = cfgFlagInit

/-! ## 3. Small-Footprint `M6HdrExt` State & Watermark Extern Contracts -/

/-- Well-formedness of the `M6HdrExt` `u64` word array (`length = 288`). -/
@[expose] def M6ExtOk (ext : List (BitVec 64)) : Prop :=
  ext.length = m6ExtWords

/-- Initialized `M6HdrExt` invariant: length `288` and word `0` equals `m6ExtMagic`. -/
@[expose] def M6ExtInitOk (ext : List (BitVec 64)) : Prop :=
  ext.length = m6ExtWords ∧ ext[0]? = some m6ExtMagic

/-- Raw `watermarks[4]` word seen by `kissat_config_*` (`0#64` if `ext` is uninitialized). -/
@[expose] def cfgRawWm4 (ext : List (BitVec 64)) : BitVec 64 :=
  if ext[0]? = some m6ExtMagic then ext[m6WmCfgIdx]?.getD 0#64 else 0#64

/-- Logical config word represented by `ext` (`cfgDefault` if `ext` is uninitialized). -/
@[expose] def cfgWordOfExt (ext : List (BitVec 64)) : BitVec 64 :=
  if ext[0]? = some m6ExtMagic then cfgDecodeWm4 (ext[m6WmCfgIdx]?.getD 0#64) else cfgDefault

/-- Minimal spatial footprint for `kissat_get_watermark` / `kissat_set_watermark` and `Config`:
when `init = true` (`M6ExtInitOk ext`), only `array64 (h - 2304#64) ext` is needed; when
`init = false` (possibly uninitialized), `cell64 (h + 560#64) sw` (`h->switched`) is also
included for cold `kissat_tiers_init`. -/
@[expose] def wmMem (init : Bool) (h sw : BitVec 64) (ext : List (BitVec 64)) : Mem 64 → Prop :=
  if init then array64 (h - BitVec.ofNat 64 m6ExtBytes) ext
  else array64 (h - BitVec.ofNat 64 m6ExtBytes) ext ⋆ cell64 (h + m6SwitchedOff) sw

/-- Small-footprint contract for `kissat_get_watermark(h, kind)` (`kind < 8`). -/
@[expose] def wmGetSpec : Spec [i64, i64] [i64] :=
  fun (h, kind, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      kind.toNat < 8 ∧ M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext) →
        (¬ M6ExtInitOk ext → ∀ j, 26 ≤ j → j < 32 → ext'[j]? = some 0#64) →
        r = ext'[m6WWmBase + kind.toNat]?.getD 0#64 →
        (wmMem init h sw ext' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_set_watermark(h, kind, val)` (`kind < 8`). -/
@[expose] def wmSetSpec : Spec [i64, i64, i64] [] :=
  fun (h, kind, val, ()) m Q _ =>
    ∃ (init : Bool) (ext : List (BitVec 64)) (sw : BitVec 64) (R : Mem 64 → Prop),
      kind.toNat < 8 ∧ M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init h sw ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext.set (m6WWmBase + kind.toNat) val) →
        (¬ M6ExtInitOk ext →
          ext'[m6WWmBase + kind.toNat]? = some val ∧
          ∀ j, 26 ≤ j → j < 32 → j ≠ m6WWmBase + kind.toNat → ext'[j]? = some 0#64) →
        (wmMem init h sw ext' ⋆ R) m' →
        Q () m'

theorem wmGetSpec_xfree : Spec.XFree wmGetSpec := by xfree

theorem wmSetSpec_xfree : Spec.XFree wmSetSpec := by xfree

end

end LeanQbe.T.Examples.Kissat.Spec.Config

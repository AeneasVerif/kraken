/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Logic.Mem

/-!
# Shared Pure Constants, `M6HdrExt` Initializers & Preservers for `Spec.Tiers`

Pure constants, extension-word indices, `M6HdrExt` frame relations, and exact C-mirror
state transformers (`m6InitExt`, `m6Ensure`, `addTicksHdr`, `addTicksExt`, `syncTierHdr`,
`getTier1Val`, `getTier2Val`, `recordGlueExt`, `glueIdx`) shared by `Spec/Tiers/*.lean`
(`0` `Src.*`, `0` `Proof.*`, `0` `: Spec` declarations).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config

/-! ## 1. `M6HdrExt` Word Indices & Bounds (`kissat_internal.h`) -/

@[expose] def m6WMagic : Nat := 0
@[expose] def m6WDrState : Nat := 1
@[expose] def m6WDrPrev : Nat := 2
@[expose] def m6WDrSb : Nat := 4
@[expose] def m6WDrSe : Nat := 6
@[expose] def m6WTier1 : Nat := 8
@[expose] def m6WTier2 : Nat := 10
@[expose] def m6WGlueNext : Nat := 12
@[expose] def m6WGlueIntv : Nat := 13
@[expose] def m6WTotalUsed : Nat := 14
@[expose] def m6WDelayCnt : Nat := 16
@[expose] def m6WDelayCur : Nat := 20
@[expose] def m6WUsed0 : Nat := 32
@[expose] def m6WUsed1 : Nat := 160
@[expose] def m6GlueBins : Nat := 128
@[expose] def m6GlueIntervalMax : BitVec 64 := 65536#64
@[expose] def m6WmProbingTicks : Nat := 5
@[expose] def m6WmFocusedTicks : Nat := 6
@[expose] def m6WmStableTicks : Nat := 7

/-! ## 2. Frame Relations (`M6ExtW2bPres`, `M6ExtW2aPres`) -/

/-- Decision-rate non-interference inside `M6HdrExt`: words `1..7` (`dr_*`) untouched. -/
@[expose] def M6ExtW2bPres (ext ext' : List (BitVec 64)) : Prop :=
  ∀ k, 1 ≤ k → k < 8 → ext'[k]? = ext[k]?

/-- Tier/watermark non-interference inside `M6HdrExt`: word `0` and words `8..287` untouched. -/
@[expose] def M6ExtW2aPres (ext ext' : List (BitVec 64)) : Prop :=
  ext'[0]? = ext[0]? ∧ ∀ k, 8 ≤ k → k < m6ExtWords → ext'[k]? = ext[k]?

/-! ## 3. Exact C-Mirror `M6HdrExt` & `FullHdr` Updaters -/

/-- Exact `288`-word `M6HdrExt` produced by `kissat_tiers_init(h)` given `sw = h->switched`. -/
@[expose] def m6InitExt (sw : BitVec 64) : List (BitVec 64) :=
  (List.replicate m6ExtWords 0#64)
    |>.set m6WDrState ((1#64 <<< 63) ||| ((sw &&& 127#64) <<< 56))
    |>.set m6WDrSe 0x3FF0000000000000#64
    |>.set (m6WDrSe + 1) 0x3FF0000000000000#64
    |>.set m6WTier1 2#64
    |>.set (m6WTier1 + 1) 2#64
    |>.set m6WTier2 6#64
    |>.set (m6WTier2 + 1) 6#64
    |>.set m6WGlueIntv 2#64
    |>.set m6WWmBase 0#64
    |>.set (m6WWmBase + 1) 0#64
    |>.set m6WMagic m6Magic

/-- Ensure `M6HdrExt` is initialized: identity if `ext[0]? = some m6Magic`, else `m6InitExt sw`. -/
@[expose] def m6Ensure (sw : BitVec 64) (ext : List (BitVec 64)) : List (BitVec 64) :=
  if ext[0]? = some m6Magic then ext else m6InitExt sw

/-- Header update performed by `kissat_add_ticks(h, ticks)`. -/
@[expose] noncomputable def addTicksHdr (h : FullHdr) (ticks : BitVec 64) : FullHdr :=
  if h.probing ≠ 0#64 then h else h.set_search_ticks (h.search_ticks + ticks)

/-- Word index incremented by `kissat_add_ticks(h, ticks)`. -/
@[expose] def addTicksIdx (probing stable : BitVec 64) : Nat :=
  m6WWmBase +
    (if probing ≠ 0#64 then m6WmProbingTicks
     else if stable ≠ 0#64 then m6WmStableTicks else m6WmFocusedTicks)

/-- Exact `M6HdrExt` update performed by `kissat_add_ticks(h, ticks)`. -/
@[expose] def addTicksExt (sw probing stable : BitVec 64) (ext : List (BitVec 64))
    (ticks : BitVec 64) : List (BitVec 64) :=
  let ext1 := m6Ensure sw ext
  let idx := addTicksIdx probing stable
  ext1.set idx (ext1.getD idx 0#64 + ticks)

/-- Exact header update performed by `kissat_sync_tier_limits(h)`. -/
@[expose] noncomputable def syncTierHdr (sw : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) : FullHdr :=
  let ext1 := m6Ensure sw ext
  let t1 := ext1.getD m6WTier1 0#64
  let t2 := ext1.getD (m6WTier2 + 1) 0#64
  (h.set_tier1 t1).set_tier2 (if t2 < t1 then t1 else t2)

/-- Exact return value of `kissat_get_tier1_limit(h, vivify_mode)`. -/
@[expose] def getTier1Val (sw stable : BitVec 64) (ext : List (BitVec 64))
    (vivify_mode : Bool) : BitVec 64 :=
  let ext1 := m6Ensure sw ext
  let st := if vivify_mode then 0 else if stable ≠ 0#64 then 1 else 0
  ext1.getD (m6WTier1 + st) 0#64

/-- Exact return value of `kissat_get_tier2_limit(h, vivify_mode)`. -/
@[expose] def getTier2Val (sw : BitVec 64) (ext : List (BitVec 64))
    (vivify_mode : Bool) : BitVec 64 :=
  let ext1 := m6Ensure sw ext
  let t1 := ext1.getD m6WTier1 0#64
  let t2 := ext1.getD (m6WTier2 + (if vivify_mode then 0 else 1)) 0#64
  if t2 < t1 then t1 else t2

end LeanQbe.T.Examples.Kissat.Spec.Tiers

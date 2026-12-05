/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Pure Constants, Helpers & Header Updates for `Spec.Limits` (`Spec.Limits.Base`)

Pure constants, `glue_used` 64-bit extension-slot pack/unpack helpers, LCG step function,
reluctant header update, elimination delta-ticks evaluator, and prefix-preservation /
mode-initialization predicates shared by `Spec/Limits/*.lean`
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems, `0` `: Spec` declarations).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Pure Constants (`kissat_internal.h` / `limits.c`) -/

/-- Magic sentinel written to `glue_used[36..37]` once mode EMA state is initialized. -/
@[expose] def searchMagic : BitVec 64 := 0x4D37534541524348#64

/-- Bit representation of `1.0` (`0x3FF0000000000000`) used for initial EMA exponents. -/
@[expose] def emaInitExp : BitVec 64 := 0x3FF0000000000000#64

/-- 64-bit Knuth MMIX LCG multiplier. -/
@[expose] def lcgMul : BitVec 64 := 6364136223846793005#64

/-- 64-bit Knuth MMIX LCG increment. -/
@[expose] def lcgInc : BitVec 64 := 1442695040888963407#64

@[expose] def guMagicIdx : Nat := 36
@[expose] def guEmaMaskIdx : Nat := 38
@[expose] def guEma0FbIdx : Nat := 40
@[expose] def guEma0FeIdx : Nat := 42
@[expose] def guEma0SbIdx : Nat := 44
@[expose] def guEma0SeIdx : Nat := 46
@[expose] def guEma1FbIdx : Nat := 48
@[expose] def guEma1FeIdx : Nat := 50
@[expose] def guEma1SbIdx : Nat := 52
@[expose] def guEma1SeIdx : Nat := 54
@[expose] def guRandecRemIdx : Nat := 56
@[expose] def guRandecLimIdx : Nat := 58
@[expose] def guRandecSeqIdx : Nat := 60
@[expose] def guRandecConflIdx : Nat := 62

/-! ## 2. Pure 64-Bit Slot Helpers, LCG & Mode-State Predicates -/

/-- Pack two little-endian `u32` words into a `u64`. -/
@[expose] def u64Of32Pair (lo hi : BitVec 32) : BitVec 64 :=
  lo.setWidth 64 ||| (hi.setWidth 64 <<< 32)

/-- Read a 64-bit slot stored at `(idx, idx + 1)` inside `glue_used : List (BitVec 32)`. -/
@[expose] def extGet64Val (gu : List (BitVec 32)) (idx : Nat) : BitVec 64 :=
  u64Of32Pair (gu[idx]?.getD 0#32) (gu[idx + 1]?.getD 0#32)

/-- Write a 64-bit slot into `(idx, idx + 1)` of `glue_used : List (BitVec 32)`. -/
@[expose] def extSet64List (gu : List (BitVec 32)) (idx : Nat) (val : BitVec 64) :
    List (BitVec 32) :=
  (gu.set idx (val.setWidth 32)).set (idx + 1) ((val >>> 32).setWidth 32)

/-- Next 64-bit LCG state produced by `kissat_lcg_next`. -/
@[expose] def lcgNextVal (rng : BitVec 64) : BitVec 64 :=
  rng * lcgMul + lcgInc

/-- Preservation of the first `36` `u32` words of `glue_used` (`36..63` hold mode/EMA state). -/
@[expose] def GuPrefixPres (gu gu' : List (BitVec 32)) : Prop :=
  ∀ j < 36, gu'[j]? = gu[j]?

/-- Postcondition invariant on `glue_used` after `kissat_mode_state_init` / `swap_averages`. -/
@[expose] def ModeStateInitOk (gu : List (BitVec 32)) : Prop :=
  gu.length = 64 ∧ extGet64Val gu guMagicIdx = searchMagic

/-! ## 3. Pure C-Mirror Header Updates & Queries -/

/-- Exact `FullHdr` state transition performed by `kissat_tick_reluctant(h)`. -/
@[expose] noncomputable def tickReluctantHdr (h : FullHdr) : FullHdr :=
  if h.stable = 0#64 ∨ h.rel_period = 0#64 ∨ h.rel_trigger ≠ 0#64 then
    h
  else
    let w1 := if 0#64 < h.rel_wait then h.rel_wait - 1#64 else h.rel_wait
    if 0#64 < w1 then
      h.set_rel_wait w1
    else
      let u0 := if h.rel_u = 0#64 ∨ h.rel_v = 0#64 then 1#64 else h.rel_u
      let v0 := if h.rel_u = 0#64 ∨ h.rel_v = 0#64 then 1#64 else h.rel_v
      let step :=
        if (u0 &&& (0#64 - u0)) = v0 then (u0 + 1#64, 1#64) else (u0, v0 <<< 1)
      let lim30 : BitVec 64 := 1#64 <<< 30
      let clamp1 :=
        if step.2 = 0#64 ∨ lim30 < step.2 ∨ lim30 < h.rel_period then
          (1#64, 1#64)
        else
          step
      let wait0 := clamp1.2 * h.rel_period
      let res :=
        if 0#64 < h.rel_limit ∧ h.rel_limit < wait0 then
          (1#64, 1#64, h.rel_period)
        else
          (clamp1.1, clamp1.2, wait0)
      (((h.set_rel_trigger 1#64).set_rel_wait res.2.2).set_rel_u res.1).set_rel_v res.2.1

/-- Exact `u64` result returned by `kissat_elim_delta_ticks(h, initial)`. -/
@[expose] noncomputable def elimDeltaTicksVal (h : FullHdr) (ext : List (BitVec 64))
    (initial : Bool) : BitVec 64 :=
  let last_e := if ext[0]? = some m6Magic then ext[28]?.getD 0#64 else 0#64
  let raw := if last_e < h.search_ticks then h.search_ticks - last_e else 0#64
  let dticks := if initial then (h.cur_vars + h.num_irred + h.num_binary) * 12#64 else raw
  if 10000000#64 < dticks then dticks else 10000000#64

/-- Exact `FullHdr` update performed by `kissat_dec_clause_count(h, hdr)`. -/
@[expose] noncomputable def decClauseCountHdr (h : FullHdr) (hdr : BitVec 32) : FullHdr :=
  if (hdr &&& 0x00080000#32) ≠ 0#32 then
    h
  else if (hdr &&& 0x00400000#32) ≠ 0#32 then
    if 0#64 < h.num_redundant then h.set_num_redundant (h.num_redundant - 1#64) else h
  else
    if 0#64 < h.num_irred then h.set_num_irred (h.num_irred - 1#64) else h

end LeanQbe.T.Examples.Kissat.Spec.Limits

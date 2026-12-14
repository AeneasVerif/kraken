/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Limits` (`Spec.Limits`)

Coalesced specification module defining `Limits` contracts and `specs` matching `Src.Limits.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_ext_get64(h, idx)`: owns `FullHdr` and the `64`-word
`u32` `glue_used` table read-only and returns `extGet64Val gu idx.toNat` (or `0#64` OOB). -/
@[expose] def extGet64Spec : Spec [i64, i64] [i64] :=
  fun (hp, idx, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (R : Mem 64 → Prop),
      gu.length = 64 ∧ (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ R) m ∧
      Q (if idx.toNat < 63 then extGet64Val gu idx.toNat else 0#64, ()) m

/-- Small-footprint contract for `kissat_ext_set64(h, idx, val)`: owns `FullHdr` and the
`64`-word `u32` `glue_used` table, updating `gu` to `extSet64List gu idx.toNat val` when
`idx.toNat < 63` without modifying `h`. -/
@[expose] def extSet64Spec : Spec [i64, i64, i64] [] :=
  fun (hp, idx, val, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (R : Mem 64 → Prop),
      gu.length = 64 ∧ (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ R) m ∧
      ∀ m',
        let gu' := if idx.toNat < 63 then extSet64List gu idx.toNat val else gu
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ R) m' → Q () m'

/-- Small-footprint contract for `kissat_scale_delta_probe(h, delta)`: owns `FullHdr` read-only
and returns an arbitrary `BitVec 64` scaled delta without mutating memory. -/
@[expose] def scaleDeltaProbeSpec : Spec [i64, i64] [i64] :=
  fun (hp, _delta, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧ ∀ r : BitVec 64, Q (r, ()) m

/-- Small-footprint contract for `kissat_dec_clause_count(h, hdr)`: owns only `FullHdr` and
decrements `num_redundant` or `num_irred` when `(hdr &&& PH_GARB) = 0`. -/
@[expose] def decClauseCountSpec : Spec [i64, i32] [] :=
  fun (hp, hdr, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ m', (Eq ((decClauseCountHdr h hdr).At hp) ⋆ R) m' → Q () m'

/-- Small-footprint contract for `kissat_mark_added_literal(h, lit)`: sets `FL_SUBSUME` and the
literal-polarity factoring bit (`FL_FACT_P`/`FL_FACT_N`) in `flags[lit >>> 1]` and increments
`glue_used[24..25]` (`FCT_GU_MARKED`) when that polarity bit transitions from `0` to `1`. -/
@[expose] def markAddedLiteralSpec : Spec [i64, i32] [] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (fl gu : List (BitVec 32)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧
      h.cur_vars.toNat ≤ fl.length ∧
      gu.length = 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.glue_used gu ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 then
        Q () m
      else
        ∀ m',
          let v := lit.toNat / 2
          let fv := fl[v]?.getD 0#32
          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
          let fl' := fl.set v (fv ||| 8#32 ||| fbit)
          let gu' := if (fv &&& fbit) = 0#32 then extSet64List gu 24 (extGet64Val gu 24 + 1#64) else
            gu
          (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
            array (t := i32) h.glue_used gu' ⋆ R) m' →
          Q () m'

/-- Small-footprint contract for `kissat_mode_state_init(h)`: owns `FullHdr` (read-only) and
`glue_used` (`64` `u32`s), preserving `glue_used[0..35]` (`GuPrefixPres`) and establishing
`ModeStateInitOk gu'`. -/
@[expose] def modeStateInitSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (R : Mem 64 → Prop),
      gu.length = 64 ∧ (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ R) m ∧
      ∀ (gu' : List (BitVec 32)) (m' : Mem 64),
        GuPrefixPres gu gu' → ModeStateInitOk gu' →
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ R) m' → Q () m'

/-- Small-footprint contract for `kissat_swap_averages(h, old_m, new_m)`: owns `FullHdr` and
`glue_used` (`64` `u32`s), modifies only `{stable, ema_fast_biased, ema_fast_exp,
ema_slow_biased, ema_slow_exp}` and `glue_used[36..63]`, preserving `GuPrefixPres` and
establishing `ModeStateInitOk gu'`. -/
@[expose] def swapAveragesSpec : Spec [i64, i64, i64] [] :=
  fun (hp, _old_m, new_m, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (R : Mem 64 → Prop),
      gu.length = 64 ∧ (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ R) m ∧
      ∀ (fb fe sb se : BitVec 64) (gu' : List (BitVec 32)) (m' : Mem 64),
        let st' := if new_m ≠ 0#64 then 1#64 else 0#64
        let h' :=
          ((((h.set_stable st').set_ema_fast_biased fb).set_ema_fast_exp
            fe).set_ema_slow_biased sb).set_ema_slow_exp se
        GuPrefixPres gu gu' → ModeStateInitOk gu' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ R) m' → Q () m'

/-- Pure contract for `kissat_isqrt(x)`: returns the integer square root (`x ≤ 1` -> `x`,
`2 ≤ x` -> positive `r` with `r^2 ≤ x < (r + 1)^2`), allocating and touching no memory. -/
@[expose] def isqrtSpec : Spec [i64] [i64] := fun (x, ()) m Q _ =>
  ∀ r : BitVec 64,
    r.toNat * r.toNat ≤ x.toNat →
    (x.toNat ≤ 1 → r = x) →
    (2 ≤ x.toNat → 1 ≤ r.toNat ∧ x.toNat < (r.toNat + 1) * (r.toNat + 1)) →
    Q (r, ()) m

/-- Pure contract for `kissat_ilog10(x)`: returns `r` in `1..19` with no memory side effects. -/
@[expose] def ilog10Spec : Spec [i64] [i64] := fun (_x, ()) m Q _ =>
  ∀ r : BitVec 64, 1 ≤ r.toNat → r.toNat ≤ 19 → Q (r, ()) m

/-- Small-footprint contract for `kissat_tick_reluctant(h)`: owns only `FullHdr` at `hp` and
updates it via `tickReluctantHdr h` (touching only `rel_wait`, `rel_u`, `rel_v`, `rel_trigger`). -/
@[expose] def tickReluctantSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ m', (Eq ((tickReluctantHdr h).At hp) ⋆ R) m' → Q () m'

/-- Small-footprint contract for `kissat_update_smooth(h, glue)`: owns only `FullHdr` at `hp`,
returning unchanged if `h.stable ≠ 0#64` and otherwise updating only
`{ema_fast_biased, ema_fast_exp, ema_slow_biased, ema_slow_exp}`. -/
@[expose] def updateSmoothSpec : Spec [i64, i64] [] :=
  fun (hp, _glue, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      if h.stable ≠ 0#64 then
        Q () m
      else
        ∀ (fb fe sb se : BitVec 64) (m' : Mem 64),
          let h' :=
            (((h.set_ema_fast_biased fb).set_ema_fast_exp fe).set_ema_slow_biased
              sb).set_ema_slow_exp se
          (Eq (h'.At hp) ⋆ R) m' → Q () m'

/-- Small-footprint contract for `kissat_scale_delta(h, delta)`: owns `FullHdr` read-only and
returns an arbitrary `BitVec 64` scaled delta without mutating memory. -/
@[expose] def scaleDeltaSpec : Spec [i64, i64] [i64] :=
  fun (hp, _delta, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧ ∀ r : BitVec 64, Q (r, ()) m

/-- Small-footprint contract for `kissat_fill_u64(dst, n, val)`: overwrites the first `n` `u64`
elements at `dst` with `val` and preserves `xs.drop n.toNat`. -/
@[expose] def fillU64Spec : Spec [i64, i64, i64] [] :=
  fun (dst, n, val, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      n.toNat ≤ xs.length ∧ n.toNat + 4 < 2 ^ 64 ∧ (array64 dst xs ⋆ R) m ∧
      ∀ m', (array64 dst (List.replicate n.toNat val ++ xs.drop n.toNat) ⋆ R) m' → Q () m'

/-- Small-footprint contract for `kissat_sort_u32(arr, n)`: permutes the first `n` `u32` elements
of `arr` in place while preserving its length and suffix `k ≥ n`. -/
@[expose] def sortU32Spec : Spec [i64, i32] [] :=
  fun (arr_ptr, n, ()) m Q _ =>
    ∃ (arr : List (BitVec 32)) (R : Mem 64 → Prop),
      n.toNat ≤ arr.length ∧ (array (t := i32) arr_ptr arr ⋆ R) m ∧
      ∀ (arr' : List (BitVec 32)) (m' : Mem 64),
        arr'.length = arr.length → List.Perm (arr'.take n.toNat) (arr.take n.toNat) →
        (∀ k, n.toNat ≤ k → arr'[k]? = arr[k]?) →
        (array (t := i32) arr_ptr arr' ⋆ R) m' → Q () m'

/-- Pure contract for `kissat_max_u64(a, b)`: returns `if b < a then a else b`. -/
@[expose] def maxU64Spec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ => Q (if b < a then a else b, ()) m

/-- Small-footprint contract for `kissat_elim_delta_ticks(h, initial)`: owns `FullHdr` and the
M6 extension array read-only and returns `elimDeltaTicksVal h ext initial` cleanly. -/
@[expose] def elimDeltaTicksSpec : Spec [i64, .bool] [i64] :=
  fun (hp, initial, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      Q (elimDeltaTicksVal h ext initial, ()) m

/-- Small-footprint contract for `kissat_lcg_next(h)`: owns only `FullHdr`, advances `rng_state`
by `lcgNextVal h.rng_state`, and returns `(lcgNextVal h.rng_state) >>> 32`. -/
@[expose] def lcgNextSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ m',
        let rng' := lcgNextVal h.rng_state
        (Eq ((h.set_rng_state rng').At hp) ⋆ R) m' →
        Q (rng' >>> 32, ()) m'

/-- Canonical `17`-row `SpecEntry` table matching `Src.Limits.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_isqrt",            [i64],           [i64], isqrtSpec,            true⟩
  , ⟨"kissat_ilog10",           [i64],           [i64], ilog10Spec,           true⟩
  , ⟨"kissat_tick_reluctant",   [i64],           [],    tickReluctantSpec,    true⟩
  , ⟨"kissat_scale_delta_probe",[i64, i64],      [i64], scaleDeltaProbeSpec,  true⟩
  , ⟨"kissat_update_smooth",    [i64, i64],      [],    updateSmoothSpec,     true⟩
  , ⟨"kissat_scale_delta",      [i64, i64],      [i64], scaleDeltaSpec,       true⟩
  , ⟨"kissat_fill_u64",         [i64, i64, i64], [],    fillU64Spec,          true⟩
  , ⟨"kissat_sort_u32",         [i64, i32],      [],    sortU32Spec,          true⟩
  , ⟨"kissat_max_u64",          [i64, i64],      [i64], maxU64Spec,           true⟩
  , ⟨"kissat_elim_delta_ticks", [i64, .bool],    [i64], elimDeltaTicksSpec,   true⟩
  , ⟨"kissat_lcg_next",         [i64],           [i64], lcgNextSpec,          true⟩
  , ⟨"kissat_ext_get64",        [i64, i64],      [i64], extGet64Spec,         true⟩
  , ⟨"kissat_ext_set64",        [i64, i64, i64], [],    extSet64Spec,         true⟩
  , ⟨"kissat_dec_clause_count", [i64, i32],      [],    decClauseCountSpec,   true⟩
  , ⟨"kissat_mark_added_literal",[i64, i32],     [],    markAddedLiteralSpec, true⟩
  , ⟨"kissat_mode_state_init",  [i64],           [],    modeStateInitSpec,    true⟩
  , ⟨"kissat_swap_averages",    [i64, i64, i64], [],    swapAveragesSpec,     true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Limits

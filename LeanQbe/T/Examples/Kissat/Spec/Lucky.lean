/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Canonical Upward-Only Specification Module for `Lucky` (`Spec.Lucky`)

Coalesced specification module defining `Lucky` contracts and `specs` matching
`Src.Lucky.fns` 1-to-1 (`0` `Src.*` / `Proof.*` imports, `1` protected-caller projection).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lucky

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-! ## 1. Small-Footprint Helpers for `kissat_lucky_order` (`3` Arrays) -/

/-- Exact `3`-array spatial footprint of `kissat_lucky_order(h)`: read-only `FullHdr` and
`extend_stk`, mutable `tarjan_reach` and `tarjan_mark`. -/
abbrev LuckyOrderMem (hp : BitVec 64) (h : FullHdr)
    (ord tmk ext : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach ord ⋆
    array (t := i32) h.tarjan_mark tmk ⋆ array (t := i32) h.extend_stk ext

/-- Minimal `3`-array capacity and length bounds required by `kissat_lucky_order(h)`.
Note `h.extend_len` is checked dynamically against `h.extend_cap` in C0 and need not be bounded. -/
structure LuckyOrderOk (h : FullHdr) (ord tmk ext : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  ord_len : h.max_vars.toNat ≤ ord.length
  ord_lt : ord.length < 2 ^ 62
  tmk_len : h.max_vars.toNat ≤ tmk.length
  tmk_lt : tmk.length < 2 ^ 62
  ext_len : h.extend_cap.toNat ≤ ext.length
  ext_lt : ext.length < 2 ^ 62

/-! ## 2. Small-Footprint Helpers for `kissat_lucky_polar` (`5` Read-Only Arrays) -/

/-- Exact `5`-array read-only spatial footprint of `kissat_lucky_polar(h)`: `FullHdr`, `values`,
`flags`, `arena`, `watch_vec`, and `watch_stk`. -/
abbrev LuckyPolarMem (hp : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl ar wvec wstk : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk

/-- Minimal `5`-array capacity and length bounds required by `kissat_lucky_polar(h)` (including
`ArenaOk h ar` for its `kissat_arena_next` callee). -/
structure LuckyPolarOk (h : FullHdr) (vals : List (BitVec 8))
    (fl ar wvec wstk : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  fl_len : fl.length = h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat

/-! ## 3. Wide `ArrSet` Footprint (`luckyArrays`, `38` Arrays + `M6HdrExt`) -/

/-- Exact `38`-array transitive footprint of `kissat_lucky_scan` and `kissat_lucky`
(`learnClauseArrays` + `Analyze` arrays `.mark`/`.min_clr`/`.repr`/`.shrink_stk` + `Lucky`
ordering arrays `.tarjan_mark`/`.tarjan_reach`; frames `.min_stk`, `.walk_vals`, `.sim_sig`, and
`.glue_used`). -/
@[expose] def luckyArrays : List ArrayFieldTag :=
  learnClauseArrays ++ [.mark, .min_clr, .repr, .shrink_stk, .tarjan_mark, .tarjan_reach]

/-- Spatial footprint of `kissat_lucky_scan` and `kissat_lucky`: `FullHdr`, `2,304`-byte
`M6HdrExt` prefix, and the `37` arrays in `luckyArrays`. -/
abbrev LuckyMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h luckyArrays vs

/-! ## 4. Shared Lengths & Sparse CDCL Invariants over `luckyArrays` -/

/-- All variable marks `mark[0 ..< h.max_vars)` are cleared to `0#8`. -/
@[expose] def MarkZero (h : FullHdr) (mrk : List (BitVec 8)) : Prop :=
  ∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8

/-- Capacity and array-length bounds for all `37` arrays owned by `kissat_lucky_scan` and
`kissat_lucky` (extends `LearnClauseLengthsOk` with `min_clr_len_le` and the `6` additional
arrays). -/
structure LuckyLengthsOk (h : FullHdr) (vs : ArrVals) : Prop extends
    LearnClauseLengthsOk h vs where
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mark_len : vs.mark.length = h.max_vars.toNat
  min_clr_len_arr : vs.min_clr.length = h.max_vars.toNat
  repr_len : vs.repr.length = 2 * h.max_vars.toNat
  shrink_stk_len : vs.shrink_stk.length = h.max_vars.toNat
  tarjan_mark_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat
  tarjan_reach_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat

/-- Complete witnessed sparse-mode invariant over `luckyArrays` + `M6HdrExt`. -/
structure LuckySparseInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : LuckyLengthsOk h vs
  core : ReduceSparseCoreInvW F0 F_cur h vs
  first_red_ok : FirstReducibleOk h vs.arena
  frame_dec_ok : FrameDecOk h vs.frame_dec
  mark_zero : MarkZero h vs.mark
  lit_mark_zero : LitMarkZero h vs.lit_mark

/-- Existentially witnessed sparse-mode invariant over `luckyArrays` + `M6HdrExt`. -/
@[expose] def LuckySparseInv (F0 : CNF Nat) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop :=
  ∃ F_cur, LuckySparseInvW F0 F_cur hp h ext vs

/-! ## 5. Factored Postcondition Packages (`LuckyScanPost`, `LuckyPost`) -/

/-- Postcondition package for `kissat_lucky_scan(h, pos_mode, fwd)` over `luckyArrays` +
`M6HdrExt` (`0`/`2`: inconclusive at level `0` with `LuckySparseInv`, `10`: candidate model ready
for extend with `h'.extend_len ≤ h'.extend_cap` via `lengths`, `20`: `F0.Unsat`). -/
structure LuckyScanPost (F0 : CNF Nat) (hp : BitVec 64) (h h' : FullHdr)
    (ext' : List (BitVec 64)) (vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  m6 : M6Geom hp ext'
  lengths : LuckyLengthsOk h' vs'
  ret_cases : r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  unsat_of_20 : r = 20#64 → F0.Unsat
  on_02 : r = 0#64 ∨ r = 2#64 → LuckySparseInv F0 hp h' ext' vs' ∧ h'.cur_level = 0#64

/-- Postcondition package for top-level `kissat_lucky(h)` over `luckyArrays` + `M6HdrExt`:
extends `LuckyScanPost` with `probing = 0#64`. -/
structure LuckyPost (F0 : CNF Nat) (hp : BitVec 64) (h h' : FullHdr)
    (ext' : List (BitVec 64)) (vs' : ArrVals) (r : BitVec 64) : Prop extends
    LuckyScanPost F0 hp h h' ext' vs' r where
  probing_zero : h'.probing = 0#64

/-- Small-footprint (`ArrSet`-framed, `37` arrays + `M6HdrExt`) specification of top-level
`kissat_lucky(h)`: full lucky-assignment pass from any entry decision level (clears
`probing = 0#64`; `0`/`2`: level-`0` `LuckySparseInv`, `10`: extend-ready, `20`: `F0.Unsat`),
framing `min_stk`, `walk_vals`, `sim_sig`, and `glue_used`. -/
@[expose] def luckySpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      LuckySparseInv F0 hp h ext vs ∧
      (LuckyMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        LuckyPost F0 hp h h' ext' vs' r →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `3`-array specification of `kissat_lucky_order(h)`: collects up to
`h.cur_vars` variable indices into `tarjan_reach` (replaying any `extend_stk` permutation and
compaction blocks using `tarjan_mark` as scratch), leaving `FullHdr` and `extend_stk` untouched. -/
@[expose] def luckyOrderSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ord tmk ext : List (BitVec 32)) (R : Mem 64 → Prop),
      LuckyOrderOk h ord tmk ext ∧
      (LuckyOrderMem hp h ord tmk ext ⋆ R) m ∧
      ∀ (n : BitVec 64) (ord' tmk' : List (BitVec 32)) (m' : Mem 64),
        ord'.length = ord.length →
        tmk'.length = tmk.length →
        n.toNat ≤ h.cur_vars.toNat →
        (LuckyOrderMem hp h ord' tmk' ext ⋆ R) m' →
        Q (n, ()) m'

/-- Small-footprint (`ArrSet`-framed, `37` arrays + `M6HdrExt`) specification of
`kissat_lucky_scan(h, pos_mode, fwd)`: single lucky-assignment trial scan from level `0`
(`0`/`2`: inconclusive at level `0`, `10`: candidate model ready for extend, `20`: `F0.Unsat`),
framing `min_stk`, `walk_vals`, `sim_sig`, and `glue_used`. -/
@[expose] def luckyScanSpec : Spec [i64, .bool, .bool] [i64] :=
  fun (hp, _pos_mode, _fwd, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      LuckySparseInv F0 hp h ext vs ∧
      h.cur_level = 0#64 ∧
      (LuckyMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        LuckyScanPost F0 hp h h' ext' vs' r →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `5`-array read-only specification of `kissat_lucky_polar(h)`: Horn / polarity
quick check over `arena` and binary watches returning `0#64`, `1#64`, or `2#64` without modifying
memory. -/
@[expose] def luckyPolarSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl ar wvec wstk : List (BitVec 32))
      (R : Mem 64 → Prop),
      LuckyPolarOk h vals fl ar wvec wstk ∧
      (LuckyPolarMem hp h vals fl ar wvec wstk ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        Q (r, ()) m

/-- Canonical `4`-row `SpecEntry` table matching `Src.Lucky.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_lucky_order", [i64], [i64], luckyOrderSpec, true⟩
  , ⟨"kissat_lucky_scan", [i64, .bool, .bool], [i64], luckyScanSpec, true⟩
  , ⟨"kissat_lucky_polar", [i64], [i64], luckyPolarSpec, true⟩
  , ⟨"kissat_lucky", [i64], [i64], luckySpec, true⟩ ]

theorem has_kissat_lucky {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_lucky" luckySpec :=
  Env.Sat.has h (List.mem_of_getElem? (rfl : specs[3]? = some _)) (fun _ _ _ _ _ h => h)

end LeanQbe.T.Examples.Kissat.Spec.Lucky

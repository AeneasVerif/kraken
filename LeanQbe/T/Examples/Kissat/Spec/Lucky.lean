/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky.Base
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Logic.CanonicalEnv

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
  Env.Sat.has h (List.mem_of_getElem? (rfl : specs[3]? = some _)) luckySpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Lucky

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_extract_binaries`
(`Spec.Congruence.kissat_congruence_extract_binaries`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`13` arrays) specification of
`kissat_congruence_extract_binaries(h, tick_lim)`. -/
@[expose] def congExtractBinariesSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      ArrLensOk h congExtractBinsArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congExtractBinsArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        vs'.arena = vs.arena → vs'.frame_trail = vs.frame_trail →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence

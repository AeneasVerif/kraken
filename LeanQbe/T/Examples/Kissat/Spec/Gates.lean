/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Gates` (`Spec.Gates`)

Coalesced specification module defining `Gates` contracts and `specs` matching
`Src.Gates.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Minimal-footprint contract for `kissat_find_equivalence_gate_dir(h, np, nn, swap)`.
Reads `values`, reads/restores `lit_mark` (`LitMarkClear`), and writes at most
`scratch_buf[4002 .. 4132)`. -/
@[expose] def findEquivalenceGateDirSpec : Spec [i64, i32, i32, .bool] [.bool] :=
  fun (hp, np, nn, _swap, ()) m Q _ =>
    ∃ (h : FullHdr) (vals lm : List (BitVec 8)) (scr : List (BitVec 32))
      (nv : Nat) (R : Mem 64 → Prop),
      2 * nv ≤ vals.length ∧ 2 * nv ≤ lm.length ∧ LitMarkClear lm ∧
      gatesM8.capMin ≤ scr.length ∧
      np.toNat ≤ gatesM8.half ∧ nn.toNat ≤ gatesM8.half ∧
      (∀ i < np.toNat, GateBinEntryOk nv (scr[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat, GateBinEntryOk nv (scr[gatesM8.half + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        lm'.length = lm.length → LitMarkClear lm' →
        ScrFrame scr scr' gatesM8.winLo gatesM8.winHi →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint read-only specification of `kissat_eliminate_variable_score(h, v)`:
computes the BVE heap priority key for variable `v` without mutating memory (reading `work_stk2`
when `h.ant_sz = 1#64` and `kissat_count_watches` otherwise). -/
@[expose] def eliminateVariableScoreSpec : Spec [i64, i32] [i64] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk qs : List (BitVec 32)) (sc : List (BitVec 64))
      (ws2 : Option (List (BitVec 32))) (R : Mem 64 → Prop),
      BveVarScoreOk h wvec wstk qs sc ∧
      BveOccOk h ws2 ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
        array64 h.score sc ⋆ bveOccFrame h ws2 ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

/-- Small-footprint `2`-array specification of `kissat_elim_heap_up(h, hlen, v)`:
bubbles variable `v` upward in the BVE max-heap stored in `work_stk1` (keyed by `sim_sig`),
updating only `work_stk1` while preserving its length `2 * h.max_vars`. -/
@[expose] def elimHeapUpSpec : Spec [i64, i64, i32] [] :=
  fun (hp, _hlen, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (ws1 : List (BitVec 32)) (ss : List (BitVec 64)) (R : Mem 64 → Prop),
      BveHeapOk h ws1 ss ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆ array64 h.sim_sig ss ⋆ R) m' →
        Q () m'

/-- Small-footprint `2`-array specification of `kissat_elim_heap_down(h, hlen, v)`:
sifts variable `v` downward in the BVE max-heap stored in `work_stk1` (keyed by `sim_sig`),
updating only `work_stk1` while preserving its length `2 * h.max_vars`. -/
@[expose] def elimHeapDownSpec : Spec [i64, i64, i32] [] :=
  fun (hp, _hlen, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (ws1 : List (BitVec 32)) (ss : List (BitVec 64)) (R : Mem 64 → Prop),
      BveHeapOk h ws1 ss ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆ array64 h.sim_sig ss ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_elim_heap_push(h, hlen, v)`:
recomputes variable `v`'s priority key into `sim_sig`, inserts or repositions `v` in `work_stk1`,
and returns the updated heap length `hlen' ≤ h.cur_vars` (whenever `hlen ≤ h.cur_vars`). -/
@[expose] def elimHeapPushSpec : Spec [i64, i64, i32] [i64] :=
  fun (hp, hlen, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk qs ws1 : List (BitVec 32)) (sc ss : List (BitVec 64))
      (ws2 : Option (List (BitVec 32))) (R : Mem 64 → Prop),
      BveHeapPushOk h wvec wstk qs ws1 sc ss ∧
      BveOccOk h ws2 ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
        array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array64 h.sim_sig ss ⋆ bveOccFrame h ws2 ⋆ R) m ∧
      ∀ (hlen' : BitVec 64) (ws1' : List (BitVec 32)) (ss' : List (BitVec 64)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        ss'.length = h.max_vars.toNat →
        (hlen.toNat ≤ h.cur_vars.toNat → hlen'.toNat ≤ h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
          array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
          array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1' ⋆
          array64 h.sim_sig ss' ⋆ bveOccFrame h ws2 ⋆ R) m' →
        Q (hlen', ()) m'

/-- Small-footprint `ArrSet` (`10`-array) contract for `kissat_bve_elim_clause(h, cr, except_lit)`:
marks `arena[cr]` with `PH_GARB`, updates `arena_garbage`, `num_irred` / `num_redundant`, sets
`FL_ELIM_C` in `flags`, and pushes active unassigned neighbor variables onto the BVE heap. -/
@[expose] def bveElimClauseSpec : Spec [i64, i32, i32] [] :=
  fun (hp, cr, _except_lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      GatesBveBounds h ∧ ArrLensOk h bveElimClauseArrs vs ∧
      GateClauseOk vs.arena h.cur_vars.toNat cr.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → ArrLensOk h' bveElimClauseArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (fun i => i = cr.toNat) vs.arena vs'.arena →
        ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`11`-array) contract for `kissat_find_and_gate(h, lit, lit_n, opp_n)`.
Reads/restores `lit_mark` (`LitMarkClear`), may mark level-0 satisfied irredundant clauses garbage
via `kissat_bve_elim_clause`, and writes at most `scratch_buf[4002 .. 4132)` and
`scratch_buf[4133]`. -/
@[expose] def findAndGateSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, lit, lit_n, opp_n, ()) m Q _ =>
    let lit_off : Nat := if (lit &&& 1#32) ≠ 0#32 then gatesM8.half else 0
    let opp_off : Nat := if (lit &&& 1#32) ≠ 0#32 then 0 else gatesM8.half
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      GatesBveBounds h ∧ gatesM8.capMin ≤ h.scratch_cap.toNat ∧
      ArrLensOk h bveGateM8Arrs vs ∧
      LitMarkClear vs.lit_mark ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      lit_n.toNat ≤ gatesM8.half ∧ opp_n.toNat ≤ gatesM8.half ∧
      (∀ i < lit_n.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[lit_off + i]?.getD 0#32)) ∧
      (∀ j < opp_n.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[opp_off + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveGateM8Arrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → ArrLensOk h' bveGateM8Arrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        LitMarkClear vs'.lit_mark →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf lit_off lit_n.toNat)
          vs.arena vs'.arena →
        vs'.scratch_buf.length = vs.scratch_buf.length →
        (∀ i < vs.scratch_buf.length,
          (i < gatesM8.winLo ∨ (gatesM8.winHi ≤ i ∧ i ≠ bveHeapIdx h)) →
          vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveGateM8Arrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`10`-array) contract for
`kissat_bve_get_ternary_clause(h, v_lit, cr, out_off)`: extracts non-pivot unassigned literals into
`scratch_buf[out_off ..< out_off + 2)` and may eliminate `cr` via `kissat_bve_elim_clause` if
satisfied at level 0. -/
@[expose] def bveGetTernaryClauseSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, _v_lit, cr, out_off, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      GatesBveBounds h ∧ ArrLensOk h bveElimClauseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      out_off.toNat + 2 ≤ h.scratch_cap.toNat ∧ out_off.toNat + 2 ≤ 2 ^ 32 ∧
      bveHeapIdx h ≠ out_off.toNat ∧ bveHeapIdx h ≠ out_off.toNat + 1 ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → ArrLensOk h' bveElimClauseArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (fun i => i = cr.toNat) vs.arena vs'.arena →
        vs'.scratch_buf.length = vs.scratch_buf.length →
        (∀ i < vs.scratch_buf.length,
          (i < out_off.toNat ∨ out_off.toNat + 2 ≤ i) → i ≠ bveHeapIdx h →
          vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`10`-array) contract for
`kissat_match_ternary_clause(h, opp_lit, x, y, opp_off, opp_n)`. May mark level-0 satisfied
clauses garbage via `kissat_bve_elim_clause` and writes at most `scratch_buf[4132 .. 4134)`. -/
@[expose] def matchTernaryClauseSpec : Spec [i64, i32, i32, i32, i32, i32] [i32] :=
  fun (hp, _opp_lit, _x, _y, opp_off, opp_n, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      GatesBveBounds h ∧ gatesM8.capMin ≤ h.scratch_cap.toNat ∧
      ArrLensOk h bveElimClauseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      opp_off.toNat + opp_n.toNat ≤ gatesM8.winLo ∧ opp_n.toNat ≤ gatesM8.half ∧
      (∀ j < opp_n.toNat,
        GateHdrEntryOk vs.arena (vs.scratch_buf[opp_off.toNat + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → ArrLensOk h' bveElimClauseArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
          vs.arena vs'.arena →
        ScrFrame vs.scratch_buf vs'.scratch_buf 4132 4134 →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`10`-array) contract for
`kissat_find_ite_gate_side(h, v, np, nn, neg)`. May mark level-0 satisfied clauses garbage via
`kissat_bve_elim_clause` and writes at most `scratch_buf[4002 .. 4138)`. -/
@[expose] def findIteGateSideSpec : Spec [i64, i32, i32, i32, .bool] [.bool] :=
  fun (hp, v, np, nn, _neg, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      GatesBveBounds h ∧ gatesM8Ite.capMin ≤ h.scratch_cap.toNat ∧
      ArrLensOk h bveElimClauseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      v.toNat < h.cur_vars.toNat ∧
      np.toNat ≤ gatesM8Ite.half ∧ nn.toNat ≤ gatesM8Ite.half ∧
      (∀ i < np.toNat,
        GateHdrEntryOk vs.arena (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateHdrEntryOk vs.arena
          (vs.scratch_buf[gatesM8Ite.half + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → ArrLensOk h' bveElimClauseArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat)
          vs.arena vs'.arena →
        ScrFrame vs.scratch_buf vs'.scratch_buf gatesM8Ite.winLo gatesM8Ite.winHi →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Canonical `10`-row `SpecEntry` table matching `Src.Gates.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool],
      findEquivalenceGateDirSpec, true⟩
  , ⟨"kissat_eliminate_variable_score", [i64, i32], [i64],
      eliminateVariableScoreSpec, true⟩
  , ⟨"kissat_elim_heap_up", [i64, i64, i32], [],
      elimHeapUpSpec, true⟩
  , ⟨"kissat_elim_heap_down", [i64, i64, i32], [],
      elimHeapDownSpec, true⟩
  , ⟨"kissat_elim_heap_push", [i64, i64, i32], [i64],
      elimHeapPushSpec, true⟩
  , ⟨"kissat_bve_elim_clause", [i64, i32, i32], [],
      bveElimClauseSpec, true⟩
  , ⟨"kissat_find_and_gate", [i64, i32, i32, i32], [.bool],
      findAndGateSpec, true⟩
  , ⟨"kissat_bve_get_ternary_clause", [i64, i32, i32, i32], [.bool],
      bveGetTernaryClauseSpec, true⟩
  , ⟨"kissat_match_ternary_clause", [i64, i32, i32, i32, i32, i32], [i32],
      matchTernaryClauseSpec, true⟩
  , ⟨"kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool],
      findIteGateSideSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Gates

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts2
public import LeanQbe.T.Logic.C0Agrees
public import Kraken.Mem
public import Kraken.Separation

/-!
# Kissat `D-Full` Per-Function UNSAT-Only `Spec` Contracts (`Full2` tail, `Full3` & `Full`, 82 fns)

Defines exact UNSAT-only `Spec` contracts for the `14` decision/walk/rephase/restart/extend
functions of `full2_fns`, all `31` functions in `full3_fns`, and all `37` functions in `full4_fns`
prior to `kissat_solve_bytes` (`82` functions total; zero SAT/model-reconstruction proofs):
1. Decision, warmup, WalkSAT, rephase, restart, and extend helpers (`14` fns).
2. Binary/unit/watch helpers & lucky phases (`9` fns: `kissat_has_binary` .. `full_lucky`).
3. Failed-literal probing, HBR, transitive reduction, vivification (`14` fns).
4. Tarjan SCC equivalent-literal substitution & dense/sparse mode switching (`8` fns).
5. Congruence closure, kitten SAT sweeping, forward subsumption/strengthening, BVE/BCE, BVA
   factoring, and top-level inprocessing/CDCL orchestrators (`37` fns).
-/

set_option autoImplicit false


public section

namespace LeanQbe.T.Examples.Kissat.Proof.Spec

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat
open Kraken.Bedrock2.Test

/-! ## 1. Auxiliary predicates & active `Full2` decision / restart / extend specs -/

/-- Semantic literal-equivalence representative invariant for Tarjan SCC / substitution /
congruence (`kissat_determine_representatives`, `full_subst_*`, `full_cong_*`). -/
@[expose] def FullReprEquiv (F_cur : List (List Nat)) (s : FullState) : Prop :=
  ∀ l < 2 * s.core.cur_vars,
    let r := (s.core.repr[l]?.getD 0#32).toNat
    r < 2 * s.core.cur_vars ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l, r ^^^ 1]) ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1, r])

/-- Union-find parent monotonicity (`repr[l] ≤ l`) on `0 ..< nlits` (`FullCongSpecs`). -/
@[expose] def FullCongReprWf (nlits : Nat) (repr : List (BitVec 32)) : Prop :=
  nlits ≤ repr.length ∧ ∀ l < nlits, (repr[l]?.getD 0#32).toNat ≤ l

/-- Semantic union-find invariant: parent monotonicity plus `F_cur ⊨ (l ↔ repr[l])`. -/
@[expose]
def FullCongReprInv (F_cur : List (List Nat)) (nlits : Nat) (repr : List (BitVec 32)) : Prop :=
  FullCongReprWf nlits repr ∧
  ∀ l < nlits, LitEquiv (cnfOfClauses F_cur) l (repr[l]?.getD 0#32).toNat

@[expose] def fullRestartDueSpec : Spec [i64] [i64] :=
  SafetySlice.spec fullSafetySlice
    (fun c (h, ()) _ => h = c.hdr)
    (fun _ _ (r, ()) s s' => (r = 0#64 ∨ r = 1#64) ∧ FullExtScratchPres s s')

@[expose] def fullRestartSpec : Spec [i64] [] := fun (h, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ FullCoreInv c F0 s ∧ (FullMem c s ⋆ R) m ∧
    ∀ vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m',
      let s' : FullState :=
        { core := { s.core with vals := vals', lvl := lvl', rsns := rsns', trl := trl',
                                trail_pos := tp', trail_end := te', propagated := prop',
                                cur_level := cl', unassigned := unass' }
          scratch := sc' }
      FullCoreInv c F0 s' → cl' ≤ s.core.cur_level → FullExtScratchPres s s' →
      (FullMem c s' ⋆ R) m' → Q () m'

@[expose] def fullExtendPush2Spec : Spec [i64, i32, i32] [.bool] :=
  SafetySlice.spec fullSafetySlice
    (fun c (h, _blk, _ot, ()) s => h = c.hdr ∧ s.scratch.extend_len ≤ c.extend_cap)
    (fun c _ _ s s' =>
      s'.scratch.last_learned = s.scratch.last_learned ∧ s'.scratch.extend_len ≤ c.extend_cap ∧
      s'.scratch.scratch_buf = s.scratch.scratch_buf)

@[expose] def fullExtendPushClSpec : Spec [i64, i32, i32] [.bool] :=
  SafetySlice.spec fullSafetySlice
    (fun c (h, _blk, _cref, ()) s => h = c.hdr ∧ s.scratch.extend_len ≤ c.extend_cap)
    (fun c _ _ s s' =>
      s'.scratch.last_learned = s.scratch.last_learned ∧ s'.scratch.extend_len ≤ c.extend_cap ∧
      s'.scratch.scratch_buf = s.scratch.scratch_buf)

@[expose] def fullExtendSpec : Spec [i64] [] :=
  SafetySlice.spec fullExtendSlice
    (fun c (h, ()) s => h = c.hdr ∧ s.scratch.extend_len ≤ c.extend_cap)
    (fun _ _ _ _ _ => True)

/-- Partial representative soundness (`FullSccSpecs.PartialReprInv`). -/
@[expose] def FullPartialReprInv (F_cur : List (List Nat)) (k : FullCoreState) : Prop :=
  ∀ l < 2 * k.cur_vars, let rv := k.repr[l]?.getD 0xFFFFFFFF#32
    rv ≠ 0xFFFFFFFF#32 → rv.toNat < 2 * k.cur_vars ∧ LitEquiv (cnfOfClauses F_cur) l rv.toNat

/-- Soundness of collected SCC units in `shrink_stk[0 ..< n)` (`FullSccSpecs.UnitsSoundInv`). -/
@[expose] def FullUnitsSoundInv (F_cur : List (List Nat)) (s : FullState) (n : Nat) : Prop :=
  ∀ i < n, let u := (s.scratch.shrink_stk[i]?.getD 0#32).toNat
    u < 2 * s.core.cur_vars ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [u])

/-- Frame mask of `kissat_tarjan_pop_scc` (`FullSccSpecs.popSccMask`). -/
@[expose] def fullPopSccMask (s : FullState) : FullState :=
  { s with
    core := { s.core with repr := [], tmp_cnt := 0, inconsistent := 0#64 }
    scratch := { s.scratch with tarjan_reach := [], shrink_stk := [], res_sz := 0#64 } }

/-- Valid extracted gate (AND `tag=0`, XOR `tag=1`, or ITE `tag=2`) in `scr` (`FullCongSpecs`). -/
@[expose] def FullCongGateAt (F_cur : List (List Nat)) (cur_vars : Nat) (scr : List (BitVec 32))
    (g_len g : Nat) : Prop :=
  ∃ (lhs mword : BitVec 32),
    scr[g]? = some lhs ∧ scr[g + 1]? = some mword ∧
    lhs.toNat < 2 * cur_vars ∧
    let tag := (mword >>> 28).toNat
    let arity := (mword &&& 0xFF#32).toNat
    g + 2 + arity ≤ g_len ∧ arity ≤ cur_vars ∧ arity ≤ 8 ∧
    (∀ k < arity, ∃ r : BitVec 32, scr[g + 2 + k]? = some r ∧ r.toNat < 2 * cur_vars) ∧
    ((tag = 0 ∧ 2 ≤ arity ∧
        AndGateDef (cnfOfClauses F_cur) lhs.toNat
          (((scr.drop (g + 2)).take arity).map BitVec.toNat)) ∨
     (tag = 1 ∧ arity = 2 ∧
        XorGateDef (cnfOfClauses F_cur) lhs.toNat
          (scr[g + 2]?.getD 0#32).toNat (scr[g + 3]?.getD 0#32).toNat) ∨
     (tag = 2 ∧ arity = 3 ∧
        IteGateDef (cnfOfClauses F_cur) lhs.toNat
          (scr[g + 2]?.getD 0#32).toNat (scr[g + 3]?.getD 0#32).toNat
          (scr[g + 4]?.getD 0#32).toNat))

/-- Contiguous sequence of valid gates in `scr[g ..< g_len)` (`FullCongSpecs.GateSeqOk`). -/
inductive FullCongGateSeqOk (F_cur : List (List Nat)) (cur_vars : Nat) (scr : List (BitVec 32))
    (g_len : Nat) : Nat → Prop where
  | done : FullCongGateSeqOk F_cur cur_vars scr g_len g_len
  | step {g : Nat} (hg : FullCongGateAt F_cur cur_vars scr g_len g) :
      FullCongGateSeqOk F_cur cur_vars scr g_len
        (g + 2 + ((scr[g + 1]?.getD 0#32) &&& 0xFF#32).toNat) →
      FullCongGateSeqOk F_cur cur_vars scr g_len g

/-- Valid collected occurrence entry in `full_bve_collect` for `lit`. -/
@[expose]
def FullBveEntryOkW (F_cur : List (List Nat)) (s : FullState) (lit : Nat) (w : BitVec 32) : Prop :=
  if (w &&& 0x80000000#32) ≠ 0#32 then
    let ot := (w &&& 0x7FFFFFFF#32).toNat
    ot < 2 * s.core.cur_vars ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, ot])
  else
    w.toNat ∈ fullArenaClauseRefs s ∧ fullArenaClauseGarb s w.toNat = false

/-- Weak structural BVE occurrence entry preserved across `PH_GARB` marking & binary deletion. -/
@[expose] def FullBveWeakItemOk (k : FullCoreState) (w : BitVec 32) : Prop :=
  if (w &&& 0x80000000#32) ≠ 0#32 then
    (w &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars
  else
    w.toNat ∈ fullArenaClauseRefsCore k

/-- Serialized entailed resolvent buffer `[sz, l_0, ..., l_{sz-1}, ...]` in `scratch_buf`. -/
inductive FullResBufOkW (F_cur : List (List Nat)) (s : FullState) (r_end : Nat) : Nat → Prop where
  | nil : FullResBufOkW F_cur s r_end r_end
  | cons {p sz : Nat} :
      p + 1 + sz ≤ r_end →
      (s.scratch.scratch_buf[p]?.getD 0#32).toNat = sz →
      (∀ k < sz, (s.scratch.scratch_buf[p + 1 + k]?.getD 0#32).toNat < 2 * s.core.cur_vars) →
      ((List.range sz).map fun k =>
        (s.scratch.scratch_buf[p + 1 + k]?.getD 0#32).toNat / 2).Nodup →
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((List.range sz).map fun k =>
        (s.scratch.scratch_buf[p + 1 + k]?.getD 0#32).toNat)) →
      FullResBufOkW F_cur s r_end (p + 1 + sz) →
      FullResBufOkW F_cur s r_end p

/-! ## 2. `Full3` binary/unit/watch helpers & lucky phases (`9` fns) -/

@[expose] def fullHasBinSpec : Spec [i64, i32, i32] [.bool] := fun (h, a, b, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧
    (∃ oom0, FullWitnessInv c F0 F_cur { s.core with oom := oom0 }) ∧ (FullMem c s ⋆ R) m ∧
    ∀ ok : Bool,
      (ok = true → a.toNat < 2 * s.core.cur_vars ∧ b.toNat < 2 * s.core.cur_vars ∧
        a ≠ b ∧ a ≠ (b ^^^ 1#32) ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) →
      Q (ok, ()) m

@[expose] def fullAddBinSpec : Spec [i64, i32, i32] [i64] := fun (h, a, b, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧
    (∃ oom0, (s.core.oom ≠ 0#64 → oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur { s.core with oom := oom0 }) ∧
    s.core.cur_level = 0 ∧
    (a.toNat < 2 * s.core.cur_vars → b.toNat < 2 * s.core.cur_vars →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) ∧
    (FullMem c s ⋆ R) m ∧
    ∀ r vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec' wstk' wlen' wu' nb' oom' inc'
      phases' wsort' m',
      let s' : FullState :=
        { s with
          core := { s.core with vals := vals', flags := flags', lvl := lvl', rsns := rsns',
                                trl := trl', trail_pos := tp', trail_end := te',
                                unassigned := unass', unflushed := unfl', wvec := wvec',
                                wstk := wstk', wlen := wlen', wusable := wu', num_binary := nb',
                                oom := oom', inconsistent := inc' }
          scratch := { s.scratch with phases := phases', wsort := wsort' } }
      s'.LengthsOk c →
      (∃ oom0', (oom' ≠ 0#64 → oom0' = oom') ∧
        FullWitnessInv c F0 F_cur { s'.core with oom := oom0' }) →
      (FullWitnessInv c F0 F_cur s.core → FullWitnessInv c F0 F_cur s'.core) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat ∧ inc' ≠ 0#64) →
      (r = 2#64 → oom' ≠ 0#64) →
      (FullMem c s' ⋆ R) m' → Q (r, ()) m'

@[expose] def fullDeleteBinSideSpec : Spec [i64, i32, i32] [] := fun (h, lit, _other, ()) m Q _ =>
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧
    (lit.toNat < 2 * s.core.cur_vars →
      fullWatchOff s lit.toNat + fullWatchSize s lit.toNat ≤ s.core.wlen) ∧
    (FullMem c s ⋆ R) m ∧
    ∀ wvec' wstk' wu' m',
      let s' : FullState :=
        { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
      s'.LengthsOk c →
      (lit.toNat < 2 * s.core.cur_vars →
        fullWatchOff s' lit.toNat = fullWatchOff s lit.toNat ∧
        fullWatchSize s' lit.toNat ≤ fullWatchSize s lit.toNat) →
      (∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
        fullWatchOff s' l = fullWatchOff s l ∧ fullWatchSize s' l = fullWatchSize s l) →
      (∀ idx < c.wcap,
        (lit.toNat < 2 * s.core.cur_vars →
          idx < fullWatchOff s lit.toNat ∨
          fullWatchOff s lit.toNat + fullWatchSize s lit.toNat ≤ idx) →
        wstk'[idx]? = s.core.wstk[idx]?) →
      (∀ F_cur,
        WatchSliceOk F_cur s.core lit.toNat (fullWatchOff s lit.toNat) (fullWatchSize s lit.toNat) →
        WatchSliceOk F_cur s'.core lit.toNat (fullWatchOff s' lit.toNat)
          (fullWatchSize s' lit.toNat)) →
      (∀ F_cur,
        DenseWatchSliceOk F_cur s.core lit.toNat (fullWatchOff s lit.toNat)
          (fullWatchSize s lit.toNat) →
        DenseWatchSliceOk F_cur s'.core lit.toNat (fullWatchOff s' lit.toNat)
          (fullWatchSize s' lit.toNat)) →
      (WatchStackLayout s.core → WatchStackLayout s'.core) →
      (∀ F_cur, ModeWatchesInv F_cur s.core → ModeWatchesInv F_cur s'.core) →
      (∀ F_cur,
        WatchSliceOk F_cur s.core lit.toNat (fullWatchOff s lit.toNat) (fullWatchSize s lit.toNat) →
        (watchLargePairs wstk' (fullWatchOff s' lit.toNat) (fullWatchSize s' lit.toNat)).Sublist
          (watchLargePairs s.core.wstk (fullWatchOff s lit.toNat) (fullWatchSize s lit.toNat))) →
      (FullMem c s' ⋆ R) m' → Q () m'

@[expose] def fullDeleteBinarySpec : Spec [i64, i32, i32] [] := fun (h, _a, _b, ()) m Q _ =>
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ WatchStackLayout s.core ∧ (FullMem c s ⋆ R) m ∧
    ∀ wvec' wstk' wu' nb' m',
      let s' : FullState :=
        { s with core := { s.core with wvec := wvec', wstk := wstk',
                                       wusable := wu', num_binary := nb' } }
      s'.LengthsOk c → WatchStackLayout s'.core →
      (∀ F_cur, ModeWatchesInv F_cur s.core → ModeWatchesInv F_cur s'.core) →
      (FullMem c s' ⋆ R) m' → Q () m'

@[expose] def fullSetInactiveSpec : Spec [i64, i32, i32] [] := fun (h, v, _flag, ()) m Q _ =>
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ (FullMem c s ⋆ R) m ∧
    if s.core.cur_vars ≤ v.toNat then
      Q () m
    else
      ∀ flags' unass' m',
        flags'.length = c.max_vars →
        let s' : FullState :=
          { s with core := { s.core with flags := flags', unassigned := unass' } }
        (FullMem c s' ⋆ R) m' → Q () m'

@[expose] def fullAddUnitSpec : Spec [i64, i32] [.bool] := fun (h, lit, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧
    (∃ oom0, (s.core.oom ≠ 0#64 ∨ s.core.cur_level ≠ 0 → oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur { s.core with oom := oom0 }) ∧
    (lit.toNat < 2 * s.core.cur_vars → (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
    (FullMem c s ⋆ R) m ∧
    ∀ (ok : Bool) vals' flags' lvl' rsns' trl' tp' te' prop' cl' unass' unfl' inc'
      phases' ta' ba' pt' pb' hp' ps' hl' qsi' qss' m',
      let s' : FullState :=
        { s with
          core := { s.core with vals := vals', flags := flags', lvl := lvl', rsns := rsns',
                                trl := trl', trail_pos := tp', trail_end := te',
                                propagated := prop', cur_level := cl', unassigned := unass',
                                unflushed := unfl', inconsistent := inc' }
          scratch := { s.scratch with phases := phases', target_assigned := ta',
                                      best_assigned := ba', phases_target := pt',
                                      phases_best := pb', heap := hp', pos := ps',
                                      heap_len := hl', q_search_idx := qsi',
                                      q_search_stamp := qss' } }
      s'.LengthsOk c →
      (∃ oom0', (s.core.oom ≠ 0#64 → oom0' = s.core.oom) ∧
        FullWitnessInv c F0 F_cur { s'.core with oom := oom0' }) →
      (FullWitnessInv c F0 F_cur s.core → FullWitnessInv c F0 F_cur s'.core) →
      cl' = 0 →
      (lit.toNat < 2 * s.core.cur_vars → ok = false → F0.Unsat ∧ inc' ≠ 0#64) →
      (ok = false → 2 * s.core.cur_vars ≤ lit.toNat ∨ (F0.Unsat ∧ inc' ≠ 0#64)) →
      (FullMem c s' ⋆ R) m' → Q (ok, ()) m'

/-! ## 3. Active `Full3` Tarjan SCC substitution specs -/

@[expose] def fullTarjanPopSccSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (h, root_lit, lit, mark_root, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState)
      (k0 : Nat) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ FullWitnessInv c F0 F_cur s.core ∧ s.core.inconsistent = 0#64 ∧
      root_lit.toNat < 2 * s.core.cur_vars ∧ lit.toNat < 2 * s.core.cur_vars ∧
      s.core.tmp_cnt ≤ 2 * s.core.cur_vars ∧ s.scratch.res_sz.toNat ≤ c.max_vars ∧
      k0 < s.core.tmp_cnt ∧ s.scratch.work_stk1[k0]?.getD 0#32 = lit ∧
      (∀ j, k0 < j → j < s.core.tmp_cnt → s.scratch.work_stk1[j]?.getD 0#32 ≠ lit) ∧
      (∀ j < s.core.tmp_cnt, (s.scratch.work_stk1[j]?.getD 0#32).toNat < 2 * s.core.cur_vars) ∧
      (∀ j, k0 ≤ j → j < s.core.tmp_cnt →
        LitEquiv (cnfOfClauses F_cur) (s.scratch.work_stk1[j]?.getD 0#32).toNat lit.toNat) ∧
      FullPartialReprInv F_cur s.core ∧ FullUnitsSoundInv F_cur s s.scratch.res_sz.toNat ∧
      (mark_root ≠ 0xFFFFFFFF#32 →
        (∀ j, k0 ≤ j → j < s.core.tmp_cnt →
          BinReach (cnfOfClauses F_cur) root_lit.toNat (s.scratch.work_stk1[j]?.getD 0#32).toNat) ∧
        (∀ l < 2 * s.core.cur_vars,
          mark_root.toNat ≤ (s.scratch.tarjan_mark[l]?.getD 0#32).toNat →
          BinReach (cnfOfClauses F_cur) root_lit.toNat l)) ∧
      (FullMem c s ⋆ R) m ∧
      ∀ (failed' : Bool) (s' : FullState) m',
        AgreesExcept fullPopSccMask s s' → s'.core.tmp_cnt = k0 →
        s'.LengthsOk c → FullWitnessInv c F0 F_cur s'.core → s'.scratch.res_sz.toNat ≤ c.max_vars →
        FullPartialReprInv F_cur s'.core → FullUnitsSoundInv F_cur s' s'.scratch.res_sz.toNat →
        (s'.core.inconsistent = 0#64 ∨ s'.core.inconsistent = 1#64) →
        (s'.core.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
        (s'.core.inconsistent = 0#64 →
          (∀ j, k0 ≤ j → j < s.core.tmp_cnt →
            let x := (s.scratch.work_stk1[j]?.getD 0#32).toNat
            s'.core.repr[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
            s'.scratch.tarjan_reach[x]?.getD 0#32 = 0xFFFFFFFF#32) ∧
          (∀ l < 2 * s.core.cur_vars,
            (∀ j, k0 ≤ j → j < s.core.tmp_cnt → (s.scratch.work_stk1[j]?.getD 0#32).toNat ≠ l) →
            s'.core.repr[l]? = s.core.repr[l]? ∧
            s'.scratch.tarjan_reach[l]? = s.scratch.tarjan_reach[l]?)) →
        (FullMem c s' ⋆ R) m' → Q (failed', ()) m'

@[expose] def fullTarjanSccSpec : Spec [i64] [i64] := fun (h, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ FullSparseInvW c F0 F_cur s ∧ s.core.cur_level = 0 ∧ (FullMem c s ⋆ R) m ∧
    ∀ r repr' tc' inc' tmk' trc' ws1' ws2' wsort' sstk' rsz' m',
      let s' : FullState :=
        { s with
          core := { s.core with repr := repr', tmp_cnt := tc', inconsistent := inc' }
          scratch := { s.scratch with tarjan_mark := tmk', tarjan_reach := trc',
                                      work_stk1 := ws1', work_stk2 := ws2', wsort := wsort',
                                      shrink_stk := sstk', res_sz := rsz' } }
      FullSparseInvW c F0 F_cur s' → r.toNat ≤ c.max_vars →
      (∀ k < r.toNat,
        (sstk'[k]?.getD 0#32).toNat < 2 * s.core.cur_vars ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [(sstk'[k]?.getD 0#32).toNat])) →
      (inc' = 0#64 → FullReprEquiv F_cur s') →
      (FullMem c s' ⋆ R) m' → Q (r, ()) m'

@[expose] def fullSubstRewriteBinsSpec : Spec [i64] [.bool] := fun (h, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ FullLitMarksClear c s ∧ FullArenaVarsNodup s ∧
      FullExtScratchOk c s ∧
    s.core.dense_mode = 0#64 ∧
    (∃ oom0, (s.core.oom ≠ 0#64 → oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur { s.core with oom := oom0 }) ∧
    s.core.cur_level = 0 ∧ FullReprEquiv F_cur s ∧
    (FullMem c s ⋆ R) m ∧
    ∀ (ok : Bool) s' m',
      s'.LengthsOk c → FullLitMarksClear c s' → FullArenaVarsNodup s' → FullExtScratchOk c s' →
      s'.core.dense_mode = 0#64 →
      (∃ oom0, (s'.core.oom ≠ 0#64 → oom0 = s'.core.oom) ∧
        FullWitnessInv c F0 F_cur { s'.core with oom := oom0 }) →
      s'.core.cur_level = 0 → s'.core.cur_vars = s.core.cur_vars →
      s'.core.fuel = s.core.fuel → FullReprEquiv F_cur s' → (ok = false → F0.Unsat) →
      (FullMem c s' ⋆ R) m' → Q (ok, ()) m'

@[expose] def fullSubstRewriteArSpec : Spec [i64] [.bool] := fun (h, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ FullLitMarksClear c s ∧ FullArenaVarsNodup s ∧
      FullExtScratchOk c s ∧
    s.core.dense_mode = 0#64 ∧
    (∃ oom0, (s.core.oom ≠ 0#64 → oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur { s.core with oom := oom0 }) ∧
    s.core.cur_level = 0 ∧ FullReprEquiv F_cur s ∧
    (FullMem c s ⋆ R) m ∧
    ∀ (ok : Bool) s' m',
      s'.LengthsOk c → FullLitMarksClear c s' → FullArenaVarsNodup s' → FullExtScratchOk c s' →
      s'.core.dense_mode = 0#64 →
      (∃ oom0, (s'.core.oom ≠ 0#64 → oom0 = s'.core.oom) ∧
        FullWitnessInv c F0 F_cur { s'.core with oom := oom0 }) →
      s'.core.cur_level = 0 → s'.core.cur_vars = s.core.cur_vars → s'.core.fuel = s.core.fuel →
      s'.scratch.extend_len ≤ c.extend_cap →
      (ok = false → F0.Unsat) → (FullMem c s' ⋆ R) m' → Q (ok, ()) m'

/-! ## 4. Active `Full` congruence closure specs -/

@[expose] def fullCongFindSpec : Spec [i64, i32] [i32] := fun (repr_ptr, l, ()) m Q _ =>
  ∃ (F_cur : List (List Nat)) (nlits : Nat) (repr : List (BitVec 32)) (R : Mem 64 → Prop),
    FullCongReprInv F_cur nlits repr ∧ l.toNat < nlits ∧
    (array (t := i32) repr_ptr repr ⋆ R) m ∧
    ∀ (r : BitVec 32) (repr' : List (BitVec 32)) (m' : Mem 64),
      repr'.length = repr.length → FullCongReprInv F_cur nlits repr' →
      r.toNat ≤ l.toNat → r.toNat < nlits → LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat →
      (array (t := i32) repr_ptr repr' ⋆ R) m' → Q (r, ()) m'

@[expose] def fullCongMergeSpec : Spec [i64, i32, i32] [.bool] := fun (h, a, b, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ FullWitnessInv c F0 F_cur s.core ∧
    FullLitMarksClear c s ∧ FullArenaVarsNodup s ∧ FullExtScratchOk c s ∧
    s.core.cur_level = 0 ∧ s.core.dense_mode ≠ 0#64 ∧
    FullCongReprInv F_cur (2 * s.core.cur_vars) s.core.repr ∧
    a.toNat < 2 * s.core.cur_vars ∧ b.toNat < 2 * s.core.cur_vars ∧
    LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat ∧ (FullMem c s ⋆ R) m ∧
    ∀ (ch : Bool) (s' : FullState) (m' : Mem 64),
      s'.LengthsOk c → FullWitnessInv c F0 F_cur s'.core →
      FullLitMarksClear c s' → FullArenaVarsNodup s' → FullExtScratchOk c s' →
      s'.core.cur_level = 0 → s'.core.dense_mode ≠ 0#64 →
      s'.core.cur_vars = s.core.cur_vars → s'.core.fuel = s.core.fuel →
      s'.core.arena = s.core.arena → s'.core.arena_len = s.core.arena_len →
      s'.core.tmp = s.core.tmp → s'.scratch.scratch_buf = s.scratch.scratch_buf →
      FullCongReprInv F_cur (2 * s'.core.cur_vars) s'.core.repr →
      (FullMem c s' ⋆ R) m' → Q (ch, ()) m'

@[expose]
def fullHasTernarySpec : Spec [i64, i32, i32, i32] [.bool] := fun (h, a, b, cl, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ FullWitnessInv c F0 F_cur s.core ∧
    FullArenaVarsNodup s ∧ s.core.cur_level = 0 ∧
    a.toNat < 2 * s.core.cur_vars ∧ (FullMem c s ⋆ R) m ∧
    ∀ ok : Bool,
      (ok = true → a ≠ b → a ≠ cl → b ≠ cl →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat])) →
      Q (ok, ()) m

@[expose] def fullSortU32Spec : Spec [i64, i32] [] := fun (arr_ptr, n, ()) m Q _ =>
  ∃ (arr : List (BitVec 32)) (R : Mem 64 → Prop),
    n.toNat ≤ arr.length ∧ (array (t := i32) arr_ptr arr ⋆ R) m ∧
    ∀ (arr' : List (BitVec 32)) (m' : Mem 64),
      arr'.length = arr.length → List.Perm (arr'.take n.toNat) (arr.take n.toNat) →
      (∀ k, n.toNat ≤ k → arr'[k]? = arr[k]?) →
      (array (t := i32) arr_ptr arr' ⋆ R) m' → Q () m'

@[expose] def fullCongEmitXorSpec : Spec [i64, i64, i32, i32, i32] [i64] :=
  fun (scr_ptr, g_len, x0, x1, x2, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (cur_vars : Nat) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      x0.toNat < 2 * cur_vars ∧ x1.toNat < 2 * cur_vars ∧ x2.toNat < 2 * cur_vars ∧
      2 ≤ cur_vars ∧ g_len.toNat + 4 ≤ scr.length ∧ scr.length < 2 ^ 32 ∧
      XorGateDef (cnfOfClauses F_cur) (litNeg x0.toNat) x1.toNat x2.toNat ∧
      FullCongGateSeqOk F_cur cur_vars scr g_len.toNat 0 ∧
      (array (t := i32) scr_ptr scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length → (∀ idx < g_len.toNat, scr'[idx]? = scr[idx]?) →
        FullCongGateSeqOk F_cur cur_vars scr' (g_len.toNat + 4) 0 →
        (array (t := i32) scr_ptr scr' ⋆ R) m' → Q (g_len + 4#64, ()) m'

@[expose] def fullCongTryXorIteSpec : Spec [i64, i32, i32, i32, i64, i64] [i64] :=
  fun (h, a, b, cl, g_len, g_cap, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ FullWitnessInv c F0 F_cur s.core ∧
      FullArenaVarsNodup s ∧ s.core.cur_level = 0 ∧
      a.toNat < 2 * s.core.cur_vars ∧ b.toNat < 2 * s.core.cur_vars ∧
      cl.toNat < 2 * s.core.cur_vars ∧
      a.toNat / 2 ≠ b.toNat / 2 ∧ a.toNat / 2 ≠ cl.toNat / 2 ∧ b.toNat / 2 ≠ cl.toNat / 2 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat]) ∧
      g_len.toNat + 5 ≤ g_cap.toNat ∧ g_cap.toNat ≤ c.scratch_cap ∧
      FullCongGateSeqOk F_cur s.core.cur_vars s.scratch.scratch_buf g_len.toNat 0 ∧
      (FullMem c s ⋆ R) m ∧
      ∀ (ret : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
        scr'.length = c.scratch_cap → g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        (∀ idx < g_len.toNat, scr'[idx]? = s.scratch.scratch_buf[idx]?) →
        FullCongGateSeqOk F_cur s.core.cur_vars scr' ret.toNat 0 →
        (FullMem c s' ⋆ R) m' → Q (ret, ()) m'

/-! ## 5. Active `Full` forward subsumption, BVE, & top-level specs -/

@[expose] def fullFwdDedupBinsSpec : Spec [i64] [.bool] := fun (h, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ FullDenseInvW c F0 F_cur s ∧ (FullMem c s ⋆ R) m ∧
    ∀ (ok : Bool) s' m',
      FullDenseInvW c F0 F_cur s' → s'.core.cur_vars = s.core.cur_vars →
      s'.core.fuel = s.core.fuel → (ok = false → F0.Unsat) →
      (FullMem c s' ⋆ R) m' → Q (ok, ()) m'

@[expose] def fullBveCollectSpec : Spec [i64, i32, i64, i32] [i32] :=
  fun (h, lit, out_ptr, cap, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (out_off : Nat)
      (R : Mem 64 → Prop),
      h = c.hdr ∧ FullDenseInvW c F0 F_cur s ∧ lit.toNat < 2 * s.core.cur_vars ∧
      out_ptr = c.pScratchBuf + BitVec.ofNat 64 (4 * out_off) ∧
      out_off + cap.toNat ≤ c.scratch_cap ∧ (FullMem c s ⋆ R) m ∧
      ∀ r scr' m',
        let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
        scr'.length = c.scratch_cap →
        (∀ i < c.scratch_cap, (i < out_off ∨ out_off + cap.toNat ≤ i) →
          scr'[i]? = s.scratch.scratch_buf[i]?) →
        (r = 0xFFFFFFFF#32 ∨ (r.toNat ≤ cap.toNat ∧
          ∀ i < r.toNat, FullBveEntryOkW F_cur s' lit.toNat (scr'[out_off + i]?.getD 0#32))) →
        (FullMem c s' ⋆ R) m' → Q (r, ()) m'

@[expose]
def fullBveResolvePairSpec : Spec [i64, i32, i32, i32] [.bool] := fun (h, v, pc, nc, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ FullDenseInvW c F0 F_cur s ∧ v.toNat < s.core.cur_vars ∧
    FullBveEntryOkW F_cur s (2 * v.toNat) pc ∧ FullBveEntryOkW F_cur s (2 * v.toNat + 1) nc ∧
    (FullMem c s ⋆ R) m ∧
    ∀ (ok : Bool) lm' tmp' tl' m',
      let s' : FullState :=
        { s with core := { s.core with lit_mark := lm', tmp := tmp', tmp_len := tl' } }
      FullDenseInvW c F0 F_cur s' → tl' ≤ s.core.cur_vars →
      (ok = true →
        (∀ k < tl', (tmp'[k]?.getD 0#32).toNat < 2 * s.core.cur_vars) ∧
        ((tmp'.take tl').map fun x => x.toNat / 2).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp'.take tl').map BitVec.toNat))) →
      (FullMem c s' ⋆ R) m' → Q (ok, ()) m'

@[expose] def fullBveExtNeedSpec : Spec [i64, i32, i32] [i64] := fun (h, off, cnt, ()) m Q _ =>
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ off.toNat + cnt.toNat ≤ c.scratch_cap ∧
    (∀ i < cnt.toNat,
      let w := s.scratch.scratch_buf[off.toNat + i]?.getD 0#32
      (w &&& 0x80000000#32) ≠ 0#32 ∨ w.toNat + 2 < c.arena_cap) ∧
    (FullMem c s ⋆ R) m ∧ ∀ r : BitVec 64, Q (r, ()) m

@[expose] def fullInitFreshVarSpec : Spec [i64, i32] [] := fun (h, fv, ()) m Q _ =>
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ fv.toNat < s.core.cur_vars ∧ (FullMem c s ⋆ R) m ∧
    ∀ vals' mrk' flags' lvl' rsns' wvec' unass' sc' m',
      let s' : FullState :=
        { s with
          core := { s.core with vals := vals', mrk := mrk', flags := flags', lvl := lvl',
                                rsns := rsns', wvec := wvec', unassigned := unass' }
          scratch := sc' }
      s'.LengthsOk c → FullExtScratchPres s s' → sc'.scratch_buf = s.scratch.scratch_buf →
      vals'[2 * fv.toNat]?.getD 1#8 = 0#8 → vals'[2 * fv.toNat + 1]?.getD 1#8 = 0#8 →
      (∀ l < 2 * c.max_vars, l / 2 ≠ fv.toNat → vals'[l]? = s.core.vals[l]?) →
      mrk'[fv.toNat]?.getD 1#8 = 0#8 →
      (∀ v < c.max_vars, v ≠ fv.toNat → mrk'[v]? = s.core.mrk[v]?) →
      lvl'[fv.toNat]?.getD 1#32 = 0#32 →
      (∀ v < c.max_vars, v ≠ fv.toNat → lvl'[v]? = s.core.lvl[v]?) →
      rsns'[fv.toNat]?.getD 0#32 = 0xFFFFFFFF#32 →
      (∀ v < c.max_vars, v ≠ fv.toNat → rsns'[v]? = s.core.rsns[v]?) →
      (∀ k < 4, wvec'[4 * fv.toNat + k]?.getD 1#32 = 0#32) →
      (∀ i < 4 * c.max_vars, i / 4 ≠ fv.toNat → wvec'[i]? = s.core.wvec[i]?) →
      (FullMem c s' ⋆ R) m' → Q () m'

@[expose] def fullProbeSpec : Spec [i64] [i64] := fun (h, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ FullSparseInv c F0 s ∧ s.core.cur_level = 0 ∧ (FullMem c s ⋆ R) m ∧
    ∀ r s' m',
      s'.LengthsOk c → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (r = 1#64 → FullSparseInv c F0 s' ∧ s'.core.cur_level = 0) →
      (FullMem c s' ⋆ R) m' → Q (r, ()) m'

@[expose] def fullSearchSpec : Spec [i64] [i64] := fun (h, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ FullSparseInv c F0 s ∧ s.core.cur_level = 0 ∧ (FullMem c s ⋆ R) m ∧
    ∀ r s' m',
      s'.LengthsOk c → (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) →
      (r = 10#64 → s'.scratch.extend_len ≤ c.extend_cap) →
      (FullMem c s' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Proof.Spec

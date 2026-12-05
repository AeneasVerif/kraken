/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Callee Contracts for `Proofs.Definition` (`Proofs.Definition.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.

Defines:
1. `defUnitEmpFrame`, `defGatesEmpFrame`, and `DefGatesFrameOps` for abstract extra-frame
   parameterization (matching the `Proofs/Dense/Deps.lean:226` pattern so shims instantiate
   with `∃ s, FullDenseInvW s ∧ ...` without editing `Proof/Full.lean`).
2. `assignAtLevel0SpecWith` (framed `defAssignArrs` contract for level-0
   `kissat_assign_at_level(h, lit, rsn, 0)`).
3. All `7` framed syntactic gate-extractor callee contracts over `Spec.Gates.Base` only
   (`findEquivGateSpecWith`, `findAndGateSpecWith`, `findIteGateSpecWith` parameterized by
   `L : GatesLayout`, plus `findXorGateSpecWith`, and the `7` M7/M8 specializations) with
   `Spec.XFree` proofs.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Extra-Frame Predicates & Frame Operations -/

/-- Empty extra-frame predicate for `assignAtLevel0SpecWith` specialization. -/
@[expose] public def defUnitEmpFrame : BitVec 64 → FullHdr → Mem 64 → Prop :=
  fun _ _ => emp

/-- Empty extra-frame predicate for framed gate-extractor specialization. -/
@[expose] public def defGatesEmpFrame : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop :=
  fun _ _ _ => emp

/-- Frame preservation obligation required by `find_gates{,_fallback}` on an abstract gate frame
`F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop`: clearing the scratch output window outside
`[0, 2 * L.half)` preserves `F`. -/
public structure DefGatesFrameOps (L : GatesLayout)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) : Prop where
  pres_scr : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {scr' : List (BitVec 32)}
      {m : Mem 64},
      scr'.length = vs.scratch_buf.length →
      (∀ i < 2 * L.half, scr'[i]? = vs.scratch_buf[i]?) →
      F hp h vs m → F hp h { vs with scratch_buf := scr' } m

public theorem defGatesEmpFrame_ops (L : GatesLayout) :
    DefGatesFrameOps L defGatesEmpFrame :=
  ⟨fun _ _ hm => hm⟩

/-! ## 2. Framed Level-0 `kissat_assign_at_level` Contract -/

/-- Framed `defAssignArrs` contract for level-0 `kissat_assign_at_level(h, lit, rsn, 0)`.
Mirrors `Proofs/Dense/Deps.lean:226` so `ShimFb` instantiates `F` with the legacy `FullMem`
remainder + `FullDenseInvW` frame. -/
@[expose] public def assignAtLevel0SpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, _rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defAssignArrs vs ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧ h.trail_end.toNat < h.cur_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧ alvl = 0#32 ∧
      (Eq (h.At hp) ⋆ ArrSet h defAssignArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (flags' qp' qn' hp' ps' : List (BitVec 32)) (phases' : List (BitVec 8))
        (unass' qsi' qss' qf' ql' hl' : BitVec 64) (m' : Mem 64),
        flags'.length = h.max_vars.toNat →
        qp'.length = h.max_vars.toNat →
        qn'.length = h.max_vars.toNat →
        hp'.length = h.max_vars.toNat →
        ps'.length = h.max_vars.toNat →
        phases'.length = h.max_vars.toNat →
        let v := lit.toNat / 2
        let h' :=
          (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
            (h.unflushed + 1#64)).set_q_search_idx qsi').set_q_search_stamp qss').set_q_first
            qf').set_q_last ql').set_heap_len hl'
        let vs' : ArrVals :=
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', level := vs.level.set v 0#32
            reason := vs.reason.set v 0xFFFFFFFF#32
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
            phases := phases', q_prev := qp', q_next := qn', heap := hp', pos := ps' }
        (Eq (h'.At hp) ⋆ ArrSet h' defAssignArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev assignAtLevel0Spec : Spec [i64, i32, i32, i32] [] :=
  assignAtLevel0SpecWith defUnitEmpFrame

public theorem assignAtLevel0SpecWith_xfree (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec.XFree (assignAtLevel0SpecWith F) := by xfree

public theorem assignAtLevel0Spec_xfree : Spec.XFree assignAtLevel0Spec := by xfree

/-! ## 3. Framed Gate-Extractor Callee Contracts (`7` Gates Rows over `Spec.Gates.Base`) -/

/-- Framed `defGateCallArrs` contract for `kissat_find_equivalence_gate{,_fallback}`
parameterized by `L : GatesLayout` (`gatesM7` or `gatesM8`) and abstract frame `F`. -/
@[expose] public def findEquivGateSpecWith (L : GatesLayout)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32] [.bool] :=
  fun (hp, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      L.capMin ≤ h.scratch_cap.toNat ∧ np.toNat ≤ L.half ∧ nn.toNat ≤ L.half ∧
      (∀ i < np.toNat, GateBinEntryOk h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat, GateBinEntryOk h.cur_vars.toNat (vs.scratch_buf[L.half + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with lit_mark := lm', scratch_buf := scr' }
        lm'.length = 2 * h.max_vars.toNat → LitMarkClear lm' →
        ScrFrame vs.scratch_buf scr' L.winLo L.winHi →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `defGateCallArrs` contract for `kissat_find_and_gate{,_fallback}`
parameterized by `L : GatesLayout` (`gatesM7` or `gatesM8`) and abstract frame `F`. -/
@[expose] public def findAndGateSpecWith (L : GatesLayout)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, lit, lit_n, opp_n, ()) m Q _ =>
    let lit_off : Nat := if (lit &&& 1#32) ≠ 0#32 then L.half else 0
    let opp_off : Nat := if (lit &&& 1#32) ≠ 0#32 then 0 else L.half
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      L.capMin ≤ h.scratch_cap.toNat ∧ lit.toNat < 2 * h.cur_vars.toNat ∧
      lit_n.toNat ≤ L.half ∧ opp_n.toNat ≤ L.half ∧
      (∀ i < lit_n.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[lit_off + i]?.getD 0#32)) ∧
      (∀ j < opp_n.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[opp_off + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with lit_mark := lm', scratch_buf := scr' }
        lm'.length = 2 * h.max_vars.toNat → LitMarkClear lm' →
        ScrFrame vs.scratch_buf scr' L.winLo L.winHi →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `defGateCallArrs` contract for `kissat_find_if_then_else_gate{,_fallback}`
parameterized by `L : GatesLayout` (`gatesM7Ite` or `gatesM8Ite`) and abstract frame `F`. -/
@[expose] public def findIteGateSpecWith (L : GatesLayout)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      L.capMin ≤ h.scratch_cap.toNat ∧ v.toNat < h.cur_vars.toNat ∧
      np.toNat ≤ L.half ∧ nn.toNat ≤ L.half ∧
      (∀ i < np.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[L.half + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with scratch_buf := scr' }
        ScrFrame vs.scratch_buf scr' L.winLo L.winHi →
        (L.winHi = 1066 → scr'[1059]? = vs.scratch_buf[1059]?) →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `defGateCallArrs` contract for `kissat_find_xor_gate` (M7 layout, window
`[1024, 1096)`) parameterized by abstract frame `F`. -/
@[expose] public def findXorGateSpecWith
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      m7MinCap ≤ h.scratch_cap.toNat ∧ v.toNat < h.cur_vars.toNat ∧
      np.toNat ≤ m7NegOff ∧ nn.toNat ≤ m7NegOff ∧
      (∀ i < np.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[m7NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with lit_mark := lm', scratch_buf := scr' }
        lm'.length = 2 * h.max_vars.toNat → LitMarkClear lm' →
        ScrFrame vs.scratch_buf scr' m7PosMask k6Base →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Concrete `7` framed gate contract instantiations matching `Proof.Definition.Cert` rows
`0, 1, 5, 7` (M7 fallback) and `8, 9, 12` (M8). -/
public abbrev findEquivGateM7SpecWith (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :=
  findEquivGateSpecWith gatesM7 F

public abbrev findAndGateM7SpecWith (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :=
  findAndGateSpecWith gatesM7 F

public abbrev findIteGateM7SpecWith (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :=
  findIteGateSpecWith gatesM7Ite F

public abbrev findXorGateM7SpecWith (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :=
  findXorGateSpecWith F

public abbrev findEquivGateM8SpecWith (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :=
  findEquivGateSpecWith gatesM8 F

public abbrev findAndGateM8SpecWith (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :=
  findAndGateSpecWith gatesM8 F

public abbrev findIteGateM8SpecWith (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :=
  findIteGateSpecWith gatesM8Ite F

public theorem findEquivGateSpecWith_xfree (L : GatesLayout)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec.XFree (findEquivGateSpecWith L F) := by xfree

public theorem findAndGateSpecWith_xfree (L : GatesLayout)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec.XFree (findAndGateSpecWith L F) := by xfree

public theorem findIteGateSpecWith_xfree (L : GatesLayout)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec.XFree (findIteGateSpecWith L F) := by xfree

public theorem findXorGateSpecWith_xfree
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec.XFree (findXorGateSpecWith F) := by xfree

/-! ## 4. V2 M8 BVE Framed Gate-Extractor Callee Contracts (`find_gates_dir`) -/

/-- Framed `defGateCallArrs` contract for `kissat_find_equivalence_gate_dir(h, np, nn, swap)`. -/
@[expose] public def findEquivGateDirM8SpecWith
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, .bool] [.bool] :=
  fun (hp, np, nn, _swap, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      gatesM8.capMin ≤ h.scratch_cap.toNat ∧ np.toNat ≤ gatesM8.half ∧ nn.toNat ≤ gatesM8.half ∧
      (∀ i < np.toNat, GateBinEntryOk h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateBinEntryOk h.cur_vars.toNat (vs.scratch_buf[gatesM8.half + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with lit_mark := lm', scratch_buf := scr' }
        lm'.length = 2 * h.max_vars.toNat → LitMarkClear lm' →
        ScrFrame vs.scratch_buf scr' gatesM8.winLo gatesM8.winHi →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `bveGateM8Arrs` contract for V2 `kissat_find_and_gate(h, lit, lit_n, opp_n)`. -/
@[expose] public def findAndGateM8BveSpecWith
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, lit, lit_n, opp_n, ()) m Q _ =>
    let lit_off : Nat := if (lit &&& 1#32) ≠ 0#32 then gatesM8.half else 0
    let opp_off : Nat := if (lit &&& 1#32) ≠ 0#32 then 0 else gatesM8.half
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefGatesM8Bounds h ∧ DefArrLensOk h bveGateM8Arrs vs ∧ LitMarkClear vs.lit_mark ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      lit_n.toNat ≤ gatesM8.half ∧ opp_n.toNat ≤ gatesM8.half ∧
      (∀ i < lit_n.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[lit_off + i]?.getD 0#32)) ∧
      (∀ j < opp_n.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[opp_off + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveGateM8Arrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → DefArrLensOk h' bveGateM8Arrs vs' →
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
        (Eq (h'.At hp) ⋆ ArrSet h' bveGateM8Arrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `bveElimClauseArrs` contract for V2 `kissat_find_ite_gate_side(h, v, np, nn, neg)`. -/
@[expose] public def findIteGateSideM8SpecWith
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32, .bool] [.bool] :=
  fun (hp, v, np, nn, _neg, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefGatesM8Bounds h ∧ DefArrLensOk h bveElimClauseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      v.toNat < h.cur_vars.toNat ∧
      np.toNat ≤ gatesM8Ite.half ∧ nn.toNat ≤ gatesM8Ite.half ∧
      (∀ i < np.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat
          (vs.scratch_buf[gatesM8Ite.half + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → DefArrLensOk h' bveElimClauseArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat)
          vs.arena vs'.arena →
        ScrFrame vs.scratch_buf vs'.scratch_buf gatesM8Ite.winLo gatesM8Ite.winHi →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem findEquivGateDirM8SpecWith_xfree
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec.XFree (findEquivGateDirM8SpecWith F) := by xfree

public theorem findAndGateM8BveSpecWith_xfree
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec.XFree (findAndGateM8BveSpecWith F) := by xfree

public theorem findIteGateSideM8SpecWith_xfree
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec.XFree (findIteGateSideM8SpecWith F) := by xfree

end LeanQbe.T.Examples.Kissat.Proofs.Definition

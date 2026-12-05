/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_certify_unit
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Callee Contracts for Definition DFb (`Proofs.Definition.FbCallees`)

Parameterized `defUnitArrs` callee contracts for `kissat_def_certify_unit`:
- `kittenInitUnitSpecWith F`, `kittenAddClauseUnitSpecWith F`, `kittenSolveUnitSpecWith F`:
  `FullMem`-free prefix-preserving Kitten contracts over `Spec.Kitten.Base` (`KittenInv`,
  `KittenTrailSynced`, `KittenHwmClean`, `kittenStateOfScratch`, `kittenSemEntails`).
- `fbAssignUnitSpecWith F`: `defUnitArrs`-lifted level-0 `kissat_assign_at_level` contract,
  adapted from `Deps.assignAtLevel0Spec` in the canonical unframed specialization.
- `fbDefCertifyUnitSpecWith F`: extra-frame-parameterized `Spec.Definition.defCertifyUnitSpec`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Extra-Frame Operations -/

/-- Minimal extra-frame obligation for `kissat_def_certify_unit`: setting `h.inconsistent = 1#64`
preserves `F hp h`. (All `ArrVals` updates leave `F hp h` unchanged automatically.) -/
public structure FbFrameOps (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Prop where
  pres_inconsistent : ∀ {hp : BitVec 64} {h : FullHdr} {m : Mem 64},
    F hp h m → F hp (h.set_inconsistent 1#64) m

public theorem defUnitEmpFrame_fbOps : FbFrameOps defUnitEmpFrame :=
  ⟨fun hm => hm⟩

/-! ## 2. Framed Kitten Callee Contracts (`defUnitArrs` + `< L.k6Base` Prefix Preservation) -/

/-- Framed `defUnitArrs` contract for `kitten_init(h, nv)` preserving `scratch_buf[0 ..< L.k6Base)`
and all non-Kitten arrays in `defUnitArrs`. -/
@[expose] public def kittenInitUnitSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i32] [] :=
  fun (hp, nv, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      kittenMinScr ≤ h.scratch_cap.toNat ∧ nv.toNat ≤ kittenMaxVars h.scratch_cap.toNat ∧
      KittenHwmClean L (vs.glue_used[33]?.getD 0#32) (kittenStateOfScratch L vs.scratch_buf) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        let ks' := kittenStateOfScratch L scr'
        let vs' := { vs with glue_used := gu', scratch_buf := scr' }
        gu'.length = 64 → scr'.length = h.scratch_cap.toNat →
        (∀ i < L.k6Base, scr'[i]? = vs.scratch_buf[i]?) →
        KittenHwmClean L (gu'[33]?.getD 0#32) ks' →
        (∀ P : (Nat → Bool) → Prop, KittenInv L P ks') →
        KittenTrailSynced ks' → ks'.lvl = 0#32 → ks'.nv = nv → ks'.nassump = 0#32 →
        gu'[23]? = vs.glue_used[23]? →
        (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs' ⋆ F hp h ⋆ R) m' →
        Q () m'

/-- Framed `defUnitArrs` contract for `kitten_add_clause(h, h.tmp_lits, sz)` preserving
`scratch_buf[0 ..< L.k6Base)` and all non-Kitten arrays in `defUnitArrs`. -/
@[expose] public def kittenAddClauseUnitSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64, i32] [.bool] :=
  fun (hp, lits_ptr, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (P : (Nat → Bool) → Prop) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      kittenMinScr ≤ h.scratch_cap.toNat ∧ lits_ptr = h.tmp_lits ∧
      KittenInv L P ks ∧ KittenTrailSynced ks ∧ ks.lvl = 0#32 ∧ ks.nassump = 0#32 ∧
      KittenHwmClean L (vs.glue_used[33]?.getD 0#32) ks ∧
      sz.toNat ≤ vs.tmp_lits.length ∧ sz.toNat < 2 ^ 28 ∧
      (∀ i < sz.toNat, (vs.tmp_lits[i]?.getD 0#32).toNat < 2 * ks.nv.toNat) ∧
      kittenSemEntails P ((vs.tmp_lits.take sz.toNat).map BitVec.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        let ks' := kittenStateOfScratch L scr'
        let vs' := { vs with glue_used := gu', scratch_buf := scr' }
        gu'.length = 64 → scr'.length = h.scratch_cap.toNat →
        (∀ i < L.k6Base, scr'[i]? = vs.scratch_buf[i]?) →
        KittenHwmClean L (gu'[33]?.getD 0#32) ks' →
        KittenInv L P ks' → KittenTrailSynced ks' → ks'.lvl = 0#32 →
        ks'.nv = ks.nv → ks'.nassump = 0#32 →
        gu'[23]? = vs.glue_used[23]? →
        (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs' ⋆ F hp h ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `defUnitArrs` contract for `kitten_solve(h, tick_lim)` preserving
`scratch_buf[0 ..< L.k6Base)` and all non-Kitten arrays in `defUnitArrs`. -/
@[expose] public def kittenSolveUnitSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (P : (Nat → Bool) → Prop) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      kittenMinScr ≤ h.scratch_cap.toNat ∧
      KittenInv L P ks ∧ ks.nassump = 0#32 ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let vs' := { vs with scratch_buf := scr' }
        scr'.length = h.scratch_cap.toNat → fuel'.toNat ≤ h.fuel.toNat →
        (∀ i < L.k6Base, scr'[i]? = vs.scratch_buf[i]?) →
        (r = 20#64 → ∀ β, ¬ P β) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- `defUnitArrs`-lifted level-0 `kissat_assign_at_level` contract parameterized by `F`. -/
@[expose] public def fbAssignUnitSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, _rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧ h.trail_end.toNat < h.cur_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧ alvl = 0#32 ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h ⋆ R) m ∧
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
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Extra-frame-parameterized specification for `kissat_def_certify_unit`. -/
@[expose] public def fbDefCertifyUnitSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32, i32, i32] [.bool] :=
  fun (hp, _v, unit, side_off, side_cnt, side_mask, ()) m Q _ =>
    ∃ (h : FullHdr) (Fg : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m7DefMinCap ≤ h.scratch_cap.toNat ∧
      unit.toNat < 2 * h.cur_vars.toNat ∧
      side_cnt.toNat ≤ m8NegOff ∧ side_off.toNat + side_cnt.toNat ≤ m8PosMask ∧
      (side_mask = 1024#32 ∨ side_mask = 1040#32 ∨
        side_mask = 4002#32 ∨ side_mask = 4066#32) ∧
      ((side_mask = 1024#32 ∨ side_mask = 1040#32) → side_cnt.toNat ≤ m7NegOff) ∧
      (∀ i < side_cnt.toNat,
        DefEntryOk Fg vs.arena h.cur_vars.toNat unit.toNat
          (vs.scratch_buf[side_off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefUnitExt Fg false (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-! ## 3. Canonical Unframed Specializations & `XFree` Proofs -/

public abbrev kittenInitUnitSpec := kittenInitUnitSpecWith defUnitEmpFrame
public abbrev kittenAddClauseUnitSpec := kittenAddClauseUnitSpecWith defUnitEmpFrame
public abbrev kittenSolveUnitSpec := kittenSolveUnitSpecWith defUnitEmpFrame

public theorem kittenInitUnitSpecWith_xfree (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec.XFree (kittenInitUnitSpecWith F) := by xfree

public theorem kittenAddClauseUnitSpecWith_xfree (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec.XFree (kittenAddClauseUnitSpecWith F) := by xfree

public theorem kittenSolveUnitSpecWith_xfree (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec.XFree (kittenSolveUnitSpecWith F) := by xfree

public theorem fbAssignUnitSpecWith_xfree (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec.XFree (fbAssignUnitSpecWith F) := by xfree

public theorem adapt_assignAtLevel0_emp {Γ : Env}
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevel0Spec) :
    Γ.Has "kissat_assign_at_level" (fbAssignUnitSpecWith defUnitEmpFrame) := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlit, hte, hval0, halvl, hm, hQ⟩
  refine hAssign (hp, lit, rsn, alvl, ()) m Q X
    ⟨h, vs, ArrSet h fbUnitNonAssignArrs vs ⋆ R, hb,
      defArrLensOk_sub defAssignArrs_sub_unit hlen, hlit, hte, hval0, halvl, ?_, ?_⟩
  · rw [arrSet_carve_unit_assign] at hm
    unfold defUnitEmpFrame at hm ⊢
    simpa only [emp_sep, sep_assoc] using hm
  · intro flags' qp' qn' hp' ps' phases' unass' qsi' qss' qf' ql' hl' m'
      hfl hqp hqn hhp hps hph
    dsimp only
    intro hm'
    refine hQ flags' qp' qn' hp' ps' phases' unass' qsi' qss' qf' ql' hl' m'
      hfl hqp hqn hhp hps hph ?_
    let h' :=
      (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
        (h.unflushed + 1#64)).set_q_search_idx qsi').set_q_search_stamp qss').set_q_first
        qf').set_q_last ql').set_heap_len hl'
    rw [arrSet_carve_unit_assign]
    unfold defUnitEmpFrame at hm' ⊢
    have hrest :
        ArrSet h' fbUnitNonAssignArrs
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', level := vs.level.set (lit.toNat / 2) 0#32
            reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
            phases := phases', q_prev := qp', q_next := qn', heap := hp', pos := ps' } =
        ArrSet h fbUnitNonAssignArrs vs := by
      rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
      exact arrSet_unitNonAssign_congr_assign h vs _ _ _ _ _ _ _ _ _ _ _
    rw [hrest]
    simpa only [emp_sep, sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Definition

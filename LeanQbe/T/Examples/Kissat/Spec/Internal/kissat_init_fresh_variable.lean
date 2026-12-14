/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_init_fresh_variable` (`Spec.Internal.kissat_init_fresh_variable`)

Small-footprint contract for `kissat_init_fresh_variable(h, fv)` (`0` `Proof.*` imports,
`0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Spatial footprint of `kissat_init_fresh_variable(h, fv)`. -/
@[expose] def initFreshVarMem (p : BitVec 64) (h : FullHdr)
    (vals mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns wvec qp qn qs hp ps gu : List (BitVec 32))
    (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.mark mrk ⋆
  array (t := i8) h.phases ph ⋆ array (t := i8) h.phases_target ptgt ⋆
  array (t := i8) h.phases_best pbst ⋆ array (t := i8) h.walk_best wbst ⋆
  array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
  array (t := i32) h.reason rsns ⋆ array (t := i32) h.watch_vec wvec ⋆
  array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
  array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.heap hp ⋆
  array (t := i32) h.pos ps ⋆ array (t := i32) h.glue_used gu ⋆ array64 h.score sc

/-- Small-footprint contract for `kissat_init_fresh_variable(h, fv)`: initializes literal
values, marks, phases, flags, level, reason, watch buckets, VMTF queue links, marks `fv << 1`
in `glue_used`, and pushes `fv` onto the VSIDS heap when `h.stable ≠ 0`. -/
@[expose] def kissatInitFreshVariableSpec : Spec [i64, i32] [] :=
  fun (p, fv, ()) m Q _ =>
    ∃ (h : FullHdr) (vals mrk ph ptgt pbst wbst : List (BitVec 8))
      (fl lvl rsns wvec qp qn qs hp ps gu : List (BitVec 32))
      (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧ fv.toNat < h.cur_vars.toNat ∧
      2 * h.cur_vars.toNat ≤ vals.length ∧ 4 * h.cur_vars.toNat ≤ wvec.length ∧
      h.cur_vars.toNat ≤ mrk.length ∧ h.cur_vars.toNat ≤ ph.length ∧
      h.cur_vars.toNat ≤ ptgt.length ∧ h.cur_vars.toNat ≤ pbst.length ∧
      h.cur_vars.toNat ≤ wbst.length ∧ h.cur_vars.toNat ≤ fl.length ∧
      h.cur_vars.toNat ≤ lvl.length ∧ h.cur_vars.toNat ≤ rsns.length ∧
      h.cur_vars.toNat ≤ qp.length ∧ h.cur_vars.toNat ≤ qn.length ∧
      h.cur_vars.toNat ≤ qs.length ∧ h.cur_vars.toNat ≤ hp.length ∧
      h.cur_vars.toNat ≤ ps.length ∧ gu.length = 64 ∧ h.cur_vars.toNat ≤ sc.length ∧
      (initFreshVarMem p h vals mrk ph ptgt pbst wbst fl lvl rsns wvec qp qn qs hp ps gu sc ⋆
        R) m ∧
      ∀ unass' hl' qf' ql' vals' mrk' ph' ptgt' pbst' wbst'
        fl' lvl' rsns' wvec' qp' qn' qs' hp' ps' gu' sc' m',
        let h' := (((h.set_unassigned unass').set_heap_len hl').set_q_first qf').set_q_last ql'
        vals'.length = vals.length → mrk'.length = mrk.length → ph'.length = ph.length →
        ptgt'.length = ptgt.length → pbst'.length = pbst.length → wbst'.length = wbst.length →
        fl'.length = fl.length → lvl'.length = lvl.length → rsns'.length = rsns.length →
        wvec'.length = wvec.length → qp'.length = qp.length → qn'.length = qn.length →
        qs'.length = qs.length → hp'.length = hp.length → ps'.length = ps.length →
        gu'.length = 64 → gu'[23]? = gu[23]? → sc'.length = sc.length →
        vals'[2 * fv.toNat]?.getD 1#8 = 0#8 →
        vals'[2 * fv.toNat + 1]?.getD 1#8 = 0#8 →
        (∀ l < vals.length, l / 2 ≠ fv.toNat → vals'[l]? = vals[l]?) →
        mrk'[fv.toNat]?.getD 1#8 = 0#8 →
        (∀ v < mrk.length, v ≠ fv.toNat → mrk'[v]? = mrk[v]?) →
        lvl'[fv.toNat]?.getD 1#32 = 0#32 →
        (∀ v < lvl.length, v ≠ fv.toNat → lvl'[v]? = lvl[v]?) →
        rsns'[fv.toNat]?.getD 0#32 = 0xFFFFFFFF#32 →
        (∀ v < rsns.length, v ≠ fv.toNat → rsns'[v]? = rsns[v]?) →
        (∀ k < 4, wvec'[4 * fv.toNat + k]?.getD 1#32 = 0#32) →
        (∀ i < wvec.length, i / 4 ≠ fv.toNat → wvec'[i]? = wvec[i]?) →
        (initFreshVarMem p h' vals' mrk' ph' ptgt' pbst' wbst'
          fl' lvl' rsns' wvec' qp' qn' qs' hp' ps' gu' sc' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Internal

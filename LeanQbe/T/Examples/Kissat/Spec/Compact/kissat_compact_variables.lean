/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_variables` (`Spec.Compact.kissat_compact_variables`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`20` arrays + `swpSchedRegion`) specification of
`kissat_compact_variables(h, old_cv, ncv)`: compacts per-var tables via `work_stk2` (`inv`),
remaps active trail/decision frames and `swp_sched` via `work_stk1` (`map`), updates header
cursors via `compactVarsUpdHdr`, and conditionally shrinks `d.mv` / grows `bva_cap`. -/
@[expose] def compactVarsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars = old_cv ∧ old_cv.toNat ≤ h.max_vars.toNat ∧ ncv.toNat ≤ old_cv.toNat ∧
      h.trail_end.toNat ≤ h.max_vars.toNat ∧ h.cur_level.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h compactVarsArrs vs ∧
      (∀ nv < ncv.toNat,
        nv ≤ (vs.work_stk2[nv]?.getD 0#32).toNat ∧
        (vs.work_stk2[nv]?.getD 0#32).toNat < old_cv.toNat) ∧
      (0 < h.cur_level.toNat →
        (∀ i < h.trail_end.toNat,
          let v := (vs.trail[i]?.getD 0#32).toNat / 2
          v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∧
        (∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
          let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
          dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
      (Eq (h.At hp) ⋆ ArrSet h compactVarsArrs vs ⋆ swpSchedRegion h ⋆ R) m ∧
      ∀ (tgt_asg bst_asg n_unass qsi' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi'
        ArrLensOk h' compactVarsArrs vs' →
        vs'.frame_trail = vs.frame_trail.set 0 0#32 →
        (h.cur_level = 0#64 → vs'.frame_dec = vs.frame_dec.set 0 0xFFFFFFFF#32) →
        FrameDecOk h' vs'.frame_dec →
        (∀ nv < ncv.toNat,
          let ov := (vs.work_stk2[nv]?.getD 0#32).toNat
          vs'.level[nv]? = vs.level[ov]? ∧
          vs'.values[2 * nv]? = vs.values[2 * ov]? ∧
          (vs'.values[2 * nv + 1]? = vs.values[2 * ov + 1]? ∨
            (vs.level[ov]? = some 0#32 ∧ vs.values[2 * ov]?.getD 0#8 ≠ 0#8 ∧
              vs'.values[2 * nv + 1]? = some (-vs.values[2 * ov]?.getD 0#8)))) →
        (∀ nv < ncv.toNat,
          let ov := (vs.work_stk2[nv]?.getD 0#32).toNat
          let vp := vs.values[2 * ov]?.getD 0#8
          let rv := vs.reason[ov]?.getD 0xFFFFFFFF#32
          vs'.reason[nv]? = some
            (if vp = 0#8 ∨ vs.level[ov]?.getD 0#32 = 0#32 then 0xFFFFFFFF#32
             else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
               let ot := rv &&& 0x7FFFFFFF#32
               let ov2 := ot.toNat / 2
               if ov2 < old_cv.toNat ∧
                   (vs.work_stk1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
                 (((vs.work_stk1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) |||
                   (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
               else 0xFFFFFFFF#32
             else rv)) →
        (0 < h.cur_level.toNat →
          (∀ i < h.trail_end.toNat,
            let tl := (vs.trail[i]?.getD 0#32).toNat
            let mv := (vs.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
            vs'.trail[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧
            ((∀ j, i < j → j < h.trail_end.toNat →
              (vs.work_stk1[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD
                0xFFFFFFFF#32).toNat ≠ mv) →
              (vs'.trail_pos[mv]?.getD 0#32).toNat = i)) ∧
          (∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
            let dl := (vs.frame_dec[L]?.getD 0#32).toNat
            let mv := (vs.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
            vs'.frame_dec[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2)))) →
        vs'.work_stk1 = vs.work_stk1 →
        vs'.work_stk2 = vs.work_stk2 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
        (Eq (h'.At hp) ⋆ ArrSet h' compactVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' →
        Q () m'

theorem compactVarsSpec_xfree : Spec.XFree compactVarsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact

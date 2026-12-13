/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Spec.Tier0
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — AABB, 14-DOP, and Exact 128-Bit `orient2d`
  (`BRep/Proofs/Tier0BoxWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`/`fsteps_nogrp`, `floop_inv`, `fperm`,
`set_option framecalc.check true`, `set_option framecalc.foldPk true`, `<= std3`, `0 sorry`)
WP proofs for:
* `brep_ivbox3_overlaps_wp` (fn 3)
* `brep_ivbox3_union_wp` (fn 4)
* `brep_dop14_overlaps_wp` (fn 5)
* `brep_orient2d_i128_wp` (fn 18)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.Tier0
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private Separation, Join & BitVec Helpers -/

private theorem wp_join1_pure {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem array64_six_eq (p w0 w1 w2 w3 w4 w5 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) := by
  have h1 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : p + 32#64 + 8 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  simp only [array64, h1, h2, h3, h4, sep_emp]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ivBox3At_unfold (p : BitVec 64) {b : IvBox3Keys} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IvBox3At p b ⋆ R) m) :
    b.Wf ∧
    (cell64 p b.xmin_k ⋆ cell64 (p + 8#64) b.xmax_k ⋆ cell64 (p + 16#64) b.ymin_k ⋆
     cell64 (p + 24#64) b.ymax_k ⋆ cell64 (p + 32#64) b.zmin_k ⋆
     cell64 (p + 40#64) b.zmax_k ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hwf, harr⟩, hm2⟩ := sep_iff.mp hm
  rw [array64_six_eq] at harr
  have h1 : ((cell64 p b.xmin_k ⋆ cell64 (p + 8#64) b.xmax_k ⋆ cell64 (p + 16#64) b.ymin_k ⋆
      cell64 (p + 24#64) b.ymax_k ⋆ cell64 (p + 32#64) b.zmin_k ⋆
      cell64 (p + 40#64) b.zmax_k) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, harr, hm2⟩
  exact ⟨hwf, by fperm h1⟩

private theorem ivBox3Slot_store {p : BitVec 64} (b : IvBox3Keys) (hb : b.Wf)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (IvBox3Slot p ⋆ R) m) :
    let m1 := storeMem m i64 p b.xmin_k
    let m2 := storeMem m1 i64 (p + 8#64) b.xmax_k
    let m3 := storeMem m2 i64 (p + 16#64) b.ymin_k
    let m4 := storeMem m3 i64 (p + 24#64) b.ymax_k
    let m5 := storeMem m4 i64 (p + 32#64) b.zmin_k
    let m6 := storeMem m5 i64 (p + 40#64) b.zmax_k
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    (IvBox3At p b ⋆ R) m6 := by
  obtain ⟨ma, mb, hu, hd, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5], _, harr =>
    rw [array64_six_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hd, harr, hmb⟩
    let m1 := storeMem m i64 p b.xmin_k
    let m2 := storeMem m1 i64 (p + 8#64) b.xmax_k
    let m3 := storeMem m2 i64 (p + 16#64) b.ymin_k
    let m4 := storeMem m3 i64 (p + 24#64) b.ymax_k
    let m5 := storeMem m4 i64 (p + 32#64) b.zmin_k
    let m6 := storeMem m5 i64 (p + 40#64) b.zmax_k
    have hf0 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ R)) m := by
      fperm h0
    obtain ⟨hok0, hm1⟩ := store_cell64 b.xmin_k hf0
    have hf1 : (cell64 (p + 8#64) w1 ⋆ (cell64 p b.xmin_k ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ R)) m1 := by
      fperm hm1
    obtain ⟨hok1, hm2⟩ := store_cell64 b.xmax_k hf1
    have hf2 : (cell64 (p + 16#64) w2 ⋆ (cell64 p b.xmin_k ⋆ cell64 (p + 8#64) b.xmax_k ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ R)) m2 := by
      fperm hm2
    obtain ⟨hok2, hm3⟩ := store_cell64 b.ymin_k hf2
    have hf3 : (cell64 (p + 24#64) w3 ⋆ (cell64 p b.xmin_k ⋆ cell64 (p + 8#64) b.xmax_k ⋆
        cell64 (p + 16#64) b.ymin_k ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ R)) m3 := by
      fperm hm3
    obtain ⟨hok3, hm4⟩ := store_cell64 b.ymax_k hf3
    have hf4 : (cell64 (p + 32#64) w4 ⋆ (cell64 p b.xmin_k ⋆ cell64 (p + 8#64) b.xmax_k ⋆
        cell64 (p + 16#64) b.ymin_k ⋆ cell64 (p + 24#64) b.ymax_k ⋆
        cell64 (p + 40#64) w5 ⋆ R)) m4 := by
      fperm hm4
    obtain ⟨hok4, hm5⟩ := store_cell64 b.zmin_k hf4
    have hf5 : (cell64 (p + 40#64) w5 ⋆ (cell64 p b.xmin_k ⋆ cell64 (p + 8#64) b.xmax_k ⋆
        cell64 (p + 16#64) b.ymin_k ⋆ cell64 (p + 24#64) b.ymax_k ⋆
        cell64 (p + 32#64) b.zmin_k ⋆ R)) m5 := by
      fperm hm5
    obtain ⟨hok5, hm6⟩ := store_cell64 b.zmax_k hf5
    refine ⟨hok0, hok1, hok2, hok3, hok4, hok5, ?_⟩
    have hback : ((cell64 p b.xmin_k ⋆ cell64 (p + 8#64) b.xmax_k ⋆ cell64 (p + 16#64) b.ymin_k ⋆
        cell64 (p + 24#64) b.ymax_k ⋆ cell64 (p + 32#64) b.zmin_k ⋆
        cell64 (p + 40#64) b.zmax_k) ⋆ R) m6 := by
      fperm hm6
    obtain ⟨m1', m2', hu', hd', ha', hb'⟩ := sep_iff.mp hback
    rw [← array64_six_eq] at ha'
    exact sep_iff.mpr ⟨m1', m2', hu', hd', ⟨hb, ha'⟩, hb'⟩

private theorem ivBox3At_loads (p : BitVec 64) {b : IvBox3Keys} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IvBox3At p b ⋆ R) m) :
    b.Wf ∧
    loadVal m i64 p = some b.xmin_k ∧
    loadVal m i64 (p + 8#64) = some b.xmax_k ∧
    loadVal m i64 (p + 16#64) = some b.ymin_k ∧
    loadVal m i64 (p + 24#64) = some b.ymax_k ∧
    loadVal m i64 (p + 32#64) = some b.zmin_k ∧
    loadVal m i64 (p + 40#64) = some b.zmax_k := by
  obtain ⟨m1, m2, hu, hd, ⟨hwf, harr⟩, hm2⟩ := sep_iff.mp hm
  have harrR : (array64 p [b.xmin_k, b.xmax_k, b.ymin_k, b.ymax_k, b.zmin_k, b.zmax_k] ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, harr, hm2⟩
  refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using loadVal_array64 (i := 0) (by simp) harrR
  · simpa using loadVal_array64 (i := 1) (by simp) harrR
  · simpa using loadVal_array64 (i := 2) (by simp) harrR
  · simpa using loadVal_array64 (i := 3) (by simp) harrR
  · simpa using loadVal_array64 (i := 4) (by simp) harrR
  · simpa using loadVal_array64 (i := 5) (by simp) harrR

/-! ## 1. `brep_ivbox3_overlaps_wp` (fn 3) -/

public theorem brep_ivbox3_overlaps_wp (Γ : Env) :
    ∀ xs m Q X, brepIvBox3OverlapsSpec xs m Q X → Func.wp Γ brep_ivbox3_overlaps.body xs m Q X := by
  dsimp [brep_ivbox3_overlaps]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨bA, bB, R, hm, hQ⟩
  have hm0 : (IvBox3At aPtr bA ⋆ (IvBox3At bPtr bB ⋆ R)) m := by fperm hm
  obtain ⟨hWfA, hax0, hax1, hay0, hay1, haz0, haz1⟩ := ivBox3At_loads aPtr hm0
  have hm1 : (IvBox3At bPtr bB ⋆ (IvBox3At aPtr bA ⋆ R)) m := by fperm hm
  obtain ⟨hWfB, hbx0, hbx1, hby0, hby1, hbz0, hbz1⟩ := ivBox3At_loads bPtr hm1
  have hret0 : ∀ (hfalse : IvBox3Keys.overlaps bA bB = false), Q (0#64, ()) m := fun hfalse =>
    hQ 0#64 (by simp [hfalse]) (fun _ => ivbox3Keys_overlaps_false_sound bA bB hWfA hWfB hfalse)
  unfold Func.wp brep_ivbox3_overlaps_body
  sym =>
    fsteps_nogrp
    ftactic => refine ⟨_, hax1, ⟨_, hbx0, ?_⟩⟩
    fsteps_nogrp
    · ftactic =>
        apply hret0; unfold IvBox3Keys.overlaps; rw [decide_eq_false_iff_not]
        intro h; have := BitVec.le_def.mp h.2.1; omega
    ftactic => refine ⟨_, hbx1, ⟨_, hax0, ?_⟩⟩
    fsteps_nogrp
    · ftactic =>
        apply hret0; unfold IvBox3Keys.overlaps; rw [decide_eq_false_iff_not]
        intro h; have := BitVec.le_def.mp h.1; omega
    ftactic => refine ⟨_, hay1, ⟨_, hby0, ?_⟩⟩
    fsteps_nogrp
    · ftactic =>
        apply hret0; unfold IvBox3Keys.overlaps; rw [decide_eq_false_iff_not]
        intro h; have := BitVec.le_def.mp h.2.2.2.1; omega
    ftactic => refine ⟨_, hby1, ⟨_, hay0, ?_⟩⟩
    fsteps_nogrp
    · ftactic =>
        apply hret0; unfold IvBox3Keys.overlaps; rw [decide_eq_false_iff_not]
        intro h; have := BitVec.le_def.mp h.2.2.1; omega
    ftactic => refine ⟨_, haz1, ⟨_, hbz0, ?_⟩⟩
    fsteps_nogrp
    · ftactic =>
        apply hret0; unfold IvBox3Keys.overlaps; rw [decide_eq_false_iff_not]
        intro h; have := BitVec.le_def.mp h.2.2.2.2.2; omega
    ftactic => refine ⟨_, hbz1, ⟨_, haz0, ?_⟩⟩
    fsteps_nogrp
    · ftactic =>
        apply hret0; unfold IvBox3Keys.overlaps; rw [decide_eq_false_iff_not]
        intro h; have := BitVec.le_def.mp h.2.2.2.2.1; omega
    · ftactic =>
        have htrue : IvBox3Keys.overlaps bA bB = true := by
          unfold IvBox3Keys.overlaps; rw [decide_eq_true_iff]
          refine ⟨BitVec.le_def.mpr (by omega), BitVec.le_def.mpr (by omega),
                  BitVec.le_def.mpr (by omega), BitVec.le_def.mpr (by omega),
                  BitVec.le_def.mpr (by omega), BitVec.le_def.mpr (by omega)⟩
        exact hQ 1#64 (by simp [htrue]) (fun h => absurd h (by decide))

/-! ## 2. `brep_ivbox3_union_wp` (fn 4) -/

public theorem brep_ivbox3_union_wp (Γ : Env) :
    ∀ xs m Q X, brepIvBox3UnionSpec xs m Q X → Func.wp Γ brep_ivbox3_union.body xs m Q X := by
  dsimp [brep_ivbox3_union]
  rintro ⟨dstPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨bA, bB, R, hWfA, hWfB, hax0, hax1, hay0, hay1, haz0, haz1,
     hbx0, hbx1, hby0, hby1, hbz0, hbz1, hmSlot, hQ⟩
  let u := IvBox3Keys.union bA bB
  have hWfU : u.Wf := (ivbox3Keys_union_sound bA bB hWfA hWfB).1
  obtain ⟨hok0, hok1, hok2, hok3, hok4, hok5, hmU⟩ := ivBox3Slot_store u hWfU hmSlot
  unfold Func.wp brep_ivbox3_union_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join1_pure u.xmin_k ?_ ?_
      · intro _
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join1_pure u.xmax_k ?_ ?_
            · intro _
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join1_pure u.ymin_k ?_ ?_
                  · intro _
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join1_pure u.ymax_k ?_ ?_
                        · intro _
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join1_pure u.zmin_k ?_ ?_
                              · intro _
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join1_pure u.zmax_k ?_ ?_
                                    · intro _
                                      sym =>
                                        fsteps
                                        tactic =>
                                          exact ⟨hok0, hok1, hok2, hok3, hok4, hok5, hQ _ hmU⟩
                                    · intro J hJ
                                      refine ⟨_, haz1, ?_⟩
                                      refine ⟨_, hbz1, ?_⟩
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have h : bB.zmax_k ≤ bA.zmax_k := BitVec.le_def.mpr hc
                                            have heq : u.zmax_k = bA.zmax_k := by
                                              simp [u, IvBox3Keys.union, h]
                                            refine ⟨_, haz1, ?_⟩
                                            simpa [vals, Arg.val, heq] using hJ
                                        · ftactic =>
                                            have h : ¬ bB.zmax_k ≤ bA.zmax_k := by
                                              rw [BitVec.le_def]; exact hc
                                            have heq : u.zmax_k = bB.zmax_k := by
                                              simp [u, IvBox3Keys.union, h]
                                            refine ⟨_, hbz1, ?_⟩
                                            simpa [vals, Arg.val, heq] using hJ
                              · intro J hJ
                                refine ⟨_, haz0, ?_⟩
                                refine ⟨_, hbz0, ?_⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have h : bA.zmin_k ≤ bB.zmin_k := BitVec.le_def.mpr hc
                                      have heq : u.zmin_k = bA.zmin_k := by
                                        simp [u, IvBox3Keys.union, h]
                                      refine ⟨_, haz0, ?_⟩
                                      simpa [vals, Arg.val, heq] using hJ
                                  · ftactic =>
                                      have h : ¬ bA.zmin_k ≤ bB.zmin_k := by
                                        rw [BitVec.le_def]; exact hc
                                      have heq : u.zmin_k = bB.zmin_k := by
                                        simp [u, IvBox3Keys.union, h]
                                      refine ⟨_, hbz0, ?_⟩
                                      simpa [vals, Arg.val, heq] using hJ
                        · intro J hJ
                          refine ⟨_, hay1, ?_⟩
                          refine ⟨_, hby1, ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have h : bB.ymax_k ≤ bA.ymax_k := BitVec.le_def.mpr hc
                                have heq : u.ymax_k = bA.ymax_k := by
                                  simp [u, IvBox3Keys.union, h]
                                refine ⟨_, hay1, ?_⟩
                                simpa [vals, Arg.val, heq] using hJ
                            · ftactic =>
                                have h : ¬ bB.ymax_k ≤ bA.ymax_k := by
                                  rw [BitVec.le_def]; exact hc
                                have heq : u.ymax_k = bB.ymax_k := by
                                  simp [u, IvBox3Keys.union, h]
                                refine ⟨_, hby1, ?_⟩
                                simpa [vals, Arg.val, heq] using hJ
                  · intro J hJ
                    refine ⟨_, hay0, ?_⟩
                    refine ⟨_, hby0, ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have h : bA.ymin_k ≤ bB.ymin_k := BitVec.le_def.mpr hc
                          have heq : u.ymin_k = bA.ymin_k := by
                            simp [u, IvBox3Keys.union, h]
                          refine ⟨_, hay0, ?_⟩
                          simpa [vals, Arg.val, heq] using hJ
                      · ftactic =>
                          have h : ¬ bA.ymin_k ≤ bB.ymin_k := by
                            rw [BitVec.le_def]; exact hc
                          have heq : u.ymin_k = bB.ymin_k := by
                            simp [u, IvBox3Keys.union, h]
                          refine ⟨_, hby0, ?_⟩
                          simpa [vals, Arg.val, heq] using hJ
            · intro J hJ
              refine ⟨_, hax1, ?_⟩
              refine ⟨_, hbx1, ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have h : bB.xmax_k ≤ bA.xmax_k := BitVec.le_def.mpr hc
                    have heq : u.xmax_k = bA.xmax_k := by
                      simp [u, IvBox3Keys.union, h]
                    refine ⟨_, hax1, ?_⟩
                    simpa [vals, Arg.val, heq] using hJ
                · ftactic =>
                    have h : ¬ bB.xmax_k ≤ bA.xmax_k := by
                      rw [BitVec.le_def]; exact hc
                    have heq : u.xmax_k = bB.xmax_k := by
                      simp [u, IvBox3Keys.union, h]
                    refine ⟨_, hbx1, ?_⟩
                    simpa [vals, Arg.val, heq] using hJ
      · intro J hJ
        refine ⟨_, hax0, ?_⟩
        refine ⟨_, hbx0, ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h : bA.xmin_k ≤ bB.xmin_k := BitVec.le_def.mpr hc
              have heq : u.xmin_k = bA.xmin_k := by
                simp [u, IvBox3Keys.union, h]
              refine ⟨_, hax0, ?_⟩
              simpa [vals, Arg.val, heq] using hJ
          · ftactic =>
              have h : ¬ bA.xmin_k ≤ bB.xmin_k := by
                rw [BitVec.le_def]; exact hc
              have heq : u.xmin_k = bB.xmin_k := by
                simp [u, IvBox3Keys.union, h]
              refine ⟨_, hbx0, ?_⟩
              simpa [vals, Arg.val, heq] using hJ

/-! ## 3. `brep_dop14_overlaps_wp` (fn 5) -/

private theorem dop14At_loads (p : BitVec 64) {lo hi : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Dop14At p lo hi ⋆ R) m) :
    lo.length = 7 ∧ hi.length = 7 ∧
    (∀ i, i < 7 → keyIsFinite (lo.getD i 0#64) = true ∧ keyIsFinite (hi.getD i 0#64) = true) ∧
    (∀ (i : BitVec 64), i.toNat < 7 →
      loadVal m i64 (p + i * 8#64) = some (lo.getD i.toNat 0#64) ∧
      loadVal m i64 (p + 56#64 + i * 8#64) = some (hi.getD i.toNat 0#64)) := by
  obtain ⟨m1, m2, hu, hd, ⟨hloL, hhiL, hloF, hhiF, harr⟩, hm2⟩ := sep_iff.mp hm
  have harrR : (array64 p (lo ++ hi) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, harr, hm2⟩
  refine ⟨hloL, hhiL, fun i hi7 => ?_, fun i hi7 => ?_⟩
  · have h1 : lo.getD i 0#64 ∈ lo := by
      rw [list_getD_eq_getElem (by omega)]; exact List.getElem_mem _
    have h2 : hi.getD i 0#64 ∈ hi := by
      rw [list_getD_eq_getElem (by omega)]; exact List.getElem_mem _
    exact ⟨hloF _ h1, hhiF _ h2⟩
  · have hldLo := loadVal_array64 (a := p) (xs := lo ++ hi) (i := i.toNat)
      (by simp [hloL, hhiL]; omega) harrR
    have hldHi := loadVal_array64 (a := p) (xs := lo ++ hi) (i := 7 + i.toNat)
      (by simp [hloL, hhiL]; omega) harrR
    have hptrLo : p + i * 8#64 = p + BitVec.ofNat 64 (8 * i.toNat) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hptrHi : p + 56#64 + i * 8#64 = p + BitVec.ofNat 64 (8 * (7 + i.toNat)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
    have hvalLo : (lo ++ hi)[i.toNat]'(by simp [hloL, hhiL]; omega) = lo.getD i.toNat 0#64 := by
      rw [List.getElem_append_left (by omega), list_getD_eq_getElem (by omega)]
    have hvalHi : (lo ++ hi)[7 + i.toNat]'(by simp [hloL, hhiL]; omega) = hi.getD i.toNat 0#64 := by
      rw [List.getElem_append_right (by omega), list_getD_eq_getElem (by omega)]
      simp [hloL]
    rw [hptrLo, hptrHi, hldLo, hldHi, hvalLo, hvalHi]
    exact ⟨rfl, rfl⟩

public theorem brep_dop14_overlaps_wp (Γ : Env) :
    ∀ xs m Q X, brepDop14OverlapsSpec xs m Q X → Func.wp Γ brep_dop14_overlaps.body xs m Q X := by
  dsimp [brep_dop14_overlaps]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨loA, hiA, loB, hiB, R, hm, hQ⟩
  have hmA : (Dop14At aPtr loA hiA ⋆ (Dop14At bPtr loB hiB ⋆ R)) m := by fperm hm
  have hmB : (Dop14At bPtr loB hiB ⋆ (Dop14At aPtr loA hiA ⋆ R)) m := by fperm hm
  obtain ⟨_, _, hfinA, hldA⟩ := dop14At_loads aPtr hmA
  obtain ⟨_, _, hfinB, hldB⟩ := dop14At_loads bPtr hmB
  unfold Func.wp brep_dop14_overlaps_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (i, ()) => i.toNat ≤ 7)
        (μ := fun (i, ()) => 7 - i.toNat)
      · fjump
        exact Nat.zero_le _
      · rename_i J hiLe ih
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < 7 := hc
              obtain ⟨hldALo, hldAHi⟩ := hldA i hiLt
              obtain ⟨hldBLo, hldBHi⟩ := hldB i hiLt
              refine ⟨_, by simpa [BitVec.add_assoc] using hldAHi, ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ⟨_, by simpa [BitVec.add_assoc] using hldBLo, ?_⟩
                  sym =>
                    fsteps_nogrp
                    · tactic => exact Or.inl rfl
                    · tactic =>
                        intro _
                        have hlt : hiA.getD i.toNat 0#64 < loB.getD i.toNat 0#64 :=
                          BitVec.lt_def.mpr hc
                        exact dop14_disjoint_sound loA hiA loB hiB hfinA hfinB
                          ⟨i.toNat, hiLt, Or.inl hlt⟩
                    · ftactic =>
                        refine ⟨_, by simpa [BitVec.add_assoc] using hldBHi, ?_⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine ⟨_, by simpa [BitVec.add_assoc] using hldALo, ?_⟩
                            sym =>
                              fsteps_nogrp
                              · tactic => exact Or.inl rfl
                              · tactic =>
                                  intro _
                                  have hlt : hiB.getD i.toNat 0#64 < loA.getD i.toNat 0#64 :=
                                    BitVec.lt_def.mpr hc
                                  exact dop14_disjoint_sound loA hiA loB hiB hfinA hfinB
                                    ⟨i.toNat, hiLt, Or.inr hlt⟩
                              · tactic =>
                                  have hstep : (i + 1).toNat = i.toNat + 1 := by
                                    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  omega
                              · tactic =>
                                  have hstep : (i + 1).toNat = i.toNat + 1 := by
                                    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  omega
          · tactic => exact Or.inr rfl
          · tactic => intro h; exact absurd h (by decide)

/-! ## 4. `brep_orient2d_i128_wp` (fn 18) -/

private theorem bv64_sub_toInt_of_abs_lt {a b : BitVec 64}
    (h : (b.toInt - a.toInt).natAbs < 2 ^ 61) :
    (b - a).toInt = b.toInt - a.toInt := by
  rw [BitVec.toInt_sub]
  have hpow : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_abs_toNat_of_abs_lt {x : BitVec 64} (h : x.toInt.natAbs < 2 ^ 61) :
    (if x.toInt < 0 then 0#64 - x else x).toNat = x.toInt.natAbs := by
  have hpow : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
  by_cases hx : x.toInt < 0
  · simp only [hx, ↓reduceIte, BitVec.zero_sub, BitVec.toNat_neg]
    have hxt := BitVec.toInt_eq_toNat_cond x
    have hlt := x.isLt
    split at hxt <;> omega
  · simp only [hx, ↓reduceIte]
    have hxt := BitVec.toInt_eq_toNat_cond x
    have hlt := x.isLt
    split at hxt <;> omega

private theorem umul128_hi_lo_eq (a b : BitVec 64) :
    (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat * 2 ^ 64 +
      (a * b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul]
  have hhi : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  rw [Nat.mod_eq_of_lt hhi]
  exact Nat.div_add_mod' (a.toNat * b.toNat) (2 ^ 64)

private theorem bv64_xor_01 (a b : Bool) :
    ((if a then 1#64 else 0#64) ^^^ (if b then 1#64 else 0#64)) =
      if (a ^^ b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> decide

private theorem bv64_neg_ofInt (z : Int) :
    0#64 - BitVec.ofInt 64 z = BitVec.ofInt 64 (-z) := by
  rw [BitVec.zero_sub, BitVec.ofInt_neg]

public theorem brep_orient2d_i128_wp (Γ : Env) :
    ∀ xs m Q X, brepOrient2dI128Spec xs m Q X → Func.wp Γ brep_orient2d_i128.body xs m Q X := by
  dsimp [brep_orient2d_i128]
  rintro ⟨ax, ay, bx, by_, cx, cy, ⟨⟩⟩ m Q X ⟨hdx1, hdy1, hdx2, hdy2, hQ⟩
  let dx1 := bx - ax; let dy1 := by_ - ay; let dx2 := cx - ax; let dy2 := cy - ay
  have hdx1I : dx1.toInt = bx.toInt - ax.toInt := bv64_sub_toInt_of_abs_lt hdx1
  have hdy1I : dy1.toInt = by_.toInt - ay.toInt := bv64_sub_toInt_of_abs_lt hdy1
  have hdx2I : dx2.toInt = cx.toInt - ax.toInt := bv64_sub_toInt_of_abs_lt hdx2
  have hdy2I : dy2.toInt = cy.toInt - ay.toInt := bv64_sub_toInt_of_abs_lt hdy2
  let b_d1n := decide (bx.toInt - ax.toInt < 0)
  let b_d2n := decide (cy.toInt - ay.toInt < 0)
  let b_e1n := decide (by_.toInt - ay.toInt < 0)
  let b_e2n := decide (cx.toInt - ax.toInt < 0)
  let b_n1 := b_d1n ^^ b_d2n
  let b_n2 := b_e1n ^^ b_e2n
  let v_d1n : BitVec 64 := if b_d1n then 1#64 else 0#64
  let v_d2n : BitVec 64 := if b_d2n then 1#64 else 0#64
  let v_e1n : BitVec 64 := if b_e1n then 1#64 else 0#64
  let v_e2n : BitVec 64 := if b_e2n then 1#64 else 0#64
  let v_adx1 : BitVec 64 := if b_d1n then 0#64 - dx1 else dx1
  let v_ady2 : BitVec 64 := if b_d2n then 0#64 - dy2 else dy2
  let v_ady1 : BitVec 64 := if b_e1n then 0#64 - dy1 else dy1
  let v_adx2 : BitVec 64 := if b_e2n then 0#64 - dx2 else dx2
  have hadx1 : v_adx1.toNat = (bx.toInt - ax.toInt).natAbs := by
    have h := bv64_abs_toNat_of_abs_lt (x := dx1) (by rw [hdx1I]; exact hdx1)
    simpa [v_adx1, b_d1n, hdx1I] using h
  have hady2 : v_ady2.toNat = (cy.toInt - ay.toInt).natAbs := by
    have h := bv64_abs_toNat_of_abs_lt (x := dy2) (by rw [hdy2I]; exact hdy2)
    simpa [v_ady2, b_d2n, hdy2I] using h
  have hady1 : v_ady1.toNat = (by_.toInt - ay.toInt).natAbs := by
    have h := bv64_abs_toNat_of_abs_lt (x := dy1) (by rw [hdy1I]; exact hdy1)
    simpa [v_ady1, b_e1n, hdy1I] using h
  have hadx2 : v_adx2.toNat = (cx.toInt - ax.toInt).natAbs := by
    have h := bv64_abs_toNat_of_abs_lt (x := dx2) (by rw [hdx2I]; exact hdx2)
    simpa [v_adx2, b_e2n, hdx2I] using h
  unfold Func.wp brep_orient2d_i128_body
  sym =>
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_d1n ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          have hb : b_d1n = true := by
            dsimp only [b_d1n]; rw [decide_eq_true_iff, ← hdx1I]
            exact (BitVec.slt_iff_toInt_lt.mp hc)
          simpa [vals, Arg.val, v_d1n, hb] using hJ
      · tactic =>
          have hb : b_d1n = false := by
            dsimp only [b_d1n]; rw [decide_eq_false_iff_not, ← hdx1I]
            intro h; exact absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          simpa [vals, Arg.val, v_d1n, hb] using hJ
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_d2n ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          have hb : b_d2n = true := by
            dsimp only [b_d2n]; rw [decide_eq_true_iff, ← hdy2I]
            exact (BitVec.slt_iff_toInt_lt.mp hc)
          simpa [vals, Arg.val, v_d2n, hb] using hJ
      · tactic =>
          have hb : b_d2n = false := by
            dsimp only [b_d2n]; rw [decide_eq_false_iff_not, ← hdy2I]
            intro h; exact absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          simpa [vals, Arg.val, v_d2n, hb] using hJ
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_e1n ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          have hb : b_e1n = true := by
            dsimp only [b_e1n]; rw [decide_eq_true_iff, ← hdy1I]
            exact (BitVec.slt_iff_toInt_lt.mp hc)
          simpa [vals, Arg.val, v_e1n, hb] using hJ
      · tactic =>
          have hb : b_e1n = false := by
            dsimp only [b_e1n]; rw [decide_eq_false_iff_not, ← hdy1I]
            intro h; exact absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          simpa [vals, Arg.val, v_e1n, hb] using hJ
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_e2n ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          have hb : b_e2n = true := by
            dsimp only [b_e2n]; rw [decide_eq_true_iff, ← hdx2I]
            exact (BitVec.slt_iff_toInt_lt.mp hc)
          simpa [vals, Arg.val, v_e2n, hb] using hJ
      · tactic =>
          have hb : b_e2n = false := by
            dsimp only [b_e2n]; rw [decide_eq_false_iff_not, ← hdx2I]
            intro h; exact absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          simpa [vals, Arg.val, v_e2n, hb] using hJ
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_adx1 ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          have hb : b_d1n = true := by cases h : b_d1n <;> simp [v_d1n, h] at hc ⊢
          simpa [vals, Arg.val, v_adx1, hb] using hJ
      · tactic =>
          have hb : b_d1n = false := by cases h : b_d1n <;> simp [v_d1n, h] at hc ⊢
          simpa [vals, Arg.val, v_adx1, hb] using hJ
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_ady2 ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          have hb : b_d2n = true := by cases h : b_d2n <;> simp [v_d2n, h] at hc ⊢
          simpa [vals, Arg.val, v_ady2, hb] using hJ
      · tactic =>
          have hb : b_d2n = false := by cases h : b_d2n <;> simp [v_d2n, h] at hc ⊢
          simpa [vals, Arg.val, v_ady2, hb] using hJ
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_ady1 ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          have hb : b_e1n = true := by cases h : b_e1n <;> simp [v_e1n, h] at hc ⊢
          simpa [vals, Arg.val, v_ady1, hb] using hJ
      · tactic =>
          have hb : b_e1n = false := by cases h : b_e1n <;> simp [v_e1n, h] at hc ⊢
          simpa [vals, Arg.val, v_ady1, hb] using hJ
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_adx2 ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          have hb : b_e2n = true := by cases h : b_e2n <;> simp [v_e2n, h] at hc ⊢
          simpa [vals, Arg.val, v_adx2, hb] using hJ
      · tactic =>
          have hb : b_e2n = false := by cases h : b_e2n <;> simp [v_e2n, h] at hc ⊢
          simpa [vals, Arg.val, v_adx2, hb] using hJ
    ftactic => intro _
    fsteps_nogrp
    ftactic =>
      have hn1Eq : v_d1n ^^^ v_d2n = if b_n1 then 1#64 else 0#64 := bv64_xor_01 b_d1n b_d2n
      have hn2Eq : v_e1n ^^^ v_e2n = if b_n2 then 1#64 else 0#64 := bv64_xor_01 b_e1n b_e2n
      generalize h_p1lo : v_adx1 * v_ady2 = p1lo
      generalize h_p1hi : BitVec.ofNat 64 (v_adx1.toNat * v_ady2.toNat / 2 ^ 64) = p1hi
      generalize h_p2lo : v_ady1 * v_adx2 = p2lo
      generalize h_p2hi : BitVec.ofNat 64 (v_ady1.toNat * v_adx2.toNat / 2 ^ 64) = p2hi
      generalize v_d1n ^^^ v_d2n = vn1 at hn1Eq ⊢
      generalize v_e1n ^^^ v_e2n = vn2 at hn2Eq ⊢
      have hp1_raw : p1hi.toNat * 2 ^ 64 + p1lo.toNat =
          (bx.toInt - ax.toInt).natAbs * (cy.toInt - ay.toInt).natAbs := by
        rw [← h_p1hi, ← h_p1lo, umul128_hi_lo_eq, hadx1, hady2]
      have hp2_raw : p2hi.toNat * 2 ^ 64 + p2lo.toNat =
          (by_.toInt - ay.toInt).natAbs * (cx.toInt - ax.toInt).natAbs := by
        rw [← h_p2hi, ← h_p2lo, umul128_hi_lo_eq, hady1, hadx2]
      clear h_p1lo h_p1hi h_p2lo h_p2hi hadx1 hady2 hady1 hadx2 v_adx1 v_ady2 v_ady1 v_adx2
        v_d1n v_d2n v_e1n v_e2n hdx1I hdy1I hdx2I hdy2I dx1 dy1 dx2 dy2
      generalize hbn1 : b_n1 = n1 at hn1Eq
      generalize hbn2 : b_n2 = n2 at hn2Eq
      let p1 : Nat := p1hi.toNat * 2 ^ 64 + p1lo.toNat
      let p2 : Nat := p2hi.toNat * 2 ^ 64 + p2lo.toNat
      have hsign := orient2d_sign_of_mag_cmp
        ax.toInt ay.toInt bx.toInt by_.toInt cx.toInt cy.toInt
        n1 n2 p1 p2 hbn1.symm hbn2.symm hp1_raw hp2_raw
      have hcmp :=
        u128_cmp_of_hi_lo (p1hi := p1hi.toNat) (p2hi := p2hi.toNat) p1lo.isLt p2lo.isLt
      let v_z1 : BitVec 64 := if p1 = 0 then 1#64 else 0#64
      let v_z2 : BitVec 64 := if p2 = 0 then 1#64 else 0#64
      let mcInt : Int := if p1 > p2 then 1 else if p1 < p2 then -1 else 0
      refine wp_join1_pure v_z1 ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          rename_i hhi
          have h0 : p1 = 0 := by dsimp only [p1]; rw [hhi, hc]; rfl
          simpa [vals, Arg.val, v_z1, h0] using hJ
      · tactic =>
          have hnz : p1 ≠ 0 := by
            dsimp only [p1]; intro h0
            have hlo0 : p1lo.toNat = 0 := by omega
            exact hc (BitVec.eq_of_toNat_eq hlo0)
          simpa [vals, Arg.val, v_z1, hnz] using hJ
      · tactic =>
          have hnz : p1 ≠ 0 := by
            dsimp only [p1]; intro h0
            have hhi0 : p1hi.toNat = 0 := by omega
            exact hc (BitVec.eq_of_toNat_eq hhi0)
          simpa [vals, Arg.val, v_z1, hnz] using hJ
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_z2 ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps
      · tactic =>
          rename_i hhi
          have h0 : p2 = 0 := by dsimp only [p2]; rw [hhi, hc]; rfl
          simpa [vals, Arg.val, v_z2, h0] using hJ
      · tactic =>
          have hnz : p2 ≠ 0 := by
            dsimp only [p2]; intro h0
            have hlo0 : p2lo.toNat = 0 := by omega
            exact hc (BitVec.eq_of_toNat_eq hlo0)
          simpa [vals, Arg.val, v_z2, hnz] using hJ
      · tactic =>
          have hnz : p2 ≠ 0 := by
            dsimp only [p2]; intro h0
            have hhi0 : p2hi.toNat = 0 := by omega
            exact hc (BitVec.eq_of_toNat_eq hhi0)
          simpa [vals, Arg.val, v_z2, hnz] using hJ
    ftactic =>
      intro _
      have hz1_nz : v_z1 ≠ 0 → p1 = 0 := fun h => by by_cases h0 : p1 = 0 <;> simp [v_z1, h0] at h ⊢
      have hz1_0 : v_z1 = 0 → p1 ≠ 0 := fun h => by by_cases h0 : p1 = 0 <;> simp [v_z1, h0] at h ⊢
      have hz2_nz : v_z2 ≠ 0 → p2 = 0 := fun h => by by_cases h0 : p2 = 0 <;> simp [v_z2, h0] at h ⊢
      have hz2_0 : v_z2 = 0 → p2 ≠ 0 := fun h => by by_cases h0 : p2 = 0 <;> simp [v_z2, h0] at h ⊢
      have hn1_nz : vn1 ≠ 0 → n1 = true := fun h => by cases hb : n1 <;> simp [hn1Eq, hb] at h ⊢
      have hn1_0 : vn1 = 0 → n1 = false := fun h => by cases hb : n1 <;> simp [hn1Eq, hb] at h ⊢
      have hn2_nz : vn2 ≠ 0 → n2 = true := fun h => by cases hb : n2 <;> simp [hn2Eq, hb] at h ⊢
      have hn2_0 : vn2 = 0 → n2 = false := fun h => by cases hb : n2 <;> simp [hn2Eq, hb] at h ⊢
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join0_same (¬ (p1 = 0 ∧ p2 = 0)) ?_ ?_; rotate_left
    · ftactic => intro J hJ
      fsteps_nogrp
      · ftactic =>
          rename_i hz1_ne
          have h2 : p2 = 0 := hz2_nz hc
          have h1 : p1 = 0 := hz1_nz hz1_ne
          rw [← hsign] at hQ; simpa [h1, h2] using hQ
      · ftactic => exact fun h => hz2_0 hc h.2
      · ftactic => exact fun h => hz1_0 hc h.1
    ftactic => intro _ hnotBoth
    fsteps_nogrp
    · ftactic =>
        have h1 : p1 = 0 := hz1_nz hc
        have h2 : p2 ≠ 0 := fun h => hnotBoth ⟨h1, h⟩
      fsteps
      · tactic =>
          have hn2 : n2 = true := hn2_nz hc
          rw [← hsign] at hQ; simpa [h1, h2, hn2] using hQ
      · tactic =>
          have hn2 : n2 = false := hn2_0 hc
          rw [← hsign] at hQ; simpa [h1, h2, hn2] using hQ
    · ftactic =>
        have h2 : p2 = 0 := hz2_nz hc
        have h1 : p1 ≠ 0 := fun h => hnotBoth ⟨h, h2⟩
      fsteps
      · tactic =>
          have hn1 : n1 = true := hn1_nz hc
          rw [← hsign] at hQ; simpa [h1, h2, hn1] using hQ
      · tactic =>
          have hn1 : n1 = false := hn1_0 hc
          rw [← hsign] at hQ; simpa [h1, h2, hn1] using hQ
    · ftactic =>
        rename_i hz1_eq hz2_eq
        have hneV : vn1 ≠ vn2 := hc
        have h1 : p1 ≠ 0 := hz1_0 hz1_eq
        have h2 : p2 ≠ 0 := hz2_0 hz2_eq
        have hne : n1 ≠ n2 := fun heq => hneV (by rw [hn1Eq, hn2Eq, heq])
      fsteps
      · tactic =>
          have hn1 : n1 = true := hn1_nz hc
          have hn2 : n2 = false := by cases h : n2 <;> simp [hn1, h] at hne ⊢
          rw [← hsign] at hQ; simpa [h1, h2, hn1, hn2] using hQ
      · tactic =>
          have hn1 : n1 = false := hn1_0 hc
          have hn2 : n2 = true := by cases h : n2 <;> simp [hn1, h] at hne ⊢
          rw [← hsign] at hQ; simpa [h1, h2, hn1, hn2] using hQ
    · ftactic =>
        rename_i hz1_eq hz2_eq
        have heqV : vn1 = vn2 := hc
        have h1 : p1 ≠ 0 := hz1_0 hz1_eq
        have h2 : p2 ≠ 0 := hz2_0 hz2_eq
        have heqn : n1 = n2 := by
          cases ha : n1 <;> cases hb : n2 <;> simp [hn1Eq, hn2Eq, ha, hb] at heqV ⊢
        refine wp_join1_pure (BitVec.ofInt 64 mcInt) ?_ ?_; rotate_left
      · ftactic =>
          intro Jmc hJmc
          generalize hmcV : BitVec.ofInt 64 mcInt = mcVal at hJmc
        fsteps
        · tactic =>
            have hhiNeN : p1hi.toNat ≠ p2hi.toNat :=
              fun h => ‹p1hi ≠ p2hi› (BitVec.eq_of_toNat_eq h)
            have hmc : mcVal = 1#64 := by
              rw [← hmcV]; dsimp only [mcInt]; rw [← hcmp]; simp [hhiNeN, hc]
            simpa [hmc] using hJmc
        · tactic =>
            have hhiNeN : p1hi.toNat ≠ p2hi.toNat :=
              fun h => ‹p1hi ≠ p2hi› (BitVec.eq_of_toNat_eq h)
            have hmc : mcVal = BitVec.ofInt 64 (-1) := by
              rw [← hmcV]; dsimp only [mcInt]; rw [← hcmp]; simp [hhiNeN, hc]
            simpa [hmc] using hJmc
        · tactic =>
            have hhiEqN : p1hi.toNat = p2hi.toNat := congrArg BitVec.toNat ‹p1hi = p2hi›
            have hloNeN : p1lo.toNat ≠ p2lo.toNat :=
              fun h => ‹p1lo ≠ p2lo› (BitVec.eq_of_toNat_eq h)
            have hmc : mcVal = 1#64 := by
              rw [← hmcV]; dsimp only [mcInt]; rw [← hcmp]; simp [hhiEqN, hloNeN, hc]
            simpa [hmc] using hJmc
        · tactic =>
            have hhiEqN : p1hi.toNat = p2hi.toNat := congrArg BitVec.toNat ‹p1hi = p2hi›
            have hloNeN : p1lo.toNat ≠ p2lo.toNat :=
              fun h => ‹p1lo ≠ p2lo› (BitVec.eq_of_toNat_eq h)
            have hmc : mcVal = BitVec.ofInt 64 (-1) := by
              rw [← hmcV]; dsimp only [mcInt]; rw [← hcmp]; simp [hhiEqN, hloNeN, hc]
            simpa [hmc] using hJmc
        · tactic =>
            have hhiEqN : p1hi.toNat = p2hi.toNat := congrArg BitVec.toNat ‹p1hi = p2hi›
            have hloEqN : p1lo.toNat = p2lo.toNat := congrArg BitVec.toNat hc
            have hmc : mcVal = 0#64 := by
              rw [← hmcV]; dsimp only [mcInt]; rw [← hcmp]; simp [hhiEqN, hloEqN]
            simpa [hmc] using hJmc
      ftactic => intro _
      fsteps
      · tactic =>
          have hn1 : n1 = true := hn1_nz hc
          have hn2 : n2 = true := heqn.symm.trans hn1
          rw [← hsign] at hQ; rw [bv64_neg_ofInt]; simpa [h1, h2, hn1, hn2, mcInt] using hQ
      · tactic =>
          have hn1 : n1 = false := hn1_0 hc
          have hn2 : n2 = false := heqn.symm.trans hn1
          rw [← hsign] at hQ; simpa [h1, h2, hn1, hn2, mcInt] using hQ

#assert_std3 brep_ivbox3_overlaps_wp
#assert_std3 brep_ivbox3_union_wp
#assert_std3 brep_dop14_overlaps_wp
#assert_std3 brep_orient2d_i128_wp

end LeanQbe.T.Examples.BRep.Proofs

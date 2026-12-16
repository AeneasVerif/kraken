/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Spec.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalMath
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalCoreWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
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
# FrameCalc V2.10 Geometry & Seam/Pinch WP Proofs (`BRep/Proofs/PolyBoolTotalGeomWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for the `5` geometric
predicates & seam/dihedral kernels (`hom_pt_eq`, `hom_edge_isect`, `check_bsp_wf`, `dihedral_lt`,
`cancel_coplanar_seams`) plus shared array/slot separation-logic helpers reused by
`PolyBoolTotalWp.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared Array, Slot, & RO-Lift Helpers for Higher-Level Producers -/

public theorem bv64_mul_const_add (p : BitVec 64) (s k : Nat) :
    p + BitVec.ofNat 64 (s * k) + BitVec.ofNat 64 s = p + BitVec.ofNat 64 (s * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mul_succ, Nat.add_mod_mod, Nat.mod_add_mod]

public theorem pbtU64Slots_to_array {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtU64Slots p n ⋆ R) m) :
    ∃ xs : List Nat, xs.length = n ∧ (PbtU64ArrayAt p xs ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, harr⟩, h2⟩ := sep_iff.mp hm
  refine ⟨ws.map BitVec.toNat, by simp [hlen], sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨?_, ?_⟩, h2⟩⟩
  · intro x hx; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; exact w.isLt
  · have heq : (ws.map BitVec.toNat).map (BitVec.ofNat 64) = ws := by
      have hId : BitVec.ofNat 64 ∘ BitVec.toNat = id := funext fun w => by simp
      rw [List.map_map, hId, List.map_id]
    rwa [heq]

public theorem pbtU64ArrayAt_to_slots {p : BitVec 64} {xs : List Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (PbtU64ArrayAt p xs ⋆ R) m) :
    (PbtU64Slots p xs.length ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, harr⟩, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨xs.map (BitVec.ofNat 64), by simp, harr⟩, h2⟩

public theorem pbtPinchHeRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {it : PbtPinchHeModel} (hm : (P ⋆ Eq mR) m) (hR : PbtPinchHeRoAt p it mR) :
    PbtPinchHeRoAt p it m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  exact ⟨hR.1, hR.2.1, pbtNumRoAt_lift hm hR.2.2.1, pbtNumRoAt_lift hm hR.2.2.2.1,
    loadVal_frame hEq hR.2.2.2.2.1, loadVal_frame hEq hR.2.2.2.2.2⟩

public theorem pbtPinchHeRoArrayAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {base : BitVec 64}
    {items : List PbtPinchHeModel} (hm : (P ⋆ Eq mR) m) (hR : PbtPinchHeRoArrayAt base items mR) :
    PbtPinchHeRoArrayAt base items m :=
  ⟨hR.1, fun i hi => pbtPinchHeRoAt_lift hm (hR.2 i hi)⟩

public theorem pbtHomPtRoArrayAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {base : BitVec 64}
    {pts : List PbtHomPtModel} (hm : (P ⋆ Eq mR) m) (hR : PbtHomPtRoArrayAt base pts mR) :
    PbtHomPtRoArrayAt base pts m :=
  ⟨hR.1, fun i hi => pbtHomPtRoAt_lift hm (hR.2 i hi)⟩

public theorem pbtCellHeRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {e : PbtCellHeModel} (hm : (P ⋆ Eq mR) m) (hR : PbtCellHeRoAt p e mR) :
    PbtCellHeRoAt p e m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hR with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

public theorem pbtCellHeRoArrayAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {base : BitVec 64}
    {hes : List PbtCellHeModel} (hm : (P ⋆ Eq mR) m) (hR : PbtCellHeRoArrayAt base hes mR) :
    PbtCellHeRoArrayAt base hes m :=
  ⟨hR.1, fun i hi => pbtCellHeRoAt_lift hm (hR.2 i hi)⟩

public theorem pbtPolyRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {poly : PbtPolyModel} (hm : (P ⋆ Eq mR) m) (hR : PbtPolyRoAt p poly mR) :
    PbtPolyRoAt p poly m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hR with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

public theorem pbtPolyAt_to_slot {p : BitVec 64} {poly : PbtPolyModel} {m : Mem 64}
    (h : PbtPolyAt p poly m) : PbtPolySlot p m := ⟨_, rfl, h.2.2.2.2.2.2.2.2⟩

public theorem pbtPolyAt_to_slot_sep {p : BitVec 64} {poly : PbtPolyModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtPolyAt p poly ⋆ R) m) :
    (PbtPolySlot p ⋆ R) m := sep_mono (fun _ => pbtPolyAt_to_slot) hm

public theorem pbtPolyAt_to_ro {p : BitVec 64} {poly : PbtPolyModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtPolyAt p poly ⋆ R) m) :
    PbtPolyRoAt p poly m := by
  obtain ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, h4, h5, h6, h7, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p [BitVec.ofNat 64 poly.planeId, BitVec.ofNat 64 poly.vStart,
      BitVec.ofNat 64 poly.vCount, BitVec.ofNat 64 poly.srcSolid, BitVec.ofNat 64 poly.faceId,
      BitVec.ofNat 64 poly.flipped, BitVec.ofNat 64 poly.pad0, BitVec.ofNat 64 poly.pad1] ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    by simpa using loadVal_array64 (i := 0) (by simp) hA,
    by simpa using loadVal_array64 (i := 1) (by simp) hA,
    by simpa using loadVal_array64 (i := 2) (by simp) hA,
    by simpa using loadVal_array64 (i := 3) (by simp) hA,
    by simpa using loadVal_array64 (i := 4) (by simp) hA,
    by simpa using loadVal_array64 (i := 5) (by simp) hA,
    by simpa using loadVal_array64 (i := 6) (by simp) hA,
    by simpa using loadVal_array64 (i := 7) (by simp) hA⟩

public theorem pbtPolySlot_store {p : BitVec 64} (poly : PbtPolyModel)
    (h0 : poly.planeId < 2 ^ 64) (h1 : poly.vStart < 2 ^ 64) (h2 : poly.vCount < 2 ^ 64)
    (h3 : poly.srcSolid < 2 ^ 64) (h4 : poly.faceId < 2 ^ 64) (h5 : poly.flipped < 2 ^ 64)
    (h6 : poly.pad0 < 2 ^ 64) (h7 : poly.pad1 < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtPolySlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 poly.planeId)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 poly.vStart)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 poly.vCount)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 poly.srcSolid)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 poly.faceId)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 poly.flipped)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 poly.pad0)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 poly.pad1)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ (PbtPolyAt p poly ⋆ R) m8 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_pbt] at harr
    have hs0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.planeId) (fperm% hs0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.vStart) (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.vCount) (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.srcSolid) (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    obtain ⟨ok4, m5⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.faceId) (fperm% m4 : (cell64 (p + 32#64) w4 ⋆ _) _)
    obtain ⟨ok5, m6⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.flipped) (fperm% m5 : (cell64 (p + 40#64) w5 ⋆ _) _)
    obtain ⟨ok6, m7⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.pad0) (fperm% m6 : (cell64 (p + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, m8⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.pad1) (fperm% m7 : (cell64 (p + 56#64) w7 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
    have hmA : (array64 p [BitVec.ofNat 64 poly.planeId, BitVec.ofNat 64 poly.vStart,
        BitVec.ofNat 64 poly.vCount, BitVec.ofNat 64 poly.srcSolid, BitVec.ofNat 64 poly.faceId,
        BitVec.ofNat 64 poly.flipped, BitVec.ofNat 64 poly.pad0, BitVec.ofNat 64 poly.pad1] ⋆ R)
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m
          i64 p (BitVec.ofNat 64 poly.planeId)) i64 (p + 8#64) (BitVec.ofNat 64 poly.vStart))
          i64 (p + 16#64) (BitVec.ofNat 64 poly.vCount)) i64 (p +
            24#64) (BitVec.ofNat 64 poly.srcSolid))
          i64 (p + 32#64) (BitVec.ofNat 64 poly.faceId)) i64 (p +
            40#64) (BitVec.ofNat 64 poly.flipped))
          i64 (p + 48#64) (BitVec.ofNat 64 poly.pad0)) i64 (p +
            56#64) (BitVec.ofNat 64 poly.pad1)) := by
      rw [array64_eight_eq_pbt]; exact fperm% m8
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmA
    exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨h0, h1, h2, h3, h4, h5, h6, h7, hA'⟩, hB'⟩

public theorem bv64_add_mul_step (base : BitVec 64) (s k : Nat) :
    base + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * k) = base + BitVec.ofNat 64 (s * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mul_succ, Nat.add_comm (s * k), Nat.add_mod_mod, Nat.mod_add_mod]

public theorem pbtHomPtArrayAt_snoc (base : BitVec 64) (pts : List PbtHomPtModel)
    (pt : PbtHomPtModel) :
    PbtHomPtArrayAt base (pts ++ [pt]) =
      (PbtHomPtArrayAt base pts ⋆ PbtHomPtAt (base + BitVec.ofNat 64 (128 * pts.length)) pt) := by
  induction pts generalizing base with
  | nil =>
    simp only [List.nil_append, PbtHomPtArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero, sep_emp]; sep_perm!
  | cons x rest ih =>
    simp only [List.cons_append, PbtHomPtArrayAt, List.length_cons]
    rw [ih (base + 128#64)]
    have hEq := bv64_add_mul_step base 128 rest.length
    rw [show BitVec.ofNat 64 128 = 128#64 from rfl] at hEq; rw [hEq]; sep_perm!

public theorem pbtHomPtArrayAt_ro {base : BitVec 64} {pts : List PbtHomPtModel} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < pts.length)
    (hm : (PbtHomPtArrayAt base pts ⋆ R) m) :
    PbtHomPtRoAt (base + BitVec.ofNat 64 (128 * i)) (pts[i]'hi) m := by
  induction pts generalizing base i R with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero,
        List.getElem_cons_zero]
      unfold PbtHomPtArrayAt PbtHomPtAt at hm
      exact ⟨pbtNumAt_to_ro (fperm% hm : (PbtNumAt base x.x ⋆ _) m),
             pbtNumAt_to_ro (fperm% hm : (PbtNumAt (base + 32#64) x.y ⋆ _) m),
             pbtNumAt_to_ro (fperm% hm : (PbtNumAt (base + 64#64) x.z ⋆ _) m),
             pbtNumAt_to_ro (fperm% hm : (PbtNumAt (base + 96#64) x.w ⋆ _) m)⟩
    | succ k =>
      have hk : k < rest.length := by simp at hi; omega
      unfold PbtHomPtArrayAt at hm
      have hsub := ih (base := base + 128#64) (i := k) hk
        (fperm% hm : (PbtHomPtArrayAt (base + 128#64) rest ⋆ _) m)
      have hEq := bv64_add_mul_step base 128 k
      rw [show BitVec.ofNat 64 128 = 128#64 from rfl] at hEq; rwa [hEq] at hsub

public theorem pbtNumArrayAt_snoc (base : BitVec 64) (ns : List PbtNumModel) (n : PbtNumModel) :
    PbtNumArrayAt base (ns ++ [n]) =
      (PbtNumArrayAt base ns ⋆ PbtNumAt (base + BitVec.ofNat 64 (32 * ns.length)) n) := by
  induction ns generalizing base with
  | nil =>
    simp only [List.nil_append, PbtNumArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero, sep_emp]; sep_perm!
  | cons x rest ih =>
    simp only [List.cons_append, PbtNumArrayAt, List.length_cons]
    rw [ih (base + 32#64)]
    have hEq := bv64_add_mul_step base 32 rest.length
    rw [show BitVec.ofNat 64 32 = 32#64 from rfl] at hEq; rw [hEq]; sep_perm!

public theorem pbtNumArrayAt_to_slots (base : BitVec 64) (ns : List PbtNumModel)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtNumArrayAt base ns ⋆ R) m) :
    (PbtNumSlots base ns.length ⋆ R) m := by
  induction ns generalizing base R with
  | nil => simpa [PbtNumArrayAt, PbtNumSlots] using hm
  | cons x rest ih =>
    simp only [PbtNumArrayAt, PbtNumSlots, List.length_cons] at hm ⊢
    have h1 := pbtNumAt_to_slot_sep (fperm% hm : (PbtNumAt base x ⋆ _) m)
    have h2 := ih (base + 32#64) (fperm% h1 : (PbtNumArrayAt (base + 32#64) rest ⋆ _) m)
    exact fperm% h2

public theorem pbtNumSlots_append (base : BitVec 64) (a b : Nat) :
    PbtNumSlots base (a + b) =
      (PbtNumSlots base a ⋆ PbtNumSlots (base + BitVec.ofNat 64 (32 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, PbtNumSlots, Nat.mul_zero,
      BitVec.add_zero]; sep_perm!
  | succ k ih =>
    rw [Nat.succ_add]; simp only [PbtNumSlots]
    rw [ih (base + 32#64)]
    have hEq := bv64_add_mul_step base 32 k
    rw [show BitVec.ofNat 64 32 = 32#64 from rfl] at hEq; rw [hEq]; sep_perm!

public theorem pbtNumArrayAt_ro {base : BitVec 64} {ns : List PbtNumModel} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < ns.length)
    (hm : (PbtNumArrayAt base ns ⋆ R) m) :
    PbtNumRoAt (base + BitVec.ofNat 64 (32 * i)) (ns[i]'hi) m := by
  induction ns generalizing base i R with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero,
        List.getElem_cons_zero]
      unfold PbtNumArrayAt at hm
      exact pbtNumAt_to_ro (fperm% hm : (PbtNumAt base x ⋆ _) m)
    | succ k =>
      have hk : k < rest.length := by simp at hi; omega
      unfold PbtNumArrayAt at hm
      have hsub := ih (base := base + 32#64) (i := k) hk
        (fperm% hm : (PbtNumArrayAt (base + 32#64) rest ⋆ _) m)
      have hEq := bv64_add_mul_step base 32 k
      rw [show BitVec.ofNat 64 32 = 32#64 from rfl] at hEq; rwa [hEq] at hsub

public theorem pbtPolyArrayAt_snoc (base : BitVec 64) (ps : List PbtPolyModel)
    (p : PbtPolyModel) :
    PbtPolyArrayAt base (ps ++ [p]) =
      (PbtPolyArrayAt base ps ⋆ PbtPolyAt (base + BitVec.ofNat 64 (64 * ps.length)) p) := by
  induction ps generalizing base with
  | nil =>
    simp only [List.nil_append, PbtPolyArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero, sep_emp]; sep_perm!
  | cons x rest ih =>
    simp only [List.cons_append, PbtPolyArrayAt, List.length_cons]
    rw [ih (base + 64#64)]
    have hEq := bv64_add_mul_step base 64 rest.length
    rw [show BitVec.ofNat 64 64 = 64#64 from rfl] at hEq; rw [hEq]; sep_perm!

/-! ## 2. `brep_pbt_hom_pt_eq_wp` (`7`) & `brep_pbt_copy_pt_wp` (`9`) -/

private theorem pbt_drop2_wp {p0 p1 : BitVec 64} {n0 n1 : PbtNumModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (PbtNumAt p0 n0 ⋆ PbtNumAt p1 n1 ⋆ R) m) :
    (PbtNumSlot p0 ⋆ PbtNumSlot p1 ⋆ R) m :=
  fperm% (pbtNumAt_to_slot_sep (fperm% (pbtNumAt_to_slot_sep (fperm% hm : (PbtNumAt p0 n0 ⋆ _) m)) :
    (PbtNumAt p1 n1 ⋆ _) m))

public theorem brep_pbt_hom_pt_eq_wp (Γ : Env)
    (hCmp : Γ.Has "brep_pbt_bi_cmp" brepPbtBiCmpSpec)
    (hMul : Γ.Has "brep_pbt_bi_mul" brepPbtBiMulSpec) :
    ∀ xs m Q X, brepPbtHomPtEqSpec xs m Q X →
      Func.wp Γ brep_pbt_hom_pt_eq.body xs m Q X := by
  dsimp [brep_pbt_hom_pt_eq]
  rintro ⟨arenaPtr, pPtr, qPtr, ⟨⟩⟩ m Q X ⟨st, p, q, R, hInP, hInQ, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : (PbtArenaAt arenaPtr st ⋆ Eq mR) m := sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩
  obtain ⟨hPRoR, hQRoR⟩ := hRoR mR hRm
  have hPRo := pbtHomPtRoAt_lift hmEq0 hPRoR; have hQRo := pbtHomPtRoAt_lift hmEq0 hQRoR
  obtain ⟨limbsPtr, tmpPtr, hWf0, _, lTmp, hm8⟩ := pbtArenaAt_open8 hmEq0
  have hRetInv : ∀ hInv : ¬ ((0 < p.w.len ∧ p.w.neg = 0) ∧ (0 < q.w.len ∧ q.w.neg = 0)),
      Q (6#64, ()) m := fun hInv =>
    hQ 6#64 st m hWf0 (pbtArenaExtends_refl st) ⟨fun _ => hInv, fun _ => rfl⟩ hm0
      (fun _ => ⟨rfl, rfl⟩) (fun hv => absurd hv hInv)
  unfold Func.wp brep_pbt_hom_pt_eq_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt hPRo.2.2.2.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
        exact hRetInv (fun h => by
          have := bv64_eq0_nat hPRo.2.2.2.2.1 (by assumption); omega)
    ftactic =>
    have hpwPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 p.w.len ≠ 0#64)
    apply wp_load64_add_pbt hPRo.2.2.2.2.2.2.2.2.2.1; sym =>
      fsteps_nogrp
      · ftactic =>
          exact hRetInv (fun h => by
            have := bv64_ne0_pos (by assumption : BitVec.ofNat 64 p.w.neg ≠ 0#64); omega)
      ftactic =>
      have hpwNeg0 := bv64_eq0_nat hPRo.2.2.2.2.2.1 (by assumption)
      apply wp_load64_add_pbt hQRo.2.2.2.2.2.2.2.2.1; sym =>
        fsteps_nogrp
        · ftactic =>
            exact hRetInv (fun h => by
              have := bv64_eq0_nat hQRo.2.2.2.2.1 (by assumption); omega)
        ftactic =>
        have hqwPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 q.w.len ≠ 0#64)
        apply wp_load64_add_pbt hQRo.2.2.2.2.2.2.2.2.2.1; sym =>
          fsteps_nogrp
          · ftactic =>
              exact hRetInv (fun h => by
                have := bv64_ne0_pos (by assumption : BitVec.ofNat 64 q.w.neg ≠ 0#64); omega)
          ftactic =>
          have hqwNeg0 := bv64_eq0_nat hQRo.2.2.2.2.2.1 (by assumption)
          have hVal := And.intro (And.intro hpwPos hpwNeg0) (And.intro hqwPos hqwNeg0)
          have hCap0 : ∀ st' m', st'.Wf → st.Extends st' →
              (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot tmpPtr ⋆
               PbtNumSlot (tmpPtr + 32#64) ⋆ PbtNumSlot (tmpPtr + 64#64) ⋆
               PbtNumSlot (tmpPtr + 96#64) ⋆ PbtNumSlot (tmpPtr + 128#64) ⋆
               PbtNumSlot (tmpPtr + 160#64) ⋆ PbtNumSlot (tmpPtr + 192#64) ⋆
               PbtNumSlot (tmpPtr + 224#64) ⋆ Eq mR) m' → Q (5#64, ()) m' :=
            fun st' m' hWf' hE' hm' => hQ 5#64 st' m' hWf' hE'
              ⟨fun h => absurd h (by decide), fun hn => absurd hVal hn⟩
              (sep_eq_to_pred_pbt hRm (pbtArenaAt_close8 (fperm% hm')))
              (fun hn => absurd hVal hn) (fun _ => Or.inl rfl)
          have hRet0 : ∀ st' m', st'.Wf → st.Extends st' →
              homPtEq (p.toHomPt3 st.limbs) (q.toHomPt3 st.limbs) = false →
              (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot tmpPtr ⋆
               PbtNumSlot (tmpPtr + 32#64) ⋆ PbtNumSlot (tmpPtr + 64#64) ⋆
               PbtNumSlot (tmpPtr + 96#64) ⋆ PbtNumSlot (tmpPtr + 128#64) ⋆
               PbtNumSlot (tmpPtr + 160#64) ⋆ PbtNumSlot (tmpPtr + 192#64) ⋆
               PbtNumSlot (tmpPtr + 224#64) ⋆ Eq mR) m' → Q (0#64, ()) m' :=
            fun st' m' hWf' hE' hF hm' => hQ 0#64 st' m' hWf' hE'
              ⟨fun h => absurd h (by decide), fun hn => absurd hVal hn⟩
              (sep_eq_to_pred_pbt hRm (pbtArenaAt_close8 (fperm% hm')))
              (fun hn => absurd hVal hn) (fun _ => Or.inr (by rw [hF]; rfl))
          apply wp_load64_pbt lTmp; sym => fsteps_nogrp; ftactic =>
          dsimp only; rw [bv64_idx32_0]
          refine wp_pbt_mul_ret hMul (pbtArenaExtends_refl st) hInP.1 hInQ.2.2.2 (fperm% hm8)
            (fun m' hm' =>
              ⟨pbtNumRoAt_lift (fperm% hm') hPRoR.1, pbtNumRoAt_lift (fperm% hm') hQRoR.2.2.2⟩)
            (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE' (fperm% hm'))
            fun st1 t0 m1 hWf1 hE01 _ ht0In ht0V hm1 => ?_
          have ⟨hQ1, _⟩ := pbtHomPtInArena_extends hWf0 hWf1 hE01 hInQ
          have ⟨hP1, _⟩ := pbtHomPtInArena_extends hWf0 hWf1 hE01 hInP
          sym => fsteps_nogrp; ftactic =>
          dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
          refine wp_pbt_mul_ret hMul hE01 hQ1.1 hP1.2.2.2 (fperm% hm1)
            (fun m' hm' =>
              ⟨pbtNumRoAt_lift (fperm% hm') hQRoR.1, pbtNumRoAt_lift (fperm% hm') hPRoR.2.2.2⟩)
            (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
              (fperm% (pbtNumAt_to_slot_sep (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆ _) m'))))
            fun st2 t1 m2 hWf2 hE02 hE12 ht1In ht1V hm2 => ?_
          have ⟨ht0_2, ht0_2V⟩ := pbtNumInArena_extends hWf1 hWf2 hE12 ht0In
          have ⟨lL2, hArr2⟩ :=
            pbtArenaLimbsAt_load_limbs (fperm% hm2 : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st2 ⋆
              _) m2)
          have hm2S :=
            pbt_drop2_wp (fperm% hm2 : (PbtNumAt tmpPtr t0 ⋆ PbtNumAt (tmpPtr + 32#64) t1 ⋆ _) m2)
          apply wp_load64_pbt lL2; sym => fsteps_nogrp; ftactic =>
          dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 1#64 32#64]
          apply pbt_call_bi_cmp hCmp hArr2 (pbtNumAt_to_ro (fperm% hm2 : (PbtNumAt tmpPtr t0 ⋆
            _) m2))
            (pbtNumAt_to_ro (fperm% hm2 : (PbtNumAt (tmpPtr + 32#64) t1 ⋆ _) m2)) ht0_2.2 ht1In.2
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hNe : pbtNumVal st2.limbs t0 ≠ pbtNumVal st2.limbs t1 := fun heq =>
                (by assumption : BitVec.ofInt 64 _ ≠ 0#64)
                  (by rw [heq, Int.sub_self, show pbtIntSign 0 = 0 by decide]; rfl)
              have ⟨_, hqx⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInQ.1
              have ⟨_, hpw⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInP.2.2.2
              rw [ht0_2V, ht0V, ht1V, hqx, hpw] at hNe
              exact hRet0 st2 m2 hWf2 hE02 (by unfold homPtEq PbtHomPtModel.toHomPt3; simp [hNe])
                (fperm% hm2S)
            ftactic =>
            have hEqX : pbtNumVal st.limbs p.x * pbtNumVal st.limbs q.w =
                pbtNumVal st.limbs q.x * pbtNumVal st.limbs p.w := by
              have h1 := pbt_intSign_bv_eq0 (by assumption)
              have ⟨_, hqx⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInQ.1
              have ⟨_, hpw⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInP.2.2.2
              rw [ht0_2V, ht0V, ht1V, hqx, hpw] at h1; omega
            have ⟨hP2, _⟩ := pbtHomPtInArena_extends hWf0 hWf2 hE02 hInP
            have ⟨hQ2, _⟩ := pbtHomPtInArena_extends hWf0 hWf2 hE02 hInQ
            dsimp only; rw [bv64_idx32_0]
            refine wp_pbt_mul_ret hMul hE02 hP2.2.1 hQ2.2.2.2 (fperm% hm2S)
              (fun m' hm' =>
                ⟨pbtNumRoAt_lift (fperm% hm') hPRoR.2.1, pbtNumRoAt_lift (fperm% hm') hQRoR.2.2.2⟩)
              (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE' (fperm% hm'))
              fun st3 t2 m3 hWf3 hE03 _ ht2In ht2V hm3 => ?_
            have ⟨hQ3, _⟩ := pbtHomPtInArena_extends hWf0 hWf3 hE03 hInQ
            have ⟨hP3, _⟩ := pbtHomPtInArena_extends hWf0 hWf3 hE03 hInP
            sym => fsteps_nogrp; ftactic =>
            dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
            refine wp_pbt_mul_ret hMul hE03 hQ3.2.1 hP3.2.2.2 (fperm% hm3)
              (fun m' hm' =>
                ⟨pbtNumRoAt_lift (fperm% hm') hQRoR.2.1, pbtNumRoAt_lift (fperm% hm') hPRoR.2.2.2⟩)
              (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
                (fperm% (pbtNumAt_to_slot_sep (fperm% hm' : (PbtNumAt tmpPtr t2 ⋆ _) m'))))
              fun st4 t3 m4 hWf4 hE04 hE34 ht3In ht3V hm4 => ?_
            have ⟨ht2_4, ht2_4V⟩ := pbtNumInArena_extends hWf3 hWf4 hE34 ht2In
            have ⟨lL4, hArr4⟩ :=
              pbtArenaLimbsAt_load_limbs (fperm% hm4 :
                (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st4 ⋆ _) m4)
            have hm4S :=
              pbt_drop2_wp (fperm% hm4 : (PbtNumAt tmpPtr t2 ⋆ PbtNumAt (tmpPtr + 32#64) t3 ⋆ _) m4)
            apply wp_load64_pbt lL4; sym => fsteps_nogrp; ftactic =>
            dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 1#64 32#64]
            apply pbt_call_bi_cmp hCmp hArr4 (pbtNumAt_to_ro (fperm% hm4 : (PbtNumAt tmpPtr t2 ⋆
              _) m4))
              (pbtNumAt_to_ro (fperm% hm4 : (PbtNumAt (tmpPtr + 32#64) t3 ⋆ _) m4)) ht2_4.2 ht3In.2
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hNe : pbtNumVal st4.limbs t2 ≠ pbtNumVal st4.limbs t3 := fun heq =>
                  (by assumption : BitVec.ofInt 64 _ ≠ 0#64)
                    (by rw [heq, Int.sub_self, show pbtIntSign 0 = 0 by decide]; rfl)
                have ⟨_, hpy⟩ := pbtNumInArena_extends hWf0 hWf2 hE02 hInP.2.1
                have ⟨_, hqw⟩ := pbtNumInArena_extends hWf0 hWf2 hE02 hInQ.2.2.2
                have ⟨_, hqy⟩ := pbtNumInArena_extends hWf0 hWf3 hE03 hInQ.2.1
                have ⟨_, hpw⟩ := pbtNumInArena_extends hWf0 hWf3 hE03 hInP.2.2.2
                rw [ht2_4V, ht2V, ht3V, hpy, hqw, hqy, hpw] at hNe
                exact hRet0 st4 m4 hWf4 hE04 (by unfold homPtEq PbtHomPtModel.toHomPt3; simp [hNe])
                  (fperm% hm4S)
              ftactic =>
              have hEqY : pbtNumVal st.limbs p.y * pbtNumVal st.limbs q.w =
                  pbtNumVal st.limbs q.y * pbtNumVal st.limbs p.w := by
                have h1 := pbt_intSign_bv_eq0 (by assumption)
                have ⟨_, hpy⟩ := pbtNumInArena_extends hWf0 hWf2 hE02 hInP.2.1
                have ⟨_, hqw⟩ := pbtNumInArena_extends hWf0 hWf2 hE02 hInQ.2.2.2
                have ⟨_, hqy⟩ := pbtNumInArena_extends hWf0 hWf3 hE03 hInQ.2.1
                have ⟨_, hpw⟩ := pbtNumInArena_extends hWf0 hWf3 hE03 hInP.2.2.2
                rw [ht2_4V, ht2V, ht3V, hpy, hqw, hqy, hpw] at h1; omega
              have ⟨hP4, _⟩ := pbtHomPtInArena_extends hWf0 hWf4 hE04 hInP
              have ⟨hQ4, _⟩ := pbtHomPtInArena_extends hWf0 hWf4 hE04 hInQ
              dsimp only; rw [bv64_idx32_0]
              refine wp_pbt_mul_ret hMul hE04 hP4.2.2.1 hQ4.2.2.2 (fperm% hm4S)
                (fun m' hm' =>
                  ⟨pbtNumRoAt_lift (fperm% hm') hPRoR.2.2.1,
                    pbtNumRoAt_lift (fperm% hm') hQRoR.2.2.2⟩)
                (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE' (fperm% hm'))
                fun st5 t4 m5 hWf5 hE05 _ ht4In ht4V hm5 => ?_
              have ⟨hQ5, _⟩ := pbtHomPtInArena_extends hWf0 hWf5 hE05 hInQ
              have ⟨hP5, _⟩ := pbtHomPtInArena_extends hWf0 hWf5 hE05 hInP
              sym => fsteps_nogrp; ftactic =>
              dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
              refine wp_pbt_mul_ret hMul hE05 hQ5.2.2.1 hP5.2.2.2 (fperm% hm5)
                (fun m' hm' =>
                  ⟨pbtNumRoAt_lift (fperm% hm') hQRoR.2.2.1,
                    pbtNumRoAt_lift (fperm% hm') hPRoR.2.2.2⟩)
                (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
                  (fperm% (pbtNumAt_to_slot_sep (fperm% hm' : (PbtNumAt tmpPtr t4 ⋆ _) m'))))
                fun st6 t5 m6 hWf6 hE06 hE56 ht5In ht5V hm6 => ?_
              have ⟨ht4_6, ht4_6V⟩ := pbtNumInArena_extends hWf5 hWf6 hE56 ht4In
              have ⟨lL6, hArr6⟩ :=
                pbtArenaLimbsAt_load_limbs (fperm% hm6 :
                  (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st6 ⋆ _) m6)
              have hm6S :=
                pbt_drop2_wp (fperm% hm6 : (PbtNumAt tmpPtr t4 ⋆ PbtNumAt (tmpPtr + 32#64) t5 ⋆
                  _) m6)
              apply wp_load64_pbt lL6; sym => fsteps_nogrp; ftactic =>
              dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 1#64 32#64]
              apply pbt_call_bi_cmp hCmp hArr6 (pbtNumAt_to_ro (fperm% hm6 : (PbtNumAt tmpPtr t4 ⋆
                _) m6))
                (pbtNumAt_to_ro (fperm% hm6 : (PbtNumAt (tmpPtr + 32#64) t5 ⋆
                  _) m6)) ht4_6.2 ht5In.2
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hNe : pbtNumVal st6.limbs t4 ≠ pbtNumVal st6.limbs t5 := fun heq =>
                    (by assumption : BitVec.ofInt 64 _ ≠ 0#64)
                      (by rw [heq, Int.sub_self, show pbtIntSign 0 = 0 by decide]; rfl)
                  have ⟨_, hpz⟩ := pbtNumInArena_extends hWf0 hWf4 hE04 hInP.2.2.1
                  have ⟨_, hqw⟩ := pbtNumInArena_extends hWf0 hWf4 hE04 hInQ.2.2.2
                  have ⟨_, hqz⟩ := pbtNumInArena_extends hWf0 hWf5 hE05 hInQ.2.2.1
                  have ⟨_, hpw⟩ := pbtNumInArena_extends hWf0 hWf5 hE05 hInP.2.2.2
                  rw [ht4_6V, ht4V, ht5V, hpz, hqw, hqz, hpw] at hNe
                  exact hRet0 st6 m6 hWf6 hE06
                    (by unfold homPtEq PbtHomPtModel.toHomPt3; simp [hNe]) (fperm% hm6S)
                · ftactic =>
                  have hEqZ : pbtNumVal st.limbs p.z * pbtNumVal st.limbs q.w =
                      pbtNumVal st.limbs q.z * pbtNumVal st.limbs p.w := by
                    have h1 := pbt_intSign_bv_eq0 (by assumption)
                    have ⟨_, hpz⟩ := pbtNumInArena_extends hWf0 hWf4 hE04 hInP.2.2.1
                    have ⟨_, hqw⟩ := pbtNumInArena_extends hWf0 hWf4 hE04 hInQ.2.2.2
                    have ⟨_, hqz⟩ := pbtNumInArena_extends hWf0 hWf5 hE05 hInQ.2.2.1
                    have ⟨_, hpw⟩ := pbtNumInArena_extends hWf0 hWf5 hE05 hInP.2.2.2
                    rw [ht4_6V, ht4V, ht5V, hpz, hqw, hqz, hpw] at h1; omega
                  have hEqT : homPtEq (p.toHomPt3 st.limbs) (q.toHomPt3 st.limbs) = true := by
                    unfold homPtEq PbtHomPtModel.toHomPt3; simp [hEqX, hEqY, hEqZ]
                  exact hQ 1#64 st6 m6 hWf6 hE06 ⟨fun h => absurd h (by decide), fun hn =>
                    absurd hVal hn⟩
                    (sep_eq_to_pred_pbt hRm (pbtArenaAt_close8 (fperm% hm6S)))
                    (fun hn => absurd hVal hn) (fun _ => Or.inr (by rw [hEqT]; rfl))

#assert_std3 brep_pbt_hom_pt_eq_wp

/-! ## 3. `brep_pbt_hom_edge_isect_wp` (`8`), `brep_pbt_check_bsp_wf_wp` (`11`),
        & `brep_pbt_dihedral_lt_wp` (`14`) -/

public theorem brep_pbt_hom_edge_isect_wp (Γ : Env)
    (hAdd : Γ.Has "brep_pbt_bi_add_sub" brepPbtBiAddSubSpec)
    (hMul : Γ.Has "brep_pbt_bi_mul" brepPbtBiMulSpec) :
    ∀ xs m Q X, brepPbtHomEdgeIsectSpec xs m Q X →
      Func.wp Γ brep_pbt_hom_edge_isect.body xs m Q X := by
  dsimp [brep_pbt_hom_edge_isect]
  rintro ⟨arenaPtr, p0Ptr, p1Ptr, e0Ptr, e1Ptr, outPtr, ⟨⟩⟩ m Q X
    ⟨st, p0, p1, e0, e1, R, hInP0, hInP1, hInE0, hInE1, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtArenaAt arenaPtr st ⋆ PbtHomPtSlot outPtr) ⋆ R) m)
  have hmEq0 : (PbtArenaAt arenaPtr st ⋆ (PbtHomPtSlot outPtr ⋆ Eq mR)) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hP0RoR, hP1RoR, hE0RoR, hE1RoR⟩ := hRoR mR hRm
  have hP0Ro := pbtHomPtRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hP0RoR
  have hP1Ro := pbtHomPtRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hP1RoR
  have hE0Ro := pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hE0RoR
  have hE1Ro := pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hE1RoR
  obtain ⟨limbsPtr, tmpPtr, hWf0, _, lTmp, hm8⟩ := pbtArenaAt_open8 hmEq0
  have hRetInv : ∀ hInv : ¬ ((0 < p0.w.len ∧ p0.w.neg = 0) ∧ (0 < p1.w.len ∧ p1.w.neg = 0) ∧
      0 < e0.len ∧ 0 < e1.len ∧ e0.neg ≠ e1.neg), Q (6#64, ()) m := fun hInv =>
    hQ 6#64 st m (Or.inr (Or.inr rfl)) hWf0 (pbtArenaExtends_refl st)
      ⟨fun _ => hInv, fun _ => rfl⟩ (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => hm0)
  unfold Func.wp brep_pbt_hom_edge_isect_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt hP0Ro.2.2.2.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
        exact hRetInv (fun h => by
          have := bv64_eq0_nat hP0Ro.2.2.2.2.1 (by assumption); omega)
    ftactic =>
    have hp0wPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 p0.w.len ≠ 0#64)
    apply wp_load64_add_pbt hP0Ro.2.2.2.2.2.2.2.2.2.1; sym =>
      fsteps_nogrp
      · ftactic =>
          exact hRetInv (fun h => by
            have := bv64_ne0_pos (by assumption : BitVec.ofNat 64 p0.w.neg ≠ 0#64); omega)
      ftactic =>
      have hp0wNeg0 := bv64_eq0_nat hP0Ro.2.2.2.2.2.1 (by assumption)
      apply wp_load64_add_pbt hP1Ro.2.2.2.2.2.2.2.2.1; sym =>
        fsteps_nogrp
        · ftactic =>
            exact hRetInv (fun h => by
              have := bv64_eq0_nat hP1Ro.2.2.2.2.1 (by assumption); omega)
        ftactic =>
        have hp1wPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 p1.w.len ≠ 0#64)
        apply wp_load64_add_pbt hP1Ro.2.2.2.2.2.2.2.2.2.1; sym =>
          fsteps_nogrp
          · ftactic =>
              exact hRetInv (fun h => by
                have := bv64_ne0_pos (by assumption : BitVec.ofNat 64 p1.w.neg ≠ 0#64); omega)
          ftactic =>
          have hp1wNeg0 := bv64_eq0_nat hP1Ro.2.2.2.2.2.1 (by assumption)
          apply wp_load64_pbt hE0Ro.2.2.2.2.2.1; sym =>
            fsteps_nogrp
            · ftactic =>
                exact hRetInv (fun h => by
                  have := bv64_eq0_nat hE0Ro.2.1 (by assumption); omega)
            ftactic =>
            have he0Pos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 e0.len ≠ 0#64)
            apply wp_load64_pbt hE1Ro.2.2.2.2.2.1; sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hRetInv (fun h => by
                    have := bv64_eq0_nat hE1Ro.2.1 (by assumption); omega)
              ftactic =>
              have he1Pos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 e1.len ≠ 0#64)
              apply wp_load64_pbt hE0Ro.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_pbt hE1Ro.2.2.2.2.2.2.1; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hEq :=
                    congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 e0.neg =
                      BitVec.ofNat 64 e1.neg)
                  rw [bv64_ofNat_toNat_pbt hE0Ro.2.2.1, bv64_ofNat_toNat_pbt hE1Ro.2.2.1] at hEq
                  exact hRetInv (fun h => h.2.2.2.2 hEq)
                ftactic =>
                have hNegNe : e0.neg ≠ e1.neg := fun h =>
                  (by assumption : BitVec.ofNat 64 e0.neg ≠ BitVec.ofNat 64 e1.neg) (by rw [h])
                have hVal : (0 < p0.w.len ∧ p0.w.neg = 0) ∧ (0 < p1.w.len ∧ p1.w.neg = 0) ∧
                    0 < e0.len ∧ 0 < e1.len ∧ e0.neg ≠ e1.neg :=
                  ⟨⟨hp0wPos, hp0wNeg0⟩, ⟨hp1wPos, hp1wNeg0⟩, he0Pos, he1Pos, hNegNe⟩
                let s0 : PbtNumModel := ⟨e1.off, e1.len, 0, 0⟩
                let s1 : PbtNumModel := ⟨e0.off, e0.len, 0, 0⟩
                have hInS0 : PbtNumInArena st s0 :=
                  ⟨hInE1.1, hInE1.2.1, hInE1.2.2.1, Nat.zero_le _, fun _ => rfl,
                   hInE1.2.2.2.2.2.1, hInE1.2.2.2.2.2.2⟩
                have hInS1 : PbtNumInArena st s1 :=
                  ⟨hInE0.1, hInE0.2.1, hInE0.2.2.1, Nat.zero_le _, fun _ => rfl,
                   hInE0.2.2.2.2.2.1, hInE0.2.2.2.2.2.2⟩
                obtain ⟨ok00, ok01, ok02, ok03, hmS0⟩ := pbtNumSlot_store s0
                  hE1Ro.1 hE1Ro.2.1 (by dsimp [s0]; decide) (by dsimp [s0]; decide)
                  (fperm% hm8 : (PbtNumSlot tmpPtr ⋆ _) m)
                obtain ⟨ok10, ok11, ok12, ok13, hmS1⟩ := pbtNumSlot_store s1
                  hE0Ro.1 hE0Ro.2.1 (by dsimp [s1]; decide) (by dsimp [s1]; decide)
                  (fperm% hmS0 : (PbtNumSlot (tmpPtr + 32#64) ⋆ _) _)
                have hLift1 : ∀ {p : BitVec 64} {v : BitVec 64} {P : Mem 64 → Prop} {mc : Mem 64},
                    (PbtNumSlot p ⋆ P ⋆ Eq mR) mc →
                    ∃ Q1 : Mem 64 → Prop, (Q1 ⋆ Eq mR) (storeMem mc i64 p v) := by
                  intro p v P mc hmc
                  obtain ⟨m1, m2, hu', hdj', ⟨ws, hws, harr⟩, h2⟩ :=
                    sep_iff.mp (fperm% hmc : (PbtNumSlot p ⋆ (P ⋆ Eq mR)) mc)
                  match ws, hws, harr with
                  | [w0, w1, w2, w3], _, harr =>
                    rw [array64_four_eq_pbt] at harr
                    obtain ⟨_, h1⟩ :=
                      store_cell64 v (fperm% (sep_iff.mpr ⟨m1, m2, hu', hdj', harr,
                        h2⟩) : (cell64 p w0 ⋆ _) mc)
                    exact ⟨_, fperm% h1⟩
                obtain ⟨_, hm01⟩ := hLift1 (v :=
                  BitVec.ofNat 64 e1.off) (fperm% hm8 : (PbtNumSlot tmpPtr ⋆ _ ⋆ Eq mR) m)
                obtain ⟨_, hm11⟩ := hLift1 (v :=
                  BitVec.ofNat 64 e0.off) (fperm% hmS0 : (PbtNumSlot (tmpPtr + 32#64) ⋆ _ ⋆
                    Eq mR) _)
                apply wp_load64_pbt lTmp; sym => fsteps_nogrp; ftactic =>
                apply wp_load64_pbt hE1Ro.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_0]
                apply wp_store64_pbt ok00; sym => fsteps_nogrp; ftactic =>
                apply wp_load64_pbt (pbtNumRoAt_lift hm01 hE1RoR).2.2.2.2.2.1; sym =>
                  fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_0]
                apply wp_store64_pbt ok01; sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_0]
                apply wp_store64_imm_pbt ok02; sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_0]
                apply wp_store64_imm_pbt ok03; sym => fsteps_nogrp; ftactic =>
                apply wp_load64_pbt (pbtNumRoAt_lift (fperm% hmS0 : (_ ⋆ Eq mR) _) hE0RoR).2.2.2.2.1
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
                apply wp_store64_pbt ok10; sym => fsteps_nogrp; ftactic =>
                apply wp_load64_pbt (pbtNumRoAt_lift hm11 hE0RoR).2.2.2.2.2.1; sym =>
                  fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
                apply wp_store64_pbt ok11; sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
                apply wp_store64_imm_pbt ok12; sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
                apply wp_store64_imm_pbt ok13; sym => fsteps_nogrp; ftactic =>
                unfold PbtHomPtSlot at hmS1
                have hCap : ∀ st' m', st'.Wf → st.Extends st' →
                    (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
                     PbtNumAt tmpPtr s0 ⋆ PbtNumAt (tmpPtr + 32#64) s1 ⋆
                     PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
                     PbtNumSlot (tmpPtr + 128#64) ⋆ PbtNumSlot (tmpPtr + 160#64) ⋆
                     PbtNumSlot (tmpPtr + 192#64) ⋆ PbtNumSlot (tmpPtr + 224#64) ⋆
                     PbtNumSlot outPtr ⋆ PbtNumSlot (outPtr + 32#64) ⋆
                     PbtNumSlot (outPtr + 64#64) ⋆ PbtNumSlot (outPtr + 96#64) ⋆ Eq mR) m' →
                    Q (5#64, ()) m' := fun st' m' hWf' hE' hm' =>
                  hQ 5#64 st' m' (Or.inr (Or.inl rfl)) hWf' hE'
                    ⟨fun h => absurd h (by decide), fun hn => absurd hVal hn⟩
                    (fun hn => absurd hVal hn)
                    (fun h => absurd h (by decide))
                    (fun _ => by
                      unfold PbtHomPtSlot
                      exact fperm% (sep_eq_to_pred_pbt hRm (fperm% (pbtArenaAt_close8
                        (fperm% (pbt_drop2_wp (fperm% hm' : (PbtNumAt tmpPtr s0 ⋆
                          PbtNumAt (tmpPtr + 32#64) s1 ⋆ _) m')))) : (_ ⋆ Eq mR) m')))
                -- X coordinate
                dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 2#64 64#64]
                refine wp_pbt_mul_ret hMul (pbtArenaExtends_refl st) hInS0 hInP0.1 (fperm% hmS1)
                  (fun m' hm' =>
                    ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumRoAt_lift (fperm% hm') hP0RoR.1⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE' (fperm% hm'))
                  fun st1 t2 m1 hWf1 hE01 _ ht2In ht2V hm1 => ?_
                have ⟨hS1_1, hS1_1V⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInS1
                have ⟨hP1_1, _⟩ := pbtHomPtInArena_extends hWf0 hWf1 hE01 hInP1
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 1#64 32#64, bv64_idx32_k _ 3#64 96#64]
                refine wp_pbt_mul_ret hMul hE01 hS1_1 hP1_1.1 (fperm% hm1)
                  (fun m' hm' =>
                    ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumRoAt_lift (fperm% hm') hP1RoR.1⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbtNumAt_to_slot_sep (fperm% hm' : (PbtNumAt (tmpPtr + 64#64) t2 ⋆
                      _) m'))))
                  fun st2 t3 m2 hWf2 hE02 hE12 ht3In ht3V hm2 => ?_
                have ⟨ht2_2, ht2_2V⟩ := pbtNumInArena_extends hWf1 hWf2 hE12 ht2In
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 2#64 64#64, bv64_idx32_k _ 3#64 96#64]
                refine wp_pbt_add_ret hAdd hE02 ht2_2 ht3In (fperm% hm2)
                  (fun m' hm' => ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumAt_to_ro (fperm% hm')⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbt_drop2_wp (fperm% hm' : (PbtNumAt (tmpPtr + 64#64) t2 ⋆
                      PbtNumAt (tmpPtr + 96#64) t3 ⋆ _) m'))))
                  fun st3 rx m3 hWf3 hE03 _ hRxIn hRxV hm3 => ?_
                have hm3S := pbt_drop2_wp (fperm% hm3 : (PbtNumAt (tmpPtr + 64#64) t2 ⋆
                  PbtNumAt (tmpPtr + 96#64) t3 ⋆ _) m3)
                have hRxEq0 : pbtNumVal st3.limbs rx =
                    pbtNumVal st.limbs s0 * pbtNumVal st.limbs p0.x +
                    pbtNumVal st.limbs s1 * pbtNumVal st.limbs p1.x := by
                  have ⟨_, hp1x⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInP1.1
                  rw [hRxV, ht2_2V, ht2V, ht3V, hS1_1V, hp1x]
                -- Y coordinate
                have ⟨hS0_3, hS0_3V⟩ := pbtNumInArena_extends hWf0 hWf3 hE03 hInS0
                have ⟨hP0_3, _⟩ := pbtHomPtInArena_extends hWf0 hWf3 hE03 hInP0
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 2#64 64#64]
                refine wp_pbt_mul_ret hMul hE03 hS0_3 hP0_3.2.1 (fperm% hm3S)
                  (fun m' hm' =>
                    ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumRoAt_lift (fperm% hm') hP0RoR.2.1⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbtNumAt_to_slot_sep (fperm% hm' : (PbtNumAt outPtr rx ⋆ _) m'))))
                  fun st4 t2y m4 hWf4 hE04 hE34 ht2yIn ht2yV hm4 => ?_
                have ⟨hS1_4, hS1_4V⟩ := pbtNumInArena_extends hWf0 hWf4 hE04 hInS1
                have ⟨hP1_4, _⟩ := pbtHomPtInArena_extends hWf0 hWf4 hE04 hInP1
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 1#64 32#64, bv64_idx32_k _ 3#64 96#64]
                refine wp_pbt_mul_ret hMul hE04 hS1_4 hP1_4.2.1 (fperm% hm4)
                  (fun m' hm' =>
                    ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumRoAt_lift (fperm% hm') hP1RoR.2.1⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbt_drop2_wp (fperm% hm' : (PbtNumAt outPtr rx ⋆
                      PbtNumAt (tmpPtr + 64#64) t2y ⋆ _) m'))))
                  fun st5 t3y m5 hWf5 hE05 hE45 ht3yIn ht3yV hm5 => ?_
                have ⟨ht2y_5, ht2y_5V⟩ := pbtNumInArena_extends hWf4 hWf5 hE45 ht2yIn
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 2#64 64#64, bv64_idx32_k _ 3#64 96#64]
                refine wp_pbt_add_ret hAdd hE05 ht2y_5 ht3yIn (fperm% hm5)
                  (fun m' hm' => ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumAt_to_ro (fperm% hm')⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbtNumAt_to_slot_sep (fperm% (pbt_drop2_wp (fperm% hm' :
                      (PbtNumAt (tmpPtr + 64#64) t2y ⋆ PbtNumAt (tmpPtr + 96#64) t3y ⋆ _) m')) :
                      (PbtNumAt outPtr rx ⋆ _) m'))))
                  fun st6 ry m6 hWf6 hE06 hE56 hRyIn hRyV hm6 => ?_
                have hm6S := pbt_drop2_wp (fperm% hm6 : (PbtNumAt (tmpPtr + 64#64) t2y ⋆
                  PbtNumAt (tmpPtr + 96#64) t3y ⋆ _) m6)
                have hE36 := pbtArenaExtends_trans hE34 (pbtArenaExtends_trans hE45 hE56)
                have hRyEq0 : pbtNumVal st6.limbs ry =
                    pbtNumVal st.limbs s0 * pbtNumVal st.limbs p0.y +
                    pbtNumVal st.limbs s1 * pbtNumVal st.limbs p1.y := by
                  have ⟨_, hp0y⟩ := pbtNumInArena_extends hWf0 hWf3 hE03 hInP0.2.1
                  have ⟨_, hp1y⟩ := pbtNumInArena_extends hWf0 hWf4 hE04 hInP1.2.1
                  rw [hRyV, ht2y_5V, ht2yV, ht3yV, hS0_3V, hS1_4V, hp0y, hp1y]
                -- Z coordinate
                have ⟨hS0_6, hS0_6V⟩ := pbtNumInArena_extends hWf0 hWf6 hE06 hInS0
                have ⟨hP0_6, _⟩ := pbtHomPtInArena_extends hWf0 hWf6 hE06 hInP0
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 2#64 64#64]
                refine wp_pbt_mul_ret hMul hE06 hS0_6 hP0_6.2.2.1 (fperm% hm6S)
                  (fun m' hm' =>
                    ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumRoAt_lift (fperm% hm') hP0RoR.2.2.1⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbt_drop2_wp (fperm% hm' : (PbtNumAt outPtr rx ⋆
                      PbtNumAt (outPtr + 32#64) ry ⋆ _) m'))))
                  fun st7 t2z m7 hWf7 hE07 hE67 ht2zIn ht2zV hm7 => ?_
                have ⟨hS1_7, hS1_7V⟩ := pbtNumInArena_extends hWf0 hWf7 hE07 hInS1
                have ⟨hP1_7, _⟩ := pbtHomPtInArena_extends hWf0 hWf7 hE07 hInP1
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 1#64 32#64, bv64_idx32_k _ 3#64 96#64]
                refine wp_pbt_mul_ret hMul hE07 hS1_7 hP1_7.2.2.1 (fperm% hm7)
                  (fun m' hm' =>
                    ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumRoAt_lift (fperm% hm') hP1RoR.2.2.1⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbtNumAt_to_slot_sep (fperm% (pbt_drop2_wp (fperm% hm' :
                      (PbtNumAt outPtr rx ⋆ PbtNumAt (outPtr + 32#64) ry ⋆ _) m')) :
                      (PbtNumAt (tmpPtr + 64#64) t2z ⋆ _) m'))))
                  fun st8 t3z m8 hWf8 hE08 hE78 ht3zIn ht3zV hm8 => ?_
                have ⟨ht2z_8, ht2z_8V⟩ := pbtNumInArena_extends hWf7 hWf8 hE78 ht2zIn
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 2#64 64#64, bv64_idx32_k _ 3#64 96#64]
                refine wp_pbt_add_ret hAdd hE08 ht2z_8 ht3zIn (fperm% hm8)
                  (fun m' hm' => ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumAt_to_ro (fperm% hm')⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbt_drop2_wp (fperm% (pbt_drop2_wp (fperm% hm' :
                      (PbtNumAt (tmpPtr + 64#64) t2z ⋆ PbtNumAt (tmpPtr + 96#64) t3z ⋆ _) m')) :
                      (PbtNumAt outPtr rx ⋆ PbtNumAt (outPtr + 32#64) ry ⋆ _) m'))))
                  fun st9 rz m9 hWf9 hE09 hE89 hRzIn hRzV hm9 => ?_
                have hm9S := pbt_drop2_wp (fperm% hm9 : (PbtNumAt (tmpPtr + 64#64) t2z ⋆
                  PbtNumAt (tmpPtr + 96#64) t3z ⋆ _) m9)
                have hE69 := pbtArenaExtends_trans hE67 (pbtArenaExtends_trans hE78 hE89)
                have hRzEq0 : pbtNumVal st9.limbs rz =
                    pbtNumVal st.limbs s0 * pbtNumVal st.limbs p0.z +
                    pbtNumVal st.limbs s1 * pbtNumVal st.limbs p1.z := by
                  have ⟨_, hp0z⟩ := pbtNumInArena_extends hWf0 hWf6 hE06 hInP0.2.2.1
                  have ⟨_, hp1z⟩ := pbtNumInArena_extends hWf0 hWf7 hE07 hInP1.2.2.1
                  rw [hRzV, ht2z_8V, ht2zV, ht3zV, hS0_6V, hS1_7V, hp0z, hp1z]
                -- W coordinate
                have ⟨hS0_9, hS0_9V⟩ := pbtNumInArena_extends hWf0 hWf9 hE09 hInS0
                have ⟨hP0_9, _⟩ := pbtHomPtInArena_extends hWf0 hWf9 hE09 hInP0
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 2#64 64#64]
                refine wp_pbt_mul_ret hMul hE09 hS0_9 hP0_9.2.2.2 (fperm% hm9S)
                  (fun m' hm' =>
                    ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumRoAt_lift (fperm% hm') hP0RoR.2.2.2⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbtNumAt_to_slot_sep (fperm% (pbt_drop2_wp (fperm% hm' :
                      (PbtNumAt outPtr rx ⋆ PbtNumAt (outPtr + 32#64) ry ⋆ _) m')) :
                      (PbtNumAt (outPtr + 64#64) rz ⋆ _) m'))))
                  fun st10 t2w m10 hWf10 hE010 hE910 ht2wIn ht2wV hm10 => ?_
                have ⟨hS1_10, hS1_10V⟩ := pbtNumInArena_extends hWf0 hWf10 hE010 hInS1
                have ⟨hP1_10, _⟩ := pbtHomPtInArena_extends hWf0 hWf10 hE010 hInP1
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 1#64 32#64, bv64_idx32_k _ 3#64 96#64]
                refine wp_pbt_mul_ret hMul hE010 hS1_10 hP1_10.2.2.2 (fperm% hm10)
                  (fun m' hm' =>
                    ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumRoAt_lift (fperm% hm') hP1RoR.2.2.2⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbt_drop2_wp (fperm% (pbt_drop2_wp (fperm% hm' :
                      (PbtNumAt outPtr rx ⋆ PbtNumAt (outPtr + 32#64) ry ⋆ _) m')) :
                      (PbtNumAt (outPtr + 64#64) rz ⋆ PbtNumAt (tmpPtr + 64#64) t2w ⋆ _) m'))))
                  fun st11 t3w m11 hWf11 hE011 hE1011 ht3wIn ht3wV hm11 => ?_
                have ⟨ht2w_11, ht2w_11V⟩ := pbtNumInArena_extends hWf10 hWf11 hE1011 ht2wIn
                sym => fsteps_nogrp; ftactic =>
                dsimp only; rw [bv64_idx32_k _ 2#64 64#64, bv64_idx32_k _ 3#64 96#64]
                refine wp_pbt_add_ret hAdd hE011 ht2w_11 ht3wIn (fperm% hm11)
                  (fun m' hm' => ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumAt_to_ro (fperm% hm')⟩)
                  (fun st' m' hWf' hE' hm' => hCap st' m' hWf' hE'
                    (fperm% (pbtNumAt_to_slot_sep (fperm% (pbt_drop2_wp (fperm% (pbt_drop2_wp
                      (fperm% hm' : (PbtNumAt (tmpPtr + 64#64) t2w ⋆ PbtNumAt (tmpPtr + 96#64) t3w ⋆
                        _) m')) :
                      (PbtNumAt outPtr rx ⋆ PbtNumAt (outPtr + 32#64) ry ⋆ _) m')) :
                      (PbtNumAt (outPtr + 64#64) rz ⋆ _) m'))))
                  fun st12 rw_ m12 hWf12 hE012 hE1112 hRwIn hRwV hm12 => ?_
                sym => fsteps_nogrp; ftactic =>
                have hE912 := pbtArenaExtends_trans hE910 (pbtArenaExtends_trans hE1011 hE1112)
                have hE612 := pbtArenaExtends_trans hE69 hE912
                have hE312 := pbtArenaExtends_trans hE36 hE612
                have ⟨hRx12, hRx12V⟩ := pbtNumInArena_extends hWf3 hWf12 hE312 hRxIn
                have ⟨hRy12, hRy12V⟩ := pbtNumInArena_extends hWf6 hWf12 hE612 hRyIn
                have ⟨hRz12, hRz12V⟩ := pbtNumInArena_extends hWf9 hWf12 hE912 hRzIn
                let resPt : PbtHomPtModel := ⟨rx, ry, rz, rw_⟩
                have hResEq : resPt.toHomPt3 st12.limbs =
                    homEdgeIsect (p0.toHomPt3 st.limbs) (p1.toHomPt3 st.limbs)
                      (pbtNumVal st.limbs e0) (pbtNumVal st.limbs e1) := by
                  have ⟨_, hp0w⟩ := pbtNumInArena_extends hWf0 hWf9 hE09 hInP0.2.2.2
                  have ⟨_, hp1w⟩ := pbtNumInArena_extends hWf0 hWf10 hE010 hInP1.2.2.2
                  have hs0V : pbtNumVal st.limbs s0 = ((pbtNumVal st.limbs e1).natAbs : Int) :=
                    pbtNumVal_abs
                  have hs1V : pbtNumVal st.limbs s1 = ((pbtNumVal st.limbs e0).natAbs : Int) :=
                    pbtNumVal_abs
                  unfold PbtHomPtModel.toHomPt3 homEdgeIsect; dsimp only [resPt]
                  rw [hRx12V, hRxEq0, hRy12V, hRyEq0, hRz12V, hRzEq0, hRwV, ht2w_11V, ht2wV, ht3wV,
                    hS0_9V, hS1_10V, hp0w, hp1w, hs0V, hs1V]
                have hRwPos : 0 < pbtNumVal st12.limbs rw_ := by
                  have hW0 := (pbtNumVal_gt_zero_iff hInP0.2.2.2.2).mpr ⟨hp0wPos, hp0wNeg0⟩
                  have hW1 := (pbtNumVal_gt_zero_iff hInP1.2.2.2.2).mpr ⟨hp1wPos, hp1wNeg0⟩
                  have hE1Nz : pbtNumVal st.limbs e1 ≠ 0 := fun h0 =>
                    Nat.ne_of_gt he1Pos ((pbtNumVal_eq_zero_iff hInE1.2).mp h0)
                  have hE0Nz : pbtNumVal st.limbs e0 ≠ 0 := fun h0 =>
                    Nat.ne_of_gt he0Pos ((pbtNumVal_eq_zero_iff hInE0.2).mp h0)
                  have hEqW := congrArg HomPt3.w hResEq
                  dsimp only [PbtHomPtModel.toHomPt3, homEdgeIsect, resPt] at hEqW
                  rw [hEqW]
                  have h1 := Int.mul_pos (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hE1Nz)) hW0
                  have h2 := Int.mul_pos (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hE0Nz)) hW1
                  omega
                have ⟨hRwLen, hRwNeg⟩ := (pbtNumVal_gt_zero_iff hRwIn.2).mp hRwPos
                have hM := pbt_drop2_wp (fperm% (pbt_drop2_wp (fperm% hm12 :
                  (PbtNumAt tmpPtr s0 ⋆ PbtNumAt (tmpPtr + 32#64) s1 ⋆ _) m12)) :
                  (PbtNumAt (tmpPtr + 64#64) t2w ⋆ PbtNumAt (tmpPtr + 96#64) t3w ⋆ _) m12)
                apply hQ 1#64 st12 m12 (Or.inl rfl) hWf12 hE012
                  ⟨fun h => absurd h (by decide), fun hn => absurd hVal hn⟩
                  (fun hn => absurd hVal hn)
                · intro _
                  refine ⟨hVal, resPt, ⟨⟨hRx12, hRy12, hRz12, hRwIn⟩, hRwLen, hRwNeg⟩, hResEq, ?_⟩
                  unfold PbtHomPtAt; dsimp only [resPt]
                  exact fperm% (sep_eq_to_pred_pbt hRm (fperm% (pbtArenaAt_close8 (fperm% hM)) :
                    (_ ⋆ Eq mR) m12))
                · intro h; exact absurd rfl h

#assert_std3 brep_pbt_hom_edge_isect_wp

public theorem brep_pbt_check_bsp_wf_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtCheckBspWfSpec xs m Q X →
      Func.wp Γ brep_pbt_check_bsp_wf.body xs m Q X := by
  dsimp [brep_pbt_check_bsp_wf]
  rintro ⟨nodesPtr, nNodesBv, planesPtr, nPlanesBv, ⟨⟩⟩ m Q X
    ⟨nodes, planes, rfl, rfl, hN, hP, hQ⟩
  have hNLenLt := hN.1; have hPLenLt := hP.1
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hMaxBv : (0x0FFFFFFF : BitVec 64).toNat = pbtMaxCount := rfl
  have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
  have hN64 := bv64_ofNat_toNat_pbt (n := nodes.length) (by omega)
  have hP64 := bv64_ofNat_toNat_pbt (n := planes.length) (by omega)
  have hFail : ∀ hBad : ¬ PbtBspFlatWf nodes planes, Q (6#64, ()) m := fun hBad =>
    hQ 6#64 (Or.inr rfl) ⟨fun h => absurd h (by decide), fun hw => absurd hw hBad⟩
  unfold Func.wp brep_pbt_check_bsp_wf_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hFail (fun hw => by
          have := bv64_eq0_nat (n := nodes.length) (by omega) (by assumption); have := hw.1; omega)
    · ftactic => exact hFail (fun hw => by have := hw.2.1; omega)
    · ftactic => exact hFail (fun hw => by have := hw.2.2.1; omega)
    ftactic =>
    have hNPos : 0 < nodes.length :=
      bv64_ne0_pos (by assumption : BitVec.ofNat 64 nodes.length ≠ 0#64)
    have hNLeM : nodes.length ≤ pbtMaxCount := by omega
    have hPLeM : planes.length ≤ pbtMaxCount := by omega
    floop_inv
      (inv := fun (i, ()) ml =>
        ml = m ∧ i.toNat ≤ nodes.length ∧
        ∀ (k : Nat) (hk : k < nodes.length), k < i.toNat →
          let nd := nodes[k]'hk
          (nd.isLeaf = 1 ∧ nd.solid ≤ 1 ∧ nd.planeId = 0 ∧ nd.childNeg = 0 ∧ nd.childPos = 0) ∨
          (nd.isLeaf = 0 ∧ nd.solid = 0 ∧ nd.planeId < planes.length ∧
           k < nd.childNeg ∧ nd.childNeg < nodes.length ∧
           k < nd.childPos ∧ nd.childPos < nodes.length ∧
           let pl := planes.getD nd.planeId default
           0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len))
      (μ := fun (i, ()) => nodes.length - i.toNat)
    · fjump; have h0Bv : (0 : BitVec 64).toNat = 0 :=
        rfl; exact ⟨rfl, Nat.zero_le _, fun _ _ hk => by omega⟩
    · rename_i ih hiLe hOkPref
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hiLt : i.toNat < nodes.length := by omega
          have hi1Nat := bv64_add1_toNat_pbt (x := i) (by omega)
          have hNd := hN.2 i.toNat hiLt
          have hMul : nodesPtr + i * (64 : BitVec 64) = nodesPtr + BitVec.ofNat 64 (64 * i.toNat) :=
            bv64_mul64_pbt nodesPtr i
          have hNd0 := hNd.2.2.2.2.2.2.2.2.1; have hNd1 := hNd.2.2.2.2.2.2.2.2.2.1
          have hNd2 := hNd.2.2.2.2.2.2.2.2.2.2.1; have hNd3 := hNd.2.2.2.2.2.2.2.2.2.2.2.1
          have hNd4 := hNd.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [← hMul] at hNd0 hNd1 hNd2 hNd3 hNd4
          apply wp_load64_pbt hNd0; sym => fsteps_nogrp; ftactic =>
          apply wp_load64_pbt hNd1; sym => fsteps_nogrp; ftactic =>
          apply wp_load64_pbt hNd2; sym => fsteps_nogrp; ftactic =>
          apply wp_load64_pbt hNd3; sym => fsteps_nogrp; ftactic =>
          apply wp_load64_pbt hNd4; sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := []) (P := fun () ml => ml = m ∧
            (((nodes[i.toNat]'hiLt).isLeaf = 1 ∧ (nodes[i.toNat]'hiLt).solid ≤ 1 ∧
              (nodes[i.toNat]'hiLt).planeId = 0 ∧ (nodes[i.toNat]'hiLt).childNeg = 0 ∧
              (nodes[i.toNat]'hiLt).childPos = 0) ∨
             ((nodes[i.toNat]'hiLt).isLeaf = 0 ∧ (nodes[i.toNat]'hiLt).solid = 0 ∧
              (nodes[i.toNat]'hiLt).planeId < planes.length ∧
              i.toNat < (nodes[i.toNat]'hiLt).childNeg ∧
                (nodes[i.toNat]'hiLt).childNeg < nodes.length ∧
              i.toNat < (nodes[i.toNat]'hiLt).childPos ∧
                (nodes[i.toNat]'hiLt).childPos < nodes.length ∧
              let pl := planes.getD (nodes[i.toNat]'hiLt).planeId default
              0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len)))
          · rintro _Jn ⟨⟩ ml ⟨hEqM, hNodeOk⟩; subst ml
            sym =>
              fsteps_nogrp
              · ftactic => have : (i + 1).toNat = i.toNat + 1 := hi1Nat; omega
              · ftactic =>
                have hi1' : (i + 1).toNat = i.toNat + 1 := hi1Nat; rw [hi1']
                refine ⟨rfl, by omega, fun k hk hkiLt => ?_⟩
                by_cases hki : k = i.toNat
                · subst hki; exact hNodeOk
                · exact hOkPref k hk (by omega)
          · intro Jn hJn; sym =>
              fsteps_nogrp
              · ftactic =>
                have hL1 := bv64_eq1_nat hNd.1 (by assumption)
                have := bv64_ofNat_toNat_pbt hNd.2.1
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL1 := bv64_eq1_nat hNd.1 (by assumption)
                have hPnz :=
                  bv64_ne0_pos (by assumption : BitVec.ofNat 64 (nodes[i.toNat]'hiLt).planeId ≠
                    0#64)
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL1 := bv64_eq1_nat hNd.1 (by assumption)
                have hCnz :=
                  bv64_ne0_pos (by assumption : BitVec.ofNat 64 (nodes[i.toNat]'hiLt).childNeg ≠
                    0#64)
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL1 := bv64_eq1_nat hNd.1 (by assumption)
                have hCpz :=
                  bv64_ne0_pos (by assumption : BitVec.ofNat 64 (nodes[i.toNat]'hiLt).childPos ≠
                    0#64)
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL1 := bv64_eq1_nat hNd.1 (by assumption)
                have hP0 := bv64_eq0_nat hNd.2.2.1 (by assumption)
                have hCn0 := bv64_eq0_nat hNd.2.2.2.1 (by assumption)
                have hCp0 := bv64_eq0_nat hNd.2.2.2.2.1 (by assumption)
                have hSolLe : (nodes[i.toNat]'hiLt).solid ≤ 1 := by
                  have := bv64_ofNat_toNat_pbt hNd.2.1; omega
                exact ⟨rfl, Or.inl ⟨hL1, hSolLe, hP0, hCn0, hCp0⟩⟩
              · ftactic =>
                have hLnz :=
                  bv64_ne0_pos (by assumption : BitVec.ofNat 64 (nodes[i.toNat]'hiLt).isLeaf ≠ 0#64)
                have hLne1 : (nodes[i.toNat]'hiLt).isLeaf ≠ 1 := fun h =>
                  (by assumption : BitVec.ofNat 64 (nodes[i.toNat]'hiLt).isLeaf ≠ 1#64) (by rw [h])
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL0 := bv64_eq0_nat hNd.1 (by assumption)
                have hSnz :=
                  bv64_ne0_pos (by assumption : BitVec.ofNat 64 (nodes[i.toNat]'hiLt).solid ≠ 0#64)
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL0 := bv64_eq0_nat hNd.1 (by assumption)
                have := bv64_ofNat_toNat_pbt hNd.2.2.1
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL0 := bv64_eq0_nat hNd.1 (by assumption)
                have := bv64_ofNat_toNat_pbt hNd.2.2.2.1
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL0 := bv64_eq0_nat hNd.1 (by assumption)
                have := bv64_ofNat_toNat_pbt hNd.2.2.2.1
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL0 := bv64_eq0_nat hNd.1 (by assumption)
                have := bv64_ofNat_toNat_pbt hNd.2.2.2.2.1
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              · ftactic =>
                have hL0 := bv64_eq0_nat hNd.1 (by assumption)
                have := bv64_ofNat_toNat_pbt hNd.2.2.2.2.1
                exact hFail (fun hw => by rcases hw.2.2.2 i.toNat hiLt with h | h <;> omega)
              ftactic =>
              have hL0 := bv64_eq0_nat hNd.1 (by assumption)
              have hS0 := bv64_eq0_nat hNd.2.1 (by assumption)
              have hPid64 := bv64_ofNat_toNat_pbt hNd.2.2.1
              have hCn64 := bv64_ofNat_toNat_pbt hNd.2.2.2.1
              have hCp64 := bv64_ofNat_toNat_pbt hNd.2.2.2.2.1
              have hPidLt : (nodes[i.toNat]'hiLt).planeId < planes.length := by omega
              have hCnGt : i.toNat < (nodes[i.toNat]'hiLt).childNeg := by omega
              have hCnLt : (nodes[i.toNat]'hiLt).childNeg < nodes.length := by omega
              have hCpGt : i.toNat < (nodes[i.toNat]'hiLt).childPos := by omega
              have hCpLt : (nodes[i.toNat]'hiLt).childPos < nodes.length := by omega
              have hPl := hP.2 (nodes[i.toNat]'hiLt).planeId hPidLt
              have hPMul : planesPtr + BitVec.ofNat 64 (nodes[i.toNat]'hiLt).planeId * (128 :
                BitVec 64) =
                  planesPtr + BitVec.ofNat 64 (128 * (nodes[i.toNat]'hiLt).planeId) := by
                rw [bv64_mul128_pbt, hPid64]
              have hPa := hPl.1.2.2.2.2.2.1; have hPb := hPl.2.1.2.2.2.2.2.1
              have hPc := hPl.2.2.1.2.2.2.2.2.1
              rw [← hPMul] at hPa hPb hPc
              apply wp_load64_pbt hPa; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_add_pbt hPb; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_add_pbt hPc; sym =>
                fsteps_nogrp
                · ftactic =>
                  have ⟨h1, h2, h3⟩ :=
                    (bv64_or3_eq0_iff hPl.1.2.1 hPl.2.1.2.1 hPl.2.2.1.2.1).mp (by assumption)
                  exact hFail (fun hw => by
                    have h := hw.2.2.2 i.toNat hiLt
                    rcases h with h | h
                    · omega
                    · have hget : planes.getD (nodes[i.toNat]'hiLt).planeId default =
                          planes[(nodes[i.toNat]'hiLt).planeId]'hPidLt := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPidLt]; rfl
                      rw [hget] at h; omega)
                · ftactic =>
                  have hNz : 0 < (planes[(nodes[i.toNat]'hiLt).planeId]'hPidLt).a.len ∨
                      0 < (planes[(nodes[i.toNat]'hiLt).planeId]'hPidLt).b.len ∨
                      0 < (planes[(nodes[i.toNat]'hiLt).planeId]'hPidLt).c.len :=
                    Classical.byContradiction fun hn => (by assumption : _ ≠ 0#64)
                      ((bv64_or3_eq0_iff hPl.1.2.1 hPl.2.1.2.1 hPl.2.2.1.2.1).mpr (by omega))
                  have hget : planes.getD (nodes[i.toNat]'hiLt).planeId default =
                      planes[(nodes[i.toNat]'hiLt).planeId]'hPidLt := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPidLt]; rfl
                  exact ⟨rfl, Or.inr ⟨hL0, hS0, hPidLt, hCnGt, hCnLt, hCpGt, hCpLt, by rwa [hget]⟩⟩
        · ftactic =>
          have hiEq : i.toNat = nodes.length := by omega
          have hWfAll : PbtBspFlatWf nodes planes :=
            ⟨hNPos, hNLeM, hPLeM, fun k hk => hOkPref k hk (by omega)⟩
          exact hQ 1#64 (Or.inl rfl) ⟨fun _ => hWfAll, fun _ => rfl⟩

#assert_std3 brep_pbt_check_bsp_wf_wp

public theorem brep_pbt_dihedral_lt_wp (Γ : Env)
    (hCmp : Γ.Has "brep_pbt_bi_cmp" brepPbtBiCmpSpec)
    (hMul : Γ.Has "brep_pbt_bi_mul" brepPbtBiMulSpec) :
    ∀ xs m Q X, brepPbtDihedralLtSpec xs m Q X →
      Func.wp Γ brep_pbt_dihedral_lt.body xs m Q X := by
  dsimp [brep_pbt_dihedral_lt]
  rintro ⟨arenaPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : (PbtArenaAt arenaPtr st ⋆ Eq mR) m := sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hARo := pbtPinchHeRoAt_lift hmEq0 hARoR; have hBRo := pbtPinchHeRoAt_lift hmEq0 hBRoR
  obtain ⟨limbsPtr, tmpPtr, hWf0, _, lTmp, hm8⟩ := pbtArenaAt_open8 hmEq0
  have hRetInv : ∀ hInv : ¬ ((0 < a.wu.len ∨ 0 < a.wv.len) ∧ (0 < b.wu.len ∨ 0 < b.wv.len)),
      Q (6#64, ()) m := fun hInv =>
    hQ 6#64 st m hWf0 (pbtArenaExtends_refl st) ⟨fun _ => hInv, fun _ => rfl⟩ hm0
      (fun _ => ⟨rfl, rfl⟩) (fun hv => absurd hv hInv)
  have hHalfEq : ∀ (it : PbtPinchHeModel), PbtPinchHeInArena st it →
      (pbtHalfPlane (pbtNumVal st.limbs it.wu) (pbtNumVal st.limbs it.wv) = 0 ↔
        (it.wv.len ≠ 0 ∧ it.wv.neg = 0) ∨ (it.wv.len = 0 ∧ it.wu.len ≠ 0 ∧ it.wu.neg = 0)) := by
    intro it hIn; unfold pbtHalfPlane
    have hvg := pbtNumVal_gt_zero_iff hIn.2.2; have hv0 := pbtNumVal_eq_zero_iff hIn.2.2
    have hug := pbtNumVal_gt_zero_iff hIn.1.2
    constructor
    · intro h; by_cases hc : (0 < pbtNumVal st.limbs it.wv || (pbtNumVal st.limbs it.wv == 0 && 0 <
        pbtNumVal st.limbs it.wu)) = true
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with hvPos | ⟨hvEq, huPos⟩
        · have ⟨hl, hn⟩ := hvg.mp hvPos; exact Or.inl ⟨by omega, hn⟩
        · have ⟨hl, hn⟩ := hug.mp huPos; exact Or.inr ⟨hv0.mp hvEq, by omega, hn⟩
      · simp [hc] at h
    · intro h
      have hc : (0 < pbtNumVal st.limbs it.wv || (pbtNumVal st.limbs it.wv == 0 && 0 <
        pbtNumVal st.limbs it.wu)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rcases h with ⟨hl, hn⟩ | ⟨hl0, hul, hun⟩
        · exact Or.inl (hvg.mpr ⟨by omega, hn⟩)
        · exact Or.inr ⟨hv0.mpr hl0, hug.mpr ⟨by omega, hun⟩⟩
      simp [hc]
  unfold Func.wp brep_pbt_dihedral_lt_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hARo.2.2.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt hARo.2.2.2.1.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
      have ⟨h1, h2⟩ := (bv64_or2_eq0_iff hARo.2.2.1.2.1 hARo.2.2.2.1.2.1).mp (by assumption)
      exact hRetInv (fun h => by omega)
    ftactic =>
    have hANz : 0 < a.wu.len ∨ 0 < a.wv.len := Classical.byContradiction fun hn =>
      (by assumption : _ ≠ 0#64) ((bv64_or2_eq0_iff hARo.2.2.1.2.1 hARo.2.2.2.1.2.1).mpr (by omega))
    apply wp_load64_pbt hBRo.2.2.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_add_pbt hBRo.2.2.2.1.2.2.2.2.2.1; sym =>
      fsteps_nogrp
      · ftactic =>
        have ⟨h1, h2⟩ := (bv64_or2_eq0_iff hBRo.2.2.1.2.1 hBRo.2.2.2.1.2.1).mp (by assumption)
        exact hRetInv (fun h => by omega)
      ftactic =>
      have hBNz : 0 < b.wu.len ∨ 0 < b.wv.len := Classical.byContradiction fun hn =>
        (by assumption : _ ≠
          0#64) ((bv64_or2_eq0_iff hBRo.2.2.1.2.1 hBRo.2.2.2.1.2.1).mpr (by omega))
      have hVal := And.intro hANz hBNz
      let haN := pbtHalfPlane (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv)
      let hbN := pbtHalfPlane (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv)
      have hHa01 : haN ≤ 1 := by unfold haN pbtHalfPlane; split <;> omega
      have hHb01 : hbN ≤ 1 := by unfold hbN pbtHalfPlane; split <;> omega
      apply wp_join_group (ts := [i64]) (P :=
        fun (haBv, ()) ml => ml = m ∧ haBv = BitVec.ofNat 64 haN)
      · rintro _Jha ⟨haBv, ⟨⟩⟩ ml ⟨hEqM, rfl⟩; subst ml
        sym => fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64]) (P :=
          fun (hbBv, ()) ml1 => ml1 = m ∧ hbBv = BitVec.ofNat 64 hbN)
        · rintro _Jhb ⟨hbBv, ⟨⟩⟩ ml1 ⟨hEqM1, rfl⟩; subst ml1
          have hHa64 := bv64_ofNat_toNat_pbt (n := haN) (by omega)
          have hHb64 := bv64_ofNat_toNat_pbt (n := hbN) (by omega)
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hLt : haN < hbN := by omega
              have hRes : pbtDihedralLt (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv)
                  (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) = true := by
                unfold pbtDihedralLt
                simp [show pbtHalfPlane (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv) <
                  pbtHalfPlane (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) from hLt]
              exact hQ 1#64 st m hWf0 (pbtArenaExtends_refl st)
                ⟨fun h => absurd h (by decide), fun hn => absurd hVal hn⟩ hm0
                (fun hn => absurd hVal hn) (fun _ => Or.inr (by rw [hRes]; rfl))
            · ftactic =>
              have hGt : hbN < haN := by omega
              have hRes : pbtDihedralLt (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv)
                  (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) = false := by
                unfold pbtDihedralLt
                simp [show ¬ pbtHalfPlane (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv) <
                  pbtHalfPlane (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) by omega,
                  show pbtHalfPlane (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) <
                  pbtHalfPlane (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv) from hGt]
              exact hQ 0#64 st m hWf0 (pbtArenaExtends_refl st)
                ⟨fun h => absurd h (by decide), fun hn => absurd hVal hn⟩ hm0
                (fun hn => absurd hVal hn) (fun _ => Or.inr (by rw [hRes]; rfl))
            ftactic =>
            have hEqH : haN = hbN := by omega
            have hCap0 : ∀ st' m', st'.Wf → st.Extends st' →
                (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot tmpPtr ⋆
                 PbtNumSlot (tmpPtr + 32#64) ⋆ PbtNumSlot (tmpPtr + 64#64) ⋆
                 PbtNumSlot (tmpPtr + 96#64) ⋆ PbtNumSlot (tmpPtr + 128#64) ⋆
                 PbtNumSlot (tmpPtr + 160#64) ⋆ PbtNumSlot (tmpPtr + 192#64) ⋆
                 PbtNumSlot (tmpPtr + 224#64) ⋆ Eq mR) m' → Q (5#64, ()) m' :=
              fun st' m' hWf' hE' hm' => hQ 5#64 st' m' hWf' hE'
                ⟨fun h => absurd h (by decide), fun hn => absurd hVal hn⟩
                (sep_eq_to_pred_pbt hRm (pbtArenaAt_close8 (fperm% hm')))
                (fun hn => absurd hVal hn) (fun _ => Or.inl rfl)
            apply wp_load64_pbt lTmp; sym => fsteps_nogrp; ftactic =>
            dsimp only; rw [bv64_idx32_0]
            refine wp_pbt_mul_ret hMul (pbtArenaExtends_refl st) hInA.1 hInB.2 (fperm% hm8)
              (fun m' hm' =>
                ⟨pbtNumRoAt_lift (fperm% hm') hARoR.2.2.1,
                  pbtNumRoAt_lift (fperm% hm') hBRoR.2.2.2.1⟩)
              (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE' (fperm% hm'))
              fun st1 t0 m1 hWf1 hE01 _ ht0In ht0V hm1 => ?_
            have ⟨hAv1, hAv1V⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInA.2
            have ⟨hBu1, hBu1V⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInB.1
            sym => fsteps_nogrp; ftactic =>
            dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
            refine wp_pbt_mul_ret hMul hE01 hAv1 hBu1 (fperm% hm1)
              (fun m' hm' =>
                ⟨pbtNumRoAt_lift (fperm% hm') hARoR.2.2.2.1,
                  pbtNumRoAt_lift (fperm% hm') hBRoR.2.2.1⟩)
              (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
                (fperm% (pbtNumAt_to_slot_sep (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆ _) m'))))
              fun st2 t1 m2 hWf2 hE02 hE12 ht1In ht1V hm2 => ?_
            have ⟨ht0_2, ht0_2V⟩ := pbtNumInArena_extends hWf1 hWf2 hE12 ht0In
            have ⟨lL2, hArr2⟩ :=
              pbtArenaLimbsAt_load_limbs (fperm% hm2 :
                (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st2 ⋆ _) m2)
            have hm2S :=
              pbt_drop2_wp (fperm% hm2 : (PbtNumAt tmpPtr t0 ⋆ PbtNumAt (tmpPtr + 32#64) t1 ⋆ _) m2)
            apply wp_load64_pbt lL2; sym => fsteps_nogrp; ftactic =>
            dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 1#64 32#64]
            apply pbt_call_bi_cmp hCmp hArr2 (pbtNumAt_to_ro (fperm% hm2 : (PbtNumAt tmpPtr t0 ⋆
              _) m2))
              (pbtNumAt_to_ro (fperm% hm2 : (PbtNumAt (tmpPtr + 32#64) t1 ⋆ _) m2)) ht0_2.2 ht1In.2
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hGt : pbtNumVal st.limbs a.wv * pbtNumVal st.limbs b.wu <
                    pbtNumVal st.limbs a.wu * pbtNumVal st.limbs b.wv := by
                  have hp := pbt_intSign_bv_sgt0 (by assumption)
                  rw [ht0_2V, ht0V, ht1V, hAv1V, hBu1V] at hp; omega
                have hRes : pbtDihedralLt (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv)
                    (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) = true := by
                  unfold pbtDihedralLt
                  simp [show ¬ pbtHalfPlane (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv) <
                    pbtHalfPlane (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) by omega,
                    show ¬ pbtHalfPlane (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) <
                    pbtHalfPlane (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv) by omega, hGt]
                exact hQ 1#64 st2 m2 hWf2 hE02 ⟨fun h => absurd h (by decide), fun hn =>
                  absurd hVal hn⟩
                  (sep_eq_to_pred_pbt hRm (pbtArenaAt_close8 (fperm% hm2S)))
                  (fun hn => absurd hVal hn) (fun _ => Or.inr (by rw [hRes]; rfl))
              · ftactic =>
                have hLe : pbtNumVal st.limbs a.wu * pbtNumVal st.limbs b.wv ≤
                    pbtNumVal st.limbs a.wv * pbtNumVal st.limbs b.wu := by
                  have hle0 : ¬ (0 < pbtNumVal st2.limbs t0 - pbtNumVal st2.limbs t1) :=
                    fun hpos => by
                    have hs := pbt_intSign_gt (show pbtNumVal st2.limbs t1 <
                      pbtNumVal st2.limbs t0 by omega)
                    have hFalse : (0#64 :
                      BitVec 64).slt (BitVec.ofInt 64 (pbtIntSign (pbtNumVal st2.limbs t0 -
                        pbtNumVal st2.limbs t1))) = false := by assumption
                    rw [hs] at hFalse; exact absurd hFalse (by decide)
                  rw [ht0_2V, ht0V, ht1V, hAv1V, hBu1V] at hle0; omega
                have hRes : pbtDihedralLt (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv)
                    (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) = false := by
                  unfold pbtDihedralLt
                  simp [show ¬ pbtHalfPlane (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv) <
                    pbtHalfPlane (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) by omega,
                    show ¬ pbtHalfPlane (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv) <
                    pbtHalfPlane (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv) by omega,
                    show ¬ pbtNumVal st.limbs a.wv * pbtNumVal st.limbs b.wu <
                    pbtNumVal st.limbs a.wu * pbtNumVal st.limbs b.wv by omega]
                exact hQ 0#64 st2 m2 hWf2 hE02 ⟨fun h => absurd h (by decide), fun hn =>
                  absurd hVal hn⟩
                  (sep_eq_to_pred_pbt hRm (pbtArenaAt_close8 (fperm% hm2S)))
                  (fun hn => absurd hVal hn) (fun _ => Or.inr (by rw [hRes]; rfl))
        · intro Jhb hJhb
          apply wp_join_group (ts := []) (P :=
            fun () ml => ml = m ∧ ¬ (b.wv.len ≠ 0 ∧ b.wv.neg = 0))
          · rintro _Js ⟨⟩ ml ⟨hEq, hNot1⟩; subst ml
            sym => fsteps_nogrp; ftactic =>
            apply wp_load64_add_pbt hBRo.2.2.2.1.2.2.2.2.2.1; sym =>
              fsteps_nogrp
              · ftactic =>
                have hbv0 := bv64_eq0_nat hBRo.2.2.2.1.2.1 (by assumption)
                apply wp_load64_pbt hBRo.2.2.1.2.2.2.2.2.1; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hbuPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.wu.len ≠ 0#64)
                    apply wp_load64_pbt hBRo.2.2.1.2.2.2.2.2.2.1; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have h0 := (hHalfEq b hInB).mpr (Or.inr ⟨hbv0, by omega,
                          bv64_eq0_nat hBRo.2.2.1.2.2.1 (by assumption)⟩)
                        exact ⟨rfl, by rw [show hbN = 0 from h0]; rfl⟩
                      · ftactic =>
                        have hneg := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.wu.neg ≠ 0#64)
                        have h1 : hbN = 1 := Classical.byContradiction fun hn1 => by
                          have h0 : hbN = 0 := by omega
                          rcases (hHalfEq b hInB).mp h0 with ⟨h, _⟩ | ⟨_, _, h⟩ <;> omega
                        exact ⟨rfl, by rw [h1]; rfl⟩
              · ftactic =>
                have hbvPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.wv.len ≠ 0#64)
                have h1 : hbN = 1 := Classical.byContradiction fun hn1 => by
                  have h0 : hbN = 0 := by omega
                  rcases (hHalfEq b hInB).mp h0 with h | ⟨h, _, _⟩
                  · exact hNot1 h
                  · omega
                exact ⟨rfl, by rw [h1]; rfl⟩
          · intro Js hJs; sym => fsteps_nogrp; ftactic =>
            apply wp_load64_add_pbt hBRo.2.2.2.1.2.2.2.2.2.1; sym =>
              fsteps_nogrp
              · ftactic =>
                have hbvPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.wv.len ≠ 0#64)
                apply wp_load64_add_pbt hBRo.2.2.2.1.2.2.2.2.2.2.1; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have h0 := (hHalfEq b hInB).mpr (Or.inl ⟨by omega,
                      bv64_eq0_nat hBRo.2.2.2.1.2.2.1 (by assumption)⟩)
                    exact ⟨rfl, by rw [show hbN = 0 from h0]; rfl⟩
                  · ftactic =>
                    have hneg := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.wv.neg ≠ 0#64)
                    exact ⟨rfl, fun h => by omega⟩
              · ftactic =>
                have hbv0 := bv64_eq0_nat hBRo.2.2.2.1.2.1 (by assumption)
                exact ⟨rfl, fun h => by omega⟩
      · intro Jha hJha
        apply wp_join_group (ts := []) (P := fun () ml => ml = m ∧ ¬ (a.wv.len ≠ 0 ∧ a.wv.neg = 0))
        · rintro _Js ⟨⟩ ml ⟨hEq, hNot1⟩; subst ml
          sym => fsteps_nogrp; ftactic =>
          apply wp_load64_add_pbt hARo.2.2.2.1.2.2.2.2.2.1; sym =>
            fsteps_nogrp
            · ftactic =>
              have hav0 := bv64_eq0_nat hARo.2.2.2.1.2.1 (by assumption)
              apply wp_load64_pbt hARo.2.2.1.2.2.2.2.2.1; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hauPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.wu.len ≠ 0#64)
                  apply wp_load64_pbt hARo.2.2.1.2.2.2.2.2.2.1; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have h0 := (hHalfEq a hInA).mpr (Or.inr ⟨hav0, by omega,
                        bv64_eq0_nat hARo.2.2.1.2.2.1 (by assumption)⟩)
                      exact ⟨rfl, by rw [show haN = 0 from h0]; rfl⟩
                    · ftactic =>
                      have hneg := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.wu.neg ≠ 0#64)
                      have h1 : haN = 1 := Classical.byContradiction fun hn1 => by
                        have h0 : haN = 0 := by omega
                        rcases (hHalfEq a hInA).mp h0 with ⟨h, _⟩ | ⟨_, _, h⟩ <;> omega
                      exact ⟨rfl, by rw [h1]; rfl⟩
            · ftactic =>
              have havPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.wv.len ≠ 0#64)
              have h1 : haN = 1 := Classical.byContradiction fun hn1 => by
                have h0 : haN = 0 := by omega
                rcases (hHalfEq a hInA).mp h0 with h | ⟨h, _, _⟩
                · exact hNot1 h
                · omega
              exact ⟨rfl, by rw [h1]; rfl⟩
        · intro Js hJs; sym => fsteps_nogrp; ftactic =>
          apply wp_load64_add_pbt hARo.2.2.2.1.2.2.2.2.2.1; sym =>
            fsteps_nogrp
            · ftactic =>
              have havPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.wv.len ≠ 0#64)
              apply wp_load64_add_pbt hARo.2.2.2.1.2.2.2.2.2.2.1; sym =>
                fsteps_nogrp
                · ftactic =>
                  have h0 := (hHalfEq a hInA).mpr (Or.inl ⟨by omega,
                    bv64_eq0_nat hARo.2.2.2.1.2.2.1 (by assumption)⟩)
                  exact ⟨rfl, by rw [show haN = 0 from h0]; rfl⟩
                · ftactic =>
                  have hneg := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.wv.neg ≠ 0#64)
                  exact ⟨rfl, fun h => by omega⟩
            · ftactic =>
              have hav0 := bv64_eq0_nat hARo.2.2.2.1.2.1 (by assumption)
              exact ⟨rfl, fun h => by omega⟩

#assert_std3 brep_pbt_dihedral_lt_wp

/-! ## 4. `brep_pbt_cancel_coplanar_seams_wp` (`13`) -/

private theorem pbtDirEdgeArrayAt_load {base : BitVec 64} {es : List PbtDirEdgeModel} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < es.length)
    (hm : (PbtDirEdgeArrayAt base es ⋆ R) m) :
    let e := es[i]'hi
    e.v0 < 2 ^ 64 ∧ e.v1 < 2 ^ 64 ∧ e.faceId < 2 ^ 64 ∧ e.cancelled < 2 ^ 64 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (32 * i)) = some (BitVec.ofNat 64 e.v0) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (32 * i) + 8#64) = some (BitVec.ofNat 64 e.v1) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (32 * i) + 24#64) = some (BitVec.ofNat 64 e.cancelled) :=
      by
  induction es generalizing base i R with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero,
        List.getElem_cons_zero]
      unfold PbtDirEdgeArrayAt at hm
      obtain ⟨m1, m2, hu, hdj, ⟨h0, h1, h2, h3, harr⟩, h2'⟩ :=
        sep_iff.mp (fperm% hm : (PbtDirEdgeAt base x ⋆ _) m)
      have hA : (array64 base [BitVec.ofNat 64 x.v0, BitVec.ofNat 64 x.v1,
          BitVec.ofNat 64 x.faceId, BitVec.ofNat 64 x.cancelled] ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu, hdj, harr, h2'⟩
      exact ⟨h0, h1, h2, h3, by simpa using loadVal_array64 (i := 0) (by simp) hA,
        by simpa using loadVal_array64 (i := 1) (by simp) hA,
        by simpa using loadVal_array64 (i := 3) (by simp) hA⟩
    | succ k =>
      have hk : k < rest.length := by simp at hi; omega
      unfold PbtDirEdgeArrayAt at hm
      have hsub := ih (base := base + 32#64) (i := k) hk
        (fperm% hm : (PbtDirEdgeArrayAt (base + 32#64) rest ⋆ _) m)
      have hEq := bv64_add_mul_step base 32 k
      rw [show BitVec.ofNat 64 32 = 32#64 from rfl] at hEq; rwa [hEq] at hsub

private theorem pbtDirEdgeArrayAt_set_cancelled {base : BitVec 64} {es : List PbtDirEdgeModel}
    {i : Nat} (c : Nat) (hc : c < 2 ^ 64) (hi : i < es.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtDirEdgeArrayAt base es ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (32 * i) + 24#64) ∧
    (PbtDirEdgeArrayAt base (es.set i { es[i]'hi with cancelled := c }) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (32 * i) + 24#64) (BitVec.ofNat 64 c)) := by
  induction es generalizing base i R with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero,
        List.getElem_cons_zero, List.set_cons_zero]
      unfold PbtDirEdgeArrayAt at hm ⊢
      obtain ⟨m1, m2, hu, hdj, ⟨h0, h1, h2, _, harr⟩, h2'⟩ :=
        sep_iff.mp (fperm% hm : (PbtDirEdgeAt base x ⋆ _) m)
      have hA : (array64 base [BitVec.ofNat 64 x.v0, BitVec.ofNat 64 x.v1,
          BitVec.ofNat 64 x.faceId, BitVec.ofNat 64 x.cancelled] ⋆
          (PbtDirEdgeArrayAt (base + 32#64) rest ⋆ R)) m :=
        sep_iff.mpr ⟨m1, m2, hu, hdj, harr, h2'⟩
      obtain ⟨ok, hm'⟩ := store_array64 (BitVec.ofNat 64 c) (i := 3) (by simp) hA
      simp only [List.set_cons_succ, List.set_cons_zero] at hm'
      obtain ⟨ma, mb, hu', hdj', hAa, hBb⟩ := sep_iff.mp hm'
      refine ⟨ok, fperm% (sep_iff.mpr ⟨ma, mb, hu', hdj', ⟨h0, h1, h2, hc, hAa⟩, hBb⟩ :
        (PbtDirEdgeAt base { x with cancelled :=
          c } ⋆ (PbtDirEdgeArrayAt (base + 32#64) rest ⋆ R)) _)⟩
    | succ k =>
      have hk : k < rest.length := by simp at hi; omega
      simp only [List.getElem_cons_succ, List.set_cons_succ]
      unfold PbtDirEdgeArrayAt at hm ⊢
      obtain ⟨ok, hm'⟩ := ih (base := base + 32#64) (i := k) hk
        (fperm% hm : (PbtDirEdgeArrayAt (base + 32#64) rest ⋆ (PbtDirEdgeAt base x ⋆ R)) m)
      have hEq := bv64_add_mul_step base 32 k
      rw [show BitVec.ofNat 64 32 = 32#64 from rfl] at hEq
      rw [hEq] at ok hm'; exact ⟨ok, fperm% hm'⟩


private theorem pbt_hom_pt_eq_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr vertsPtr : BitVec 64} {st0 st : PbtArenaState} {verts : List PbtHomPtModel}
    {idx1 idx2 : Nat} {R : Mem 64 → Prop} {mR m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hEq : Γ.Has "brep_pbt_hom_pt_eq" brepPbtHomPtEqSpec)
    (hWf0 : st0.Wf) (hWf : st.Wf) (hExt0 : st0.Extends st)
    (hi1 : idx1 < verts.length) (hi2 : idx2 < verts.length)
    (hInV : ∀ v ∈ verts, PbtHomPtInArena st0 v)
    (hW1 : let v := verts.getD idx1 default; 0 < v.w.len ∧ v.w.neg = 0)
    (hW2 : let v := verts.getD idx2 default; 0 < v.w.len ∧ v.w.neg = 0)
    (hVRoR : PbtHomPtRoArrayAt vertsPtr verts mR)
    (hm : (PbtArenaAt arenaPtr st ⋆ R ⋆ Eq mR) m)
    (hCont : ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
      st'.Wf → st0.Extends st' →
      (PbtArenaAt arenaPtr st' ⋆ R ⋆ Eq mR) m' →
      (rc = 5#64 ∨
        rc = if homPtEq ((verts.map (PbtHomPtModel.toHomPt3 st0.limbs)).getD idx1 default)
          ((verts.map (PbtHomPtModel.toHomPt3 st0.limbs)).getD idx2 default) then 1#64 else 0#64) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_pbt_hom_pt_eq"
      (Arg.var arenaPtr, Arg.var (vertsPtr + BitVec.ofNat 64 (128 * idx1)),
       Arg.var (vertsPtr + BitVec.ofNat 64 (128 * idx2)), ()) k) m := by
  have ⟨hIn1, hEq1⟩ := pbtHomPtInArena_extends hWf0 hWf hExt0 (hInV _ (List.getElem_mem hi1))
  have ⟨hIn2, hEq2⟩ := pbtHomPtInArena_extends hWf0 hWf hExt0 (hInV _ (List.getElem_mem hi2))
  apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, brepPbtHomPtEqSpec]
  refine ⟨st, verts[idx1]'hi1, verts[idx2]'hi2, R ⋆ Eq mR, hIn1, hIn2, fperm% hm,
    fun m' hm' => ⟨pbtHomPtRoAt_lift (fperm% hm') (hVRoR.2 _ hi1),
      pbtHomPtRoAt_lift (fperm% hm') (hVRoR.2 _ hi2)⟩, ?_⟩
  intro rc st' m' hWf' hExt' _ hm' _ hVal
  have hg1 : verts.getD idx1 default = verts[idx1]'hi1 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  have hg2 : verts.getD idx2 default = verts[idx2]'hi2 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  rw [hg1] at hW1; rw [hg2] at hW2
  have hCases := hVal ⟨hW1, hW2⟩
  have hm1 : (verts.map (PbtHomPtModel.toHomPt3 st0.limbs)).getD idx1 default =
      (verts[idx1]'hi1).toHomPt3 st0.limbs := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  have hm2 : (verts.map (PbtHomPtModel.toHomPt3 st0.limbs)).getD idx2 default =
      (verts[idx2]'hi2).toHomPt3 st0.limbs := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  rw [hEq1, hEq2, ← hm1, ← hm2] at hCases
  exact hCont rc st' m' hWf' (pbtArenaExtends_trans hExt0 hExt') (fperm% hm') hCases

private theorem pbt_eq_rc_cases {rc : BitVec 64} {b : Bool}
    (hc : rc = 5#64 ∨ rc = if b then 1#64 else 0#64) :
    (¬ rc.toNat < 5 → rc = 5#64) ∧ (rc = 1#64 → b = true) ∧
    (rc.toNat < 5 → rc ≠ 1#64 → b = false) := by
  refine ⟨fun hge => ?_, fun h1 => ?_, fun hlt hne => ?_⟩
  · rcases hc with rfl | h; · rfl
    · cases b <;> (simp at h; rw [h] at hge; exact absurd (by decide : _ < 5) hge)
  · rcases hc with rfl | h; · exact absurd h1 (by decide)
    · cases b; · simp at h; rw [h] at h1; exact absurd h1 (by decide)
      · rfl
  · rcases hc with rfl | h; · exact absurd hlt (by decide)
    · cases b; · rfl
      · simp at h; exact absurd h hne

private theorem pbt_cancel_set_pair_ok {verts : List PbtHomPtModel} {st : PbtArenaState}
    {edges esI esJ : List PbtDirEdgeModel} {i j : Nat}
    (hij : i < j) (hLenI : esI.length = edges.length) (hLenJ : esJ.length = edges.length)
    (hjLt : j < edges.length)
    (hInV : ∀ v ∈ verts, PbtHomPtInArena st v)
    (hAllV : ∀ (t : Nat) (ht : t < edges.length),
      (edges[t]'ht).v0 < verts.length ∧ (edges[t]'ht).v1 < verts.length ∧
      (let v0 := verts.getD (edges[t]'ht).v0 default; 0 < v0.w.len ∧ v0.w.neg = 0) ∧
      (let v1 := verts.getD (edges[t]'ht).v1 default; 0 < v1.w.len ∧ v1.w.neg = 0))
    (hKeepJ : ∀ (t : Nat) (ht : t < esJ.length),
      (esJ[t]'ht).v0 = (edges.getD t default).v0 ∧ (esJ[t]'ht).v1 = (edges.getD t default).v1 ∧
      (esJ[t]'ht).faceId = (edges.getD t default).faceId ∧ (esJ[t]'ht).cancelled ≤ 1)
    (hPrefC : ∀ (t : Nat) (ht : t < esJ.length), t < i →
      (esJ[t]'ht).cancelled = (esI[t]'(by omega)).cancelled)
    (hMonoC : ∀ (t : Nat) (ht : t < esJ.length), (esJ[t]'ht).cancelled = 0 →
      (esI[t]'(by omega)).cancelled = 0)
    (hFluxJ : ∀ a b : HomPt3,
      pbtEdgeListFlux (verts.map (PbtHomPtModel.toHomPt3 st.limbs)) esJ a b =
      pbtEdgeListFlux (verts.map (PbtHomPtModel.toHomPt3 st.limbs)) (edges.map fun e =>
        { e with cancelled := 0 }) a b)
    (hiC0 : (esJ[i]'(by omega)).cancelled = 0) (hjC0 : (esJ[j]'(by omega)).cancelled = 0)
    (heq0 : homPtEq ((verts.map (PbtHomPtModel.toHomPt3 st.limbs)).getD (edges[i]'(by omega)).v0
      default)
      ((verts.map (PbtHomPtModel.toHomPt3 st.limbs)).getD (edges[j]'hjLt).v1 default) = true)
    (heq1 : homPtEq ((verts.map (PbtHomPtModel.toHomPt3 st.limbs)).getD (edges[i]'(by omega)).v1
      default)
      ((verts.map (PbtHomPtModel.toHomPt3 st.limbs)).getD (edges[j]'hjLt).v0 default) = true) :
    let es' := (esJ.set i { esJ[i]'(by omega) with cancelled :=
      1 }).set j { esJ[j]'(by omega) with cancelled := 1 }
    es'.length = edges.length ∧
    (∀ (t : Nat) (ht : t < es'.length),
      (es'[t]'ht).v0 = (edges.getD t default).v0 ∧ (es'[t]'ht).v1 = (edges.getD t default).v1 ∧
      (es'[t]'ht).faceId = (edges.getD t default).faceId ∧ (es'[t]'ht).cancelled ≤ 1) ∧
    (∀ (t : Nat) (ht : t < es'.length), t < i →
      (es'[t]'ht).cancelled = (esI[t]'(by simp [es', hLenJ] at ht; omega)).cancelled) ∧
    (∀ (t : Nat) (ht : t < es'.length), (es'[t]'ht).cancelled = 0 →
      (esI[t]'(by simp [es', hLenJ] at ht; omega)).cancelled = 0) ∧
    (es'[i]'(by simp [es', hLenJ]; omega)).cancelled = 1 ∧
    (∀ a b : HomPt3, pbtEdgeListFlux (verts.map (PbtHomPtModel.toHomPt3 st.limbs)) es' a b =
      pbtEdgeListFlux (verts.map (PbtHomPtModel.toHomPt3 st.limbs)) (edges.map fun e =>
        { e with cancelled := 0 }) a b) := by
  intro es'
  refine ⟨by simp [es', hLenJ], ?_, ?_, ?_,
    by dsimp [es']; rw [List.getElem_set_ne (by omega), List.getElem_set_self], ?_⟩
  · intro t ht; dsimp [es']; by_cases htj : t = j
    · subst t; rw [List.getElem_set_self]; have h :=
        hKeepJ j (by omega); exact ⟨h.1, h.2.1, h.2.2.1, Nat.le_refl _⟩
    · rw [List.getElem_set_ne (Ne.symm htj)]; by_cases hti : t = i
      · subst t; rw [List.getElem_set_self]; have h :=
          hKeepJ i (by omega); exact ⟨h.1, h.2.1, h.2.2.1, Nat.le_refl _⟩
      · rw [List.getElem_set_ne (Ne.symm hti)]; exact hKeepJ t (by simp [es', hLenJ] at ht; omega)
  · intro t ht hti; dsimp [es']
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    exact hPrefC t (by simp [es', hLenJ] at ht; omega) hti
  · intro t ht ht0; dsimp [es'] at ht0; by_cases htj : t = j
    · subst t; rw [List.getElem_set_self] at ht0; dsimp only at ht0; omega
    · rw [List.getElem_set_ne (Ne.symm htj)] at ht0; by_cases hti : t = i
      · subst t; rw [List.getElem_set_self] at ht0; dsimp only at ht0; omega
      · rw [List.getElem_set_ne (Ne.symm hti)] at ht0
        exact hMonoC t (by simp [es', hLenJ] at ht; omega) ht0
  · intro a b; rw [← hFluxJ a b]
    have hWpos : ∀ (idx : Nat) (hidx : idx < verts.length),
        (let v := verts.getD idx default; 0 < v.w.len ∧ v.w.neg = 0) →
        0 < ((verts.map (PbtHomPtModel.toHomPt3 st.limbs)).getD idx default).w := by
      intro idx hidx hw
      have hgv : verts.getD idx default = verts[idx]'hidx := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      rw [hgv] at hw
      have hgm : (verts.map (PbtHomPtModel.toHomPt3 st.limbs)).getD idx default =
        (verts[idx]'hidx).toHomPt3 st.limbs := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      rw [hgm]; exact (pbtNumVal_gt_zero_iff (hInV _ (List.getElem_mem hidx)).2.2.2.2).mpr hw
    have hIv := hKeepJ i (by omega); have hJv := hKeepJ j (by omega)
    have hgi : edges.getD i default = edges[i]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < edges.length by omega)]
    have hgj : edges.getD j default = edges[j]'hjLt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]
    rw [hgi] at hIv; rw [hgj] at hJv
    have ⟨hiv0, hiv1, hw0, hw1⟩ := hAllV i (by omega)
    have ⟨hjv0, hjv1, hw2, hw3⟩ := hAllV j hjLt
    exact pbt_cancel_pair_flux_any (verts.map (PbtHomPtModel.toHomPt3 st.limbs)) esJ hij (by omega)
      hiC0 hjC0
      (by rw [hIv.1]; exact hWpos _ hiv0 hw0) (by rw [hIv.2.1]; exact hWpos _ hiv1 hw1)
      (by rw [hJv.1]; exact hWpos _ hjv0 hw2) (by rw [hJv.2.1]; exact hWpos _ hjv1 hw3)
      (by rw [hIv.1, hJv.2.1]; exact heq0) (by rw [hIv.2.1, hJv.1]; exact heq1) a b

private theorem pbt_cancel_loop1_done {verts : List PbtHomPtModel} {edges curE :
  List PbtDirEdgeModel}
    (hELen : curE.length = edges.length)
    (hKeepK : ∀ (t : Nat) (ht : t < curE.length),
      (curE[t]'ht).v0 = (edges.getD t default).v0 ∧ (curE[t]'ht).v1 = (edges.getD t default).v1 ∧
      (curE[t]'ht).faceId = (edges.getD t default).faceId)
    (hResetK : ∀ (t : Nat) (ht : t < curE.length), t < edges.length →
      (curE[t]'ht).cancelled = 0 ∧ (curE[t]'ht).v0 < verts.length ∧ (curE[t]'ht).v1 < verts.length ∧
      (let v0 := verts.getD (curE[t]'ht).v0 default; 0 < v0.w.len ∧ v0.w.neg = 0) ∧
      (let v1 := verts.getD (curE[t]'ht).v1 default; 0 < v1.w.len ∧ v1.w.neg = 0)) :
    curE = (edges.map fun e => { e with cancelled := 0 }) ∧
    (∀ (t : Nat) (ht : t < curE.length),
      (curE[t]'ht).v0 = (edges.getD t default).v0 ∧ (curE[t]'ht).v1 = (edges.getD t default).v1 ∧
      (curE[t]'ht).faceId = (edges.getD t default).faceId ∧ (curE[t]'ht).cancelled ≤ 1) ∧
    (∀ (t : Nat) (ht : t < edges.length),
      (edges[t]'ht).v0 < verts.length ∧ (edges[t]'ht).v1 < verts.length ∧
      (let v0 := verts.getD (edges[t]'ht).v0 default; 0 < v0.w.len ∧ v0.w.neg = 0) ∧
      (let v1 := verts.getD (edges[t]'ht).v1 default; 0 < v1.w.len ∧ v1.w.neg = 0)) := by
  have hCurEq : curE = edges.map fun e => { e with cancelled := 0 } := by
    apply List.ext_getElem (by simp [hELen])
    intro t ht1 _
    have ⟨hv0, hv1, hfid⟩ := hKeepK t ht1; have hc0 := (hResetK t ht1 (by omega)).1
    have hge : edges.getD t default = edges[t]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < edges.length by omega)]
    rw [hge] at hv0 hv1 hfid; simp only [List.getElem_map]
    cases hce : curE[t]'ht1 with
    | mk a b c d => simp only [hce] at hv0 hv1 hfid hc0; subst hv0 hv1 hfid hc0; rfl
  refine ⟨hCurEq, fun t ht => ?_, fun t ht => ?_⟩
  · have ⟨a, b, c⟩ := hKeepK t ht; exact ⟨a, b, c, by rw [(hResetK t ht (by omega)).1]; decide⟩
  · have h1 := hResetK t (by omega) ht; have ⟨hv0, hv1, _⟩ := hKeepK t (by omega)
    have hge : edges.getD t default = edges[t]'ht := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    rw [hge] at hv0 hv1; rw [hv0, hv1] at h1; exact h1.2

private theorem pbt_cancel_j_keep_no_opp {vertsMath : List HomPt3} {esJ : List PbtDirEdgeModel}
    {i j : Nat} (hiLt : i < esJ.length) (hjLt : j < esJ.length)
    (hNoOppJ : ∀ (q : Nat) (hq : q < esJ.length), i < q → q < j → (esJ[q]'hq).cancelled = 0 →
      ¬ (homPtEq (vertsMath.getD (esJ[i]'hiLt).v0 default) (vertsMath.getD (esJ[q]'hq).v1 default) =
        true ∧
         homPtEq (vertsMath.getD (esJ[i]'hiLt).v1 default) (vertsMath.getD (esJ[q]'hq).v0 default) =
           true))
    (hAtJ : (esJ[j]'hjLt).cancelled = 0 →
      ¬ (homPtEq (vertsMath.getD (esJ[i]'hiLt).v0 default) (vertsMath.getD (esJ[j]'hjLt).v1
        default) = true ∧
         homPtEq (vertsMath.getD (esJ[i]'hiLt).v1 default) (vertsMath.getD (esJ[j]'hjLt).v0
           default) = true)) :
    ∀ (q : Nat) (hq : q < esJ.length), i < q → q < j + 1 → (esJ[q]'hq).cancelled = 0 →
      ¬ (homPtEq (vertsMath.getD (esJ[i]'hiLt).v0 default) (vertsMath.getD (esJ[q]'hq).v1 default) =
        true ∧
         homPtEq (vertsMath.getD (esJ[i]'hiLt).v1 default) (vertsMath.getD (esJ[q]'hq).v0 default) =
           true) := by
  intro q hq hqi hqj hqc hOpp
  by_cases hqeq : q = j
  · subst hqeq; exact hAtJ hqc hOpp
  · exact hNoOppJ q hq hqi (by omega) hqc hOpp

private theorem pbt_cancel_j_exit_no_opp {vertsMath : List HomPt3}
    {edges esI esJ : List PbtDirEdgeModel} {i j matched : Nat}
    (hLenI : esI.length = edges.length) (hLenJ : esJ.length = edges.length)
    (hiLt : i < edges.length) (hm01 : matched ≤ 1)
    (hExit : j = edges.length ∨ matched = 1)
    (hKeepI : ∀ (t : Nat) (ht : t < esI.length),
      (esI[t]'ht).v0 = (edges.getD t default).v0 ∧ (esI[t]'ht).v1 = (edges.getD t default).v1 ∧
      (esI[t]'ht).faceId = (edges.getD t default).faceId ∧ (esI[t]'ht).cancelled ≤ 1)
    (hKeepJ : ∀ (t : Nat) (ht : t < esJ.length),
      (esJ[t]'ht).v0 = (edges.getD t default).v0 ∧ (esJ[t]'ht).v1 = (edges.getD t default).v1 ∧
      (esJ[t]'ht).faceId = (edges.getD t default).faceId ∧ (esJ[t]'ht).cancelled ≤ 1)
    (hMonoC : ∀ (t : Nat) (ht : t < esJ.length), (esJ[t]'ht).cancelled = 0 →
      (esI[t]'(by omega)).cancelled = 0)
    (hNoOppI : ∀ (p q : Nat) (hp : p < esI.length) (hq : q < esI.length),
      p < i → p < q → (esI[p]'hp).cancelled = 0 → (esI[q]'hq).cancelled = 0 →
      ¬ (homPtEq (vertsMath.getD (esI[p]'hp).v0 default) (vertsMath.getD (esI[q]'hq).v1 default) =
        true ∧
         homPtEq (vertsMath.getD (esI[p]'hp).v1 default) (vertsMath.getD (esI[q]'hq).v0 default) =
           true))
    (hM0 : matched = 0 → (esJ[i]'(by omega)).cancelled = 0 ∧
      ∀ (q : Nat) (hq : q < esJ.length), i < q → q < j → (esJ[q]'hq).cancelled = 0 →
        ¬ (homPtEq (vertsMath.getD (esJ[i]'(by omega)).v0 default) (vertsMath.getD (esJ[q]'hq).v1
          default) = true ∧
           homPtEq (vertsMath.getD (esJ[i]'(by omega)).v1 default) (vertsMath.getD (esJ[q]'hq).v0
             default) = true))
    (hM1 : matched = 1 → (esJ[i]'(by omega)).cancelled = 1) :
    ∀ (p q : Nat) (hp : p < esJ.length) (hq : q < esJ.length),
      p < i + 1 → p < q → (esJ[p]'hp).cancelled = 0 → (esJ[q]'hq).cancelled = 0 →
      ¬ (homPtEq (vertsMath.getD (esJ[p]'hp).v0 default) (vertsMath.getD (esJ[q]'hq).v1 default) =
        true ∧
         homPtEq (vertsMath.getD (esJ[p]'hp).v1 default) (vertsMath.getD (esJ[q]'hq).v0 default) =
           true) := by
  intro p q hp hq hpLt hpq hpc hqc hOpp
  by_cases hpi : p = i
  · subst hpi; rcases hExit with hjEnd | hm1
    · exact (hM0 (Classical.byContradiction fun h => by
        have := hM1 (by omega); omega)).2 q hq hpq (by omega) hqc hOpp
    · have := hM1 hm1; omega
  · have hpEq := hKeepJ p hp; have hqEq := hKeepJ q hq
    have hpI := hKeepI p (by omega); have hqI := hKeepI q (by omega)
    rw [hpEq.1, hpEq.2.1, hqEq.1, hqEq.2.1] at hOpp
    rw [← hpI.1, ← hpI.2.1, ← hqI.1, ← hqI.2.1] at hOpp
    exact hNoOppI p q (by omega) (by omega) (by omega) hpq (hMonoC p hp hpc) (hMonoC q hq hqc) hOpp

#assert_std3 pbtU64Slots_to_array
#assert_std3 pbtU64ArrayAt_to_slots
#assert_std3 pbtPinchHeRoAt_lift
#assert_std3 pbtPinchHeRoArrayAt_lift
#assert_std3 pbtHomPtRoArrayAt_lift
#assert_std3 pbtCellHeRoAt_lift
#assert_std3 pbtCellHeRoArrayAt_lift
#assert_std3 pbtPolyRoAt_lift
#assert_std3 pbtPolyAt_to_slot
#assert_std3 pbtPolyAt_to_slot_sep
#assert_std3 pbtPolyAt_to_ro
#assert_std3 pbtPolySlot_store
#assert_std3 bv64_add_mul_step
#assert_std3 pbtHomPtArrayAt_snoc
#assert_std3 pbtHomPtArrayAt_ro
#assert_std3 pbtNumArrayAt_snoc
#assert_std3 pbtNumArrayAt_to_slots
#assert_std3 pbtNumSlots_append
#assert_std3 pbtNumArrayAt_ro
#assert_std3 pbtPolyArrayAt_snoc

public theorem brep_pbt_cancel_coplanar_seams_wp (Γ : Env)
    (hEq : Γ.Has "brep_pbt_hom_pt_eq" brepPbtHomPtEqSpec) :
    ∀ xs m Q X, brepPbtCancelCoplanarSeamsSpec xs m Q X →
      Func.wp Γ brep_pbt_cancel_coplanar_seams.body xs m Q X := by
  dsimp [brep_pbt_cancel_coplanar_seams]
  rintro ⟨arenaPtr, vertsPtr, nVertsBv, edgesPtr, nEdgesBv, ⟨⟩⟩ m Q X
    ⟨st, verts, edges, R, rfl, rfl, hELenLt, hInV, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtArenaAt arenaPtr st ⋆ PbtDirEdgeArrayAt edgesPtr edges) ⋆ R) m)
  have hmEq0 : (PbtArenaAt arenaPtr st ⋆ PbtDirEdgeArrayAt edgesPtr edges ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hVRoR := hRoR mR hRm; have hVLenLt := hVRoR.1
  obtain ⟨_, _, hWf0, _, _, _⟩ := pbtArenaAt_open8 (fperm% hmEq0 : (PbtArenaAt arenaPtr st ⋆ _) m)
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl; have hMaxBv : (0x0FFFFFFF : BitVec 64).toNat =
    pbtMaxCount := rfl
  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl; have h5Bv : (5 : BitVec 64).toNat = 5 := rfl
  have hV64 := bv64_ofNat_toNat_pbt (n := verts.length) (by omega)
  have hE64 := bv64_ofNat_toNat_pbt (n := edges.length) (by omega)
  let vertsMath := verts.map (PbtHomPtModel.toHomPt3 st.limbs)
  let resetEdges := edges.map fun e => { e with cancelled := 0 }
  have hFail : ∀ (rc : BitVec 64) (st' : PbtArenaState) (es' : List PbtDirEdgeModel) (m' : Mem 64),
      (rc = 5#64 ∨ rc = 6#64) → st'.Wf → st.Extends st' → es'.length = edges.length →
      (PbtArenaAt arenaPtr st' ⋆ PbtDirEdgeArrayAt edgesPtr es' ⋆ Eq mR) m' → Q (rc, ()) m' :=
    fun rc st' es' m' hrc hWf' hE' hLen' hm' => hQ rc st' es' m' (Or.inr hrc) hWf' hE' hLen'
      (fperm% (sep_eq_to_pred_pbt hRm (fperm% hm' : (_ ⋆ Eq mR) m')))
      (fun h => by rcases hrc with rfl | rfl <;> exact absurd h (by decide))
  unfold Func.wp brep_pbt_cancel_coplanar_seams_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail 6#64 st edges m (Or.inr rfl) hWf0 (pbtArenaExtends_refl st) rfl hmEq0
    · ftactic => exact hFail 6#64 st edges m (Or.inr rfl) hWf0 (pbtArenaExtends_refl st) rfl hmEq0
    ftactic =>
    have hVLeM : verts.length ≤ pbtMaxCount := by omega
    have hELeM : edges.length ≤ pbtMaxCount := by omega
    floop_inv (inv := fun (k, ()) ml => k.toNat ≤ edges.length ∧
        ∃ curE : List PbtDirEdgeModel, curE.length = edges.length ∧
          (∀ (t : Nat) (ht : t < curE.length), (curE[t]'ht).v0 = (edges.getD t default).v0 ∧
            (curE[t]'ht).v1 = (edges.getD t default).v1 ∧
            (curE[t]'ht).faceId = (edges.getD t default).faceId) ∧
          (∀ (t : Nat) (ht : t < curE.length), t < k.toNat → (curE[t]'ht).cancelled = 0 ∧
            (curE[t]'ht).v0 < verts.length ∧ (curE[t]'ht).v1 < verts.length ∧
            (let v0 := verts.getD (curE[t]'ht).v0 default; 0 < v0.w.len ∧ v0.w.neg = 0) ∧
            (let v1 := verts.getD (curE[t]'ht).v1 default; 0 < v1.w.len ∧ v1.w.neg = 0)) ∧
          (PbtArenaAt arenaPtr st ⋆ PbtDirEdgeArrayAt edgesPtr curE ⋆ Eq mR) ml)
      (μ := fun (k, ()) => edges.length - k.toNat)
    · fjump; refine ⟨Nat.zero_le _, edges, rfl, fun t ht => ?_, fun _ _ ht => by omega, hmEq0⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    · rename_i mlK ihK hkLe curE hELen hKeepK hResetK hmK; clear hmEq0 hm0
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hkLt : k.toNat < edges.length := by omega
            have hk1Nat := bv64_add1_toNat_pbt (x := k) (by omega)
            obtain ⟨hv0b, hv1b, _, _, hE0, hE1, _⟩ := pbtDirEdgeArrayAt_load (i := k.toNat)
              (by omega) (fperm% hmK : (PbtDirEdgeArrayAt edgesPtr curE ⋆ _) mlK)
            have hEMul := bv64_mul32_pbt edgesPtr k; rw [← hEMul] at hE0 hE1
            apply wp_load64_pbt hE0
          fsteps_nogrp; ftactic => apply wp_load64_pbt hE1
          fsteps_nogrp
          · ftactic =>
              exact hFail 6#64 st curE mlK (Or.inr rfl) hWf0 (pbtArenaExtends_refl st) hELen hmK
          · ftactic =>
              exact hFail 6#64 st curE mlK (Or.inr rfl) hWf0 (pbtArenaExtends_refl st) hELen hmK
          ftactic =>
            have hv064 := bv64_ofNat_toNat_pbt hv0b; have hv164 := bv64_ofNat_toNat_pbt hv1b
            have hv0Lt : (curE[k.toNat]'(by omega)).v0 < verts.length := by omega
            have hv1Lt : (curE[k.toNat]'(by omega)).v1 < verts.length := by omega
            have hFailK := hFail 6#64 st curE mlK (Or.inr rfl) hWf0 (pbtArenaExtends_refl st)
              hELen hmK
            have hVRoK := pbtHomPtRoArrayAt_lift (fperm% hmK : (_ ⋆ Eq mR) mlK) hVRoR
            have hV0Ro := hVRoK.2 _ hv0Lt; have hV1Ro := hVRoK.2 _ hv1Lt
            have hV0Mul : vertsPtr + BitVec.ofNat 64 (curE[k.toNat]'(by omega)).v0 *
                (128 : BitVec 64) =
                vertsPtr + BitVec.ofNat 64 (128 * (curE[k.toNat]'(by omega)).v0) := by
              rw [bv64_mul128_pbt, hv064]
            have hV1Mul : vertsPtr + BitVec.ofNat 64 (curE[k.toNat]'(by omega)).v1 *
                (128 : BitVec 64) =
                vertsPtr + BitVec.ofNat 64 (128 * (curE[k.toNat]'(by omega)).v1) := by
              rw [bv64_mul128_pbt, hv164]
            have hV0L := hV0Ro.2.2.2.2.2.2.2.2.1; have hV0N := hV0Ro.2.2.2.2.2.2.2.2.2.1
            have hV1L := hV1Ro.2.2.2.2.2.2.2.2.1; have hV1N := hV1Ro.2.2.2.2.2.2.2.2.2.1
            have hV0Nb := hV0Ro.2.2.2.2.2.1; have hV1Nb := hV1Ro.2.2.2.2.2.1
            rw [← hV0Mul] at hV0L hV0N; rw [← hV1Mul] at hV1L hV1N
            clear hVRoK hV0Ro hV1Ro hE0 hE1; apply wp_load64_add_pbt hV0L
          fsteps_nogrp
          · ftactic => exact hFailK
          ftactic =>
            have hv0wPos := bv64_ne0_pos (by assumption :
              BitVec.ofNat 64 (verts[(curE[k.toNat]'(by omega)).v0]'hv0Lt).w.len ≠ 0#64)
            apply wp_load64_add_pbt hV0N
          fsteps_nogrp
          · ftactic => exact hFailK
          ftactic =>
            have hv0wNeg0 := bv64_eq0_nat hV0Nb (by assumption); apply wp_load64_add_pbt hV1L
          fsteps_nogrp
          · ftactic => exact hFailK
          ftactic =>
            have hv1wPos := bv64_ne0_pos (by assumption :
              BitVec.ofNat 64 (verts[(curE[k.toNat]'(by omega)).v1]'hv1Lt).w.len ≠ 0#64)
            apply wp_load64_add_pbt hV1N
          fsteps_nogrp
          · ftactic => exact hFailK
          ftactic =>
            have hv1wNeg0 := bv64_eq0_nat hV1Nb (by assumption)
            obtain ⟨okSt, hmSt⟩ := pbtDirEdgeArrayAt_set_cancelled 0 (by decide) (i := k.toNat)
              (by omega) (fperm% hmK : (PbtDirEdgeArrayAt edgesPtr curE ⋆ _) mlK)
            rw [← hEMul] at okSt hmSt; clear hmK hV0L hV0N hV1L hV1N; apply wp_store64_imm_pbt okSt
          fsteps_nogrp
          · ftactic => have : (k + 1).toNat = k.toNat + 1 := hk1Nat; omega
          · ftactic =>
            have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat; rw [hk1']
            refine ⟨by omega, curE.set k.toNat { curE[k.toNat]'(by omega) with cancelled := 0 },
              by simp [hELen], ?_, ?_, by fperm hmSt⟩
            · intro t ht; by_cases htk : t = k.toNat
              · subst htk; rw [List.getElem_set_self]; exact hKeepK k.toNat (by omega)
              · rw [List.getElem_set_ne (Ne.symm htk)]
                exact hKeepK t (by simp [hELen] at ht; omega)
            · intro t ht htkLt; by_cases htk : t = k.toNat
              · subst htk; rw [List.getElem_set_self]
                have hgv0 : verts.getD (curE[k.toNat]'(by omega)).v0 default =
                  verts[(curE[k.toNat]'(by omega)).v0]'hv0Lt := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv0Lt]
                have hgv1 : verts.getD (curE[k.toNat]'(by omega)).v1 default =
                  verts[(curE[k.toNat]'(by omega)).v1]'hv1Lt := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv1Lt]
                exact ⟨rfl, hv0Lt, hv1Lt, by rw [hgv0]; exact ⟨hv0wPos, hv0wNeg0⟩,
                  by rw [hgv1]; exact ⟨hv1wPos, hv1wNeg0⟩⟩
              · rw [List.getElem_set_ne (Ne.symm htk)]
                exact hResetK t (by simp [hELen] at ht; omega) (by omega)
        · ftactic =>
          have hkEq : k.toNat = edges.length := by omega
          have ⟨hCurEqReset, hKeepInit, hAllV⟩ :=
            pbt_cancel_loop1_done hELen hKeepK (fun t ht _ => hResetK t ht (by omega))
          clear ihK hkLe hkEq hKeepK hResetK
          floop_inv
            (inv := fun (i, ()) mlI =>
              i.toNat ≤ edges.length ∧
              ∃ (stI : PbtArenaState) (esI : List PbtDirEdgeModel),
                stI.Wf ∧ st.Extends stI ∧ esI.length = edges.length ∧
                (∀ (t : Nat) (ht : t < esI.length),
                  (esI[t]'ht).v0 = (edges.getD t default).v0 ∧
                    (esI[t]'ht).v1 = (edges.getD t default).v1 ∧
                  (esI[t]'ht).faceId = (edges.getD t default).faceId ∧ (esI[t]'ht).cancelled ≤ 1) ∧
                (∀ a b : HomPt3,
                  pbtEdgeListFlux vertsMath esI a b = pbtEdgeListFlux vertsMath resetEdges a b) ∧
                (∀ (p q : Nat) (hp : p < esI.length) (hq : q < esI.length),
                  p < i.toNat → p < q → (esI[p]'hp).cancelled = 0 → (esI[q]'hq).cancelled = 0 →
                  ¬ (homPtEq (vertsMath.getD (esI[p]'hp).v0 default) (vertsMath.getD (esI[q]'hq).v1
                    default) = true ∧
                     homPtEq (vertsMath.getD (esI[p]'hp).v1 default) (vertsMath.getD (esI[q]'hq).v0
                       default) = true)) ∧
                (PbtArenaAt arenaPtr stI ⋆ PbtDirEdgeArrayAt edgesPtr esI ⋆ Eq mR) mlI)
            (μ := fun (i, ()) => edges.length - i.toNat)
          · fjump
            exact ⟨Nat.zero_le _, st, curE, hWf0, pbtArenaExtends_refl st, hELen, hKeepInit,
              fun a b => by rw [hCurEqReset], fun _ _ _ _ hp => by omega, hmK⟩
          · rename_i mlI ihI hiLe stI esI hWfI hExtI hLenI hKeepI hFluxI hNoOppI hmI
            clear hmK hCurEqReset hKeepInit hELen curE
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hiLt : i.toNat < edges.length := by omega
                  have hi1Nat := bv64_add1_toNat_pbt (x := i) (by omega)
                  obtain ⟨hEiv0b, hEiv1b, _, hEicb, hEi0, hEi1, hEiC⟩ :=
                    pbtDirEdgeArrayAt_load (i := i.toNat) (by omega)
                      (fperm% hmI : (PbtDirEdgeArrayAt edgesPtr esI ⋆ _) mlI)
                  have hEiMul := bv64_mul32_pbt edgesPtr i
                  rw [← hEiMul] at hEi0 hEi1 hEiC
                  apply wp_join_group (ts := [])
                    (P := fun () mlN =>
                      ∃ (stN : PbtArenaState) (esN : List PbtDirEdgeModel),
                        stN.Wf ∧ st.Extends stN ∧ esN.length = edges.length ∧
                        (∀ (t : Nat) (ht : t < esN.length),
                          (esN[t]'ht).v0 = (edges.getD t default).v0 ∧
                            (esN[t]'ht).v1 = (edges.getD t default).v1 ∧
                          (esN[t]'ht).faceId = (edges.getD t default).faceId ∧
                            (esN[t]'ht).cancelled ≤ 1) ∧
                        (∀ a b : HomPt3,
                          pbtEdgeListFlux vertsMath esN a b =
                            pbtEdgeListFlux vertsMath resetEdges a b) ∧
                        (∀ (p q : Nat) (hp : p < esN.length) (hq : q < esN.length),
                          p < i.toNat + 1 → p < q → (esN[p]'hp).cancelled = 0 →
                            (esN[q]'hq).cancelled = 0 →
                          ¬ (homPtEq (vertsMath.getD (esN[p]'hp).v0 default) (vertsMath.getD
                            (esN[q]'hq).v1 default) = true ∧
                             homPtEq (vertsMath.getD (esN[p]'hp).v1 default) (vertsMath.getD
                               (esN[q]'hq).v0 default) = true)) ∧
                        (PbtArenaAt arenaPtr stN ⋆ PbtDirEdgeArrayAt edgesPtr esN ⋆ Eq mR) mlN)
                · ftactic =>
                    rintro _Ji ⟨⟩ mlN ⟨stN, esN, hWfN, hExtN, hLenN, hKeepN, hFluxN, hNoOppN, hmN⟩
                  fsteps_nogrp
                  · ftactic => have : (i + 1).toNat = i.toNat + 1 := hi1Nat; omega
                  · ftactic =>
                    have hi1' : (i + 1).toNat = i.toNat + 1 := hi1Nat; rw [hi1']
                    exact ⟨by omega, stN, esN, hWfN, hExtN, hLenN, hKeepN, hFluxN, hNoOppN, hmN⟩
                · ftactic => intro Ji hJi; apply wp_load64_pbt hEiC
                  fsteps_nogrp
                  · ftactic =>
                      have hiC0 := bv64_eq0_nat hEicb (by assumption)
                      apply wp_load64_pbt hEi0
                    fsteps_nogrp
                    ftactic => apply wp_load64_pbt hEi1
                    fsteps_nogrp
                    ftactic =>
                      clear hEi0 hEi1 hEiC
                      floop_inv
                        (inv := fun (j, matched, ()) mlJ =>
                          i.toNat + 1 ≤ j.toNat ∧ j.toNat ≤ edges.length ∧ matched.toNat ≤ 1 ∧
                          ∃ (stJ : PbtArenaState) (esJ : List PbtDirEdgeModel) (hLenJ : esJ.length =
                            edges.length),
                            stJ.Wf ∧ st.Extends stJ ∧
                            (∀ (t : Nat) (ht : t < esJ.length),
                              (esJ[t]'ht).v0 = (edges.getD t default).v0 ∧
                                (esJ[t]'ht).v1 = (edges.getD t default).v1 ∧
                              (esJ[t]'ht).faceId = (edges.getD t default).faceId ∧
                                (esJ[t]'ht).cancelled ≤ 1) ∧
                            (∀ (t : Nat) (ht : t < esJ.length), t < i.toNat →
                              (esJ[t]'ht).cancelled = (esI[t]'(by omega)).cancelled) ∧
                            (∀ (t : Nat) (ht : t < esJ.length), (esJ[t]'ht).cancelled = 0 →
                              (esI[t]'(by omega)).cancelled = 0) ∧
                            (matched.toNat = 0 → (esJ[i.toNat]'(by omega)).cancelled = 0 ∧
                              ∀ (q : Nat) (hq : q < esJ.length), i.toNat < q → q < j.toNat →
                                (esJ[q]'hq).cancelled = 0 →
                                ¬ (homPtEq (vertsMath.getD (esJ[i.toNat]'(by omega)).v0 default)
                                  (vertsMath.getD (esJ[q]'hq).v1 default) = true ∧
                                   homPtEq (vertsMath.getD (esJ[i.toNat]'(by omega)).v1 default)
                                     (vertsMath.getD (esJ[q]'hq).v0 default) = true)) ∧
                            (matched.toNat = 1 → (esJ[i.toNat]'(by omega)).cancelled = 1) ∧
                            (∀ a b : HomPt3,
                              pbtEdgeListFlux vertsMath esJ a b =
                                pbtEdgeListFlux vertsMath resetEdges a b) ∧
                            (PbtArenaAt arenaPtr stJ ⋆ PbtDirEdgeArrayAt edgesPtr esJ ⋆ Eq mR) mlJ)
                        (μ := fun (j, _, ()) => edges.length - j.toNat)
                      · fjump
                        have hi1' : (i + 1).toNat = i.toNat + 1 := hi1Nat
                        refine ⟨by omega, by omega, by decide, stI, esI, hLenI, hWfI, hExtI, hKeepI,
                          fun _ _ _ => rfl, fun _ _ h => h, fun _ => ⟨hiC0, fun _ _ h1 h2 =>
                            by omega⟩,
                          fun h => absurd h (by decide), hFluxI, hmI⟩
                      · rename_i mlJ ihJ hjGe hjLe hm01 stJ esJ hLenJ hWfJ hExtJ hKeepJ hPrefC
                          hMonoC hM0 hM1 hFluxJ hmJ
                        clear hmI
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hjLt : j.toNat < edges.length := by omega
                              have hj1Nat := bv64_add1_toNat_pbt (x := j) (by omega)
                              have hmZero : matched.toNat = 0 :=
                                congrArg BitVec.toNat (by assumption : matched = 0#64)
                              have ⟨hiC0J, hNoOppJ⟩ := hM0 hmZero
                              obtain ⟨_, hEjv1b, _, hEjcb, _, hEj1, hEjC⟩ :=
                                pbtDirEdgeArrayAt_load (i := j.toNat) (by omega)
                                  (fperm% hmJ : (PbtDirEdgeArrayAt edgesPtr esJ ⋆ _) mlJ)
                              have hEjMul := bv64_mul32_pbt edgesPtr j
                              rw [← hEjMul] at hEj1 hEjC
                              apply wp_join_group (ts := [i64])
                                (P := fun (mNext, ()) mlJ' =>
                                  mNext.toNat ≤ 1 ∧
                                  ∃ (st' : PbtArenaState) (es' : List PbtDirEdgeModel) (hLen' :
                                    es'.length = edges.length),
                                    st'.Wf ∧ st.Extends st' ∧
                                    (∀ (t : Nat) (ht : t < es'.length),
                                      (es'[t]'ht).v0 = (edges.getD t default).v0 ∧
                                        (es'[t]'ht).v1 = (edges.getD t default).v1 ∧
                                      (es'[t]'ht).faceId = (edges.getD t default).faceId ∧
                                        (es'[t]'ht).cancelled ≤ 1) ∧
                                    (∀ (t : Nat) (ht : t < es'.length), t < i.toNat →
                                      (es'[t]'ht).cancelled = (esI[t]'(by omega)).cancelled) ∧
                                    (∀ (t : Nat) (ht : t < es'.length), (es'[t]'ht).cancelled = 0 →
                                      (esI[t]'(by omega)).cancelled = 0) ∧
                                    (mNext.toNat = 0 → (es'[i.toNat]'(by omega)).cancelled = 0 ∧
                                      ∀ (q : Nat) (hq : q < es'.length), i.toNat < q →
                                        q < j.toNat + 1 → (es'[q]'hq).cancelled = 0 →
                                        ¬ (homPtEq (vertsMath.getD (es'[i.toNat]'(by omega)).v0
                                          default) (vertsMath.getD (es'[q]'hq).v1 default) = true ∧
                                           homPtEq (vertsMath.getD (es'[i.toNat]'(by omega)).v1
                                             default) (vertsMath.getD (es'[q]'hq).v0 default) =
                                               true)) ∧
                                    (mNext.toNat = 1 → (es'[i.toNat]'(by omega)).cancelled = 1) ∧
                                    (∀ a b : HomPt3,
                                      pbtEdgeListFlux vertsMath es' a b =
                                        pbtEdgeListFlux vertsMath resetEdges a b) ∧
                                    (PbtArenaAt arenaPtr st' ⋆ PbtDirEdgeArrayAt edgesPtr es' ⋆
                                      Eq mR) mlJ')
                            · ftactic =>
                                rintro _Jj ⟨mNext, ⟨⟩⟩ mlJ' ⟨hmN01, st', es', hLen', hWf', hExt',
                                  hKeep', hPr', hMn', hM0', hM1', hFl', hm'⟩
                              fsteps_nogrp
                              · ftactic => have : (j + 1).toNat = j.toNat + 1 := hj1Nat; omega
                              · ftactic =>
                                have hj1' : (j + 1).toNat = j.toNat + 1 := hj1Nat; rw [hj1']
                                exact ⟨by omega, by omega, hmN01, st', es', hLen', hWf', hExt',
                                  hKeep', hPr', hMn', hM0', hM1', hFl', hm'⟩
                            · ftactic => intro Jj hJj; apply wp_load64_pbt hEjC
                              fsteps_nogrp
                              · ftactic =>
                                  have hjC0 := bv64_eq0_nat hEjcb (by assumption)
                                  apply wp_load64_pbt hEj1
                                fsteps_nogrp
                                ftactic =>
                                  clear hEjC hEj1
                                  have hgi : edges.getD i.toNat default = edges[i.toNat]'hiLt := by
                                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]
                                  have hgj : edges.getD j.toNat default = edges[j.toNat]'hjLt := by
                                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]
                                  obtain ⟨hIvI0, hIvI1, _, _⟩ := hKeepI i.toNat (by omega)
                                  obtain ⟨hIvJ0, hIvJ1, _, _⟩ := hKeepJ i.toNat (by omega)
                                  obtain ⟨hJvJ0, hJvJ1, _, _⟩ := hKeepJ j.toNat (by omega)
                                  rw [hgi] at hIvI0 hIvI1 hIvJ0 hIvJ1; rw [hgj] at hJvJ0 hJvJ1
                                  have ⟨hiv0Lt, hiv1Lt, hiv0W, hiv1W⟩ := hAllV i.toNat hiLt
                                  have ⟨hjv0Lt, hjv1Lt, hjv0W, hjv1W⟩ := hAllV j.toNat hjLt
                                  rw [bv64_mul128_pbt, bv64_ofNat_toNat_pbt hEiv0b, hIvI0,
                                      bv64_mul128_pbt, bv64_ofNat_toNat_pbt hEjv1b, hJvJ1]
                                  refine pbt_hom_pt_eq_call hEq hWf0 hWfJ hExtJ hiv0Lt hjv1Lt hInV
                                    hiv0W hjv1W hVRoR hmJ
                                    fun rc0 st1 m1 hWf1 hE01 hm1 hRc0 => ?_
                                  have ⟨hGe5_0, hEq1_0, hNe1_0⟩ := pbt_eq_rc_cases hRc0
                                  clear hmJ
                                fsteps_nogrp
                                · ftactic =>
                                    exact hFail rc0 st1 esJ m1 (Or.inl (hGe5_0 (by omega))) hWf1
                                      hE01 hLenJ hm1
                                ftactic =>
                                  apply wp_join_group (ts := [i64]) (P :=
                                    fun (mN, ()) ml' => Jj (mN, ()) ml')
                                · ftactic => rintro _ ⟨mN, ⟨⟩⟩ ml' h; exact h
                                · ftactic => intro J2 hJ2
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hEq0T := hEq1_0 (by assumption)
                                      obtain ⟨hEjv0b, _, _, _, hEj0, _, _⟩ :=
                                        pbtDirEdgeArrayAt_load (i := j.toNat) (by omega)
                                          (fperm% hm1 : (PbtDirEdgeArrayAt edgesPtr esJ ⋆ _) m1)
                                      rw [← hEjMul] at hEj0
                                      apply wp_load64_pbt hEj0
                                    fsteps_nogrp
                                    ftactic =>
                                      rw [bv64_mul128_pbt, bv64_ofNat_toNat_pbt hEiv1b, hIvI1,
                                          bv64_mul128_pbt, bv64_ofNat_toNat_pbt hEjv0b, hJvJ0]
                                      refine pbt_hom_pt_eq_call hEq hWf0 hWf1 hE01 hiv1Lt hjv0Lt
                                        hInV
                                        (hAllV i.toNat hiLt).2.2.2 (hAllV j.toNat hjLt).2.2.1 hVRoR
                                          hm1
                                        fun rc1 st2 m2 hWf2 hE02 hm2 hRc1 => ?_
                                      have ⟨hGe5_1, hEq1_1, hNe1_1⟩ := pbt_eq_rc_cases hRc1
                                      clear hm1 hEj0
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hFail rc1 st2 esJ m2 (Or.inl (hGe5_1 (by omega)))
                                          hWf2 hE02 hLenJ hm2
                                    ftactic =>
                                      apply wp_join_group (ts := [i64]) (P :=
                                        fun (mN, ()) ml' => Jj (mN, ()) ml')
                                    · ftactic => rintro _ ⟨mN, ⟨⟩⟩ ml' h; exact hJ2 _ _ h
                                    · ftactic => intro _ _
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hEq1T := hEq1_1 (by assumption)
                                          obtain ⟨okSi, hmSi⟩ :=
                                            pbtDirEdgeArrayAt_set_cancelled 1 (by decide)
                                            (i := i.toNat) (by omega) (fperm% hm2 :
                                              (PbtDirEdgeArrayAt edgesPtr esJ ⋆ _) m2)
                                          rw [← hEiMul] at okSi hmSi
                                          obtain ⟨okSj, hmSj⟩ :=
                                            pbtDirEdgeArrayAt_set_cancelled 1 (by decide)
                                            (i := j.toNat) (by simp [hLenJ]; omega) (fperm% hmSi :
                                              (PbtDirEdgeArrayAt edgesPtr _ ⋆ _) _)
                                          rw [← hEjMul] at okSj hmSj; clear hm2 hmSi
                                          have hSetEq :
                                            (esJ.set i.toNat { esJ[i.toNat]'(by omega) with
                                              cancelled := 1 })[j.toNat]'(by simp [hLenJ]; omega) =
                                              esJ[j.toNat]'(by omega) := by
                                                rw [List.getElem_set_ne (by omega)]
                                          rw [hSetEq] at hmSj
                                          apply wp_store64_imm_pbt okSi
                                        fsteps_nogrp
                                        ftactic => apply wp_store64_imm_pbt okSj
                                        fsteps_nogrp
                                        ftactic =>
                                          have hOk :=
                                            pbt_cancel_set_pair_ok (by omega) hLenI hLenJ hjLt hInV
                                              hAllV hKeepJ
                                            hPrefC hMonoC hFluxJ hiC0J hjC0 hEq0T hEq1T
                                          exact ⟨st2, _, hOk.1, hWf2, hE02, hOk.2.1, hOk.2.2.1,
                                            hOk.2.2.2.1,
                                            fun h => absurd h (by decide), fun _ =>
                                              hOk.2.2.2.2.1, hOk.2.2.2.2.2, by fperm hmSj⟩
                                      · ftactic =>
                                          have hEq1F := hNe1_1 (by omega) (by assumption)
                                          exact ⟨by omega, st2, esJ, hLenJ, hWf2, hE02, hKeepJ,
                                            hPrefC, hMonoC,
                                            fun _ => ⟨hiC0J,
                                              pbt_cancel_j_keep_no_opp (by omega) (by omega) hNoOppJ
                                              fun _ ⟨_, he1⟩ =>
                                                by rw [hIvJ1,
                                                  hJvJ0] at he1; rw [hEq1F] at he1; exact absurd
                                                    he1 (by decide)⟩,
                                            fun h => by omega, hFluxJ, hm2⟩
                                  · ftactic =>
                                      have hEq0F := hNe1_0 (by omega) (by assumption)
                                      exact ⟨by omega, st1, esJ, hLenJ, hWf1, hE01, hKeepJ, hPrefC,
                                        hMonoC,
                                        fun _ => ⟨hiC0J,
                                          pbt_cancel_j_keep_no_opp (by omega) (by omega) hNoOppJ
                                          fun _ ⟨he0, _⟩ =>
                                            by rw [hIvJ0,
                                              hJvJ1] at he0; rw [hEq0F] at he0; exact absurd he0
                                                (by decide)⟩,
                                        fun h => by omega, hFluxJ, hm1⟩
                              · ftactic =>
                                have hjCnz :=
                                  bv64_ne0_pos (by assumption :
                                    BitVec.ofNat 64 (esJ[j.toNat]'(by omega)).cancelled ≠ 0#64)
                                exact ⟨by omega, stJ, esJ, hLenJ, hWfJ, hExtJ, hKeepJ, hPrefC,
                                  hMonoC,
                                  fun _ => ⟨hiC0J,
                                    pbt_cancel_j_keep_no_opp (by omega) (by omega) hNoOppJ fun h =>
                                      by omega⟩,
                                  fun h => by omega, hFluxJ, hmJ⟩
                          · ftactic =>
                            have hMNe0 : matched.toNat ≠ 0 :=
                              fun h => (by assumption : matched ≠ 0#64) (BitVec.eq_of_toNat_eq h)
                            exact ⟨stJ, esJ, hWfJ, hExtJ, hLenJ, hKeepJ, hFluxJ,
                              pbt_cancel_j_exit_no_opp hLenI hLenJ hiLt hm01 (Or.inr (by omega))
                                hKeepI hKeepJ hMonoC hNoOppI hM0 hM1, hmJ⟩
                          · ftactic =>
                            exact ⟨stJ, esJ, hWfJ, hExtJ, hLenJ, hKeepJ, hFluxJ,
                              pbt_cancel_j_exit_no_opp hLenI hLenJ hiLt hm01 (Or.inl (by omega))
                                hKeepI hKeepJ hMonoC hNoOppI hM0 hM1, hmJ⟩
                  · ftactic =>
                    have hiCnz :=
                      bv64_ne0_pos (by assumption :
                        BitVec.ofNat 64 (esI[i.toNat]'(by omega)).cancelled ≠ 0#64)
                    refine ⟨stI, esI, hWfI, hExtI, hLenI, hKeepI, hFluxI, ?_, hmI⟩
                    intro p q hp hq hpLt hpq hpc hqc hOpp
                    by_cases hpi : p = i.toNat
                    · subst hpi; omega
                    · exact hNoOppI p q hp hq (by omega) hpq hpc hqc hOpp
              · ftactic =>
                have hiEq : i.toNat = edges.length := by omega
                apply hQ 1#64 stI esI mlI (Or.inl rfl) hWfI hExtI hLenI
                  (fperm% (sep_eq_to_pred_pbt hRm (fperm% hmI : (_ ⋆ Eq mR) mlI)))
                intro _; refine ⟨hVLeM, hELeM, hKeepI, hFluxI, fun p q hp hq hpq =>
                  hNoOppI p q hp hq (by omega) hpq⟩

#assert_std3 brep_pbt_cancel_coplanar_seams_wp

/-! ## 6. `brep_pbt_sh_split_poly_hom_wp` (`10`) -/

public theorem pbtPolySlot_store_vcount0 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtPolySlot p ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    (PbtPolySlot p ⋆ R) (storeMem m i64 (p + 16#64) 0#64) := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_pbt] at harr
    have hs : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok, hm'⟩ := store_cell64 0#64 (fperm% hs : (cell64 (p + 16#64) w2 ⋆ _) m)
    refine ⟨ok, ?_⟩
    have hA : (array64 p [w0, w1, 0#64, w3, w4, w5, w6, w7] ⋆ R)
        (storeMem m i64 (p + 16#64) 0#64) := by
      rw [array64_eight_eq_pbt]; exact fperm% hm'
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
    exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨_, rfl, hA'⟩, hB'⟩

private theorem pbtHomPtAt_to_slot_sep {p : BitVec 64} {pt : PbtHomPtModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtHomPtAt p pt ⋆ R) m) :
    (PbtHomPtSlot p ⋆ R) m := by
  unfold PbtHomPtAt at hm; unfold PbtHomPtSlot
  have h1 := pbtNumAt_to_slot_sep (fperm% hm : (PbtNumAt p pt.x ⋆ _) m)
  have h2 := pbtNumAt_to_slot_sep (fperm% h1 : (PbtNumAt (p + 32#64) pt.y ⋆ _) m)
  have h3 := pbtNumAt_to_slot_sep (fperm% h2 : (PbtNumAt (p + 64#64) pt.z ⋆ _) m)
  have h4 := pbtNumAt_to_slot_sep (fperm% h3 : (PbtNumAt (p + 96#64) pt.w ⋆ _) m)
  exact fperm% h4

public theorem pbtHomPtArrayAt_to_slots (base : BitVec 64) (pts : List PbtHomPtModel)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtHomPtArrayAt base pts ⋆ R) m) :
    (PbtHomPtSlots base pts.length ⋆ R) m := by
  induction pts generalizing base R with
  | nil => simpa [PbtHomPtArrayAt, PbtHomPtSlots] using hm
  | cons x rest ih =>
    simp only [PbtHomPtArrayAt, PbtHomPtSlots, List.length_cons] at hm ⊢
    have h1 := pbtHomPtAt_to_slot_sep (fperm% hm : (PbtHomPtAt base x ⋆ _) m)
    have h2 := ih (base + 128#64) (fperm% h1 : (PbtHomPtArrayAt (base + 128#64) rest ⋆ _) m)
    exact fperm% h2

public theorem pbtHomPtSlots_append (base : BitVec 64) (a b : Nat) :
    PbtHomPtSlots base (a + b) =
      (PbtHomPtSlots base a ⋆ PbtHomPtSlots (base + BitVec.ofNat 64 (128 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, PbtHomPtSlots, Nat.mul_zero, BitVec.add_zero]; sep_perm!
  | succ k ih =>
    rw [Nat.succ_add]; simp only [PbtHomPtSlots]
    rw [ih (base + 128#64)]
    have hEq := bv64_add_mul_step base 128 k
    rw [show BitVec.ofNat 64 128 = 128#64 from rfl] at hEq; rw [hEq]; sep_perm!

public theorem pbtHomPtArrayAt_append (base : BitVec 64) (xs ys : List PbtHomPtModel) :
    PbtHomPtArrayAt base (xs ++ ys) =
      (PbtHomPtArrayAt base xs ⋆ PbtHomPtArrayAt (base + BitVec.ofNat 64 (128 * xs.length)) ys) :=
        by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, PbtHomPtArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; sep_perm!
  | cons x rest ih =>
    simp only [List.cons_append, PbtHomPtArrayAt, List.length_cons]
    rw [ih (base + 128#64)]
    have hEq := bv64_add_mul_step base 128 rest.length
    rw [show BitVec.ofNat 64 128 = 128#64 from rfl] at hEq; rw [hEq]; sep_perm!

public theorem pbtHomPtValidInArena_extends {s1 s2 : PbtArenaState} {p : PbtHomPtModel}
    (h1 : s1.Wf) (h2 : s2.Wf) (hE : s1.Extends s2) (hp : PbtHomPtValidInArena s1 p) :
    PbtHomPtValidInArena s2 p :=
  ⟨(pbtHomPtInArena_extends h1 h2 hE hp.1).1, hp.2⟩

public theorem pbtArenaAt_wf {p : BitVec 64} {st : PbtArenaState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (PbtArenaAt p st ⋆ R) m) : st.Wf := by
  obtain ⟨_, _, _, _, ⟨_, _, h1⟩, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, hL, _⟩ := sep_iff.mp h1
  exact hL.1


#assert_std3 bv64_mul_const_add
#assert_std3 pbtPolySlot_store_vcount0
#assert_std3 pbtHomPtArrayAt_to_slots
#assert_std3 pbtHomPtSlots_append
#assert_std3 pbtHomPtArrayAt_append
#assert_std3 pbtHomPtValidInArena_extends
#assert_std3 pbtArenaAt_wf


public theorem brep_pbt_copy_pt_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtCopyPtSpec xs m Q X → Func.wp Γ brep_pbt_copy_pt.body xs m Q X := by
  dsimp [brep_pbt_copy_pt]
  rintro ⟨dstPtr, srcPtr, ⟨⟩⟩ m Q X ⟨pt, R, hm0, hRoR, hQ⟩
  obtain ⟨mL, mR, hu, hdj, hOwn, hRm⟩ := sep_iff.mp hm0
  have hmEq : (PbtHomPtSlot dstPtr ⋆ Eq mR) m := sep_iff.mpr ⟨mL, mR, hu, hdj, hOwn, rfl⟩
  have hSR := hRoR mR hRm; unfold PbtHomPtSlot at hmEq
  obtain ⟨okX0, okX1, okX2, okX3, hmX⟩ := pbtNumSlot_store pt.x
    hSR.1.1 hSR.1.2.1 hSR.1.2.2.1 hSR.1.2.2.2.1 (fperm% hmEq : (PbtNumSlot dstPtr ⋆ _) m)
  obtain ⟨okY0, okY1, okY2, okY3, hmY⟩ := pbtNumSlot_store pt.y
    hSR.2.1.1 hSR.2.1.2.1 hSR.2.1.2.2.1 hSR.2.1.2.2.2.1
    (fperm% hmX : (PbtNumSlot (dstPtr + 32#64) ⋆ _) _)
  obtain ⟨okZ0, okZ1, okZ2, okZ3, hmZ⟩ := pbtNumSlot_store pt.z
    hSR.2.2.1.1 hSR.2.2.1.2.1 hSR.2.2.1.2.2.1 hSR.2.2.1.2.2.2.1
    (fperm% hmY : (PbtNumSlot (dstPtr + 64#64) ⋆ _) _)
  obtain ⟨okW0, okW1, okW2, okW3, hmW⟩ := pbtNumSlot_store pt.w
    hSR.2.2.2.1 hSR.2.2.2.2.1 hSR.2.2.2.2.2.1 hSR.2.2.2.2.2.2.1
    (fperm% hmZ : (PbtNumSlot (dstPtr + 96#64) ⋆ _) _)
  have hStepRo : ∀ {p : BitVec 64} {n : PbtNumModel} {P : Mem 64 → Prop} {mc : Mem 64},
      (PbtNumSlot p ⋆ P ⋆ Eq mR) mc →
      PbtHomPtRoAt srcPtr pt mc ∧
      PbtHomPtRoAt srcPtr pt (storeMem mc i64 p (BitVec.ofNat 64 n.off)) ∧
      PbtHomPtRoAt srcPtr pt
        (storeMem (storeMem mc i64 p (BitVec.ofNat 64 n.off)) i64 (p + 8#64)
          (BitVec.ofNat 64 n.len)) ∧
      PbtHomPtRoAt srcPtr pt
        (storeMem (storeMem (storeMem mc i64 p (BitVec.ofNat 64 n.off)) i64 (p + 8#64)
          (BitVec.ofNat 64 n.len)) i64 (p + 16#64) (BitVec.ofNat 64 n.neg)) := by
    intro p n P mc hmc
    obtain ⟨m1, m2, hu', hdj', ⟨ws, hws, harr⟩, h2⟩ :=
      sep_iff.mp (fperm% hmc : (PbtNumSlot p ⋆ (P ⋆ Eq mR)) mc)
    match ws, hws, harr with
    | [w0, w1, w2, w3], _, harr =>
      rw [array64_four_eq_pbt] at harr
      have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
          cell64 (p + 24#64) w3) ⋆ (P ⋆ Eq mR)) mc := sep_iff.mpr ⟨m1, m2, hu', hdj', harr, h2⟩
      obtain ⟨_, h1⟩ := store_cell64 (BitVec.ofNat 64 n.off) (fperm% h0 : (cell64 p w0 ⋆ _) mc)
      obtain ⟨_, h2'⟩ :=
        store_cell64 (BitVec.ofNat 64 n.len) (fperm% h1 : (cell64 (p + 8#64) w1 ⋆ _) _)
      obtain ⟨_, h3⟩ :=
        store_cell64 (BitVec.ofNat 64 n.neg) (fperm% h2' : (cell64 (p + 16#64) w2 ⋆ _) _)
      exact ⟨pbtHomPtRoAt_lift (fperm% h0 : (_ ⋆ Eq mR) _) hSR,
             pbtHomPtRoAt_lift (fperm% h1 : (_ ⋆ Eq mR) _) hSR,
             pbtHomPtRoAt_lift (fperm% h2' : (_ ⋆ Eq mR) _) hSR,
             pbtHomPtRoAt_lift (fperm% h3 : (_ ⋆ Eq mR) _) hSR⟩
  obtain ⟨rX0, rX1, rX2, rX3⟩ :=
    hStepRo (n := pt.x) (fperm% hmEq : (PbtNumSlot dstPtr ⋆ _ ⋆ Eq mR) m)
  obtain ⟨rY0, rY1, rY2, rY3⟩ :=
    hStepRo (n := pt.y) (fperm% hmX : (PbtNumSlot (dstPtr + 32#64) ⋆ _ ⋆ Eq mR) _)
  obtain ⟨rZ0, rZ1, rZ2, rZ3⟩ :=
    hStepRo (n := pt.z) (fperm% hmY : (PbtNumSlot (dstPtr + 64#64) ⋆ _ ⋆ Eq mR) _)
  obtain ⟨rW0, rW1, rW2, rW3⟩ :=
    hStepRo (n := pt.w) (fperm% hmZ : (PbtNumSlot (dstPtr + 96#64) ⋆ _ ⋆ Eq mR) _)
  unfold Func.wp brep_pbt_copy_pt_body
  apply wp_load64_pbt rX0.1.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt okX0; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt rX1.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt okX1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt rX2.1.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt okX2; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt rX3.1.2.2.2.2.2.2.2; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt okX3; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt rY0.2.1.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt okY0; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt rY1.2.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_add_pbt okY1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt rY2.2.1.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_add_pbt okY2; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt rY3.2.1.2.2.2.2.2.2.2; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_add_pbt okY3; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt rZ0.2.2.1.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt okZ0; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt rZ1.2.2.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_add_pbt okZ1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt rZ2.2.2.1.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_add_pbt okZ2; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt rZ3.2.2.1.2.2.2.2.2.2.2; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_add_pbt okZ3; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt rW0.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt okW0; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt rW1.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_add_pbt okW1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt rW2.2.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_add_pbt okW2; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt rW3.2.2.2.2.2.2.2.2.2.2; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_add_pbt okW3; sym => fsteps_nogrp; ftactic =>
  unfold PbtHomPtAt; exact fperm% (sep_eq_to_pred_pbt hRm (fperm% hmW : (_ ⋆ Eq mR) _))

#assert_std3 brep_pbt_copy_pt_wp


end LeanQbe.T.Examples.BRep.Proofs

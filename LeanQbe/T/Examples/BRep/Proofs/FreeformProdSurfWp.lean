/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.FreeformProd
public import LeanQbe.T.Examples.BRep.Spec.FreeformProd
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdMath
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdColWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 Surface Producer WP Proofs (`BRep/Proofs/FreeformProdSurfWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) WP proofs for top-level
exports `11`–`12` of `BRep/Src/FreeformProd.lean`:
11. `brep_ffp_extrude_bezier2d_wp`
12. `brep_ffp_loft_ruled_and_cubic_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.FreeformProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Shared Patch-Buffer, Slot-Coercion, & Call-Stepper Helpers -/

public theorem ffp_wp_call1_v {Γ : Env} {f : Sym} {rs : List Ty} {S : Spec [i64] [i64]}
    {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has f S)
    (hPre : S (a, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) f (Arg.var a, ()) k) m :=
  wp_call_of_spec (as := [i64]) (bs := [i64]) (Arg.var a, ()) k (hHas _ _ _ _ hPre)

public theorem ffp_wp_call4_vvvv {Γ : Env} {f : Sym} {rs : List Ty}
    {S : Spec [i64, i64, i64, i64] [i64]} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b c d : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has f S)
    (hPre : S (a, b, c, d, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) f
      (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) k) m :=
  wp_call_of_spec (as := [i64, i64, i64, i64]) (bs := [i64])
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) k (hHas _ _ _ _ hPre)

public theorem ffp_wp_call5_vvvvv {Γ : Env} {f : Sym} {rs : List Ty}
    {S : Spec [i64, i64, i64, i64, i64] [i64]} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b c d e : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has f S)
    (hPre : S (a, b, c, d, e, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) f
      (Arg.var a, Arg.var b, Arg.var c, Arg.var d, Arg.var e, ()) k) m :=
  wp_call_of_spec (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, Arg.var e, ()) k (hHas _ _ _ _ hPre)

public theorem ffp_wp_call5_viivi {Γ : Env} {f : Sym} {rs : List Ty}
    {S : Spec [i64, i64, i64, i64, i64] [i64]} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b c d e : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has f S)
    (hPre : S (a, b, c, d, e, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) f
      (Arg.var a, Arg.imm b, Arg.imm c, Arg.var d, Arg.imm e, ()) k) m :=
  wp_call_of_spec (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    (Arg.var a, Arg.imm b, Arg.imm c, Arg.var d, Arg.imm e, ()) k (hHas _ _ _ _ hPre)

public theorem ffp_wp_while_id {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (μ : Tup Val ts → Nat) (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ st ml, Inv st ml → J st ml) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : Tup Val ts) (ml : Mem 64), Inv st ml →
      (∀ st' ml', μ st' < μ st → Inv st' ml' → J st' ml') →
      wp Γ Q X (body (J, ()) st) ml) :
    wp Γ Q X (.group (sig := [ts]) (fun Js => Blocks.cons (body Js) Blocks.nil) entry) m :=
  wp_while_record_mem id μ Inv hentry hbody

public theorem ffp_wp_join_id {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (st : Tup Val ts) (ml : Mem 64), P st ml → wp Γ Q X (body st) ml)
    (hentry : ∀ J : Cont ts, (∀ st ml, P st ml → J st ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => Blocks.cons body Blocks.nil) entry) m :=
  wp_join_group P (fun _ st ml h => hbody st ml h) hentry

public theorem ffp_wp_udiv_vi {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} (hb : b ≠ 0#64) {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ ⟨OpCode.udiv 64,
                          (Arg.var a, Arg.imm b, ())⟩ k) m := by
  sym =>
    fsteps_nogrp
    ftactic => exact hk

public theorem ffp_wp_urem_vi {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} (hb : b ≠ 0#64) {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a % b, ())) m) :
    wp Γ Q X (Expr.let_ ⟨OpCode.urem 64,
                          (Arg.var a, Arg.imm b, ())⟩ k) m := by
  sym =>
    fsteps_nogrp
    ftactic => exact hk

public theorem ffp_wp_sext32_imm {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.signExtend 64, ())) m) :
    wp Γ Q X (Expr.let_ ⟨OpCode.sext 32 64,
                          (Arg.imm a, ())⟩ k) m := hk

public theorem ffp_wp_or_vi {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a ||| b, ())) m) :
    wp Γ Q X (Expr.let_ ⟨OpCode.or i64,
                          (Arg.var a, Arg.imm b, ())⟩ k) m := hk

public theorem ffp_extrudeInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p wpPtr segsPtr : BitVec 64} {nSegs : Nat} {h : Int}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpExtrudeInRoAt p wpPtr segsPtr nSegs h mR) :
    FfpExtrudeInRoAt p wpPtr segsPtr nSegs h m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, l0, l1, l2, l3⟩
  exact ⟨h0, h1, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3⟩

public theorem ffp_frameRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {f : FfpFrame}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpFrameRoAt p f mR) : FfpFrameRoAt p f m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hI, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
  exact ⟨hI, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13⟩

public theorem ffp_bezier2DSegRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {ss : List FfpBezier2DSeg}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpBezier2DSegRoArrayAt p ss mR) :
    FfpBezier2DSegRoArrayAt p ss m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hlen, hAt⟩
  refine ⟨hlen, fun i hi => ?_⟩
  rcases hAt i hi with ⟨hI, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
  exact ⟨hI, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13⟩

public theorem ffp_patchBufAt_unpack {p dstPtr : BitVec 64} {cap cnt pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FfpPatchBufAt p dstPtr cap cnt pad ⋆ R) m) :
    cap < 2 ^ 64 ∧ cnt < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    loadVal m i64 p = some dstPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cap) := by
  obtain ⟨mB, mR, hu, hdj, ⟨hcap, hcnt, hpad, harr⟩, hR⟩ := sep_iff.mp hm
  rw [ffp_array64_four_eq] at harr
  have hm' : ((cell64 p dstPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cnt) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 pad)) ⋆
      Eq mR) m := sep_iff.mpr ⟨mB, mR, hu, hdj, harr, rfl⟩
  exact ⟨hcap, hcnt, hpad, loadVal_cell64 (fperm% hm'), loadVal_cell64 (fperm% hm')⟩

public theorem ffp_patchBufAt_store_count {p dstPtr : BitVec 64} {cap cnt cnt1 pad : Nat}
    (hcnt1 : cnt1 < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FfpPatchBufAt p dstPtr cap cnt pad ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    (FfpPatchBufAt p dstPtr cap cnt1 pad ⋆ R)
      (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 cnt1)) := by
  obtain ⟨mB, mR, hu, hdj, ⟨hcap, hcnt, hpad, harr⟩, hR⟩ := sep_iff.mp hm
  rw [ffp_array64_four_eq] at harr
  have hm' : (cell64 (p + 16#64) (BitVec.ofNat 64 cnt) ⋆
      (cell64 p dstPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 pad) ⋆ Eq mR)) m := by
    have h1 := sep_iff.mpr ⟨mB, mR, hu, hdj, harr, rfl⟩; fperm h1
  obtain ⟨hok, hm1⟩ := store_cell64 (BitVec.ofNat 64 cnt1) hm'
  refine ⟨hok, ?_⟩
  obtain ⟨mB', mR', hu', hdj', hCells, hR'⟩ := sep_iff.mp (by
    fperm hm1 : ((cell64 p dstPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cnt1) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 pad)) ⋆
      Eq mR) _)
  subst hR'
  exact sep_iff.mpr ⟨mB', mR, hu', hdj', ⟨hcap, hcnt1, hpad,
    by rw [ffp_array64_four_eq]; exact hCells⟩, hR⟩

private theorem ffp_array64_to_word64Slots {p : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    (h : array64 p ws m) : FfpWord64Slots p ws.length m := by
  induction ws generalizing p m with
  | nil => exact h
  | cons w rest ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨w, h1⟩, ih h2⟩

private theorem ffp_ratPt3ArrayAt_to_slots {p : BitVec 64} {qs : List FfpRatPt3} {m : Mem 64}
    (h : FfpRatPt3ArrayAt p qs m) : FfpRatPt3Slots p qs.length m := by
  induction qs generalizing p m with
  | nil => exact h
  | cons q rest ih =>
    obtain ⟨m1, m2, hu, hdj, ⟨_, harr⟩, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨_, rfl, harr⟩, ih h2⟩

public theorem ffp_patchAt_to_slot {p : BitVec 64} {pt : FfpPatch} {m : Mem 64}
    (h : FfpPatchAt p pt m) : FfpPatchSlot p m := by
  rcases h with ⟨hCtrlLen, hSub⟩
  obtain ⟨mH, m1, hu1, hdj1, hHdr, hm1⟩ := sep_iff.mp
    (by fperm hSub : (FfpPatchHdrAt p pt.degU pt.degV pt.patchId pt.nKnotsU pt.nKnotsV
      pt.seamFlags pt.pad0 pt.pad1 ⋆ _) m)
  obtain ⟨mB, m2, hu2, hdj2, hBox, hm2⟩ := sep_iff.mp
    (by fperm hm1 : (FfpBox3At (p + 64#64) pt.aabb ⋆ _) m1)
  obtain ⟨mKu, m3, hu3, hdj3, hKu, hm3⟩ := sep_iff.mp
    (by fperm hm2 : (FfpKnotsAt (p + 128#64) pt.knotsU ⋆ _) m2)
  obtain ⟨mKv, mC, hu4, hdj4, hKv, hCtrl⟩ := sep_iff.mp
    (by fperm hm3 : (FfpKnotsAt (p + 192#64) pt.knotsV ⋆ FfpRatPt3ArrayAt (p + 256#64) pt.ctrl) m3)
  have hS1 : FfpWord64Slots p 8 mH := ffp_array64_to_word64Slots hHdr.2.2.2.2.2.2.2.2
  have hS2 : FfpBox3Slot (p + 64#64) mB := ⟨_, rfl, hBox.2⟩
  have hS3 : FfpWord64Slots (p + 128#64) 8 mKu := by
    have := ffp_array64_to_word64Slots hKu.2.2; simpa [hKu.1] using this
  have hS4 : FfpWord64Slots (p + 192#64) 8 mKv := by
    have := ffp_array64_to_word64Slots hKv.2.2; simpa [hKv.1] using this
  have hS5 : FfpRatPt3Slots (p + 256#64) 16 mC := by
    have := ffp_ratPt3ArrayAt_to_slots hCtrl; rwa [hCtrlLen] at this
  have h34 : (FfpWord64Slots (p + 192#64) 8 ⋆ FfpRatPt3Slots (p + 256#64) 16) m3 :=
    sep_iff.mpr ⟨mKv, mC, hu4, hdj4, hS4, hS5⟩
  have h23 : (FfpWord64Slots (p + 128#64) 8 ⋆
      (FfpWord64Slots (p + 192#64) 8 ⋆ FfpRatPt3Slots (p + 256#64) 16)) m2 :=
    sep_iff.mpr ⟨mKu, m3, hu3, hdj3, hS3, h34⟩
  have h12 : (FfpBox3Slot (p + 64#64) ⋆
      (FfpWord64Slots (p + 128#64) 8 ⋆
       (FfpWord64Slots (p + 192#64) 8 ⋆ FfpRatPt3Slots (p + 256#64) 16))) m1 :=
    sep_iff.mpr ⟨mB, m2, hu2, hdj2, hS2, h23⟩
  have h01 := sep_iff.mpr ⟨mH, m1, hu1, hdj1, hS1, h12⟩
  unfold FfpPatchSlot; fperm h01

public theorem ffp_patchArrayAt_to_slots {p : BitVec 64} {ps : List FfpPatch} {m : Mem 64}
    (h : FfpPatchArrayAt p ps m) : FfpPatchSlots p ps.length m := by
  induction ps generalizing p m with
  | nil => exact h
  | cons pt rest ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ffp_patchAt_to_slot h1, ih h2⟩

private theorem ffp_surf_getD_eq {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

public theorem ffp_patchSlots_append {p : BitVec 64} {a b : Nat} {m : Mem 64}
    (h : (FfpPatchSlots p a ⋆ FfpPatchSlots (p + BitVec.ofNat 64 (768 * a)) b) m) :
    FfpPatchSlots p (a + b) m := by
  induction a generalizing p m with
  | zero =>
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add, FfpPatchSlots, emp_sep] at h ⊢
    exact h
  | succ a' ih =>
    simp only [FfpPatchSlots] at h
    have hShift : p + BitVec.ofNat 64 (768 * (a' + 1)) =
        p + 768#64 + BitVec.ofNat 64 (768 * a') := by
      rw [BitVec.add_assoc p 768#64, show (768#64 : BitVec 64) = BitVec.ofNat 64 768 from rfl,
        ← BitVec.ofNat_add, show 768 + 768 * a' = 768 * (a' + 1) by omega]
    rw [hShift] at h
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp
      (by fperm h : (FfpPatchSlot p ⋆ (FfpPatchSlots (p + 768#64) a' ⋆
        FfpPatchSlots (p + 768#64 + BitVec.ofNat 64 (768 * a')) b)) m)
    rw [Nat.succ_add]
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, h1, ih h2⟩

public theorem ffp_patchArrayAt_snoc {p : BitVec 64} {ps : List FfpPatch} {pt : FfpPatch}
    {m : Mem 64}
    (h : (FfpPatchArrayAt p ps ⋆ FfpPatchAt (p + BitVec.ofNat 64 (768 * ps.length)) pt) m) :
    FfpPatchArrayAt p (ps ++ [pt]) m := by
  induction ps generalizing p m with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append,
      FfpPatchArrayAt, emp_sep, sep_emp] at h ⊢
    exact h
  | cons q rest ih =>
    simp only [List.cons_append, List.length_cons, FfpPatchArrayAt] at h ⊢
    have hShift : p + BitVec.ofNat 64 (768 * (rest.length + 1)) =
        p + 768#64 + BitVec.ofNat 64 (768 * rest.length) := by
      rw [BitVec.add_assoc p 768#64, show (768#64 : BitVec 64) = BitVec.ofNat 64 768 from rfl,
        ← BitVec.ofNat_add, show 768 + 768 * rest.length = 768 * (rest.length + 1) by omega]
    rw [hShift] at h
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp
      (by fperm h : (FfpPatchAt p q ⋆ (FfpPatchArrayAt (p + 768#64) rest ⋆
        FfpPatchAt (p + 768#64 + BitVec.ofNat 64 (768 * rest.length)) pt)) m)
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, h1, ih h2⟩

public theorem ffp_patchArrayAt_merge_slots {p : BitVec 64} {ps : List FfpPatch} {cap : Nat}
    (hle : ps.length ≤ cap) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (FfpPatchArrayAt p ps ⋆
      FfpPatchSlots (p + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) m) :
    (FfpPatchSlots p cap ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp
    (by fperm h : ((FfpPatchArrayAt p ps ⋆
      FfpPatchSlots (p + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length)) ⋆ R) m)
  obtain ⟨m1, m2, hu1, hdj1, h1, h2⟩ := sep_iff.mp hA
  have hS : FfpPatchSlots p (ps.length + (cap - ps.length)) mA :=
    ffp_patchSlots_append (sep_iff.mpr ⟨m1, m2, hu1, hdj1, ffp_patchArrayAt_to_slots h1, h2⟩)
  rw [Nat.add_sub_of_le hle] at hS
  exact sep_iff.mpr ⟨mA, mR, hu, hdj, hS, hR⟩

public theorem ffp_patchSlots_peel {p : BitVec 64} {n : Nat} (hn : 0 < n) :
    FfpPatchSlots p n =
      (FfpPatchSlot p ⋆ FfpPatchSlots (p + 768#64) (n - 1)) := by
  cases n with
  | zero => omega
  | succ k => rfl

public theorem ffp_patch_ptr_step (dstPtr : BitVec 64) (k : Nat) :
    dstPtr + BitVec.ofNat 64 (768 * k) + 768#64 = dstPtr + BitVec.ofNat 64 (768 * (k + 1)) := by
  rw [BitVec.add_assoc dstPtr, show (768#64 : BitVec 64) = BitVec.ofNat 64 768 from rfl,
    ← BitVec.ofNat_add, show 768 * k + 768 = 768 * (k + 1) by omega]

public theorem ffp_patch_ptr_mul (dstPtr : BitVec 64) {k : Nat} (hk : k < 2 ^ 30) :
    dstPtr + BitVec.ofNat 64 k * 768 = dstPtr + BitVec.ofNat 64 (768 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have h768 : (768 : BitVec 64).toNat = 768 := rfl
  rw [BitVec.toNat_mul, h768, ffp_bv64_ofNat_toNat (by omega),
    Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega

/-! ## 2. Export 11: `brep_ffp_extrude_bezier2d_wp` -/

private theorem ffp_extrude_map_inI64 {wp : FfpFrame} {h bu bv bw : Int}
    (hWp : FfpFrameOk wp) (hH : ffpInBound h ffpHeightBound)
    (hbw : 1 ≤ bw ∧ bw ≤ 3 * ffpProfWeightMax)
    (hbu : -(3 * ffpProfCoordBound) ≤ bu ∧ bu ≤ 3 * ffpProfCoordBound)
    (hbv : -(3 * ffpProfCoordBound) ≤ bv ∧ bv ≤ 3 * ffpProfCoordBound) (top : Bool) :
    FfpRatPt3InI64 (ffpExtrudeMapPt wp h bu bv bw top) := by
  rcases hWp with ⟨⟨hs1, hs2⟩, ⟨hox1, hox2⟩, ⟨hoy1, hoy2⟩, ⟨hoz1, hoz2⟩,
    ⟨hux1, hux2⟩, ⟨huy1, huy2⟩, ⟨huz1, huz2⟩, ⟨hvx1, hvx2⟩, ⟨hvy1, hvy2⟩, ⟨hvz1, hvz2⟩,
    ⟨hwx1, hwx2⟩, ⟨hwy1, hwy2⟩, ⟨hwz1, hwz2⟩, _⟩
  unfold ffpInBound ffpOriginBound ffpAxisBound ffpHeightBound
    ffpProfWeightMax ffpProfCoordBound at *
  have hMulB : ∀ (a b A B : Int), -A ≤ a → a ≤ A → -B ≤ b → b ≤ B → 0 ≤ A → 0 ≤ B →
      -(A * B) ≤ a * b ∧ a * b ≤ A * B := fun a b A B ha1 ha2 hb1 hb2 hA hB => by
    by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
    · have := Int.mul_le_mul ha2 hb2 hb0 hA; have := Int.mul_nonneg ha0 hb0
      have := Int.mul_nonneg hA hB; omega
    · have hnb : 0 ≤ -b := by omega
      have := Int.mul_le_mul ha2 (show -b ≤ B by omega) hnb hA
      have := Int.mul_nonneg ha0 hnb; have := Int.mul_nonneg hA hB; rw [Int.mul_neg] at *; omega
    · have hna : 0 ≤ -a := by omega
      have := Int.mul_le_mul (show -a ≤ A by omega) hb2 hb0 hA
      have := Int.mul_nonneg hna hb0; have := Int.mul_nonneg hA hB; rw [Int.neg_mul] at *; omega
    have hna : 0 ≤ -a := by omega
    have hnb : 0 ≤ -b := by omega
    have := Int.mul_le_mul (show -a ≤ A by omega) (show -b ≤ B by omega) hnb hA
    have := Int.mul_nonneg hna hnb; have := Int.mul_nonneg hA hB; rw [Int.neg_mul_neg] at *; omega
  have hqw1 : 1 ≤ wp.s * bw := Int.mul_pos (by omega) (by omega)
  have hqw2 : wp.s * bw ≤ 256 * 192 := Int.mul_le_mul hs2 hbw.2 (by omega) (by decide)
  have hox := hMulB (wp.s * bw) wp.ox (256 *
    192) 1024 (by omega) hqw2 hox1 hox2 (by decide) (by decide)
  have hoy := hMulB (wp.s * bw) wp.oy (256 *
    192) 1024 (by omega) hqw2 hoy1 hoy2 (by decide) (by decide)
  have hoz := hMulB (wp.s * bw) wp.oz (256 *
    192) 1024 (by omega) hqw2 hoz1 hoz2 (by decide) (by decide)
  have hux := hMulB bu wp.ux 49152 256 hbu.1 hbu.2 hux1 hux2 (by decide) (by decide)
  have huy := hMulB bu wp.uy 49152 256 hbu.1 hbu.2 huy1 huy2 (by decide) (by decide)
  have huz := hMulB bu wp.uz 49152 256 hbu.1 hbu.2 huz1 huz2 (by decide) (by decide)
  have hvx := hMulB bv wp.vx 49152 256 hbv.1 hbv.2 hvx1 hvx2 (by decide) (by decide)
  have hvy := hMulB bv wp.vy 49152 256 hbv.1 hbv.2 hvy1 hvy2 (by decide) (by decide)
  have hvz := hMulB bv wp.vz 49152 256 hbv.1 hbv.2 hvz1 hvz2 (by decide) (by decide)
  have hbwh := hMulB bw h 192 1024 (by omega) hbw.2 hH.1 hH.2 (by decide) (by decide)
  have hwx := hMulB (bw * h) wp.wx (192 * 1024) 256 hbwh.1 hbwh.2 hwx1 hwx2 (by decide) (by decide)
  have hwy := hMulB (bw * h) wp.wy (192 * 1024) 256 hbwh.1 hbwh.2 hwy1 hwy2 (by decide) (by decide)
  have hwz := hMulB (bw * h) wp.wz (192 * 1024) 256 hbwh.1 hbwh.2 hwz1 hwz2 (by decide) (by decide)
  unfold ffpExtrudeMapPt FfpRatPt3InI64 ffpInI64
  cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem ffp_extrude_set8_eq (wp : FfpFrame) (h : Int) (seg : FfpBezier2DSeg) :
    let t0 := ffpExtrudeSeg2DAt seg 0
    let t1 := ffpExtrudeSeg2DAt seg 1
    let t2 := ffpExtrudeSeg2DAt seg 2
    let t3 := ffpExtrudeSeg2DAt seg 3
    let z : FfpRatPt3 := { wx := 0, wy := 0, wz := 0, w := 0 }
    let c0 := List.replicate 16 z
    (((((((c0.set 0 (ffpExtrudeMapPt wp h t0.1 t0.2.1 t0.2.2 false)).set 1
      (ffpExtrudeMapPt wp h t0.1 t0.2.1 t0.2.2 true)).set 4
      (ffpExtrudeMapPt wp h t1.1 t1.2.1 t1.2.2 false)).set 5
      (ffpExtrudeMapPt wp h t1.1 t1.2.1 t1.2.2 true)).set 8
      (ffpExtrudeMapPt wp h t2.1 t2.2.1 t2.2.2 false)).set 9
      (ffpExtrudeMapPt wp h t2.1 t2.2.1 t2.2.2 true)).set 12
      (ffpExtrudeMapPt wp h t3.1 t3.2.1 t3.2.2 false)).set 13
      (ffpExtrudeMapPt wp h t3.1 t3.2.1 t3.2.2 true) =
    (List.range 16).map fun c =>
      let i := c / 4; let j := c % 4
      if j ≤ 1 then
        let (bu, bv, bw) := ffpExtrudeSeg2DAt seg i
        ffpExtrudeMapPt wp h bu bv bw (j = 1)
      else z := by
  dsimp only
  apply List.ext_getElem (by simp)
  intro idx hi1 hi2
  have h16 : idx < 16 := by simpa using hi2
  rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨
      idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- 11. [EXPORT 1] WP proof for `brep_ffp_extrude_bezier2d`. -/
private theorem ffp_extrude_chkW {w : Int} (hwI : ffpInI64 w) :
    (((BitVec.ofInt 64 w - 1#64).toNat ≥ (64 : BitVec 64).toNat) →
      ¬ ffpInPosBound w ffpProfWeightMax) ∧
    (¬ ((64 : BitVec 64).toNat ≤ (BitVec.ofInt 64 w - 1#64).toNat) →
      ffpInPosBound w ffpProfWeightMax) := by
  have h64 : (64 : BitVec 64).toNat = 64 := rfl
  refine ⟨fun hge hOk => ?_, fun hlt => ?_⟩
  · have hOk' : ffpInPosBound w ((64 : Nat) : Int) := hOk
    have := (ffp_bv64_pos_bound_iff hwI (by decide) (by decide)).mpr hOk'
    rw [h64] at hge; omega
  rw [h64] at hlt
  exact (ffp_bv64_pos_bound_iff (B := 64) hwI (by decide) (by decide)).mp (by omega)

private theorem ffp_extrude_chkC {c : Int} (hcI : ffpInI64 c) :
    (((BitVec.ofInt 64 c + 16384).toNat > (32768 : BitVec 64).toNat) →
      ¬ ffpInBound c ffpProfCoordBound) ∧
    (¬ ((32768 : BitVec 64).toNat < (BitVec.ofInt 64 c + 16384).toNat) →
      ffpInBound c ffpProfCoordBound) := by
  have hS : (32768 : BitVec 64) = BitVec.ofNat 64 (2 * 16384) := rfl
  have hB : (16384 : BitVec 64) = BitVec.ofNat 64 16384 := rfl
  exact ⟨fun hgt => by rw [BitVec.toNat_add, hB, hS] at hgt
                       exact ffp_bv64_range_fail hcI (by decide) rfl hgt,
         fun hle => by rw [BitVec.toNat_add, hB, hS] at hle
                       exact ffp_bv64_range_ok hcI (by decide) rfl hle⟩

private theorem ffp_extrude_seg2d_bounds {sg : FfpBezier2DSeg} (hsgV : FfpBezier2DSegValid sg)
    (j : Nat) (hj : j ≤ 3) :
    let t := ffpExtrudeSeg2DAt sg j
    (1 ≤ t.2.2 ∧ t.2.2 ≤ 3 * ffpProfWeightMax) ∧
    (-(3 * ffpProfCoordBound) ≤ t.1 ∧ t.1 ≤ 3 * ffpProfCoordBound) ∧
    (-(3 * ffpProfCoordBound) ≤ t.2.1 ∧ t.2.1 ≤ 3 * ffpProfCoordBound) := by
  rcases hsgV with ⟨_, hw0, hw1, hw2, hw3, hu0, hv0, hu1, hv1, hu2, hv2, hu3, hv3⟩
  unfold ffpInPosBound ffpInBound ffpProfWeightMax ffpProfCoordBound at *
  unfold ffpExtrudeSeg2DAt
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte]
  · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · split <;> dsimp only <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega,
      by omega⟩⟩
  · split <;> dsimp only <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega,
      by omega⟩⟩
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem ffp_extrude_map_bv (wpF : FfpFrame) (h bu bv bw : Int) :
    BitVec.ofInt 64 wpF.s * BitVec.ofInt 64 bw =
      BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw false).w ∧
    BitVec.ofInt 64 wpF.s * BitVec.ofInt 64 bw * BitVec.ofInt 64 wpF.ox +
      BitVec.ofInt 64 bu * BitVec.ofInt 64 wpF.ux +
      BitVec.ofInt 64 bv * BitVec.ofInt 64 wpF.vx =
      BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw false).wx ∧
    BitVec.ofInt 64 wpF.s * BitVec.ofInt 64 bw * BitVec.ofInt 64 wpF.oy +
      BitVec.ofInt 64 bu * BitVec.ofInt 64 wpF.uy +
      BitVec.ofInt 64 bv * BitVec.ofInt 64 wpF.vy =
      BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw false).wy ∧
    BitVec.ofInt 64 wpF.s * BitVec.ofInt 64 bw * BitVec.ofInt 64 wpF.oz +
      BitVec.ofInt 64 bu * BitVec.ofInt 64 wpF.uz +
      BitVec.ofInt 64 bv * BitVec.ofInt 64 wpF.vz =
      BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw false).wz ∧
    BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw false).wx +
      BitVec.ofInt 64 bw * BitVec.ofInt 64 h * BitVec.ofInt 64 wpF.wx =
      BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw true).wx ∧
    BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw false).wy +
      BitVec.ofInt 64 bw * BitVec.ofInt 64 h * BitVec.ofInt 64 wpF.wy =
      BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw true).wy ∧
    BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw false).wz +
      BitVec.ofInt 64 bw * BitVec.ofInt 64 h * BitVec.ofInt 64 wpF.wz =
      BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw true).wz := by
  dsimp only [ffpExtrudeMapPt]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨ffp_bv64_ofInt_mul _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]

private theorem ffp_extrude_t03_bv (sg : FfpBezier2DSeg) :
    (3 : BitVec 64) * BitVec.ofInt 64 sg.wu0 = BitVec.ofInt 64 (ffpExtrudeSeg2DAt sg 0).1 ∧
    (3 : BitVec 64) * BitVec.ofInt 64 sg.wv0 = BitVec.ofInt 64 (ffpExtrudeSeg2DAt sg 0).2.1 ∧
    (3 : BitVec 64) * BitVec.ofInt 64 sg.w0 = BitVec.ofInt 64 (ffpExtrudeSeg2DAt sg 0).2.2 ∧
    (3 : BitVec 64) * BitVec.ofInt 64 sg.wu3 = BitVec.ofInt 64 (ffpExtrudeSeg2DAt sg 3).1 ∧
    (3 : BitVec 64) * BitVec.ofInt 64 sg.wv3 = BitVec.ofInt 64 (ffpExtrudeSeg2DAt sg 3).2.1 ∧
    (3 : BitVec 64) * BitVec.ofInt 64 sg.w3 = BitVec.ofInt 64 (ffpExtrudeSeg2DAt sg 3).2.2 := by
  have h3I : (3 : BitVec 64) = BitVec.ofInt 64 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [ffpExtrudeSeg2DAt]; simp only [Nat.reduceEqDiff, ↓reduceIte]
     rw [h3I, ffp_bv64_ofInt_mul])

private theorem ffp_extrude_snoc_step {dstPtr outPtr : BitVec 64} {cap cnt0 pad0 : Nat}
    {wpF : FfpFrame} {h : Int} {segs : List FfpBezier2DSeg} {i : Nat} {pt : FfpPatch}
    {R : Mem 64 → Prop} {m : Mem 64} (_hiCap : i < cap)
    (hEq : pt = ffpExtrudeSegPatch wpF h (segs.getD i default) i)
    (hm : (FfpPatchAt (dstPtr + BitVec.ofNat 64 (768 * i)) pt ⋆
        (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
         FfpPatchArrayAt dstPtr ((List.range i).map fun j =>
           ffpExtrudeSegPatch wpF h (segs.getD j default) j) ⋆
         FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (i + 1))) (cap - i - 1) ⋆ R)) m) :
    (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
     FfpPatchArrayAt dstPtr ((List.range (i + 1)).map fun j =>
       ffpExtrudeSegPatch wpF h (segs.getD j default) j) ⋆
     FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (i + 1))) (cap - (i + 1)) ⋆ R) m := by
  rw [hEq, show cap - i - 1 = cap - (i + 1) by omega] at hm
  rw [List.range_succ, List.map_append, List.map_singleton]
  have hLenMap : ((List.range i).map fun j =>
      ffpExtrudeSegPatch wpF h (segs.getD j default) j).length = i := by simp
  obtain ⟨mArr, mRem, huA, hdjA, hArr, hRem⟩ := sep_iff.mp (by
    fperm hm : ((FfpPatchArrayAt dstPtr _ ⋆
      FfpPatchAt (dstPtr + BitVec.ofNat 64 (768 * i)) _) ⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
       FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (i + 1))) (cap - (i + 1)) ⋆ R)) m)
  have hArr' : (FfpPatchArrayAt dstPtr
      ((List.range i).map fun j => ffpExtrudeSegPatch wpF h (segs.getD j default) j) ⋆
    FfpPatchAt (dstPtr + BitVec.ofNat 64 (768 *
      ((List.range i).map fun j => ffpExtrudeSegPatch wpF h (segs.getD j default) j).length))
      (ffpExtrudeSegPatch wpF h (segs.getD i default) i)) mArr := by rwa [hLenMap]
  have hComb := sep_iff.mpr ⟨mArr, mRem, huA, hdjA, ffp_patchArrayAt_snoc hArr', hRem⟩
  fperm hComb

private theorem ffp_extrude_chkH {h : Int} (hhI : ffpInI64 h) :
    (((BitVec.ofInt 64 h + 1024).toNat > (2048 : BitVec 64).toNat) →
      ¬ ffpInBound h ffpHeightBound) ∧
    (¬ ((2048 : BitVec 64).toNat < (BitVec.ofInt 64 h + 1024).toNat) →
      ffpInBound h ffpHeightBound) := by
  have hS : (2048 : BitVec 64) = BitVec.ofNat 64 (2 * 1024) := rfl
  have hB : (1024 : BitVec 64) = BitVec.ofNat 64 1024 := rfl
  exact ⟨fun hgt => by rw [BitVec.toNat_add, hB, hS] at hgt
                       exact ffp_bv64_range_fail hhI (by decide) rfl hgt,
         fun hle => by rw [BitVec.toNat_add, hB, hS] at hle
                       exact ffp_bv64_range_ok hhI (by decide) rfl hle⟩

private theorem ffp_extrude_nxt_bv {v n : Nat} (hn64 : n < 2 ^ 64) (hvLt : v < n) :
    let nxt := if v + 1 < n then v + 1 else 0
    (BitVec.ofNat 64 v + 1 = BitVec.ofNat 64 n → (0 : BitVec 64) = BitVec.ofNat 64 nxt) ∧
    (BitVec.ofNat 64 v + 1 ≠ BitVec.ofNat 64 n →
      BitVec.ofNat 64 v + 1 = BitVec.ofNat 64 nxt) := by
  intro nxt
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  refine ⟨fun hEq => ?_, fun hNe => ?_⟩
  · have hEq' : v + 1 = n := by
      have := congrArg BitVec.toNat hEq
      rwa [BitVec.toNat_add, h1N, ffp_bv64_ofNat_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat hn64] at this
    dsimp only [nxt]; rw [ite_eq_right (by omega)]; rfl
  have hLt' : v + 1 < n := by
    have hne : v + 1 ≠ n := fun heq => hNe (by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, h1N, ffp_bv64_ofNat_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat hn64]; exact heq)
    omega
  dsimp only [nxt]; rw [ite_eq_left hLt']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h1N, ffp_bv64_ofNat_toNat (by omega),
    Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]

local macro "ffp_ext_chk_w" hOff:term "," hSvAddr:term "," hFail6:term ","
    off:term "," lw:term "," hI:term "," hP:term "," ok:ident : tactic =>
  `(tactic| (
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at ($hOff _ _ $off $hSvAddr) $lw; apply ffp_wp_sub_vi; apply ffp_wp_jnz_uge
    · intro hBad; exact $hFail6 (fun ⟨hv, _⟩ => (ffp_extrude_chkW $hI).1 hBad ($hP hv))
    intro hOk'; have $ok := (ffp_extrude_chkW $hI).2 hOk'))

local macro "ffp_ext_chk_c" hOff:term "," hSvAddr:term "," hFail6:term ","
    off:term "," lc:term "," hI:term "," hP:term "," ok:ident : tactic =>
  `(tactic| (
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at ($hOff _ _ $off $hSvAddr) $lc; apply ffp_wp_add_vi; apply ffp_wp_jnz_ugt
    · intro hBad; exact $hFail6 (fun ⟨hv, _⟩ => (ffp_extrude_chkC $hI).1 hBad ($hP hv))
    intro hOk'; have $ok := (ffp_extrude_chkC $hI).2 hOk'))

private theorem ffp_wp_ext_col_pair {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m0 : Mem 64} {dstPtr iBv : BitVec 64} {wpF : FfpFrame} {h : Int}
    {ctrl0 : List FfpRatPt3} {Rest : Mem 64 → Prop} {bu bv bw : Int}
    {k0 k1 : Nat} {k0_32 k1_32 : BitVec 32} {body : Expr Val Cont rs}
    (hk0 : k0 < ctrl0.length)
    (hk1 : k1 < (ctrl0.set k0 (ffpExtrudeMapPt wpF h bu bv bw false)).length)
    (hK0 : k0_32.signExtend 64 * 32 = BitVec.ofNat 64 (32 * k0))
    (hK1 : k1_32.signExtend 64 * 32 = BitVec.ofNat 64 (32 * k1))
    (hI0 : FfpRatPt3InI64 (ffpExtrudeMapPt wpF h bu bv bw false))
    (hI1 : FfpRatPt3InI64 (ffpExtrudeMapPt wpF h bu bv bw true))
    (hMem : (FfpRatPt3ArrayAt (dstPtr + iBv * 768 + 256#64) ctrl0 ⋆ Rest) m0)
    (hCont : ∀ m2,
      (FfpRatPt3ArrayAt (dstPtr + iBv * 768 + 256#64)
        ((ctrl0.set k0 (ffpExtrudeMapPt wpF h bu bv bw false)).set k1
          (ffpExtrudeMapPt wpF h bu bv bw true)) ⋆ Rest) m2 →
      wp Γ Q X body m2) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.mul i64,
          (Arg.var (BitVec.ofInt 64 wpF.s), Arg.var (BitVec.ofInt 64 bw), ())⟩ fun qw =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var qw.1, Arg.var (BitVec.ofInt 64 wpF.ox), ())⟩ fun t1 =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var (BitVec.ofInt 64 bu), Arg.var (BitVec.ofInt 64 wpF.ux), ())⟩ fun t2 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var t1.1, Arg.var t2.1, ())⟩ fun t3 =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var (BitVec.ofInt 64 bv), Arg.var (BitVec.ofInt 64 wpF.vx), ())⟩ fun t4 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var t3.1, Arg.var t4.1, ())⟩ fun qx =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var qw.1, Arg.var (BitVec.ofInt 64 wpF.oy), ())⟩ fun t5 =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var (BitVec.ofInt 64 bu), Arg.var (BitVec.ofInt 64 wpF.uy), ())⟩ fun t6 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var t5.1, Arg.var t6.1, ())⟩ fun t7 =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var (BitVec.ofInt 64 bv), Arg.var (BitVec.ofInt 64 wpF.vy), ())⟩ fun t8 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var t7.1, Arg.var t8.1, ())⟩ fun qy =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var qw.1, Arg.var (BitVec.ofInt 64 wpF.oz), ())⟩ fun t9 =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var (BitVec.ofInt 64 bu), Arg.var (BitVec.ofInt 64 wpF.uz), ())⟩ fun t10 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var t9.1, Arg.var t10.1, ())⟩ fun t11 =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var (BitVec.ofInt 64 bv), Arg.var (BitVec.ofInt 64 wpF.vz), ())⟩ fun t12 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var t11.1, Arg.var t12.1, ())⟩ fun qz =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var iBv, Arg.imm 768, ())⟩ fun a0 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var dstPtr, Arg.var a0.1, ())⟩ fun a1 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var a1.1, Arg.imm 256, ())⟩ fun a2 =>
       Expr.let_ ⟨OpCode.sext 32 64,
          (Arg.imm k0_32, ())⟩ fun a3 =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var a3.1, Arg.imm 32, ())⟩ fun a4 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var a2.1, Arg.var a4.1, ())⟩ fun a5 =>
       Expr.store (t := i64) (Arg.var qx.1) (Arg.var a5.1)
       (Expr.let_ ⟨OpCode.mul i64,
          (Arg.var iBv, Arg.imm 768, ())⟩ fun b0 =>
        Expr.let_ ⟨OpCode.add i64,
          (Arg.var dstPtr, Arg.var b0.1, ())⟩ fun b1 =>
        Expr.let_ ⟨OpCode.add i64,
          (Arg.var b1.1, Arg.imm 256, ())⟩ fun b2 =>
        Expr.let_ ⟨OpCode.sext 32 64,
          (Arg.imm k0_32, ())⟩ fun b3 =>
        Expr.let_ ⟨OpCode.mul i64,
          (Arg.var b3.1, Arg.imm 32, ())⟩ fun b4 =>
        Expr.let_ ⟨OpCode.add i64,
          (Arg.var b2.1, Arg.var b4.1, ())⟩ fun b5 =>
        Expr.let_ ⟨OpCode.add i64,
          (Arg.var b5.1, Arg.imm 8, ())⟩ fun b6 =>
        Expr.store (t := i64) (Arg.var qy.1) (Arg.var b6.1)
        (Expr.let_ ⟨OpCode.mul i64,
           (Arg.var iBv, Arg.imm 768, ())⟩ fun c0 =>
         Expr.let_ ⟨OpCode.add i64,
           (Arg.var dstPtr, Arg.var c0.1, ())⟩ fun c1 =>
         Expr.let_ ⟨OpCode.add i64,
           (Arg.var c1.1, Arg.imm 256, ())⟩ fun c2 =>
         Expr.let_ ⟨OpCode.sext 32 64,
           (Arg.imm k0_32, ())⟩ fun c3 =>
         Expr.let_ ⟨OpCode.mul i64,
           (Arg.var c3.1, Arg.imm 32, ())⟩ fun c4 =>
         Expr.let_ ⟨OpCode.add i64,
           (Arg.var c2.1, Arg.var c4.1, ())⟩ fun c5 =>
         Expr.let_ ⟨OpCode.add i64,
           (Arg.var c5.1, Arg.imm 16, ())⟩ fun c6 =>
         Expr.store (t := i64) (Arg.var qz.1) (Arg.var c6.1)
         (Expr.let_ ⟨OpCode.mul i64,
            (Arg.var iBv, Arg.imm 768, ())⟩ fun d0 =>
          Expr.let_ ⟨OpCode.add i64,
            (Arg.var dstPtr, Arg.var d0.1, ())⟩ fun d1 =>
          Expr.let_ ⟨OpCode.add i64,
            (Arg.var d1.1, Arg.imm 256, ())⟩ fun d2 =>
          Expr.let_ ⟨OpCode.sext 32 64,
            (Arg.imm k0_32, ())⟩ fun d3 =>
          Expr.let_ ⟨OpCode.mul i64,
            (Arg.var d3.1, Arg.imm 32, ())⟩ fun d4 =>
          Expr.let_ ⟨OpCode.add i64,
            (Arg.var d2.1, Arg.var d4.1, ())⟩ fun d5 =>
          Expr.let_ ⟨OpCode.add i64,
            (Arg.var d5.1, Arg.imm 24, ())⟩ fun d6 =>
          Expr.store (t := i64) (Arg.var qw.1) (Arg.var d6.1)
          (Expr.let_ ⟨OpCode.mul i64,
             (Arg.var iBv, Arg.imm 768, ())⟩ fun e0 =>
           Expr.let_ ⟨OpCode.add i64,
             (Arg.var dstPtr, Arg.var e0.1, ())⟩ fun e1 =>
           Expr.let_ ⟨OpCode.add i64,
             (Arg.var e1.1, Arg.imm 256, ())⟩ fun e2 =>
           Expr.let_ ⟨OpCode.sext 32 64,
             (Arg.imm k1_32, ())⟩ fun e3 =>
           Expr.let_ ⟨OpCode.mul i64,
             (Arg.var e3.1, Arg.imm 32, ())⟩ fun e4 =>
           Expr.let_ ⟨OpCode.add i64,
             (Arg.var e2.1, Arg.var e4.1, ())⟩ fun e5 =>
           Expr.let_ ⟨OpCode.mul i64,
             (Arg.var (BitVec.ofInt 64 bw), Arg.var (BitVec.ofInt 64 h), ())⟩ fun e6 =>
           Expr.let_ ⟨OpCode.mul i64,
             (Arg.var e6.1, Arg.var (BitVec.ofInt 64 wpF.wx), ())⟩ fun e7 =>
           Expr.let_ ⟨OpCode.add i64,
             (Arg.var qx.1, Arg.var e7.1, ())⟩ fun e8 =>
           Expr.store (t := i64) (Arg.var e8.1) (Arg.var e5.1)
           (Expr.let_ ⟨OpCode.mul i64,
              (Arg.var iBv, Arg.imm 768, ())⟩ fun f0 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var dstPtr, Arg.var f0.1, ())⟩ fun f1 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var f1.1, Arg.imm 256, ())⟩ fun f2 =>
            Expr.let_ ⟨OpCode.sext 32 64,
              (Arg.imm k1_32, ())⟩ fun f3 =>
            Expr.let_ ⟨OpCode.mul i64,
              (Arg.var f3.1, Arg.imm 32, ())⟩ fun f4 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var f2.1, Arg.var f4.1, ())⟩ fun f5 =>
            Expr.let_ ⟨OpCode.mul i64,
              (Arg.var (BitVec.ofInt 64 bw), Arg.var (BitVec.ofInt 64 h), ())⟩ fun f6 =>
            Expr.let_ ⟨OpCode.mul i64,
              (Arg.var f6.1, Arg.var (BitVec.ofInt 64 wpF.wy), ())⟩ fun f7 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var qy.1, Arg.var f7.1, ())⟩ fun f8 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var f5.1, Arg.imm 8, ())⟩ fun f9 =>
            Expr.store (t := i64) (Arg.var f8.1) (Arg.var f9.1)
            (Expr.let_ ⟨OpCode.mul i64,
               (Arg.var iBv, Arg.imm 768, ())⟩ fun g0 =>
             Expr.let_ ⟨OpCode.add i64,
               (Arg.var dstPtr, Arg.var g0.1, ())⟩ fun g1 =>
             Expr.let_ ⟨OpCode.add i64,
               (Arg.var g1.1, Arg.imm 256, ())⟩ fun g2 =>
             Expr.let_ ⟨OpCode.sext 32 64,
               (Arg.imm k1_32, ())⟩ fun g3 =>
             Expr.let_ ⟨OpCode.mul i64,
               (Arg.var g3.1, Arg.imm 32, ())⟩ fun g4 =>
             Expr.let_ ⟨OpCode.add i64,
               (Arg.var g2.1, Arg.var g4.1, ())⟩ fun g5 =>
             Expr.let_ ⟨OpCode.mul i64,
               (Arg.var (BitVec.ofInt 64 bw), Arg.var (BitVec.ofInt 64 h), ())⟩ fun g6 =>
             Expr.let_ ⟨OpCode.mul i64,
               (Arg.var g6.1, Arg.var (BitVec.ofInt 64 wpF.wz), ())⟩ fun g7 =>
             Expr.let_ ⟨OpCode.add i64,
               (Arg.var qz.1, Arg.var g7.1, ())⟩ fun g8 =>
             Expr.let_ ⟨OpCode.add i64,
               (Arg.var g5.1, Arg.imm 16, ())⟩ fun g9 =>
             Expr.store (t := i64) (Arg.var g8.1) (Arg.var g9.1)
             (Expr.let_ ⟨OpCode.mul i64,
                (Arg.var iBv, Arg.imm 768, ())⟩ fun h0 =>
              Expr.let_ ⟨OpCode.add i64,
                (Arg.var dstPtr, Arg.var h0.1, ())⟩ fun h1 =>
              Expr.let_ ⟨OpCode.add i64,
                (Arg.var h1.1, Arg.imm 256, ())⟩ fun h2 =>
              Expr.let_ ⟨OpCode.sext 32 64,
                (Arg.imm k1_32, ())⟩ fun h3 =>
              Expr.let_ ⟨OpCode.mul i64,
                (Arg.var h3.1, Arg.imm 32, ())⟩ fun h4 =>
              Expr.let_ ⟨OpCode.add i64,
                (Arg.var h2.1, Arg.var h4.1, ())⟩ fun h5 =>
              Expr.let_ ⟨OpCode.add i64,
                (Arg.var h5.1, Arg.imm 24, ())⟩ fun h6 =>
              Expr.store (t := i64) (Arg.var qw.1) (Arg.var h6.1) body)))))))) m0 := by
  have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c := fun _ _ _ he => congrArg (· + _) he
  have hSlotOff : ∀ (k : Nat) (k32 : BitVec 32), k32.signExtend 64 * 32 = BitVec.ofNat 64 (32 * k) →
      dstPtr + iBv * 768 + 256 + k32.signExtend 64 * 32 =
        dstPtr + iBv * 768 + 256#64 + BitVec.ofNat 64 (32 * k) := fun _ _ he => by
    rw [show (256 : BitVec 64) = 256#64 from rfl, he]
  rcases ffp_extrude_map_bv wpF h bu bv bw with ⟨mw, mx, my, mz, tx, ty, tz⟩
  apply ffp_wp_mul_vv; apply ffp_wp_mul_vv; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vv; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vv; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  rw [mx, my, mz, mw]
  apply ffp_ratPt3ArrayAt_store_cont hk0 (ffpExtrudeMapPt wpF h bu bv bw false) hI0 hMem
  intro b0 hb0 ok0 ok1 ok2 ok3 m1 hm1Eq hm1
  have hA0 := (hSlotOff k0 k0_32 hK0).trans hb0.symm
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_sext32_imm; apply ffp_wp_mul_vi; apply ffp_wp_add_vv
  apply ffp_wp_store64_at rfl hA0 ok0
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_sext32_imm; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_store64_at rfl (hOff _ _ 8#64 hA0) ok1
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_sext32_imm; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_store64_at rfl (hOff _ _ 16#64 hA0) ok2
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_sext32_imm; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_store64_at rfl (hOff _ _ 24#64 hA0) ok3
  rw [← hm1Eq]
  apply ffp_ratPt3ArrayAt_store_cont hk1 (ffpExtrudeMapPt wpF h bu bv bw true) hI1 hm1
  intro b1 hb1 ok4 ok5 ok6 ok7 m2 hm2Eq hm2
  have hA1 := (hSlotOff k1 k1_32 hK1).trans hb1.symm
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_sext32_imm; apply ffp_wp_mul_vi; apply ffp_wp_add_vv
  apply ffp_wp_mul_vv; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_store64_at tx hA1 ok4
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_sext32_imm; apply ffp_wp_mul_vi; apply ffp_wp_add_vv
  apply ffp_wp_mul_vv; apply ffp_wp_mul_vv; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_store64_at ty (hOff _ _ 8#64 hA1) ok5
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_sext32_imm; apply ffp_wp_mul_vi; apply ffp_wp_add_vv
  apply ffp_wp_mul_vv; apply ffp_wp_mul_vv; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_store64_at tz (hOff _ _ 16#64 hA1) ok6
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_sext32_imm; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_store64_at
    (show _ = BitVec.ofInt 64 (ffpExtrudeMapPt wpF h bu bv bw true).w from rfl)
    (hOff _ _ 24#64 hA1) ok7
  rw [← hm2Eq]; exact hCont m2 hm2

public theorem brep_ffp_extrude_bezier2d_wp (Γ : Env)
    (hFrame : Γ.Has "brep_ffp_check_frame" brepFfpCheckFrameSpec)
    (hInit : Γ.Has "brep_ffp_init_patch_meta" brepFfpInitPatchMetaSpec)
    (hAabb : Γ.Has "brep_ffp_compute_patch_aabb" brepFfpComputePatchAabbSpec) :
    ∀ xs m Q X, brepFfpExtrudeBezier2DSpec xs m Q X →
      Func.wp Γ brep_ffp_extrude_bezier2d.body xs m Q X := by
  dsimp only [brep_ffp_extrude_bezier2d]
  rintro ⟨inpPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨wpPtr, segsPtr, dstPtr, wpF, segs, h, cap, cnt0, pad0, R, hm, hRoR, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hInRo := ffp_extrudeInRoAt_frame hm (fun mR hr => (hRoR mR hr).1)
  have hWpRo := ffp_frameRoAt_frame hm (fun mR hr => (hRoR mR hr).2.1)
  have hSgRo := ffp_bezier2DSegRoArrayAt_frame hm (fun mR hr => (hRoR mR hr).2.2)
  obtain ⟨hcap64, hcnt64, hpad64, ldstPtr, lcap⟩ :=
    ffp_patchBufAt_unpack (by fperm hm : (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ _) m)
  have hMem : FfpHoldQ ((FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆
    R) m) :=
    ⟨hm⟩
  rcases hInRo with ⟨hn64, hhI, lwpPtr, lsegsPtr, ln, lh⟩
  have hFail6 : ¬ (FfpExtrudeValid wpF segs h ∧ segs.length ≤ cap) → Q (6#64, ()) m := fun hNot =>
    hQ.val 6#64 m (Or.inr (Or.inr rfl)) (ffp_fail6_iff hNot)
      (fun h => absurd h (by decide)) (fun _ => ⟨cnt0, hMem.val⟩)
  have hFail5 : ¬ (FfpExtrudeValid wpF segs h ∧ segs.length ≤ cap) → Q (5#64, ()) m := fun hNot =>
    hQ.val 5#64 m (Or.inr (Or.inl rfl)) (ffp_fail5_iff hNot)
      (fun h => absurd h (by decide)) (fun _ => ⟨cnt0, hMem.val⟩)
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h256N : (256 : BitVec 64).toNat = 256 := rfl
  apply ffp_wp_load64 lwpPtr
  apply ffp_wp_call1_v hFrame
  refine ⟨wpF, hWpRo, fun rc hrc hrcIff => ?_⟩
  apply ffp_wp_jnz_ne
  · intro hNe1
    dsimp only [Arg.val] at hNe1
    exact hFail6 (fun ⟨hv, _⟩ => hNe1 (hrcIff.mpr hv.1))
  intro hEq1
  dsimp only [Arg.val] at hEq1
  have hWpOk : FfpFrameOk wpF := hrcIff.mp hEq1
  apply ffp_wp_add_vi; apply ffp_wp_load64 ln
  apply ffp_wp_jnz_ult
  · intro hlt; dsimp only [Arg.val] at hlt; rw [ffp_bv64_ofNat_toNat hn64, h1N] at hlt
    exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.1; omega)
  intro hn1'; dsimp only [Arg.val] at hn1'; rw [ffp_bv64_ofNat_toNat hn64, h1N] at hn1'
  apply ffp_wp_jnz_ugt
  · intro hgt; dsimp only [Arg.val] at hgt; rw [ffp_bv64_ofNat_toNat hn64, h256N] at hgt
    exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.2.1; unfold ffpMaxSegs at this; omega)
  intro hnMax'; dsimp only [Arg.val] at hnMax'; rw [ffp_bv64_ofNat_toNat hn64, h256N] at hnMax'
  have hnLo : 1 ≤ segs.length := by omega
  have hnHi : segs.length ≤ ffpMaxSegs := by unfold ffpMaxSegs; omega
  apply ffp_wp_add_vi; apply ffp_wp_load64 lh
  apply ffp_wp_jnz_eq
  · intro hh0; dsimp only [Arg.val] at hh0
    have hhZ : h = 0 := (ffp_bv64_ofInt_eq_iff hhI ⟨by decide, by decide⟩).mp hh0
    exact hFail6 (fun ⟨hv, _⟩ => hv.2.2.2.1 hhZ)
  intro hhNe0'; dsimp only [Arg.val] at hhNe0'
  have hhNe0 : h ≠ 0 := fun h0 => hhNe0' (by rw [h0]; rfl)
  apply ffp_wp_add_vi; apply ffp_wp_jnz_ugt
  · intro hBad; exact hFail6 (fun ⟨hv, _⟩ => (ffp_extrude_chkH hhI).1 hBad hv.2.2.2.2.1)
  intro hhOk'; have hhOk := (ffp_extrude_chkH hhI).2 hhOk'
  apply ffp_wp_add_vi; apply ffp_wp_load64 lcap; apply ffp_wp_jnz_ult
  · intro hCapBad; dsimp only [Arg.val] at hCapBad
    rw [ffp_bv64_ofNat_toNat hcap64, ffp_bv64_ofNat_toNat hn64] at hCapBad
    exact hFail5 (fun ⟨_, hle⟩ => by omega)
  intro hCapOk'; dsimp only [Arg.val] at hCapOk'
  rw [ffp_bv64_ofNat_toNat hcap64, ffp_bv64_ofNat_toNat hn64] at hCapOk'
  have hCapOk : segs.length ≤ cap := by omega
  apply ffp_wp_add_vi; apply ffp_wp_load64 lsegsPtr
  have hSegAddr : ∀ v : Nat, v < segs.length →
      segsPtr + BitVec.ofNat 64 v * 112 = segsPtr + BitVec.ofNat 64 (112 * v) := fun v hv => by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h112 : (112 : BitVec 64).toNat = 112 := rfl
    rw [BitVec.toNat_mul, h112, ffp_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega
  have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c := fun _ _ _ heq => congrArg (· + _) heq
  let ValInv : Tup Val [i64] → Mem 64 → Prop := fun (vBv, ()) m' =>
    m = m' ∧ vBv.toNat ≤ segs.length ∧
    (∀ (j : Nat) (hjs : j < segs.length), j < vBv.toNat →
      FfpBezier2DSegValid (segs[j]'hjs) ∧
      let nxt := if j + 1 < segs.length then j + 1 else 0
      have hns : nxt < segs.length := by
        dsimp only [nxt]; split; exact ‹_›; exact Nat.zero_lt_of_lt hjs
      (segs[j]'hjs).wu3 = (segs[nxt]'hns).wu0 ∧ (segs[j]'hjs).wv3 = (segs[nxt]'hns).wv0 ∧
      (segs[j]'hjs).w3 = (segs[nxt]'hns).w0)
  let ValRank : Tup Val [i64] → Nat := fun (vBv, ()) => segs.length - vBv.toNat
  apply ffp_wp_while_id ValRank ValInv
  · intro J hJ; exact hJ _ m ⟨rfl, by simp, fun _ _ hj => by simp at hj⟩
  rintro Jv ⟨vBv, ⟨⟩⟩ m' ⟨rfl, hvLe, hPrevV⟩ hJv
  apply ffp_wp_jnz_ult
  · intro hvLt'
    dsimp only [Arg.val] at hvLt'
    rw [ffp_bv64_ofNat_toNat hn64] at hvLt'
    let sg := segs[vBv.toNat]'hvLt'
    rcases hSgRo.2 vBv.toNat hvLt' with
      ⟨hsgI, lwu0, lwv0, lw0, lwu1, lwv1, lw1, lwu2, lwv2, lw2, lwu3, lwv3, lw3, lkind, _⟩
    have hSvAddr : segsPtr + vBv * 112 = segsPtr + BitVec.ofNat 64 (112 * vBv.toNat) := by
      have := hSegAddr vBv.toNat hvLt'; rwa [BitVec.ofNat_toNat] at this
    have hMemSg : sg ∈ segs := List.getElem_mem hvLt'
    -- Check seg_kind, w0..w3, wu0..wv3
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 96#64 hSvAddr) lkind; apply ffp_wp_jnz_ugt
    · intro hBad; dsimp only [Arg.val] at hBad
      rw [ffp_bv64_ofNat_toNat hsgI.2.2.2.2.2.2.2.2.2.2.2.2.1, h1N] at hBad
      exact hFail6 (fun ⟨hv, _⟩ => by
        have h1 := (hv.2.2.2.2.2.1 sg hMemSg).1; dsimp only [sg] at h1
        unfold ffpSegLine at h1; omega)
    intro hKindOk'; dsimp only [Arg.val] at hKindOk'
    rw [ffp_bv64_ofNat_toNat hsgI.2.2.2.2.2.2.2.2.2.2.2.2.1, h1N] at hKindOk'
    have hKindOk : sg.segKind ≤ ffpSegLine := by
      dsimp only [sg]; unfold ffpSegLine; omega
    ffp_ext_chk_w hOff, hSvAddr, hFail6, 16#64, lw0, hsgI.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.1), hw0Ok
    ffp_ext_chk_w hOff, hSvAddr, hFail6, 40#64, lw1, hsgI.2.2.2.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.1), hw1Ok
    ffp_ext_chk_w hOff, hSvAddr, hFail6, 64#64, lw2, hsgI.2.2.2.2.2.2.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.1), hw2Ok
    ffp_ext_chk_w hOff, hSvAddr, hFail6, 88#64, lw3, hsgI.2.2.2.2.2.2.2.2.2.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.2.1), hw3Ok
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hSvAddr lwu0
    apply ffp_wp_add_vi; apply ffp_wp_jnz_ugt
    · intro hBad
      exact hFail6 (fun ⟨hv,
        _⟩ => (ffp_extrude_chkC hsgI.1).1 hBad (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.2.2.1)
    intro hwu0Ok'; have hwu0Ok := (ffp_extrude_chkC hsgI.1).2 hwu0Ok'
    ffp_ext_chk_c hOff, hSvAddr, hFail6, 8#64, lwv0, hsgI.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.2.2.2.1), hwv0Ok
    ffp_ext_chk_c hOff, hSvAddr, hFail6, 24#64, lwu1, hsgI.2.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.2.2.2.2.1), hwu1Ok
    ffp_ext_chk_c hOff, hSvAddr, hFail6, 32#64, lwv1, hsgI.2.2.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.2.2.2.2.2.1), hwv1Ok
    ffp_ext_chk_c hOff, hSvAddr, hFail6, 48#64, lwu2, hsgI.2.2.2.2.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.2.2.2.2.2.2.1), hwu2Ok
    ffp_ext_chk_c hOff, hSvAddr, hFail6, 56#64, lwv2, hsgI.2.2.2.2.2.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.2.2.2.2.2.2.2.1), hwv2Ok
    ffp_ext_chk_c hOff, hSvAddr, hFail6, 72#64, lwu3, hsgI.2.2.2.2.2.2.2.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.2.2.2.2.2.2.2.2.1), hwu3Ok
    ffp_ext_chk_c hOff, hSvAddr, hFail6, 80#64, lwv3, hsgI.2.2.2.2.2.2.2.2.2.2.1,
      (fun hv => (hv.2.2.2.2.2.1 sg hMemSg).2.2.2.2.2.2.2.2.2.2.2.2), hwv3Ok
    have hSgValid : FfpBezier2DSegValid sg :=
      ⟨hKindOk, hw0Ok, hw1Ok, hw2Ok, hw3Ok, hwu0Ok, hwv0Ok,
       hwu1Ok, hwv1Ok, hwu2Ok, hwv2Ok, hwu3Ok, hwv3Ok⟩
    let nxt := if vBv.toNat + 1 < segs.length then vBv.toNat + 1 else 0
    have hNxtLt : nxt < segs.length := by
      dsimp only [nxt]; split
      · assumption
      exact Nat.zero_lt_of_lt hvLt'
    apply ffp_wp_add_vi
    apply ffp_wp_join_id (ts := [i64])
      (P := fun (nxtBv, ()) m'' => m = m'' ∧ nxtBv = BitVec.ofNat 64 nxt)
    · rintro ⟨nxtBv, ⟨⟩⟩ m'' ⟨rfl, rfl⟩
      let sn := segs[nxt]'hNxtLt
      rcases hSgRo.2 nxt hNxtLt with ⟨hsnI, lnu0, lnv0, lnw0, _⟩
      have hSnAddr := hSegAddr nxt hNxtLt
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 72#64 hSvAddr) lwu3
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hSnAddr lnu0
      apply ffp_wp_jnz_ne
      · intro hNe; exact hFail6 (fun ⟨hv,
          _⟩ => hNe (by dsimp only [Arg.val]; rw [(hv.2.2.2.2.2.2 vBv.toNat hvLt').1]))
      intro hEqU
      have hU3Eq : sg.wu3 =
        sn.wu0 := (ffp_bv64_ofInt_eq_iff hsgI.2.2.2.2.2.2.2.2.2.1 hsnI.1).mp hEqU
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 80#64 hSvAddr) lwv3
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 8#64 hSnAddr) lnv0; apply ffp_wp_jnz_ne
      · intro hNe; exact hFail6 (fun ⟨hv,
          _⟩ => hNe (by dsimp only [Arg.val]; rw [(hv.2.2.2.2.2.2 vBv.toNat hvLt').2.1]))
      intro hEqV
      have hV3Eq : sg.wv3 =
        sn.wv0 := (ffp_bv64_ofInt_eq_iff hsgI.2.2.2.2.2.2.2.2.2.2.1 hsnI.2.1).mp hEqV
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 88#64 hSvAddr) lw3
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 16#64 hSnAddr) lnw0; apply ffp_wp_jnz_ne
      · intro hNe; exact hFail6 (fun ⟨hv,
          _⟩ => hNe (by dsimp only [Arg.val]; rw [(hv.2.2.2.2.2.2 vBv.toNat hvLt').2.2]))
      intro hEqW
      have hW3Eq : sg.w3 =
        sn.w0 := (ffp_bv64_ofInt_eq_iff hsgI.2.2.2.2.2.2.2.2.2.2.2.1 hsnI.2.2.1).mp hEqW
      apply ffp_wp_add_vi
      have hv1 : (vBv + 1).toNat = vBv.toNat + 1 := by
        rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
      refine hJv _ m (by dsimp only [ValRank, vals, Arg.val]; omega)
        ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun j hjs hj => ?_⟩
      dsimp only [vals, Arg.val] at hj
      by_cases hlt : j < vBv.toNat
      · exact hPrevV j hjs hlt
      have heq : j = vBv.toNat := by omega
      subst heq; exact ⟨hSgValid, hU3Eq, hV3Eq, hW3Eq⟩
    intro Jn hJn
    have hNxt := ffp_extrude_nxt_bv hn64 hvLt'
    rw [BitVec.ofNat_toNat] at hNxt
    apply ffp_wp_jnz_eq
    · intro hEqN; exact hJn _ m ⟨rfl, hNxt.1 hEqN⟩
    intro hNeN; exact hJn _ m ⟨rfl, hNxt.2 hNeN⟩
  intro hvDone
  dsimp only [Arg.val] at hvDone
  rw [ffp_bv64_ofNat_toNat hn64] at hvDone
  have hvEq : vBv.toNat = segs.length := by omega
  have hAllSegV : ∀ sg ∈ segs, FfpBezier2DSegValid sg := fun sg hsg => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsg
    exact (hPrevV j hj (by omega)).1
  have hClosed : FfpBezier2DLoopClosed segs := fun j hj =>
    (hPrevV j hj (by omega)).2
  have hExtValid : FfpExtrudeValid wpF segs h :=
    ⟨hWpOk, hnLo, hnHi, hhNe0, hhOk, hAllSegV, hClosed⟩
  -- Load wp fields & dst = out_buf->patches
  rcases hWpRo with ⟨_, lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, ls, _⟩
  apply ffp_wp_load64 lox; apply ffp_wp_add_vi; apply ffp_wp_load64 loy
  apply ffp_wp_add_vi; apply ffp_wp_load64 loz; apply ffp_wp_add_vi; apply ffp_wp_load64 lux
  apply ffp_wp_add_vi; apply ffp_wp_load64 luy; apply ffp_wp_add_vi; apply ffp_wp_load64 luz
  apply ffp_wp_add_vi; apply ffp_wp_load64 lvx; apply ffp_wp_add_vi; apply ffp_wp_load64 lvy
  apply ffp_wp_add_vi; apply ffp_wp_load64 lvz; apply ffp_wp_add_vi; apply ffp_wp_load64 lwx
  apply ffp_wp_add_vi; apply ffp_wp_load64 lwy; apply ffp_wp_add_vi; apply ffp_wp_load64 lwz
  apply ffp_wp_add_vi; apply ffp_wp_load64 ls; apply ffp_wp_load64 ldstPtr
  -- Production loop i < n
  let ProdInv : Tup Val [i64] → Mem 64 → Prop := fun (iBv, ()) ml =>
    iBv.toNat ≤ segs.length ∧
    (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
     FfpPatchArrayAt dstPtr ((List.range iBv.toNat).map fun j =>
       ffpExtrudeSegPatch wpF h (segs.getD j default) j) ⋆
     FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * iBv.toNat)) (cap - iBv.toNat) ⋆
     R) ml
  let ProdRank : Tup Val [i64] → Nat := fun (iBv, ()) => segs.length - iBv.toNat
  apply ffp_wp_while_id ProdRank ProdInv
  · intro J hJ
    exact hJ _ m ⟨by simp, by
      dsimp only [vals, Arg.val]
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0]
      simp only [List.range_zero, List.map_nil, FfpPatchArrayAt,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, sep_emp]
      exact hMem.val⟩
  rintro Ji ⟨iBv, ⟨⟩⟩ ml ⟨hiLe, hml⟩ hJi
  apply ffp_wp_jnz_ult
  · intro hiLt'
    dsimp only [Arg.val] at hiLt'
    rw [ffp_bv64_ofNat_toNat hn64] at hiLt'
    let sg := segs[iBv.toNat]'hiLt'
    have hsgV : FfpBezier2DSegValid sg := hAllSegV sg (List.getElem_mem hiLt')
    have hsgD : segs.getD iBv.toNat default = sg := ffp_surf_getD_eq segs hiLt'
    have hPiAddr : dstPtr + iBv * 768 =
        dstPtr + BitVec.ofNat 64 (768 * iBv.toNat) := by
      have := ffp_patch_ptr_mul dstPtr (k := iBv.toNat) (by omega)
      rwa [BitVec.ofNat_toNat] at this
    have hSiAddr : segsPtr + iBv * 112 =
        segsPtr + BitVec.ofNat 64 (112 * iBv.toNat) := by
      have := hSegAddr iBv.toNat hiLt'; rwa [BitVec.ofNat_toNat] at this
    -- Peel dst[i] slot and call init_patch_meta
    rw [ffp_patchSlots_peel (by omega : 0 < cap - iBv.toNat),
      ffp_patch_ptr_step dstPtr iBv.toNat] at hml
    let RestFrame : Mem 64 → Prop :=
      FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
      FfpPatchArrayAt dstPtr ((List.range iBv.toNat).map fun j =>
        ffpExtrudeSegPatch wpF h (segs.getD j default) j) ⋆
      FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (iBv.toNat + 1)))
        (cap - iBv.toNat - 1) ⋆ R
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv
    apply ffp_wp_call5_viivi hInit
    refine ⟨RestFrame, by decide, by decide, by decide, by decide,
      by rw [hPiAddr]; fperm hml, fun mInit hmInit => ?_⟩
    have hSgRoInit := ffp_bezier2DSegRoArrayAt_frame
      (P := FfpPatchAt (dstPtr + iBv * 768) _ ⋆
        FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
        FfpPatchArrayAt dstPtr ((List.range iBv.toNat).map fun j =>
          ffpExtrudeSegPatch wpF h (segs.getD j default) j) ⋆
        FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (iBv.toNat + 1)))
          (cap - iBv.toNat - 1))
      (by dsimp only [RestFrame] at hmInit; fperm hmInit)
      (fun mR hr => (hRoR mR hr).2.2)
    rcases hSgRoInit.2 iBv.toNat hiLt' with
      ⟨hsgI, lwu0, lwv0, lw0, lwu1, lwv1, lw1, lwu2, lwv2, lw2, lwu3, lwv3, lw3, lkind, _⟩
    -- Load seg fields
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hSiAddr lwu0
    apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 8#64 hSiAddr) lwv0; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 16#64 hSiAddr) lw0; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 72#64 hSiAddr) lwu3; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 80#64 hSiAddr) lwv3; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 88#64 hSiAddr) lw3; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 24#64 hSiAddr) lwu1; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 32#64 hSiAddr) lwv1; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 40#64 hSiAddr) lw1; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 48#64 hSiAddr) lwu2; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 56#64 hSiAddr) lwv2; apply ffp_wp_mul_iv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 64#64 hSiAddr) lw2; apply ffp_wp_mul_iv
    let t0 := ffpExtrudeSeg2DAt sg 0; let t1 := ffpExtrudeSeg2DAt sg 1
    let t2 := ffpExtrudeSeg2DAt sg 2; let t3 := ffpExtrudeSeg2DAt sg 3
    have h3I : (3 : BitVec 64) = BitVec.ofInt 64 3 := rfl
    have h2I : (2 : BitVec 64) = BitVec.ofInt 64 2 := rfl
    -- Join for if (segs[i].seg_kind == BREP_FFP_SEG_LINE)
    apply ffp_wp_join_id (ts := [i64, i64, i64, i64, i64, i64])
      (P := fun (bu1v, bv1v, bw1v, bu2v, bv2v, bw2v, ()) mJ =>
        mInit = mJ ∧
        bu1v = BitVec.ofInt 64 t1.1 ∧ bv1v = BitVec.ofInt 64 t1.2.1 ∧
        bw1v = BitVec.ofInt 64 t1.2.2 ∧ bu2v = BitVec.ofInt 64 t2.1 ∧
        bv2v = BitVec.ofInt 64 t2.2.1 ∧ bw2v = BitVec.ofInt 64 t2.2.2)
    · rintro ⟨bu1v, bv1v, bw1v, bu2v, bv2v, bw2v, ⟨⟩⟩ mJ
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨hT0x, hT0y, hT0w, hT3x, hT3y, hT3w⟩ := ffp_extrude_t03_bv sg
      rw [hT0x, hT0y, hT0w, hT3x, hT3y, hT3w]
      -- Unpack ctrl array from FfpPatchAt
      obtain ⟨mP0, mRF, hu0, hdj0, ⟨_, hSub0⟩, hRF⟩ := sep_iff.mp hmInit
      let NonCtrl : Mem 64 → Prop :=
        FfpPatchHdrAt (dstPtr + iBv * 768) 3 1 iBv.toNat 8 4 ffpSeamClosedU 0 0 ⋆
        FfpBox3At (dstPtr + iBv * 768 + 64#64)
          { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0
            scaleDen := 1, pad := 0 } ⋆
        FfpKnotsAt (dstPtr + iBv * 768 + 128#64) (ffpClampedKnots 3) ⋆
        FfpKnotsAt (dstPtr + iBv * 768 + 192#64) (ffpClampedKnots 1) ⋆
        RestFrame
      have hCtrlInit : (FfpRatPt3ArrayAt (dstPtr + iBv * 768 + 256#64)
          (List.replicate 16 { wx := 0, wy := 0, wz := 0, w := 0 }) ⋆ NonCtrl) mInit := by
        have h1 := sep_iff.mpr ⟨mP0, mRF, hu0, hdj0, hSub0, hRF⟩
        dsimp only [NonCtrl]; fperm h1
      have hMapI : ∀ j : Nat, j ≤ 3 → ∀ top : Bool,
          FfpRatPt3InI64 (ffpExtrudeMapPt wpF h
            (ffpExtrudeSeg2DAt sg j).1 (ffpExtrudeSeg2DAt sg j).2.1
            (ffpExtrudeSeg2DAt sg j).2.2 top) := fun j hj top => by
        have hB := ffp_extrude_seg2d_bounds hsgV j hj
        exact ffp_extrude_map_inI64 hWpOk hhOk hB.1 hB.2.1 hB.2.2 top
      -- Columns 0..3: ctrl[0,1,4,5,8,9,12,13]
      apply ffp_wp_ext_col_pair (k0 := 0) (k1 := 1) (k0_32 := 0#32) (k1_32 := 1#32)
        (by simp) (by simp) (by decide) (by decide)
        (hMapI 0 (by decide) false) (hMapI 0 (by decide) true) hCtrlInit
      intro m2 hm2
      apply ffp_wp_ext_col_pair (k0 := 4) (k1 := 5) (k0_32 := 4#32) (k1_32 := 5#32)
        (by simp) (by simp) (by decide) (by decide)
        (hMapI 1 (by decide) false) (hMapI 1 (by decide) true) hm2
      intro m4 hm4
      apply ffp_wp_ext_col_pair (k0 := 8) (k1 := 9) (k0_32 := 8#32) (k1_32 := 9#32)
        (by simp) (by simp) (by decide) (by decide)
        (hMapI 2 (by decide) false) (hMapI 2 (by decide) true) hm4
      intro m6 hm6
      apply ffp_wp_ext_col_pair (k0 := 12) (k1 := 13) (k0_32 := 12#32) (k1_32 := 13#32)
        (by simp) (by simp) (by decide) (by decide)
        (hMapI 3 (by decide) false) (hMapI 3 (by decide) true) hm6
      intro m8 hm8
      -- Recombine into FfpPatchAt raw and call compute_patch_aabb
      rw [ffp_extrude_set8_eq wpF h sg] at hm8
      let raw : FfpPatch :=
        { degU := 3, degV := 1, patchId := iBv.toNat, nKnotsU := 8, nKnotsV := 4
          seamFlags := ffpSeamClosedU, pad0 := 0, pad1 := 0
          aabb := { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0
                    scaleDen := 1, pad := 0 }
          knotsU := ffpClampedKnots 3, knotsV := ffpClampedKnots 1
          ctrl := (List.range 16).map fun c =>
            let i := c / 4; let j := c % 4
            if j ≤ 1 then
              let (bu, bv, bw) := ffpExtrudeSeg2DAt sg i
              ffpExtrudeMapPt wpF h bu bv bw (j = 1)
            else { wx := 0, wy := 0, wz := 0, w := 0 } }
      have hRawMem : (FfpPatchAt (dstPtr + iBv * 768) raw ⋆ RestFrame) m8 := by
        obtain ⟨mP', mRF', hu', hdj', hSub', hRF'⟩ := sep_iff.mp (by
          dsimp only [NonCtrl] at hm8
          fperm hm8 : ((FfpPatchHdrAt (dstPtr + iBv * 768) 3 1 iBv.toNat 8 4 ffpSeamClosedU 0 0 ⋆
            FfpBox3At (dstPtr + iBv * 768 + 64#64) raw.aabb ⋆
            FfpKnotsAt (dstPtr + iBv * 768 + 128#64) raw.knotsU ⋆
            FfpKnotsAt (dstPtr + iBv * 768 + 192#64) raw.knotsV ⋆
            FfpRatPt3ArrayAt (dstPtr + iBv * 768 + 256#64) raw.ctrl) ⋆ RestFrame) m8)
        exact sep_iff.mpr ⟨mP', mRF', hu', hdj', ⟨by simp [raw], hSub'⟩, hRF'⟩
      have hRawValid : FfpPatchValid raw := by
        have hv := (ffp_extrudeSegPatch_valid hWpOk ⟨hhNe0, hhOk⟩ hsgV iBv.toNat).1
        exact hv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv
      apply ffp_wp_call1_v hAabb
      refine ⟨raw, RestFrame, hRawMem, fun rcA m9 hrcA hrcAIff hAOk _ => ?_⟩
      apply ffp_wp_jnz_ne
      · intro hNe1; dsimp only [Arg.val] at hNe1
        exact absurd (hrcAIff.mpr hRawValid) hNe1
      intro hEq1; dsimp only [Arg.val] at hEq1
      have hm9 := hAOk hEq1
      apply ffp_wp_add_vi
      have hi1 : (iBv + 1).toNat = iBv.toNat + 1 := by
        rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
      refine hJi _ m9 (by dsimp only [ProdRank, vals, Arg.val]; omega)
        ⟨by dsimp only [vals, Arg.val]; omega, ?_⟩
      dsimp only [vals, Arg.val]; rw [hi1]
      rw [hPiAddr] at hm9
      exact ffp_extrude_snoc_step (by omega) (by rw [hsgD]; rfl) hm9
    intro Jseg hJseg
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 96#64 hSiAddr) lkind; apply ffp_wp_jnz_eq
    · intro hLine; dsimp only [Arg.val] at hLine
      have hKind1 : sg.segKind = ffpSegLine := by
        have := congrArg BitVec.toNat hLine
        rw [ffp_bv64_ofNat_toNat hsgI.2.2.2.2.2.2.2.2.2.2.2.2.1, h1N] at this; exact this
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hSiAddr lwu0
      apply ffp_wp_mul_iv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 72#64 hSiAddr) lwu3; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 8#64 hSiAddr) lwv0; apply ffp_wp_mul_iv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 80#64 hSiAddr) lwv3; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 16#64 hSiAddr) lw0; apply ffp_wp_mul_iv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 88#64 hSiAddr) lw3; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hSiAddr lwu0
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 72#64 hSiAddr) lwu3; apply ffp_wp_mul_iv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 8#64 hSiAddr) lwv0
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 80#64 hSiAddr) lwv3; apply ffp_wp_mul_iv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 16#64 hSiAddr) lw0
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 88#64 hSiAddr) lw3; apply ffp_wp_mul_iv; apply ffp_wp_add_vv
      apply hJseg _ mInit
      dsimp only [t1, t2, ffpExtrudeSeg2DAt, vals, Arg.val]
      simp only [hKind1, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [h2I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]
    intro hCub; dsimp only [Arg.val] at hCub
    have hKindNe : sg.segKind ≠ ffpSegLine := fun heq => hCub (by rw [heq]; rfl)
    apply hJseg _ mInit
    dsimp only [t1, t2, ffpExtrudeSeg2DAt, vals, Arg.val]
    simp only [hKindNe, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h3I, ffp_bv64_ofInt_mul]
  intro hiDone; dsimp only [Arg.val] at hiDone
  rw [ffp_bv64_ofNat_toNat hn64] at hiDone
  rw [show iBv.toNat = segs.length by omega] at hml
  obtain ⟨hokC, hmFin⟩ := ffp_patchBufAt_store_count hn64
    (by fperm hml : (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ _) ml)
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl rfl hokC
  exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hExtValid, hCapOk⟩, fun _ => rfl⟩
    (fun _ => by
      dsimp only; rw [show (ffpExtrudePatches wpF h segs).length = segs.length
        by simp [ffpExtrudePatches]]; unfold ffpExtrudePatches; fperm hmFin)
    (fun h => absurd rfl h)

#assert_std3 brep_ffp_extrude_bezier2d_wp

/-! ## 3. Shared Loft/Pipe Patch-Grid Prefix & Column-Accumulation Helpers -/

@[expose] public def ffpLoftPatchesUpTo (stations : List FfpRatPt3)
    (m nPts du mode k sIdx : Nat) : List FfpPatch :=
  let nSegs := ffpLoopSegCount nPts du
  ((List.range k).flatMap fun k' =>
    (List.range nSegs).map fun s' => ffpLoftPatch stations m nPts du mode k' s') ++
  ((List.range sIdx).map fun s' => ffpLoftPatch stations m nPts du mode k s')

public theorem ffpLoftPatchesUpTo_zero (stations : List FfpRatPt3) (m nPts du mode : Nat) :
    ffpLoftPatchesUpTo stations m nPts du mode 0 0 = [] := rfl

public theorem ffpLoftPatchesUpTo_len (stations : List FfpRatPt3) (m nPts du mode k sIdx : Nat) :
    (ffpLoftPatchesUpTo stations m nPts du mode k sIdx).length =
      k * ffpLoopSegCount nPts du + sIdx := by
  unfold ffpLoftPatchesUpTo
  rw [List.length_append, List.length_map, List.length_range]
  congr 1
  have hfl : ∀ r : Nat,
      ((List.range r).flatMap fun k' =>
        (List.range (ffpLoopSegCount nPts du)).map fun s' =>
          ffpLoftPatch stations m nPts du mode k' s').length =
      r * ffpLoopSegCount nPts du := fun r => by
    induction r with
    | zero => simp
    | succ r' ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.length_map, List.length_range, ih, Nat.add_mul, Nat.one_mul]
  exact hfl k

public theorem ffpLoftPatchesUpTo_succ_s (stations : List FfpRatPt3)
    (m nPts du mode k sIdx : Nat) :
    ffpLoftPatchesUpTo stations m nPts du mode k (sIdx + 1) =
      ffpLoftPatchesUpTo stations m nPts du mode k sIdx ++
        [ffpLoftPatch stations m nPts du mode k sIdx] := by
  unfold ffpLoftPatchesUpTo
  rw [List.range_succ (n := sIdx), List.map_append, List.map_singleton, List.append_assoc]

public theorem ffpLoftPatchesUpTo_succ_k (stations : List FfpRatPt3)
    (m nPts du mode k : Nat) :
    ffpLoftPatchesUpTo stations m nPts du mode (k + 1) 0 =
      ffpLoftPatchesUpTo stations m nPts du mode k (ffpLoopSegCount nPts du) := by
  unfold ffpLoftPatchesUpTo; dsimp only
  rw [List.range_succ (n := k), List.flatMap_append, List.flatMap_singleton, List.range_zero,
    List.map_nil, List.append_nil]

public theorem ffpLoftPatchesUpTo_full (stations : List FfpRatPt3) (m nPts du mode : Nat) :
    ffpLoftPatchesUpTo stations m nPts du mode (m - 1) 0 =
      ffpLoftPatches stations m nPts du mode := by
  unfold ffpLoftPatchesUpTo ffpLoftPatches
  simp only [List.range_zero, List.map_nil, List.append_nil]

@[expose] public def ffpColCtrlPrefix (stations : List FfpRatPt3)
    (m nPts du mode k sIdx a : Nat) : List FfpRatPt3 :=
  let dv := if mode = ffpModeCubic then 3 else 1
  (List.range 16).map fun c =>
    let col := c / 4; let j := c % 4
    if col < a ∧ j ≤ dv then
      let rawIdx := sIdx * du + col
      let ptIdx := if rawIdx < nPts then rawIdx else rawIdx - nPts
      ffpLoftColEntry stations m nPts mode k ptIdx j
    else { wx := 0, wy := 0, wz := 0, w := 0 }

public theorem ffpColCtrlPrefix_zero (stations : List FfpRatPt3)
    (m nPts du mode k sIdx : Nat) :
    ffpColCtrlPrefix stations m nPts du mode k sIdx 0 =
      List.replicate 16 { wx := 0, wy := 0, wz := 0, w := 0 } := by
  unfold ffpColCtrlPrefix
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_replicate, Nat.not_lt_zero, false_and, ↓reduceIte]

public theorem ffpColCtrlPrefix_step (stations : List FfpRatPt3)
    (m nPts du mode k sIdx a : Nat) :
    let dv := if mode = ffpModeCubic then 3 else 1
    let rawIdx := sIdx * du + a
    let ptIdx := if rawIdx < nPts then rawIdx else rawIdx - nPts
    ((List.range 16).map fun c =>
      let col := c / 4; let j := c % 4
      if col = a ∧ j ≤ dv then ffpLoftColEntry stations m nPts mode k ptIdx j
      else (ffpColCtrlPrefix stations m nPts du mode k sIdx a).getD c default) =
    ffpColCtrlPrefix stations m nPts du mode k sIdx (a + 1) := by
  dsimp only
  apply List.ext_getElem (by simp [ffpColCtrlPrefix])
  intro c hc1 hc2
  have hc16 : c < 16 := by simpa [ffpColCtrlPrefix] using hc2
  simp only [List.getElem_map, List.getElem_range, ffpColCtrlPrefix]
  by_cases heq : c / 4 = a ∧ c % 4 ≤ (if mode = ffpModeCubic then 3 else 1)
  · rw [ite_eq_left heq,
      ite_eq_left (c := c / 4 < a + 1 ∧
        c % 4 ≤ if mode = ffpModeCubic then 3 else 1) ⟨by omega, heq.2⟩,
      heq.1]
  rw [ite_eq_right heq]
  rw [ffp_surf_getD_eq _ (by simp; exact hc16)]
  simp only [List.getElem_map, List.getElem_range]
  by_cases hlt : c / 4 < a ∧ c % 4 ≤ (if mode = ffpModeCubic then 3 else 1)
  · rw [ite_eq_left hlt,
      ite_eq_left (c := c / 4 < a + 1 ∧
        c % 4 ≤ if mode = ffpModeCubic then 3 else 1) ⟨by omega, hlt.2⟩]
  rw [ite_eq_right hlt,
    ite_eq_right (c := c / 4 < a + 1 ∧
      c % 4 ≤ if mode = ffpModeCubic then 3 else 1) (fun ⟨h1, h2⟩ => by
    by_cases hca : c / 4 = a
    · exact heq ⟨hca, h2⟩
    exact hlt ⟨by omega, h2⟩)]

public theorem ffpColCtrlPrefix_full (stations : List FfpRatPt3)
    (m nPts du mode k sIdx : Nat) :
    ffpColCtrlPrefix stations m nPts du mode k sIdx (du + 1) =
      (List.range 16).map fun c =>
        let a := c / 4; let j := c % 4
        if a ≤ du ∧ j ≤ (if mode = ffpModeCubic then 3 else 1) then
          let rawIdx := sIdx * du + a
          let ptIdx := if rawIdx < nPts then rawIdx else rawIdx - nPts
          ffpLoftColEntry stations m nPts mode k ptIdx j
        else { wx := 0, wy := 0, wz := 0, w := 0 } := by
  unfold ffpColCtrlPrefix
  apply List.ext_getElem (by simp)
  intro c _ _; simp only [List.getElem_map, List.getElem_range, Nat.lt_succ_iff]

public theorem ffp_loft_col_entry_valid {stations : List FfpRatPt3}
    {m nPts mode k pi j : Nat}
    (hAll : ∀ q ∈ stations, 1 ≤ q.w ∧ q.w ≤ 16384 ∧
      -(2 ^ 25 : Int) ≤ q.wx ∧ q.wx ≤ (2 ^ 25 : Int) ∧
      -(2 ^ 25 : Int) ≤ q.wy ∧ q.wy ≤ (2 ^ 25 : Int) ∧
      -(2 ^ 25 : Int) ≤ q.wz ∧ q.wz ≤ (2 ^ 25 : Int))
    (hLen : stations.length = m * nPts) (hm2 : 2 ≤ m) (hk : k + 1 < m) (hpi : pi < nPts)
    (hj : j ≤ if mode = ffpModeCubic then 3 else 1)
    (hWOk : mode = ffpModeRuled ∨
      let km := if 0 < k then k - 1 else 0
      let kp2 := if k + 2 < m then k + 2 else m - 1
      1 ≤ 6 * (stations.getD (k * nPts + pi) default).w +
          (stations.getD ((k + 1) * nPts + pi) default).w -
          (stations.getD (km * nPts + pi) default).w ∧
      1 ≤ 6 * (stations.getD ((k + 1) * nPts + pi) default).w +
          (stations.getD (k * nPts + pi) default).w -
          (stations.getD (kp2 * nPts + pi) default).w) :
    FfpPatchPtValid (ffpLoftColEntry stations m nPts mode k pi j) := by
  have hAt : ∀ r : Nat, r < m →
      let q := stations.getD (r * nPts + pi) default
      1 ≤ q.w ∧ q.w ≤ 16384 ∧
      -(2 ^ 25 : Int) ≤ q.wx ∧ q.wx ≤ (2 ^ 25 : Int) ∧
      -(2 ^ 25 : Int) ≤ q.wy ∧ q.wy ≤ (2 ^ 25 : Int) ∧
      -(2 ^ 25 : Int) ≤ q.wz ∧ q.wz ≤ (2 ^ 25 : Int) := fun r hr => by
    have hlt : r * nPts + pi < stations.length := by
      rw [hLen]
      have h1 := Nat.mul_le_mul_right nPts (show r + 1 ≤ m by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    dsimp only; rw [ffp_surf_getD_eq _ hlt]
    exact hAll _ (List.getElem_mem hlt)
  have h0 := hAt k (by omega); have h1 := hAt (k + 1) hk
  unfold ffpLoftColEntry FfpPatchPtValid ffpInPosBound ffpInBound
    ffpPatchWeightMax ffpPatchCoordBound
  by_cases hR : mode = ffpModeRuled
  · rw [ite_eq_left hR]
    have hj1 : j ≤ 1 := by
      rw [hR] at hj; unfold ffpModeRuled ffpModeCubic at hj; simp at hj; exact hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp only [↓reduceIte]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [ite_eq_right hR]
  have hW := hWOk.resolve_left hR
  have hkm : (if 0 < k then k - 1 else 0) < m := by split <;> omega
  have hkp2 : (if k + 2 < m then k + 2 else m - 1) < m := by split <;> omega
  have hm := hAt _ hkm; have h2 := hAt _ hkp2
  unfold ffpCatmullPt
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨
    j = 3 by split at hj <;> omega) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte] <;>
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

public theorem ffp_spanSeamFlags_bv (m mode k : Nat) (_hm64 : m < 2 ^ 64) (_hk : k + 1 < m) :
    let f0 : BitVec 64 := 1#64
    let f1 : BitVec 64 := if 0 < k then f0 ||| 2#64 else f0
    let f2 : BitVec 64 := if k + 2 < m then f1 ||| 4#64 else f1
    (if mode = ffpModeCubic then f2 else f0) = BitVec.ofNat 64 (ffpSpanSeamFlags m mode k) := by
  dsimp only; unfold ffpSpanSeamFlags ffpSeamClosedU ffpSeamC1VPrev ffpSeamC1VNext
  by_cases hm : mode = ffpModeCubic
  · rw [ite_eq_left hm, ite_eq_left hm]
    by_cases hk0 : 0 < k <;> by_cases hk2 : k + 2 < m <;>
      simp [hk0, hk2]
  rw [ite_eq_right hm, ite_eq_right hm]

public theorem ffp_loopSegCount_lt {nPts du : Nat} (_hn : nPts ≤ ffpMaxLoopPts)
    (hdu : du = 1 ∨ du = 3) : ffpLoopSegCount nPts du ≤ nPts := by
  unfold ffpLoopSegCount; rcases hdu with rfl | rfl
  · simp
  simp [Nat.div_le_self]

/-! ## 4. Export 12: `brep_ffp_loft_ruled_and_cubic_wp` -/

/-- 12. [EXPORT 2] WP proof for `brep_ffp_loft_ruled_and_cubic`. -/
private theorem ffp_loft_chkC {c : Int} (hcI : ffpInI64 c) :
    (((BitVec.ofInt 64 c + 1048576).toNat > (2097152 : BitVec 64).toNat) →
      ¬ ffpInBound c ffpLoftCoordBound) ∧
    (¬ ((2097152 : BitVec 64).toNat < (BitVec.ofInt 64 c + 1048576).toNat) →
      ffpInBound c ffpLoftCoordBound) := by
  have hS : (2097152 : BitVec 64) = BitVec.ofNat 64 (2 * 1048576) := rfl
  have hB : (1048576 : BitVec 64) = BitVec.ofNat 64 1048576 := rfl
  exact ⟨fun hgt => by rw [BitVec.toNat_add, hB, hS] at hgt
                       exact ffp_bv64_range_fail hcI (by decide) rfl hgt,
         fun hle => by rw [BitVec.toNat_add, hB, hS] at hle
                       exact ffp_bv64_range_ok hcI (by decide) rfl hle⟩

private theorem ffp_loft_chkW {w : Int} (hwI : ffpInI64 w) :
    (((BitVec.ofInt 64 w - 1).toNat ≥ (256 : BitVec 64).toNat) →
      ¬ ffpInPosBound w ffpLoftWeightMax) ∧
    (¬ ((256 : BitVec 64).toNat ≤ (BitVec.ofInt 64 w - 1).toNat) →
      ffpInPosBound w ffpLoftWeightMax) := by
  have h256 : (256 : BitVec 64).toNat = 256 := rfl
  have h1 : (1 : BitVec 64) = 1#64 := rfl
  refine ⟨fun hge hOk => ?_, fun hlt => ?_⟩
  · have hOk' : ffpInPosBound w ((256 : Nat) : Int) := hOk
    have := (ffp_bv64_pos_bound_iff hwI (by decide) (by decide)).mpr hOk'
    rw [h256, h1] at hge; omega
  rw [h256, h1] at hlt
  exact (ffp_bv64_pos_bound_iff (B := 256) hwI (by decide) (by decide)).mp (by omega)

private abbrev ffpLoftPatchWith (stations : List FfpRatPt3) (mSt nPts du mode k sIdx pid a : Nat) :
    FfpPatch :=
  let dv := if mode = ffpModeCubic then 3 else 1
  { degU := du, degV := dv, patchId := pid
    nKnotsU := 2 * (du + 1), nKnotsV := 2 * (dv + 1)
    seamFlags := ffpSpanSeamFlags mSt mode k, pad0 := 0, pad1 := 0
    aabb := { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0
              scaleDen := 1, pad := 0 }
    knotsU := ffpClampedKnots du, knotsV := ffpClampedKnots dv
    ctrl := ffpColCtrlPrefix stations mSt nPts du mode k sIdx a }

private theorem ffp_loft_fail_merge {dstPtr outPtr : BitVec 64} {cap cnt0 pad0 : Nat}
    {stations : List FfpRatPt3} {mSt nPts du mode k sIdx pid a : Nat}
    {R : Mem 64 → Prop} {ma1 : Mem 64}
    (hpEq : pid = k * ffpLoopSegCount nPts du + sIdx) (hpLtCap : pid < cap)
    (hPpAddr : dstPtr + BitVec.ofNat 64 pid * 768 = dstPtr + BitVec.ofNat 64 (768 * pid))
    (hm : (FfpRatPt3ArrayAt (dstPtr + BitVec.ofNat 64 pid * 768 + 256#64)
        (ffpColCtrlPrefix stations mSt nPts du mode k sIdx a) ⋆
      (FfpPatchHdrAt (dstPtr + BitVec.ofNat 64 pid * 768) du
        (if mode = ffpModeCubic then 3 else 1) pid
        (2 * (du + 1)) (2 * ((if mode = ffpModeCubic then 3 else 1) + 1))
        (ffpSpanSeamFlags mSt mode k) 0 0 ⋆
       FfpBox3At (dstPtr + BitVec.ofNat 64 pid * 768 + 64#64)
        (ffpLoftPatchWith stations mSt nPts du mode k sIdx pid a).aabb ⋆
       FfpKnotsAt (dstPtr + BitVec.ofNat 64 pid * 768 + 128#64) (ffpClampedKnots du) ⋆
       FfpKnotsAt (dstPtr + BitVec.ofNat 64 pid * 768 + 192#64)
        (ffpClampedKnots (if mode = ffpModeCubic then 3 else 1)) ⋆
       (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
        FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo stations mSt nPts du mode k sIdx) ⋆
        FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - pid - 1) ⋆ R))) ma1) :
    (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) ma1 := by
  let pt := ffpLoftPatchWith stations mSt nPts du mode k sIdx pid a
  let RestF : Mem 64 → Prop :=
    FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
    FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo stations mSt nPts du mode k sIdx) ⋆
    FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - pid - 1) ⋆ R
  obtain ⟨mPtF, mRFF, huF, hdjF, hSubF, hRFF⟩ := sep_iff.mp (by
    fperm hm : ((FfpPatchHdrAt (dstPtr + BitVec.ofNat 64 pid * 768) du
      (if mode = ffpModeCubic then 3 else 1) pid (2 * (du + 1))
      (2 * ((if mode = ffpModeCubic then 3 else 1) + 1)) (ffpSpanSeamFlags mSt mode k) 0 0 ⋆
      FfpBox3At (dstPtr + BitVec.ofNat 64 pid * 768 + 64#64) pt.aabb ⋆
      FfpKnotsAt (dstPtr + BitVec.ofNat 64 pid * 768 + 128#64) (ffpClampedKnots du) ⋆
      FfpKnotsAt (dstPtr + BitVec.ofNat 64 pid * 768 + 192#64)
        (ffpClampedKnots (if mode = ffpModeCubic then 3 else 1)) ⋆
      FfpRatPt3ArrayAt (dstPtr + BitVec.ofNat 64 pid * 768 + 256#64) pt.ctrl) ⋆ RestF) ma1)
  have hSlotP : FfpPatchSlot (dstPtr + BitVec.ofNat 64 (768 * pid)) mPtF := by
    rw [← hPpAddr]
    have hCL : pt.ctrl.length = 16 := by simp [pt, ffpColCtrlPrefix]
    exact ffp_patchAt_to_slot ⟨hCL, hSubF⟩
  have hRecomb : (FfpPatchSlot (dstPtr + BitVec.ofNat 64 (768 * pid)) ⋆ RestF) ma1 :=
    sep_iff.mpr ⟨mPtF, mRFF, huF, hdjF, hSlotP, hRFF⟩
  dsimp only [RestF] at hRecomb
  have hPeelBack : (FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo stations mSt nPts du mode k sIdx) ⋆
      FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 *
        (ffpLoftPatchesUpTo stations mSt nPts du mode k sIdx).length))
        (cap - (ffpLoftPatchesUpTo stations mSt nPts du mode k sIdx).length) ⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ R)) ma1 := by
    rw [ffpLoftPatchesUpTo_len, ← hpEq, ffp_patchSlots_peel (by omega : 0 < cap - pid),
      ffp_patch_ptr_step dstPtr pid]
    fperm hRecomb
  have hMerged := ffp_patchArrayAt_merge_slots
    (by rw [ffpLoftPatchesUpTo_len]; omega) hPeelBack
  fperm hMerged

private theorem ffp_loft_patch_valid_full {stations : List FfpRatPt3} {mSt nPts du mode k sIdx pid :
  Nat}
    (hduC : du = 1 ∨ du = 3) (hmodeOk : mode ≤ ffpModeCubic) (hmLo : 2 ≤ mSt) (hkLt : k + 1 < mSt)
    (hsLt : sIdx < ffpLoopSegCount nPts du) (hStLen : stations.length = mSt * nPts)
    (hAllStV : ∀ q ∈ stations, FfpLoftPtValid q)
    (hCubPrevA : mode = ffpModeCubic → ∀ a', a' < du + 1 →
      let rawIdx := sIdx * du + a'
      let pi := if rawIdx < nPts then rawIdx else rawIdx - nPts
      let km := if 0 < k then k - 1 else 0
      let kp2 := if k + 2 < mSt then k + 2 else mSt - 1
      1 ≤ 6 * (stations.getD (k * nPts + pi) default).w +
          (stations.getD ((k + 1) * nPts + pi) default).w -
          (stations.getD (km * nPts + pi) default).w ∧
      1 ≤ 6 * (stations.getD ((k + 1) * nPts + pi) default).w +
          (stations.getD (k * nPts + pi) default).w -
          (stations.getD (kp2 * nPts + pi) default).w) :
    FfpPatchValid (ffpLoftPatchWith stations mSt nPts du mode k sIdx pid (du + 1)) := by
  unfold FfpPatchValid; dsimp only [ffpLoftPatchWith]
  refine ⟨by rcases hduC with rfl | rfl <;> omega, by rcases hduC with rfl | rfl <;> omega,
    by split <;> omega, by split <;> omega,
    by simp [ffpClampedKnots], by simp [ffpClampedKnots],
    by simp [ffpColCtrlPrefix], fun a' j' ha' hj' => ?_⟩
  have hj3 : j' ≤ 3 := by
    have : (if mode = ffpModeCubic then 3 else 1) ≤ 3 := by split <;> omega
    omega
  change FfpPatchPtValid (ffpCtrlAt (ffpColCtrlPrefix stations mSt nPts du mode k sIdx (du +
    1)) a' j')
  unfold ffpCtrlAt
  have hIdxLt : a' * 4 + j' < 16 := by rcases hduC with rfl | rfl <;> omega
  rw [ffp_surf_getD_eq _ (by simp [ffpColCtrlPrefix]; exact hIdxLt)]
  simp only [ffpColCtrlPrefix, List.getElem_map, List.getElem_range]
  have hdiv : (a' * 4 + j') / 4 = a' := by omega
  have hmod : (a' * 4 + j') % 4 = j' := by omega
  rw [hdiv, hmod, ite_eq_left (c := a' < du + 1 ∧ j' ≤ if mode = ffpModeCubic then 3 else 1)
    ⟨by omega, hj'⟩]
  have hpiLt' : (if sIdx * du + a' < nPts then sIdx * du + a' else sIdx * du +
    a' - nPts) < nPts := by
    dsimp only [ffpLoopSegCount] at hsLt
    rcases hduC with rfl | rfl <;> simp at hsLt <;> split <;> omega
  exact ffp_loft_col_entry_valid
    (fun q hq => by
      rcases hAllStV q hq with ⟨⟨w1, w2⟩, ⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩
      unfold ffpLoftWeightMax ffpLoftCoordBound at *; omega)
    hStLen hmLo hkLt hpiLt' hj'
    (by by_cases hm0 : mode = ffpModeRuled
        · exact Or.inl hm0
        have hm1 : mode = ffpModeCubic := by unfold ffpModeRuled ffpModeCubic at *; omega
        exact Or.inr (hCubPrevA hm1 a' (by omega)))

private theorem ffp_loft_snoc_step {dstPtr outPtr : BitVec 64} {cap cnt0 pad0 : Nat}
    {stations : List FfpRatPt3} {mSt nPts du mode k sIdx pid : Nat}
    {R : Mem 64 → Prop} {mA : Mem 64}
    (hpEq : pid = k * ffpLoopSegCount nPts du + sIdx) (_hpLtCap : pid < cap)
    (hmA : (FfpPatchAt (dstPtr + BitVec.ofNat 64 (768 * pid))
        (ffpLoftPatch stations mSt nPts du mode k sIdx) ⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
       FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo stations mSt nPts du mode k sIdx) ⋆
       FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - pid - 1) ⋆ R)) mA) :
    (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
     FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo stations mSt nPts du mode k (sIdx + 1)) ⋆
     FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - (pid + 1)) ⋆ R) mA := by
  rw [ffpLoftPatchesUpTo_succ_s]
  have hLenUp : (ffpLoftPatchesUpTo stations mSt nPts du mode k sIdx).length = pid := by
    rw [ffpLoftPatchesUpTo_len, hpEq]
  rw [show cap - pid - 1 = cap - (pid + 1) by omega] at hmA
  obtain ⟨mArr, mRem, huA, hdjA, hArr, hRem⟩ := sep_iff.mp (by
    fperm hmA : ((FfpPatchArrayAt dstPtr _ ⋆
      FfpPatchAt (dstPtr + BitVec.ofNat 64 (768 * pid)) _) ⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
       FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - (pid + 1)) ⋆ R)) mA)
  rw [← hLenUp] at hArr
  have hComb := sep_iff.mpr ⟨mArr, mRem, huA, hdjA, ffp_patchArrayAt_snoc hArr, hRem⟩
  fperm hComb

private abbrev FfpLoftCubPtOk (stations : List FfpRatPt3) (mSt nPts k pi : Nat) : Prop :=
  let km := if 0 < k then k - 1 else 0
  let kp2 := if k + 2 < mSt then k + 2 else mSt - 1
  1 ≤ 6 * (stations.getD (k * nPts + pi) default).w +
      (stations.getD ((k + 1) * nPts + pi) default).w -
      (stations.getD (km * nPts + pi) default).w ∧
  1 ≤ 6 * (stations.getD ((k + 1) * nPts + pi) default).w +
      (stations.getD (k * nPts + pi) default).w -
      (stations.getD (kp2 * nPts + pi) default).w

public theorem ffp_wp_span_seam_flags {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {ml : Mem 64} {mSt mode : Nat} {kBv : BitVec 64} {J : Cont [i64]}
    (hm64 : mSt < 2 ^ 64) (hmode64 : mode < 2 ^ 64) (hkLt : kBv.toNat + 1 < mSt)
    (hJ : J (BitVec.ofNat 64 (ffpSpanSeamFlags mSt mode kBv.toNat), ()) ml) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          (Arg.var (BitVec.ofNat 64 mode), Arg.imm 1, ())⟩ fun pm =>
       Expr.jnz (Arg.var pm.1)
         (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun ps1 =>
            Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun ps2 =>
              Expr.jump J (Arg.var ps2.1, ())) Blocks.nil) fun J2 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var kBv, Arg.imm 2, ())⟩ fun pk2 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
              (Arg.var pk2.1, Arg.var (BitVec.ofNat 64 mSt), ())⟩ fun plt =>
            Expr.jnz (Arg.var plt.1)
              (Expr.let_ ⟨OpCode.or i64,
                 (Arg.var ps1.1, Arg.imm 4, ())⟩ fun po2 =>
               Expr.jump J2.1 (Arg.var po2.1, ()))
              (Expr.jump J2.1 (Arg.var ps1.1, ()))) Blocks.nil) fun J1 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
            (Arg.var kBv, Arg.imm 0, ())⟩ fun pgt =>
          Expr.jnz (Arg.var pgt.1)
            (Expr.let_ ⟨OpCode.or i64,
               (Arg.imm 1, Arg.imm 2, ())⟩ fun po1 =>
             Expr.jump J1.1 (Arg.var po1.1, ()))
            (Expr.jump J1.1 (Arg.imm 1, ())))
         (Expr.jump J (Arg.imm 1, ()))) ml := by
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  apply ffp_wp_jnz_eq
  · intro hMode1'; dsimp only [Arg.val] at hMode1'
    have hMode1 : mode = ffpModeCubic := by
      have := congrArg BitVec.toNat hMode1'; rw [ffp_bv64_ofNat_toNat hmode64, h1N] at this
      exact this
    apply ffp_wp_join_id (ts := [i64]) (P := fun (sf1, ()) ml' =>
      ml = ml' ∧ sf1 = if 0 < kBv.toNat then (1#64 : BitVec 64) ||| 2#64 else 1#64)
    · rintro ⟨sf1, ⟨⟩⟩ ml' ⟨rfl, rfl⟩
      apply ffp_wp_join_id (ts := [i64]) (P := fun (sf2, ()) ml'' =>
        ml = ml'' ∧ sf2 = BitVec.ofNat 64 (ffpSpanSeamFlags mSt mode kBv.toNat))
      · rintro ⟨sf2, ⟨⟩⟩ ml'' ⟨rfl, rfl⟩; exact hJ
      intro J2 hJ2; apply ffp_wp_add_vi; apply ffp_wp_jnz_ult
      · intro hlt2'; dsimp only [Arg.val] at hlt2'
        have hlt2 : kBv.toNat + 2 < mSt := by
          rw [BitVec.toNat_add, h2N, Nat.mod_eq_of_lt (by omega),
            ffp_bv64_ofNat_toNat hm64] at hlt2'; exact hlt2'
        apply ffp_wp_or_vi; apply hJ2 _ ml; refine ⟨rfl, ?_⟩
        have hb := ffp_spanSeamFlags_bv mSt mode kBv.toNat hm64 hkLt
        dsimp only [vals, Arg.val] at hb ⊢; rw [ite_eq_left hMode1, ite_eq_left hlt2] at hb
        exact hb
      intro hnl2'; dsimp only [Arg.val] at hnl2'
      have hnl2 : ¬ kBv.toNat + 2 < mSt := by
        rw [BitVec.toNat_add, h2N, Nat.mod_eq_of_lt (by omega),
          ffp_bv64_ofNat_toNat hm64] at hnl2'; exact hnl2'
      apply hJ2 _ ml; refine ⟨rfl, ?_⟩
      have hb := ffp_spanSeamFlags_bv mSt mode kBv.toNat hm64 hkLt
      dsimp only [vals, Arg.val] at hb ⊢; rw [ite_eq_left hMode1, ite_eq_right hnl2] at hb
      exact hb
    intro J1 hJ1; apply ffp_wp_jnz_ugt
    · intro hgt0'; dsimp only [Arg.val] at hgt0'; rw [h0N] at hgt0'
      apply ffp_wp_or_vi; apply hJ1 _ ml; refine ⟨rfl, ?_⟩
      dsimp only [vals, Arg.val]; rw [ite_eq_left hgt0']; rfl
    intro hng0'; dsimp only [Arg.val] at hng0'; rw [h0N] at hng0'
    apply hJ1 _ ml; refine ⟨rfl, ?_⟩
    dsimp only [vals, Arg.val]; rw [ite_eq_right hng0']; rfl
  intro hModeNe1'; dsimp only [Arg.val] at hModeNe1'
  have hMode0 : mode ≠ ffpModeCubic := fun heq => hModeNe1' (by rw [heq]; rfl)
  have hb := ffp_spanSeamFlags_bv mSt mode kBv.toNat hm64 hkLt
  dsimp only at hb; rw [ite_eq_right hMode0] at hb
  dsimp only [wp, vals, Arg.val]; rw [show (1 : BitVec 64) = 1#64 from rfl, hb]; exact hJ

public theorem ffp_wp_mode_dv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {mode : Nat} {J : Cont [i64]} (hmode64 : mode < 2 ^ 64)
    (hJ : J (BitVec.ofNat 64 (if mode = ffpModeCubic then 3 else 1), ()) m) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          (Arg.var (BitVec.ofNat 64 mode), Arg.imm 1, ())⟩ fun pm =>
       Expr.jnz (Arg.var pm.1) (Expr.jump J (Arg.imm 3, ())) (Expr.jump J (Arg.imm 1, ()))) m := by
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  apply ffp_wp_jnz_eq
  · intro hMode1'; dsimp only [Arg.val] at hMode1'
    have hMode1 : mode = ffpModeCubic := by
      have := congrArg BitVec.toNat hMode1'; rw [ffp_bv64_ofNat_toNat hmode64, h1N] at this
      exact this
    dsimp only [wp, vals, Arg.val]; rw [ite_eq_left hMode1] at hJ; exact hJ
  intro hModeNe1'; dsimp only [Arg.val] at hModeNe1'
  have hModeNe1 : mode ≠ ffpModeCubic := fun heq => hModeNe1' (by rw [heq]; rfl)
  dsimp only [wp, vals, Arg.val]; rw [ite_eq_right hModeNe1] at hJ; exact hJ

public theorem ffp_wp_loop_nsegs {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {du nPts : Nat} {J : Cont [i64]}
    (hdu64 : du < 2 ^ 64) (hn64 : nPts < 2 ^ 64)
    (hFail : (du = 3 ∧ nPts % 3 ≠ 0) → Q (6#64, ()) m)
    (hJ : (du = 3 → nPts % 3 = 0) → J (BitVec.ofNat 64 (ffpLoopSegCount nPts du), ()) m) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          (Arg.var (BitVec.ofNat 64 du), Arg.imm 3, ())⟩ fun p3 =>
       Expr.jnz (Arg.var p3.1)
         (Expr.let_ ⟨OpCode.urem 64,
             (Arg.var (BitVec.ofNat 64 nPts), Arg.imm 3, ())⟩ fun pr =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
             (Arg.var pr.1, Arg.imm 0, ())⟩ fun pne =>
          Expr.jnz (Arg.var pne.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ ⟨OpCode.udiv 64,
                (Arg.var (BitVec.ofNat 64 nPts), Arg.imm 3, ())⟩ fun pq =>
             Expr.jump J (Arg.var pq.1, ())))
         (Expr.jump J (Arg.var (BitVec.ofNat 64 nPts), ()))) m := by
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h3N : (3 : BitVec 64).toNat = 3 := rfl
  apply ffp_wp_jnz_eq
  · intro hdu3'; dsimp only [Arg.val] at hdu3'
    have hdu3 : du = 3 := by
      have := congrArg BitVec.toNat hdu3'; rw [ffp_bv64_ofNat_toNat hdu64, h3N] at this; exact this
    apply ffp_wp_urem_vi (by decide); apply ffp_wp_jnz_ne
    · intro hRemNe0; dsimp only [Arg.val] at hRemNe0
      have hModNe : nPts % 3 ≠ 0 := fun h0 => hRemNe0 (by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_umod, ffp_bv64_ofNat_toNat hn64, h3N, h0]; rfl)
      exact hFail ⟨hdu3, hModNe⟩
    intro hRemEq0; dsimp only [Arg.val] at hRemEq0
    have hMod0 : nPts % 3 = 0 := by
      have := congrArg BitVec.toNat hRemEq0
      rw [BitVec.toNat_umod, ffp_bv64_ofNat_toNat hn64, h3N, h0N] at this; exact this
    apply ffp_wp_udiv_vi (by decide)
    have hEq : BitVec.ofNat 64 nPts / 3 = BitVec.ofNat 64 (ffpLoopSegCount nPts du) := by
      unfold ffpLoopSegCount; rw [ite_eq_left hdu3]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, ffp_bv64_ofNat_toNat hn64, h3N, ffp_bv64_ofNat_toNat (by omega)]
    simpa only [wp, vals, Arg.val, hEq] using hJ (fun _ => hMod0)
  intro hduNe3'; dsimp only [Arg.val] at hduNe3'
  have hduNe3 : du ≠ 3 := fun heq => hduNe3' (by rw [heq]; rfl)
  have hEq : BitVec.ofNat 64 nPts = BitVec.ofNat 64 (ffpLoopSegCount nPts du) := by
    unfold ffpLoopSegCount; rw [ite_eq_right hduNe3]
  simpa only [wp, vals, Arg.val, hEq] using hJ (fun h => absurd h hduNe3)

public theorem ffp_wp_check_du13 {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {du : Nat} {J : Cont []} (hdu64 : du < 2 ^ 64)
    (hFail : (du ≠ 1 ∧ du ≠ 3) → Q (6#64, ()) m)
    (hJ : (du = 1 ∨ du = 3) → J () m) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
          (Arg.var (BitVec.ofNat 64 du), Arg.imm 1, ())⟩ fun p1 =>
       Expr.jnz (Arg.var p1.1)
         (Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
             (Arg.var (BitVec.ofNat 64 du), Arg.imm 3, ())⟩ fun p3 =>
          Expr.jnz (Arg.var p3.1) (Expr.ret (Arg.imm 6, ())) (Expr.jump J ()))
         (Expr.jump J ())) m := by
  have h1N : (1 : BitVec 64).toNat = 1 := rfl; have h3N : (3 : BitVec 64).toNat = 3 := rfl
  apply ffp_wp_jnz_ne
  · intro hNe1; dsimp only [Arg.val] at hNe1; apply ffp_wp_jnz_ne
    · intro hNe3; dsimp only [Arg.val] at hNe3
      exact hFail ⟨fun h1 => hNe1 (by rw [h1]; rfl), fun h3 => hNe3 (by rw [h3]; rfl)⟩
    intro hEq3; dsimp only [Arg.val] at hEq3
    have h3 : du = 3 := by
      have := congrArg BitVec.toNat hEq3; rw [ffp_bv64_ofNat_toNat hdu64, h3N] at this; exact this
    exact hJ (Or.inr h3)
  intro hEq1; dsimp only [Arg.val] at hEq1
  have h1 : du = 1 := by
    have := congrArg BitVec.toNat hEq1; rw [ffp_bv64_ofNat_toNat hdu64, h1N] at this; exact this
  exact hJ (Or.inl h1)

public theorem ffp_wp_wrap_pi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {ma : Mem 64} {rawIdx nPts : Nat} {J : Cont [i64]}
    (hraw64 : rawIdx < 2 ^ 64) (hn64 : nPts < 2 ^ 64)
    (hJ : J (BitVec.ofNat 64 (if rawIdx < nPts then rawIdx else rawIdx - nPts), ()) ma) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
          (Arg.var (BitVec.ofNat 64 rawIdx), Arg.var (BitVec.ofNat 64 nPts), ())⟩ fun pg =>
       Expr.jnz (Arg.var pg.1)
         (Expr.let_ ⟨OpCode.sub i64,
             (Arg.var (BitVec.ofNat 64 rawIdx), Arg.var (BitVec.ofNat 64 nPts), ())⟩
            fun pd => Expr.jump J (Arg.var pd.1, ()))
         (Expr.jump J (Arg.var (BitVec.ofNat 64 rawIdx), ()))) ma := by
  apply ffp_wp_jnz_uge
  · intro hGe; dsimp only [Arg.val] at hGe
    rw [ffp_bv64_ofNat_toNat hraw64, ffp_bv64_ofNat_toNat hn64] at hGe
    apply ffp_wp_sub_vv
    have hEq : BitVec.ofNat 64 rawIdx - BitVec.ofNat 64 nPts =
        BitVec.ofNat 64 (if rawIdx < nPts then rawIdx else rawIdx - nPts) := by
      rw [ite_eq_right (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, ffp_bv64_ofNat_toNat hraw64, ffp_bv64_ofNat_toNat hn64,
        ffp_bv64_ofNat_toNat (by omega)]; omega
    simpa only [wp, vals, Arg.val, hEq] using hJ
  intro hLt; dsimp only [Arg.val] at hLt
  rw [ffp_bv64_ofNat_toNat hraw64, ffp_bv64_ofNat_toNat hn64] at hLt
  simpa only [wp, vals, Arg.val, ite_eq_left (by omega : rawIdx < nPts)] using hJ

private theorem ffp_loft_k_cub_step {stations : List FfpRatPt3} {mSt nPts du k ptIdx : Nat}
    (hduC : du = 1 ∨ du = 3) (hMod3 : du = 3 → nPts % 3 = 0) (hpi' : ptIdx < nPts)
    (hCubPrevS : ∀ s' a', s' < ffpLoopSegCount nPts du → a' ≤ du →
      let rawIdx := s' * du + a'
      FfpLoftCubPtOk stations mSt nPts k (if rawIdx < nPts then rawIdx else rawIdx - nPts)) :
    FfpLoftCubPtOk stations mSt nPts k ptIdx := by
  have hDivLt : ptIdx / du < ffpLoopSegCount nPts du := by
    dsimp only [ffpLoopSegCount]; rcases hduC with rfl | rfl <;> simp <;> omega
  have hModLe : ptIdx % du ≤ du := by rcases hduC with rfl | rfl <;> omega
  have hRec := hCubPrevS (ptIdx / du) (ptIdx % du) hDivLt hModLe
  have hRawEq : ptIdx / du * du + ptIdx % du = ptIdx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod ptIdx du
  simpa only [hRawEq, hpi', ↓reduceIte] using hRec

private theorem ffp_loft_ctrl_split {dstPtr pBv : BitVec 64} {stations : List FfpRatPt3}
    {mSt nPts du mode k sIdx a : Nat} {RestF : Mem 64 → Prop} {ma : Mem 64}
    (hma : (FfpPatchAt (dstPtr + pBv * 768)
        (ffpLoftPatchWith stations mSt nPts du mode k sIdx pBv.toNat a) ⋆ RestF) ma) :
    let dv := if mode = ffpModeCubic then 3 else 1
    (FfpRatPt3ArrayAt (dstPtr + pBv * 768 + 256#64)
       (ffpColCtrlPrefix stations mSt nPts du mode k sIdx a) ⋆
     (FfpPatchHdrAt (dstPtr + pBv * 768) du dv pBv.toNat (2 * (du + 1)) (2 * (dv + 1))
        (ffpSpanSeamFlags mSt mode k) 0 0 ⋆
      FfpBox3At (dstPtr + pBv * 768 + 64#64)
        (ffpLoftPatchWith stations mSt nPts du mode k sIdx pBv.toNat a).aabb ⋆
      FfpKnotsAt (dstPtr + pBv * 768 + 128#64) (ffpClampedKnots du) ⋆
      FfpKnotsAt (dstPtr + pBv * 768 + 192#64) (ffpClampedKnots dv) ⋆ RestF)) ma :=
  by
  obtain ⟨mP0, mRF, hu0, hdj0, ⟨_, hSub0⟩, hRF⟩ := sep_iff.mp hma
  have h1 := sep_iff.mpr ⟨mP0, mRF, hu0, hdj0, hSub0, hRF⟩
  dsimp only [ffpLoftPatchWith] at h1 ⊢; fperm h1

private theorem ffp_loft_ctrl_recomb {dstPtr pBv : BitVec 64} {stations : List FfpRatPt3}
    {mSt nPts du mode k sIdx a : Nat} {RestF : Mem 64 → Prop} {ma1 : Mem 64}
    (hm :
      let dv := if mode = ffpModeCubic then 3 else 1
      (FfpRatPt3ArrayAt (dstPtr + pBv * 768 + 256#64)
         (ffpColCtrlPrefix stations mSt nPts du mode k sIdx (a + 1)) ⋆
       (FfpPatchHdrAt (dstPtr + pBv * 768) du dv pBv.toNat (2 * (du + 1)) (2 * (dv + 1))
          (ffpSpanSeamFlags mSt mode k) 0 0 ⋆
        FfpBox3At (dstPtr + pBv * 768 + 64#64)
          (ffpLoftPatchWith stations mSt nPts du mode k sIdx pBv.toNat a).aabb ⋆
        FfpKnotsAt (dstPtr + pBv * 768 + 128#64) (ffpClampedKnots du) ⋆
        FfpKnotsAt (dstPtr + pBv * 768 + 192#64) (ffpClampedKnots dv) ⋆
        RestF)) ma1) :
    (FfpPatchAt (dstPtr + pBv * 768)
      (ffpLoftPatchWith stations mSt nPts du mode k sIdx pBv.toNat (a + 1)) ⋆ RestF) ma1 := by
  obtain ⟨mP', mRF', hu', hdj', hSub', hRF'⟩ := sep_iff.mp (by
    dsimp only [ffpLoftPatchWith] at hm ⊢
    fperm hm : ((FfpPatchHdrAt (dstPtr + pBv * 768) du _ pBv.toNat _ _ _ 0 0 ⋆
      FfpBox3At (dstPtr + pBv * 768 + 64#64) _ ⋆
      FfpKnotsAt (dstPtr + pBv * 768 + 128#64) _ ⋆
      FfpKnotsAt (dstPtr + pBv * 768 + 192#64) _ ⋆
      FfpRatPt3ArrayAt (dstPtr + pBv * 768 + 256#64) _) ⋆ RestF) ma1)
  exact sep_iff.mpr ⟨mP', mRF', hu', hdj', ⟨by simp [ffpColCtrlPrefix], hSub'⟩, hRF'⟩

public theorem ffp_sep_pull_r {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G ⋆ R)) m) :
    ((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) ⋆ R) m := by
  fperm h

#assert_std3 ffp_wp_call1_v
#assert_std3 ffp_wp_call4_vvvv
#assert_std3 ffp_wp_call5_vvvvv
#assert_std3 ffp_wp_call5_viivi
#assert_std3 ffp_wp_while_id
#assert_std3 ffp_wp_join_id
#assert_std3 ffp_wp_udiv_vi
#assert_std3 ffp_wp_urem_vi
#assert_std3 ffp_wp_sext32_imm
#assert_std3 ffp_wp_or_vi
#assert_std3 ffp_extrudeInRoAt_frame
#assert_std3 ffp_frameRoAt_frame
#assert_std3 ffp_bezier2DSegRoArrayAt_frame
#assert_std3 ffp_patchBufAt_unpack
#assert_std3 ffp_patchBufAt_store_count
#assert_std3 ffp_patchAt_to_slot
#assert_std3 ffp_patchArrayAt_to_slots
#assert_std3 ffp_patchSlots_append
#assert_std3 ffp_patchArrayAt_snoc
#assert_std3 ffp_patchArrayAt_merge_slots
#assert_std3 ffp_patchSlots_peel
#assert_std3 ffp_patch_ptr_step
#assert_std3 ffp_patch_ptr_mul
#assert_std3 ffpLoftPatchesUpTo
#assert_std3 ffpLoftPatchesUpTo_zero
#assert_std3 ffpLoftPatchesUpTo_len
#assert_std3 ffpLoftPatchesUpTo_succ_s
#assert_std3 ffpLoftPatchesUpTo_succ_k
#assert_std3 ffpLoftPatchesUpTo_full
#assert_std3 ffpColCtrlPrefix
#assert_std3 ffpColCtrlPrefix_zero
#assert_std3 ffpColCtrlPrefix_step
#assert_std3 ffpColCtrlPrefix_full
#assert_std3 ffp_loft_col_entry_valid
#assert_std3 ffp_spanSeamFlags_bv
#assert_std3 ffp_loopSegCount_lt
#assert_std3 ffp_wp_span_seam_flags
#assert_std3 ffp_wp_mode_dv
#assert_std3 ffp_wp_loop_nsegs
#assert_std3 ffp_wp_check_du13
#assert_std3 ffp_wp_wrap_pi
#assert_std3 ffp_sep_pull_r

public theorem brep_ffp_loft_ruled_and_cubic_wp (Γ : Env)
    (hInit : Γ.Has "brep_ffp_init_patch_meta" brepFfpInitPatchMetaSpec)
    (hCol : Γ.Has "brep_ffp_write_loft_col" brepFfpWriteLoftColSpec)
    (hAabb : Γ.Has "brep_ffp_compute_patch_aabb" brepFfpComputePatchAabbSpec) :
    ∀ xs m Q X, brepFfpLoftRuledAndCubicSpec xs m Q X →
      Func.wp Γ brep_ffp_loft_ruled_and_cubic.body xs m Q X := by
  dsimp only [brep_ffp_loft_ruled_and_cubic]
  rintro ⟨inpPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨stPtr, dstPtr, stations, mSt, nPts, du, mode, pad, cap, cnt0, pad0, R,
     hStLen, hm, hRoR, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hInRo := ffp_loftInRoAt_frame hm (fun mR hr => (hRoR mR hr).1)
  have hStRo := ffp_ratPt3RoArrayAt_frame hm (fun mR hr => (hRoR mR hr).2)
  obtain ⟨hcap64, hcnt64, hpad64, ldstPtr, lcap⟩ :=
    ffp_patchBufAt_unpack (by fperm hm : (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ _) m)
  have hMem : FfpHoldQ ((FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆
    R) m) := ⟨hm⟩
  rcases hInRo with ⟨hm64, hn64, hdu64, hmode64, hpadIn64, lstPtr, lm, ln, ldu, lmode, _⟩
  have hFail6 : ¬ (FfpLoftValid stations mSt nPts du mode ∧ (mSt - 1) * ffpLoopSegCount nPts du ≤
      cap) → Q (6#64, ()) m := fun hNot => hQ.val 6#64 m (Or.inr (Or.inr rfl)) (ffp_fail6_iff hNot)
        (fun h => absurd h (by decide)) (fun _ => ⟨cnt0, hMem.val⟩)
  have hFail5 : ¬ (FfpLoftValid stations mSt nPts du mode ∧ (mSt - 1) * ffpLoopSegCount nPts du ≤
      cap) → Q (5#64, ()) m := fun hNot => hQ.val 5#64 m (Or.inr (Or.inl rfl)) (ffp_fail5_iff hNot)
        (fun h => absurd h (by decide)) (fun _ => ⟨cnt0, hMem.val⟩)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h3N : (3 : BitVec 64).toNat = 3 := rfl
  have h64N : (64 : BitVec 64).toNat = 64 := rfl; have h192N : (192 : BitVec 64).toNat = 192 := rfl
  apply ffp_wp_add_vi; apply ffp_wp_load64 lm; apply ffp_wp_add_vi; apply ffp_wp_load64 ln
  apply ffp_wp_add_vi; apply ffp_wp_load64 ldu; apply ffp_wp_add_vi; apply ffp_wp_load64 lmode
  apply ffp_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hm64, h2N] at h
    exact hFail6 (fun ⟨hv, _⟩ => by have := hv.1; omega)
  intro hm2'; dsimp only [Arg.val] at hm2'; rw [ffp_bv64_ofNat_toNat hm64, h2N] at hm2'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hm64, h64N] at h
    exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.1; unfold ffpMaxStations at this; omega)
  intro hmMax'; dsimp only [Arg.val] at hmMax'; rw [ffp_bv64_ofNat_toNat hm64, h64N] at hmMax'
  have hmLo : 2 ≤ mSt := by omega
  have hmHi : mSt ≤ ffpMaxStations := by unfold ffpMaxStations; omega
  apply ffp_wp_join_id (ts := []) (P := fun () m' => m = m' ∧ (du = 1 ∨ du = 3))
  · rintro ⟨⟩ m' ⟨rfl, hduC⟩
    apply ffp_wp_jnz_ugt
    · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hmode64, h1N] at h
      exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.2.2.1; unfold ffpModeCubic at this; omega)
    intro hmodeOk'; dsimp only [Arg.val] at hmodeOk'
    rw [ffp_bv64_ofNat_toNat hmode64, h1N] at hmodeOk'
    have hmodeOk : mode ≤ ffpModeCubic := by unfold ffpModeCubic; omega
    apply ffp_wp_jnz_ult
    · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hn64, h3N] at h
      exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.2.2.2.1; omega)
    intro hn3'; dsimp only [Arg.val] at hn3'; rw [ffp_bv64_ofNat_toNat hn64, h3N] at hn3'
    apply ffp_wp_jnz_ugt
    · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hn64, h192N] at h
      exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.2.2.2.2.1; unfold ffpMaxLoopPts at this; omega)
    intro hnMax'; dsimp only [Arg.val] at hnMax'; rw [ffp_bv64_ofNat_toNat hn64, h192N] at hnMax'
    have hnLo : 3 ≤ nPts := by omega
    have hnHi : nPts ≤ ffpMaxLoopPts := by unfold ffpMaxLoopPts; omega
    have hmB64 : mSt ≤ 64 := hmHi; have hnB192 : nPts ≤ 192 := hnHi
    let nSegs := ffpLoopSegCount nPts du
    have hnSegsLe : nSegs ≤ nPts := ffp_loopSegCount_lt hnHi hduC
    have hTotInB : mSt * nPts ≤ 64 * 192 := Nat.mul_le_mul hmB64 hnB192
    have hTotPatB : (mSt - 1) * nSegs ≤ 64 * 192 := Nat.mul_le_mul (by omega) (by omega)
    -- Join for n_segs
    apply ffp_wp_join_id (ts := [i64])
      (P := fun (nSegsBv, ()) m' => m = m' ∧ (du = 3 → nPts % 3 = 0) ∧
        nSegsBv = BitVec.ofNat 64 nSegs)
    · rintro ⟨nSegsBv, ⟨⟩⟩ m' ⟨rfl, hMod3, rfl⟩
      have hTotPatchesBv : (BitVec.ofNat 64 mSt - 1) * BitVec.ofNat 64 nSegs =
          BitVec.ofNat 64 ((mSt - 1) * nSegs) := by
        apply BitVec.eq_of_toNat_eq
        have hsub : (2 ^ 64 - 1 + mSt) % 2 ^ 64 = mSt - 1 := by omega
        rw [BitVec.toNat_mul, BitVec.toNat_sub, ffp_bv64_ofNat_toNat hm64, h1N,
          ffp_bv64_ofNat_toNat (by omega), hsub,
          Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]
      apply ffp_wp_sub_vi; apply ffp_wp_mul_vv
      apply ffp_wp_add_vi; apply ffp_wp_load64 lcap
      rw [hTotPatchesBv]
      apply ffp_wp_jnz_ult
      · intro hCapBad; dsimp only [Arg.val] at hCapBad
        rw [ffp_bv64_ofNat_toNat hcap64, ffp_bv64_ofNat_toNat (by omega)] at hCapBad
        exact hFail5 (fun ⟨_, hle⟩ => by dsimp only [nSegs] at hCapBad; omega)
      intro hCapOk'; dsimp only [Arg.val] at hCapOk'
      rw [ffp_bv64_ofNat_toNat hcap64, ffp_bv64_ofNat_toNat (by omega)] at hCapOk'
      have hCapOk : (mSt - 1) * nSegs ≤ cap := by omega
      apply ffp_wp_load64 lstPtr
      apply ffp_wp_mul_vv
      have hTotInBv : BitVec.ofNat 64 mSt * BitVec.ofNat 64 nPts =
          BitVec.ofNat 64 (mSt * nPts) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, ffp_bv64_ofNat_toNat hm64, ffp_bv64_ofNat_toNat hn64,
          Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]
      rw [hTotInBv]
      -- Validation loop v < m * n_pts
      let ValInv : Tup Val [i64] → Mem 64 → Prop := fun (vBv, ()) m' =>
        m = m' ∧ vBv.toNat ≤ mSt * nPts ∧
        (∀ (j : Nat) (hjs : j < stations.length), j < vBv.toNat → FfpLoftPtValid (stations[j]'hjs))
      let ValRank : Tup Val [i64] → Nat := fun (vBv, ()) => mSt * nPts - vBv.toNat
      apply ffp_wp_while_id ValRank ValInv
      · intro J hJ; exact hJ _ m ⟨rfl, by simp, fun _ _ hj => by simp at hj⟩
      rintro Jv ⟨vBv, ⟨⟩⟩ m' ⟨rfl, hvLe, hPrevV⟩ hJv
      apply ffp_wp_jnz_ult
      · intro hvLt'; dsimp only [Arg.val] at hvLt'
        rw [ffp_bv64_ofNat_toNat (by omega)] at hvLt'
        have hvLtS : vBv.toNat < stations.length := by omega
        let q := stations[vBv.toNat]'hvLtS
        rcases hStRo.2 vBv.toNat hvLtS with ⟨hqI, lwx, lwy, lwz, lw⟩
        have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c
          := fun _ _ _ h => congrArg (· + _) h
        have hVAddr : stPtr + vBv * 32 = stPtr + BitVec.ofNat 64 (32 * vBv.toNat) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          have h32 : (32 : BitVec 64).toNat = 32 := rfl
          rw [BitVec.toNat_mul, h32, Nat.mod_eq_of_lt (by omega),
            ffp_bv64_ofNat_toNat (by omega)]; omega
        have hMemQ : q ∈ stations := List.getElem_mem hvLtS
        apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
        apply ffp_wp_load64_at (hOff _ _ 24#64 hVAddr) lw; apply ffp_wp_sub_vi
        apply ffp_wp_jnz_uge
        · intro hBad
          exact hFail6 (fun ⟨hv,
            _⟩ => (ffp_loft_chkW hqI.2.2.2).1 hBad (hv.2.2.2.2.2.2.2.2.1 q hMemQ).1)
        intro hwOk'; have hwOk := (ffp_loft_chkW hqI.2.2.2).2 hwOk'
        apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hVAddr lwx
        apply ffp_wp_add_vi; apply ffp_wp_jnz_ugt
        · intro hBad
          exact hFail6 (fun ⟨hv,
            _⟩ => (ffp_loft_chkC hqI.1).1 hBad (hv.2.2.2.2.2.2.2.2.1 q hMemQ).2.1)
        intro hxOk'; have hxOk := (ffp_loft_chkC hqI.1).2 hxOk'
        apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
        apply ffp_wp_load64_at (hOff _ _ 8#64 hVAddr) lwy; apply ffp_wp_add_vi
        apply ffp_wp_jnz_ugt
        · intro hBad
          exact hFail6 (fun ⟨hv,
            _⟩ => (ffp_loft_chkC hqI.2.1).1 hBad (hv.2.2.2.2.2.2.2.2.1 q hMemQ).2.2.1)
        intro hyOk'; have hyOk := (ffp_loft_chkC hqI.2.1).2 hyOk'
        apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
        apply ffp_wp_load64_at (hOff _ _ 16#64 hVAddr) lwz; apply ffp_wp_add_vi
        apply ffp_wp_jnz_ugt
        · intro hBad
          exact hFail6 (fun ⟨hv,
            _⟩ => (ffp_loft_chkC hqI.2.2.1).1 hBad (hv.2.2.2.2.2.2.2.2.1 q hMemQ).2.2.2)
        intro hzOk'; have hzOk := (ffp_loft_chkC hqI.2.2.1).2 hzOk'
        apply ffp_wp_add_vi
        have hv1 : (vBv + 1).toNat = vBv.toNat + 1 := by
          rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
        refine hJv _ m (by dsimp only [ValRank, vals, Arg.val]; omega)
          ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun j hjs hj => ?_⟩
        dsimp only [vals, Arg.val] at hj
        by_cases hlt : j < vBv.toNat
        · exact hPrevV j hjs hlt
        have heq : j = vBv.toNat := by omega
        subst heq; exact ⟨hwOk, hxOk, hyOk, hzOk⟩
      intro hvDone; dsimp only [Arg.val] at hvDone
      rw [ffp_bv64_ofNat_toNat (by omega)] at hvDone
      have hAllStV : ∀ q ∈ stations, FfpLoftPtValid q := fun q hq => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        exact hPrevV j hj (by omega)
      let dv := if mode = ffpModeCubic then 3 else 1
      -- Join for dv
      apply ffp_wp_join_id (ts := [i64])
        (P := fun (dvBv, ()) m' => m = m' ∧ dvBv = BitVec.ofNat 64 dv)
      · rintro ⟨dvBv, ⟨⟩⟩ m' ⟨rfl, rfl⟩
        apply ffp_wp_load64 ldstPtr
        -- Outer loop (pid, k)
        let KInv : Tup Val [i64, i64] → Mem 64 → Prop := fun (pidBv, kBv, ()) ml =>
          kBv.toNat ≤ mSt - 1 ∧ pidBv.toNat = kBv.toNat * nSegs ∧
          (mode = ffpModeCubic → ∀ k' ptIdx, k' < kBv.toNat → ptIdx < nPts →
            FfpLoftCubPtOk stations mSt nPts k' ptIdx) ∧
          (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
           FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo stations mSt nPts du mode kBv.toNat 0) ⋆
           FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * pidBv.toNat)) (cap - pidBv.toNat) ⋆
           R) ml
        let KRank : Tup Val [i64, i64] → Nat := fun (_, kBv, ()) => mSt - 1 - kBv.toNat
        apply ffp_wp_while_id KRank KInv
        · intro J hJ
          exact hJ _ m ⟨by simp, by simp, fun _ _ _ hk' => by simp at hk', by
            dsimp only [vals, Arg.val]; rw [h0N]
            simp only [ffpLoftPatchesUpTo_zero, FfpPatchArrayAt, Nat.mul_zero,
              BitVec.add_zero, Nat.sub_zero, sep_emp]
            exact hMem.val⟩
        rintro Jk ⟨pidBv, kBv, ⟨⟩⟩ ml ⟨hkLe, hpidEq, hCubPrevK, hml⟩ hJk
        apply ffp_wp_add_vi; apply ffp_wp_jnz_ult
        · intro hkLt'
          dsimp only [Arg.val] at hkLt'
          have hkLt : kBv.toNat + 1 < mSt := by
            rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega),
              ffp_bv64_ofNat_toNat hm64] at hkLt'; exact hkLt'
          -- Join for sflags
          apply ffp_wp_join_id (ts := [i64])
            (P := fun (sfBv, ()) ml' => ml = ml' ∧
              sfBv = BitVec.ofNat 64 (ffpSpanSeamFlags mSt mode kBv.toNat))
          · rintro ⟨sfBv, ⟨⟩⟩ ml' ⟨rfl, rfl⟩
            -- Middle loop (pid, s_idx)
            let SInv : Tup Val [i64, i64] → Mem 64 → Prop := fun (pBv, sBv, ()) ms =>
              sBv.toNat ≤ nSegs ∧ pBv.toNat = kBv.toNat * nSegs + sBv.toNat ∧
              (mode = ffpModeCubic → ∀ s' a', s' < sBv.toNat → a' ≤ du →
                let rawIdx := s' * du + a'
                FfpLoftCubPtOk stations mSt nPts kBv.toNat
                  (if rawIdx < nPts then rawIdx else rawIdx - nPts)) ∧
              (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
               FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo stations mSt nPts du mode kBv.toNat
                 sBv.toNat) ⋆
               FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * pBv.toNat)) (cap - pBv.toNat) ⋆
               R) ms
            let SRank : Tup Val [i64, i64] → Nat := fun (_, sBv, ()) => nSegs - sBv.toNat
            apply ffp_wp_while_id SRank SInv
            · intro J hJ
              exact hJ _ ml ⟨by simp, by dsimp only [vals, Arg.val]; rw [h0N]; omega,
                fun _ _ _ hs' => by simp at hs',
                by dsimp only [vals, Arg.val]; rw [h0N]; exact hml⟩
            rintro Js ⟨pBv, sBv, ⟨⟩⟩ ms ⟨hsLe, hpEq, hCubPrevS, hms⟩ hJs
            apply ffp_wp_jnz_ult
            · intro hsLt'; dsimp only [Arg.val] at hsLt'
              rw [ffp_bv64_ofNat_toNat (by omega)] at hsLt'
              have hpLtTot : pBv.toNat < (mSt - 1) * nSegs := by
                have h1 : (kBv.toNat + 1) * nSegs ≤ (mSt - 1) * nSegs :=
                  Nat.mul_le_mul_right nSegs (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have hpLtCap : pBv.toNat < cap := by omega
              have hPpAddr : dstPtr + pBv * 768 =
                  dstPtr + BitVec.ofNat 64 (768 * pBv.toNat) := by
                have := ffp_patch_ptr_mul dstPtr (k := pBv.toNat) (by omega)
                rwa [BitVec.ofNat_toNat] at this
              rw [ffp_patchSlots_peel (by omega : 0 < cap - pBv.toNat),
                ffp_patch_ptr_step dstPtr pBv.toNat] at hms
              let RestF : Mem 64 → Prop :=
                FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
                FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo stations mSt nPts du mode kBv.toNat
                  sBv.toNat) ⋆
                FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pBv.toNat + 1)))
                  (cap - pBv.toNat - 1) ⋆ R
              apply ffp_wp_mul_vi; apply ffp_wp_add_vv
              apply ffp_wp_call5_vvvvv hInit
              refine ⟨RestF,
                by rw [ffp_bv64_ofNat_toNat hdu64]; rcases hduC with rfl | rfl <;> omega,
                by rw [ffp_bv64_ofNat_toNat hdu64]; rcases hduC with rfl | rfl <;> omega,
                by
                  rw [ffp_bv64_ofNat_toNat (by dsimp only [dv]; split <;> omega)]
                  dsimp only [dv]; split <;> omega,
                by
                  rw [ffp_bv64_ofNat_toNat (by dsimp only [dv]; split <;> omega)]
                  dsimp only [dv]; split <;> omega,
                by rw [hPpAddr]; fperm hms, fun mInit hmInit => ?_⟩
              have hduNat : (BitVec.ofNat 64 du).toNat = du := ffp_bv64_ofNat_toNat hdu64
              have hdvNat : (BitVec.ofNat 64 dv).toNat = dv :=
                ffp_bv64_ofNat_toNat (by dsimp only [dv]; split <;> omega)
              have hsfNat : (BitVec.ofNat 64 (ffpSpanSeamFlags mSt mode kBv.toNat)).toNat =
                  ffpSpanSeamFlags mSt mode kBv.toNat :=
                ffp_bv64_ofNat_toNat (by
                  unfold ffpSpanSeamFlags ffpSeamClosedU ffpSeamC1VPrev ffpSeamC1VNext
                  split <;> (try split) <;> (try split) <;> decide)
              rw [hduNat, hdvNat, hsfNat] at hmInit
              -- Inner loop a <= du
              let PatchWith (a : Nat) : FfpPatch :=
                ffpLoftPatchWith stations mSt nPts du mode kBv.toNat sBv.toNat pBv.toNat a
              let AInv : Tup Val [i64] → Mem 64 → Prop := fun (aBv, ()) ma =>
                aBv.toNat ≤ du + 1 ∧
                (mode = ffpModeCubic → ∀ a', a' < aBv.toNat →
                  let rawIdx := sBv.toNat * du + a'
                  FfpLoftCubPtOk stations mSt nPts kBv.toNat
                    (if rawIdx < nPts then rawIdx else rawIdx - nPts)) ∧
                (FfpPatchAt (dstPtr + pBv * 768) (PatchWith aBv.toNat) ⋆ RestF) ma
              let ARank : Tup Val [i64] → Nat := fun (aBv, ()) => du + 1 - aBv.toNat
              apply ffp_wp_while_id ARank AInv
              · intro J hJ
                exact hJ _ mInit ⟨by simp, fun _ _ ha' => by simp at ha',
                  by dsimp only [PatchWith, ffpLoftPatchWith, vals, Arg.val]
                     rw [h0N, ffpColCtrlPrefix_zero]; exact hmInit⟩
              rintro Ja ⟨aBv, ⟨⟩⟩ ma ⟨haLe, hCubPrevA, hma⟩ hJa
              apply ffp_wp_jnz_ule
              · intro haLeDu; dsimp only [Arg.val] at haLeDu; rw [hduNat] at haLeDu
                let rawIdx := sBv.toNat * du + aBv.toNat
                let pi := if rawIdx < nPts then rawIdx else rawIdx - nPts
                have hRawLt : rawIdx < 2 * nPts := by
                  dsimp only [rawIdx, nSegs, ffpLoopSegCount] at hsLt' ⊢
                  rcases hduC with rfl | rfl <;> simp at hsLt' <;> omega
                have hPiLt : pi < nPts := by dsimp only [pi]; split <;> omega
                have hRawBv : sBv * BitVec.ofNat 64 du + aBv = BitVec.ofNat 64 rawIdx := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_mul, hduNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    ffp_bv64_ofNat_toNat (by omega)]
                apply ffp_wp_mul_vv; apply ffp_wp_add_vv
                rw [hRawBv]
                -- Join for pt_idx wrap
                apply ffp_wp_join_id (ts := [i64])
                  (P := fun (piBv, ()) ma' => ma = ma' ∧ piBv = BitVec.ofNat 64 pi)
                · rintro ⟨piBv, ⟨⟩⟩ ma' ⟨rfl, rfl⟩
                  let NonCtrl : Mem 64 → Prop :=
                    FfpPatchHdrAt (dstPtr + pBv * 768) du dv pBv.toNat
                      (2 * (du + 1)) (2 * (dv + 1)) (ffpSpanSeamFlags mSt mode kBv.toNat) 0 0 ⋆
                    FfpBox3At (dstPtr + pBv * 768 + 64#64) (PatchWith aBv.toNat).aabb ⋆
                    FfpKnotsAt (dstPtr + pBv * 768 + 128#64) (ffpClampedKnots du) ⋆
                    FfpKnotsAt (dstPtr + pBv * 768 + 192#64) (ffpClampedKnots dv) ⋆ RestF
                  have hCtrlA : (FfpRatPt3ArrayAt (dstPtr + pBv * 768 + 256#64)
                      (ffpColCtrlPrefix stations mSt nPts du mode kBv.toNat sBv.toNat aBv.toNat) ⋆
                      NonCtrl) ma :=
                    ffp_loft_ctrl_split hma
                  apply ffp_wp_mul_vi; apply ffp_wp_add_vv
                  apply ffp_wp_call5_vvvvv hCol
                  refine ⟨stPtr, stations, mSt, nPts, du, mode, pad,
                    ffpColCtrlPrefix stations mSt nPts du mode kBv.toNat sBv.toNat aBv.toNat,
                    NonCtrl, by dsimp only; rcases hduC with rfl | rfl <;> omega,
                    hmLo, hmHi, hnLo, hnHi, hmodeOk, hkLt,
                    by rw [ffp_bv64_ofNat_toNat (by omega)]; exact hPiLt,
                    hStLen, hAllStV, by simp [ffpColCtrlPrefix], hCtrlA,
                    fun mR hR => ?_, fun rcC ma1 hrcC hrcCIff hCOk hCFail => ?_⟩
                  · have hR' := ffp_sep_pull_r (by dsimp only [NonCtrl, RestF] at hR; exact hR)
                    exact ⟨ffp_loftInRoAt_frame hR' (fun m0 h0 => (hRoR m0 h0).1),
                      ffp_ratPt3RoArrayAt_frame hR' (fun m0 h0 => (hRoR m0 h0).2)⟩
                  have hpiBvNat : (BitVec.ofNat 64 pi).toNat = pi :=
                    ffp_bv64_ofNat_toNat (by omega)
                  rw [hpiBvNat] at hrcCIff hCOk
                  apply ffp_wp_jnz_ne
                  · intro hNe1; dsimp only [Arg.val] at hNe1
                    have hNotW : ¬ (mode = ffpModeRuled ∨
                        FfpLoftCubPtOk stations mSt nPts kBv.toNat pi)
                          := fun hw => hNe1 (hrcCIff.mpr hw)
                    have hNotValid : ¬ (FfpLoftValid stations mSt nPts du mode ∧
                        (mSt - 1) * nSegs ≤ cap) := fun ⟨hv, _⟩ => by
                      have hModeCub : mode = ffpModeCubic := by
                        have hne : mode ≠ ffpModeRuled := fun h0 => hNotW (Or.inl h0)
                        unfold ffpModeRuled ffpModeCubic at *; omega
                      exact hNotW (Or.inr (hv.2.2.2.2.2.2.2.2.2 hModeCub kBv.toNat pi hkLt hPiLt))
                    have hmaFail := hCFail hNe1
                    have hPidEq : BitVec.ofNat 64 pBv.toNat = pBv := by simp [BitVec.ofNat_toNat]
                    have hMerged := ffp_loft_fail_merge hpEq hpLtCap
                      (by rw [hPidEq]; exact hPpAddr)
                      (by rw [hPidEq]; exact hmaFail)
                    exact hQ.val 6#64 ma1 (Or.inr (Or.inr rfl)) (ffp_fail6_iff hNotValid)
                      (fun h => absurd h (by decide)) (fun _ => ⟨cnt0, hMerged⟩)
                  intro hEq1; dsimp only [Arg.val] at hEq1
                  have hWOk := hrcCIff.mp hEq1
                  have hmaOk := hCOk hEq1
                  rw [ffpColCtrlPrefix_step stations mSt nPts du mode kBv.toNat sBv.toNat aBv.toNat]
                    at hmaOk
                  apply ffp_wp_add_vi
                  have ha1 : (aBv + 1).toNat = aBv.toNat + 1 := by
                    rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
                  refine hJa _ ma1 (by dsimp only [ARank, vals, Arg.val]; omega)
                    ⟨by dsimp only [vals, Arg.val]; omega, fun hCub a' ha' => ?_, ?_⟩
                  · dsimp only [vals, Arg.val] at ha'
                    by_cases hlt : a' < aBv.toNat
                    · exact hCubPrevA hCub a' hlt
                    have heq : a' = aBv.toNat := by omega
                    subst heq
                    exact hWOk.resolve_left (by rw [hCub]; decide)
                  dsimp only [vals, Arg.val]; rw [ha1]
                  exact ffp_loft_ctrl_recomb hmaOk
                intro Jpi hJpi
                exact ffp_wp_wrap_pi (by omega) hn64 (hJpi _ ma ⟨rfl, rfl⟩)
              intro haDone; dsimp only [Arg.val] at haDone; rw [hduNat] at haDone
              have haEq : aBv.toNat = du + 1 := by omega
              rw [haEq] at hma hCubPrevA
              have hRawValid : FfpPatchValid (PatchWith (du + 1)) :=
                ffp_loft_patch_valid_full hduC hmodeOk hmLo hkLt hsLt' hStLen hAllStV hCubPrevA
              apply ffp_wp_mul_vi; apply ffp_wp_add_vv
              apply ffp_wp_call1_v hAabb
              refine ⟨PatchWith (du + 1), RestF, hma, fun rcA mA hrcA hrcAIff hAOk _ => ?_⟩
              apply ffp_wp_jnz_ne
              · intro hNe1; dsimp only [Arg.val] at hNe1
                exact absurd (hrcAIff.mpr hRawValid) hNe1
              intro hEq1; dsimp only [Arg.val] at hEq1
              have hmA := hAOk hEq1
              have hDonePt : { PatchWith (du + 1) with aabb := ffpComputePatchAabb (PatchWith (du +
                1)) } =
                  ffpLoftPatch stations mSt nPts du mode kBv.toNat sBv.toNat := by
                unfold ffpLoftPatch PatchWith ffpLoftPatchWith
                dsimp only [dv]; rw [ffpColCtrlPrefix_full, hpEq]
              rw [hDonePt, hPpAddr] at hmA
              apply ffp_wp_add_vi; apply ffp_wp_add_vi
              have hp1 : (pBv + 1).toNat = pBv.toNat + 1 := by
                rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
              have hs1 : (sBv + 1).toNat = sBv.toNat + 1 := by
                rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
              refine hJs _ mA (by dsimp only [SRank, vals, Arg.val]; omega)
                ⟨by dsimp only [vals, Arg.val]; omega, by dsimp only [vals, Arg.val]; omega,
                 fun hCub s' a' hs' ha' => ?_, ?_⟩
              · dsimp only [vals, Arg.val] at hs'
                by_cases hlt : s' < sBv.toNat
                · exact hCubPrevS hCub s' a' hlt ha'
                have heq : s' = sBv.toNat := by omega
                subst heq; exact hCubPrevA hCub a' (by omega)
              dsimp only [vals, Arg.val]; rw [hp1, hs1]
              exact ffp_loft_snoc_step hpEq hpLtCap hmA
            intro hsDone; dsimp only [Arg.val] at hsDone
            rw [ffp_bv64_ofNat_toNat (by omega)] at hsDone
            have hsEq : sBv.toNat = nSegs := by omega
            apply ffp_wp_add_vi
            have hk1 : (kBv + 1).toNat = kBv.toNat + 1 := by
              rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
            refine hJk _ ms (by dsimp only [KRank, vals, Arg.val]; omega)
              ⟨by dsimp only [vals, Arg.val]; omega,
               by dsimp only [vals, Arg.val]; rw [hk1, hpEq, hsEq, Nat.add_mul, Nat.one_mul],
               fun hCub k' ptIdx hk' hpi' => ?_, ?_⟩
            · dsimp only [vals, Arg.val] at hk'
              by_cases hlt : k' < kBv.toNat
              · exact hCubPrevK hCub k' ptIdx hlt hpi'
              have heq : k' = kBv.toNat := by omega
              subst heq
              exact ffp_loft_k_cub_step hduC hMod3 hpi' (fun s' a' hs' ha' =>
                hCubPrevS hCub s' a' (by omega) ha')
            dsimp only [vals, Arg.val]; dsimp only [nSegs] at hsEq
            rw [hk1, ffpLoftPatchesUpTo_succ_k, ← hsEq]; exact hms
          intro Jsf hJsf
          exact ffp_wp_span_seam_flags hm64 hmode64 hkLt (hJsf _ ml ⟨rfl, rfl⟩)
        intro hkDone; dsimp only [Arg.val] at hkDone
        have hkEq : kBv.toNat = mSt - 1 := by
          rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega),
            ffp_bv64_ofNat_toNat hm64] at hkDone; omega
        have hLoftValid : FfpLoftValid stations mSt nPts du mode :=
          ⟨hmLo, hmHi, hduC, hmodeOk, hnLo, hnHi, hMod3, hStLen, hAllStV,
           fun hCub k' pi' hk' hpi' => hCubPrevK hCub k' pi' (by omega) hpi'⟩
        have hLenPs : (ffpLoftPatches stations mSt nPts du mode).length = pidBv.toNat := by
          have : pidBv.toNat = (mSt - 1) * nSegs := by rw [hpidEq, hkEq]
          dsimp only [nSegs] at this
          rw [← ffpLoftPatchesUpTo_full, ffpLoftPatchesUpTo_len, this]; omega
        rw [hkEq, ffpLoftPatchesUpTo_full] at hml
        obtain ⟨hokC, hmFin⟩ := ffp_patchBufAt_store_count (cnt1 := pidBv.toNat) (by omega)
          (by fperm hml : (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ _) ml)
        have hPidEq : BitVec.ofNat 64 pidBv.toNat = pidBv := by simp
        rw [hPidEq] at hmFin
        apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl rfl hokC
        exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hLoftValid, hCapOk⟩, fun _ => rfl⟩
          (fun _ => by dsimp only; rw [hLenPs]; fperm hmFin) (fun h => absurd rfl h)
      intro Jdv hJdv
      exact ffp_wp_mode_dv hmode64 (hJdv _ m ⟨rfl, rfl⟩)
    intro Jns hJns
    exact ffp_wp_loop_nsegs hdu64 hn64
      (fun ⟨h3, hMod⟩ => hFail6 (fun ⟨hv, _⟩ => hMod (hv.2.2.2.2.2.2.1 h3)))
      (fun hMod => hJns _ m ⟨rfl, hMod, rfl⟩)
  intro Jdu hJdu
  exact ffp_wp_check_du13 hdu64
    (fun ⟨h1, h3⟩ => hFail6 (fun ⟨hv, _⟩ => hv.2.2.1.elim h1 h3))
    (fun hc => hJdu () m ⟨rfl, hc⟩)

#assert_std3 brep_ffp_loft_ruled_and_cubic_wp

end LeanQbe.T.Examples.BRep.Proofs

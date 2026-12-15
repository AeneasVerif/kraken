/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QqbarGeom
public import LeanQbe.T.Examples.BRep.Spec.QqbarGeom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomMath
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomWp
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomOpsWp
import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 WP Proofs — 2D Cross-Sign & Orientation (`Fns 17–18`)
  (`BRep/Proofs/QqbarGeomPredWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`set_option framecalc.check true`,
`set_option framecalc.foldPk true`, `<= std3`, `0` `sorry`, `100%` `#assert_std3`) WP proofs for
Functions `17`–`18` of `BRep/Src/QqbarGeom.lean`:
* `17`: `brep_qqbar_cross2d_sgn_wp`
* `18`: `brep_qqbar_orient2d_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QqbarGeom
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## 1. Reusable `Arb` Fast-Path & Region Splitting Helpers -/

public theorem qg_withDom_vec2_unpack_re {st : PoolState} {p : BitVec 64} {v : Pt2}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarVec2At st p v) d ⋆ R) m) :
    ∃ (vx vy : ArbVal) (Rest : Mem 64 → Prop),
      vx.contains v.1 ∧ vy.contains v.2 ∧
      (ArbAt st (p + 24#64) vx ⋆ ArbAt st (p + 128#64) vy ⋆ Rest ⋆ R) m ∧
      (∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (ArbAt st' (p + 24#64) vx ⋆ ArbAt st' (p + 128#64) vy ⋆ Rest ⋆ R') m' →
        (WithDom (QqbarVec2At st' p v) d ⋆ R') m') := by
  obtain ⟨d0, d1, hd, hm0⟩ := qg_withDom_vec2At_unpack hm
  obtain ⟨vx, Rx, hvx, hm1, hBx⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hm0 : (WithDom (QqbarRealAt st p v.1) d0 ⋆ _) m)
  obtain ⟨vy, Ry, hvy, hm2, hBy⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hm1 : (WithDom (QqbarRealAt st (p + 104#64) v.2) d1 ⋆ _) m)
  have hOff : p + 104#64 + 24#64 = p + 128#64 := by rw [BitVec.add_assoc]; rfl
  rw [hOff] at hm2
  refine ⟨vx, vy, Rx ⋆ Ry, hvx, hvy, by framecalc using hm2, fun st' R' m' hExt hm' => ?_⟩
  rw [← hOff] at hm'
  have h1 := hBy st' _ m' hExt (by framecalc using hm')
  have h2 := hBx st' _ m' hExt (by framecalc using h1)
  have h3 := qg_withDom_vec2At_pack (p := p) (v := v) (m := m') (by framecalc using h2 :
    (WithDom (QqbarRealAt st' p v.1) d0 ⋆ WithDom (QqbarRealAt st' (p + 104#64) v.2) d1 ⋆ R') m')
  rw [withDom_congr (fun k => (hd k).symm)] at h3
  exact h3

public theorem qg_withDom_vec3_unpack_re {st : PoolState} {p : BitVec 64} {v : Pt3}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarVec3At st p v) d ⋆ R) m) :
    ∃ (vx vy vz : ArbVal) (Rest : Mem 64 → Prop),
      arbVec3Contains v vx vy vz ∧
      (ArbAt st (p + 24#64) vx ⋆ ArbAt st (p + 128#64) vy ⋆ ArbAt st (p + 232#64) vz ⋆
       Rest ⋆ R) m ∧
      (∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (ArbAt st' (p + 24#64) vx ⋆ ArbAt st' (p + 128#64) vy ⋆ ArbAt st' (p + 232#64) vz ⋆
         Rest ⋆ R') m' →
        (WithDom (QqbarVec3At st' p v) d ⋆ R') m') := by
  obtain ⟨d0, d1, d2, hd, hm0⟩ := qg_withDom_vec3At_unpack hm
  obtain ⟨vx, Rx, hvx, hm1, hBx⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hm0 : (WithDom (QqbarRealAt st p v.1) d0 ⋆ _) m)
  obtain ⟨vy, Ry, hvy, hm2, hBy⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hm1 : (WithDom (QqbarRealAt st (p + 104#64) v.2.1) d1 ⋆ _) m)
  obtain ⟨vz, Rz, hvz, hm3, hBz⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hm2 : (WithDom (QqbarRealAt st (p + 208#64) v.2.2) d2 ⋆ _) m)
  have hO1 : p + 104#64 + 24#64 = p + 128#64 := by rw [BitVec.add_assoc]; rfl
  have hO2 : p + 208#64 + 24#64 = p + 232#64 := by rw [BitVec.add_assoc]; rfl
  rw [hO1, hO2] at hm3
  refine ⟨vx, vy, vz, Rx ⋆ Ry ⋆ Rz, ⟨hvx, hvy, hvz⟩, by framecalc using hm3,
    fun st' R' m' hExt hm' => ?_⟩
  rw [← hO1, ← hO2] at hm'
  have h1 := hBz st' _ m' hExt (by framecalc using hm')
  have h2 := hBy st' _ m' hExt (by framecalc using h1)
  have h3 := hBx st' _ m' hExt (by framecalc using h2)
  have h4 := qg_withDom_vec3At_pack (p := p) (v := v) (m := m') (by framecalc using h3 :
    (WithDom (QqbarRealAt st' p v.1) d0 ⋆ WithDom (QqbarRealAt st' (p + 104#64) v.2.1) d1 ⋆
     WithDom (QqbarRealAt st' (p + 208#64) v.2.2) d2 ⋆ R') m')
  rw [withDom_congr (fun k => (hd k).symm)] at h4
  exact h4

public theorem qg_region_split_arb5 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 200 ⋆ R) m) :
    (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆
     ArbSlot (p + 120#64) ⋆ ArbSlot (p + 160#64) ⋆ R) m := by
  have hm' : (region p (160 + 40) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := qg_region_split_arb4 (by framecalc using hm' : (region p 160 ⋆ _) m)
  have h2 := sep_mono (P' := ArbSlot (p + 160#64)) (fun _ h => q_region40_to_arbSlot h)
    (by framecalc using h1 : (region (p + 160#64) 40 ⋆ _) m)
  framecalc using h2

public theorem qg_collapse_arb5 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆
     ArbSlot (p + 120#64) ⋆ ArbSlot (p + 160#64) ⋆ R) m) :
    (region p 200 ⋆ R) m := by
  have h1 := qg_collapse_arb4 (p := p) (m := m) (by framecalc using hm :
    (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆ ArbSlot (p + 120#64) ⋆ _) m)
  have h2 := sep_mono (P' := region (p + 160#64) 40) (fun _ h => q_arbSlot_to_region40 h)
    (by framecalc using h1 : (ArbSlot (p + 160#64) ⋆ _) m)
  have hm' : (region p 160 ⋆ region (p + 160#64) 40 ⋆ R) m := by framecalc using h2
  rw [← region_split (by decide)] at hm'
  exact hm'

public theorem qg_region_split_arb10 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 400 ⋆ R) m) :
    (ArbVec3Slot p ⋆ ArbVec3Slot (p + 120#64) ⋆ ArbVec3Slot (p + 240#64) ⋆
     ArbSlot (p + 360#64) ⋆ R) m := by
  have hm1 : (region p (120 + 280) ⋆ R) m := hm
  rw [region_split (by decide)] at hm1
  have hm2 : (region (p + 120#64) (120 + 160) ⋆ (region p 120 ⋆ R)) m := by framecalc using hm1
  rw [region_split (by decide)] at hm2
  have h240 : p + 120#64 + 120#64 = p + 240#64 := by rw [BitVec.add_assoc]; rfl
  rw [h240] at hm2
  have hm3 : (region (p + 240#64) (120 + 40) ⋆ (region p 120 ⋆ region (p + 120#64) 120 ⋆ R)) m := by
    framecalc using hm2
  rw [region_split (by decide)] at hm3
  have h360 : p + 240#64 + 120#64 = p + 360#64 := by rw [BitVec.add_assoc]; rfl
  rw [h360] at hm3
  have ha := qg_region_split_arb3 (by framecalc using hm3 : (region p 120 ⋆ _) m)
  have hb := qg_region_split_arb3 (by framecalc using ha : (region (p + 120#64) 120 ⋆ _) m)
  have hc := qg_region_split_arb3 (by framecalc using hb : (region (p + 240#64) 120 ⋆ _) m)
  have hd := sep_mono (P' := ArbSlot (p + 360#64)) (fun _ h => q_region40_to_arbSlot h)
    (by framecalc using hc : (region (p + 360#64) 40 ⋆ _) m)
  framecalc using hd

public theorem qg_collapse_arb10 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbVec3Slot p ⋆ ArbVec3Slot (p + 120#64) ⋆ ArbVec3Slot (p + 240#64) ⋆
     ArbSlot (p + 360#64) ⋆ R) m) :
    (region p 400 ⋆ R) m := by
  have ha := qg_collapse_arb3 (by framecalc using hm : (ArbVec3Slot p ⋆ _) m)
  have hb := qg_collapse_arb3 (by framecalc using ha : (ArbVec3Slot (p + 120#64) ⋆ _) m)
  have hc := qg_collapse_arb3 (by framecalc using hb : (ArbVec3Slot (p + 240#64) ⋆ _) m)
  have hd := sep_mono (P' := region (p + 360#64) 40) (fun _ h => q_arbSlot_to_region40 h)
    (by framecalc using hc : (ArbSlot (p + 360#64) ⋆ _) m)
  have h360 : p + 240#64 + 120#64 = p + 360#64 := by rw [BitVec.add_assoc]; rfl
  have hm1 : (region (p + 240#64) 120 ⋆ region (p + 240#64 + 120#64) 40 ⋆
      (region p 120 ⋆ region (p + 120#64) 120 ⋆ R)) m := by rw [h360]; framecalc using hd
  rw [← region_split (by decide)] at hm1
  have h240 : p + 120#64 + 120#64 = p + 240#64 := by rw [BitVec.add_assoc]; rfl
  have hm2 : (region (p + 120#64) 120 ⋆ region (p + 120#64 + 120#64) 160 ⋆
      (region p 120 ⋆ R)) m := by rw [h240]; framecalc using hm1
  rw [← region_split (by decide)] at hm2
  have hm3 : (region p 120 ⋆ region (p + 120#64) 280 ⋆ R) m := by framecalc using hm2
  rw [← region_split (by decide)] at hm3
  exact hm3

public theorem qg_region_split_qqbarHdr4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 416 ⋆ R) m) :
    (QqbarHdrSlot p ⋆ QqbarHdrSlot (p + 104#64) ⋆
     QqbarHdrSlot (p + 208#64) ⋆ QqbarHdrSlot (p + 312#64) ⋆ R) m := by
  have hm' : (region p (208 + 208) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := qg_region_split_qqbarHdr2 (by framecalc using hm' : (region p 208 ⋆ _) m)
  have h2 := qg_region_split_qqbarHdr2 (by framecalc using h1 : (region (p + 208#64) 208 ⋆ _) m)
  have h312 : p + 208#64 + 104#64 = p + 312#64 := by rw [BitVec.add_assoc]; rfl
  rw [h312] at h2
  framecalc using h2

public theorem qg_region_split_qqbarVec3_and_hdr {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 416 ⋆ R) m) :
    (QqbarVec3HdrSlot p ⋆ QqbarHdrSlot (p + 312#64) ⋆ R) m := by
  have hm' : (region p (312 + 104) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := qg_region_split_qqbarHdr3 (by framecalc using hm' : (region p 312 ⋆ _) m)
  have h2 := sep_mono (P' := QqbarHdrSlot (p + 312#64)) (fun _ h => q_region104_to_qqbarHdrSlot h)
    (by framecalc using h1 : (region (p + 312#64) 104 ⋆ _) m)
  framecalc using h2

public theorem qg_region_split_qqbarVec3_3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 936 ⋆ R) m) :
    (QqbarVec3HdrSlot p ⋆ QqbarVec3HdrSlot (p + 312#64) ⋆ QqbarVec3HdrSlot (p + 624#64) ⋆ R) m := by
  have hm1 : (region p (312 + 624) ⋆ R) m := hm
  rw [region_split (by decide)] at hm1
  have hm2 : (region (p + 312#64) (312 + 312) ⋆ (region p 312 ⋆ R)) m := by framecalc using hm1
  rw [region_split (by decide)] at hm2
  have h624 : p + 312#64 + 312#64 = p + 624#64 := by rw [BitVec.add_assoc]; rfl
  rw [h624] at hm2
  have h1 := qg_region_split_qqbarHdr3 (by framecalc using hm2 : (region p 312 ⋆ _) m)
  have h2 := qg_region_split_qqbarHdr3 (by framecalc using h1 : (region (p + 312#64) 312 ⋆ _) m)
  have h3 := qg_region_split_qqbarHdr3 (by framecalc using h2 : (region (p + 624#64) 312 ⋆ _) m)
  framecalc using h3

public theorem qg_inRange936_iff (t k : BitVec 64) :
    inRange t 936 k ↔
      inRange t 312 k ∨ inRange (t + 312#64) 312 k ∨ inRange (t + 624#64) 312 k := by
  have h1 : inRange t (312 + 624) k ↔ inRange t 312 k ∨ inRange (t + 312#64) 624 k :=
    inRange_add_iff (by decide)
  have h2 : inRange (t + 312#64) (312 + 312) k ↔
      inRange (t + 312#64) 312 k ∨ inRange (t + 312#64 + 312#64) 312 k :=
    inRange_add_iff (by decide)
  have h624 : t + 312#64 + 312#64 = t + 624#64 := by rw [BitVec.add_assoc]; rfl
  rw [h624] at h2; grind

public theorem qg_arbVec3At_to_slot_sep {st : PoolState} {p : BitVec 64} {v0 v1 v2 : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbVec3At st p v0 v1 v2 ⋆ R) m) :
    (ArbVec3Slot p ⋆ R) m :=
  sep_mono (fun _ h => qg_arbVec3At_to_slot h) hm

public theorem qg_arb_sgn_filter_step {rs : List Ty} {Γ : Env}
    {acPtr poolPtr scrPtr sgnPtr wPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {oldSgn : BitVec 64} {vw : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hFilt : Γ.Has "brep_arb_sgn_filter" brepArbSgnFilterSpec)
    (hwfSt : st.Wf)
    (hm : (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆
      cell64 sgnPtr oldSgn ⋆ ArbAt st wPtr vw ⋆ R) m)
    (hK : ∀ (rc sgn : BitVec 64) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ r : CReal, vw.contains r → sgn = BitVec.ofInt 64 (cRealSgn r)) →
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆
       cell64 sgnPtr sgn ⋆ ArbAt st wPtr vw ⋆ R) m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.load i64 (Arg.var acPtr) fun p =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_arb_sgn_filter"
        (Arg.var p, Arg.var sgnPtr, Arg.var wPtr, ()) k) m := by
  have hldP : loadVal m i64 acPtr = some poolPtr := arbCtxPtrs_load_pool
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ _) m)
  obtain ⟨h1, h2, h3, ha⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨poolPtr, hldP, ?_⟩
  refine wp_call_spec hFilt ?_; dsimp only [vals, Arg.val]
  refine ⟨st, oldSgn, vw, cell64 acPtr poolPtr ⋆ cell64 (acPtr + 8#64) scrPtr ⋆
    cell64 (acPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R,
    hwfSt, by unfold AcbCtxPtrs at ha; framecalc using ha,
    fun rc sgn m' h01 hCert hm' => ?_⟩
  dsimp only
  have hCtx' := acbCtxPtrs_to_arbCtx h1 h2 h3 (by unfold AcbCtxPtrs; framecalc using hm' :
    (AcbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆
      (cell64 sgnPtr sgn ⋆ ArbAt st wPtr vw ⋆ R)) m')
  exact hK rc sgn m' h01 hCert (by framecalc using hCtx')


public theorem qg_arb_restore_to_qqbar
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 w : BitVec 64} {c0 used : Nat}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hc0Lt : c0 < 2 ^ 58) (hsPos : 0 < s0.toNat) (hsFit : s0.toNat + c0 < 2 ^ 64)
    (hCase : (w = 0#64 ∧
      (ArbCtxPtrs arbPtr poolPtr st s0 c0 ⋆ cell64 ctxPtr polyPtr ⋆
       cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆ R) m) ∨
     (w = s0 ∧ used ≤ c0 ∧
      (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
       region s0 used ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       FlintArenaAt arenaPtr ar ⋆ R) m)) :
    storeOk m i64 (arbPtr + 8#64) ∧
    storeOk (storeMem m i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ R)
      (storeMem (storeMem m i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 c0)) := by
  rcases hCase with ⟨_, hmJ⟩ | ⟨_, hLe, hmJ⟩
  · obtain ⟨h1, h2, h3⟩ := qg_arbCtxPtrs_restore_same
      (by framecalc using hmJ : (ArbCtxPtrs arbPtr poolPtr st s0 c0 ⋆ _) m)
    exact ⟨h1, h2, qqbarCtxPtrs_of_arbCtx (by framecalc using h3 :
      (ArbCtxPtrs arbPtr poolPtr st s0 c0 ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆ R)) _)⟩
  · obtain ⟨h1, h2, h3⟩ := arbCtxPtrs_restore_region hc0Lt hsPos hsFit hLe
      (by framecalc using hmJ :
        (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
         region s0 used ⋆ _) m)
    exact ⟨h1, h2, qqbarCtxPtrs_of_arbCtx (by framecalc using h3 :
      (ArbCtxPtrs arbPtr poolPtr st s0 c0 ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆ R)) _)⟩

public theorem qg_arena_fail_back
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hc0Lt : c0 < 2 ^ 58) (hsPos : 0 < s0.toNat) (hsFit : s0.toNat + c0 < 2 ^ 64)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
      FlintArenaAt arenaPtr ar.clearRetired ⋆ region s0 c0 ⋆ MemDom ar.retired ⋆ R) m) :
    (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ R) m := by
  have hCtx := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m) (by framecalc using hm :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar.clearRetired ⋆ region s0 c0 ⋆ _) m)
  rw [qg_qqbarCtx_eq]
  exact qg_exit_frame_noop (by framecalc using hCtx :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired s0 c0 ⋆
     MemDom ar.retired ⋆ R) m)

public theorem qg_release_frame_ok
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar arK : ArenaState} {dDead : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwfArK : arK.Wf) (hExtArK : ar.clearRetired.Extends arK)
    (hConsK : ar.clearRetired.Conserves arK (fun _ => False) dDead)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arK s0 c0 ⋆
      MemDom dDead ⋆ MemDom ar.retired ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hcov : ∀ k, (dDead k ∨ arK.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arK.top - ar.top) k := by
    intro k; have hk := hConsK k
    simp only [ArenaState.Delta, ArenaState.clearRetired, false_or] at hk; exact hk
  obtain ⟨hok, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) hwfArK
    (by simpa [ArenaState.clearRetired] using hExtArK.1)
    (by simpa [ArenaState.clearRetired] using hExtArK.2.1)
    (by simpa [ArenaState.clearRetired] using hExtArK.2.2) hcov hm
  rw [qg_qqbarCtx_eq]; exact ⟨hok, hmRel⟩

public theorem qg_enter_frame_unpack {ctx poly arb pool arena s0 : BitVec 64} {st : PoolState}
    {ar : ArenaState} {c0 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar s0 c0 ⋆ R) m) :
    c0 < 2 ^ 58 ∧ 0 < s0.toNat ∧ s0.toNat + c0 < 2 ^ 64 ∧
    loadVal m i64 ctx = some poly ∧
    loadVal m i64 (poly + 8#64) = some arena ∧
    loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) ∧
    (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 poly pool ⋆
     cell64 (poly + 8#64) arena ⋆ cell64 arb pool ⋆ cell64 (arb + 8#64) s0 ⋆
     cell64 (arb + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At pool st ⋆
     FlintArenaAt arena ar.clearRetired ⋆ region s0 c0 ⋆ (MemDom ar.retired ⋆ R)) m := by
  have hmE := qqbarCtxPtrs_enter_frame hm
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hmE :
    (QqbarCtxPtrs ctx poly arb pool arena st ar.clearRetired s0 c0 ⋆ (MemDom ar.retired ⋆ R)) m)
  refine ⟨h1, h2, h3, loadVal_cell64 (by framecalc using hu),
    loadVal_cell64 (by framecalc using hu), ?_, hu⟩
  simpa [ArenaState.clearRetired] using qg_arena_load_top
    (by framecalc using hu : (FlintArenaAt arena ar.clearRetired ⋆ _) m)

/-! ## 2. `Arb`-Filtered Exact 2D Cross-Sign & Orientation (`17`–`18`) -/

/-- `17`: `brep_qqbar_cross2d_sgn` WP proof. -/
public theorem brep_qqbar_cross2d_sgn_wp (Γ : Env)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbDet2 : Γ.Has "brep_arb_det2" brepArbDet2Spec)
    (hSgnFilt : Γ.Has "brep_arb_sgn_filter" brepArbSgnFilterSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hMul : Γ.Has "qqbar_mul" qqbarMulFullSpec)
    (hCmpCert : Γ.Has "brep_qqbar_cmp_re_cert" brepQqbarCmpReCertSpec) :
    ∀ xs m Q X, brepQqbarCross2dSgnSpec xs m Q X →
      Func.wp Γ brep_qqbar_cross2d_sgn.body xs m Q X := by
  rintro ⟨ctxPtr, sgnPtr, uPtr, vPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, vu, vv, dU, dV, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_cross2d_sgn, brep_qqbar_cross2d_sgn_body]
  rw [qg_qqbarCtx_eq] at hm
  have hArb0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  obtain ⟨hc0Lt, hsPos, hsFit, hmAcb⟩ := arbCtxPtrs_to_acbCtx hArb0
  have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
    loadVal_cell64 (by framecalc using hArb0)
  have hldS0 : loadVal m i64 (arbPtr + 8#64) = some s0 := arbCtxPtrs_load_scr hArb0
  have hldC0 : loadVal m i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 c0) :=
    arbCtxPtrs_load_cap hArb0
  wp_unfold; refine ⟨arbPtr, hldArb, s0, hldS0, BitVec.ofNat 64 c0, hldC0, ?_⟩
  refine wp_call_spec hArbAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, BiPool.At poolPtr st ⋆ cell64 ctxPtr polyPtr ⋆
    cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr oldSgn ⋆
    WithDom (QqbarVec2At st uPtr vu) dU ⋆ WithDom (QqbarVec2At st vPtr vv) dV ⋆ R,
    hc0Lt, hsPos, hsFit, by unfold AcbCtxPtrs at hmAcb; framecalc using hmAcb,
    fun w m1 hwRes => ?_⟩
  dsimp only
  fjoin_vars (inv := fun fastOk mJ =>
    ∃ (stJ : PoolState) (sgnJ : BitVec 64),
      (fastOk = 0#64 ∨ fastOk = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      (fastOk = 1#64 → sgnJ = BitVec.ofInt 64 (cross2dSgn vu vv)) ∧
      ((w = 0#64 ∧
        (ArbCtxPtrs arbPtr poolPtr stJ s0 c0 ⋆ cell64 ctxPtr polyPtr ⋆
          cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr sgnJ ⋆
         WithDom (QqbarVec2At stJ uPtr vu) dU ⋆ WithDom (QqbarVec2At stJ vPtr vv) dV ⋆ R) mJ) ∨
       (w = s0 ∧ 40 ≤ c0 ∧
        (ArbCtxPtrs arbPtr poolPtr stJ (s0 + 40#64) (c0 - 40) ⋆ region s0 40 ⋆
          cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
         cell64 sgnPtr sgnJ ⋆ WithDom (QqbarVec2At stJ uPtr vu) dU ⋆
         WithDom (QqbarVec2At stJ vPtr vv) dV ⋆ R) mJ)))
  · rintro ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert, hCase⟩
    obtain ⟨hokS, hokC, hmR⟩ := qg_arb_restore_to_qqbar (m := mJ) (used := 40)
      (R := cell64 sgnPtr sgnJ ⋆ WithDom (QqbarVec2At stJ uPtr vu) dU ⋆
      WithDom (QqbarVec2At stJ vPtr vv) dV ⋆ R) hc0Lt hsPos hsFit
      (hCase.imp (fun ⟨h0, hm⟩ => ⟨h0, by framecalc using hm⟩)
        (fun ⟨h0, hL, hm⟩ => ⟨h0, hL, by framecalc using hm⟩))
    wp_unfold; refine ⟨hokS, hokC, ?_⟩
    fbranch hFastNz hFastZ
    · have h1 : fastOk = 1#64 := h01.resolve_left hFastNz
      exact hQ 1#64 sgnJ stJ _ (Or.inr (Or.inl rfl)) hwfJ hExtJ
        (fun _ => hFastCert h1) (by rw [qg_qqbarCtx_eq]; framecalc using hmR)
    · let ar0 : ArenaState := ar.clearRetired
      have hwf0 : ar0.Wf := ArenaState.Wf.clearRetired hwfAr
      have hret0 : ∀ k, ar0.retired k ↔ False := fun _ => Iff.rfl
      obtain ⟨hc0Lt', hsPos', hsFit', hldPoly, hldAr, hldTop, hu0⟩ := qg_enter_frame_unpack hmR
      refine ⟨polyPtr, hldPoly, arenaPtr, hldAr, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar0, _, hwf0, by framecalc using hu0, fun t m2 htRes => ?_⟩
      dsimp only; fbranch htZ htNz
      · rcases htRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
        · wp_unfold
          have hBack := qg_arena_fail_back (m := m2) hc0Lt' hsPos' hsFit'
            (by dsimp only [ar0] at hm2; framecalc using hm2)
          exact hQ 0#64 sgnJ stJ m2 (Or.inl rfl) hwfJ hExtJ
            (fun h => absurd h (by decide)) (by framecalc using hBack)
        · exact absurd htZ hne
      · rcases htRes with ⟨h0, _⟩ | ⟨htEq, _, h208Le, hwf1, hExt01, hm2⟩
        · exact absurd h0 htNz
        have hal208 : (((if (2#64 * 104#64 : BitVec 64).toNat = 0 then 8
            else (2#64 * 104#64 : BitVec 64).toNat) + 7) / 8) * 8 = 208 := by decide
        rw [show (2 : BitVec 64) * 104 = 2#64 * 104#64 from rfl, hal208] at h208Le hwf1 hExt01 hm2
        let ar1 : ArenaState := ar0.bump 208
        have hCons01 : ar0.Conserves ar1 (fun _ => False) (inRange t 208) :=
          qg_conserves_bump hret0 (fun k => by rw [htEq])
        have hCons01' : ar0.Conserves ar1 (fun _ => False)
            (fun k => inRange t 104 k ∨ inRange (t + 104#64) 104 k) :=
          qg_conserves_congr hCons01 (fun _ => Iff.rfl) (qg_inRange208_iff t)
        have hHdr := qg_region_split_qqbarHdr2 (by framecalc using hm2 : (region t 208 ⋆ _) m2)
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hHdr, fun m3 hm3 => ?_⟩
        dsimp only; wp_unfold
        rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hm3, fun m4 hm4 => ?_⟩
        dsimp only
        have hS0 := qg_emptySlot_to_withDom_slot
          (by framecalc using hm4 : (QqbarEmptySlot t ⋆ _) m4)
        have hS1 := qg_emptySlot_to_withDom_slot
          (by framecalc using hS0 : (QqbarEmptySlot (t + 104#64) ⋆ _) m4)
        have hCtx4 := qqbarCtxPtrs_pack hc0Lt' hsPos' hsFit' (m := m4) (by framecalc using hS1 :
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr stJ ⋆
           FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m4)
        obtain ⟨dU0, dU1, hdU, hmU⟩ := qg_withDom_vec2At_unpack
          (by framecalc using hCtx4 : (WithDom (QqbarVec2At stJ uPtr vu) dU ⋆ _) m4)
        obtain ⟨dV0, dV1, hdV, hmV⟩ := qg_withDom_vec2At_unpack
          (by framecalc using hmU : (WithDom (QqbarVec2At stJ vPtr vv) dV ⋆ _) m4)
        have hRepackUV : ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
            (WithDom (QqbarRealAt st' uPtr vu.1) dU0 ⋆
             WithDom (QqbarRealAt st' (uPtr + 104#64) vu.2) dU1 ⋆
             WithDom (QqbarRealAt st' vPtr vv.1) dV0 ⋆
             WithDom (QqbarRealAt st' (vPtr + 104#64) vv.2) dV1 ⋆ R') m' →
            (WithDom (QqbarVec2At st' uPtr vu) dU ⋆
             WithDom (QqbarVec2At st' vPtr vv) dV ⋆ R') m' := by
          intro st' R' m' hIn
          have h1 := qg_withDom_vec2At_pack (p := uPtr) (v := vu) (m :=
            m') (by framecalc using hIn :
            (WithDom (QqbarRealAt st' uPtr vu.1) dU0 ⋆
             WithDom (QqbarRealAt st' (uPtr + 104#64) vu.2) dU1 ⋆ _) m')
          rw [withDom_congr (fun k => (hdU k).symm)] at h1
          have h2 := qg_withDom_vec2At_pack (p := vPtr) (v := vv) (m := m') (by framecalc using h1 :
            (WithDom (QqbarRealAt st' vPtr vv.1) dV0 ⋆
             WithDom (QqbarRealAt st' (vPtr + 104#64) vv.2) dV1 ⋆ _) m')
          rw [withDom_congr (fun k => (hdV k).symm)] at h2
          framecalc using h2
        fjoin_vars (inv := fun rc mK =>
          ∃ (sgnK : BitVec 64) (stK : PoolState) (arK : ArenaState) (dDead : BitVec 64 → Prop),
            (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) ∧ stK.Wf ∧ stJ.Extends stK ∧
            arK.Wf ∧ ar0.Extends arK ∧ ar0.Conserves arK (fun _ => False) dDead ∧
            (rc = 1#64 → sgnK = BitVec.ofInt 64 (cross2dSgn vu vv)) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK s0 c0 ⋆
             cell64 sgnPtr sgnK ⋆ WithDom (QqbarVec2At stK uPtr vu) dU ⋆
             WithDom (QqbarVec2At stK vPtr vv) dV ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆ R) mK)
        · rintro ⟨sgnK, stK, arK, dDead, hTri, hwfK, hExtJK, hwfArK, hExtArK, hConsK, hCertK, hmK⟩
          obtain ⟨hokRel, hmRel⟩ := qg_release_frame_ok hwfArK hExtArK hConsK
            (by framecalc using hmK :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK s0 c0 ⋆
               MemDom dDead ⋆ MemDom ar.retired ⋆ _) mK)
          wp_unfold; refine ⟨hokRel, ?_⟩
          exact hQ rc sgnK stK _ hTri hwfK (PoolState.Extends.trans hExtJ hExtJK) hCertK
            (by framecalc using hmRel)
        · wp_unfold
          refine qg_qqbar_bin_real_dom_step hMul (cComplex_real_mul vu.1 vv.2) hwfJ hwf1
            (by framecalc using hmV :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ ar1 s0 c0 ⋆
               WithDom (QqbarSlot t) (inRange t 104) ⋆
               WithDom (QqbarRealAt stJ uPtr vu.1) dU0 ⋆
               WithDom (QqbarRealAt stJ (vPtr + 104#64) vv.2) dV1 ⋆ _) m4)
            (fun rc1 st5 ar2 d0' m5 _ hwf5 hExtJ5 hwfAr2 hExt12 hCons12 =>
              ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩)
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
            have hExtAr02 := ArenaState.Extends.trans hExt01 hExt12
            have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01'
              (qg_conserves_or_right hCons12)
            have hU1 := qg_withDom_qqbarReal_mono_sep hExtJ5
              (by framecalc using hm5 : (WithDom (QqbarRealAt stJ (uPtr + 104#64) vu.2) dU1 ⋆ _) m5)
            have hV0 := qg_withDom_qqbarReal_mono_sep hExtJ5
              (by framecalc using hU1 : (WithDom (QqbarRealAt stJ vPtr vv.1) dV0 ⋆ _) m5)
            refine qg_qqbar_bin_real_dom_step hMul (cComplex_real_mul vu.2 vv.1) hwf5 hwfAr2
              (by framecalc using hV0 :
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar2 s0 c0 ⋆
                 WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
                 WithDom (QqbarRealAt st5 (uPtr + 104#64) vu.2) dU1 ⋆
                 WithDom (QqbarRealAt st5 vPtr vv.1) dV0 ⋆ _) m5)
              (fun rc2 st6 ar3 d1' m6 _ hwf6 hExt56 hwfAr3 hExt23 hCons23 =>
                ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩)
            · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              rw [show BitVec.signExtend 64 (1 : BitVec 32) * (104 : BitVec 64) = 104#64 by decide]
              have hExtJ6 := PoolState.Extends.trans hExtJ5 hExt56
              have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23
              have hCons03 := ArenaState.Conserves.trans hExtAr02 hExt23 hwfAr3 hCons02
                (qg_conserves_or_left hCons23)
              have hT0 := qg_withDom_qqbarReal_mono_sep hExt56
                (by framecalc using hm6 : (WithDom (QqbarRealAt st5 t (vu.1 * vv.2)) d0' ⋆ _) m6)
              obtain ⟨htNe, hPair⟩ := qg_cmpPairDom_pack_disj (by framecalc using hT0 :
                (WithDom (QqbarRealAt st6 t (vu.1 * vv.2)) d0' ⋆
                 WithDom (QqbarRealAt st6 (t + 104#64) (vu.2 * vv.1)) d1' ⋆ _) m6)
              refine wp_call_spec hCmpCert ?_; dsimp only [vals, Arg.val]
              refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st6, ar3, sgnJ,
                vu.1 * vv.2, vu.2 * vv.1, d0', d1', _, hwf6, hwfAr3,
                by rw [qg_qqbarCtx_eq]; framecalc using hPair,
                fun rcC sgnC st7 m7 hTri hwf7 hExt67 hCertC hm7 => ?_⟩
              dsimp only; wp_unfold; rw [qg_qqbarCtx_eq] at hm7
              have hExt57 := PoolState.Extends.trans hExt56 hExt67
              have hDisj7 := qg_cmpPairDom_to_disj htNe (by framecalc using hm7 :
                (QqbarRealCmpPairDom st7 t (t + 104#64) (vu.1 * vv.2) (vu.2 * vv.1) d0' d1' ⋆ _) m7)
              have hU0' := qg_withDom_qqbarReal_mono_sep hExt57
                (by framecalc using hDisj7 : (WithDom (QqbarRealAt st5 uPtr vu.1) dU0 ⋆ _) m7)
              have hV1' := qg_withDom_qqbarReal_mono_sep hExt57
                (by framecalc using hU0' : (WithDom (QqbarRealAt st5 (vPtr + 104#64) vv.2) dV1 ⋆
                  _) m7)
              have hU1' := qg_withDom_qqbarReal_mono_sep hExt67
                (by framecalc using hV1' : (WithDom (QqbarRealAt st6 (uPtr + 104#64) vu.2) dU1 ⋆
                  _) m7)
              have hV0' := qg_withDom_qqbarReal_mono_sep hExt67
                (by framecalc using hU1' : (WithDom (QqbarRealAt st6 vPtr vv.1) dV0 ⋆ _) m7)
              have hDead := qg_memDom_of_2 (by framecalc using hV0' :
                (WithDom (QqbarRealAt st7 t (vu.1 * vv.2)) d0' ⋆
                 WithDom (QqbarRealAt st7 (t + 104#64) (vu.2 * vv.1)) d1' ⋆ _) m7)
              have hOut := hRepackUV st7 _ m7 (by framecalc using hDead)
              exact hJ rcC m7 ⟨sgnC, st7, ar3, fun k => d0' k ∨ d1' k, hTri, hwf7,
                PoolState.Extends.trans hExtJ6 hExt67, hwfAr3, hExtAr03, hCons03,
                fun h1' => hCertC h1', by framecalc using hOut⟩
            · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              have hExtJ6 := PoolState.Extends.trans hExtJ5 hExt56
              have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23
              have hCons03 := ArenaState.Conserves.trans hExtAr02 hExt23 hwfAr3 hCons02
                (qg_conserves_or_left hCons23)
              have hU0' := qg_withDom_qqbarReal_mono_sep hExt56
                (by framecalc using hm6 : (WithDom (QqbarRealAt st5 uPtr vu.1) dU0 ⋆ _) m6)
              have hV1' := qg_withDom_qqbarReal_mono_sep hExt56
                (by framecalc using hU0' : (WithDom (QqbarRealAt st5 (vPtr + 104#64) vv.2) dV1 ⋆
                  _) m6)
              have hDead := qg_memDom_of_2 (by framecalc using hV1' :
                (WithDom (QqbarRealAt st5 t (vu.1 * vv.2)) d0' ⋆
                 WithDom (QqbarSlot (t + 104#64)) d1' ⋆ _) m6)
              have hOut := hRepackUV st6 _ m6 (by framecalc using hDead)
              exact hJ 0#64 m6 ⟨sgnJ, st6, ar3, fun k => d0' k ∨ d1' k, Or.inl rfl, hwf6, hExtJ6,
                hwfAr3, hExtAr03, hCons03, fun h => absurd h (by decide), by framecalc using hOut⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hExtAr02 := ArenaState.Extends.trans hExt01 hExt12
            have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01'
              (qg_conserves_or_right hCons12)
            have hU1' := qg_withDom_qqbarReal_mono_sep hExtJ5
              (by framecalc using hm5 : (WithDom (QqbarRealAt stJ (uPtr + 104#64) vu.2) dU1 ⋆ _) m5)
            have hV0' := qg_withDom_qqbarReal_mono_sep hExtJ5
              (by framecalc using hU1' : (WithDom (QqbarRealAt stJ vPtr vv.1) dV0 ⋆ _) m5)
            have hDead := qg_memDom_of_2 (by framecalc using hV0' :
              (WithDom (QqbarSlot t) d0' ⋆
               WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆ _) m5)
            have hOut := hRepackUV st5 _ m5 (by framecalc using hDead)
            exact hJ 0#64 m5 ⟨sgnJ, st5, ar2, fun k => d0' k ∨ inRange (t + 104#64) 104 k,
              Or.inl rfl, hwf5, hExtJ5, hwfAr2, hExtAr02, hCons02, fun h => absurd h (by decide),
              by framecalc using hOut⟩
  · fbranch hwNz hwZ
    · rcases hwRes with ⟨h0, _⟩ | ⟨hwEq, _, h40Le, hm1⟩
      · exact absurd h0 hwNz
      subst w
      have hal40 : (((if (40#64 : BitVec 64).toNat = 0 then 8
          else (40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 40 := by decide
      rw [show (40 : BitVec 64) = 40#64 from rfl, hal40] at h40Le hm1
      obtain ⟨hLt', hPos', hFit'⟩ := arbCtxPtrs_sub_bounds hc0Lt hsPos hsFit h40Le
      have hSubCtx := acbCtxPtrs_to_arbCtx hLt' hPos' hFit'
        (by unfold AcbCtxPtrs; framecalc using hm1 :
          (AcbCtxPtrs arbPtr poolPtr st (s0 + 40#64) (c0 - 40) ⋆
            (region s0 40 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
              cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
              FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr oldSgn ⋆
             WithDom (QqbarVec2At st uPtr vu) dU ⋆ WithDom (QqbarVec2At st vPtr vv) dV ⋆ R)) m1)
      have hSl := sep_mono (P' := ArbSlot s0) (fun _ h => q_region40_to_arbSlot h)
        (by framecalc using hSubCtx : (region s0 40 ⋆ _) m1)
      obtain ⟨ux, uy, Ru, hux, huy, hmU, hPackU⟩ := qg_withDom_vec2_unpack_re
        (by framecalc using hSl : (WithDom (QqbarVec2At st uPtr vu) dU ⋆ _) m1)
      obtain ⟨vx, vy, Rv, hvx, hvy, hmV, hPackV⟩ := qg_withDom_vec2_unpack_re
        (by framecalc using hmU : (WithDom (QqbarVec2At st vPtr vv) dV ⋆ _) m1)
      fjoin_vars (inv := fun fastOk mJ =>
        ∃ (stJ : PoolState) (sgnJ : BitVec 64),
          (fastOk = 0#64 ∨ fastOk = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
          (fastOk = 1#64 → sgnJ = BitVec.ofInt 64 (cross2dSgn vu vv)) ∧
          (ArbCtxPtrs arbPtr poolPtr stJ (s0 + 40#64) (c0 - 40) ⋆ ArbSlot s0 ⋆
            cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
            cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           cell64 sgnPtr sgnJ ⋆ ArbAt stJ (uPtr + 24#64) ux ⋆ ArbAt stJ (uPtr + 128#64) uy ⋆
           ArbAt stJ (vPtr + 24#64) vx ⋆ ArbAt stJ (vPtr + 128#64) vy ⋆ Ru ⋆ Rv ⋆ R) mJ)
      · rintro ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert, hmJ⟩
        have hReg := sep_mono (P' := region s0 40) (fun _ h => q_arbSlot_to_region40 h)
          (by framecalc using hmJ : (ArbSlot s0 ⋆ _) mJ)
        have hV' := hPackV stJ _ mJ hExtJ (by framecalc using hReg)
        have hU' := hPackU stJ _ mJ hExtJ (by framecalc using hV')
        exact hJ fastOk mJ ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert,
          Or.inr ⟨rfl, h40Le, by framecalc using hU'⟩⟩
      · refine wp_call_spec hArbDet2 ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨poolPtr, s0 + 40#64, st, c0 - 40, ux, uy, vx, vy, _, hwfSt,
          by rw [qg_arbCtx_eq]; framecalc using hmV,
          fun rcD st2 vw m2 _ hwf2 hExt2 => ⟨fun h1 hInc hm2 => ?_, fun h0 hm2 => ?_⟩⟩
        · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [qg_arbCtx_eq] at hm2
          refine qg_arb_sgn_filter_step hSgnFilt hwf2 (by framecalc using hm2 :
            (ArbCtxPtrs arbPtr poolPtr st2 (s0 + 40#64) (c0 - 40) ⋆
             cell64 sgnPtr oldSgn ⋆ ArbAt st2 s0 vw ⋆ _) m2)
            (fun rcF sgn3 m3 hF01 hFCert hm3 => ?_)
          dsimp only; wp_unfold
          have hSl3 := q_arbAt_to_slot_sep (by framecalc using hm3 : (ArbAt st2 s0 vw ⋆ _) m3)
          exact hJ rcF m3 ⟨st2, sgn3, hF01, hwf2, hExt2,
            fun h1' => hFCert h1' (cross2dVal vu vv) (hInc vu.1 vu.2 vv.1 vv.2 hux huy hvx hvy),
            by framecalc using hSl3⟩
        · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          rw [qg_arbCtx_eq] at hm2
          exact hJ 0#64 m2 ⟨st2, oldSgn, Or.inl rfl, hwf2, hExt2,
            fun h => absurd h (by decide), by framecalc using hm2⟩
    · rcases hwRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hCtx := acbCtxPtrs_to_arbCtx hc0Lt hsPos hsFit
          (by unfold AcbCtxPtrs; framecalc using hm1 :
            (AcbCtxPtrs arbPtr poolPtr st s0 c0 ⋆
              (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
                cell64 sgnPtr oldSgn ⋆ WithDom (QqbarVec2At st uPtr vu) dU ⋆
               WithDom (QqbarVec2At st vPtr vv) dV ⋆ R)) m1)
        exact hJ 0#64 m1 ⟨st, oldSgn, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
          fun h => absurd h (by decide), Or.inl ⟨hwZ, by framecalc using hCtx⟩⟩
      · exact absurd hwZ hne

private theorem brep_qqbar_orient2d_exact_step {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 sgnPtr aPtr bPtr cPtr dv : BitVec 64}
    {c0 : Nat} {stJ : PoolState} {ar ar1 : ArenaState} {sgnJ : BitVec 64}
    {va vb vc : Pt2} {dA dB dC : BitVec 64 → Prop} {R : Mem 64 → Prop} {m6 : Mem 64}
    {Q : Post [i64]} {X : XPost} {j : Cont [i64]}
    (hSub : Γ.Has "qqbar_sub" qqbarSubFullSpec)
    (hCross2d : Γ.Has "brep_qqbar_cross2d_sgn" brepQqbarCross2dSgnSpec)
    (hwfJ : stJ.Wf) (hwf1 : ar1.Wf)
    (hExt01 : ar.clearRetired.Extends ar1)
    (hCons01' : ar.clearRetired.Conserves ar1 (fun _ => False)
      (fun k => inRange dv 104 k ∨ inRange (dv + 104#64) 104 k ∨
        inRange (dv + 208#64) 104 k ∨ inRange (dv + 312#64) 104 k))
    (hm6 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ ar1 s0 c0 ⋆
      WithDom (QqbarSlot dv) (inRange dv 104) ⋆
      WithDom (QqbarSlot (dv + 104#64)) (inRange (dv + 104#64) 104) ⋆
      WithDom (QqbarSlot (dv + 208#64)) (inRange (dv + 208#64) 104) ⋆
      WithDom (QqbarSlot (dv + 312#64)) (inRange (dv + 312#64) 104) ⋆
      MemDom ar.retired ⋆ cell64 sgnPtr sgnJ ⋆
      WithDom (QqbarVec2At stJ aPtr va) dA ⋆ WithDom (QqbarVec2At stJ bPtr vb) dB ⋆
      WithDom (QqbarVec2At stJ cPtr vc) dC ⋆ R) m6)
    (hJ : ∀ (rc : BitVec 64) (mK : Mem 64),
      (∃ (sgnK : BitVec 64) (stK : PoolState) (arK : ArenaState) (dDead : BitVec 64 → Prop),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) ∧ stK.Wf ∧ stJ.Extends stK ∧
        arK.Wf ∧ ar.clearRetired.Extends arK ∧
          ar.clearRetired.Conserves arK (fun _ => False) dDead ∧
        (rc = 1#64 → sgnK = BitVec.ofInt 64 (orient2dSgn va vb vc)) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK s0 c0 ⋆
         cell64 sgnPtr sgnK ⋆ WithDom (QqbarVec2At stK aPtr va) dA ⋆
         WithDom (QqbarVec2At stK bPtr vb) dB ⋆ WithDom (QqbarVec2At stK cPtr vc) dC ⋆
         MemDom dDead ⋆ MemDom ar.retired ⋆ R) mK) → j (rc, ()) mK) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_sub"
        (Arg.var ctxPtr, Arg.var dv, Arg.var bPtr, Arg.var aPtr, ()) fun p1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var p1.fst, Arg.imm 0, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var dv, Arg.imm 104, ()) } fun dv1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var bPtr, Arg.imm 104, ()) } fun b1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var aPtr, Arg.imm 104, ()) } fun a1 =>
                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_sub"
                    (Arg.var ctxPtr, Arg.var dv1.fst, Arg.var b1.fst, Arg.var a1.fst, ()) fun p2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                args := (Arg.var p2.fst, Arg.imm 0, ()) } fun c2 =>
                      Expr.jnz (Arg.var c2.fst)
                        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_sub"
                          (Arg.var ctxPtr, Arg.var (dv + 208#64), Arg.var cPtr, Arg.var aPtr, ())
                          fun p3 =>
                          Expr.let_ { sig := [i64, i64], code :=
                            OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                      args := (Arg.var p3.fst, Arg.imm 0, ()) } fun c3 =>
                            Expr.jnz (Arg.var c3.fst)
                              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var (dv + 208#64), Arg.imm 104, ()) }
                                fun d1y =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var cPtr, Arg.imm 104, ()) } fun c1p =>
                                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var aPtr, Arg.imm 104, ()) } fun a1p =>
                                    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_sub"
                                      (Arg.var ctxPtr, Arg.var d1y.fst, Arg.var c1p.fst,
                                       Arg.var a1p.fst, ()) fun p4 =>
                                      Expr.let_ { sig := [i64, i64],
                                                  code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                                  args := (Arg.var p4.fst, Arg.imm 0, ()) }
                                        fun c4 =>
                                        Expr.jnz (Arg.var c4.fst)
                                          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                            "brep_qqbar_cross2d_sgn"
                                            (Arg.var ctxPtr, Arg.var sgnPtr, Arg.var dv,
                                             Arg.var (dv + 208#64), ()) fun p5 =>
                                            Expr.jump j (Arg.var p5.fst, ()))
                                          (Expr.jump j (Arg.imm 0, ())))
                              (Expr.jump j (Arg.imm 0, ())))
                        (Expr.jump j (Arg.imm 0, ())))
            (Expr.jump j (Arg.imm 0, ()))) m6 := by
  let ar0 : ArenaState := ar.clearRetired
  obtain ⟨dA0, dA1, hdA, hmA⟩ := qg_withDom_vec2At_unpack
    (by framecalc using hm6 : (WithDom (QqbarVec2At stJ aPtr va) dA ⋆ _) m6)
  obtain ⟨dB0, dB1, hdB, hmB⟩ := qg_withDom_vec2At_unpack
    (by framecalc using hmA : (WithDom (QqbarVec2At stJ bPtr vb) dB ⋆ _) m6)
  obtain ⟨dC0, dC1, hdC, hmC⟩ := qg_withDom_vec2At_unpack
    (by framecalc using hmB : (WithDom (QqbarVec2At stJ cPtr vc) dC ⋆ _) m6)
  have hRepackABC : ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
      (WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆
       WithDom (QqbarRealAt st' (aPtr + 104#64) va.2) dA1 ⋆
       WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
       WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2) dB1 ⋆
       WithDom (QqbarRealAt st' cPtr vc.1) dC0 ⋆
       WithDom (QqbarRealAt st' (cPtr + 104#64) vc.2) dC1 ⋆ R') m' →
      (WithDom (QqbarVec2At st' aPtr va) dA ⋆ WithDom (QqbarVec2At st' bPtr vb) dB ⋆
       WithDom (QqbarVec2At st' cPtr vc) dC ⋆ R') m' := by
    intro st' R' m' hIn
    have h1 := qg_withDom_vec2At_pack (p := aPtr) (v := va) (m := m') (by framecalc using hIn :
      (WithDom (QqbarRealAt st' aPtr va.1) dA0 ⋆
       WithDom (QqbarRealAt st' (aPtr + 104#64) va.2) dA1 ⋆ _) m')
    rw [withDom_congr (fun k => (hdA k).symm)] at h1
    have h2 := qg_withDom_vec2At_pack (p := bPtr) (v := vb) (m := m') (by framecalc using h1 :
      (WithDom (QqbarRealAt st' bPtr vb.1) dB0 ⋆
       WithDom (QqbarRealAt st' (bPtr + 104#64) vb.2) dB1 ⋆ _) m')
    rw [withDom_congr (fun k => (hdB k).symm)] at h2
    have h3 := qg_withDom_vec2At_pack (p := cPtr) (v := vc) (m := m') (by framecalc using h2 :
      (WithDom (QqbarRealAt st' cPtr vc.1) dC0 ⋆
       WithDom (QqbarRealAt st' (cPtr + 104#64) vc.2) dC1 ⋆ _) m')
    rw [withDom_congr (fun k => (hdC k).symm)] at h3
    framecalc using h3
  refine qg_qqbar_bin_real_dom_step hSub (cComplex_real_sub vb.1 va.1) hwfJ hwf1
    (by framecalc using hmC :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ ar1 s0 c0 ⋆
       WithDom (QqbarSlot dv) (inRange dv 104) ⋆
       WithDom (QqbarRealAt stJ bPtr vb.1) dB0 ⋆
       WithDom (QqbarRealAt stJ aPtr va.1) dA0 ⋆ _) m6)
    (fun rc1 st7 ar2 d0' m7 _ hwf7 hExtJ7 hwfAr2 hExt12 hCons12 =>
      ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩)
  · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    have hExtAr02 := ArenaState.Extends.trans hExt01 hExt12
    have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01'
      (qg_conserves_or_right hCons12)
    have hB1 := qg_withDom_qqbarReal_mono_sep hExtJ7
      (by framecalc using hm7 : (WithDom (QqbarRealAt stJ (bPtr + 104#64) vb.2) dB1 ⋆ _) m7)
    have hA1 := qg_withDom_qqbarReal_mono_sep hExtJ7
      (by framecalc using hB1 : (WithDom (QqbarRealAt stJ (aPtr + 104#64) va.2) dA1 ⋆ _) m7)
    refine qg_qqbar_bin_real_dom_step hSub (cComplex_real_sub vb.2 va.2) hwf7 hwfAr2
      (by framecalc using hA1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar2 s0 c0 ⋆
         WithDom (QqbarSlot (dv + 104#64)) (inRange (dv + 104#64) 104) ⋆
         WithDom (QqbarRealAt st7 (bPtr + 104#64) vb.2) dB1 ⋆
         WithDom (QqbarRealAt st7 (aPtr + 104#64) va.2) dA1 ⋆ _) m7)
      (fun rc2 st8 ar3 d1' m8 _ hwf8 hExt78 hwfAr3 hExt23 hCons23 =>
        ⟨fun h1 hm8 => ?_, fun h0 hm8 => ?_⟩)
    · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hExtJ8 := PoolState.Extends.trans hExtJ7 hExt78
      have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23
      have hCons03 := ArenaState.Conserves.trans hExtAr02 hExt23 hwfAr3 hCons02
        (qg_conserves_or_left (qg_conserves_or_right hCons23))
      have hC0 := qg_withDom_qqbarReal_mono_sep hExtJ8
        (by framecalc using hm8 : (WithDom (QqbarRealAt stJ cPtr vc.1) dC0 ⋆ _) m8)
      have hA0 := qg_withDom_qqbarReal_mono_sep hExt78
        (by framecalc using hC0 : (WithDom (QqbarRealAt st7 aPtr va.1) dA0 ⋆ _) m8)
      refine qg_qqbar_bin_real_dom_step hSub (cComplex_real_sub vc.1 va.1) hwf8 hwfAr3
        (by framecalc using hA0 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st8 ar3 s0 c0 ⋆
           WithDom (QqbarSlot (dv + 208#64)) (inRange (dv + 208#64) 104) ⋆
           WithDom (QqbarRealAt st8 cPtr vc.1) dC0 ⋆
           WithDom (QqbarRealAt st8 aPtr va.1) dA0 ⋆ _) m8)
        (fun rc3 st9 ar4 d2' m9 _ hwf9 hExt89 hwfAr4 hExt34 hCons34 =>
          ⟨fun h1 hm9 => ?_, fun h0 hm9 => ?_⟩)
      · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        have hExtJ9 := PoolState.Extends.trans hExtJ8 hExt89
        have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExt34
        have hCons04 := ArenaState.Conserves.trans hExtAr03 hExt34 hwfAr4 hCons03
          (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_right hCons34)))
        have hC1 := qg_withDom_qqbarReal_mono_sep hExtJ9
          (by framecalc using hm9 :
            (WithDom (QqbarRealAt stJ (cPtr + 104#64) vc.2) dC1 ⋆ _) m9)
        have hA1' := qg_withDom_qqbarReal_mono_sep hExt89
          (by framecalc using hC1 :
            (WithDom (QqbarRealAt st8 (aPtr + 104#64) va.2) dA1 ⋆ _) m9)
        have h312 : dv + 208#64 + 104#64 = dv + 312#64 := by rw [BitVec.add_assoc]; rfl
        rw [show dv + 208#64 + (104 : BitVec 64) = dv + 312#64 from h312]
        refine qg_qqbar_bin_real_dom_step hSub (cComplex_real_sub vc.2 va.2) hwf9 hwfAr4
          (by framecalc using hA1' :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st9 ar4 s0 c0 ⋆
             WithDom (QqbarSlot (dv + 312#64)) (inRange (dv + 312#64) 104) ⋆
             WithDom (QqbarRealAt st9 (cPtr + 104#64) vc.2) dC1 ⋆
             WithDom (QqbarRealAt st9 (aPtr + 104#64) va.2) dA1 ⋆ _) m9)
          (fun rc4 stA ar5 d3' mA _ hwfA hExt9A hwfAr5 hExt45 hCons45 =>
            ⟨fun h1 hmA => ?_, fun h0 hmA => ?_⟩)
        · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          have hExtJA := PoolState.Extends.trans hExtJ9 hExt9A
          have hExt7A := PoolState.Extends.trans hExt78 (PoolState.Extends.trans hExt89 hExt9A)
          have hExt8A := PoolState.Extends.trans hExt89 hExt9A
          have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExt45
          have hCons05 := ArenaState.Conserves.trans hExtAr04 hExt45 hwfAr5 hCons04
            (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_left hCons45)))
          have hD0 := qg_withDom_qqbarReal_mono_sep hExt7A
            (by framecalc using hmA : (WithDom (QqbarRealAt st7 dv (vb.1 - va.1)) d0' ⋆ _) mA)
          have hD1 := qg_withDom_qqbarReal_mono_sep hExt8A
            (by framecalc using hD0 :
              (WithDom (QqbarRealAt st8 (dv + 104#64) (vb.2 - va.2)) d1' ⋆ _) mA)
          have hD2 := qg_withDom_qqbarReal_mono_sep hExt9A
            (by framecalc using hD1 :
              (WithDom (QqbarRealAt st9 (dv + 208#64) (vc.1 - va.1)) d2' ⋆ _) mA)
          have hV0 := qg_withDom_vec2At_pack (p := dv) (v := vec2Sub vb va) (m := mA)
            (by framecalc using hD2 :
              (WithDom (QqbarRealAt stA dv (vb.1 - va.1)) d0' ⋆
               WithDom (QqbarRealAt stA (dv + 104#64) (vb.2 - va.2)) d1' ⋆ _) mA)
          have hV1 := qg_withDom_vec2At_pack (p := dv + 208#64) (v := vec2Sub vc va)
            (m := mA) (by dsimp only [vec2Sub]; rw [h312]; framecalc using hV0)
          refine wp_call_spec hCross2d ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, stA, ar5, sgnJ,
            vec2Sub vb va, vec2Sub vc va, fun k => d0' k ∨ d1' k, fun k => d2' k ∨ d3' k, _,
            hwfA, hwfAr5, by rw [qg_qqbarCtx_eq]; framecalc using hV1,
            fun rcC sgnC stB mB hTri hwfB hExtAB hCertC hmB => ?_⟩
          dsimp only; wp_unfold; rw [qg_qqbarCtx_eq] at hmB
          have hExt7B := PoolState.Extends.trans hExt7A hExtAB
          have hExt8B := PoolState.Extends.trans hExt8A hExtAB
          have hExt9B := PoolState.Extends.trans hExt9A hExtAB
          have hA0' := qg_withDom_qqbarReal_mono_sep hExt9B
            (by framecalc using hmB : (WithDom (QqbarRealAt st9 aPtr va.1) dA0 ⋆ _) mB)
          have hA1'' := qg_withDom_qqbarReal_mono_sep hExtAB
            (by framecalc using hA0' : (WithDom (QqbarRealAt stA (aPtr + 104#64) va.2) dA1 ⋆ _) mB)
          have hB0' := qg_withDom_qqbarReal_mono_sep hExt7B
            (by framecalc using hA1'' : (WithDom (QqbarRealAt st7 bPtr vb.1) dB0 ⋆ _) mB)
          have hB1' := qg_withDom_qqbarReal_mono_sep hExt8B
            (by framecalc using hB0' : (WithDom (QqbarRealAt st8 (bPtr + 104#64) vb.2) dB1 ⋆ _) mB)
          have hC0' := qg_withDom_qqbarReal_mono_sep hExt9B
            (by framecalc using hB1' : (WithDom (QqbarRealAt st9 cPtr vc.1) dC0 ⋆ _) mB)
          have hC1' := qg_withDom_qqbarReal_mono_sep hExtAB
            (by framecalc using hC0' : (WithDom (QqbarRealAt stA (cPtr + 104#64) vc.2) dC1 ⋆ _) mB)
          have hDead := qg_memDom_of_2 (by framecalc using hC1' :
            (WithDom (QqbarVec2At stB dv (vec2Sub vb va)) (fun k => d0' k ∨ d1' k) ⋆
             WithDom (QqbarVec2At stB (dv + 208#64) (vec2Sub vc va))
               (fun k => d2' k ∨ d3' k) ⋆ _) mB)
          have hConsF : ar0.Conserves ar5 (fun _ => False)
              (fun k => (d0' k ∨ d1' k) ∨ (d2' k ∨ d3' k)) :=
            qg_conserves_congr hCons05 (fun _ => Iff.rfl) (fun k => by grind)
          have hOut := hRepackABC stB _ mB (by framecalc using hDead)
          exact hJ rcC mB ⟨sgnC, stB, ar5, fun k => (d0' k ∨ d1' k) ∨ (d2' k ∨ d3' k),
            hTri, hwfB, PoolState.Extends.trans hExtJA hExtAB, hwfAr5, hExtAr05, hConsF,
            fun h1' => hCertC h1', by framecalc using hOut⟩
        · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          have hExtJA := PoolState.Extends.trans hExtJ9 hExt9A
          have hExt7A := PoolState.Extends.trans hExt78 (PoolState.Extends.trans hExt89 hExt9A)
          have hExt8A := PoolState.Extends.trans hExt89 hExt9A
          have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExt45
          have hCons05 := ArenaState.Conserves.trans hExtAr04 hExt45 hwfAr5 hCons04
            (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_left hCons45)))
          have hA0' := qg_withDom_qqbarReal_mono_sep hExt9A
            (by framecalc using hmA : (WithDom (QqbarRealAt st9 aPtr va.1) dA0 ⋆ _) mA)
          have hB0' := qg_withDom_qqbarReal_mono_sep hExt7A
            (by framecalc using hA0' : (WithDom (QqbarRealAt st7 bPtr vb.1) dB0 ⋆ _) mA)
          have hB1' := qg_withDom_qqbarReal_mono_sep hExt8A
            (by framecalc using hB0' : (WithDom (QqbarRealAt st8 (bPtr + 104#64) vb.2) dB1 ⋆ _) mA)
          have hC0' := qg_withDom_qqbarReal_mono_sep hExt9A
            (by framecalc using hB1' : (WithDom (QqbarRealAt st9 cPtr vc.1) dC0 ⋆ _) mA)
          have hDead := qg_memDom_of_4 (by framecalc using hC0' :
            (WithDom (QqbarRealAt st7 dv (vb.1 - va.1)) d0' ⋆
             WithDom (QqbarRealAt st8 (dv + 104#64) (vb.2 - va.2)) d1' ⋆
             WithDom (QqbarRealAt st9 (dv + 208#64) (vc.1 - va.1)) d2' ⋆
             WithDom (QqbarSlot (dv + 312#64)) d3' ⋆ _) mA)
          have hOut := hRepackABC stA _ mA (by framecalc using hDead)
          exact hJ 0#64 mA ⟨sgnJ, stA, ar5, fun k => d0' k ∨ d1' k ∨ d2' k ∨ d3' k,
            Or.inl rfl, hwfA, hExtJA, hwfAr5, hExtAr05, hCons05,
            fun h => absurd h (by decide), by framecalc using hOut⟩
      · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        have hExtJ9 := PoolState.Extends.trans hExtJ8 hExt89
        have hExt79 := PoolState.Extends.trans hExt78 hExt89
        have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExt34
        have hCons04 := ArenaState.Conserves.trans hExtAr03 hExt34 hwfAr4 hCons03
          (qg_conserves_or_left (qg_conserves_or_left (qg_conserves_or_right hCons34)))
        have hA1' := qg_withDom_qqbarReal_mono_sep hExt89
          (by framecalc using hm9 : (WithDom (QqbarRealAt st8 (aPtr + 104#64) va.2) dA1 ⋆ _) m9)
        have hB0' := qg_withDom_qqbarReal_mono_sep hExt79
          (by framecalc using hA1' : (WithDom (QqbarRealAt st7 bPtr vb.1) dB0 ⋆ _) m9)
        have hB1' := qg_withDom_qqbarReal_mono_sep hExt89
          (by framecalc using hB0' : (WithDom (QqbarRealAt st8 (bPtr + 104#64) vb.2) dB1 ⋆ _) m9)
        have hC1' := qg_withDom_qqbarReal_mono_sep hExtJ9
          (by framecalc using hB1' : (WithDom (QqbarRealAt stJ (cPtr + 104#64) vc.2) dC1 ⋆ _) m9)
        have hDead := qg_memDom_of_4 (by framecalc using hC1' :
          (WithDom (QqbarRealAt st7 dv (vb.1 - va.1)) d0' ⋆
           WithDom (QqbarRealAt st8 (dv + 104#64) (vb.2 - va.2)) d1' ⋆
           WithDom (QqbarSlot (dv + 208#64)) d2' ⋆
           WithDom (QqbarSlot (dv + 312#64)) (inRange (dv + 312#64) 104) ⋆ _) m9)
        have hOut := hRepackABC st9 _ m9 (by framecalc using hDead)
        exact hJ 0#64 m9 ⟨sgnJ, st9, ar4,
          fun k => d0' k ∨ d1' k ∨ d2' k ∨ inRange (dv + 312#64) 104 k,
          Or.inl rfl, hwf9, hExtJ9, hwfAr4, hExtAr04, hCons04,
          fun h => absurd h (by decide), by framecalc using hOut⟩
    · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
      have hExtJ8 := PoolState.Extends.trans hExtJ7 hExt78
      have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23
      have hCons03 := ArenaState.Conserves.trans hExtAr02 hExt23 hwfAr3 hCons02
        (qg_conserves_or_left (qg_conserves_or_right hCons23))
      have hA0' := qg_withDom_qqbarReal_mono_sep hExt78
        (by framecalc using hm8 : (WithDom (QqbarRealAt st7 aPtr va.1) dA0 ⋆ _) m8)
      have hB0' := qg_withDom_qqbarReal_mono_sep hExt78
        (by framecalc using hA0' : (WithDom (QqbarRealAt st7 bPtr vb.1) dB0 ⋆ _) m8)
      have hC0' := qg_withDom_qqbarReal_mono_sep hExtJ8
        (by framecalc using hB0' : (WithDom (QqbarRealAt stJ cPtr vc.1) dC0 ⋆ _) m8)
      have hC1' := qg_withDom_qqbarReal_mono_sep hExtJ8
        (by framecalc using hC0' : (WithDom (QqbarRealAt stJ (cPtr + 104#64) vc.2) dC1 ⋆ _) m8)
      have hDead := qg_memDom_of_4 (by framecalc using hC1' :
        (WithDom (QqbarRealAt st7 dv (vb.1 - va.1)) d0' ⋆
         WithDom (QqbarSlot (dv + 104#64)) d1' ⋆
         WithDom (QqbarSlot (dv + 208#64)) (inRange (dv + 208#64) 104) ⋆
         WithDom (QqbarSlot (dv + 312#64)) (inRange (dv + 312#64) 104) ⋆ _) m8)
      have hOut := hRepackABC st8 _ m8 (by framecalc using hDead)
      exact hJ 0#64 m8 ⟨sgnJ, st8, ar3,
        fun k => d0' k ∨ d1' k ∨ inRange (dv + 208#64) 104 k ∨ inRange (dv + 312#64) 104 k,
        Or.inl rfl, hwf8, hExtJ8, hwfAr3, hExtAr03, hCons03,
        fun h => absurd h (by decide), by framecalc using hOut⟩
  · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    have hExtAr02 := ArenaState.Extends.trans hExt01 hExt12
    have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01'
      (qg_conserves_or_right hCons12)
    have hA1' := qg_withDom_qqbarReal_mono_sep hExtJ7
      (by framecalc using hm7 : (WithDom (QqbarRealAt stJ (aPtr + 104#64) va.2) dA1 ⋆ _) m7)
    have hB1' := qg_withDom_qqbarReal_mono_sep hExtJ7
      (by framecalc using hA1' : (WithDom (QqbarRealAt stJ (bPtr + 104#64) vb.2) dB1 ⋆ _) m7)
    have hC0' := qg_withDom_qqbarReal_mono_sep hExtJ7
      (by framecalc using hB1' : (WithDom (QqbarRealAt stJ cPtr vc.1) dC0 ⋆ _) m7)
    have hC1' := qg_withDom_qqbarReal_mono_sep hExtJ7
      (by framecalc using hC0' : (WithDom (QqbarRealAt stJ (cPtr + 104#64) vc.2) dC1 ⋆ _) m7)
    have hDead := qg_memDom_of_4 (by framecalc using hC1' :
      (WithDom (QqbarSlot dv) d0' ⋆
       WithDom (QqbarSlot (dv + 104#64)) (inRange (dv + 104#64) 104) ⋆
       WithDom (QqbarSlot (dv + 208#64)) (inRange (dv + 208#64) 104) ⋆
       WithDom (QqbarSlot (dv + 312#64)) (inRange (dv + 312#64) 104) ⋆ _) m7)
    have hOut := hRepackABC st7 _ m7 (by framecalc using hDead)
    exact hJ 0#64 m7 ⟨sgnJ, st7, ar2,
      fun k => d0' k ∨ inRange (dv + 104#64) 104 k ∨
        inRange (dv + 208#64) 104 k ∨ inRange (dv + 312#64) 104 k,
      Or.inl rfl, hwf7, hExtJ7, hwfAr2, hExtAr02, hCons02,
      fun h => absurd h (by decide), by framecalc using hOut⟩

/-- `18`: `brep_qqbar_orient2d` WP proof. -/
public theorem brep_qqbar_orient2d_wp (Γ : Env)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hArbDet2 : Γ.Has "brep_arb_det2" brepArbDet2Spec)
    (hSgnFilt : Γ.Has "brep_arb_sgn_filter" brepArbSgnFilterSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hSub : Γ.Has "qqbar_sub" qqbarSubFullSpec)
    (hCross2d : Γ.Has "brep_qqbar_cross2d_sgn" brepQqbarCross2dSgnSpec) :
    ∀ xs m Q X, brepQqbarOrient2dSpec xs m Q X →
      Func.wp Γ brep_qqbar_orient2d.body xs m Q X := by
  rintro ⟨ctxPtr, sgnPtr, aPtr, bPtr, cPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, va, vb, vc, dA, dB, dC, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_orient2d, brep_qqbar_orient2d_body]
  rw [qg_qqbarCtx_eq] at hm
  have hArb0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  obtain ⟨hc0Lt, hsPos, hsFit, hmAcb⟩ := arbCtxPtrs_to_acbCtx hArb0
  have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
    loadVal_cell64 (by framecalc using hArb0)
  have hldS0 : loadVal m i64 (arbPtr + 8#64) = some s0 := arbCtxPtrs_load_scr hArb0
  have hldC0 : loadVal m i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 c0) :=
    arbCtxPtrs_load_cap hArb0
  wp_unfold; refine ⟨arbPtr, hldArb, s0, hldS0, BitVec.ofNat 64 c0, hldC0, ?_⟩
  refine wp_call_spec hArbAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, BiPool.At poolPtr st ⋆ cell64 ctxPtr polyPtr ⋆
    cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr oldSgn ⋆
    WithDom (QqbarVec2At st aPtr va) dA ⋆ WithDom (QqbarVec2At st bPtr vb) dB ⋆
    WithDom (QqbarVec2At st cPtr vc) dC ⋆ R,
    hc0Lt, hsPos, hsFit, by unfold AcbCtxPtrs at hmAcb; framecalc using hmAcb,
    fun w m1 hwRes => ?_⟩
  dsimp only
  fjoin_vars (inv := fun fastOk mJ =>
    ∃ (stJ : PoolState) (sgnJ : BitVec 64),
      (fastOk = 0#64 ∨ fastOk = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      (fastOk = 1#64 → sgnJ = BitVec.ofInt 64 (orient2dSgn va vb vc)) ∧
      ((w = 0#64 ∧
        (ArbCtxPtrs arbPtr poolPtr stJ s0 c0 ⋆ cell64 ctxPtr polyPtr ⋆
          cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr sgnJ ⋆
         WithDom (QqbarVec2At stJ aPtr va) dA ⋆ WithDom (QqbarVec2At stJ bPtr vb) dB ⋆
         WithDom (QqbarVec2At stJ cPtr vc) dC ⋆ R) mJ) ∨
       (w = s0 ∧ 200 ≤ c0 ∧
        (ArbCtxPtrs arbPtr poolPtr stJ (s0 + 200#64) (c0 - 200) ⋆ region s0 200 ⋆
          cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
         cell64 sgnPtr sgnJ ⋆ WithDom (QqbarVec2At stJ aPtr va) dA ⋆
         WithDom (QqbarVec2At stJ bPtr vb) dB ⋆ WithDom (QqbarVec2At stJ cPtr vc) dC ⋆ R) mJ)))
  · rintro ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert, hCase⟩
    obtain ⟨hokS, hokC, hmR⟩ := qg_arb_restore_to_qqbar (m := mJ) (used := 200)
      (R := cell64 sgnPtr sgnJ ⋆ WithDom (QqbarVec2At stJ aPtr va) dA ⋆
      WithDom (QqbarVec2At stJ bPtr vb) dB ⋆ WithDom (QqbarVec2At stJ cPtr vc) dC ⋆
        R) hc0Lt hsPos hsFit
      (hCase.imp (fun ⟨h0, hm⟩ => ⟨h0, by framecalc using hm⟩)
        (fun ⟨h0, hL, hm⟩ => ⟨h0, hL, by framecalc using hm⟩))
    wp_unfold; refine ⟨hokS, hokC, ?_⟩
    fbranch hFastNz hFastZ
    · have h1 : fastOk = 1#64 := h01.resolve_left hFastNz
      exact hQ 1#64 sgnJ stJ _ (Or.inr (Or.inl rfl)) hwfJ hExtJ
        (fun _ => hFastCert h1) (by rw [qg_qqbarCtx_eq]; framecalc using hmR)
    · let ar0 : ArenaState := ar.clearRetired
      have hwf0 : ar0.Wf := ArenaState.Wf.clearRetired hwfAr
      have hret0 : ∀ k, ar0.retired k ↔ False := fun _ => Iff.rfl
      obtain ⟨hc0Lt', hsPos', hsFit', hldPoly, hldAr, hldTop, hu0⟩ := qg_enter_frame_unpack hmR
      refine ⟨polyPtr, hldPoly, arenaPtr, hldAr, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar0, _, hwf0, by framecalc using hu0, fun dv m2 hdvRes => ?_⟩
      dsimp only; fbranch hdvZ hdvNz
      · rcases hdvRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
        · wp_unfold
          have hBack := qg_arena_fail_back (m := m2) hc0Lt' hsPos' hsFit'
            (by dsimp only [ar0] at hm2; framecalc using hm2)
          exact hQ 0#64 sgnJ stJ m2 (Or.inl rfl) hwfJ hExtJ
            (fun h => absurd h (by decide)) (by framecalc using hBack)
        · exact absurd hdvZ hne
      · rcases hdvRes with ⟨h0, _⟩ | ⟨hdvEq, _, h416Le, hwf1, hExt01, hm2⟩
        · exact absurd h0 hdvNz
        have hal416 : (((if (2#64 * 208#64 : BitVec 64).toNat = 0 then 8
            else (2#64 * 208#64 : BitVec 64).toNat) + 7) / 8) * 8 = 416 := by decide
        rw [show (2 : BitVec 64) * 208 = 2#64 * 208#64 from rfl, hal416] at h416Le hwf1 hExt01 hm2
        let ar1 : ArenaState := ar0.bump 416
        have hCons01 : ar0.Conserves ar1 (fun _ => False) (inRange dv 416) :=
          qg_conserves_bump hret0 (fun k => by rw [hdvEq])
        have hCons01' : ar0.Conserves ar1 (fun _ => False)
            (fun k => inRange dv 104 k ∨ inRange (dv + 104#64) 104 k ∨
              inRange (dv + 208#64) 104 k ∨ inRange (dv + 312#64) 104 k) :=
          qg_conserves_congr hCons01 (fun _ => Iff.rfl) (qg_inRange416_iff dv)
        have hHdr := qg_region_split_qqbarHdr4 (by framecalc using hm2 : (region dv 416 ⋆ _) m2)
        wp_unfold
        rw [show BitVec.signExtend 64 (1 : BitVec 32) * (208 : BitVec 64) = 208#64 by decide]
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hHdr, fun m3 hm3 => ?_⟩
        dsimp only
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨_, by framecalc using hm3, fun m4 hm4 => ?_⟩
        dsimp only
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨_, by framecalc using hm4, fun m5 hm5 => ?_⟩
        dsimp only
        have h312 : dv + 208#64 + 104#64 = dv + 312#64 := by rw [BitVec.add_assoc]; rfl
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨_, by rw [show (104 : BitVec 64) = 104#64 from rfl, h312]; framecalc using hm5,
          fun m6 hm6 => ?_⟩
        dsimp only
        rw [show (104 : BitVec 64) = 104#64 from rfl, h312] at hm6
        have hS0 := qg_emptySlot_to_withDom_slot
          (by framecalc using hm6 : (QqbarEmptySlot dv ⋆ _) m6)
        have hS1 := qg_emptySlot_to_withDom_slot
          (by framecalc using hS0 : (QqbarEmptySlot (dv + 104#64) ⋆ _) m6)
        have hS2 := qg_emptySlot_to_withDom_slot
          (by framecalc using hS1 : (QqbarEmptySlot (dv + 208#64) ⋆ _) m6)
        have hS3 := qg_emptySlot_to_withDom_slot
          (by framecalc using hS2 : (QqbarEmptySlot (dv + 312#64) ⋆ _) m6)
        have hCtx6 := qqbarCtxPtrs_pack hc0Lt' hsPos' hsFit' (m := m6) (by framecalc using hS3 :
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr stJ ⋆
           FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m6)
        fjoin_vars (inv := fun rc mK =>
          ∃ (sgnK : BitVec 64) (stK : PoolState) (arK : ArenaState) (dDead : BitVec 64 → Prop),
            (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) ∧ stK.Wf ∧ stJ.Extends stK ∧
            arK.Wf ∧ ar0.Extends arK ∧ ar0.Conserves arK (fun _ => False) dDead ∧
            (rc = 1#64 → sgnK = BitVec.ofInt 64 (orient2dSgn va vb vc)) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK s0 c0 ⋆
             cell64 sgnPtr sgnK ⋆ WithDom (QqbarVec2At stK aPtr va) dA ⋆
             WithDom (QqbarVec2At stK bPtr vb) dB ⋆ WithDom (QqbarVec2At stK cPtr vc) dC ⋆
             MemDom dDead ⋆ MemDom ar.retired ⋆ R) mK)
        · rintro ⟨sgnK, stK, arK, dDead, hTri, hwfK, hExtJK, hwfArK, hExtArK, hConsK, hCertK, hmK⟩
          obtain ⟨hokRel, hmRel⟩ := qg_release_frame_ok hwfArK hExtArK hConsK
            (by framecalc using hmK :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK s0 c0 ⋆
               MemDom dDead ⋆ MemDom ar.retired ⋆ _) mK)
          wp_unfold; refine ⟨hokRel, ?_⟩
          exact hQ rc sgnK stK _ hTri hwfK (PoolState.Extends.trans hExtJ hExtJK) hCertK
            (by framecalc using hmRel)
        · exact brep_qqbar_orient2d_exact_step hSub hCross2d hwfJ hwf1 hExt01 hCons01'
            (by framecalc using hCtx6) hJ
  · fbranch hwNz hwZ
    · rcases hwRes with ⟨h0, _⟩ | ⟨hwEq, _, h200Le, hm1⟩
      · exact absurd h0 hwNz
      subst w
      have hal200 : (((if (5#64 * 40#64 : BitVec 64).toNat = 0 then 8
          else (5#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 200 := by decide
      rw [show (5 : BitVec 64) * 40 = 5#64 * 40#64 from rfl, hal200] at h200Le hm1
      obtain ⟨hLt', hPos', hFit'⟩ := arbCtxPtrs_sub_bounds hc0Lt hsPos hsFit h200Le
      have hSubCtx := acbCtxPtrs_to_arbCtx hLt' hPos' hFit'
        (by unfold AcbCtxPtrs; framecalc using hm1 :
          (AcbCtxPtrs arbPtr poolPtr st (s0 + 200#64) (c0 - 200) ⋆
            (region s0 200 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
              cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
              FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr oldSgn ⋆
             WithDom (QqbarVec2At st aPtr va) dA ⋆ WithDom (QqbarVec2At st bPtr vb) dB ⋆
             WithDom (QqbarVec2At st cPtr vc) dC ⋆ R)) m1)
      have hSl := qg_region_split_arb5 (by framecalc using hSubCtx : (region s0 200 ⋆ _) m1)
      obtain ⟨ax, ay, Ra, hax, hay, hmA, hPackA⟩ := qg_withDom_vec2_unpack_re
        (by framecalc using hSl : (WithDom (QqbarVec2At st aPtr va) dA ⋆ _) m1)
      obtain ⟨bx, by_, Rb, hbx, hby, hmB, hPackB⟩ := qg_withDom_vec2_unpack_re
        (by framecalc using hmA : (WithDom (QqbarVec2At st bPtr vb) dB ⋆ _) m1)
      obtain ⟨cx, cy, Rc, hcx, hcy, hmC, hPackC⟩ := qg_withDom_vec2_unpack_re
        (by framecalc using hmB : (WithDom (QqbarVec2At st cPtr vc) dC ⋆ _) m1)
      fjoin_vars (inv := fun fastOk mJ =>
        ∃ (stJ : PoolState) (sgnJ : BitVec 64),
          (fastOk = 0#64 ∨ fastOk = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
          (fastOk = 1#64 → sgnJ = BitVec.ofInt 64 (orient2dSgn va vb vc)) ∧
          (ArbCtxPtrs arbPtr poolPtr stJ (s0 + 200#64) (c0 - 200) ⋆ ArbSlot s0 ⋆
           ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆ ArbSlot (s0 + 120#64) ⋆
           ArbSlot (s0 + 160#64) ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
             cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
             FlintArenaAt arenaPtr ar ⋆ cell64 sgnPtr sgnJ ⋆
           ArbAt stJ (aPtr + 24#64) ax ⋆ ArbAt stJ (aPtr + 128#64) ay ⋆
           ArbAt stJ (bPtr + 24#64) bx ⋆ ArbAt stJ (bPtr + 128#64) by_ ⋆
           ArbAt stJ (cPtr + 24#64) cx ⋆ ArbAt stJ (cPtr + 128#64) cy ⋆ Ra ⋆ Rb ⋆ Rc ⋆ R) mJ)
      · rintro ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert, hmJ⟩
        have hReg := qg_collapse_arb5 (p := s0) (m := mJ) (by framecalc using hmJ :
          (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆
           ArbSlot (s0 + 120#64) ⋆ ArbSlot (s0 + 160#64) ⋆ _) mJ)
        have hC' := hPackC stJ _ mJ hExtJ (by framecalc using hReg)
        have hB' := hPackB stJ _ mJ hExtJ (by framecalc using hC')
        have hA' := hPackA stJ _ mJ hExtJ (by framecalc using hB')
        exact hJ fastOk mJ ⟨stJ, sgnJ, h01, hwfJ, hExtJ, hFastCert,
          Or.inr ⟨rfl, h200Le, by framecalc using hA'⟩⟩
      · wp_unfold
        refine qg_arb_bin_disj_step hArbSub hwfSt (by framecalc using hmC :
          (ArbCtxPtrs arbPtr poolPtr st (s0 + 200#64) (c0 - 200) ⋆ ArbSlot s0 ⋆
           ArbAt st (bPtr + 24#64) bx ⋆ ArbAt st (aPtr + 24#64) ax ⋆ _) m1)
          (fun rc1 st2 w0 m2 _ hwf2 hExt12 => ⟨fun h1 hI0 hm2 => ?_, fun h0 hm2 => ?_⟩)
        · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
          have hBy := qg_arbAt_mono_sep hExt12
            (by framecalc using hm2 : (ArbAt st (bPtr + 128#64) by_ ⋆ _) m2)
          have hAy := qg_arbAt_mono_sep hExt12
            (by framecalc using hBy : (ArbAt st (aPtr + 128#64) ay ⋆ _) m2)
          refine qg_arb_bin_disj_step hArbSub hwf2 (by framecalc using hAy :
            (ArbCtxPtrs arbPtr poolPtr st2 (s0 + 200#64) (c0 - 200) ⋆ ArbSlot (s0 + 40#64) ⋆
             ArbAt st2 (bPtr + 128#64) by_ ⋆ ArbAt st2 (aPtr + 128#64) ay ⋆ _) m2)
            (fun rc2 st3 w1 m3 _ hwf3 hExt23 => ⟨fun h1 hI1 hm3 => ?_, fun h0 hm3 => ?_⟩)
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
            have hExt13 := PoolState.Extends.trans hExt12 hExt23
            have hCx := qg_arbAt_mono_sep hExt13
              (by framecalc using hm3 : (ArbAt st (cPtr + 24#64) cx ⋆ _) m3)
            have hAx := qg_arbAt_mono_sep hExt23
              (by framecalc using hCx : (ArbAt st2 (aPtr + 24#64) ax ⋆ _) m3)
            refine qg_arb_bin_disj_step hArbSub hwf3 (by framecalc using hAx :
              (ArbCtxPtrs arbPtr poolPtr st3 (s0 + 200#64) (c0 - 200) ⋆ ArbSlot (s0 + 80#64) ⋆
               ArbAt st3 (cPtr + 24#64) cx ⋆ ArbAt st3 (aPtr + 24#64) ax ⋆ _) m3)
              (fun rc3 st4 w2 m4 _ hwf4 hExt34 => ⟨fun h1 hI2 hm4 => ?_, fun h0 hm4 => ?_⟩)
            · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              rw [show BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 by decide]
              have hExt14 := PoolState.Extends.trans hExt13 hExt34
              have hCy := qg_arbAt_mono_sep hExt14
                (by framecalc using hm4 : (ArbAt st (cPtr + 128#64) cy ⋆ _) m4)
              have hAy' := qg_arbAt_mono_sep hExt34
                (by framecalc using hCy : (ArbAt st3 (aPtr + 128#64) ay ⋆ _) m4)
              refine qg_arb_bin_disj_step hArbSub hwf4 (by framecalc using hAy' :
                (ArbCtxPtrs arbPtr poolPtr st4 (s0 + 200#64) (c0 - 200) ⋆ ArbSlot (s0 + 120#64) ⋆
                 ArbAt st4 (cPtr + 128#64) cy ⋆ ArbAt st4 (aPtr + 128#64) ay ⋆ _) m4)
                (fun rc4 st5 w3 m5 _ hwf5 hExt45 => ⟨fun h1 hI3 hm5 => ?_, fun h0 hm5 => ?_⟩)
              · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                rw [show BitVec.signExtend 64 (4 : BitVec 32) * (40 : BitVec 64) = 160#64 by decide]
                rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
                rw [show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
                rw [show BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 by decide]
                have hExt15 := PoolState.Extends.trans hExt14 hExt45
                have hExt25 :=
                  PoolState.Extends.trans hExt23 (PoolState.Extends.trans hExt34 hExt45)
                have hExt35 := PoolState.Extends.trans hExt34 hExt45
                have hW0 := qg_arbAt_mono_sep hExt25
                  (by framecalc using hm5 : (ArbAt st2 s0 w0 ⋆ _) m5)
                have hW1 := qg_arbAt_mono_sep hExt35
                  (by framecalc using hW0 : (ArbAt st3 (s0 + 40#64) w1 ⋆ _) m5)
                have hW2 := qg_arbAt_mono_sep hExt45
                  (by framecalc using hW1 : (ArbAt st4 (s0 + 80#64) w2 ⋆ _) m5)
                refine wp_call_spec hArbDet2 ?_; dsimp only [vals, Arg.val]
                refine ⟨poolPtr, s0 + 200#64, st5, c0 - 200, w0, w1, w2, w3, _, hwf5,
                  by rw [qg_arbCtx_eq]; framecalc using hW2,
                  fun rcD st6 w4 m6 _ hwf6 hExt56 => ⟨fun h1 hID hm6 => ?_, fun h0 hm6 => ?_⟩⟩
                · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                  rw [show BitVec.signExtend 64 (4 : BitVec 32) * (40 :
                    BitVec 64) = 160#64 by decide]
                  rw [qg_arbCtx_eq] at hm6
                  refine qg_arb_sgn_filter_step hSgnFilt hwf6 (by framecalc using hm6 :
                    (ArbCtxPtrs arbPtr poolPtr st6 (s0 + 200#64) (c0 - 200) ⋆
                     cell64 sgnPtr oldSgn ⋆ ArbAt st6 (s0 + 160#64) w4 ⋆ _) m6)
                    (fun rcF sgn7 m7 hF01 hFCert hm7 => ?_)
                  dsimp only; wp_unfold
                  have hExt16 := PoolState.Extends.trans hExt15 hExt56
                  have hExt26 := PoolState.Extends.trans hExt25 hExt56
                  have hExt36 := PoolState.Extends.trans hExt35 hExt56
                  have hExt46 := PoolState.Extends.trans hExt45 hExt56
                  have hBx' := qg_arbAt_mono_sep hExt26
                    (by framecalc using hm7 : (ArbAt st2 (bPtr + 24#64) bx ⋆ _) m7)
                  have hBy' := qg_arbAt_mono_sep hExt36
                    (by framecalc using hBx' : (ArbAt st3 (bPtr + 128#64) by_ ⋆ _) m7)
                  have hAx' := qg_arbAt_mono_sep hExt46
                    (by framecalc using hBy' : (ArbAt st4 (aPtr + 24#64) ax ⋆ _) m7)
                  have hCx' := qg_arbAt_mono_sep hExt46
                    (by framecalc using hAx' : (ArbAt st4 (cPtr + 24#64) cx ⋆ _) m7)
                  have hAy'' := qg_arbAt_mono_sep hExt56
                    (by framecalc using hCx' : (ArbAt st5 (aPtr + 128#64) ay ⋆ _) m7)
                  have hCy' := qg_arbAt_mono_sep hExt56
                    (by framecalc using hAy'' : (ArbAt st5 (cPtr + 128#64) cy ⋆ _) m7)
                  have hS0 := q_arbAt_to_slot_sep (by framecalc using hCy' : (ArbAt st6 s0 w0 ⋆
                    _) m7)
                  have hS1 := q_arbAt_to_slot_sep
                    (by framecalc using hS0 : (ArbAt st6 (s0 + 40#64) w1 ⋆ _) m7)
                  have hS2 := q_arbAt_to_slot_sep
                    (by framecalc using hS1 : (ArbAt st6 (s0 + 80#64) w2 ⋆ _) m7)
                  have hS3 := q_arbAt_to_slot_sep
                    (by framecalc using hS2 : (ArbAt st6 (s0 + 120#64) w3 ⋆ _) m7)
                  have hS4 := q_arbAt_to_slot_sep
                    (by framecalc using hS3 : (ArbAt st6 (s0 + 160#64) w4 ⋆ _) m7)
                  exact hJ rcF m7 ⟨st6, sgn7, hF01, hwf6, hExt16,
                    fun h1' => hFCert h1' (orient2dVal va vb vc)
                      (hID _ _ _ _ (hI0 _ _ hbx hax) (hI1 _ _ hby hay)
                        (hI2 _ _ hcx hax) (hI3 _ _ hcy hay)),
                    by framecalc using hS4⟩
                · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                  rw [qg_arbCtx_eq] at hm6
                  have hExt16 := PoolState.Extends.trans hExt15 hExt56
                  have hExt26 := PoolState.Extends.trans hExt25 hExt56
                  have hExt36 := PoolState.Extends.trans hExt35 hExt56
                  have hExt46 := PoolState.Extends.trans hExt45 hExt56
                  have hBx' := qg_arbAt_mono_sep hExt26
                    (by framecalc using hm6 : (ArbAt st2 (bPtr + 24#64) bx ⋆ _) m6)
                  have hBy' := qg_arbAt_mono_sep hExt36
                    (by framecalc using hBx' : (ArbAt st3 (bPtr + 128#64) by_ ⋆ _) m6)
                  have hAx' := qg_arbAt_mono_sep hExt46
                    (by framecalc using hBy' : (ArbAt st4 (aPtr + 24#64) ax ⋆ _) m6)
                  have hCx' := qg_arbAt_mono_sep hExt46
                    (by framecalc using hAx' : (ArbAt st4 (cPtr + 24#64) cx ⋆ _) m6)
                  have hAy'' := qg_arbAt_mono_sep hExt56
                    (by framecalc using hCx' : (ArbAt st5 (aPtr + 128#64) ay ⋆ _) m6)
                  have hCy' := qg_arbAt_mono_sep hExt56
                    (by framecalc using hAy'' : (ArbAt st5 (cPtr + 128#64) cy ⋆ _) m6)
                  have hS0 := q_arbAt_to_slot_sep (by framecalc using hCy' : (ArbAt st6 s0 w0 ⋆
                    _) m6)
                  have hS1 := q_arbAt_to_slot_sep
                    (by framecalc using hS0 : (ArbAt st6 (s0 + 40#64) w1 ⋆ _) m6)
                  have hS2 := q_arbAt_to_slot_sep
                    (by framecalc using hS1 : (ArbAt st6 (s0 + 80#64) w2 ⋆ _) m6)
                  have hS3 := q_arbAt_to_slot_sep
                    (by framecalc using hS2 : (ArbAt st6 (s0 + 120#64) w3 ⋆ _) m6)
                  exact hJ 0#64 m6 ⟨st6, oldSgn, Or.inl rfl, hwf6, hExt16,
                    fun h => absurd h (by decide), by framecalc using hS3⟩
              · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                have hExt15 := PoolState.Extends.trans hExt14 hExt45
                have hExt25 :=
                  PoolState.Extends.trans hExt23 (PoolState.Extends.trans hExt34 hExt45)
                have hExt35 := PoolState.Extends.trans hExt34 hExt45
                have hBx' := qg_arbAt_mono_sep hExt25
                  (by framecalc using hm5 : (ArbAt st2 (bPtr + 24#64) bx ⋆ _) m5)
                have hBy' := qg_arbAt_mono_sep hExt35
                  (by framecalc using hBx' : (ArbAt st3 (bPtr + 128#64) by_ ⋆ _) m5)
                have hAx' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hBy' : (ArbAt st4 (aPtr + 24#64) ax ⋆ _) m5)
                have hCx' := qg_arbAt_mono_sep hExt45
                  (by framecalc using hAx' : (ArbAt st4 (cPtr + 24#64) cx ⋆ _) m5)
                have hS0 := q_arbAt_to_slot_sep (by framecalc using hCx' : (ArbAt st2 s0 w0 ⋆ _) m5)
                have hS1 := q_arbAt_to_slot_sep
                  (by framecalc using hS0 : (ArbAt st3 (s0 + 40#64) w1 ⋆ _) m5)
                have hS2 := q_arbAt_to_slot_sep
                  (by framecalc using hS1 : (ArbAt st4 (s0 + 80#64) w2 ⋆ _) m5)
                exact hJ 0#64 m5 ⟨st5, oldSgn, Or.inl rfl, hwf5, hExt15,
                  fun h => absurd h (by decide), by framecalc using hS2⟩
            · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              have hExt14 := PoolState.Extends.trans hExt13 hExt34
              have hExt24 := PoolState.Extends.trans hExt23 hExt34
              have hBx' := qg_arbAt_mono_sep hExt24
                (by framecalc using hm4 : (ArbAt st2 (bPtr + 24#64) bx ⋆ _) m4)
              have hBy' := qg_arbAt_mono_sep hExt34
                (by framecalc using hBx' : (ArbAt st3 (bPtr + 128#64) by_ ⋆ _) m4)
              have hAy' := qg_arbAt_mono_sep hExt34
                (by framecalc using hBy' : (ArbAt st3 (aPtr + 128#64) ay ⋆ _) m4)
              have hCy' := qg_arbAt_mono_sep hExt14
                (by framecalc using hAy' : (ArbAt st (cPtr + 128#64) cy ⋆ _) m4)
              have hS0 := q_arbAt_to_slot_sep (by framecalc using hCy' : (ArbAt st2 s0 w0 ⋆ _) m4)
              have hS1 := q_arbAt_to_slot_sep
                (by framecalc using hS0 : (ArbAt st3 (s0 + 40#64) w1 ⋆ _) m4)
              exact hJ 0#64 m4 ⟨st4, oldSgn, Or.inl rfl, hwf4, hExt14,
                fun h => absurd h (by decide), by framecalc using hS1⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hExt13 := PoolState.Extends.trans hExt12 hExt23
            have hAx' := qg_arbAt_mono_sep hExt23
              (by framecalc using hm3 : (ArbAt st2 (aPtr + 24#64) ax ⋆ _) m3)
            have hBx' := qg_arbAt_mono_sep hExt23
              (by framecalc using hAx' : (ArbAt st2 (bPtr + 24#64) bx ⋆ _) m3)
            have hCx' := qg_arbAt_mono_sep hExt13
              (by framecalc using hBx' : (ArbAt st (cPtr + 24#64) cx ⋆ _) m3)
            have hCy' := qg_arbAt_mono_sep hExt13
              (by framecalc using hCx' : (ArbAt st (cPtr + 128#64) cy ⋆ _) m3)
            have hS0 := q_arbAt_to_slot_sep (by framecalc using hCy' : (ArbAt st2 s0 w0 ⋆ _) m3)
            exact hJ 0#64 m3 ⟨st3, oldSgn, Or.inl rfl, hwf3, hExt13,
              fun h => absurd h (by decide), by framecalc using hS0⟩
        · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          have hAy' := qg_arbAt_mono_sep hExt12
            (by framecalc using hm2 : (ArbAt st (aPtr + 128#64) ay ⋆ _) m2)
          have hBy' := qg_arbAt_mono_sep hExt12
            (by framecalc using hAy' : (ArbAt st (bPtr + 128#64) by_ ⋆ _) m2)
          have hCx' := qg_arbAt_mono_sep hExt12
            (by framecalc using hBy' : (ArbAt st (cPtr + 24#64) cx ⋆ _) m2)
          have hCy' := qg_arbAt_mono_sep hExt12
            (by framecalc using hCx' : (ArbAt st (cPtr + 128#64) cy ⋆ _) m2)
          exact hJ 0#64 m2 ⟨st2, oldSgn, Or.inl rfl, hwf2, hExt12,
            fun h => absurd h (by decide), by framecalc using hCy'⟩
    · rcases hwRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hCtx := acbCtxPtrs_to_arbCtx hc0Lt hsPos hsFit
          (by unfold AcbCtxPtrs; framecalc using hm1 :
            (AcbCtxPtrs arbPtr poolPtr st s0 c0 ⋆
              (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
                cell64 sgnPtr oldSgn ⋆ WithDom (QqbarVec2At st aPtr va) dA ⋆
               WithDom (QqbarVec2At st bPtr vb) dB ⋆ WithDom (QqbarVec2At st cPtr vc) dC ⋆ R)) m1)
        exact hJ 0#64 m1 ⟨st, oldSgn, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
          fun h => absurd h (by decide), Or.inl ⟨hwZ, by framecalc using hCtx⟩⟩
      · exact absurd hwZ hne


/-! ## 3. `<= std3` Compile-Time Axiom Guards (`100%` of Public Theorems) -/

#assert_std3 qg_withDom_vec2_unpack_re
#assert_std3 qg_withDom_vec3_unpack_re
#assert_std3 qg_region_split_arb5
#assert_std3 qg_collapse_arb5
#assert_std3 qg_region_split_arb10
#assert_std3 qg_collapse_arb10
#assert_std3 qg_region_split_qqbarHdr4
#assert_std3 qg_region_split_qqbarVec3_and_hdr
#assert_std3 qg_region_split_qqbarVec3_3
#assert_std3 qg_inRange936_iff
#assert_std3 qg_arbVec3At_to_slot_sep
#assert_std3 qg_arb_sgn_filter_step
#assert_std3 qg_arb_restore_to_qqbar
#assert_std3 qg_arena_fail_back
#assert_std3 qg_release_frame_ok
#assert_std3 qg_enter_frame_unpack
#assert_std3 brep_qqbar_cross2d_sgn_wp
#assert_std3 brep_qqbar_orient2d_wp

end LeanQbe.T.Examples.BRep.Proofs

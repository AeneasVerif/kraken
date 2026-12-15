/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QqbarGeom
public import LeanQbe.T.Examples.BRep.Spec.QqbarGeom
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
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
# FrameCalc V2.10 WP Proofs — Universal `Arb`-Filtered `Qqbar` Geometry (`Fns 1–16`)
  (`BRep/Proofs/QqbarGeomWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`fperm`, `framecalc using`, `fjoin_vars`, `fbranch`,
`wp_call_spec`, `set_option framecalc.check true`, `set_option framecalc.foldPk true`,
`<= std3`, `0` `sorry`, `100%` `#assert_std3`) WP proofs for Functions `1`–`16` of
`BRep/Src/QqbarGeom.lean` plus reusable separation-logic combinators shared with
`BRep/Proofs/QqbarGeomUnit.lean`.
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

/-! ## 1. Shared Context Bridges, Monotonicity, Carving, & Single-Call Combinators -/

public theorem qg_arbCtx_eq : @GeomArbCtxAt = @ArbCtxPtrs := rfl

public theorem qg_qqbarCtx_eq : @GeomQqbarCtxAt = @QqbarCtxPtrs := rfl

public theorem qg_qqbarRealAt_mono {st st' : PoolState} {p : BitVec 64} {x : CReal} {m : Mem 64}
    (hExt : st.Extends st') (hm : QqbarRealAt st p x m) : QqbarRealAt st' p x m := by
  obtain ⟨P, hIso⟩ := hm; exact ⟨P, q_qqbarIsoAt_mono hExt hIso⟩

public theorem qg_qqbarVec2At_mono {st st' : PoolState} {p : BitVec 64} {v : Pt2} {m : Mem 64}
    (hExt : st.Extends st') (hm : QqbarVec2At st p v m) : QqbarVec2At st' p v m := by
  unfold QqbarVec2At at hm ⊢
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, qg_qqbarRealAt_mono hExt h1, qg_qqbarRealAt_mono hExt h2⟩

public theorem qg_qqbarVec3At_mono {st st' : PoolState} {p : BitVec 64} {v : Pt3} {m : Mem 64}
    (hExt : st.Extends st') (hm : QqbarVec3At st p v m) : QqbarVec3At st' p v m := by
  unfold QqbarVec3At at hm ⊢
  obtain ⟨m12, m3, hu, hd, h12, h3⟩ := sep_iff.mp hm
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp h12
  exact sep_iff.mpr ⟨m12, m3, hu, hd,
    sep_iff.mpr ⟨m1, m2, hu1, hd1, qg_qqbarRealAt_mono hExt h1, qg_qqbarRealAt_mono hExt h2⟩,
    qg_qqbarRealAt_mono hExt h3⟩

public theorem qg_withDom_qqbarReal_mono_sep {st st' : PoolState} {p : BitVec 64} {x : CReal}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (WithDom (QqbarRealAt st p x) d ⋆ R) m) :
    (WithDom (QqbarRealAt st' p x) d ⋆ R) m :=
  withDom_mono_pred (fun _ h => qg_qqbarRealAt_mono hExt h) hm

public theorem qg_withDom_qqbarVec2_mono_sep {st st' : PoolState} {p : BitVec 64} {v : Pt2}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (WithDom (QqbarVec2At st p v) d ⋆ R) m) :
    (WithDom (QqbarVec2At st' p v) d ⋆ R) m :=
  withDom_mono_pred (fun _ h => qg_qqbarVec2At_mono hExt h) hm

public theorem qg_withDom_qqbarVec3_mono_sep {st st' : PoolState} {p : BitVec 64} {v : Pt3}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (WithDom (QqbarVec3At st p v) d ⋆ R) m) :
    (WithDom (QqbarVec3At st' p v) d ⋆ R) m :=
  withDom_mono_pred (fun _ h => qg_qqbarVec3At_mono hExt h) hm

public theorem qg_arbAt_mono_sep {st st' : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArbAt st p v ⋆ R) m) : (ArbAt st' p v ⋆ R) m :=
  sep_mono (fun _ h => q_arbAt_mono hExt h) hm

public theorem qg_arbVec3At_to_slot {st : PoolState} {p : BitVec 64} {v0 v1 v2 : ArbVal}
    {m : Mem 64} (hm : ArbVec3At st p v0 v1 v2 m) : ArbVec3Slot p m := by
  unfold ArbVec3At at hm; unfold ArbVec3Slot
  obtain ⟨m12, m3, hu, hd, h12, h3⟩ := sep_iff.mp hm
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp h12
  exact sep_iff.mpr ⟨m12, m3, hu, hd,
    sep_iff.mpr ⟨m1, m2, hu1, hd1, q_arbAt_to_slot h1, q_arbAt_to_slot h2⟩,
    q_arbAt_to_slot h3⟩

public theorem qg_qqbarRealAt_to_slot {st : PoolState} {p : BitVec 64} {x : CReal} {m : Mem 64}
    (hm : QqbarRealAt st p x m) : QqbarSlot p m := by
  obtain ⟨_, hIso⟩ := hm; exact qqbarIsoAt_to_slot hIso

public theorem qg_withDom_qqbarIso_to_real {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {x : CReal} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarIsoAt st p P (x, (0 : CReal))) d ⋆ R) m) :
    (WithDom (QqbarRealAt st p x) d ⋆ R) m :=
  withDom_mono_pred (fun _ h => ⟨P, h⟩) hm

public theorem qg_withDom_qqbarReal_to_iso {st : PoolState} {p : BitVec 64} {x : CReal}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarRealAt st p x) d ⋆ R) m) :
    ∃ P : FmpzPoly, (WithDom (QqbarIsoAt st p P (x, (0 : CReal))) d ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨P, hIso⟩, hdom⟩, hm2⟩ := sep_iff.mp hm
  exact ⟨P, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hIso, hdom⟩, hm2⟩⟩

public theorem qg_withDom_qqbarReal_to_slot {st : PoolState} {p : BitVec 64} {x : CReal}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarRealAt st p x) d ⋆ R) m) : (WithDom (QqbarSlot p) d ⋆ R) m :=
  withDom_mono_pred (fun _ h => qg_qqbarRealAt_to_slot h) hm

public theorem qg_withDom_qqbarReal_unpack_re {st : PoolState} {p : BitVec 64} {x : CReal}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarRealAt st p x) d ⋆ R) m) :
    ∃ (vx : ArbVal) (Rest : Mem 64 → Prop),
      vx.contains x ∧ (ArbAt st (p + 24#64) vx ⋆ Rest ⋆ R) m ∧
      (∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (ArbAt st' (p + 24#64) vx ⋆ Rest ⋆ R') m' →
        (WithDom (QqbarRealAt st' p x) d ⋆ R') m') := by
  obtain ⟨P, hmIso⟩ := qg_withDom_qqbarReal_to_iso hm
  obtain ⟨enc, alloc, dP, dE, hne, hev, hcon, huniq, hdEq, hU⟩ := qqbarIsoAt_withDom_unpack hmIso
  have hEorig : (WithDom (AcbAt st (p + 24#64) enc) dE ⋆
      (WithDom (FmpzPolyAtCap st p P alloc) dP ⋆ R)) m := by framecalc using hU
  have hEa := q_acbAt_unpack (withDom_elim hEorig)
  refine ⟨enc.1, ArbAt st ((p + 24#64) + 40#64) enc.2 ⋆ WithDom (FmpzPolyAtCap st p P alloc) dP,
    hcon.1, by framecalc using hEa, fun st' R' m' hExt hm' => ?_⟩
  have hM1 := qg_arbAt_mono_sep hExt (by framecalc using hm' :
    (ArbAt st ((p + 24#64) + 40#64) enc.2 ⋆ _) m')
  have hM2 := sep_mono (P' := WithDom (FmpzPolyAtCap st' p P alloc) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
    (by framecalc using hM1 : (WithDom (FmpzPolyAtCap st p P alloc) dP ⋆ _) m')
  have hAcb := q_acbAt_pack (p := p + 24#64) (by framecalc using hM2 :
    (ArbAt st' (p + 24#64) enc.1 ⋆ ArbAt st' ((p + 24#64) + 40#64) enc.2 ⋆ _) m')
  have hdomE : ∀ (m0 : Mem 64) (s : PoolState), AcbAt s (p + 24#64) enc m0 →
      MemDom (inRange (p + 24#64) 80) m0 := fun m0 s ha =>
    region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot ha))
  obtain ⟨mA, _, _, _, ⟨hA0, hdA0⟩, _⟩ := sep_iff.mp hEorig
  have hdERng : ∀ k, dE k ↔ inRange (p + 24#64) 80 k :=
    fun k => (hdA0 k).symm.trans (hdomE mA st hA0 k)
  obtain ⟨mA', mB', hu', hd', hA', hB'⟩ := sep_iff.mp hAcb
  have hWD : (WithDom (AcbAt st' (p + 24#64) enc) dE ⋆
      (WithDom (FmpzPolyAtCap st' p P alloc) dP ⋆ R')) m' :=
    sep_iff.mpr ⟨mA', mB', hu', hd', ⟨hA', fun k => (hdomE mA' st' hA' k).trans (hdERng k).symm⟩,
      hB'⟩
  have hIso' := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hWD :
    (WithDom (FmpzPolyAtCap st' p P alloc) dP ⋆ WithDom (AcbAt st' (p + 24#64) enc) dE ⋆ R') m')
  rw [withDom_congr (fun k => (hdEq k).symm)] at hIso'
  exact qg_withDom_qqbarIso_to_real hIso'

public theorem qg_withDom_vec2At_unpack {st : PoolState} {p : BitVec 64} {v : Pt2}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarVec2At st p v) d ⋆ R) m) :
    ∃ d0 d1 : BitVec 64 → Prop, (∀ k, d k ↔ d0 k ∨ d1 k) ∧
      (WithDom (QqbarRealAt st p v.1) d0 ⋆ WithDom (QqbarRealAt st (p + 104#64) v.2) d1 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hv, hdom⟩, hm2⟩ := sep_iff.mp hm
  unfold QqbarVec2At at hv
  obtain ⟨ma, mb, rfl, hab, ha, hb⟩ := sep_iff.mp hv
  refine ⟨(fun k => k ∈ ma), (fun k => k ∈ mb),
    fun k => by rw [← hdom k, union_eq, mem_union_iff], ?_⟩
  have h0 : ((WithDom (QqbarRealAt st p v.1) (fun k => k ∈ ma) ⋆
      WithDom (QqbarRealAt st (p + 104#64) v.2) (fun k => k ∈ mb)) ⋆ R) m :=
    sep_iff.mpr ⟨ma ∪ mb, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, rfl, hab, ⟨ha, fun _ => Iff.rfl⟩, ⟨hb, fun _ => Iff.rfl⟩⟩, hm2⟩
  framecalc using h0

public theorem qg_withDom_vec2At_pack {st : PoolState} {p : BitVec 64} {v : Pt2}
    {d0 d1 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarRealAt st p v.1) d0 ⋆
      WithDom (QqbarRealAt st (p + 104#64) v.2) d1 ⋆ R) m) :
    (WithDom (QqbarVec2At st p v) (fun k => d0 k ∨ d1 k) ⋆ R) m := by
  have h0 : ((WithDom (QqbarRealAt st p v.1) d0 ⋆
      WithDom (QqbarRealAt st (p + 104#64) v.2) d1) ⋆ R) m := by framecalc using hm
  have h1 := sep_mono (fun _ h => withDom_sep_intro h) h0
  exact sep_mono (fun _ h => h) h1

public theorem qg_withDom_vec3At_unpack {st : PoolState} {p : BitVec 64} {v : Pt3}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarVec3At st p v) d ⋆ R) m) :
    ∃ d0 d1 d2 : BitVec 64 → Prop, (∀ k, d k ↔ d0 k ∨ d1 k ∨ d2 k) ∧
      (WithDom (QqbarRealAt st p v.1) d0 ⋆ WithDom (QqbarRealAt st (p + 104#64) v.2.1) d1 ⋆
       WithDom (QqbarRealAt st (p + 208#64) v.2.2) d2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hv, hdom⟩, hm2⟩ := sep_iff.mp hm
  unfold QqbarVec3At at hv
  obtain ⟨mab, mc, rfl, habc, hab, hc⟩ := sep_iff.mp hv
  obtain ⟨ma, mb, rfl, habD, ha, hb⟩ := sep_iff.mp hab
  refine ⟨(fun k => k ∈ ma), (fun k => k ∈ mb), (fun k => k ∈ mc),
    fun k => by rw [← hdom k, union_eq, union_eq, mem_union_iff, mem_union_iff]; grind, ?_⟩
  have h0 : (((WithDom (QqbarRealAt st p v.1) (fun k => k ∈ ma) ⋆
      WithDom (QqbarRealAt st (p + 104#64) v.2.1) (fun k => k ∈ mb)) ⋆
       WithDom (QqbarRealAt st (p + 208#64) v.2.2) (fun k => k ∈ mc)) ⋆ R) m :=
    sep_iff.mpr ⟨(ma ∪ mb) ∪ mc, m2, hu, hd,
      sep_iff.mpr ⟨ma ∪ mb, mc, rfl, habc,
        sep_iff.mpr ⟨ma, mb, rfl, habD, ⟨ha, fun _ => Iff.rfl⟩, ⟨hb, fun _ => Iff.rfl⟩⟩,
        ⟨hc, fun _ => Iff.rfl⟩⟩, hm2⟩
  framecalc using h0

public theorem qg_withDom_vec3At_pack {st : PoolState} {p : BitVec 64} {v : Pt3}
    {d0 d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarRealAt st p v.1) d0 ⋆
      WithDom (QqbarRealAt st (p + 104#64) v.2.1) d1 ⋆
      WithDom (QqbarRealAt st (p + 208#64) v.2.2) d2 ⋆ R) m) :
    (WithDom (QqbarVec3At st p v) (fun k => d0 k ∨ d1 k ∨ d2 k) ⋆ R) m := by
  have h01 : (WithDom (QqbarRealAt st p v.1 ⋆ QqbarRealAt st (p + 104#64) v.2.1)
      (fun k => d0 k ∨ d1 k) ⋆ (WithDom (QqbarRealAt st (p + 208#64) v.2.2) d2 ⋆ R)) m :=
    sep_mono (fun _ h => withDom_sep_intro h) (by framecalc using hm :
      ((WithDom (QqbarRealAt st p v.1) d0 ⋆
        WithDom (QqbarRealAt st (p + 104#64) v.2.1) d1) ⋆
       (WithDom (QqbarRealAt st (p + 208#64) v.2.2) d2 ⋆ R)) m)
  have h012 : (WithDom ((QqbarRealAt st p v.1 ⋆ QqbarRealAt st (p + 104#64) v.2.1) ⋆
      QqbarRealAt st (p + 208#64) v.2.2) (fun k => (d0 k ∨ d1 k) ∨ d2 k) ⋆ R) m :=
    sep_mono (fun _ h => withDom_sep_intro h) (by framecalc using h01 :
      ((WithDom (QqbarRealAt st p v.1 ⋆ QqbarRealAt st (p + 104#64) v.2.1)
          (fun k => d0 k ∨ d1 k) ⋆
        WithDom (QqbarRealAt st (p + 208#64) v.2.2) d2) ⋆ R) m)
  have hEq : (fun k => (d0 k ∨ d1 k) ∨ d2 k) = (fun k => d0 k ∨ d1 k ∨ d2 k) := by
    funext k; exact propext (by grind)
  rw [hEq] at h012
  exact h012

public theorem qg_withDom_vec3Slot_unpack {p : BitVec 64} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (QqbarVec3Slot p) d ⋆ R) m) :
    ∃ d0 d1 d2 : BitVec 64 → Prop, (∀ k, d k ↔ d0 k ∨ d1 k ∨ d2 k) ∧
      (WithDom (QqbarSlot p) d0 ⋆ WithDom (QqbarSlot (p + 104#64)) d1 ⋆
       WithDom (QqbarSlot (p + 208#64)) d2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hSlot, hdom⟩, hm2⟩ := sep_iff.mp hm
  unfold QqbarVec3Slot at hSlot
  obtain ⟨mab, mc, rfl, habc, hab, hc⟩ := sep_iff.mp hSlot
  obtain ⟨ma, mb, rfl, habD, ha, hb⟩ := sep_iff.mp hab
  refine ⟨(fun k => k ∈ ma), (fun k => k ∈ mb), (fun k => k ∈ mc),
    fun k => by rw [← hdom k, union_eq, union_eq, mem_union_iff, mem_union_iff]; grind, ?_⟩
  have h0 : (((WithDom (QqbarSlot p) (fun k => k ∈ ma) ⋆
      WithDom (QqbarSlot (p + 104#64)) (fun k => k ∈ mb)) ⋆
       WithDom (QqbarSlot (p + 208#64)) (fun k => k ∈ mc)) ⋆ R) m :=
    sep_iff.mpr ⟨(ma ∪ mb) ∪ mc, m2, hu, hd,
      sep_iff.mpr ⟨ma ∪ mb, mc, rfl, habc,
        sep_iff.mpr ⟨ma, mb, rfl, habD, ⟨ha, fun _ => Iff.rfl⟩, ⟨hb, fun _ => Iff.rfl⟩⟩,
        ⟨hc, fun _ => Iff.rfl⟩⟩, hm2⟩
  framecalc using h0

public theorem qg_withDom_vec3Slot_pack {p : BitVec 64} {d0 d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarSlot p) d0 ⋆ WithDom (QqbarSlot (p + 104#64)) d1 ⋆
      WithDom (QqbarSlot (p + 208#64)) d2 ⋆ R) m) :
    (WithDom (QqbarVec3Slot p) (fun k => d0 k ∨ d1 k ∨ d2 k) ⋆ R) m := by
  have h01 : (WithDom (QqbarSlot p ⋆ QqbarSlot (p + 104#64)) (fun k => d0 k ∨ d1 k) ⋆
      (WithDom (QqbarSlot (p + 208#64)) d2 ⋆ R)) m :=
    sep_mono (fun _ h => withDom_sep_intro h) (by framecalc using hm :
      ((WithDom (QqbarSlot p) d0 ⋆ WithDom (QqbarSlot (p + 104#64)) d1) ⋆
       (WithDom (QqbarSlot (p + 208#64)) d2 ⋆ R)) m)
  have h012 : (WithDom ((QqbarSlot p ⋆ QqbarSlot (p + 104#64)) ⋆ QqbarSlot (p + 208#64))
      (fun k => (d0 k ∨ d1 k) ∨ d2 k) ⋆ R) m :=
    sep_mono (fun _ h => withDom_sep_intro h) (by framecalc using h01 :
      ((WithDom (QqbarSlot p ⋆ QqbarSlot (p + 104#64)) (fun k => d0 k ∨ d1 k) ⋆
        WithDom (QqbarSlot (p + 208#64)) d2) ⋆ R) m)
  have hEq : (fun k => (d0 k ∨ d1 k) ∨ d2 k) = (fun k => d0 k ∨ d1 k ∨ d2 k) := by
    funext k; exact propext (by grind)
  rw [hEq] at h012
  exact h012

public theorem qg_withDom_sectorJet_unpack {st : PoolState} {p : BitVec 64} {j : SectorJetReal}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarSectorJetAt st p j) d ⋆ R) m) :
    ∃ dN dK : BitVec 64 → Prop, (∀ k, d k ↔ dN k ∨ dK k) ∧
      (WithDom (QqbarVec2At st p j.normal) dN ⋆
       WithDom (QqbarRealAt st (p + 208#64) j.kappa) dK ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hj, hdom⟩, hm2⟩ := sep_iff.mp hm
  unfold QqbarSectorJetAt at hj
  obtain ⟨ma, mb, rfl, hab, ha, hb⟩ := sep_iff.mp hj
  refine ⟨(fun k => k ∈ ma), (fun k => k ∈ mb),
    fun k => by rw [← hdom k, union_eq, mem_union_iff], ?_⟩
  have h0 : ((WithDom (QqbarVec2At st p j.normal) (fun k => k ∈ ma) ⋆
      WithDom (QqbarRealAt st (p + 208#64) j.kappa) (fun k => k ∈ mb)) ⋆ R) m :=
    sep_iff.mpr ⟨ma ∪ mb, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, rfl, hab, ⟨ha, fun _ => Iff.rfl⟩, ⟨hb, fun _ => Iff.rfl⟩⟩, hm2⟩
  framecalc using h0

public theorem qg_withDom_sectorJet_pack {st : PoolState} {p : BitVec 64} {j : SectorJetReal}
    {dN dK : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarVec2At st p j.normal) dN ⋆
      WithDom (QqbarRealAt st (p + 208#64) j.kappa) dK ⋆ R) m) :
    (WithDom (QqbarSectorJetAt st p j) (fun k => dN k ∨ dK k) ⋆ R) m := by
  have h0 : ((WithDom (QqbarVec2At st p j.normal) dN ⋆
      WithDom (QqbarRealAt st (p + 208#64) j.kappa) dK) ⋆ R) m := by framecalc using hm
  exact sep_mono (fun _ h => withDom_sep_intro h) h0

public theorem qg_emptySlot_to_withDom_slot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarEmptySlot p ⋆ R) m) : (WithDom (QqbarSlot p) (inRange p 104) ⋆ R) m := by
  obtain ⟨ma, mb, hu, hd, he, hr⟩ := sep_iff.mp hm
  have hreg : region p 104 ma := by
    unfold QqbarEmptySlot FmpzPolyEmptySlot at he
    obtain ⟨mP, mE, hup, hdp, ⟨c0, hP⟩, hE⟩ := sep_iff.mp he
    rw [show (104 : Nat) = 24 + 80 by decide, region_split (by decide)]
    have h24 : region p 24 mP := by
      have h3 : array64 p [c0, 0#64, 0#64] mP := by unfold array64; framecalc using hP
      simpa using array64_to_region (by simp) h3
    exact sep_iff.mpr ⟨mP, mE, hup, hdp, h24, q_acbSlot_to_region80 hE⟩
  exact sep_iff.mpr ⟨ma, mb, hu, hd,
    ⟨qqbarEmptySlot_to_slot he, region_to_memDom (by decide) hreg⟩, hr⟩

public theorem qg_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hret0 : ∀ k, ar0.retired k ↔ False)
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hr1 : (ar0.bump al).retired k ↔ False := by simp only [ArenaState.bump]; exact hret0 k
  have hdel : ar0.Delta (ar0.bump al) k ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump]
    rw [show ar0.top + al - ar0.top = al by omega]
  have hdk := hd k; have hr0 := hret0 k; grind

public theorem qg_conserves_congr {ar ar' : ArenaState} {d1 d2 d1' d2' : BitVec 64 → Prop}
    (h : ar.Conserves ar' d1 d1') (he1 : ∀ k, d1 k ↔ d2 k) (he2 : ∀ k, d1' k ↔ d2' k) :
    ar.Conserves ar' d2 d2' := fun k => by have hk := h k; have h1 := he1 k; have h2 := he2 k; grind

public theorem qg_conserves_or_right {ar ar' : ArenaState} {d1 d1' d2 : BitVec 64 → Prop}
    (h : ar.Conserves ar' d1 d1') :
    ar.Conserves ar' (fun k => d1 k ∨ d2 k) (fun k => d1' k ∨ d2 k) := fun k => by
  have hk := h k; grind

public theorem qg_reattach_retired {ctx poly arb pool arena s0 : BitVec 64} {st : PoolState}
    {ar arF : ArenaState} {c0 : Nat} {d d' : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF d d')
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st arF s0 c0 ⋆ MemDom ar.retired ⋆ R) m) :
    ∃ arOut : ArenaState, arOut.Wf ∧ ar.Extends arOut ∧ ar.Conserves arOut d d' ∧
      (QqbarCtxPtrs ctx poly arb pool arena st arOut s0 c0 ⋆ R) m := by
  let arOut : ArenaState := ⟨arF.bufPtr, arF.top, arF.cap, fun k => ar.retired k ∨ arF.retired k⟩
  obtain ⟨hc0, hs0, hfit, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctx poly arb pool arena st arF s0 c0 ⋆ _) m)
  unfold FlintArenaAt at hu
  let RfA : Mem 64 → Prop := cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 poly pool ⋆
    cell64 (poly + 8#64) arena ⋆ cell64 arb pool ⋆ cell64 (arb + 8#64) s0 ⋆
    cell64 (arb + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At pool st ⋆
    cell64 arena arF.bufPtr ⋆ cell64 (arena + 8#64) (BitVec.ofNat 64 arF.top) ⋆
    cell64 (arena + 16#64) (BitVec.ofNat 64 arF.cap) ⋆
    region (arF.bufPtr + BitVec.ofNat 64 arF.top) (arF.cap - arF.top) ⋆ region s0 c0 ⋆ R
  have hret : (MemDom (fun k => ar.retired k ∨ arF.retired k) ⋆ RfA) m := by
    have h0 : ((MemDom ar.retired ⋆ MemDom arF.retired) ⋆ RfA) m := by
      dsimp only [RfA]; framecalc using hu
    obtain ⟨m1, m2, h12, hd12, hm1, hm2⟩ := sep_iff.mp h0
    obtain ⟨ma, mb, rfl, _, ha, hb⟩ := sep_iff.mp hm1
    exact sep_iff.mpr ⟨ma ∪ mb, m2, h12, hd12, fun k => by rw [mem_union_iff, ha k, hb k], hm2⟩
  refine ⟨arOut, hwfF, ⟨hExtF.1, hExtF.2.1, hExtF.2.2.1, fun _ h => Or.inl h⟩, fun k => ?_,
    qqbarCtxPtrs_pack hc0 hs0 hfit ?_⟩
  · have hk := hConsF k
    simp only [ArenaState.Delta, ArenaState.clearRetired, false_or, arOut] at hk ⊢; grind
  · unfold FlintArenaAt; dsimp only [arOut, RfA] at hret ⊢; framecalc using hret

private theorem qg_bin_commit_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr resPtr srcPtr : BitVec 64}
    {scrCap allocR : Nat} {st : PoolState} {ar arF : ArenaState} {Pr : FmpzPoly}
    {dPR dSrc dFrame : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hwfSt : st.Wf) (hwfArF : arF.Wf) (hwfAr : ar.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hcov : ∀ j, (dSrc j ∨ dFrame j ∨ arF.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
      WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
      WithDom (FmpzPolyAt st srcPtr Pr) dSrc ⋆ MemDom dFrame ⋆ MemDom ar.retired ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (arOut : ArenaState) (allocR' : Nat) (dPR' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → arOut.Wf → ar.Extends arOut → ar.Conserves arOut dPR dPR' →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arOut scrPtr scrCap ⋆
         WithDom (FmpzPolyAtCap st resPtr Pr allocR') dPR' ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
         WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ MemDom ar.retired ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_commit"
      (Arg.var ctxPtr, Arg.var resPtr, Arg.var srcPtr,
       Arg.var (BitVec.ofNat 64 ar.top), ()) k) m := by
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    have h1 := hwfAr.1; have h2 := hwfAr.2.1; have h3 := hwfAr.2.2.2.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have harSavedEq : ArenaState.mk arF.bufPtr (BitVec.ofNat 64 ar.top).toNat arF.cap
      (fun _ => False) = ar.clearRetired := by
    simp only [ArenaState.clearRetired, hExtF.1, hExtF.2.1, htopNat]
  refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, arF, Pr, allocR, dPR, dFrame,
    MemDom ar.retired ⋆ R, hwfSt, hwfArF, by rw [htopNat]; exact hExtF.2.2.1,
    by rw [htopNat]; exact hwfAr.2.2.1,
    Or.inl ⟨dSrc, fun j => by rw [hExtF.1, htopNat]; exact hcov j, by framecalc using hm⟩,
    fun rc ar1 alloc1 dPR1 m1 h01 hwf1 hExt1 hCons1 _ =>
      ⟨fun h1 hm1 => ?_, fun h0 hEq1 hEqD hm1 => ?_⟩⟩
  · subst h1; rw [harSavedEq] at hExt1 hCons1
    obtain ⟨arOut, hwfO, hExtO, hConsO, hmO⟩ := qg_reattach_retired hwf1 hExt1 hCons1
      (by framecalc using hm1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
         MemDom ar.retired ⋆ _) m1)
    exact (hK 1#64 arOut alloc1 dPR1 m1 h01).1 rfl hwfO hExtO hConsO (by framecalc using hmO)
  · subst h0; rw [harSavedEq] at hEq1 hm1
    exact (hK 0#64 ar.clearRetired allocR dPR m1 h01).2 rfl (by framecalc using hm1)

public theorem qg_conserves_or_left {ar ar' : ArenaState} {d1 d2 d2' : BitVec 64 → Prop}
    (h : ar.Conserves ar' d2 d2') :
    ar.Conserves ar' (fun k => d1 k ∨ d2 k) (fun k => d1 k ∨ d2' k) := fun k => by
  have hk := h k; grind

public theorem qg_region_split_arb2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 80 ⋆ R) m) : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m := by
  have hm' : (region p (40 + 40) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := sep_mono (P' := ArbSlot p) (fun _ h => q_region40_to_arbSlot h)
    (by framecalc using hm' : (region p 40 ⋆ _) m)
  have h2 := sep_mono (P' := ArbSlot (p + 40#64)) (fun _ h => q_region40_to_arbSlot h)
    (by framecalc using h1 : (region (p + 40#64) 40 ⋆ _) m)
  framecalc using h2

public theorem qg_collapse_arb2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m) : (region p 80 ⋆ R) m := by
  have h1 := sep_mono (P' := region p 40) (fun _ h => q_arbSlot_to_region40 h)
    (by framecalc using hm : (ArbSlot p ⋆ _) m)
  have h2 := sep_mono (P' := region (p + 40#64) 40) (fun _ h => q_arbSlot_to_region40 h)
    (by framecalc using h1 : (ArbSlot (p + 40#64) ⋆ _) m)
  have hm1 := region_merge_step (m := m) (a := 40) (b := 40) (by decide)
    (by framecalc using h2 : (region p 40 ⋆ region (p + 40#64) 40 ⋆ _) m)
  framecalc using hm1

public theorem qg_region_split_arb3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 120 ⋆ R) m) : (ArbVec3Slot p ⋆ R) m := by
  have hm' : (region p (80 + 40) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := qg_region_split_arb2 (by framecalc using hm' : (region p 80 ⋆ _) m)
  have h2 := sep_mono (P' := ArbSlot (p + 80#64)) (fun _ h => q_region40_to_arbSlot h)
    (by framecalc using h1 : (region (p + 80#64) 40 ⋆ _) m)
  unfold ArbVec3Slot; framecalc using h2

public theorem qg_collapse_arb3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbVec3Slot p ⋆ R) m) : (region p 120 ⋆ R) m := by
  unfold ArbVec3Slot at hm
  have h1 := qg_collapse_arb2 (by framecalc using hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ _) m)
  have h2 := sep_mono (P' := region (p + 80#64) 40) (fun _ h => q_arbSlot_to_region40 h)
    (by framecalc using h1 : (ArbSlot (p + 80#64) ⋆ _) m)
  have hm1 := region_merge_step (m := m) (a := 80) (b := 40) (by decide)
    (by framecalc using h2 : (region p 80 ⋆ region (p + 80#64) 40 ⋆ _) m)
  framecalc using hm1

public theorem qg_region_split_arb4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 160 ⋆ R) m) :
    (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆ ArbSlot (p + 120#64) ⋆ R) m := by
  have hm' : (region p (120 + 40) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := qg_region_split_arb3 (by framecalc using hm' : (region p 120 ⋆ _) m)
  have h2 := sep_mono (P' := ArbSlot (p + 120#64)) (fun _ h => q_region40_to_arbSlot h)
    (by framecalc using h1 : (region (p + 120#64) 40 ⋆ _) m)
  unfold ArbVec3Slot at h2; framecalc using h2

public theorem qg_collapse_arb4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆
      ArbSlot (p + 120#64) ⋆ R) m) : (region p 160 ⋆ R) m := by
  have h0 : (ArbVec3Slot p ⋆ ArbSlot (p + 120#64) ⋆
    R) m := by unfold ArbVec3Slot; framecalc using hm
  have h1 := qg_collapse_arb3 (p := p) (by framecalc using h0 : (ArbVec3Slot p ⋆ _) m)
  have h2 := sep_mono (P' := region (p + 120#64) 40) (fun _ h => q_arbSlot_to_region40 h)
    (by framecalc using h1 : (ArbSlot (p + 120#64) ⋆ _) m)
  have hm1 := region_merge_step (m := m) (a := 120) (b := 40) (by decide)
    (by framecalc using h2 : (region p 120 ⋆ region (p + 120#64) 40 ⋆ _) m)
  framecalc using hm1

public theorem qg_region_split_qqbarHdr2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 208 ⋆ R) m) : (QqbarHdrSlot p ⋆ QqbarHdrSlot (p + 104#64) ⋆ R) m := by
  have hm' : (region p (104 + 104) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := sep_mono (P' := QqbarHdrSlot p) (fun _ h => q_region104_to_qqbarHdrSlot h)
    (by framecalc using hm' : (region p 104 ⋆ _) m)
  have h2 := sep_mono (P' := QqbarHdrSlot (p + 104#64)) (fun _ h => q_region104_to_qqbarHdrSlot h)
    (by framecalc using h1 : (region (p + 104#64) 104 ⋆ _) m)
  framecalc using h2

public theorem qg_region_split_qqbarHdr3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 312 ⋆ R) m) : (QqbarVec3HdrSlot p ⋆ R) m := by
  have hm' : (region p (208 + 104) ⋆ R) m := hm
  rw [region_split (by decide)] at hm'
  have h1 := qg_region_split_qqbarHdr2 (by framecalc using hm' : (region p 208 ⋆ _) m)
  have h2 := sep_mono (P' := QqbarHdrSlot (p + 208#64)) (fun _ h => q_region104_to_qqbarHdrSlot h)
    (by framecalc using h1 : (region (p + 208#64) 104 ⋆ _) m)
  unfold QqbarVec3HdrSlot; framecalc using h2

public theorem qg_inRange208_iff (t k : BitVec 64) :
    inRange t 208 k ↔ inRange t 104 k ∨ inRange (t + 104#64) 104 k := by
  have h1 := inRange_add_iff (a := t) (k := k) (n1 := 104) (n2 := 104) (by decide)
  rw [show (104 : Nat) + 104 = 208 by decide] at h1; exact h1

public theorem qg_inRange312_iff (t k : BitVec 64) :
    inRange t 312 k ↔
      inRange t 104 k ∨ inRange (t + 104#64) 104 k ∨ inRange (t + 208#64) 104 k := by
  have h1 := inRange_add_iff (a := t) (k := k) (n1 := 208) (n2 := 104) (by decide)
  have h2 := qg_inRange208_iff t k
  rw [show (208 : Nat) + 104 = 312 by decide] at h1; grind

public theorem qg_inRange416_iff (t k : BitVec 64) :
    inRange t 416 k ↔
      inRange t 104 k ∨ inRange (t + 104#64) 104 k ∨
      inRange (t + 208#64) 104 k ∨ inRange (t + 312#64) 104 k := by
  have h1 := inRange_add_iff (a := t) (k := k) (n1 := 312) (n2 := 104) (by decide)
  have h2 := qg_inRange312_iff t k
  rw [show (312 : Nat) + 104 = 416 by decide] at h1; grind

public theorem qg_inRange520_iff (t k : BitVec 64) :
    inRange t 520 k ↔
      inRange t 104 k ∨ inRange (t + 104#64) 104 k ∨
      inRange (t + 208#64) 104 k ∨ inRange (t + 312#64) 104 k ∨
      inRange (t + 416#64) 104 k := by
  have h1 := inRange_add_iff (a := t) (k := k) (n1 := 416) (n2 := 104) (by decide)
  have h2 := qg_inRange416_iff t k
  rw [show (416 : Nat) + 104 = 520 by decide] at h1; grind

public theorem qg_vec3EmptySlot_to_withDom {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarVec3EmptySlot p ⋆ R) m) :
    (WithDom (QqbarVec3Slot p) (inRange p 312) ⋆ R) m := by
  unfold QqbarVec3EmptySlot at hm
  have h0 := qg_emptySlot_to_withDom_slot (by framecalc using hm : (QqbarEmptySlot p ⋆ _) m)
  have h1 := qg_emptySlot_to_withDom_slot (by framecalc using h0 :
    (QqbarEmptySlot (p + 104#64) ⋆ _) m)
  have h2 := qg_emptySlot_to_withDom_slot (by framecalc using h1 :
    (QqbarEmptySlot (p + 208#64) ⋆ _) m)
  have hP := qg_withDom_vec3Slot_pack (p := p) (R := R) (m := m) (by framecalc using h2 :
    (WithDom (QqbarSlot p) (inRange p 104) ⋆
     WithDom (QqbarSlot (p + 104#64)) (inRange (p + 104#64) 104) ⋆
     WithDom (QqbarSlot (p + 208#64)) (inRange (p + 208#64) 104) ⋆ R) m)
  rw [withDom_congr (fun k => (qg_inRange312_iff p k).symm)] at hP
  exact hP

public theorem qg_memDom_of_2 {P0 P1 R : Mem 64 → Prop} {d0 d1 : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom P0 d0 ⋆ WithDom P1 d1 ⋆ R) m) : (MemDom (fun k => d0 k ∨ d1 k) ⋆ R) m := by
  have h0 := withDom_toMemDom (by framecalc using hm : (WithDom P0 d0 ⋆ _) m)
  have h1 := withDom_toMemDom (by framecalc using h0 : (WithDom P1 d1 ⋆ _) m)
  have hM := memDom_merge (by framecalc using h1 : (MemDom d0 ⋆ MemDom d1 ⋆ _) m)
  framecalc using hM

public theorem qg_memDom_of_3 {P0 P1 P2 R : Mem 64 → Prop} {d0 d1 d2 : BitVec 64 → Prop}
    {m : Mem 64} (hm : (WithDom P0 d0 ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ R) m) :
    (MemDom (fun k => d0 k ∨ d1 k ∨ d2 k) ⋆ R) m := by
  have h12 := qg_memDom_of_2 (by framecalc using hm : (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ _) m)
  have h0 := withDom_toMemDom (by framecalc using h12 : (WithDom P0 d0 ⋆ _) m)
  have hM := memDom_merge (by framecalc using h0 :
    (MemDom d0 ⋆ MemDom (fun k => d1 k ∨ d2 k) ⋆ _) m)
  framecalc using hM

public theorem qg_memDom_of_4 {P0 P1 P2 P3 R : Mem 64 → Prop} {d0 d1 d2 d3 : BitVec 64 → Prop}
    {m : Mem 64} (hm : (WithDom P0 d0 ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ R) m) :
    (MemDom (fun k => d0 k ∨ d1 k ∨ d2 k ∨ d3 k) ⋆ R) m := by
  have h123 := qg_memDom_of_3 (by framecalc using hm :
    (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ _) m)
  have h0 := withDom_toMemDom (by framecalc using h123 : (WithDom P0 d0 ⋆ _) m)
  have hM := memDom_merge (by framecalc using h0 :
    (MemDom d0 ⋆ MemDom (fun k => d1 k ∨ d2 k ∨ d3 k) ⋆ _) m)
  framecalc using hM

public theorem qg_memDom_of_5 {P0 P1 P2 P3 P4 R : Mem 64 → Prop}
    {d0 d1 d2 d3 d4 : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom P0 d0 ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆
      WithDom P4 d4 ⋆ R) m) :
    (MemDom (fun k => d0 k ∨ d1 k ∨ d2 k ∨ d3 k ∨ d4 k) ⋆ R) m := by
  have h14 := qg_memDom_of_4 (by framecalc using hm :
    (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ _) m)
  have h0 := withDom_toMemDom (by framecalc using h14 : (WithDom P0 d0 ⋆ _) m)
  have hM := memDom_merge (by framecalc using h0 :
    (MemDom d0 ⋆ MemDom (fun k => d1 k ∨ d2 k ∨ d3 k ∨ d4 k) ⋆ _) m)
  framecalc using hM

public theorem qg_arb_sep_ne {st : PoolState} {x y : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st x vx ⋆ ArbAt st y vy ⋆ R) m) : x ≠ y := by
  intro heq; subst heq
  obtain ⟨_, _, _, h1⟩ := q_arbAt_unpack
    (by framecalc using hm : (ArbAt st x vx ⋆ (ArbAt st x vy ⋆ R)) m)
  obtain ⟨_, _, _, h2⟩ := q_arbAt_unpack
    (by framecalc using h1 : (ArbAt st x vy ⋆ (ArfAt st x _ ⋆ _)) m)
  obtain ⟨_, _, _, _, ha1⟩ := arfAt_unpack (by framecalc using h2 : (ArfAt st x _ ⋆ _) m)
  obtain ⟨_, _, _, _, ha2⟩ := arfAt_unpack
    (by framecalc using ha1 : (ArfAt st x _ ⋆ (cell64 x _ ⋆ _)) m)
  exact cell64_sep_ne (by framecalc using ha2 : (cell64 x _ ⋆ cell64 x _ ⋆ _) m) rfl

public theorem qg_qqbarReal_sep_ne {st : PoolState} {p q : BitVec 64} {vx vy : CReal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarRealAt st p vx) dX ⋆ WithDom (QqbarRealAt st q vy) dY ⋆ R) m) :
    p ≠ q := by
  obtain ⟨Px, hX⟩ := qg_withDom_qqbarReal_to_iso
    (by framecalc using hm : (WithDom (QqbarRealAt st p vx) dX ⋆ _) m)
  obtain ⟨Py, hY⟩ := qg_withDom_qqbarReal_to_iso
    (by framecalc using hX : (WithDom (QqbarRealAt st q vy) dY ⋆ _) m)
  exact (qqbarCmpPairDom_disj (by framecalc using hY :
    (WithDom (QqbarIsoAt st p Px (vx, (0 : CReal))) dX ⋆
     WithDom (QqbarIsoAt st q Py (vy, (0 : CReal))) dY ⋆ _) m)).1

public theorem qg_cmpPairDom_pack_disj {st : PoolState} {xPtr yPtr : BitVec 64} {x y : CReal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarRealAt st xPtr x) dX ⋆ WithDom (QqbarRealAt st yPtr y) dY ⋆ R) m) :
    xPtr ≠ yPtr ∧ (QqbarRealCmpPairDom st xPtr yPtr x y dX dY ⋆ R) m := by
  have hne := qg_qqbarReal_sep_ne hm
  exact ⟨hne, by unfold QqbarRealCmpPairDom; simp only [hne, ↓reduceIte]; framecalc using hm⟩

public theorem qg_cmpPairDom_to_disj {st : PoolState} {xPtr yPtr : BitVec 64} {x y : CReal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hne : xPtr ≠ yPtr)
    (hm : (QqbarRealCmpPairDom st xPtr yPtr x y dX dY ⋆ R) m) :
    (WithDom (QqbarRealAt st xPtr x) dX ⋆ WithDom (QqbarRealAt st yPtr y) dY ⋆ R) m := by
  unfold QqbarRealCmpPairDom at hm; simp only [hne, ↓reduceIte] at hm; framecalc using hm

/-- Reusable single-step combinator for disjoint `arb_{add,sub,mul}`. -/
public theorem qg_arb_bin_disj_step {rs : List Ty} {Γ : Env} {nm : Sym}
    {f : CReal → CReal → CReal}
    {acPtr poolPtr scrPtr resPtr xPtr yPtr prec : BitVec 64}
    {st : PoolState} {scrCap : Nat} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hOp : Γ.Has nm (arbBinaryFullSpec (fun _ _ => True) f))
    (hwfSt : st.Wf)
    (hm : (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
      ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (∀ rx ry : CReal, vx.contains rx → vy.contains ry → vres.contains (f rx ry)) →
        (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
         ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
         ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) nm
      (Arg.var acPtr, Arg.var resPtr, Arg.var xPtr, Arg.var yPtr, Arg.var prec, ()) k) m := by
  have hArbSlotNe : ∀ (p q : BitVec 64) (vq : ArbVal) (R0 : Mem 64 → Prop),
      (ArbSlot p ⋆ ArbAt st q vq ⋆ R0) m → p ≠ q := by
    intro p q vq R0 h0
    have h1 := q_arbSlot_unpack (by framecalc using h0 : (ArbSlot p ⋆ _) m)
    obtain ⟨mA, mB, hu1, hd1, ⟨w0, w1, w2, hA⟩, hB⟩ := sep_iff.mp
      (by framecalc using h1 : (ArfSlot p ⋆ _) m)
    have h2 : (ArbAt st q vq ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ MagSlot (p + 24#64) ⋆ R0)) m := by
      have ht := sep_iff.mpr ⟨mA, mB, hu1, hd1, hA, hB⟩; framecalc using ht
    obtain ⟨_, _, _, h3⟩ := q_arbAt_unpack h2
    obtain ⟨mC, mD, hu2, hd2, ⟨a, b, c, _, hC⟩, hD⟩ := sep_iff.mp
      (by framecalc using h3 : (ArfAt st q _ ⋆ _) m)
    have h4 := sep_iff.mpr ⟨mC, mD, hu2, hd2, hC, hD⟩
    exact cell64_sep_ne (by framecalc using h4 : (cell64 p w0 ⋆ cell64 q a ⋆ _) m)
  have hrx : resPtr ≠ xPtr := hArbSlotNe resPtr xPtr vx _ (by framecalc using hm)
  have hry : resPtr ≠ yPtr := hArbSlotNe resPtr yPtr vy _ (by framecalc using hm)
  have hxy : xPtr ≠ yPtr := qg_arb_sep_ne (by framecalc using hm :
    (ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ _) m)
  have hPre : (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆
      ArbBinPre st resPtr xPtr yPtr vx vy ⋆ R) m := by
    unfold ArbBinPre; simp only [hrx, hry, hxy, ↓reduceIte]; framecalc using hm
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwfSt, hPre,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  unfold ArbBinRest; simp only [hrx, hry, hxy, ↓reduceIte]
  exact ⟨fun h1 hinc _ hm' =>
      (hK rc st' vres m' h01 hwf' hExt).1 h1 (fun rx ry hx hy => hinc rx ry hx hy trivial)
        (by framecalc using hm'),
    fun h0 hm' => (hK rc st' vres m' h01 hwf' hExt).2 h0 (by framecalc using hm')⟩

/-- Reusable single-step combinator for disjoint `qqbar_{add,sub,mul}` on `WithDom QqbarRealAt`. -/
public theorem qg_qqbar_bin_real_dom_step {rs : List Ty} {Γ : Env} {nm : Sym}
    {f : CReal → CReal → CReal} {fC : CComplex → CComplex → CComplex}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr resPtr xPtr yPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {vx vy : CReal}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hOp : Γ.Has nm (qqbarBinaryFullSpec (fun _ _ => True) fC))
    (hf : fC (vx, (0 : CReal)) (vy, (0 : CReal)) = (f vx vy, (0 : CReal)))
    (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarRealAt st xPtr vx) dX ⋆
      WithDom (QqbarRealAt st yPtr vy) dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (rc = 1#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
         WithDom (QqbarRealAt st' resPtr (f vx vy)) dRes' ⋆
         WithDom (QqbarRealAt st' xPtr vx) dX ⋆
         WithDom (QqbarRealAt st' yPtr vy) dY ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
         WithDom (QqbarSlot resPtr) dRes' ⋆
         WithDom (QqbarRealAt st' xPtr vx) dX ⋆
         WithDom (QqbarRealAt st' yPtr vy) dY ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) nm
      (Arg.var ctxPtr, Arg.var resPtr, Arg.var xPtr, Arg.var yPtr, ()) k) m := by
  obtain ⟨Px, hmX⟩ := qg_withDom_qqbarReal_to_iso
    (by framecalc using hm : (WithDom (QqbarRealAt st xPtr vx) dX ⋆ _) m)
  obtain ⟨Py, hmY⟩ := qg_withDom_qqbarReal_to_iso
    (by framecalc using hmX : (WithDom (QqbarRealAt st yPtr vy) dY ⋆ _) m)
  obtain ⟨hrx, hry, hxy, hPre⟩ := qqbarBinDomPre_disj (by framecalc using hmY :
    (WithDom (QqbarSlot resPtr) dRes ⋆
     WithDom (QqbarIsoAt st xPtr Px (vx, (0 : CReal))) dX ⋆
     WithDom (QqbarIsoAt st yPtr Py (vy, (0 : CReal))) dY ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py,
    (vx, (0 : CReal)), (vy, (0 : CReal)), dRes, dX, dY, R, hwfSt, hwfAr, trivial,
    by framecalc using hPre,
    fun rc st' ar' dRes' m' h01 hwf' hExt hwfAr' hExtAr hCons => ?_⟩
  constructor
  · intro h1 Pr hm'
    unfold QqbarBinDomPost QqbarBinDomRest at hm'
    simp only [hrx, hry, hxy, ↓reduceIte, hf] at hm'
    have hR := qg_withDom_qqbarIso_to_real (by framecalc using hm' :
      (WithDom (QqbarIsoAt st' resPtr Pr (f vx vy, (0 : CReal))) dRes' ⋆ _) m')
    have hX := qg_withDom_qqbarIso_to_real (by framecalc using hR :
      (WithDom (QqbarIsoAt st' xPtr Px (vx, (0 : CReal))) dX ⋆ _) m')
    have hY := qg_withDom_qqbarIso_to_real (by framecalc using hX :
      (WithDom (QqbarIsoAt st' yPtr Py (vy, (0 : CReal))) dY ⋆ _) m')
    exact (hK rc st' ar' dRes' m' h01 hwf' hExt hwfAr' hExtAr hCons).1 h1 (by framecalc using hY)
  · intro h0 hm'
    unfold QqbarBinDomFail QqbarBinDomRest at hm'
    simp only [hrx, hry, hxy, ↓reduceIte] at hm'
    have hX := qg_withDom_qqbarIso_to_real (by framecalc using hm' :
      (WithDom (QqbarIsoAt st' xPtr Px (vx, (0 : CReal))) dX ⋆ _) m')
    have hY := qg_withDom_qqbarIso_to_real (by framecalc using hX :
      (WithDom (QqbarIsoAt st' yPtr Py (vy, (0 : CReal))) dY ⋆ _) m')
    exact (hK rc st' ar' dRes' m' h01 hwf' hExt hwfAr' hExtAr hCons).2 h0 (by framecalc using hY)

/-- Reusable mark/release commit tail: `acb_set(&res->enclosure, &src->enclosure)` followed by
`return qqbar_poly_commit(ctx, &res->poly, &src->poly, saved_top)`. -/
public theorem qg_commit_real_tail {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr resPtr srcPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar arF : ArenaState} {v : CReal}
    {dRes dSrc dFrame : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hwfArF : arF.Wf)
    (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) (fun k => dSrc k ∨ dFrame k))
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
      WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarRealAt st srcPtr v) dSrc ⋆
      MemDom dFrame ⋆ MemDom ar.retired ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (ar' : ArenaState) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (rc = 1#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar' scrPtr scrCap ⋆
         WithDom (QqbarRealAt st resPtr v) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar' scrPtr scrCap ⋆
         WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var (resPtr + 24#64), Arg.var (srcPtr + 24#64), ()) fun _ =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_commit"
          (Arg.var ctxPtr, Arg.var resPtr, Arg.var srcPtr,
           Arg.var (BitVec.ofNat 64 ar.top), ()) fun p => Expr.ret (Arg.var p.fst, ())) m := by
  obtain ⟨P, hmIso⟩ := qg_withDom_qqbarReal_to_iso
    (by framecalc using hm : (WithDom (QqbarRealAt st srcPtr v) dSrc ⋆ _) m)
  obtain ⟨allocR, dPR, dER, hdResEq, hmRes⟩ := qqbarSlot_withDom_unpack
    (by framecalc using hmIso : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  obtain ⟨enc, allocS, dPS, dES, hne, hev, hcon, huniq, hdSrcEq, hmSrc⟩ :=
    qqbarIsoAt_withDom_unpack
      (by framecalc using hmRes : (WithDom (QqbarIsoAt st srcPtr P (v, (0 : CReal))) dSrc ⋆ _) m)
  have hERorig : (WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
       WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
       WithDom (FmpzPolyAtCap st srcPtr P allocS) dPS ⋆
       WithDom (AcbAt st (srcPtr + 24#64) enc) dES ⋆
       MemDom dFrame ⋆ MemDom ar.retired ⋆ R)) m := by framecalc using hmSrc
  refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, enc, _, hwfSt,
    by
      have h1 := withDom_elim hERorig
      have h2 := withDom_elim (by framecalc using h1 :
        (WithDom (AcbAt st (srcPtr + 24#64) enc) dES ⋆ _) m)
      framecalc using h2,
    fun m1 hm1 => ?_⟩
  dsimp only
  have hAcbR : (WithDom (AcbAt st (resPtr + 24#64) enc) dER ⋆
      (AcbAt st (srcPtr + 24#64) enc ⋆
       QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
       WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
       WithDom (FmpzPolyAtCap st srcPtr P allocS) dPS ⋆
       MemDom dFrame ⋆ MemDom ar.retired ⋆ R)) m1 := by
    obtain ⟨mA0, _, _, _, ⟨hA0, hdA0⟩, _⟩ := sep_iff.mp hERorig
    have hdR : ∀ k, dER k ↔ inRange (resPtr + 24#64) 80 k := fun k =>
      (hdA0 k).symm.trans (region_to_memDom (by decide) (q_acbSlot_to_region80 hA0) k)
    obtain ⟨mA1, mB1, hu1, hd1, hA1, hB1⟩ := sep_iff.mp
      (by framecalc using hm1 : (AcbAt st (resPtr + 24#64) enc ⋆
        (AcbAt st (srcPtr + 24#64) enc ⋆
         QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
         WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
         WithDom (FmpzPolyAtCap st srcPtr P allocS) dPS ⋆
         MemDom dFrame ⋆ MemDom ar.retired ⋆ R)) m1)
    have hd1' : MemDom dER mA1 := fun k =>
      (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA1)) k).trans
        (hdR k).symm
    exact sep_iff.mpr ⟨mA1, mB1, hu1, hd1, ⟨hA1, hd1'⟩, hB1⟩
  have hESorig : (WithDom (AcbAt st (srcPtr + 24#64) enc) dES ⋆
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
       WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
       WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
       WithDom (FmpzPolyAtCap st srcPtr P allocS) dPS ⋆
       MemDom dFrame ⋆ MemDom ar.retired ⋆ R)) m := by framecalc using hmSrc
  have hESdom : (MemDom dES ⋆
      (WithDom (AcbAt st (resPtr + 24#64) enc) dER ⋆
       QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
       WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
       WithDom (FmpzPolyAtCap st srcPtr P allocS) dPS ⋆
       MemDom dFrame ⋆ MemDom ar.retired ⋆ R)) m1 := by
    obtain ⟨mA0, _, _, _, ⟨hA0, hdA0⟩, _⟩ := sep_iff.mp hESorig
    have hdS : ∀ k, dES k ↔ inRange (srcPtr + 24#64) 80 k := fun k =>
      (hdA0 k).symm.trans
        (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA0)) k)
    obtain ⟨mA1, mB1, hu1, hd1, hA1, hB1⟩ := sep_iff.mp
      (by framecalc using hAcbR : (AcbAt st (srcPtr + 24#64) enc ⋆
        (WithDom (AcbAt st (resPtr + 24#64) enc) dER ⋆
         QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
         WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
         WithDom (FmpzPolyAtCap st srcPtr P allocS) dPS ⋆
         MemDom dFrame ⋆ MemDom ar.retired ⋆ R)) m1)
    have hd1' : MemDom dES mA1 := fun k =>
      (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA1)) k).trans
        (hdS k).symm
    exact sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hd1', hB1⟩
  have hFr := memDom_merge (by framecalc using hESdom : (MemDom dES ⋆ MemDom dFrame ⋆ _) m1)
  have hPS := withDom_mono_pred (fun _ h => fmpzPolyAtCap_to_at h)
    (by framecalc using hFr : (WithDom (FmpzPolyAtCap st srcPtr P allocS) dPS ⋆ _) m1)
  have hcov : ∀ j, (dPS j ∨ (dES j ∨ dFrame j) ∨ arF.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) j := by
    intro j; have hk := hConsF j; have hs := hdSrcEq j
    simp only [ArenaState.Delta, ArenaState.clearRetired, false_or] at hk; grind
  refine qg_bin_commit_step hCommit hwfSt hwfArF hwfAr hExtF hcov
    (by framecalc using hPS :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
       WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
       WithDom (FmpzPolyAt st srcPtr P) dPS ⋆
       MemDom (fun k => dES k ∨ dFrame k) ⋆ MemDom ar.retired ⋆
       (WithDom (AcbAt st (resPtr + 24#64) enc) dER ⋆ R)) m1)
    (fun rc arOut allocR' dPR' m2 h01 => ?_)
  constructor
  · intro h1 hwfO hExtO hConsO hm2
    subst h1; wp_unfold
    have hIso' := qqbarIsoAt_withDom_pack hne hev hcon huniq (by framecalc using hm2 :
      (WithDom (FmpzPolyAtCap st resPtr P allocR') dPR' ⋆
       WithDom (AcbAt st (resPtr + 24#64) enc) dER ⋆ _) m2)
    have hReal' := qg_withDom_qqbarIso_to_real hIso'
    have hConsFull : ar.Conserves arOut dRes (fun k => dPR' k ∨ dER k) :=
      qg_conserves_congr (qg_conserves_or_right hConsO) (fun k => (hdResEq k).symm)
        (fun _ => Iff.rfl)
    exact (hQ 1#64 arOut (fun k => dPR' k ∨ dER k) m2 h01 hwfO hExtO hConsFull).1 rfl
      (by framecalc using hReal')
  · intro h0 hm2
    subst h0; wp_unfold
    have hSlotAcb := withDom_mono_pred (fun _ h => q_acbAt_to_slot h)
      (by framecalc using hm2 : (WithDom (AcbAt st (resPtr + 24#64) enc) dER ⋆ _) m2)
    have hSlot := qqbarSlot_withDom_pack (by framecalc using hSlotAcb :
      (WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
       WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) m2)
    rw [withDom_congr (fun k => (hdResEq k).symm)] at hSlot
    obtain ⟨arOut, hwfO, hExtO, hConsO, hmO⟩ := qg_reattach_retired
      (ArenaState.Wf.clearRetired hwfAr) (ArenaState.Extends.refl _)
      (ArenaState.Conserves.refl _ dRes)
      (by framecalc using hSlot :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
         MemDom ar.retired ⋆ _) m2)
    exact (hQ 0#64 arOut dRes m2 h01 hwfO hExtO hConsO).2 rfl (by framecalc using hmO)

public theorem qg_arbCtxPtrs_restore_same {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
    (ArbCtxPtrs ctx pool st scr cap ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap)) := by
  obtain ⟨h1, h2, h3, ha⟩ := arbCtxPtrs_to_acbCtx hm
  obtain ⟨hok1, hok2, hmR⟩ := q_acbCtxPtrs_restore_same ha
  exact ⟨hok1, hok2, acbCtxPtrs_to_arbCtx h1 h2 h3 hmR⟩

/-- Reusable `arb_overlaps` fast-filter step on two disjoint `WithDom (QqbarRealAt ...)`. -/
public theorem qg_arb_overlaps_re_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {x y : CReal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hOv : Γ.Has "arb_overlaps" arbOverlapsFullSpec)
    (hwfSt : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (QqbarRealAt st xPtr x) dX ⋆ WithDom (QqbarRealAt st yPtr y) dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 0#64 → x ≠ y) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       WithDom (QqbarRealAt st' xPtr x) dX ⋆ WithDom (QqbarRealAt st' yPtr y) dY ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_overlaps"
      (Arg.var arbPtr, Arg.var (xPtr + 24#64), Arg.var (yPtr + 24#64), ()) k) m := by
  obtain ⟨vx, RestX, hxCon, hm1, hPackX⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hm : (WithDom (QqbarRealAt st xPtr x) dX ⋆ _) m)
  obtain ⟨vy, RestY, hyCon, hm2, hPackY⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hm1 : (WithDom (QqbarRealAt st yPtr y) dY ⋆ _) m)
  have hArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hm2 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hNe24 : xPtr + 24#64 ≠ yPtr + 24#64 := qg_arb_sep_ne (by framecalc using hArb :
    (ArbAt st (xPtr + 24#64) vx ⋆ ArbAt st (yPtr + 24#64) vy ⋆ _) m)
  have hPair := q_arbCmpPair_of_disj (by framecalc using hArb :
    (ArbAt st (xPtr + 24#64) vx ⋆ ArbAt st (yPtr + 24#64) vy ⋆ _) m)
  refine wp_call_spec hOv ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, vy, _, hwfSt, by framecalc using hPair,
    fun rc st' m' h01 hwf' hExt hDisj hm' => ?_⟩
  have hBack := qqbarCtxPtrs_of_arbCtx (m := m') (by framecalc using hm' :
    (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
       (ArbCmpPair st' (xPtr + 24#64) (yPtr + 24#64) vx vy ⋆ RestY ⋆ RestX ⋆ R))) m')
  have hD := q_arbCmpPair_to_disj hNe24 (by framecalc using hBack :
    (ArbCmpPair st' (xPtr + 24#64) (yPtr + 24#64) vx vy ⋆ _) m')
  have hPX := hPackX st' _ m' hExt (by framecalc using hD)
  have hPY := hPackY st' _ m' hExt (by framecalc using hPX)
  exact hK rc st' m' h01 hwf' hExt
    (fun h0 heq => hDisj h0 x ⟨hxCon, heq ▸ hyCon⟩) (by framecalc using hPY)

/-! ## 2. Layer 1: Certified `Arb` Interval Filter WP Proofs (`1`–`5`) -/

/-- `1`: `brep_arb_sgn_filter` WP proof. -/
public theorem brep_arb_sgn_filter_wp (Γ : Env)
    (hPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hNeg : Γ.Has "arb_is_negative" arbIsNegativeFullSpec)
    (hZero : Γ.Has "arb_is_zero" arbIsZeroFullSpec) :
    ∀ xs m Q X, brepArbSgnFilterSpec xs m Q X →
      Func.wp Γ brep_arb_sgn_filter.body xs m Q X := by
  rintro ⟨poolPtr, sgnPtr, xPtr, ⟨⟩⟩ m Q X ⟨st, oldSgn, vx, R, hwfSt, hm, hQ⟩
  dsimp only [Func.wp, brep_arb_sgn_filter, brep_arb_sgn_filter_body]
  have hRd : ArbReads st m xPtr vx := q_arbReads_of_arbAt
    (by framecalc using hm : (ArbAt st xPtr vx ⋆ _) m)
  refine wp_call_spec hPos ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, cell64 sgnPtr oldSgn ⋆ ArbAt st xPtr vx ⋆ R, hwfSt, hRd,
    by framecalc using hm, fun rc1 h1_01 _ hPos1 => ?_⟩
  dsimp only; fbranch h1Nz h1Z
  · have hEq1 : rc1 = 1#64 := h1_01.resolve_left h1Nz
    obtain ⟨hok, hm'⟩ := store_cell64 1#64 (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
    wp_unfold; refine ⟨hok, ?_⟩
    exact hQ 1#64 1#64 _ (Or.inr rfl) (fun _ r hr => by rw [cRealSgn_pos (hPos1 hEq1 r hr)]; rfl)
      (by framecalc using hm')
  · refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, cell64 sgnPtr oldSgn ⋆ ArbAt st xPtr vx ⋆ R, hwfSt, hRd,
      by framecalc using hm, fun rc2 h2_01 _ hNeg2 => ?_⟩
    dsimp only; fbranch h2Nz h2Z
    · have hEq2 : rc2 = 1#64 := h2_01.resolve_left h2Nz
      obtain ⟨hok, hm'⟩ := store_cell64 (BitVec.ofInt 64 (-1))
        (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
      wp_unfold; refine ⟨hok, ?_⟩
      exact hQ 1#64 (BitVec.ofInt 64 (-1)) _ (Or.inr rfl)
        (fun _ r hr => by rw [cRealSgn_neg (hNeg2 hEq2 r hr)]) (by framecalc using hm')
    · refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, vx, hwfSt, hRd, fun rc3 h3_01 hZ3 => ?_⟩
      dsimp only; fbranch h3Nz h3Z
      · have hEq3 : rc3 = 1#64 := h3_01.resolve_left h3Nz
        obtain ⟨b, hvx, hmid, hrad⟩ := hZ3.mp hEq3
        obtain ⟨hok, hm'⟩ := store_cell64 0#64
          (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
        wp_unfold; refine ⟨hok, ?_⟩
        exact hQ 1#64 0#64 _ (Or.inr rfl)
          (fun _ r hr => by rw [arbVal_point_zero_eq hvx hmid hrad hr, cRealSgn_zero]; rfl)
          (by framecalc using hm')
      · wp_unfold
        exact hQ 0#64 oldSgn m (Or.inl rfl) (fun h => absurd h (by decide)) hm

/-- `2`: `brep_arb_det2` WP proof. -/
public theorem brep_arb_det2_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) :
    ∀ xs m Q X, brepArbDet2Spec xs m Q X →
      Func.wp Γ brep_arb_det2.body xs m Q X := by
  rintro ⟨acPtr, outPtr, aPtr, bPtr, cPtr, dPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, s0, st, c0, va, vb, vc, vd, R, hwfSt, hm, hQ⟩
  dsimp only [Func.wp, brep_arb_det2, brep_arb_det2_body]
  rw [qg_arbCtx_eq] at hm
  obtain ⟨hc0Lt, hsPos, hsFit, hmAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ _) m)
  have hldS0 : loadVal m i64 (acPtr + 8#64) = some s0 := arbCtxPtrs_load_scr
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ _) m)
  have hldC0 : loadVal m i64 (acPtr + 16#64) = some (BitVec.ofNat 64 c0) := arbCtxPtrs_load_cap
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ _) m)
  wp_unfold; refine ⟨s0, hldS0, BitVec.ofNat 64 c0, hldC0, ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, BiPool.At poolPtr st ⋆ ArbSlot outPtr ⋆
    ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ ArbAt st cPtr vc ⋆ ArbAt st dPtr vd ⋆ R,
    hc0Lt, hsPos, hsFit, by unfold AcbCtxPtrs at hmAcb; framecalc using hmAcb,
    fun t m1 htRes => ?_⟩
  dsimp only
  fjoin_vars (inv := fun ok mJ =>
    ∃ (stJ : PoolState) (vout : ArbVal),
      (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      ((t = 0#64 ∧ ok = 0#64 ∧
        (ArbCtxPtrs acPtr poolPtr stJ s0 c0 ⋆ ArbSlot outPtr ⋆
         ArbAt stJ aPtr va ⋆ ArbAt stJ bPtr vb ⋆
         ArbAt stJ cPtr vc ⋆ ArbAt stJ dPtr vd ⋆ R) mJ) ∨
       (t = s0 ∧ 80 ≤ c0 ∧
        (ok = 1#64 →
          (∀ ra rb rc' rd, va.contains ra → vb.contains rb → vc.contains rc' → vd.contains rd →
            vout.contains (ra * rd - rb * rc')) ∧
          (ArbCtxPtrs acPtr poolPtr stJ (s0 + 80#64) (c0 - 80) ⋆ region s0 80 ⋆
           ArbAt stJ outPtr vout ⋆ ArbAt stJ aPtr va ⋆ ArbAt stJ bPtr vb ⋆
           ArbAt stJ cPtr vc ⋆ ArbAt stJ dPtr vd ⋆ R) mJ) ∧
        (ok = 0#64 →
          (ArbCtxPtrs acPtr poolPtr stJ (s0 + 80#64) (c0 - 80) ⋆ region s0 80 ⋆
           ArbSlot outPtr ⋆ ArbAt stJ aPtr va ⋆ ArbAt stJ bPtr vb ⋆
           ArbAt stJ cPtr vc ⋆ ArbAt stJ dPtr vd ⋆ R) mJ))))
  · rintro ⟨stJ, vout, h01, hwfJ, hExtJ, ⟨_, rfl, hm0⟩ | ⟨_, h80Le, hOk1, hOk0⟩⟩
    · wp_unfold
      obtain ⟨hok1, hok2, hmR⟩ := qg_arbCtxPtrs_restore_same
        (by framecalc using hm0 : (ArbCtxPtrs acPtr poolPtr stJ s0 c0 ⋆ _) mJ)
      exact ⟨hok1, hok2, (hQ 0#64 stJ vout _ (Or.inl rfl) hwfJ hExtJ).2 rfl
        (by rw [qg_arbCtx_eq]; framecalc using hmR)⟩
    · wp_unfold; rcases h01 with rfl | rfl
      · have hm0 := hOk0 rfl
        obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region hc0Lt hsPos hsFit h80Le
          (by framecalc using hm0 : (ArbCtxPtrs acPtr poolPtr stJ (s0 + 80#64) (c0 - 80) ⋆
            region s0 80 ⋆ _) mJ)
        exact ⟨hok1, hok2, (hQ 0#64 stJ vout _ (Or.inl rfl) hwfJ hExtJ).2 rfl
          (by rw [qg_arbCtx_eq]; framecalc using hmR)⟩
      · obtain ⟨hInc, hm1'⟩ := hOk1 rfl
        obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region hc0Lt hsPos hsFit h80Le
          (by framecalc using hm1' : (ArbCtxPtrs acPtr poolPtr stJ (s0 + 80#64) (c0 - 80) ⋆
            region s0 80 ⋆ _) mJ)
        exact ⟨hok1, hok2, (hQ 1#64 stJ vout _ (Or.inr rfl) hwfJ hExtJ).1 rfl hInc
          (by rw [qg_arbCtx_eq]; framecalc using hmR)⟩
  · fbranch htNz ht0
    · rcases htRes with ⟨h0, _⟩ | ⟨htEq, _, h80Le, hm1⟩
      · exact absurd h0 htNz
      subst t
      have hal80 : (((if (2#64 * 40#64 : BitVec 64).toNat = 0 then 8
          else (2#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := by decide
      rw [show (2 : BitVec 64) * 40 = 2#64 * 40#64 from rfl, hal80] at h80Le hm1
      obtain ⟨hLt', hPos', hFit'⟩ := arbCtxPtrs_sub_bounds hc0Lt hsPos hsFit h80Le
      have hSubCtx : (ArbCtxPtrs acPtr poolPtr st (s0 + 80#64) (c0 - 80) ⋆ region s0 80 ⋆
          ArbSlot outPtr ⋆ ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆
          ArbAt st cPtr vc ⋆ ArbAt st dPtr vd ⋆ R) m1 := by
        have hA : (AcbCtxPtrs acPtr poolPtr st (s0 + 80#64) (c0 - 80) ⋆
            (region s0 80 ⋆ ArbSlot outPtr ⋆ ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆
             ArbAt st cPtr vc ⋆ ArbAt st dPtr vd ⋆ R)) m1 := by
          unfold AcbCtxPtrs; framecalc using hm1
        have hB := acbCtxPtrs_to_arbCtx hLt' hPos' hFit' hA
        framecalc using hB
      have hSl := qg_region_split_arb2 (by framecalc using hSubCtx : (region s0 80 ⋆ _) m1)
      fjoin_vars (inv := fun ok mJ =>
        ∃ (stJ : PoolState) (vout : ArbVal),
          (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
          (ok = 1#64 →
            (∀ ra rb rc' rd, va.contains ra → vb.contains rb → vc.contains rc' → vd.contains rd →
              vout.contains (ra * rd - rb * rc')) ∧
            (ArbCtxPtrs acPtr poolPtr stJ (s0 + 80#64) (c0 - 80) ⋆ region s0 80 ⋆
             ArbAt stJ outPtr vout ⋆ ArbAt stJ aPtr va ⋆ ArbAt stJ bPtr vb ⋆
             ArbAt stJ cPtr vc ⋆ ArbAt stJ dPtr vd ⋆ R) mJ) ∧
          (ok = 0#64 →
            (ArbCtxPtrs acPtr poolPtr stJ (s0 + 80#64) (c0 - 80) ⋆ region s0 80 ⋆
             ArbSlot outPtr ⋆ ArbAt stJ aPtr va ⋆ ArbAt stJ bPtr vb ⋆
             ArbAt stJ cPtr vc ⋆ ArbAt stJ dPtr vd ⋆ R) mJ))
      · rintro ⟨stJ, vout, h01, hwfJ, hExtJ, hOk1, hOk0⟩
        exact hJ ok mJ ⟨stJ, vout, h01, hwfJ, hExtJ, Or.inr ⟨rfl, h80Le, hOk1, hOk0⟩⟩
      · refine qg_arb_bin_disj_step hMul hwfSt (by framecalc using hSl :
          (ArbCtxPtrs acPtr poolPtr st (s0 + 80#64) (c0 - 80) ⋆ ArbSlot s0 ⋆
           ArbAt st aPtr va ⋆ ArbAt st dPtr vd ⋆ _) m1)
          (fun rc1 st1 vt0 m2 _ hwf1 hExt1 => ⟨fun h1 hInc1 hm2 => ?_, fun h0 hm2 => ?_⟩)
        · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
          have hB1 := qg_arbAt_mono_sep hExt1 (by framecalc using hm2 : (ArbAt st bPtr vb ⋆ _) m2)
          have hC1 := qg_arbAt_mono_sep hExt1 (by framecalc using hB1 : (ArbAt st cPtr vc ⋆ _) m2)
          refine qg_arb_bin_disj_step hMul hwf1 (by framecalc using hC1 :
            (ArbCtxPtrs acPtr poolPtr st1 (s0 + 80#64) (c0 - 80) ⋆ ArbSlot (s0 + 40#64) ⋆
             ArbAt st1 bPtr vb ⋆ ArbAt st1 cPtr vc ⋆ _) m2)
            (fun rc2 st2 vt1 m3 _ hwf2 hExt12 => ⟨fun h1 hInc2 hm3 => ?_, fun h0 hm3 => ?_⟩)
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
            have hExt02 := PoolState.Extends.trans hExt1 hExt12
            have hT0 := qg_arbAt_mono_sep hExt12 (by framecalc using hm3 :
              (ArbAt st1 s0 vt0 ⋆ _) m3)
            refine qg_arb_bin_disj_step hSub hwf2 (by framecalc using hT0 :
              (ArbCtxPtrs acPtr poolPtr st2 (s0 + 80#64) (c0 - 80) ⋆ ArbSlot outPtr ⋆
               ArbAt st2 s0 vt0 ⋆ ArbAt st2 (s0 + 40#64) vt1 ⋆ _) m3)
              (fun rc3 st3 vout m4 _ hwf3 hExt23 => ⟨fun h1 hInc3 hm4 => ?_, fun h0 hm4 => ?_⟩)
            · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hExt13 := PoolState.Extends.trans hExt12 hExt23
              have hA3 := qg_arbAt_mono_sep hExt13
                (by framecalc using hm4 : (ArbAt st1 aPtr va ⋆ _) m4)
              have hD3 := qg_arbAt_mono_sep hExt13
                (by framecalc using hA3 : (ArbAt st1 dPtr vd ⋆ _) m4)
              have hB3 := qg_arbAt_mono_sep hExt23
                (by framecalc using hD3 : (ArbAt st2 bPtr vb ⋆ _) m4)
              have hC3 := qg_arbAt_mono_sep hExt23
                (by framecalc using hB3 : (ArbAt st2 cPtr vc ⋆ _) m4)
              have hS0 := q_arbAt_to_slot_sep (by framecalc using hC3 : (ArbAt st3 s0 vt0 ⋆ _) m4)
              have hS1 := q_arbAt_to_slot_sep (by framecalc using hS0 :
                (ArbAt st3 (s0 + 40#64) vt1 ⋆ _) m4)
              have hReg := qg_collapse_arb2 (p := s0) (m := m4) (by framecalc using hS1 :
                (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ _) m4)
              exact hJ 1#64 m4 ⟨st3, vout, Or.inr rfl, hwf3, hExt03,
                fun _ => ⟨fun ra rb rc' rd ha hb hc hd =>
                  hInc3 _ _ (hInc1 ra rd ha hd) (hInc2 rb rc' hb hc), by framecalc using hReg⟩,
                fun h => absurd h (by decide)⟩
            · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hExt13 := PoolState.Extends.trans hExt12 hExt23
              have hA3 := qg_arbAt_mono_sep hExt13
                (by framecalc using hm4 : (ArbAt st1 aPtr va ⋆ _) m4)
              have hD3 := qg_arbAt_mono_sep hExt13
                (by framecalc using hA3 : (ArbAt st1 dPtr vd ⋆ _) m4)
              have hB3 := qg_arbAt_mono_sep hExt23
                (by framecalc using hD3 : (ArbAt st2 bPtr vb ⋆ _) m4)
              have hC3 := qg_arbAt_mono_sep hExt23
                (by framecalc using hB3 : (ArbAt st2 cPtr vc ⋆ _) m4)
              have hS0 := q_arbAt_to_slot_sep (by framecalc using hC3 : (ArbAt st3 s0 vt0 ⋆ _) m4)
              have hS1 := q_arbAt_to_slot_sep (by framecalc using hS0 :
                (ArbAt st3 (s0 + 40#64) vt1 ⋆ _) m4)
              have hReg := qg_collapse_arb2 (p := s0) (m := m4) (by framecalc using hS1 :
                (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ _) m4)
              exact hJ 0#64 m4 ⟨st3, .indet, Or.inl rfl, hwf3, hExt03,
                fun h => absurd h (by decide), fun _ => by framecalc using hReg⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hExt02 := PoolState.Extends.trans hExt1 hExt12
            have hA2 := qg_arbAt_mono_sep hExt12
              (by framecalc using hm3 : (ArbAt st1 aPtr va ⋆ _) m3)
            have hD2 := qg_arbAt_mono_sep hExt12
              (by framecalc using hA2 : (ArbAt st1 dPtr vd ⋆ _) m3)
            have hS0 := q_arbAt_to_slot_sep (by framecalc using hD2 : (ArbAt st1 s0 vt0 ⋆ _) m3)
            have hReg := qg_collapse_arb2 (p := s0) (m := m3) (by framecalc using hS0 :
              (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ _) m3)
            exact hJ 0#64 m3 ⟨st2, .indet, Or.inl rfl, hwf2, hExt02,
              fun h => absurd h (by decide), fun _ => by framecalc using hReg⟩
        · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          have hB1 := qg_arbAt_mono_sep hExt1 (by framecalc using hm2 : (ArbAt st bPtr vb ⋆ _) m2)
          have hC1 := qg_arbAt_mono_sep hExt1 (by framecalc using hB1 : (ArbAt st cPtr vc ⋆ _) m2)
          have hReg := qg_collapse_arb2 (p := s0) (m := m2) (by framecalc using hC1 :
            (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ _) m2)
          exact hJ 0#64 m2 ⟨st1, .indet, Or.inl rfl, hwf1, hExt1,
            fun h => absurd h (by decide), fun _ => by framecalc using hReg⟩
    · rcases htRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hA : (AcbCtxPtrs acPtr poolPtr st s0 c0 ⋆
            (ArbSlot outPtr ⋆ ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆
             ArbAt st cPtr vc ⋆ ArbAt st dPtr vd ⋆ R)) m1 := by
          unfold AcbCtxPtrs; framecalc using hm1
        have hCtx := acbCtxPtrs_to_arbCtx hc0Lt hsPos hsFit hA
        exact hJ 0#64 m1 ⟨st, .indet, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
          Or.inl ⟨ht0, rfl, by framecalc using hCtx⟩⟩
      · exact absurd ht0 hne

/-- `3`: `brep_arb_dot3` WP proof. -/
public theorem brep_arb_dot3_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hAdd : Γ.Has "arb_add" arbAddFullSpec) :
    ∀ xs m Q X, brepArbDot3Spec xs m Q X →
      Func.wp Γ brep_arb_dot3.body xs m Q X := by
  rintro ⟨acPtr, outPtr, u0Ptr, u1Ptr, u2Ptr, v3Ptr, ⟨⟩⟩ m Q X
    ⟨poolPtr, s0, st, c0, vu0, vu1, vu2, vv0, vv1, vv2, R, hwfSt, hm, hQ⟩
  dsimp only [Func.wp, brep_arb_dot3, brep_arb_dot3_body]
  rw [qg_arbCtx_eq] at hm
  obtain ⟨hc0Lt, hsPos, hsFit, hmAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ _) m)
  have hldS0 : loadVal m i64 (acPtr + 8#64) = some s0 := arbCtxPtrs_load_scr
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ _) m)
  have hldC0 : loadVal m i64 (acPtr + 16#64) = some (BitVec.ofNat 64 c0) := arbCtxPtrs_load_cap
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ _) m)
  wp_unfold; refine ⟨s0, hldS0, BitVec.ofNat 64 c0, hldC0, ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, BiPool.At poolPtr st ⋆ ArbSlot outPtr ⋆
    ArbAt st u0Ptr vu0 ⋆ ArbAt st u1Ptr vu1 ⋆ ArbAt st u2Ptr vu2 ⋆
    ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆ R,
    hc0Lt, hsPos, hsFit, by unfold AcbCtxPtrs at hmAcb; framecalc using hmAcb,
    fun t m1 htRes => ?_⟩
  dsimp only
  fjoin_vars (inv := fun ok mJ =>
    ∃ (stJ : PoolState) (vout : ArbVal),
      (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      ((t = 0#64 ∧ ok = 0#64 ∧
        (ArbCtxPtrs acPtr poolPtr stJ s0 c0 ⋆ ArbSlot outPtr ⋆
         ArbAt stJ u0Ptr vu0 ⋆ ArbAt stJ u1Ptr vu1 ⋆ ArbAt stJ u2Ptr vu2 ⋆
         ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆ R) mJ) ∨
       (t = s0 ∧ 160 ≤ c0 ∧
        (ok = 1#64 →
          (∀ u v : Pt3, arbVec3Contains u vu0 vu1 vu2 → arbVec3Contains v vv0 vv1 vv2 →
            vout.contains (dot3dVal u v)) ∧
          (ArbCtxPtrs acPtr poolPtr stJ (s0 + 160#64) (c0 - 160) ⋆ region s0 160 ⋆
           ArbAt stJ outPtr vout ⋆ ArbAt stJ u0Ptr vu0 ⋆ ArbAt stJ u1Ptr vu1 ⋆
           ArbAt stJ u2Ptr vu2 ⋆ ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆ R) mJ) ∧
        (ok = 0#64 →
          (ArbCtxPtrs acPtr poolPtr stJ (s0 + 160#64) (c0 - 160) ⋆ region s0 160 ⋆
           ArbSlot outPtr ⋆ ArbAt stJ u0Ptr vu0 ⋆ ArbAt stJ u1Ptr vu1 ⋆
           ArbAt stJ u2Ptr vu2 ⋆ ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆ R) mJ))))
  · rintro ⟨stJ, vout, h01, hwfJ, hExtJ, ⟨_, rfl, hm0⟩ | ⟨_, h160Le, hOk1, hOk0⟩⟩
    · wp_unfold
      obtain ⟨hok1, hok2, hmR⟩ := qg_arbCtxPtrs_restore_same
        (by framecalc using hm0 : (ArbCtxPtrs acPtr poolPtr stJ s0 c0 ⋆ _) mJ)
      exact ⟨hok1, hok2, (hQ 0#64 stJ vout _ (Or.inl rfl) hwfJ hExtJ).2 rfl
        (by rw [qg_arbCtx_eq]; framecalc using hmR)⟩
    · wp_unfold; rcases h01 with rfl | rfl
      · have hm0 := hOk0 rfl
        obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region hc0Lt hsPos hsFit h160Le
          (by framecalc using hm0 : (ArbCtxPtrs acPtr poolPtr stJ (s0 + 160#64) (c0 - 160) ⋆
            region s0 160 ⋆ _) mJ)
        exact ⟨hok1, hok2, (hQ 0#64 stJ vout _ (Or.inl rfl) hwfJ hExtJ).2 rfl
          (by rw [qg_arbCtx_eq]; framecalc using hmR)⟩
      · obtain ⟨hInc, hm1'⟩ := hOk1 rfl
        obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region hc0Lt hsPos hsFit h160Le
          (by framecalc using hm1' : (ArbCtxPtrs acPtr poolPtr stJ (s0 + 160#64) (c0 - 160) ⋆
            region s0 160 ⋆ _) mJ)
        exact ⟨hok1, hok2, (hQ 1#64 stJ vout _ (Or.inr rfl) hwfJ hExtJ).1 rfl hInc
          (by rw [qg_arbCtx_eq]; framecalc using hmR)⟩
  · fbranch htNz ht0
    · rcases htRes with ⟨h0, _⟩ | ⟨htEq, _, h160Le, hm1⟩
      · exact absurd h0 htNz
      subst t
      have hal160 : (((if (4#64 * 40#64 : BitVec 64).toNat = 0 then 8
          else (4#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 160 := by decide
      rw [show (4 : BitVec 64) * 40 = 4#64 * 40#64 from rfl, hal160] at h160Le hm1
      obtain ⟨hLt', hPos', hFit'⟩ := arbCtxPtrs_sub_bounds hc0Lt hsPos hsFit h160Le
      have hSubCtx : (ArbCtxPtrs acPtr poolPtr st (s0 + 160#64) (c0 - 160) ⋆ region s0 160 ⋆
          ArbSlot outPtr ⋆ ArbAt st u0Ptr vu0 ⋆ ArbAt st u1Ptr vu1 ⋆
          ArbAt st u2Ptr vu2 ⋆ ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆ R) m1 := by
        have hA : (AcbCtxPtrs acPtr poolPtr st (s0 + 160#64) (c0 - 160) ⋆
            (region s0 160 ⋆ ArbSlot outPtr ⋆ ArbAt st u0Ptr vu0 ⋆ ArbAt st u1Ptr vu1 ⋆
             ArbAt st u2Ptr vu2 ⋆ ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆ R)) m1 := by
          unfold AcbCtxPtrs; framecalc using hm1
        have hB := acbCtxPtrs_to_arbCtx hLt' hPos' hFit' hA
        framecalc using hB
      have hSl := qg_region_split_arb4 (by framecalc using hSubCtx : (region s0 160 ⋆ _) m1)
      unfold ArbVec3At at hSl
      fjoin_vars (inv := fun ok mJ =>
        ∃ (stJ : PoolState) (vout : ArbVal),
          (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
          (ok = 1#64 →
            (∀ u v : Pt3, arbVec3Contains u vu0 vu1 vu2 → arbVec3Contains v vv0 vv1 vv2 →
              vout.contains (dot3dVal u v)) ∧
            (ArbCtxPtrs acPtr poolPtr stJ (s0 + 160#64) (c0 - 160) ⋆ region s0 160 ⋆
             ArbAt stJ outPtr vout ⋆ ArbAt stJ u0Ptr vu0 ⋆ ArbAt stJ u1Ptr vu1 ⋆
             ArbAt stJ u2Ptr vu2 ⋆ ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆ R) mJ) ∧
          (ok = 0#64 →
            (ArbCtxPtrs acPtr poolPtr stJ (s0 + 160#64) (c0 - 160) ⋆ region s0 160 ⋆
             ArbSlot outPtr ⋆ ArbAt stJ u0Ptr vu0 ⋆ ArbAt stJ u1Ptr vu1 ⋆
             ArbAt stJ u2Ptr vu2 ⋆ ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆ R) mJ))
      · rintro ⟨stJ, vout, h01, hwfJ, hExtJ, hOk1, hOk0⟩
        exact hJ ok mJ ⟨stJ, vout, h01, hwfJ, hExtJ, Or.inr ⟨rfl, h160Le, hOk1, hOk0⟩⟩
      · refine qg_arb_bin_disj_step hMul hwfSt (by framecalc using hSl :
          (ArbCtxPtrs acPtr poolPtr st (s0 + 160#64) (c0 - 160) ⋆ ArbSlot s0 ⋆
           ArbAt st u0Ptr vu0 ⋆ ArbAt st v3Ptr vv0 ⋆ _) m1)
          (fun rc1 st1 vt0 m2 _ hwf1 hExt1 => ⟨fun h1 hInc1 hm2 => ?_, fun h0 hm2 => ?_⟩)
        · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
          have hU1 := qg_arbAt_mono_sep hExt1 (by framecalc using hm2 : (ArbAt st u1Ptr vu1 ⋆ _) m2)
          have hV1 := qg_arbAt_mono_sep hExt1
            (by framecalc using hU1 : (ArbAt st (v3Ptr + 40#64) vv1 ⋆ _) m2)
          refine qg_arb_bin_disj_step hMul hwf1 (by framecalc using hV1 :
            (ArbCtxPtrs acPtr poolPtr st1 (s0 + 160#64) (c0 - 160) ⋆ ArbSlot (s0 + 40#64) ⋆
             ArbAt st1 u1Ptr vu1 ⋆ ArbAt st1 (v3Ptr + 40#64) vv1 ⋆ _) m2)
            (fun rc2 st2 vt1 m3 _ hwf2 hExt12 => ⟨fun h1 hInc2 hm3 => ?_, fun h0 hm3 => ?_⟩)
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
            have hExt02 := PoolState.Extends.trans hExt1 hExt12
            have hU2 := qg_arbAt_mono_sep hExt02
              (by framecalc using hm3 : (ArbAt st u2Ptr vu2 ⋆ _) m3)
            have hV2 := qg_arbAt_mono_sep hExt02
              (by framecalc using hU2 : (ArbAt st (v3Ptr + 80#64) vv2 ⋆ _) m3)
            refine qg_arb_bin_disj_step hMul hwf2 (by framecalc using hV2 :
              (ArbCtxPtrs acPtr poolPtr st2 (s0 + 160#64) (c0 - 160) ⋆ ArbSlot (s0 + 80#64) ⋆
               ArbAt st2 u2Ptr vu2 ⋆ ArbAt st2 (v3Ptr + 80#64) vv2 ⋆ _) m3)
              (fun rc3 st3 vt2 m4 _ hwf3 hExt23 => ⟨fun h1 hInc3 hm4 => ?_, fun h0 hm4 => ?_⟩)
            · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              rw [show BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 by decide,
                  show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hT0 := qg_arbAt_mono_sep (PoolState.Extends.trans hExt12 hExt23)
                (by framecalc using hm4 : (ArbAt st1 s0 vt0 ⋆ _) m4)
              have hT1 := qg_arbAt_mono_sep hExt23
                (by framecalc using hT0 : (ArbAt st2 (s0 + 40#64) vt1 ⋆ _) m4)
              refine qg_arb_bin_disj_step hAdd hwf3 (by framecalc using hT1 :
                (ArbCtxPtrs acPtr poolPtr st3 (s0 + 160#64) (c0 - 160) ⋆ ArbSlot (s0 + 120#64) ⋆
                 ArbAt st3 s0 vt0 ⋆ ArbAt st3 (s0 + 40#64) vt1 ⋆ _) m4)
                (fun rc4 st4 vt3 m5 _ hwf4 hExt34 => ⟨fun h1 hInc4 hm5 => ?_, fun h0 hm5 => ?_⟩)
              · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                rw [show BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 by decide,
                    show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
                have hExt04 := PoolState.Extends.trans hExt03 hExt34
                have hT2 := qg_arbAt_mono_sep hExt34
                  (by framecalc using hm5 : (ArbAt st3 (s0 + 80#64) vt2 ⋆ _) m5)
                refine qg_arb_bin_disj_step hAdd hwf4 (by framecalc using hT2 :
                  (ArbCtxPtrs acPtr poolPtr st4 (s0 + 160#64) (c0 - 160) ⋆ ArbSlot outPtr ⋆
                   ArbAt st4 (s0 + 120#64) vt3 ⋆ ArbAt st4 (s0 + 80#64) vt2 ⋆ _) m5)
                  (fun rc5 st5 vout m6 _ hwf5 hExt45 => ⟨fun h1 hInc5 hm6 => ?_, fun h0 hm6 => ?_⟩)
                · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                  have hExt05 := PoolState.Extends.trans hExt04 hExt45
                  have hExt15 := PoolState.Extends.trans (PoolState.Extends.trans hExt12 hExt23)
                    (PoolState.Extends.trans hExt34 hExt45)
                  have hExt25 := PoolState.Extends.trans hExt23
                    (PoolState.Extends.trans hExt34 hExt45)
                  have hExt35 := PoolState.Extends.trans hExt34 hExt45
                  have hmA := qg_arbAt_mono_sep hExt15
                    (by framecalc using hm6 : (ArbAt st1 u0Ptr vu0 ⋆ _) m6)
                  have hmB := qg_arbAt_mono_sep hExt15
                    (by framecalc using hmA : (ArbAt st1 v3Ptr vv0 ⋆ _) m6)
                  have hmC := qg_arbAt_mono_sep hExt25
                    (by framecalc using hmB : (ArbAt st2 u1Ptr vu1 ⋆ _) m6)
                  have hmD := qg_arbAt_mono_sep hExt25
                    (by framecalc using hmC : (ArbAt st2 (v3Ptr + 40#64) vv1 ⋆ _) m6)
                  have hmE := qg_arbAt_mono_sep hExt35
                    (by framecalc using hmD : (ArbAt st3 u2Ptr vu2 ⋆ _) m6)
                  have hmF := qg_arbAt_mono_sep hExt35
                    (by framecalc using hmE : (ArbAt st3 (v3Ptr + 80#64) vv2 ⋆ _) m6)
                  have hS0 := q_arbAt_to_slot_sep
                    (by framecalc using hmF : (ArbAt st4 s0 vt0 ⋆ _) m6)
                  have hS1 := q_arbAt_to_slot_sep
                    (by framecalc using hS0 : (ArbAt st4 (s0 + 40#64) vt1 ⋆ _) m6)
                  have hS2 := q_arbAt_to_slot_sep
                    (by framecalc using hS1 : (ArbAt st5 (s0 + 80#64) vt2 ⋆ _) m6)
                  have hS3 := q_arbAt_to_slot_sep
                    (by framecalc using hS2 : (ArbAt st5 (s0 + 120#64) vt3 ⋆ _) m6)
                  have hReg := qg_collapse_arb4 (p := s0) (m := m6) (by framecalc using hS3 :
                    (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆
                     ArbSlot (s0 + 120#64) ⋆ _) m6)
                  exact hJ 1#64 m6 ⟨st5, vout, Or.inr rfl, hwf5, hExt05,
                    fun _ => ⟨fun u v hu hv =>
                      hInc5 _ _ (hInc4 _ _ (hInc1 _ _ hu.1 hv.1) (hInc2 _ _ hu.2.1 hv.2.1))
                        (hInc3 _ _ hu.2.2 hv.2.2),
                      by unfold ArbVec3At; framecalc using hReg⟩,
                    fun h => absurd h (by decide)⟩
                · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                  have hExt05 := PoolState.Extends.trans hExt04 hExt45
                  have hExt15 := PoolState.Extends.trans (PoolState.Extends.trans hExt12 hExt23)
                    (PoolState.Extends.trans hExt34 hExt45)
                  have hExt25 := PoolState.Extends.trans hExt23
                    (PoolState.Extends.trans hExt34 hExt45)
                  have hExt35 := PoolState.Extends.trans hExt34 hExt45
                  have hmA := qg_arbAt_mono_sep hExt15
                    (by framecalc using hm6 : (ArbAt st1 u0Ptr vu0 ⋆ _) m6)
                  have hmB := qg_arbAt_mono_sep hExt15
                    (by framecalc using hmA : (ArbAt st1 v3Ptr vv0 ⋆ _) m6)
                  have hmC := qg_arbAt_mono_sep hExt25
                    (by framecalc using hmB : (ArbAt st2 u1Ptr vu1 ⋆ _) m6)
                  have hmD := qg_arbAt_mono_sep hExt25
                    (by framecalc using hmC : (ArbAt st2 (v3Ptr + 40#64) vv1 ⋆ _) m6)
                  have hmE := qg_arbAt_mono_sep hExt35
                    (by framecalc using hmD : (ArbAt st3 u2Ptr vu2 ⋆ _) m6)
                  have hmF := qg_arbAt_mono_sep hExt35
                    (by framecalc using hmE : (ArbAt st3 (v3Ptr + 80#64) vv2 ⋆ _) m6)
                  have hS0 := q_arbAt_to_slot_sep
                    (by framecalc using hmF : (ArbAt st4 s0 vt0 ⋆ _) m6)
                  have hS1 := q_arbAt_to_slot_sep
                    (by framecalc using hS0 : (ArbAt st4 (s0 + 40#64) vt1 ⋆ _) m6)
                  have hS2 := q_arbAt_to_slot_sep
                    (by framecalc using hS1 : (ArbAt st5 (s0 + 80#64) vt2 ⋆ _) m6)
                  have hS3 := q_arbAt_to_slot_sep
                    (by framecalc using hS2 : (ArbAt st5 (s0 + 120#64) vt3 ⋆ _) m6)
                  have hReg := qg_collapse_arb4 (p := s0) (m := m6) (by framecalc using hS3 :
                    (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆
                     ArbSlot (s0 + 120#64) ⋆ _) m6)
                  exact hJ 0#64 m6 ⟨st5, .indet, Or.inl rfl, hwf5, hExt05,
                    fun h => absurd h (by decide),
                    fun _ => by unfold ArbVec3At; framecalc using hReg⟩
              · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                have hExt04 := PoolState.Extends.trans hExt03 hExt34
                have hExt14 := PoolState.Extends.trans (PoolState.Extends.trans hExt12 hExt23)
                  hExt34
                have hExt24 := PoolState.Extends.trans hExt23 hExt34
                have hmA := qg_arbAt_mono_sep hExt14
                  (by framecalc using hm5 : (ArbAt st1 u0Ptr vu0 ⋆ _) m5)
                have hmB := qg_arbAt_mono_sep hExt14
                  (by framecalc using hmA : (ArbAt st1 v3Ptr vv0 ⋆ _) m5)
                have hmC := qg_arbAt_mono_sep hExt24
                  (by framecalc using hmB : (ArbAt st2 u1Ptr vu1 ⋆ _) m5)
                have hmD := qg_arbAt_mono_sep hExt24
                  (by framecalc using hmC : (ArbAt st2 (v3Ptr + 40#64) vv1 ⋆ _) m5)
                have hmE := qg_arbAt_mono_sep hExt34
                  (by framecalc using hmD : (ArbAt st3 u2Ptr vu2 ⋆ _) m5)
                have hmF := qg_arbAt_mono_sep hExt34
                  (by framecalc using hmE : (ArbAt st3 (v3Ptr + 80#64) vv2 ⋆ _) m5)
                have hS0 := q_arbAt_to_slot_sep (by framecalc using hmF : (ArbAt st4 s0 vt0 ⋆ _) m5)
                have hS1 := q_arbAt_to_slot_sep
                  (by framecalc using hS0 : (ArbAt st4 (s0 + 40#64) vt1 ⋆ _) m5)
                have hS2 := q_arbAt_to_slot_sep
                  (by framecalc using hS1 : (ArbAt st3 (s0 + 80#64) vt2 ⋆ _) m5)
                have hReg := qg_collapse_arb4 (p := s0) (m := m5) (by framecalc using hS2 :
                  (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆
                   ArbSlot (s0 + 120#64) ⋆ _) m5)
                exact hJ 0#64 m5 ⟨st4, .indet, Or.inl rfl, hwf4, hExt04,
                  fun h => absurd h (by decide),
                  fun _ => by unfold ArbVec3At; framecalc using hReg⟩
            · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hExt13 := PoolState.Extends.trans hExt12 hExt23
              have hmA := qg_arbAt_mono_sep hExt13
                (by framecalc using hm4 : (ArbAt st1 u0Ptr vu0 ⋆ _) m4)
              have hmB := qg_arbAt_mono_sep hExt13
                (by framecalc using hmA : (ArbAt st1 v3Ptr vv0 ⋆ _) m4)
              have hmC := qg_arbAt_mono_sep hExt23
                (by framecalc using hmB : (ArbAt st2 u1Ptr vu1 ⋆ _) m4)
              have hmD := qg_arbAt_mono_sep hExt23
                (by framecalc using hmC : (ArbAt st2 (v3Ptr + 40#64) vv1 ⋆ _) m4)
              have hS0 := q_arbAt_to_slot_sep (by framecalc using hmD : (ArbAt st1 s0 vt0 ⋆ _) m4)
              have hS1 := q_arbAt_to_slot_sep
                (by framecalc using hS0 : (ArbAt st2 (s0 + 40#64) vt1 ⋆ _) m4)
              have hReg := qg_collapse_arb4 (p := s0) (m := m4) (by framecalc using hS1 :
                (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆
                 ArbSlot (s0 + 120#64) ⋆ _) m4)
              exact hJ 0#64 m4 ⟨st3, .indet, Or.inl rfl, hwf3, hExt03,
                fun h => absurd h (by decide),
                fun _ => by unfold ArbVec3At; framecalc using hReg⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hExt02 := PoolState.Extends.trans hExt1 hExt12
            have hmA := qg_arbAt_mono_sep hExt12
              (by framecalc using hm3 : (ArbAt st1 u0Ptr vu0 ⋆ _) m3)
            have hmB := qg_arbAt_mono_sep hExt12
              (by framecalc using hmA : (ArbAt st1 v3Ptr vv0 ⋆ _) m3)
            have hmC := qg_arbAt_mono_sep hExt02
              (by framecalc using hmB : (ArbAt st u2Ptr vu2 ⋆ _) m3)
            have hmD := qg_arbAt_mono_sep hExt02
              (by framecalc using hmC : (ArbAt st (v3Ptr + 80#64) vv2 ⋆ _) m3)
            have hS0 := q_arbAt_to_slot_sep (by framecalc using hmD : (ArbAt st1 s0 vt0 ⋆ _) m3)
            have hReg := qg_collapse_arb4 (p := s0) (m := m3) (by framecalc using hS0 :
              (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆
               ArbSlot (s0 + 120#64) ⋆ _) m3)
            exact hJ 0#64 m3 ⟨st2, .indet, Or.inl rfl, hwf2, hExt02,
              fun h => absurd h (by decide),
              fun _ => by unfold ArbVec3At; framecalc using hReg⟩
        · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          have hmA := qg_arbAt_mono_sep hExt1 (by framecalc using hm2 : (ArbAt st u1Ptr vu1 ⋆ _) m2)
          have hmB := qg_arbAt_mono_sep hExt1 (by framecalc using hmA : (ArbAt st u2Ptr vu2 ⋆ _) m2)
          have hmC := qg_arbAt_mono_sep hExt1
            (by framecalc using hmB : (ArbAt st (v3Ptr + 40#64) vv1 ⋆ _) m2)
          have hmD := qg_arbAt_mono_sep hExt1
            (by framecalc using hmC : (ArbAt st (v3Ptr + 80#64) vv2 ⋆ _) m2)
          have hReg := qg_collapse_arb4 (p := s0) (m := m2) (by framecalc using hmD :
            (ArbSlot s0 ⋆ ArbSlot (s0 + 40#64) ⋆ ArbSlot (s0 + 80#64) ⋆
             ArbSlot (s0 + 120#64) ⋆ _) m2)
          exact hJ 0#64 m2 ⟨st1, .indet, Or.inl rfl, hwf1, hExt1,
            fun h => absurd h (by decide),
            fun _ => by unfold ArbVec3At; framecalc using hReg⟩
    · rcases htRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hA : (AcbCtxPtrs acPtr poolPtr st s0 c0 ⋆
            (ArbSlot outPtr ⋆ ArbAt st u0Ptr vu0 ⋆ ArbAt st u1Ptr vu1 ⋆
             ArbAt st u2Ptr vu2 ⋆ ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆ R)) m1 := by
          unfold AcbCtxPtrs; framecalc using hm1
        have hCtx := acbCtxPtrs_to_arbCtx hc0Lt hsPos hsFit hA
        exact hJ 0#64 m1 ⟨st, .indet, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
          Or.inl ⟨ht0, rfl, by framecalc using hCtx⟩⟩
      · exact absurd ht0 hne

/-- `4`: `brep_arb_det3` WP proof. -/
public theorem brep_arb_det3_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hDet2 : Γ.Has "brep_arb_det2" brepArbDet2Spec)
    (hDot3 : Γ.Has "brep_arb_dot3" brepArbDot3Spec) :
    ∀ xs m Q X, brepArbDet3Spec xs m Q X →
      Func.wp Γ brep_arb_det3.body xs m Q X := by
  rintro ⟨acPtr, outPtr, u3Ptr, v3Ptr, w3Ptr, ⟨⟩⟩ m Q X
    ⟨poolPtr, s0, st, c0, vu0, vu1, vu2, vv0, vv1, vv2, vw0, vw1, vw2, R, hwfSt, hm, hQ⟩
  dsimp only [Func.wp, brep_arb_det3, brep_arb_det3_body]
  rw [qg_arbCtx_eq] at hm
  obtain ⟨hc0Lt, hsPos, hsFit, hmAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ _) m)
  have hldS0 : loadVal m i64 (acPtr + 8#64) = some s0 := arbCtxPtrs_load_scr
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ _) m)
  have hldC0 : loadVal m i64 (acPtr + 16#64) = some (BitVec.ofNat 64 c0) := arbCtxPtrs_load_cap
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ _) m)
  wp_unfold; refine ⟨s0, hldS0, BitVec.ofNat 64 c0, hldC0, ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, BiPool.At poolPtr st ⋆ ArbSlot outPtr ⋆
    ArbVec3At st u3Ptr vu0 vu1 vu2 ⋆ ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆
    ArbVec3At st w3Ptr vw0 vw1 vw2 ⋆ R,
    hc0Lt, hsPos, hsFit, by unfold AcbCtxPtrs at hmAcb; framecalc using hmAcb,
    fun t m1 htRes => ?_⟩
  dsimp only
  fjoin_vars (inv := fun ok mJ =>
    ∃ (stJ : PoolState) (vout : ArbVal),
      (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
      ((t = 0#64 ∧ ok = 0#64 ∧
        (ArbCtxPtrs acPtr poolPtr stJ s0 c0 ⋆ ArbSlot outPtr ⋆
         ArbVec3At stJ u3Ptr vu0 vu1 vu2 ⋆ ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆
         ArbVec3At stJ w3Ptr vw0 vw1 vw2 ⋆ R) mJ) ∨
       (t = s0 ∧ 120 ≤ c0 ∧
        (ok = 1#64 →
          (∀ u v w : Pt3, arbVec3Contains u vu0 vu1 vu2 →
            arbVec3Contains v vv0 vv1 vv2 → arbVec3Contains w vw0 vw1 vw2 →
            vout.contains (det3Val u v w)) ∧
          (ArbCtxPtrs acPtr poolPtr stJ (s0 + 120#64) (c0 - 120) ⋆ region s0 120 ⋆
           ArbAt stJ outPtr vout ⋆ ArbVec3At stJ u3Ptr vu0 vu1 vu2 ⋆
           ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆ ArbVec3At stJ w3Ptr vw0 vw1 vw2 ⋆ R) mJ) ∧
        (ok = 0#64 →
          (ArbCtxPtrs acPtr poolPtr stJ (s0 + 120#64) (c0 - 120) ⋆ region s0 120 ⋆
           ArbSlot outPtr ⋆ ArbVec3At stJ u3Ptr vu0 vu1 vu2 ⋆
           ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆ ArbVec3At stJ w3Ptr vw0 vw1 vw2 ⋆ R) mJ))))
  · rintro ⟨stJ, vout, h01, hwfJ, hExtJ, ⟨_, rfl, hm0⟩ | ⟨_, h120Le, hOk1, hOk0⟩⟩
    · wp_unfold
      obtain ⟨hok1, hok2, hmR⟩ := qg_arbCtxPtrs_restore_same
        (by framecalc using hm0 : (ArbCtxPtrs acPtr poolPtr stJ s0 c0 ⋆ _) mJ)
      exact ⟨hok1, hok2, (hQ 0#64 stJ vout _ (Or.inl rfl) hwfJ hExtJ).2 rfl
        (by rw [qg_arbCtx_eq]; framecalc using hmR)⟩
    · wp_unfold; rcases h01 with rfl | rfl
      · have hm0 := hOk0 rfl
        obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region hc0Lt hsPos hsFit h120Le
          (by framecalc using hm0 : (ArbCtxPtrs acPtr poolPtr stJ (s0 + 120#64) (c0 - 120) ⋆
            region s0 120 ⋆ _) mJ)
        exact ⟨hok1, hok2, (hQ 0#64 stJ vout _ (Or.inl rfl) hwfJ hExtJ).2 rfl
          (by rw [qg_arbCtx_eq]; framecalc using hmR)⟩
      · obtain ⟨hInc, hm1'⟩ := hOk1 rfl
        obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region hc0Lt hsPos hsFit h120Le
          (by framecalc using hm1' : (ArbCtxPtrs acPtr poolPtr stJ (s0 + 120#64) (c0 - 120) ⋆
            region s0 120 ⋆ _) mJ)
        exact ⟨hok1, hok2, (hQ 1#64 stJ vout _ (Or.inr rfl) hwfJ hExtJ).1 rfl hInc
          (by rw [qg_arbCtx_eq]; framecalc using hmR)⟩
  · fbranch htNz ht0
    · rcases htRes with ⟨h0, _⟩ | ⟨htEq, _, h120Le, hm1⟩
      · exact absurd h0 htNz
      subst t
      have hal120 : (((if (3#64 * 40#64 : BitVec 64).toNat = 0 then 8
          else (3#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 120 := by decide
      rw [show (3 : BitVec 64) * 40 = 3#64 * 40#64 from rfl, hal120] at h120Le hm1
      obtain ⟨hLt', hPos', hFit'⟩ := arbCtxPtrs_sub_bounds hc0Lt hsPos hsFit h120Le
      have hSubCtx : (ArbCtxPtrs acPtr poolPtr st (s0 + 120#64) (c0 - 120) ⋆ region s0 120 ⋆
          ArbSlot outPtr ⋆ ArbVec3At st u3Ptr vu0 vu1 vu2 ⋆
          ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆ ArbVec3At st w3Ptr vw0 vw1 vw2 ⋆ R) m1 := by
        have hA : (AcbCtxPtrs acPtr poolPtr st (s0 + 120#64) (c0 - 120) ⋆
            (region s0 120 ⋆ ArbSlot outPtr ⋆ ArbVec3At st u3Ptr vu0 vu1 vu2 ⋆
             ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆ ArbVec3At st w3Ptr vw0 vw1 vw2 ⋆ R)) m1 := by
          unfold AcbCtxPtrs; framecalc using hm1
        have hB := acbCtxPtrs_to_arbCtx hLt' hPos' hFit' hA
        framecalc using hB
      have hSl := qg_region_split_arb3 (by framecalc using hSubCtx : (region s0 120 ⋆ _) m1)
      fjoin_vars (inv := fun ok mJ =>
        ∃ (stJ : PoolState) (vout : ArbVal),
          (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
          (ok = 1#64 →
            (∀ u v w : Pt3, arbVec3Contains u vu0 vu1 vu2 →
              arbVec3Contains v vv0 vv1 vv2 → arbVec3Contains w vw0 vw1 vw2 →
              vout.contains (det3Val u v w)) ∧
            (ArbCtxPtrs acPtr poolPtr stJ (s0 + 120#64) (c0 - 120) ⋆ region s0 120 ⋆
             ArbAt stJ outPtr vout ⋆ ArbVec3At stJ u3Ptr vu0 vu1 vu2 ⋆
             ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆ ArbVec3At stJ w3Ptr vw0 vw1 vw2 ⋆ R) mJ) ∧
          (ok = 0#64 →
            (ArbCtxPtrs acPtr poolPtr stJ (s0 + 120#64) (c0 - 120) ⋆ region s0 120 ⋆
             ArbSlot outPtr ⋆ ArbVec3At stJ u3Ptr vu0 vu1 vu2 ⋆
             ArbVec3At stJ v3Ptr vv0 vv1 vv2 ⋆ ArbVec3At stJ w3Ptr vw0 vw1 vw2 ⋆ R) mJ))
      · rintro ⟨stJ, vout, h01, hwfJ, hExtJ, hOk1, hOk0⟩
        exact hJ ok mJ ⟨stJ, vout, h01, hwfJ, hExtJ, Or.inr ⟨rfl, h120Le, hOk1, hOk0⟩⟩
      · unfold ArbVec3Slot ArbVec3At at hSl; wp_unfold
        rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide,
            show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
        refine wp_call_spec hDet2 ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, s0 + 120#64, st, c0 - 120, vv1, vv2, vw1, vw2, _, hwfSt,
          by rw [qg_arbCtx_eq]; framecalc using hSl, fun rc1 st1 vc0 m2 _ hwf1 hExt1 =>
            ⟨fun h1 hInc0 hm2 => ?_, fun h0 hm2 => ?_⟩⟩
        · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [qg_arbCtx_eq] at hm2
          rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide,
              show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
          have hV0 := qg_arbAt_mono_sep hExt1 (by framecalc using hm2 : (ArbAt st v3Ptr vv0 ⋆ _) m2)
          have hW0 := qg_arbAt_mono_sep hExt1 (by framecalc using hV0 : (ArbAt st w3Ptr vw0 ⋆ _) m2)
          refine wp_call_spec hDet2 ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, s0 + 120#64, st1, c0 - 120, vv2, vv0, vw2, vw0, _, hwf1,
            by rw [qg_arbCtx_eq]; framecalc using hW0, fun rc2 st2 vc1 m3 _ hwf2 hExt12 =>
              ⟨fun h1 hInc1 hm3 => ?_, fun h0 hm3 => ?_⟩⟩
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [qg_arbCtx_eq] at hm3
            rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide,
                show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
            have hExt02 := PoolState.Extends.trans hExt1 hExt12
            have hV1 := qg_arbAt_mono_sep hExt12
              (by framecalc using hm3 : (ArbAt st1 (v3Ptr + 40#64) vv1 ⋆ _) m3)
            have hW1 := qg_arbAt_mono_sep hExt12
              (by framecalc using hV1 : (ArbAt st1 (w3Ptr + 40#64) vw1 ⋆ _) m3)
            refine wp_call_spec hDet2 ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, s0 + 120#64, st2, c0 - 120, vv0, vv1, vw0, vw1, _, hwf2,
              by rw [qg_arbCtx_eq]; framecalc using hW1, fun rc3 st3 vc2 m4 _ hwf3 hExt23 =>
                ⟨fun h1 hInc2 hm4 => ?_, fun h0 hm4 => ?_⟩⟩
            · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              rw [qg_arbCtx_eq] at hm4
              rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide,
                  show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hU0 := qg_arbAt_mono_sep hExt03
                (by framecalc using hm4 : (ArbAt st u3Ptr vu0 ⋆ _) m4)
              have hU1 := qg_arbAt_mono_sep hExt03
                (by framecalc using hU0 : (ArbAt st (u3Ptr + 40#64) vu1 ⋆ _) m4)
              have hU2 := qg_arbAt_mono_sep hExt03
                (by framecalc using hU1 : (ArbAt st (u3Ptr + 80#64) vu2 ⋆ _) m4)
              have hC0 := qg_arbAt_mono_sep (PoolState.Extends.trans hExt12 hExt23)
                (by framecalc using hU2 : (ArbAt st1 s0 vc0 ⋆ _) m4)
              have hC1 := qg_arbAt_mono_sep hExt23
                (by framecalc using hC0 : (ArbAt st2 (s0 + 40#64) vc1 ⋆ _) m4)
              refine wp_call_spec hDot3 ?_; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, s0 + 120#64, st3, c0 - 120, vu0, vu1, vu2, vc0, vc1, vc2, _,
                hwf3, by rw [qg_arbCtx_eq]; unfold ArbVec3At; framecalc using hC1,
                fun rc4 st4 vout m5 _ hwf4 hExt34 =>
                  ⟨fun h1 hInc3 hm5 => ?_, fun h0 hm5 => ?_⟩⟩
              · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                rw [qg_arbCtx_eq] at hm5
                have hExt04 := PoolState.Extends.trans hExt03 hExt34
                have hExt24 := PoolState.Extends.trans hExt23 hExt34
                have hV0' := qg_arbAt_mono_sep hExt34
                  (by framecalc using hm5 : (ArbAt st3 v3Ptr vv0 ⋆ _) m5)
                have hV1' := qg_arbAt_mono_sep hExt34
                  (by framecalc using hV0' : (ArbAt st3 (v3Ptr + 40#64) vv1 ⋆ _) m5)
                have hV2' := qg_arbAt_mono_sep hExt24
                  (by framecalc using hV1' : (ArbAt st2 (v3Ptr + 80#64) vv2 ⋆ _) m5)
                have hW0' := qg_arbAt_mono_sep hExt34
                  (by framecalc using hV2' : (ArbAt st3 w3Ptr vw0 ⋆ _) m5)
                have hW1' := qg_arbAt_mono_sep hExt34
                  (by framecalc using hW0' : (ArbAt st3 (w3Ptr + 40#64) vw1 ⋆ _) m5)
                have hW2' := qg_arbAt_mono_sep hExt24
                  (by framecalc using hW1' : (ArbAt st2 (w3Ptr + 80#64) vw2 ⋆ _) m5)
                have hCsl := sep_mono (P' := ArbVec3Slot s0) (fun _ h => qg_arbVec3At_to_slot h)
                  (by framecalc using hW2' : (ArbVec3At st4 s0 vc0 vc1 vc2 ⋆ _) m5)
                have hReg := qg_collapse_arb3 (p := s0) (m := m5) (by framecalc using hCsl :
                  (ArbVec3Slot s0 ⋆ _) m5)
                exact hJ 1#64 m5 ⟨st4, vout, Or.inr rfl, hwf4, hExt04,
                  fun _ => ⟨fun u v w hu hv hw =>
                    hInc3 u (cross3dVal v w) hu
                      ⟨hInc0 _ _ _ _ hv.2.1 hv.2.2 hw.2.1 hw.2.2,
                       hInc1 _ _ _ _ hv.2.2 hv.1 hw.2.2 hw.1,
                       hInc2 _ _ _ _ hv.1 hv.2.1 hw.1 hw.2.1⟩,
                    by unfold ArbVec3At; framecalc using hReg⟩,
                  fun h => absurd h (by decide)⟩
              · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                rw [qg_arbCtx_eq] at hm5
                have hExt04 := PoolState.Extends.trans hExt03 hExt34
                have hExt24 := PoolState.Extends.trans hExt23 hExt34
                have hV0' := qg_arbAt_mono_sep hExt34
                  (by framecalc using hm5 : (ArbAt st3 v3Ptr vv0 ⋆ _) m5)
                have hV1' := qg_arbAt_mono_sep hExt34
                  (by framecalc using hV0' : (ArbAt st3 (v3Ptr + 40#64) vv1 ⋆ _) m5)
                have hV2' := qg_arbAt_mono_sep hExt24
                  (by framecalc using hV1' : (ArbAt st2 (v3Ptr + 80#64) vv2 ⋆ _) m5)
                have hW0' := qg_arbAt_mono_sep hExt34
                  (by framecalc using hV2' : (ArbAt st3 w3Ptr vw0 ⋆ _) m5)
                have hW1' := qg_arbAt_mono_sep hExt34
                  (by framecalc using hW0' : (ArbAt st3 (w3Ptr + 40#64) vw1 ⋆ _) m5)
                have hW2' := qg_arbAt_mono_sep hExt24
                  (by framecalc using hW1' : (ArbAt st2 (w3Ptr + 80#64) vw2 ⋆ _) m5)
                have hCsl := sep_mono (P' := ArbVec3Slot s0) (fun _ h => qg_arbVec3At_to_slot h)
                  (by framecalc using hW2' : (ArbVec3At st4 s0 vc0 vc1 vc2 ⋆ _) m5)
                have hReg := qg_collapse_arb3 (p := s0) (m := m5) (by framecalc using hCsl :
                  (ArbVec3Slot s0 ⋆ _) m5)
                exact hJ 0#64 m5 ⟨st4, .indet, Or.inl rfl, hwf4, hExt04,
                  fun h => absurd h (by decide),
                  fun _ => by unfold ArbVec3At; framecalc using hReg⟩
            · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              rw [qg_arbCtx_eq] at hm4
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hU0 := qg_arbAt_mono_sep hExt03
                (by framecalc using hm4 : (ArbAt st u3Ptr vu0 ⋆ _) m4)
              have hU1 := qg_arbAt_mono_sep hExt03
                (by framecalc using hU0 : (ArbAt st (u3Ptr + 40#64) vu1 ⋆ _) m4)
              have hU2 := qg_arbAt_mono_sep hExt03
                (by framecalc using hU1 : (ArbAt st (u3Ptr + 80#64) vu2 ⋆ _) m4)
              have hV2 := qg_arbAt_mono_sep hExt23
                (by framecalc using hU2 : (ArbAt st2 (v3Ptr + 80#64) vv2 ⋆ _) m4)
              have hW2 := qg_arbAt_mono_sep hExt23
                (by framecalc using hV2 : (ArbAt st2 (w3Ptr + 80#64) vw2 ⋆ _) m4)
              have hS0 := q_arbAt_to_slot_sep (by framecalc using hW2 : (ArbAt st1 s0 vc0 ⋆ _) m4)
              have hS1 := q_arbAt_to_slot_sep
                (by framecalc using hS0 : (ArbAt st2 (s0 + 40#64) vc1 ⋆ _) m4)
              have hReg := qg_collapse_arb3 (p := s0) (m := m4)
                (by unfold ArbVec3Slot; framecalc using hS1)
              exact hJ 0#64 m4 ⟨st3, .indet, Or.inl rfl, hwf3, hExt03,
                fun h => absurd h (by decide),
                fun _ => by unfold ArbVec3At; framecalc using hReg⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            rw [qg_arbCtx_eq] at hm3
            have hExt02 := PoolState.Extends.trans hExt1 hExt12
            have hU0 := qg_arbAt_mono_sep hExt02
              (by framecalc using hm3 : (ArbAt st u3Ptr vu0 ⋆ _) m3)
            have hU1 := qg_arbAt_mono_sep hExt02
              (by framecalc using hU0 : (ArbAt st (u3Ptr + 40#64) vu1 ⋆ _) m3)
            have hU2 := qg_arbAt_mono_sep hExt02
              (by framecalc using hU1 : (ArbAt st (u3Ptr + 80#64) vu2 ⋆ _) m3)
            have hV1 := qg_arbAt_mono_sep hExt12
              (by framecalc using hU2 : (ArbAt st1 (v3Ptr + 40#64) vv1 ⋆ _) m3)
            have hW1 := qg_arbAt_mono_sep hExt12
              (by framecalc using hV1 : (ArbAt st1 (w3Ptr + 40#64) vw1 ⋆ _) m3)
            have hS0 := q_arbAt_to_slot_sep (by framecalc using hW1 : (ArbAt st1 s0 vc0 ⋆ _) m3)
            have hReg := qg_collapse_arb3 (p := s0) (m := m3)
              (by unfold ArbVec3Slot; framecalc using hS0)
            exact hJ 0#64 m3 ⟨st2, .indet, Or.inl rfl, hwf2, hExt02,
              fun h => absurd h (by decide),
              fun _ => by unfold ArbVec3At; framecalc using hReg⟩
        · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          rw [qg_arbCtx_eq] at hm2
          have hU0 := qg_arbAt_mono_sep hExt1 (by framecalc using hm2 : (ArbAt st u3Ptr vu0 ⋆ _) m2)
          have hU1 := qg_arbAt_mono_sep hExt1
            (by framecalc using hU0 : (ArbAt st (u3Ptr + 40#64) vu1 ⋆ _) m2)
          have hU2 := qg_arbAt_mono_sep hExt1
            (by framecalc using hU1 : (ArbAt st (u3Ptr + 80#64) vu2 ⋆ _) m2)
          have hV0 := qg_arbAt_mono_sep hExt1 (by framecalc using hU2 : (ArbAt st v3Ptr vv0 ⋆ _) m2)
          have hW0 := qg_arbAt_mono_sep hExt1 (by framecalc using hV0 : (ArbAt st w3Ptr vw0 ⋆ _) m2)
          have hReg := qg_collapse_arb3 (p := s0) (m := m2)
            (by unfold ArbVec3Slot; framecalc using hW0)
          exact hJ 0#64 m2 ⟨st1, .indet, Or.inl rfl, hwf1, hExt1,
            fun h => absurd h (by decide),
            fun _ => by unfold ArbVec3At; framecalc using hReg⟩
    · rcases htRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · have hA : (AcbCtxPtrs acPtr poolPtr st s0 c0 ⋆
            (ArbSlot outPtr ⋆ ArbVec3At st u3Ptr vu0 vu1 vu2 ⋆
             ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆ ArbVec3At st w3Ptr vw0 vw1 vw2 ⋆ R)) m1 := by
          unfold AcbCtxPtrs; framecalc using hm1
        have hCtx := acbCtxPtrs_to_arbCtx hc0Lt hsPos hsFit hA
        exact hJ 0#64 m1 ⟨st, .indet, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
          Or.inl ⟨ht0, rfl, by framecalc using hCtx⟩⟩
      · exact absurd ht0 hne

/-- `5`: `brep_arb_vec3_sub` WP proof. -/
public theorem brep_arb_vec3_sub_wp (Γ : Env)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) :
    ∀ xs m Q X, brepArbVec3SubSpec xs m Q X →
      Func.wp Γ brep_arb_vec3_sub.body xs m Q X := by
  rintro ⟨acPtr, outPtr, pPtr, qPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, s0, st, c0, vp, vq, dP, dQ, R, hwfSt, hm, hQ⟩
  dsimp only [Func.wp, brep_arb_vec3_sub, brep_arb_vec3_sub_body]
  rw [qg_arbCtx_eq] at hm
  unfold ArbVec3Slot at hm
  obtain ⟨dP0, dP1, dP2, hdP, hmP⟩ := qg_withDom_vec3At_unpack
    (by framecalc using hm : (WithDom (QqbarVec3At st pPtr vp) dP ⋆ _) m)
  obtain ⟨dQ0, dQ1, dQ2, hdQ, hmQ⟩ := qg_withDom_vec3At_unpack
    (by framecalc using hmP : (WithDom (QqbarVec3At st qPtr vq) dQ ⋆ _) m)
  obtain ⟨vpx, RestPx, hpx, hm1, hPackPx⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hmQ : (WithDom (QqbarRealAt st pPtr vp.1) dP0 ⋆ _) m)
  obtain ⟨vqx, RestQx, hqx, hm2, hPackQx⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hm1 : (WithDom (QqbarRealAt st qPtr vq.1) dQ0 ⋆ _) m)
  wp_unfold
  refine qg_arb_bin_disj_step hSub hwfSt (by framecalc using hm2 :
    (ArbCtxPtrs acPtr poolPtr st s0 c0 ⋆ ArbSlot outPtr ⋆
     ArbAt st (pPtr + 24#64) vpx ⋆ ArbAt st (qPtr + 24#64) vqx ⋆ _) m)
    (fun rc1 st1 b0 m1 _ hwf1 hExt1 => ⟨fun h1 hInc0 hm1' => ?_, fun h0 hm1' => ?_⟩)
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
    have hP0 := hPackPx st1 _ m1 hExt1 (by framecalc using hm1')
    have hQ0 := hPackQx st1 _ m1 hExt1 (by framecalc using hP0)
    have hPy0 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hQ0 : (WithDom (QqbarRealAt st (pPtr + 104#64) vp.2.1) dP1 ⋆ _) m1)
    have hQy0 := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hPy0 : (WithDom (QqbarRealAt st (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m1)
    obtain ⟨vpy, RestPy, hpy, hm3, hPackPy⟩ := qg_withDom_qqbarReal_unpack_re
      (by framecalc using hQy0 : (WithDom (QqbarRealAt st1 (pPtr + 104#64) vp.2.1) dP1 ⋆ _) m1)
    obtain ⟨vqy, RestQy, hqy, hm4, hPackQy⟩ := qg_withDom_qqbarReal_unpack_re
      (by framecalc using hm3 : (WithDom (QqbarRealAt st1 (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m1)
    have hOffP : pPtr + 104#64 + 24#64 = pPtr + (128 : BitVec 64) := by rw [BitVec.add_assoc]; rfl
    have hOffQ : qPtr + 104#64 + 24#64 = qPtr + (128 : BitVec 64) := by rw [BitVec.add_assoc]; rfl
    rw [hOffP, hOffQ] at hm4
    refine qg_arb_bin_disj_step hSub hwf1 (by framecalc using hm4 :
      (ArbCtxPtrs acPtr poolPtr st1 s0 c0 ⋆ ArbSlot (outPtr + 40#64) ⋆
       ArbAt st1 (pPtr + (128 : BitVec 64)) vpy ⋆ ArbAt st1 (qPtr + (128 : BitVec 64)) vqy ⋆ _) m1)
      (fun rc2 st2 b1 m2 _ hwf2 hExt12 => ⟨fun h1 hInc1 hm2' => ?_, fun h0 hm2' => ?_⟩)
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      rw [show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide]
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      rw [← hOffP, ← hOffQ] at hm2'
      have hP1 := hPackPy st2 _ m2 hExt12 (by framecalc using hm2')
      have hQ1 := hPackQy st2 _ m2 hExt12 (by framecalc using hP1)
      have hPz0 := qg_withDom_qqbarReal_mono_sep hExt02
        (by framecalc using hQ1 : (WithDom (QqbarRealAt st (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m2)
      have hQz0 := qg_withDom_qqbarReal_mono_sep hExt02
        (by framecalc using hPz0 : (WithDom (QqbarRealAt st (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m2)
      obtain ⟨vpz, RestPz, hpz, hm5, hPackPz⟩ := qg_withDom_qqbarReal_unpack_re
        (by framecalc using hQz0 : (WithDom (QqbarRealAt st2 (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m2)
      obtain ⟨vqz, RestQz, hqz, hm6, hPackQz⟩ := qg_withDom_qqbarReal_unpack_re
        (by framecalc using hm5 : (WithDom (QqbarRealAt st2 (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m2)
      have hOffPz : pPtr + 208#64 + 24#64 = pPtr + (232 : BitVec 64) := by
        rw [BitVec.add_assoc]; rfl
      have hOffQz : qPtr + 208#64 + 24#64 = qPtr + (232 : BitVec 64) := by
        rw [BitVec.add_assoc]; rfl
      rw [hOffPz, hOffQz] at hm6
      refine qg_arb_bin_disj_step hSub hwf2 (by framecalc using hm6 :
        (ArbCtxPtrs acPtr poolPtr st2 s0 c0 ⋆ ArbSlot (outPtr + 80#64) ⋆
         ArbAt st2 (pPtr + (232 : BitVec 64)) vpz ⋆ ArbAt st2 (qPtr + (232 : BitVec 64)) vqz ⋆
           _) m2)
        (fun rc3 st3 b2 m3 _ hwf3 hExt23 => ⟨fun h1 hInc2 hm3' => ?_, fun h0 hm3' => ?_⟩)
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hExt13 := PoolState.Extends.trans hExt12 hExt23
        rw [← hOffPz, ← hOffQz] at hm3'
        have hP2 := hPackPz st3 _ m3 hExt23 (by framecalc using hm3')
        have hQ2 := hPackQz st3 _ m3 hExt23 (by framecalc using hP2)
        have hmA := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hQ2 : (WithDom (QqbarRealAt st1 pPtr vp.1) dP0 ⋆ _) m3)
        have hmB := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hmA : (WithDom (QqbarRealAt st1 qPtr vq.1) dQ0 ⋆ _) m3)
        have hmC := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hmB : (WithDom (QqbarRealAt st2 (pPtr + 104#64) vp.2.1) dP1 ⋆ _) m3)
        have hmD := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hmC : (WithDom (QqbarRealAt st2 (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m3)
        have hmB0 := qg_arbAt_mono_sep hExt13
          (by framecalc using hmD : (ArbAt st1 outPtr b0 ⋆ _) m3)
        have hmB1 := qg_arbAt_mono_sep hExt23
          (by framecalc using hmB0 : (ArbAt st2 (outPtr + 40#64) b1 ⋆ _) m3)
        have hVP := qg_withDom_vec3At_pack (p := pPtr) (v := vp) (m := m3)
          (by framecalc using hmB1 :
            (WithDom (QqbarRealAt st3 pPtr vp.1) dP0 ⋆
             WithDom (QqbarRealAt st3 (pPtr + 104#64) vp.2.1) dP1 ⋆
             WithDom (QqbarRealAt st3 (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m3)
        rw [withDom_congr (fun k => (hdP k).symm)] at hVP
        have hVQ := qg_withDom_vec3At_pack (p := qPtr) (v := vq) (m := m3)
          (by framecalc using hVP :
            (WithDom (QqbarRealAt st3 qPtr vq.1) dQ0 ⋆
             WithDom (QqbarRealAt st3 (qPtr + 104#64) vq.2.1) dQ1 ⋆
             WithDom (QqbarRealAt st3 (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m3)
        rw [withDom_congr (fun k => (hdQ k).symm)] at hVQ
        exact (hQ 1#64 st3 b0 b1 b2 m3 (Or.inr rfl) hwf3 hExt03).1 rfl
          ⟨hInc0 _ _ hpx hqx, hInc1 _ _ hpy hqy, hInc2 _ _ hpz hqz⟩
          (by rw [qg_arbCtx_eq]; unfold ArbVec3At; framecalc using hVQ)
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hExt13 := PoolState.Extends.trans hExt12 hExt23
        rw [← hOffPz, ← hOffQz] at hm3'
        have hP2 := hPackPz st3 _ m3 hExt23 (by framecalc using hm3')
        have hQ2 := hPackQz st3 _ m3 hExt23 (by framecalc using hP2)
        have hmA := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hQ2 : (WithDom (QqbarRealAt st1 pPtr vp.1) dP0 ⋆ _) m3)
        have hmB := qg_withDom_qqbarReal_mono_sep hExt13
          (by framecalc using hmA : (WithDom (QqbarRealAt st1 qPtr vq.1) dQ0 ⋆ _) m3)
        have hmC := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hmB : (WithDom (QqbarRealAt st2 (pPtr + 104#64) vp.2.1) dP1 ⋆ _) m3)
        have hmD := qg_withDom_qqbarReal_mono_sep hExt23
          (by framecalc using hmC : (WithDom (QqbarRealAt st2 (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m3)
        have hS0 := q_arbAt_to_slot_sep (by framecalc using hmD : (ArbAt st1 outPtr b0 ⋆ _) m3)
        have hS1 := q_arbAt_to_slot_sep
          (by framecalc using hS0 : (ArbAt st2 (outPtr + 40#64) b1 ⋆ _) m3)
        have hVP := qg_withDom_vec3At_pack (p := pPtr) (v := vp) (m := m3)
          (by framecalc using hS1 :
            (WithDom (QqbarRealAt st3 pPtr vp.1) dP0 ⋆
             WithDom (QqbarRealAt st3 (pPtr + 104#64) vp.2.1) dP1 ⋆
             WithDom (QqbarRealAt st3 (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m3)
        rw [withDom_congr (fun k => (hdP k).symm)] at hVP
        have hVQ := qg_withDom_vec3At_pack (p := qPtr) (v := vq) (m := m3)
          (by framecalc using hVP :
            (WithDom (QqbarRealAt st3 qPtr vq.1) dQ0 ⋆
             WithDom (QqbarRealAt st3 (qPtr + 104#64) vq.2.1) dQ1 ⋆
             WithDom (QqbarRealAt st3 (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m3)
        rw [withDom_congr (fun k => (hdQ k).symm)] at hVQ
        exact (hQ 0#64 st3 .indet .indet .indet m3 (Or.inl rfl) hwf3 hExt03).2 rfl
          (by rw [qg_arbCtx_eq]; unfold ArbVec3Slot; framecalc using hVQ)
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      rw [← hOffP, ← hOffQ] at hm2'
      have hP1 := hPackPy st2 _ m2 hExt12 (by framecalc using hm2')
      have hQ1 := hPackQy st2 _ m2 hExt12 (by framecalc using hP1)
      have hmA := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hQ1 : (WithDom (QqbarRealAt st1 pPtr vp.1) dP0 ⋆ _) m2)
      have hmB := qg_withDom_qqbarReal_mono_sep hExt12
        (by framecalc using hmA : (WithDom (QqbarRealAt st1 qPtr vq.1) dQ0 ⋆ _) m2)
      have hmC := qg_withDom_qqbarReal_mono_sep hExt02
        (by framecalc using hmB : (WithDom (QqbarRealAt st (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m2)
      have hmD := qg_withDom_qqbarReal_mono_sep hExt02
        (by framecalc using hmC : (WithDom (QqbarRealAt st (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m2)
      have hS0 := q_arbAt_to_slot_sep (by framecalc using hmD : (ArbAt st1 outPtr b0 ⋆ _) m2)
      have hVP := qg_withDom_vec3At_pack (p := pPtr) (v := vp) (m := m2)
        (by framecalc using hS0 :
          (WithDom (QqbarRealAt st2 pPtr vp.1) dP0 ⋆
           WithDom (QqbarRealAt st2 (pPtr + 104#64) vp.2.1) dP1 ⋆
           WithDom (QqbarRealAt st2 (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m2)
      rw [withDom_congr (fun k => (hdP k).symm)] at hVP
      have hVQ := qg_withDom_vec3At_pack (p := qPtr) (v := vq) (m := m2)
        (by framecalc using hVP :
          (WithDom (QqbarRealAt st2 qPtr vq.1) dQ0 ⋆
           WithDom (QqbarRealAt st2 (qPtr + 104#64) vq.2.1) dQ1 ⋆
           WithDom (QqbarRealAt st2 (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m2)
      rw [withDom_congr (fun k => (hdQ k).symm)] at hVQ
      exact (hQ 0#64 st2 .indet .indet .indet m2 (Or.inl rfl) hwf2 hExt02).2 rfl
        (by rw [qg_arbCtx_eq]; unfold ArbVec3Slot; framecalc using hVQ)
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    have hP0 := hPackPx st1 _ m1 hExt1 (by framecalc using hm1')
    have hQ0 := hPackQx st1 _ m1 hExt1 (by framecalc using hP0)
    have hmA := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hQ0 : (WithDom (QqbarRealAt st (pPtr + 104#64) vp.2.1) dP1 ⋆ _) m1)
    have hmB := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hmA : (WithDom (QqbarRealAt st (qPtr + 104#64) vq.2.1) dQ1 ⋆ _) m1)
    have hmC := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hmB : (WithDom (QqbarRealAt st (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m1)
    have hmD := qg_withDom_qqbarReal_mono_sep hExt1
      (by framecalc using hmC : (WithDom (QqbarRealAt st (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m1)
    have hVP := qg_withDom_vec3At_pack (p := pPtr) (v := vp) (m := m1)
      (by framecalc using hmD :
        (WithDom (QqbarRealAt st1 pPtr vp.1) dP0 ⋆
         WithDom (QqbarRealAt st1 (pPtr + 104#64) vp.2.1) dP1 ⋆
         WithDom (QqbarRealAt st1 (pPtr + 208#64) vp.2.2) dP2 ⋆ _) m1)
    rw [withDom_congr (fun k => (hdP k).symm)] at hVP
    have hVQ := qg_withDom_vec3At_pack (p := qPtr) (v := vq) (m := m1)
      (by framecalc using hVP :
        (WithDom (QqbarRealAt st1 qPtr vq.1) dQ0 ⋆
         WithDom (QqbarRealAt st1 (qPtr + 104#64) vq.2.1) dQ1 ⋆
         WithDom (QqbarRealAt st1 (qPtr + 208#64) vq.2.2) dQ2 ⋆ _) m1)
    rw [withDom_congr (fun k => (hdQ k).symm)] at hVQ
    exact (hQ 0#64 st1 .indet .indet .indet m1 (Or.inl rfl) hwf1 hExt1).2 rfl
      (by rw [qg_arbCtx_eq]; unfold ArbVec3Slot; framecalc using hVQ)

/-! ## 3. Layer 2: Certified Fail-Closed Scalar & Vector Order / Equality (`6`–`11`) -/

/-- `6`: `brep_qqbar_vec3_init` WP proof. -/
public theorem brep_qqbar_vec3_init_wp (Γ : Env)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec) :
    ∀ xs m Q X, brepQqbarVec3InitSpec xs m Q X →
      Func.wp Γ brep_qqbar_vec3_init.body xs m Q X := by
  rintro ⟨vPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_vec3_init, brep_qqbar_vec3_init_body]
  unfold QqbarVec3HdrSlot at hm
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hm, fun m1 hm1 => ?_⟩
  dsimp only; wp_unfold
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hm1, fun m2 hm2 => ?_⟩
  dsimp only; wp_unfold
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hm2, fun m3 hm3 => ?_⟩
  dsimp only; wp_unfold
  exact hQ m3 (by unfold QqbarVec3EmptySlot; framecalc using hm3)

private theorem qg_cmpPairDom_to_iso_disj {st : PoolState} {xPtr yPtr : BitVec 64} {x y : CReal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hne : xPtr ≠ yPtr)
    (hm : (WithDom (QqbarRealAt st xPtr x) dX ⋆ WithDom (QqbarRealAt st yPtr y) dY ⋆ R) m) :
    ∃ Px Py : FmpzPoly,
      (QqbarCmpPairDom st xPtr yPtr Px Py (x, (0 : CReal)) (y, (0 : CReal)) dX dY ⋆ R) m ∧
      (∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (QqbarCmpPairDom st' xPtr yPtr Px Py (x, (0 : CReal)) (y, (0 : CReal)) dX dY ⋆ R') m' →
        (QqbarRealCmpPairDom st' xPtr yPtr x y dX dY ⋆ R') m') := by
  obtain ⟨Px, hX⟩ := qg_withDom_qqbarReal_to_iso
    (by framecalc using hm : (WithDom (QqbarRealAt st xPtr x) dX ⋆ _) m)
  obtain ⟨Py, hY⟩ := qg_withDom_qqbarReal_to_iso
    (by framecalc using hX : (WithDom (QqbarRealAt st yPtr y) dY ⋆ _) m)
  refine ⟨Px, Py, by unfold QqbarCmpPairDom; simp only [hne, ↓reduceIte]; framecalc using hY,
    fun st' R' m' hm' => ?_⟩
  unfold QqbarCmpPairDom at hm'; simp only [hne, ↓reduceIte] at hm'
  have h1 := qg_withDom_qqbarIso_to_real (by framecalc using hm' :
    (WithDom (QqbarIsoAt st' xPtr Px (x, (0 : CReal))) dX ⋆ _) m')
  have h2 := qg_withDom_qqbarIso_to_real (by framecalc using h1 :
    (WithDom (QqbarIsoAt st' yPtr Py (y, (0 : CReal))) dY ⋆ _) m')
  unfold QqbarRealCmpPairDom; simp only [hne, ↓reduceIte]; framecalc using h2

/-- `7`: `brep_qqbar_cmp_re_cert` WP proof. -/
public theorem brep_qqbar_cmp_re_cert_wp (Γ : Env)
    (hLt : Γ.Has "arb_lt" arbLtFullSpec)
    (hGt : Γ.Has "arb_gt" arbGtFullSpec)
    (hEq : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hCmp : Γ.Has "qqbar_cmp_re" qqbarCmpReFullSpec)
    (hPartEq : Γ.Has "qqbar_part_equal_exact" qqbarPartEqualExactSpec) :
    ∀ xs m Q X, brepQqbarCmpReCertSpec xs m Q X →
      Func.wp Γ brep_qqbar_cmp_re_cert.body xs m Q X := by
  rintro ⟨ctxPtr, sgnPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, x, y, dX, dY, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_cmp_re_cert, brep_qqbar_cmp_re_cert_body]
  rw [qg_qqbarCtx_eq] at hm
  wp_unfold; fbranch hxyEq hxyNe
  · have hxy : x = y := by
      subst hxyEq
      have h0 : (QqbarRealCmpPairDom st xPtr xPtr x y dX dY ⋆
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
           cell64 sgnPtr oldSgn ⋆ R)) m := by framecalc using hm
      unfold QqbarRealCmpPairDom at h0; simp only [↓reduceIte] at h0
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp h0; exact h1.1
    obtain ⟨hok, hm'⟩ := store_cell64 0#64 (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
    refine ⟨hok, ?_⟩
    exact hQ 1#64 0#64 st _ (Or.inr (Or.inl rfl)) hwfSt (PoolState.Extends.refl st)
      (fun _ => by rw [hxy, cRealSgn_sub_self]; rfl) (by rw [qg_qqbarCtx_eq]; framecalc using hm')
  · obtain ⟨_, _, _, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
      loadVal_cell64 (by framecalc using hu0)
    refine ⟨arbPtr, hldArb, ?_⟩
    have hmDisj := qg_cmpPairDom_to_disj hxyNe
      (by framecalc using hm : (QqbarRealCmpPairDom st xPtr yPtr x y dX dY ⋆ _) m)
    obtain ⟨vx, RestX, hxCon, hm1, hPackX⟩ := qg_withDom_qqbarReal_unpack_re
      (by framecalc using hmDisj : (WithDom (QqbarRealAt st xPtr x) dX ⋆ _) m)
    obtain ⟨vy, RestY, hyCon, hm2, hPackY⟩ := qg_withDom_qqbarReal_unpack_re
      (by framecalc using hm1 : (WithDom (QqbarRealAt st yPtr y) dY ⋆ _) m)
    have hArbCtx := qqbarCtxPtrs_to_arbCtx (by framecalc using hm2 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    have hNe24 : xPtr + 24#64 ≠ yPtr + 24#64 := qg_arb_sep_ne (by framecalc using hArbCtx :
      (ArbAt st (xPtr + 24#64) vx ⋆ ArbAt st (yPtr + 24#64) vy ⋆ _) m)
    have hPair := q_arbCmpPair_of_disj (by framecalc using hArbCtx :
      (ArbAt st (xPtr + 24#64) vx ⋆ ArbAt st (yPtr + 24#64) vy ⋆ _) m)
    refine wp_call_spec hLt ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, s0, st, c0, vx, vy, _, hwfSt, by framecalc using hPair,
      fun rc1 st1 m1 h1_01 hwf1 hExt1 hLt1 hm1' => ?_⟩
    dsimp only; fbranch h1Nz h1Z
    · have hEq1 : rc1 = 1#64 := h1_01.resolve_left h1Nz
      have hBack := qqbarCtxPtrs_of_arbCtx (m := m1) (by framecalc using hm1' :
        (ArbCtxPtrs arbPtr poolPtr st1 s0 c0 ⋆
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           (ArbCmpPair st1 (xPtr + 24#64) (yPtr + 24#64) vx vy ⋆
            RestY ⋆ RestX ⋆ cell64 sgnPtr oldSgn ⋆ R))) m1)
      have hD1 := q_arbCmpPair_to_disj hNe24 (by framecalc using hBack :
        (ArbCmpPair st1 (xPtr + 24#64) (yPtr + 24#64) vx vy ⋆ _) m1)
      have hPX := hPackX st1 _ m1 hExt1 (by framecalc using hD1)
      have hPY := hPackY st1 _ m1 hExt1 (by framecalc using hPX)
      have hCP := (qg_cmpPairDom_pack_disj (by framecalc using hPY :
        (WithDom (QqbarRealAt st1 xPtr x) dX ⋆ WithDom (QqbarRealAt st1 yPtr y) dY ⋆ _) m1)).2
      obtain ⟨hok, hmS⟩ := store_cell64 (BitVec.ofInt 64 (-1))
        (by framecalc using hCP : (cell64 sgnPtr oldSgn ⋆ _) m1)
      wp_unfold; refine ⟨hok, ?_⟩
      exact hQ 1#64 (BitVec.ofInt 64 (-1)) st1 _ (Or.inr (Or.inl rfl)) hwf1 hExt1
        (fun _ => by have := hLt1 hEq1 x y hxCon hyCon; rw [cRealSgn_neg (by grind)])
        (by rw [qg_qqbarCtx_eq]; framecalc using hmS)
    · wp_unfold; refine wp_call_spec hGt ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, s0, st1, c0, vx, vy, _, hwf1, by framecalc using hm1',
        fun rc2 st2 m2 h2_01 hwf2 hExt12 hGt2 hm2' => ?_⟩
      dsimp only
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hBack := qqbarCtxPtrs_of_arbCtx (m := m2) (by framecalc using hm2' :
        (ArbCtxPtrs arbPtr poolPtr st2 s0 c0 ⋆
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           (ArbCmpPair st2 (xPtr + 24#64) (yPtr + 24#64) vx vy ⋆
            RestY ⋆ RestX ⋆ cell64 sgnPtr oldSgn ⋆ R))) m2)
      have hD2 := q_arbCmpPair_to_disj hNe24 (by framecalc using hBack :
        (ArbCmpPair st2 (xPtr + 24#64) (yPtr + 24#64) vx vy ⋆ _) m2)
      have hPX := hPackX st2 _ m2 hExt02 (by framecalc using hD2)
      have hPY := hPackY st2 _ m2 hExt02 (by framecalc using hPX)
      fbranch h2Nz h2Z
      · have hEq2 : rc2 = 1#64 := h2_01.resolve_left h2Nz
        have hCP := (qg_cmpPairDom_pack_disj (by framecalc using hPY :
          (WithDom (QqbarRealAt st2 xPtr x) dX ⋆ WithDom (QqbarRealAt st2 yPtr y) dY ⋆ _) m2)).2
        obtain ⟨hok, hmS⟩ := store_cell64 1#64
          (by framecalc using hCP : (cell64 sgnPtr oldSgn ⋆ _) m2)
        wp_unfold; refine ⟨hok, ?_⟩
        exact hQ 1#64 1#64 st2 _ (Or.inr (Or.inl rfl)) hwf2 hExt02
          (fun _ => by have := hGt2 hEq2 x y hxCon hyCon; rw [cRealSgn_pos (by grind)]; rfl)
          (by rw [qg_qqbarCtx_eq]; framecalc using hmS)
      · obtain ⟨Px, Py, hIsoP, hBackP⟩ := qg_cmpPairDom_to_iso_disj hxyNe
          (by framecalc using hPY :
            (WithDom (QqbarRealAt st2 xPtr x) dX ⋆ WithDom (QqbarRealAt st2 yPtr y) dY ⋆ _) m2)
        refine wp_call_spec hEq ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st2, ar, Px, Py,
          (x, (0 : CReal)), (y, (0 : CReal)), dX, dY, _, hwf2, hwfAr,
          by framecalc using hIsoP, fun rc3 st3 m3 h3_01 hwf3 hExt23 hEq3 hm3 => ?_⟩
        dsimp only; have hExt03 := PoolState.Extends.trans hExt02 hExt23
        fbranch h3Nz h3Z
        · have hEq3' : rc3 = 1#64 := h3_01.resolve_left h3Nz
          have hxy : x = y := congrArg Prod.fst (hEq3 hEq3')
          have hCP := hBackP st3 _ m3 (by framecalc using hm3)
          obtain ⟨hok, hmS⟩ := store_cell64 0#64
            (by framecalc using hCP : (cell64 sgnPtr oldSgn ⋆ _) m3)
          wp_unfold; refine ⟨hok, ?_⟩
          exact hQ 1#64 0#64 st3 _ (Or.inr (Or.inl rfl)) hwf3 hExt03
            (fun _ => by rw [hxy, cRealSgn_sub_self]; rfl)
            (by rw [qg_qqbarCtx_eq]; framecalc using hmS)
        · refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st3, ar, Px, Py,
            (x, (0 : CReal)), (y, (0 : CReal)), dX, dY, _, hwf3, hwfAr,
            by framecalc using hm3, fun c st4 m4 hcTri hwf4 hExt34 hcNeg hcPos hm4 => ?_⟩
          dsimp only; have hExt04 := PoolState.Extends.trans hExt03 hExt34
          wp_unfold; fbranch hcLt hcGe
          · have hcm1 : c = BitVec.ofInt 64 (-1) := by
              rcases hcTri with h | h | h
              · exact h
              · rw [h] at hcLt; exact absurd hcLt (by decide)
              · rw [h] at hcLt; exact absurd hcLt (by decide)
            have hCP := hBackP st4 _ m4 (by framecalc using hm4)
            obtain ⟨hok, hmS⟩ := store_cell64 (BitVec.ofInt 64 (-1))
              (by framecalc using hCP : (cell64 sgnPtr oldSgn ⋆ _) m4)
            refine ⟨hok, ?_⟩
            exact hQ 1#64 (BitVec.ofInt 64 (-1)) st4 _ (Or.inr (Or.inl rfl)) hwf4 hExt04
              (fun _ => by have := hcNeg hcm1; rw [cRealSgn_neg (by grind)])
              (by rw [qg_qqbarCtx_eq]; framecalc using hmS)
          · fbranch hcGt hcLe
            · have hcp1 : c = 1#64 := by
                rcases hcTri with h | h | h
                · rw [h] at hcGt; exact absurd hcGt (by decide)
                · rw [h] at hcGt; exact absurd hcGt (by decide)
                · exact h
              have hCP := hBackP st4 _ m4 (by framecalc using hm4)
              obtain ⟨hok, hmS⟩ := store_cell64 1#64
                (by framecalc using hCP : (cell64 sgnPtr oldSgn ⋆ _) m4)
              refine ⟨hok, ?_⟩
              exact hQ 1#64 1#64 st4 _ (Or.inr (Or.inl rfl)) hwf4 hExt04
                (fun _ => by have := hcPos hcp1; rw [cRealSgn_pos (by grind)]; rfl)
                (by rw [qg_qqbarCtx_eq]; framecalc using hmS)
            · refine wp_call_spec hPartEq ?_; dsimp only [vals, Arg.val]
              refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st4, ar, Px, Py,
                (x, (0 : CReal)), (y, (0 : CReal)), dX, dY, _, hwf4, hwfAr,
                by framecalc using hm4, fun rc5 st5 m5 h5_01 hwf5 hExt45 hPE hm5 => ?_⟩
              dsimp only; have hExt05 := PoolState.Extends.trans hExt04 hExt45
              have hCP := hBackP st5 _ m5 (by framecalc using hm5)
              fbranch h5Nz h5Z
              · have hEq5 : rc5 = 1#64 := h5_01.resolve_left h5Nz
                have hxy : x = y := by simpa using hPE hEq5
                obtain ⟨hok, hmS⟩ := store_cell64 0#64
                  (by framecalc using hCP : (cell64 sgnPtr oldSgn ⋆ _) m5)
                wp_unfold; refine ⟨hok, ?_⟩
                exact hQ 1#64 0#64 st5 _ (Or.inr (Or.inl rfl)) hwf5 hExt05
                  (fun _ => by rw [hxy, cRealSgn_sub_self]; rfl)
                  (by rw [qg_qqbarCtx_eq]; framecalc using hmS)
              · wp_unfold
                exact hQ 2#64 oldSgn st5 m5 (Or.inr (Or.inr rfl)) hwf5 hExt05
                  (fun h => absurd h (by decide)) (by rw [qg_qqbarCtx_eq]; framecalc using hCP)

/-- `8`: `brep_qqbar_sgn` WP proof. -/
public theorem brep_qqbar_sgn_wp (Γ : Env)
    (hSgnF : Γ.Has "brep_arb_sgn_filter" brepArbSgnFilterSpec)
    (hIsZ : Γ.Has "qqbar_is_zero" qqbarIsZeroSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hZero : Γ.Has "qqbar_zero" qqbarZeroFullSpec)
    (hCmpCert : Γ.Has "brep_qqbar_cmp_re_cert" brepQqbarCmpReCertSpec) :
    ∀ xs m Q X, brepQqbarSgnSpec xs m Q X →
      Func.wp Γ brep_qqbar_sgn.body xs m Q X := by
  rintro ⟨ctxPtr, sgnPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, oldSgn, x, dX, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_sgn, brep_qqbar_sgn_body]
  rw [qg_qqbarCtx_eq] at hm
  obtain ⟨hc0Lt, hsPos, hsFit, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  have hldPoly : loadVal m i64 ctxPtr = some polyPtr := loadVal_cell64 (by framecalc using hu0)
  have hldPool : loadVal m i64 polyPtr = some poolPtr := loadVal_cell64 (by framecalc using hu0)
  wp_unfold; refine ⟨polyPtr, hldPoly, poolPtr, hldPool, ?_⟩
  obtain ⟨vx, RestX, hxCon, hm1, hPackX⟩ := qg_withDom_qqbarReal_unpack_re
    (by framecalc using hu0 : (WithDom (QqbarRealAt st xPtr x) dX ⋆ _) m)
  refine wp_call_spec hSgnF ?_; dsimp only [vals, Arg.val]
  refine ⟨st, oldSgn, vx, _, hwfSt, by framecalc using hm1,
    fun rc1 sgn1 m1 h1_01 hSgn1 hm1' => ?_⟩
  dsimp only
  have hBackX := hPackX st _ m1 (PoolState.Extends.refl st) (by framecalc using hm1')
  have hCtx1 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m1) (by framecalc using hBackX :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar ⋆ region s0 c0 ⋆ _) m1)
  fbranch h1Nz h1Z
  · have hEq1 : rc1 = 1#64 := h1_01.resolve_left h1Nz
    wp_unfold
    exact hQ 1#64 sgn1 st m1 (Or.inr (Or.inl rfl)) hwfSt (PoolState.Extends.refl st)
      (fun _ => hSgn1 hEq1 x hxCon) (by rw [qg_qqbarCtx_eq]; framecalc using hCtx1)
  · obtain ⟨Px, hmIso⟩ := qg_withDom_qqbarReal_to_iso
      (by framecalc using hCtx1 : (WithDom (QqbarRealAt st xPtr x) dX ⋆ _) m1)
    refine wp_call_spec hIsZ ?_; dsimp only [vals, Arg.val]
    refine ⟨st, Px, (x, (0 : CReal)), _, withDom_elim (by framecalc using hmIso),
      fun rc2 h2_01 hZ2 => ?_⟩
    dsimp only; fbranch h2Nz h2Z
    · have hEq2 : rc2 = 1#64 := h2_01.resolve_left h2Nz
      have hx0 : x = (0 : CReal) := congrArg Prod.fst (hZ2 hEq2)
      obtain ⟨hok, hmS⟩ := store_cell64 0#64
        (by framecalc using hCtx1 : (cell64 sgnPtr sgn1 ⋆ _) m1)
      wp_unfold; refine ⟨hok, ?_⟩
      exact hQ 1#64 0#64 st _ (Or.inr (Or.inl rfl)) hwfSt (PoolState.Extends.refl st)
        (fun _ => by rw [hx0, cRealSgn_zero]; rfl) (by rw [qg_qqbarCtx_eq]; framecalc using hmS)
    · wp_unfold
      have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hCtx1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m1)
      let ar0 : ArenaState := ar.clearRetired
      have hwf0 : ar0.Wf := hwfAr
      have hret0 : ∀ k, ar0.retired k ↔ False := fun _ => Iff.rfl
      obtain ⟨_, _, _, hu1⟩ := qqbarCtxPtrs_unpack (by framecalc using hmEnt :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 s0 c0 ⋆ _) m1)
      have hldPoly1 : loadVal m1 i64 ctxPtr = some polyPtr :=
        loadVal_cell64 (by framecalc using hu1)
      have hldAr1 : loadVal m1 i64 (polyPtr + 8#64) = some arenaPtr :=
        loadVal_cell64 (by framecalc using hu1)
      have hldTop1 : loadVal m1 i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
        have hF : (cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top) ⋆
            (cell64 arenaPtr ar0.bufPtr ⋆ cell64 (arenaPtr + 16#64) (BitVec.ofNat 64 ar0.cap) ⋆
             region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar0.cap - ar0.top) ⋆
             MemDom ar0.retired ⋆
             cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
             cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
             cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
             region s0 c0 ⋆ MemDom ar.retired ⋆ WithDom (QqbarRealAt st xPtr x) dX ⋆
             cell64 sgnPtr sgn1 ⋆ R)) m1 := by
          unfold FlintArenaAt at hu1; framecalc using hu1
        simpa [ar0, ArenaState.clearRetired] using loadVal_cell64 hF
      refine ⟨polyPtr, hldPoly1, arenaPtr, hldAr1, BitVec.ofNat 64 ar.top, hldTop1, ?_⟩
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar0, _, hwf0, by framecalc using hu1, fun z0 m2 hz0 => ?_⟩
      dsimp only; fbranch hz0Z hz0Nz
      · rcases hz0 with ⟨_, hm2⟩ | ⟨_, hne, _⟩
        · wp_unfold
          have hCtx2 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m2) (by framecalc using hm2 :
            (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
             cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
             cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
             FlintArenaAt arenaPtr ar0 ⋆ region s0 c0 ⋆ _) m2)
          have hCtxBack : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
              WithDom (QqbarRealAt st xPtr x) dX ⋆ cell64 sgnPtr sgn1 ⋆ R) m2 := by
            obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack (by framecalc using hCtx2 :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 s0 c0 ⋆ _) m2)
            have h0 : (MemDom (fun _ => False) ⋆
                (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                 cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                 cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
                 BiPool.At poolPtr st ⋆ cell64 arenaPtr ar.bufPtr ⋆
                 cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
                 cell64 (arenaPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
                 region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆
                 MemDom ar.retired ⋆ region s0 c0 ⋆ WithDom (QqbarRealAt st xPtr x) dX ⋆
                 cell64 sgnPtr sgn1 ⋆ R)) m2 := by
              unfold FlintArenaAt at hu2; dsimp only [ar0, ArenaState.clearRetired] at hu2
              framecalc using hu2
            obtain ⟨mE, mRest, hU, _, hEmp, hRest⟩ := sep_iff.mp h0
            have hmE : mE = ∅ := by
              apply Std.ExtHashMap.ext_getElem?; intro k
              by_cases hk : k ∈ mE
              · exact absurd ((hEmp k).mp hk) id
              · simp [Std.ExtHashMap.getElem?_eq_none hk]
            subst hmE
            have hEqM : mRest = m2 := by
              rw [← hU]; apply Std.ExtHashMap.ext_getElem?; intro k
              rw [union_eq, Std.ExtHashMap.getElem?_union]; simp
            subst hEqM
            have hPack : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
                cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
                FlintArenaAt arenaPtr ar ⋆ region s0 c0 ⋆
                (WithDom (QqbarRealAt st xPtr x) dX ⋆ cell64 sgnPtr sgn1 ⋆ R)) mRest := by
              unfold FlintArenaAt; framecalc using hRest
            have hCtx0 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit hPack
            framecalc using hCtx0
          exact hQ 0#64 sgn1 st m2 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
            (fun h => absurd h (by decide)) (by rw [qg_qqbarCtx_eq]; framecalc using hCtxBack)
        · exact absurd hz0Z hne
      · rcases hz0 with ⟨h0, _⟩ | ⟨hzEq, _, h104Le, hwf1, hExt01, hm2⟩
        · exact absurd h0 hz0Nz
        have hal104 : (((if (104#64 : BitVec 64).toNat = 0 then 8
            else (104#64 : BitVec 64).toNat) + 7) / 8) * 8 = 104 := by decide
        rw [show (104 : BitVec 64) = 104#64 from rfl, hal104] at h104Le hwf1 hExt01 hm2
        let ar1 : ArenaState := ar0.bump 104
        have hCons01 : ar0.Conserves ar1 (fun _ => False) (inRange z0 104) :=
          qg_conserves_bump hret0 (fun k => by rw [hzEq])
        have hHdr := sep_mono (P' := QqbarHdrSlot z0) (fun _ h => q_region104_to_qqbarHdrSlot h)
          (by framecalc using hm2 : (region z0 104 ⋆ _) m2)
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hHdr, fun m3 hm3 => ?_⟩
        dsimp only
        have hSl := qg_emptySlot_to_withDom_slot hm3
        have hCtx3 := qqbarCtxPtrs_pack hc0Lt hsPos hsFit (m := m3) (by framecalc using hSl :
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
           FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m3)
        fjoin_vars (inv := fun rc mJ =>
          ∃ (sgnJ : BitVec 64) (stJ : PoolState) (arJ : ArenaState) (dDead : BitVec 64 → Prop),
            (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
            arJ.Wf ∧ ar0.Extends arJ ∧ ar0.Conserves arJ (fun _ => False) dDead ∧
            (rc = 1#64 → sgnJ = BitVec.ofInt 64 (cRealSgn x)) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ arJ s0 c0 ⋆
             cell64 sgnPtr sgnJ ⋆ WithDom (QqbarRealAt stJ xPtr x) dX ⋆
             MemDom dDead ⋆ MemDom ar.retired ⋆ R) mJ)
        · rintro ⟨sgnJ, stJ, arJ, dDead, hrcTri, hwfJ, hExtJ, hwfArJ, hExtArJ, hConsJ, hSgnJ, hmJ⟩
          have hcov : ∀ k, (dDead k ∨ arJ.retired k) ↔
              inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arJ.top - ar.top) k := by
            intro k; have hk := hConsJ k
            simp only [ArenaState.Delta, ar0, ArenaState.clearRetired, false_or] at hk; exact hk
          obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) hwfArJ
            (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.1)
            (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.1)
            (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.2) hcov
            (by framecalc using hmJ :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ arJ s0 c0 ⋆
               MemDom dDead ⋆ MemDom ar.retired ⋆ _) mJ)
          wp_unfold; refine ⟨hokRel, ?_⟩
          exact hQ rc sgnJ stJ _ hrcTri hwfJ hExtJ hSgnJ
            (by rw [qg_qqbarCtx_eq]; framecalc using hmRel)
        · refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar1, inRange z0 104, _,
            hwfSt, hwf1, by framecalc using hCtx3,
            fun rcZ st4 ar2 dZ' m4 _ hwf4 hExt4 hwfAr2 hExt12 hCons12 =>
              ⟨fun h1 Pz hm4 => ?_, fun h0 hm4 => ?_⟩⟩
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            have hExt02 := ArenaState.Extends.trans hExt01 hExt12
            have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01 hCons12
            have hX4 := qg_withDom_qqbarReal_mono_sep hExt4
              (by framecalc using hm4 : (WithDom (QqbarRealAt st xPtr x) dX ⋆ _) m4)
            have hZreal := qg_withDom_qqbarIso_to_real (by framecalc using hX4 :
              (WithDom (QqbarIsoAt st4 z0 Pz ((0 : CReal), (0 : CReal))) dZ' ⋆ _) m4)
            obtain ⟨hxNeZ, hPair⟩ := qg_cmpPairDom_pack_disj (by framecalc using hZreal :
              (WithDom (QqbarRealAt st4 xPtr x) dX ⋆
               WithDom (QqbarRealAt st4 z0 (0 : CReal)) dZ' ⋆ _) m4)
            refine wp_call_spec hCmpCert ?_; dsimp only [vals, Arg.val]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st4, ar2, sgn1, x, (0 : CReal),
              dX, dZ', MemDom ar.retired ⋆ R, hwf4, hwfAr2,
              by rw [qg_qqbarCtx_eq]; framecalc using hPair,
              fun rcC sgnC st5 m5 hrcC hwf5 hExt45 hSgnC hm5 => ?_⟩
            dsimp only; wp_unfold; rw [qg_qqbarCtx_eq] at hm5
            have hD5 := qg_cmpPairDom_to_disj hxNeZ (by framecalc using hm5 :
              (QqbarRealCmpPairDom st5 xPtr z0 x (0 : CReal) dX dZ' ⋆ _) m5)
            have hDead := withDom_toMemDom (by framecalc using hD5 :
              (WithDom (QqbarRealAt st5 z0 (0 : CReal)) dZ' ⋆ _) m5)
            exact hJ rcC m5 ⟨sgnC, st5, ar2, dZ', hrcC, hwf5, PoolState.Extends.trans hExt4 hExt45,
              hwfAr2, hExt02, hCons02, fun h1' => by rw [hSgnC h1', cRealSgn_sub_zero],
              by framecalc using hDead⟩
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hExt02 := ArenaState.Extends.trans hExt01 hExt12
            have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01 hCons12
            have hX4 := qg_withDom_qqbarReal_mono_sep hExt4
              (by framecalc using hm4 : (WithDom (QqbarRealAt st xPtr x) dX ⋆ _) m4)
            have hDead := withDom_toMemDom (by framecalc using hX4 :
              (WithDom (QqbarSlot z0) dZ' ⋆ _) m4)
            exact hJ 0#64 m4 ⟨sgn1, st4, ar2, dZ', Or.inl rfl, hwf4, hExt4, hwfAr2, hExt02,
              hCons02, fun h => absurd h (by decide), by framecalc using hDead⟩

/-- `9`: `brep_qqbar_eq_re` WP proof. -/
public theorem brep_qqbar_eq_re_wp (Γ : Env)
    (hOv : Γ.Has "arb_overlaps" arbOverlapsFullSpec)
    (hEq : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hCmp : Γ.Has "qqbar_cmp_re" qqbarCmpReFullSpec)
    (hPartEq : Γ.Has "qqbar_part_equal_exact" qqbarPartEqualExactSpec) :
    ∀ xs m Q X, brepQqbarEqReSpec xs m Q X →
      Func.wp Γ brep_qqbar_eq_re.body xs m Q X := by
  rintro ⟨ctxPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, x, y, dX, dY, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, brep_qqbar_eq_re, brep_qqbar_eq_re_body]
  rw [qg_qqbarCtx_eq] at hm
  wp_unfold; fbranch hxyEq hxyNe
  · have hxy : x = y := by
      subst hxyEq
      have h0 : (QqbarRealCmpPairDom st xPtr xPtr x y dX dY ⋆
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ R)) m := by
        framecalc using hm
      unfold QqbarRealCmpPairDom at h0; simp only [↓reduceIte] at h0
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp h0; exact h1.1
    exact hQ 1#64 st m (Or.inr (Or.inl rfl)) hwfSt (PoolState.Extends.refl st)
      (fun h => absurd h (by decide)) (fun _ => hxy) (by rw [qg_qqbarCtx_eq]; framecalc using hm)
  · obtain ⟨_, _, _, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
      loadVal_cell64 (by framecalc using hu0)
    refine ⟨arbPtr, hldArb, ?_⟩
    have hmDisj := qg_cmpPairDom_to_disj hxyNe
      (by framecalc using hm : (QqbarRealCmpPairDom st xPtr yPtr x y dX dY ⋆ _) m)
    refine qg_arb_overlaps_re_step hOv hwfSt (by framecalc using hmDisj)
      (fun rc1 st1 m1 h1_01 hwf1 hExt1 hDisj hm1 => ?_)
    dsimp only; fbranch h1Z h1Nz
    · wp_unfold
      have hCP := (qg_cmpPairDom_pack_disj (by framecalc using hm1 :
        (WithDom (QqbarRealAt st1 xPtr x) dX ⋆ WithDom (QqbarRealAt st1 yPtr y) dY ⋆ _) m1)).2
      exact hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1 (fun _ => hDisj h1Z)
        (fun h => absurd h (by decide)) (by rw [qg_qqbarCtx_eq]; framecalc using hCP)
    · obtain ⟨Px, Py, hIsoP, hBackP⟩ := qg_cmpPairDom_to_iso_disj hxyNe
        (by framecalc using hm1 :
          (WithDom (QqbarRealAt st1 xPtr x) dX ⋆ WithDom (QqbarRealAt st1 yPtr y) dY ⋆ _) m1)
      refine wp_call_spec hEq ?_; dsimp only [vals, Arg.val]
      refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st1, ar, Px, Py,
        (x, (0 : CReal)), (y, (0 : CReal)), dX, dY, R, hwf1, hwfAr,
        by framecalc using hIsoP, fun rc2 st2 m2 h2_01 hwf2 hExt12 hEq2 hm2 => ?_⟩
      dsimp only; have hExt02 := PoolState.Extends.trans hExt1 hExt12
      fbranch h2Nz h2Z
      · have hEq2' : rc2 = 1#64 := h2_01.resolve_left h2Nz
        have hB2 := hBackP st2 _ m2 (by framecalc using hm2)
        wp_unfold
        exact hQ 1#64 st2 m2 (Or.inr (Or.inl rfl)) hwf2 hExt02
          (fun h => absurd h (by decide)) (fun _ => congrArg Prod.fst (hEq2 hEq2'))
          (by rw [qg_qqbarCtx_eq]; framecalc using hB2)
      · refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st2, ar, Px, Py,
          (x, (0 : CReal)), (y, (0 : CReal)), dX, dY, R, hwf2, hwfAr,
          by framecalc using hm2, fun c st3 m3 hcTri hwf3 hExt23 hcNeg hcPos hm3 => ?_⟩
        dsimp only; have hExt03 := PoolState.Extends.trans hExt02 hExt23
        fbranch hcNz hcZ
        · have hneXY : x ≠ y := by
            rcases hcTri with h | h | h
            · have := hcNeg h; grind
            · exact absurd h hcNz
            · have := hcPos h; grind
          have hB3 := hBackP st3 _ m3 (by framecalc using hm3)
          wp_unfold
          exact hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03 (fun _ => hneXY)
            (fun h => absurd h (by decide)) (by rw [qg_qqbarCtx_eq]; framecalc using hB3)
        · refine wp_call_spec hPartEq ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st3, ar, Px, Py,
            (x, (0 : CReal)), (y, (0 : CReal)), dX, dY, R, hwf3, hwfAr,
            by framecalc using hm3, fun rc4 st4 m4 h4_01 hwf4 hExt34 hPE hm4 => ?_⟩
          dsimp only; have hExt04 := PoolState.Extends.trans hExt03 hExt34
          fbranch h4Nz h4Z
          · have hEq4 : rc4 = 1#64 := h4_01.resolve_left h4Nz
            have hB4 := hBackP st4 _ m4 (by framecalc using hm4)
            wp_unfold
            exact hQ 1#64 st4 m4 (Or.inr (Or.inl rfl)) hwf4 hExt04
              (fun h => absurd h (by decide)) (fun _ => by simpa using hPE hEq4)
              (by rw [qg_qqbarCtx_eq]; framecalc using hB4)
          · have hB4 := hBackP st4 _ m4 (by framecalc using hm4)
            wp_unfold
            exact hQ 2#64 st4 m4 (Or.inr (Or.inr rfl)) hwf4 hExt04
              (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              (by rw [qg_qqbarCtx_eq]; framecalc using hB4)

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`100%` of Public Theorems) -/

#assert_std3 qg_arbCtx_eq
#assert_std3 qg_qqbarCtx_eq
#assert_std3 qg_qqbarRealAt_mono
#assert_std3 qg_qqbarVec2At_mono
#assert_std3 qg_qqbarVec3At_mono
#assert_std3 qg_withDom_qqbarReal_mono_sep
#assert_std3 qg_withDom_qqbarVec2_mono_sep
#assert_std3 qg_withDom_qqbarVec3_mono_sep
#assert_std3 qg_arbAt_mono_sep
#assert_std3 qg_arbVec3At_to_slot
#assert_std3 qg_qqbarRealAt_to_slot
#assert_std3 qg_withDom_qqbarIso_to_real
#assert_std3 qg_withDom_qqbarReal_to_iso
#assert_std3 qg_withDom_qqbarReal_to_slot
#assert_std3 qg_withDom_qqbarReal_unpack_re
#assert_std3 qg_withDom_vec2At_unpack
#assert_std3 qg_withDom_vec2At_pack
#assert_std3 qg_withDom_vec3At_unpack
#assert_std3 qg_withDom_vec3At_pack
#assert_std3 qg_withDom_vec3Slot_unpack
#assert_std3 qg_withDom_vec3Slot_pack
#assert_std3 qg_withDom_sectorJet_unpack
#assert_std3 qg_withDom_sectorJet_pack
#assert_std3 qg_emptySlot_to_withDom_slot
#assert_std3 qg_conserves_bump
#assert_std3 qg_conserves_congr
#assert_std3 qg_conserves_or_right
#assert_std3 qg_reattach_retired
#assert_std3 qg_conserves_or_left
#assert_std3 qg_region_split_arb2
#assert_std3 qg_collapse_arb2
#assert_std3 qg_region_split_arb3
#assert_std3 qg_collapse_arb3
#assert_std3 qg_region_split_arb4
#assert_std3 qg_collapse_arb4
#assert_std3 qg_region_split_qqbarHdr2
#assert_std3 qg_region_split_qqbarHdr3
#assert_std3 qg_inRange208_iff
#assert_std3 qg_inRange312_iff
#assert_std3 qg_inRange416_iff
#assert_std3 qg_inRange520_iff
#assert_std3 qg_vec3EmptySlot_to_withDom
#assert_std3 qg_memDom_of_2
#assert_std3 qg_memDom_of_3
#assert_std3 qg_memDom_of_4
#assert_std3 qg_memDom_of_5
#assert_std3 qg_arb_sep_ne
#assert_std3 qg_qqbarReal_sep_ne
#assert_std3 qg_cmpPairDom_pack_disj
#assert_std3 qg_cmpPairDom_to_disj
#assert_std3 qg_arb_bin_disj_step
#assert_std3 qg_qqbar_bin_real_dom_step
#assert_std3 qg_commit_real_tail
#assert_std3 qg_arbCtxPtrs_restore_same
#assert_std3 qg_arb_overlaps_re_step
#assert_std3 brep_arb_sgn_filter_wp
#assert_std3 brep_arb_det2_wp
#assert_std3 brep_arb_dot3_wp
#assert_std3 brep_arb_det3_wp
#assert_std3 brep_arb_vec3_sub_wp
#assert_std3 brep_qqbar_vec3_init_wp
#assert_std3 brep_qqbar_cmp_re_cert_wp
#assert_std3 brep_qqbar_sgn_wp
#assert_std3 brep_qqbar_eq_re_wp

end LeanQbe.T.Examples.BRep.Proofs

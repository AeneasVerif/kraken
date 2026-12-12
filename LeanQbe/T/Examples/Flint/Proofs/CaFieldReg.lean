/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldNf
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import Init.Grind.Ordered.Rat

/-!
# FrameCalc WP Proofs for Calcium `ca_field` Extension & NF Registration (`8`, `9`, `10`, `12`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for context extension and univariate number-field registration in `Flint/Src/CaField.lean`:
* `ca_ctx_ext_find_or_add_const` (Fn 8)
* `ca_ctx_ext_find_or_add_qqbar` (Fn 9)
* `ca_ctx_ext_find_or_add_unary` (Fn 10)
* `ca_ctx_field_nf_from_ext` (Fn 12).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Pure `CaQqbarQSep`, Extension-Appending, & Field-Appending Helpers -/

private theorem caDistGt_symm {d x y : CReal} (h : caDistGt d x y) : caDistGt d y x :=
  h.elim Or.inr Or.inl

private theorem ratBall_abs_le {b : RatBall} {u v : CReal}
    (hu : ArbVal.contains u (.ball b)) (hv : ArbVal.contains v (.ball b)) :
    u - v ≤ CReal.ofRat (2 * b.rad) ∧ v - u ≤ CReal.ofRat (2 * b.rad) := by
  simp only [ArbVal.contains, CReal.inBall] at hu hv
  have h1 : CReal.ofRat (b.mid - b.rad) = CReal.ofRat b.mid - CReal.ofRat b.rad := by
    rw [CReal.ofRat_sub]
  have h2 : CReal.ofRat (b.mid + b.rad) = CReal.ofRat b.mid + CReal.ofRat b.rad := by
    rw [CReal.ofRat_add]
  have h3 : CReal.ofRat (2 * b.rad) = CReal.ofRat b.rad + CReal.ofRat b.rad := by
    rw [← CReal.ofRat_add]; congr 1; grind
  rw [h1, h2] at hu hv; rw [h3]; grind

private theorem caQqbarQSep_overlap_eq {P : FmpzPoly} {z1 z2 : CComplex} {b1 b2 : AcbVal}
    (h1 : CaQqbarQSep P z1 b1) (h2 : CaQqbarQSep P z2 b2)
    (hr1 : evalZPolyC P z1 = (0, 0)) (hr2 : evalZPolyC P z2 = (0, 0))
    (hov : caAcbOverlaps b1 b2) : z1 = z2 := by
  obtain ⟨r1, i1, rfl, hc1, hsep1⟩ := h1
  obtain ⟨r2, i2, rfl, hc2, hsep2⟩ := h2
  obtain ⟨u, hu1, hu2⟩ := hov
  apply Classical.byContradiction; intro hne
  have hrRe1 := ratBall_abs_le hc1.1 hu1.1
  have hrIm1 := ratBall_abs_le hc1.2 hu1.2
  have hrRe2 := ratBall_abs_le hu2.1 hc2.1
  have hrIm2 := ratBall_abs_le hu2.2 hc2.2
  let M1 := max r1.rad i1.rad
  let M2 := max r2.rad i2.rad
  have hm1r : CReal.ofRat (2 * r1.rad) ≤ CReal.ofRat (2 * M1) :=
    (CReal.ofRat_le_iff _ _).mpr (by dsimp only [M1, max]; split <;> grind)
  have hm1i : CReal.ofRat (2 * i1.rad) ≤ CReal.ofRat (2 * M1) :=
    (CReal.ofRat_le_iff _ _).mpr (by dsimp only [M1, max]; split <;> grind)
  have hm2r : CReal.ofRat (2 * r2.rad) ≤ CReal.ofRat (2 * M2) :=
    (CReal.ofRat_le_iff _ _).mpr (by dsimp only [M2, max]; split <;> grind)
  have hm2i : CReal.ofRat (2 * i2.rad) ≤ CReal.ofRat (2 * M2) :=
    (CReal.ofRat_le_iff _ _).mpr (by dsimp only [M2, max]; split <;> grind)
  have hsum : CReal.ofRat (2 * M1 + 2 * M2) = CReal.ofRat (2 * M1) + CReal.ofRat (2 * M2) :=
    CReal.ofRat_add _ _
  by_cases hM : M2 ≤ M1
  · have hle4 : CReal.ofRat (2 * M1 + 2 * M2) ≤ CReal.ofRat (4 * M1) :=
      (CReal.ofRat_le_iff _ _).mpr (by grind)
    rcases hsep1 z2 hr2 (Ne.symm hne) with (hgt | hgt) | (hgt | hgt) <;> grind
  · have hle4 : CReal.ofRat (2 * M1 + 2 * M2) ≤ CReal.ofRat (4 * M2) :=
      (CReal.ofRat_le_iff _ _).mpr (by grind)
    rcases hsep2 z1 hr1 hne with (hgt | hgt) | (hgt | hgt) <;> grind

private theorem caFieldEntry_wf_append_ext {exts : List CaExtEntry} {eNew : CaExtEntry}
    {f : CaFieldEntry} (hf : f.Wf exts) : f.Wf (exts ++ [eNew]) := by
  have hRef : f.toRef (exts ++ [eNew]) = f.toRef exts := by
    cases f with
    | qq => rfl
    | nf e nfMod =>
      obtain ⟨_, P, z, ent, hent, _, _, _, _⟩ := hf
      have hlt : e < exts.length := by
        apply Classical.byContradiction; intro h
        rw [List.getElem?_eq_none (by omega)] at hent; cases hent
      simp only [CaFieldEntry.toRef, List.getElem?_append_left hlt]
    | mpoly es ideal iv sc vp =>
      obtain ⟨_, hlt, _, _, _, _⟩ := hf
      simp only [CaFieldEntry.toRef]
      split <;> (congr 1; apply List.map_congr_left; intro i hi
                 simp only [List.getElem?_append_left (hlt i hi)])
  refine ⟨by rw [hRef]; exact hf.1, ?_⟩
  cases f with
  | qq => trivial
  | nf e nfMod =>
    obtain ⟨_, P, z, ent, hent, hmon, hlen, hroot⟩ := hf
    have hlt : e < exts.length := by
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hent; cases hent
    exact ⟨P, z, ent, by rw [List.getElem?_append_left hlt]; exact hent, hmon, hlen, hroot⟩
  | mpoly es ideal iv sc vp =>
    obtain ⟨_, hlt, h24, hid, hnv, hv, hpos⟩ := hf
    exact ⟨fun i hi => Nat.lt_of_lt_of_le (hlt i hi) (by simp), h24, hid, hnv, hv, hpos⟩

private theorem caCtxState_extends_append_ext (cs : CaCtxState) (eNew : CaExtEntry) :
    cs.Extends { cs with exts := cs.exts ++ [eNew] } := by
  refine ⟨by simp, Nat.le_refl _, Nat.le_refl _, fun i hi => ?_, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  exact ⟨cs.exts[i]'hi, cs.exts[i]'hi, List.getElem?_eq_getElem hi,
    by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi], rfl, rfl, rfl,
    fun _ _ _ => id⟩

private theorem caCtxState_extends_append_arg_ext (cs : CaCtxState) (aNew : CaElemRef)
    (eNew : CaExtEntry) (mNew : Mem 64) :
    cs.Extends { cs with
      exts := cs.exts ++ [eNew], args := cs.args ++ [aNew],
      argSnap := fun i => if i = cs.args.length then mNew else cs.argSnap i } := by
  refine ⟨by simp, Nat.le_refl _, by simp, fun i hi => ?_, fun _ _ => rfl, fun i hi => ?_,
    fun i hi => by simp [Nat.ne_of_lt hi], rfl⟩
  · exact ⟨cs.exts[i]'hi, cs.exts[i]'hi, List.getElem?_eq_getElem hi,
      by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi], rfl, rfl, rfl,
      fun _ _ _ => id⟩
  · exact List.getElem?_append_left hi

private theorem caExtEntry_wfAt_mono {L : CaCtxLayout} {cs cs' : CaCtxState} {i : Nat}
    {e : CaExtEntry} (hwf : cs.Wf L) (hExt : cs.Extends cs')
    (hfields : ∀ j, j < cs.fields.length → cs'.fields[j]? = cs.fields[j]?)
    (he : e.WfAt cs i) : e.WfAt cs' i := by
  unfold CaExtEntry.WfAt at he ⊢
  refine ⟨he.1, he.2.1, ?_⟩
  cases hk : e.kind with
  | qqbar poly val => rw [hk] at he; exact he.2.2
  | constPi | constLog2 | atanOf _ | atanhOf _ => rw [hk] at he; exact he.2.2
  | expOf arg | logOf arg | sqrtOf arg =>
    rw [hk] at he
    obtain ⟨aidx, argElem, hargIdx, hgetA, hwfA, hscA, hdenA, hltA⟩ := he.2.2
    have halt : aidx < cs.args.length := by
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hgetA; cases hgetA
    have hfiLt := (caElemWf_field_lt hwf hwfA).1
    refine ⟨aidx, argElem, hargIdx, (hExt.2.2.2.2.2.1 aidx halt).trans hgetA,
      caElemWf_mono_ctx hExt hwfA, ?_, caDen_mono_ctx hwf hExt hdenA, fun f hf k hk' => ?_⟩
    · rw [caFieldScale_mono_ctx hExt hfiLt]; exact hscA
    · rw [hfields _ hfiLt] at hf; exact hltA f hf k hk'

private theorem caCtxState_wf_append_ext {L : CaCtxLayout} {cs : CaCtxState} {eNew : CaExtEntry}
    (hwf : cs.Wf L) (hcap : cs.exts.length < L.extCap)
    (heNew : eNew.WfAt { cs with exts := cs.exts ++ [eNew] } cs.exts.length) :
    ({ cs with exts := cs.exts ++ [eNew] } : CaCtxState).Wf L := by
  let cs' : CaCtxState := { cs with exts := cs.exts ++ [eNew] }
  have hExt := caCtxState_extends_append_ext cs eNew
  refine ⟨hwf.1, by simp only [List.length_append, List.length_singleton]; omega,
    hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, fun i hi => ?_,
    fun f hf => caFieldEntry_wf_append_ext (hwf.2.2.2.2.2.2.1 f hf),
    fun a ha => caElemWf_mono_ctx hExt (hwf.2.2.2.2.2.2.2.1 a ha), hwf.2.2.2.2.2.2.2.2⟩
  by_cases hlt : i < cs.exts.length
  · have hget : cs'.exts[i]'hi = cs.exts[i]'hlt := List.getElem_append_left hlt
    rw [hget]
    exact caExtEntry_wfAt_mono hwf hExt (fun _ _ => rfl) (hwf.2.2.2.2.2.1 i hlt)
  · have heq : i = cs.exts.length := by
      simp only [List.length_append, List.length_singleton] at hi; omega
    subst heq
    have hget : cs'.exts[cs.exts.length]'hi = eNew := by simp [cs']
    rw [hget]; exact heNew

private theorem caCtxState_wf_append_arg_ext {L : CaCtxLayout} {cs : CaCtxState}
    {aNew : CaElemRef} {eNew : CaExtEntry} {mNew : Mem 64}
    (hwf : cs.Wf L) (hecap : cs.exts.length < L.extCap) (hacap : cs.args.length < L.argCap)
    (haWf : CaElemWf cs aNew)
    (heNew : eNew.WfAt { cs with
      exts := cs.exts ++ [eNew], args := cs.args ++ [aNew],
      argSnap := fun i => if i = cs.args.length then mNew else cs.argSnap i }
      cs.exts.length) :
    ({ cs with
      exts := cs.exts ++ [eNew], args := cs.args ++ [aNew],
      argSnap := fun i => if i = cs.args.length then mNew else cs.argSnap i } :
      CaCtxState).Wf L := by
  let cs' : CaCtxState := { cs with
    exts := cs.exts ++ [eNew], args := cs.args ++ [aNew],
    argSnap := fun i => if i = cs.args.length then mNew else cs.argSnap i }
  have hExt := caCtxState_extends_append_arg_ext cs aNew eNew mNew
  refine ⟨hwf.1, by simp only [List.length_append, List.length_singleton]; omega,
    hwf.2.2.1, by simp only [List.length_append, List.length_singleton]; omega,
    hwf.2.2.2.2.1, fun i hi => ?_, fun f hf => caFieldEntry_wf_append_ext (hwf.2.2.2.2.2.2.1 f hf),
    fun a ha => ?_, hwf.2.2.2.2.2.2.2.2⟩
  · by_cases hlt : i < cs.exts.length
    · have hget : cs'.exts[i]'hi = cs.exts[i]'hlt := List.getElem_append_left hlt
      rw [hget]
      exact caExtEntry_wfAt_mono hwf hExt (fun _ _ => rfl) (hwf.2.2.2.2.2.1 i hlt)
    · have heq : i = cs.exts.length := by
        simp only [List.length_append, List.length_singleton] at hi; omega
      subst heq; have hget : cs'.exts[cs.exts.length]'hi = eNew := by simp [cs']
      rw [hget]; exact heNew
  · simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact caElemWf_mono_ctx hExt (hwf.2.2.2.2.2.2.2.1 a ha)
    · exact caElemWf_mono_ctx hExt haWf

/-! ## Heap Splitting Helpers for `exts`, `args`, & `fields` Tail Slots -/

private theorem bv64_stride_add (p : BitVec 64) (s len : Nat) (h1 : s * (len + 1) < 2 ^ 64) :
    p + BitVec.ofNat 64 (s * len) + BitVec.ofNat 64 s = p + BitVec.ofNat 64 (s * (len + 1)) := by
  have hmul : s * (len + 1) = s * len + s := by rw [Nat.mul_add, Nat.mul_one]
  rw [hmul] at h1 ⊢
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : s * len < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s < 2 ^ 64),
      Nat.mod_eq_of_lt h1]

private theorem region_ext_tail_split {p : BitVec 64} {len cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hlt : len < cap) (hcap : cap < 2 ^ 24)
    (hm : (region (p + BitVec.ofNat 64 (224 * len)) (224 * (cap - len)) ⋆ R) m) :
    (region (p + BitVec.ofNat 64 (224 * len)) 224 ⋆
      region (p + BitVec.ofNat 64 (224 * (len + 1))) (224 * (cap - (len + 1))) ⋆ R) m := by
  have hsum : 224 * (cap - len) = 224 + 224 * (cap - (len + 1)) := by omega
  have hle : 224 + 224 * (cap - (len + 1)) ≤ 2 ^ 64 := by omega
  have haddr := bv64_stride_add p 224 len (by omega)
  have h1 := sep_mono (P' := region (p + BitVec.ofNat 64 (224 * len)) 224 ⋆
      region (p + BitVec.ofNat 64 (224 * len) + BitVec.ofNat 64 224) (224 * (cap - (len + 1))))
    (fun _ h => by rw [hsum, region_split hle] at h; exact h) hm
  rw [haddr] at h1; framecalc using h1

private theorem region_ext_tail_merge {p : BitVec 64} {len cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hlt : len < cap) (hcap : cap < 2 ^ 24)
    (hm : (region (p + BitVec.ofNat 64 (224 * len)) 224 ⋆
      region (p + BitVec.ofNat 64 (224 * (len + 1))) (224 * (cap - (len + 1))) ⋆ R) m) :
    (region (p + BitVec.ofNat 64 (224 * len)) (224 * (cap - len)) ⋆ R) m := by
  have hsum : 224 + 224 * (cap - (len + 1)) = 224 * (cap - len) := by omega
  have hle : 224 + 224 * (cap - (len + 1)) ≤ 2 ^ 64 := by omega
  have haddr := bv64_stride_add p 224 len (by omega)
  rw [← haddr] at hm
  have h1 := region_merge_step (p := p + BitVec.ofNat 64 (224 * len)) (a := 224)
    (b := 224 * (cap - (len + 1))) (R := R) (m := m) hle (by framecalc using hm)
  rw [hsum] at h1; exact h1

private theorem region_arg_tail_split {p : BitVec 64} {len cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hlt : len < cap) (hcap : cap < 2 ^ 24)
    (hm : (region (p + BitVec.ofNat 64 (144 * len)) (144 * (cap - len)) ⋆ R) m) :
    (CaHdrSlot (p + BitVec.ofNat 64 (144 * len)) ⋆
      region (p + BitVec.ofNat 64 (144 * (len + 1))) (144 * (cap - (len + 1))) ⋆ R) m := by
  have hsum : 144 * (cap - len) = 144 + 144 * (cap - (len + 1)) := by omega
  have hle : 144 + 144 * (cap - (len + 1)) ≤ 2 ^ 64 := by omega
  have haddr := bv64_stride_add p 144 len (by omega)
  have h1 := sep_mono (P' := region (p + BitVec.ofNat 64 (144 * len)) 144 ⋆
      region (p + BitVec.ofNat 64 (144 * len) + BitVec.ofNat 64 144) (144 * (cap - (len + 1))))
    (fun _ h => by rw [hsum, region_split hle] at h; exact h) hm
  rw [haddr] at h1; unfold CaHdrSlot; framecalc using h1

private theorem region_arg_tail_merge {p : BitVec 64} {len cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hlt : len < cap) (hcap : cap < 2 ^ 24)
    (hm : (CaHdrSlot (p + BitVec.ofNat 64 (144 * len)) ⋆
      region (p + BitVec.ofNat 64 (144 * (len + 1))) (144 * (cap - (len + 1))) ⋆ R) m) :
    (region (p + BitVec.ofNat 64 (144 * len)) (144 * (cap - len)) ⋆ R) m := by
  unfold CaHdrSlot at hm
  have hsum : 144 + 144 * (cap - (len + 1)) = 144 * (cap - len) := by omega
  have hle : 144 + 144 * (cap - (len + 1)) ≤ 2 ^ 64 := by omega
  have haddr := bv64_stride_add p 144 len (by omega)
  rw [← haddr] at hm
  have h1 := region_merge_step (p := p + BitVec.ofNat 64 (144 * len)) (a := 144)
    (b := 144 * (cap - (len + 1))) (R := R) (m := m) hle (by framecalc using hm)
  rw [hsum] at h1; exact h1

private theorem region40_to_arbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 5 p (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩
  all_goals first | simp at hlen | skip
  simp only [array64] at harr
  have ha1 : p + 24#64 + 8#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆
      (cell64 (p + 24#64) w3 ⋆ cell64 (p + 24#64 + 8#64) w4)) m := by rw [ha1]; framecalc using harr
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨w0, w1, w2, h1⟩, ⟨w3, w4, h2⟩⟩

private theorem arbSlot_to_region40 {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    region p 40 m := by
  obtain ⟨m1, m2, rfl, hd, ⟨w0, w1, w2, h1⟩, ⟨w3, w4, h2⟩⟩ := sep_iff.mp hm
  have ha1 : p + 24#64 + 8#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1] at h2
  have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
  have ha : array64 p [w0, w1, w2, w3, w4] (m1.union m2) := by
    simp only [array64]; framecalc using h0
  exact array64_to_region (by simp) ha

private theorem region80_to_acbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 80 m) :
    AcbSlot p m := by
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, region40_to_arbSlot h1, region40_to_arbSlot h2⟩

private theorem acbSlot_to_region80 {p : BitVec 64} {m : Mem 64} (hm : AcbSlot p m) :
    region p 80 m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  have h0 : (region p 40 ⋆ region (p + 40#64) 40 ⋆ emp) (m1.union m2) := by
    have h12 := sep_iff.mpr ⟨m1, m2, rfl, hd, arbSlot_to_region40 h1, arbSlot_to_region40 h2⟩
    framecalc using h12
  have hme : (region p 80 ⋆ emp) (m1.union m2) :=
    region_merge_step (p := p) (a := 40) (b := 40) (R := emp) (m := m1.union m2) (by decide) h0
  rw [sep_emp] at hme; exact hme

private theorem qqbarSlot_to_region104_dom {p : BitVec 64} {m : Mem 64} (hm : QqbarSlot p m) :
    ∃ D : BitVec 64 → Prop, (region p 104 ⋆ MemDom D) m := by
  obtain ⟨mP, mA, rfl, hd, ⟨alloc, n, ws, hws, cPtr, _, _, hP⟩, hA⟩ := sep_iff.mp hm
  obtain ⟨mArr, mHdr, huP, hdP, hArr, hHdr⟩ := sep_iff.mp
    (by framecalc using hP : (array64 cPtr ws ⋆ (cell64 p cPtr ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ws.length))) mP)
  have hHdrReg : region p 24 mHdr := by
    have ha : array64 p [cPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 ws.length] mHdr := by
      simp only [array64]; framecalc using hHdr
    exact array64_to_region (by simp) ha
  have hAreg : region (p + 24#64) 80 mA := acbSlot_to_region80 hA
  have hDom : MemDom (fun k => k ∈ mArr) mArr := fun _ => Iff.rfl
  have htot : (region p 24 ⋆ region (p + 24#64) 80 ⋆ MemDom (fun k => k ∈ mArr))
      (mP.union mA) := by
    have h0 := sep_iff.mpr ⟨mP, mA, rfl, hd,
      sep_iff.mpr ⟨mArr, mHdr, huP, hdP, hDom, hHdrReg⟩, hAreg⟩
    framecalc using h0
  exact ⟨fun k => k ∈ mArr,
    region_merge_step (p := p) (a := 24) (b := 80) (m := mP.union mA) (by decide) htot⟩

private theorem fmpzPolyAt_to_reads {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ F) m) :
    FmpzPolyReads st m p P := by
  obtain ⟨mP, mF, rfl, hd, ⟨hnorm, cPtr, hs, tail, hlen, halt, hden, hcells⟩, hF⟩ := sep_iff.mp hm
  have hP0 := sep_iff.mpr ⟨mP, mF, rfl, hd, hcells, hF⟩
  refine ⟨cPtr, hs, hs.length + tail.length, hnorm, hlen, by omega, halt, hden,
    loadVal_cell64 (by framecalc using hP0),
    loadVal_cell64 (by rw [← hlen]; framecalc using hP0),
    loadVal_cell64 (by framecalc using hP0), fun i hi => ?_⟩
  have hlt : i < (hs ++ tail).length := by simp; omega
  have hld := loadVal_array64 hlt
    (by framecalc using hP0 : (array64 cPtr (hs ++ tail) ⋆ _) (mP.union mF))
  rw [List.getElem_append_left hi] at hld; exact hld

private theorem region224_split_ext_empty {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 224 ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w27 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
       AcbSlot (p + 56#64) ⋆ AcbSlot (p + 136#64) ⋆ cell64 (p + 216#64) w27 ⋆ R) m := by
  have h1 := sep_mono (P' := region p 56 ⋆ region (p + 56#64) 80 ⋆ region (p + 136#64) 80 ⋆
      region (p + 216#64) 8)
    (fun _ h => by
      rw [show (224 : Nat) = 56 + 168 by decide, region_split (by decide),
          show (168 : Nat) = 80 + 88 by decide, region_split (by decide),
          show (88 : Nat) = 80 + 8 by decide, region_split (by decide),
          show p + 56#64 + 80#64 = p + 136#64 by rw [BitVec.add_assoc]; rfl,
          show p + 136#64 + 80#64 = p + 216#64 by rw [BitVec.add_assoc]; rfl] at h
      framecalc using h) hm
  obtain ⟨m56, mRest1, rfl, hd1, h56, hRest1⟩ := sep_iff.mp
    (by framecalc using h1 : (region p 56 ⋆ _) m)
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 7 p (by decide) h56
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals first | simp at hlen | skip
  simp only [array64] at harr
  have h2 := sep_iff.mpr ⟨m56, mRest1, rfl, hd1, harr, hRest1⟩
  obtain ⟨m8, mRest2, hu2, hd2, h8, hRest2⟩ := sep_iff.mp
    (by framecalc using h2 : (region (p + 216#64) 8 ⋆ _) (m56.union mRest1))
  obtain ⟨w27, hw27⟩ := region8_to_cell64 h8
  have h3 := sep_iff.mpr ⟨m8, mRest2, hu2, hd2, hw27, hRest2⟩
  have h4 := sep_mono (P' := AcbSlot (p + 56#64)) (fun _ hx => region80_to_acbSlot hx)
    (by framecalc using h3 : (region (p + 56#64) 80 ⋆ _) (m56.union mRest1))
  have h5 := sep_mono (P' := AcbSlot (p + 136#64)) (fun _ hx => region80_to_acbSlot hx)
    (by framecalc using h4 : (region (p + 136#64) 80 ⋆ _) (m56.union mRest1))
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w27, by framecalc using h5⟩

private theorem region224_split_ext_qqbar {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 224 ⋆ R) m) :
    ∃ w0 w1 w2 w3 w27 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       QqbarHdrSlot (p + 32#64) ⋆ AcbSlot (p + 136#64) ⋆ cell64 (p + 216#64) w27 ⋆ R) m := by
  have h1 := sep_mono (P' := region p 32 ⋆ region (p + 32#64) 104 ⋆ region (p + 136#64) 80 ⋆
      region (p + 216#64) 8)
    (fun _ h => by
      rw [show (224 : Nat) = 32 + 192 by decide, region_split (by decide),
          show (192 : Nat) = 104 + 88 by decide, region_split (by decide),
          show (88 : Nat) = 80 + 8 by decide, region_split (by decide),
          show p + 32#64 + 104#64 = p + 136#64 by rw [BitVec.add_assoc]; rfl,
          show p + 136#64 + 80#64 = p + 216#64 by rw [BitVec.add_assoc]; rfl] at h
      framecalc using h) hm
  obtain ⟨m32, mRest1, rfl, hd1, h32, hRest1⟩ := sep_iff.mp
    (by framecalc using h1 : (region p 32 ⋆ _) m)
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 4 p (by decide) h32
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩
  all_goals first | simp at hlen | skip
  simp only [array64] at harr
  have h2 := sep_iff.mpr ⟨m32, mRest1, rfl, hd1, harr, hRest1⟩
  obtain ⟨m8, mRest2, hu2, hd2, h8, hRest2⟩ := sep_iff.mp
    (by framecalc using h2 : (region (p + 216#64) 8 ⋆ _) (m32.union mRest1))
  obtain ⟨w27, hw27⟩ := region8_to_cell64 h8
  have h3 := sep_iff.mpr ⟨m8, mRest2, hu2, hd2, hw27, hRest2⟩
  have h4 := sep_mono (P' := AcbSlot (p + 136#64)) (fun _ hx => region80_to_acbSlot hx)
    (by framecalc using h3 : (region (p + 136#64) 80 ⋆ _) (m32.union mRest1))
  have h5 := sep_mono (P' := QqbarHdrSlot (p + 32#64)) (fun _ hx => by
      rw [show (104 : Nat) = 24 + 80 by decide, region_split (by decide)] at hx
      obtain ⟨m24, m80, rfl, hdQ, h24, h80⟩ := sep_iff.mp hx
      obtain ⟨ws, hlen, harr⟩ := region_to_array64C 3 (p + 32#64) (by decide) h24
      rcases ws with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | _⟩⟩⟩
      all_goals first | simp at hlen | skip
      simp only [array64] at harr
      have hhdr : FmpzPolyHdrSlot (p + 32#64) m24 := ⟨q0, q1, q2, by framecalc using harr⟩
      exact sep_iff.mpr ⟨m24, m80, rfl, hdQ, hhdr, region80_to_acbSlot h80⟩)
    (by framecalc using h4 : (region (p + 32#64) 104 ⋆ _) (m32.union mRest1))
  exact ⟨w0, w1, w2, w3, w27, by framecalc using h5⟩

private theorem ext_qqbar_oom_to_region224 {p w0 w1 w2 w3 w27 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
      QqbarSlot (p + 32#64) ⋆ AcbSlot (p + 136#64) ⋆ cell64 (p + 216#64) w27 ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (region p 224 ⋆ MemDom D ⋆ R) m := by
  have h32 : (region p 32 ⋆ (QqbarSlot (p + 32#64) ⋆ AcbSlot (p + 136#64) ⋆
      cell64 (p + 216#64) w27 ⋆ R)) m := by
    have ha : (array64 p [w0, w1, w2, w3] ⋆ (QqbarSlot (p + 32#64) ⋆ AcbSlot (p + 136#64) ⋆
        cell64 (p + 216#64) w27 ⋆ R)) m := by simp only [array64]; framecalc using hm
    exact sep_mono (P' := region p 32) (fun _ hx => array64_to_region (by simp) hx) ha
  have h80 := sep_mono (P' := region (p + 136#64) 80) (fun _ hx => acbSlot_to_region80 hx)
    (by framecalc using h32 : (AcbSlot (p + 136#64) ⋆ _) m)
  have h8 := sep_mono (P' := region (p + 216#64) 8) (fun _ hx => cell64_to_region hx)
    (by framecalc using h80 : (cell64 (p + 216#64) w27 ⋆ _) m)
  obtain ⟨mQ, mRest, rfl, hd, hQ, hRest⟩ := sep_iff.mp
    (by framecalc using h8 : (QqbarSlot (p + 32#64) ⋆ _) m)
  obtain ⟨D, hQD⟩ := qqbarSlot_to_region104_dom hQ
  have htot := sep_iff.mpr ⟨mQ, mRest, rfl, hd, hQD, hRest⟩
  have hm1 := region_merge_step (p := p) (a := 32) (b := 104) (m := mQ.union mRest) (by decide)
    (by framecalc using htot : (region p 32 ⋆ region (p + 32#64) 104 ⋆ _) (mQ.union mRest))
  have hm2 := region_merge_step (p := p) (a := 136) (b := 80) (m := mQ.union mRest) (by decide)
    (by framecalc using hm1 : (region p 136 ⋆ region (p + 136#64) 80 ⋆ _) (mQ.union mRest))
  have hm3 := region_merge_step (p := p) (a := 216) (b := 8) (m := mQ.union mRest) (by decide)
    (by framecalc using hm2 : (region p 216 ⋆ region (p + 216#64) 8 ⋆ _) (mQ.union mRest))
  exact ⟨D, by framecalc using hm3⟩

private theorem caCtxFullAt_load_ext_kind {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < cs.exts.length) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * i)) =
      some (caExtTag (cs.exts[i]'hi).kind) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hi
    (by framecalc using hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨mE, mRest, rfl, hd, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
  cases harg : (cs.exts[i]'hi).argIdx <;> rw [harg] at hE <;>
    exact loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (by framecalc using hE))

private theorem caCtxFullAt_load_ext_argIdx {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < cs.exts.length) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * i) + 16#64) =
      some (match (cs.exts[i]'hi).argIdx with
        | some a => BitVec.ofNat 64 a | none => 0xFFFFFFFFFFFFFFFF#64) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hi
    (by framecalc using hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨mE, mRest, rfl, hd, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
  cases harg : (cs.exts[i]'hi).argIdx <;> rw [harg] at hE <;>
    exact loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (by framecalc using hE))

private theorem caCtxFullAt_ext_qqbar_reads {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat} {P : FmpzPoly} {z : CComplex}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < cs.exts.length)
    (hk : (cs.exts[i]'hi).kind = .qqbar P z) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    FmpzPolyReads st m (L.extsPtr + BitVec.ofNat 64 (224 * i) + 32#64) P ∧
    AcbReads st m (L.extsPtr + BitVec.ofNat 64 (224 * i) + 56#64) (cs.exts[i]'hi).qEnc := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hi
    (by framecalc using hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨mE, mRest, rfl, hd, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
  rw [hk] at hE; dsimp only at hE
  have hPR : FmpzPolyReads st mE (L.extsPtr + BitVec.ofNat 64 (224 * i) + 32#64) P :=
    fmpzPolyAt_to_reads (by framecalc using hE : (FmpzPolyAt st _ P ⋆ _) mE)
  obtain ⟨mA, _, huA, hdA, hA, _⟩ := sep_iff.mp
    (by framecalc using hE : (AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * i) + 56#64)
      (cs.exts[i]'hi).qEnc ⋆ _) mE)
  exact ⟨by obtain ⟨c, hs0, al, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hPR
            exact ⟨c, hs0, al, a1, a2, a3, a4, a5, loadVal_of_memSub (memSub_union_left hd) a6,
              loadVal_of_memSub (memSub_union_left hd) a7,
              loadVal_of_memSub (memSub_union_left hd) a8,
              fun k hk' => loadVal_of_memSub (memSub_union_left hd) (a9 k hk')⟩,
    ⟨mA, memSub_trans (by rw [← huA]; exact memSub_union_left hdA) (memSub_union_left hd), hA⟩⟩

private theorem caCtxFullAt_split_pool_with_exts {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      (∀ mF, F st mF → ∀ (i : Nat) (hi : i < cs.exts.length) (P : FmpzPoly) (z : CComplex),
        (cs.exts[i]'hi).kind = .qqbar P z →
        FmpzPolyReads st mF (L.extsPtr + BitVec.ofNat 64 (224 * i) + 32#64) P) ∧
      ∀ st' R' m', (BiPool.At L.poolPtr st' ⋆ F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar cs ⋆ R') m' := by
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨mQ, mT, rfl, hdQT, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
        st ar ⋆ _) m)
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆ CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆ CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, fun s1 s2 m0 hExt hF => ?_, fun mF hF i hi P z hk => ?_, fun st' R' m' hm' => ?_⟩
  · have h0 := sep_iff.mpr ⟨mQ, mT, rfl, hdQT, hQm, hT⟩
    dsimp only [F]; framecalc using h0
  · dsimp only [F] at hF ⊢
    have hE := sep_mono (P' := CaExtArrayAt s2 L.extsPtr cs.exts)
      (fun _ h => CaExtArrayAt.mono hExt h) (by framecalc using hF : (CaExtArrayAt s1 _ _ ⋆ _) m0)
    have hFl := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hE : (CaFieldArrayAt s1 _ _ ⋆ _) m0)
    have hAr := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using hFl : (CaArgArrayAt s1 _ _ _ ⋆ _) m0)
    framecalc using hAr
  · dsimp only [F] at hF
    obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hi
      (by framecalc using hF : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) mF)
    obtain ⟨mE, _, rfl, hd, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
    rw [hk] at hE; dsimp only at hE
    have hPR := fmpzPolyAt_to_reads (by framecalc using hE : (FmpzPolyAt st _ P ⋆ _) mE)
    obtain ⟨c, hs0, al, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hPR
    exact ⟨c, hs0, al, a1, a2, a3, a4, a5, loadVal_of_memSub (memSub_union_left hd) a6,
      loadVal_of_memSub (memSub_union_left hd) a7, loadVal_of_memSub (memSub_union_left hd) a8,
      fun k hk' => loadVal_of_memSub (memSub_union_left hd) (a9 k hk')⟩
  · dsimp only [F] at hm'
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      h1 h2 h3 (by framecalc using hm' : (cell64 L.qctxPtr L.polyPtr ⋆
        cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
        cell64 (L.arbPtr + 8#64) L.scrPtr ⋆ cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st' ⋆ FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxFullAt_pack hwf (by framecalc using hq')

private theorem caCtxFullAt_split_arb_with_exts {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      (∀ mF, F st mF → ∀ (i : Nat) (hi : i < cs.exts.length) (P : FmpzPoly) (z : CComplex),
        (cs.exts[i]'hi).kind = .qqbar P z →
        AcbReads st mF (L.extsPtr + BitVec.ofNat 64 (224 * i) + 56#64) (cs.exts[i]'hi).qEnc) ∧
      ∀ st' R' m', (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar cs ⋆ R') m' := by
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨mQ, mT, rfl, hdQT, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
        st ar ⋆ _) m)
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    FlintArenaAt L.arenaPtr ar ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆ CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆ CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, fun s1 s2 m0 hExt hF => ?_, fun mF hF i hi P z hk => ?_, fun st' R' m' hm' => ?_⟩
  · have h0 := sep_iff.mpr ⟨mQ, mT, rfl, hdQT, hQm, hT⟩
    have ha : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆ (F st ⋆ R))
        (mQ.union mT) := by
      have hraw : ((cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
          cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ BiPool.At L.poolPtr st ⋆
          region L.scrPtr L.scrCap) ⋆ (F st ⋆ R)) (mQ.union mT) := by
        dsimp only [F]; framecalc using h0
      exact sep_mono (P' := CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st)
        (fun _ h => ⟨h1, h2, h3, h⟩) hraw
    framecalc using ha
  · dsimp only [F] at hF ⊢
    have hE := sep_mono (P' := CaExtArrayAt s2 L.extsPtr cs.exts)
      (fun _ h => CaExtArrayAt.mono hExt h) (by framecalc using hF : (CaExtArrayAt s1 _ _ ⋆ _) m0)
    have hFl := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hE : (CaFieldArrayAt s1 _ _ ⋆ _) m0)
    have hAr := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using hFl : (CaArgArrayAt s1 _ _ _ ⋆ _) m0)
    framecalc using hAr
  · dsimp only [F] at hF
    obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hi
      (by framecalc using hF : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) mF)
    obtain ⟨mE, _, rfl, hd, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
    rw [hk] at hE; dsimp only at hE
    obtain ⟨mA, _, huA, hdA, hA, _⟩ := sep_iff.mp
      (by framecalc using hE : (AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * i) + 56#64)
        (cs.exts[i]'hi).qEnc ⋆ _) mE)
    exact ⟨mA, memSub_trans (by rw [← huA]; exact memSub_union_left hdA) (memSub_union_left hd), hA⟩
  · obtain ⟨mA, mRest, rfl, hd, ⟨_, _, _, hA⟩, hRest⟩ := sep_iff.mp
      (by framecalc using hm' : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ _) m')
    have h0 := sep_iff.mpr ⟨mA, mRest, rfl, hd, hA, hRest⟩
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      h1 h2 h3 (by framecalc using h0 : (cell64 L.qctxPtr L.polyPtr ⋆
        cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
        cell64 (L.arbPtr + 8#64) L.scrPtr ⋆ cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st' ⋆ FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆ _)
        (mA.union mRest))
    exact caCtxFullAt_pack hwf (by framecalc using hq')

private theorem ca_store7_ext {p w0 w1 w2 w3 w4 w5 w6 v0 v1 v2 v3 v4 v5 v6 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
      cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆ F) m) :
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2
    let m4 := storeMem m3 i64 (p + 24#64) v3
    let m5 := storeMem m4 i64 (p + 32#64) v4
    let m6 := storeMem m5 i64 (p + 40#64) v5
    let m7 := storeMem m6 i64 (p + 48#64) v6
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
     cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5 ⋆ cell64 (p + 48#64) v6 ⋆ F) m7 := by
  dsimp only
  obtain ⟨ok0, s0⟩ := store_cell64 v0 (by framecalc using hm : (cell64 p w0 ⋆ _) m)
  obtain ⟨ok1, s1⟩ := store_cell64 v1 (by framecalc using s0 : (cell64 (p + 8#64) w1 ⋆ _)
    (storeMem m i64 p v0))
  obtain ⟨ok2, s2⟩ := store_cell64 v2 (by framecalc using s1 : (cell64 (p + 16#64) w2 ⋆ _)
    (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1))
  obtain ⟨ok3, s3⟩ := store_cell64 v3 (by framecalc using s2 : (cell64 (p + 24#64) w3 ⋆ _)
    (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) i64 (p + 16#64) v2))
  obtain ⟨ok4, s4⟩ := store_cell64 v4 (by framecalc using s3 : (cell64 (p + 32#64) w4 ⋆ _)
    (storeMem (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) i64 (p + 16#64) v2)
      i64 (p + 24#64) v3))
  obtain ⟨ok5, s5⟩ := store_cell64 v5 (by framecalc using s4 : (cell64 (p + 40#64) w5 ⋆ _)
    (storeMem (storeMem (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1)
      i64 (p + 16#64) v2) i64 (p + 24#64) v3) i64 (p + 32#64) v4))
  obtain ⟨ok6, s6⟩ := store_cell64 v6 (by framecalc using s5 : (cell64 (p + 48#64) w6 ⋆ _)
    (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1)
      i64 (p + 16#64) v2) i64 (p + 24#64) v3) i64 (p + 32#64) v4) i64 (p + 40#64) v5))
  exact ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, by framecalc using s6⟩

public section

/-! ## 8. `ca_ctx_ext_find_or_add_const_wp` -/

theorem ca_ctx_ext_find_or_add_const_wp (Γ : Env)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndetSpec) :
    ∀ xs m Q X, caCtxExtFindOrAddConstFullSpec xs m Q X →
      Func.wp Γ ca_ctx_ext_find_or_add_const.body xs m Q X := by
  rintro ⟨ctx, idxOut, kind, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, wOld, R, hst, har, hkind, hm, hQ⟩
  have hwf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  let kRef : CaExtKind := if kind = 1#64 then .constPi else .constLog2
  have hkTag : caExtTag kRef = kind := by
    rcases hkind with rfl | rfl <;> rfl
  have helenLt : cs.exts.length < 2 ^ 64 := by
    have := hwf.2.1; have := hwf.1.2.2.2.2.1; omega
  have hecapLt : L.extCap < 2 ^ 64 := by have := hwf.1.2.2.2.2.1; omega
  have helenNat : (BitVec.ofNat 64 cs.exts.length).toNat = cs.exts.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt helenLt]
  have hecapNat : (BitVec.ofNat 64 L.extCap).toNat = L.extCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hecapLt]
  dsimp only [Func.wp, ca_ctx_ext_find_or_add_const, ca_ctx_ext_find_or_add_const_body]
  fwhile_vars (μ := fun i => cs.exts.length - i.toNat)
    (inv := fun i ml => ml = m ∧ i.toNat ≤ cs.exts.length)
  · rintro ⟨hml, hile⟩; subst ml
    wp_unfold; refine ⟨BitVec.ofNat 64 cs.exts.length,
      caCtxFullAt_load_extLen (m := m) (by framecalc using hm), ?_⟩
    fbranch hilt hige
    · rw [helenNat] at hilt
      have hldExts := caCtxFullAt_load_exts (m := m) (by framecalc using hm)
      have hldK : loadVal m i64 (L.extsPtr + i * 224#64) =
          some (caExtTag (cs.exts[i.toNat]'hilt).kind) := by
        have h0 := caCtxFullAt_load_ext_kind (m := m) hilt (by framecalc using hm)
        rw [← bv64_mul_nat_ofNat 224 i.toNat, bv64_ofNat_toNat_eq] at h0; exact h0
      refine ⟨L.extsPtr, hldExts, caExtTag (cs.exts[i.toNat]'hilt).kind, hldK, ?_⟩
      fbranch heq hne
      · have hkEq : (cs.exts[i.toNat]'hilt).kind = kRef := by
          have hwe := hwf.2.2.2.2.2.1 i.toNat hilt
          rcases hkind with rfl | rfl <;>
            (cases h : (cs.exts[i.toNat]'hilt).kind with
             | constPi => simp [h, caExtTag, kRef] at heq ⊢
             | constLog2 => simp [h, caExtTag, kRef] at heq ⊢
             | qqbar _ _ | expOf _ | logOf _ | sqrtOf _ => simp [h, caExtTag] at heq
             | atanOf _ | atanhOf _ => simp [CaExtEntry.WfAt, h] at hwe)
        obtain ⟨hok, hstOut⟩ := store_cell64 i (by framecalc using hm : (cell64 idxOut wOld ⋆ _) m)
        refine ⟨hok, ?_⟩
        rw [← bv64_ofNat_toNat_eq i] at hstOut
        exact (hQ 1#64 cs i.toNat _ (Or.inr rfl) (CaStep.refl cs hst har)).1 rfl
          ⟨cs.exts[i.toNat]'hilt, List.getElem?_eq_getElem hilt, hkEq⟩
          (by framecalc using hstOut)
      · have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact hBack (i + 1#64) m (by omega) ⟨rfl, by omega⟩
    · rw [helenNat] at hige
      have hldLen := caCtxFullAt_load_extLen (m := m) (by framecalc using hm)
      have hldCap := caCtxFullAt_load_extCap (m := m) (by framecalc using hm)
      refine ⟨BitVec.ofNat 64 cs.exts.length, hldLen, BitVec.ofNat 64 L.extCap, hldCap, ?_⟩
      fbranch hfull hroom
      · exact (hQ 0#64 cs 0 m (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl hm
      · rw [helenNat, hecapNat] at hroom
        have hltCap : cs.exts.length < L.extCap := by omega
        obtain ⟨_, hu⟩ := caCtxFullAt_unpack (by framecalc using hm :
          (CaCtxFullAt L ctx st ar cs ⋆ (cell64 idxOut wOld ⋆ R)) m)
        have hSpTail := region_ext_tail_split hltCap hwf.1.2.2.2.2.1
          (by framecalc using hu : (region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
            (224 * (L.extCap - cs.exts.length)) ⋆ _) m)
        obtain ⟨w0, w1, w2, w3, w4, w5, w6, w27, hCells⟩ := region224_split_ext_empty
          (by framecalc using hSpTail :
            (region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length)) 224 ⋆ _) m)
        let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length)
        have hldLen2 : loadVal m i64 (ctx + 32#64) = some (BitVec.ofNat 64 cs.exts.length) :=
          loadVal_cell64 (by framecalc using hCells)
        have hldExts2 : loadVal m i64 (ctx + 24#64) = some L.extsPtr :=
          loadVal_cell64 (by framecalc using hCells)
        have hePtrEq : L.extsPtr + BitVec.ofNat 64 cs.exts.length * 224 = ePtr := by
          dsimp only [ePtr]; exact congrArg (L.extsPtr + ·) (bv64_mul_nat_ofNat 224 cs.exts.length)
        let hval := kind * 0x9E3779B97F4A7C15#64
        obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, s6⟩ := ca_store7_ext
          (v0 := kind) (v1 := 0#64) (v2 := 0xFFFFFFFFFFFFFFFF#64) (v3 := hval)
          (v4 := 0#64) (v5 := 0#64) (v6 := 0#64) (by framecalc using hCells :
            (cell64 ePtr w0 ⋆ cell64 (ePtr + 8#64) w1 ⋆ cell64 (ePtr + 16#64) w2 ⋆
              cell64 (ePtr + 24#64) w3 ⋆ cell64 (ePtr + 32#64) w4 ⋆ cell64 (ePtr + 40#64) w5 ⋆
              cell64 (ePtr + 48#64) w6 ⋆ _) m)
        refine ⟨BitVec.ofNat 64 cs.exts.length, hldLen2, L.extsPtr, hldExts2, ?_⟩
        rw [hePtrEq]; refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ?_⟩
        refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
        refine ⟨st, _, hst, by framecalc using s6, fun m1 hm1 => ?_⟩
        dsimp only; wp_unfold
        refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
        refine ⟨st, _, hst, by framecalc using hm1, fun m2 hm2 => ?_⟩
        dsimp only
        obtain ⟨ok27, s27⟩ := store_cell64 0#64
          (by framecalc using hm2 : (cell64 (ePtr + 216#64) w27 ⋆ _) m2)
        obtain ⟨okL, sL⟩ := store_cell64 (BitVec.ofNat 64 cs.exts.length + 1#64)
          (by framecalc using s27 : (cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆ _)
            (storeMem m2 i64 (ePtr + 216#64) 0#64))
        obtain ⟨okO, sO⟩ := store_cell64 (BitVec.ofNat 64 cs.exts.length)
          (by framecalc using sL : (cell64 idxOut wOld ⋆ _)
            (storeMem (storeMem m2 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
              (BitVec.ofNat 64 cs.exts.length + 1#64)))
        wp_unfold; refine ⟨ok27, okL, okO, ?_⟩
        let eNew : CaExtEntry := ⟨kRef, none, (.indet, .indet), (.indet, .indet), 0⟩
        let cs' : CaCtxState := { cs with exts := cs.exts ++ [eNew] }
        have hNewWfAt : eNew.WfAt cs' cs.exts.length := by
          refine ⟨by rcases hkind with rfl | rfl <;> trivial, ⟨trivial, trivial⟩, ?_⟩
          rcases hkind with rfl | rfl <;> rfl
        have hwf' : cs'.Wf L := caCtxState_wf_append_ext hwf hltCap hNewWfAt
        have hStep' : CaStep st st ar ar cs cs' :=
          ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar,
           caCtxState_extends_append_ext cs eNew,
           fun hc e he => by
             simp only [cs', List.mem_append, List.mem_singleton] at he
             rcases he with he | rfl
             · exact hc e he
             · rcases hkind with rfl | rfl <;> trivial,
           fun hl e he a hke => by
             simp only [cs', List.mem_append, List.mem_singleton] at he
             rcases he with he | rfl
             · exact hl e he a hke
             · rcases hkind with rfl | rfl <;> cases hke⟩
        have hExtOne : (CaExtFullAt st ePtr eNew ⋆
            (region (L.extsPtr + BitVec.ofNat 64 (224 * (cs.exts.length + 1)))
               (224 * (L.extCap - (cs.exts.length + 1))) ⋆
             cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 (ctx + 16#64) L.qctxPtr ⋆
             cell64 (ctx + 24#64) L.extsPtr ⋆
             cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length + 1#64) ⋆
             cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctx + 48#64) L.fieldsPtr ⋆
             cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
             cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctx + 72#64) L.argsPtr ⋆
             cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
             cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctx + 96#64) cs.precLim ⋆
             cell64 (ctx + 104#64) cs.vietaLim ⋆ cell64 (ctx + 112#64) cs.trigForm ⋆
             CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
               st ar ⋆
             CaExtArrayAt st L.extsPtr cs.exts ⋆ CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
             region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
               (96 * (L.fieldCap - cs.fields.length)) ⋆
               CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
             region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
               (144 * (L.argCap - cs.args.length)) ⋆
             cell64 idxOut (BitVec.ofNat 64 cs.exts.length) ⋆ R))
            (storeMem (storeMem (storeMem m2 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
              (BitVec.ofNat 64 cs.exts.length + 1#64)) i64 idxOut
              (BitVec.ofNat 64 cs.exts.length)) := by
          have hEmp := sep_mono (P' := FmpzPolyEmptySlot (ePtr + 32#64))
            (fun _ hx => ⟨0#64, by rw [show ePtr + 32#64 + 8#64 = ePtr + 40#64 by
              rw [BitVec.add_assoc]; rfl, show ePtr + 32#64 + 16#64 = ePtr + 48#64 by
              rw [BitVec.add_assoc]; rfl]; exact hx⟩)
            (by framecalc using sO : ((cell64 (ePtr + 32#64) 0#64 ⋆
              cell64 (ePtr + 40#64) 0#64 ⋆ cell64 (ePtr + 48#64) 0#64) ⋆ _)
              (storeMem (storeMem (storeMem m2 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
                (BitVec.ofNat 64 cs.exts.length + 1#64)) i64 idxOut
                (BitVec.ofNat 64 cs.exts.length)))
          have hE := sep_mono (P' := CaExtFullAt st ePtr eNew)
            (fun _ hx => ⟨hval, 0#64, by
              dsimp only [eNew]; rw [hkTag]
              rcases hkind with rfl | rfl
              · dsimp only [kRef]; simp only [↓reduceIte]; framecalc using hx
              · dsimp only [kRef]; simp only [show ¬(2#64 = 1#64) by decide, ↓reduceIte]
                framecalc using hx⟩)
            (by framecalc using hEmp : ((cell64 ePtr kind ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
              cell64 (ePtr + 16#64) 0xFFFFFFFFFFFFFFFF#64 ⋆ cell64 (ePtr + 24#64) hval ⋆
              FmpzPolyEmptySlot (ePtr + 32#64) ⋆ AcbAt st (ePtr + 56#64) (.indet, .indet) ⋆
              AcbAt st (ePtr + 136#64) (.indet, .indet) ⋆ cell64 (ePtr + 216#64) 0#64) ⋆ _)
              (storeMem (storeMem (storeMem m2 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
                (BitVec.ofNat 64 cs.exts.length + 1#64)) i64 idxOut
                (BitVec.ofNat 64 cs.exts.length)))
          framecalc using hE
        have hArrNew := sep_mono (P' := CaExtArrayAt st L.extsPtr cs'.exts)
          (fun m0 hx => caExtArrayAt_append.mpr (by
            have h1 : (CaExtArrayAt st L.extsPtr cs.exts ⋆ CaExtArrayAt st ePtr [eNew]) m0 := by
              simp only [CaExtArrayAt]; framecalc using hx
            exact h1))
          (by framecalc using hExtOne : ((CaExtArrayAt st L.extsPtr cs.exts ⋆
            CaExtFullAt st ePtr eNew) ⋆ _)
            (storeMem (storeMem (storeMem m2 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
              (BitVec.ofNat 64 cs.exts.length + 1#64)) i64 idxOut (BitVec.ofNat 64 cs.exts.length)))
        have hlenEq : BitVec.ofNat 64 cs.exts.length + 1#64 = BitVec.ofNat 64 cs'.exts.length := by
          dsimp only [cs']; simp only [List.length_append, List.length_singleton]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (1#64 : BitVec 64).toNat = 1 from rfl]
          rw [Nat.mod_eq_of_lt helenLt, Nat.mod_eq_of_lt (by omega)]
        rw [hlenEq] at hArrNew
        have hCtx' := caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := st) (ar := ar) (cs := cs')
          (R := cell64 idxOut (BitVec.ofNat 64 cs.exts.length) ⋆ R)
          (m := storeMem (storeMem (storeMem m2 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
            (BitVec.ofNat 64 cs.exts.length + 1#64)) i64 idxOut (BitVec.ofNat 64 cs.exts.length))
          hwf' (by
            dsimp only [cs'] at hArrNew ⊢
            simp only [List.length_append, List.length_singleton] at hArrNew ⊢
            framecalc using hArrNew)
        exact (hQ 1#64 cs' cs.exts.length _ (Or.inr rfl) hStep').1 rfl
          ⟨eNew, by simp [cs'], rfl⟩ (by framecalc using hCtx')
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩

/-! ## 9. `ca_ctx_ext_find_or_add_qqbar_wp` (Fn 9) -/

private theorem qqbarQSepAt_unpack_reads {st : PoolState} {qPtr : BitVec 64} {P : FmpzPoly}
    {z : CComplex} {m : Mem 64} (h : QqbarQSepAt st qPtr P z m) :
    ∃ enc : AcbVal, 2 ≤ P.length ∧ evalZPolyC P z = (0, 0) ∧ CaQqbarQSep P z enc ∧
      zPolyIsNormal P ∧ FmpzPolyReads st m qPtr P ∧ AcbReads st m (qPtr + 24#64) enc ∧
      loadVal m i64 (qPtr + 8#64) = some (BitVec.ofNat 64 P.length) := by
  obtain ⟨enc, hlen2, hev, hsep, hPA⟩ := h
  obtain ⟨mP, mA, rfl, hd, hP, hA⟩ := sep_iff.mp hPA
  have hPR0 := fmpzPolyAt_to_reads (F := emp) (m := mP) (by framecalc using hP)
  have hNorm : zPolyIsNormal P := hP.1
  obtain ⟨c, hs0, al, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hPR0
  have hldLen : loadVal (mP.union mA) i64 (qPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_of_memSub (memSub_union_left hd) a7
  have hPR : FmpzPolyReads st (mP.union mA) qPtr P :=
    ⟨c, hs0, al, a1, a2, a3, a4, a5, loadVal_of_memSub (memSub_union_left hd) a6,
      loadVal_of_memSub (memSub_union_left hd) a7, loadVal_of_memSub (memSub_union_left hd) a8,
      fun k hk => loadVal_of_memSub (memSub_union_left hd) (a9 k hk)⟩
  exact ⟨enc, hlen2, hev, hsep, hNorm, hPR, ⟨mA, memSub_union_right, hA⟩, hldLen⟩

private theorem acbSlot_ne_qqbar_enc {st : PoolState} {p q : BitVec 64} {P : FmpzPoly}
    {z : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ QqbarQSepAt st q P z ⋆ R) m) : p ≠ q + 24#64 := by
  intro heq; subst heq
  obtain ⟨mA, mB, _, hd, hA, hB⟩ := sep_iff.mp
    (by framecalc using hm : (AcbSlot (q + 24#64) ⋆ (QqbarQSepAt st q P z ⋆ R)) m)
  obtain ⟨mQ, _, huQ, hdQ, ⟨_, _, _, _, hPA⟩, _⟩ := sep_iff.mp hB
  obtain ⟨_, mAcb, huPA, _, _, hAcb⟩ := sep_iff.mp hPA
  obtain ⟨mArb, _, hSubEq, _, ⟨_, _, _, hAM⟩, _⟩ := sep_iff.mp hAcb
  obtain ⟨mArf, _, hArbEq, _, ⟨mant, _, _, _, hC⟩, _⟩ := sep_iff.mp hAM
  obtain ⟨mCell, _, hArfEq, _, hCell, _⟩ := sep_iff.mp
    (by framecalc using hC : (cell64 (q + 24#64) mant ⋆ _) mArf)
  obtain ⟨mAS1, _, hAEq, _, hAS1, _⟩ := sep_iff.mp hA
  obtain ⟨mASf, _, hAS1Eq, _, ⟨w, _, _, hSC⟩, _⟩ := sep_iff.mp hAS1
  obtain ⟨mSCell, _, hASfEq, _, hSCell, _⟩ := sep_iff.mp
    (by framecalc using hSC : (cell64 (q + 24#64) w ⋆ _) mASf)
  have hp1 : q + 24#64 ∈ mSCell := by
    rw [← hSCell, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : q + 24#64 ∈ mCell := by
    rw [← hCell, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hmemA : q + 24#64 ∈ mA := by
    rw [← hAEq, ← hAS1Eq, ← hASfEq]; simp only [union_eq, mem_union_iff]
    exact Or.inl (Or.inl (Or.inl hp1))
  have hmemB : q + 24#64 ∈ mB := by
    rw [← huQ, union_eq, mem_union_iff]; left
    rw [← huPA, union_eq, mem_union_iff]; right
    rw [← hSubEq, ← hArbEq, ← hArfEq]; simp only [union_eq, mem_union_iff]
    exact Or.inl (Or.inl (Or.inl hp2))
  exact (eq_empty_iff_forall_not_mem.mp hd (q + 24#64))
    (by rw [inter_eq, mem_inter_iff]; exact ⟨hmemA, hmemB⟩)

private theorem ca_store4_ext {p w0 w1 w2 w3 v0 v1 v2 v3 : BitVec 64} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ F) m) :
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2
    let m4 := storeMem m3 i64 (p + 24#64) v3
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) w3 ⋆ F) m3 ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ F) m4 := by
  obtain ⟨ok0, s0⟩ := store_cell64 v0 (by framecalc using hm : (cell64 p w0 ⋆ _) m)
  obtain ⟨ok1, s1⟩ := store_cell64 v1
    (by framecalc using s0 : (cell64 (p + 8#64) w1 ⋆ _) (storeMem m i64 p v0))
  obtain ⟨ok2, s2⟩ := store_cell64 v2
    (by framecalc using s1 : (cell64 (p + 16#64) w2 ⋆ _)
      (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1))
  obtain ⟨ok3, s3⟩ := store_cell64 v3
    (by framecalc using s2 : (cell64 (p + 24#64) w3 ⋆ _)
      (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) i64 (p + 16#64) v2))
  exact ⟨ok0, ok1, ok2, ok3, by framecalc using s2, by framecalc using s3⟩

theorem ca_ctx_ext_find_or_add_qqbar_wp (Γ : Env)
    (hZpEq : Γ.Has "fmpz_poly_equal" fmpzPolyEqualReadsSpec)
    (hAcbOv : Γ.Has "acb_overlaps" acbOverlapsReadsSpec)
    (hCopyQ : Γ.Has "ca_ext_copy_qqbar" caExtCopyQqbarFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetReadsSpec) :
    ∀ xs m Q X, caCtxExtFindOrAddQqbarFullSpec xs m Q X →
      Func.wp Γ ca_ctx_ext_find_or_add_qqbar.body xs m Q X := by
  rintro ⟨ctx, idxOut, qPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, wOld, P, z, R, hst, har, hm, hQ⟩
  have hwf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have helenLt : cs.exts.length < 2 ^ 64 := by
    have := hwf.2.1; have := hwf.1.2.2.2.2.1; omega
  have hecapLt : L.extCap < 2 ^ 64 := by have := hwf.1.2.2.2.2.1; omega
  have helenNat : (BitVec.ofNat 64 cs.exts.length).toNat = cs.exts.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt helenLt]
  have hecapNat : (BitVec.ofNat 64 L.extCap).toNat = L.extCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hecapLt]
  obtain ⟨mQ0, mRest0, huQ0, hdQ0, ⟨enc, hlen2, hevP, hsepP, hPA0⟩, hRest0⟩ := sep_iff.mp
    (by framecalc using hm : (QqbarQSepAt st qPtr P z ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ cell64 idxOut wOld ⋆ R)) m)
  have hNormP : zPolyIsNormal P := by
    obtain ⟨_, _, _, _, hP0, _⟩ := sep_iff.mp hPA0; exact hP0.1
  have hm0 : (CaCtxFullAt L ctx st ar cs ⋆ cell64 idxOut wOld ⋆ FmpzPolyAt st qPtr P ⋆
      AcbAt st (qPtr + 24#64) enc ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mQ0, mRest0, huQ0, hdQ0, hPA0, hRest0⟩; framecalc using h0
  have hPackQ : ∀ {st' : PoolState} {P0 : Mem 64 → Prop} {m' : Mem 64},
      (FmpzPolyAt st' qPtr P ⋆ AcbAt st' (qPtr + 24#64) enc ⋆ P0) m' →
      (QqbarQSepAt st' qPtr P z ⋆ P0) m' := by
    intro st' P0 m' hm'
    exact sep_mono (P' := QqbarQSepAt st' qPtr P z)
      (fun _ hPA => ⟨enc, hlen2, hevP, hsepP, hPA⟩)
      (by framecalc using hm' : ((FmpzPolyAt st' qPtr P ⋆ AcbAt st' (qPtr + 24#64) enc) ⋆ P0) m')
  dsimp only [Func.wp, ca_ctx_ext_find_or_add_qqbar, ca_ctx_ext_find_or_add_qqbar_body]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm0), ?_⟩
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm0), ?_⟩
  fwhile_vars (μ := fun i => cs.exts.length - i.toNat)
    (inv := fun i ml => ∃ stI : PoolState, stI.Wf ∧ st.Extends stI ∧ i.toNat ≤ cs.exts.length ∧
      (CaCtxFullAt L ctx stI ar cs ⋆ cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
        AcbAt stI (qPtr + 24#64) enc ⋆ R) ml)
  · rintro ⟨stI, hstI, hEStI, hile, hml⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]
    refine ⟨BitVec.ofNat 64 cs.exts.length, caCtxFullAt_load_extLen (by framecalc using hml), ?_⟩
    fbranch hilt hige
    · rw [helenNat] at hilt
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hldK : loadVal ml i64 (L.extsPtr + i * 224#64) =
          some (caExtTag (cs.exts[i.toNat]'hilt).kind) := by
        have h0 := caCtxFullAt_load_ext_kind (m := ml) hilt (by framecalc using hml)
        rw [← bv64_mul_nat_ofNat 224 i.toNat, bv64_ofNat_toNat_eq] at h0; exact h0
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      rw [wp_load]; dsimp only [Arg.val]
      refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hml), ?_⟩
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      refine wp_join0
        (fun m' => ∃ stJ : PoolState, stJ.Wf ∧ stI.Extends stJ ∧
          (CaCtxFullAt L ctx stJ ar cs ⋆ cell64 idxOut wOld ⋆ FmpzPolyAt stJ qPtr P ⋆
            AcbAt stJ (qPtr + 24#64) enc ⋆ R) m')
        (fun _ m' ⟨stJ, hstJ, hEIJ, hm'⟩ => by
          wp_unfold; exact hBack (i + 1#64) m' (by rw [hi1]; omega)
            ⟨stJ, hstJ, PoolState.Extends.trans hEStI hEIJ, by rw [hi1]; omega, hm'⟩)
        (fun J hJ => ?_)
      wp_unfold
      refine ⟨caExtTag (cs.exts[i.toNat]'hilt).kind, hldK, ?_⟩
      fbranch hIsQq hNotQq
      · cases hk : (cs.exts[i.toNat]'hilt).kind with
        | constPi | constLog2 | expOf _ | logOf _ | sqrtOf _ | atanOf _ | atanhOf _ =>
          rw [hk] at hIsQq; simp [caExtTag] at hIsQq
        | qqbar Pe ze =>
          obtain ⟨FP, hSpP, _, hExtRd, _⟩ := caCtxFullAt_split_pool_with_exts (m := ml)
            (R := cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
              AcbAt stI (qPtr + 24#64) enc ⋆ R) (by framecalc using hml)
          have hPreEq : (BiPool.At L.poolPtr stI ⋆
              (fun mR => FmpzPolyReads stI mR (L.extsPtr + i * 224#64 + 32#64) Pe ∧
                FmpzPolyReads stI mR qPtr P ∧
                (FP stI ⋆ cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
                 AcbAt stI (qPtr + 24#64) enc ⋆ R) mR)) ml := by
            obtain ⟨mP, mR, hu, hd, hP, hR⟩ := sep_iff.mp
              (by framecalc using hSpP : (BiPool.At L.poolPtr stI ⋆
                (FP stI ⋆ cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
                 AcbAt stI (qPtr + 24#64) enc ⋆ R)) ml)
            obtain ⟨mF, _, huF, hdF, hF, _⟩ := sep_iff.mp (by framecalc using hR : (FP stI ⋆ _) mR)
            have hRdE0 := hExtRd mF hF i.toNat hilt Pe ze hk
            rw [← bv64_mul_nat_ofNat 224 i.toNat, bv64_ofNat_toNat_eq] at hRdE0
            have hRdE : FmpzPolyReads stI mR (L.extsPtr + i * 224#64 + 32#64) Pe := by
              obtain ⟨c, a0, al, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hRdE0
              have hs : memSub mF mR := by rw [← huF]; exact memSub_union_left hdF
              exact ⟨c, a0, al, a1, a2, a3, a4, a5, loadVal_of_memSub hs a6,
                loadVal_of_memSub hs a7, loadVal_of_memSub hs a8,
                fun k hk' => loadVal_of_memSub hs (a9 k hk')⟩
            have hRdQ := fmpzPolyAt_to_reads
              (by framecalc using hR : (FmpzPolyAt stI qPtr P ⋆ _) mR)
            exact sep_iff.mpr ⟨mP, mR, hu, hd, hP, ⟨hRdE, hRdQ, hR⟩⟩
          refine wp_call_spec hZpEq ?_; dsimp only [vals, Arg.val]
          refine ⟨stI, Pe, P, FP stI ⋆ cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
            AcbAt stI (qPtr + 24#64) enc ⋆ R, hstI, hPreEq, ?_⟩
          fbranch hPEq hPNe
          · have hPeEq : Pe = P := by
              by_cases h : Pe = P
              · exact h
              · simp [h] at hPEq
            subst Pe
            obtain ⟨FA, hSpA, hMonoA, hExtAcb, hReA⟩ := caCtxFullAt_split_arb_with_exts (m := ml)
              (R := cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
                AcbAt stI (qPtr + 24#64) enc ⋆ R) (by framecalc using hml)
            have hPreOv : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stI ⋆
                (fun mR => AcbReads stI mR (L.extsPtr + i * 224#64 + 56#64)
                    (cs.exts[i.toNat]'hilt).qEnc ∧
                  AcbReads stI mR (qPtr + 24#64) enc ∧
                  (FA stI ⋆ cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
                   AcbAt stI (qPtr + 24#64) enc ⋆ R) mR)) ml := by
              obtain ⟨mA, mR, hu, hd, hA, hR⟩ := sep_iff.mp
                (by framecalc using hSpA : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stI ⋆
                  (FA stI ⋆ cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
                   AcbAt stI (qPtr + 24#64) enc ⋆ R)) ml)
              obtain ⟨mF, _, huF, hdF, hF, _⟩ := sep_iff.mp
                (by framecalc using hR : (FA stI ⋆ _) mR)
              obtain ⟨mAc, _, huAc, hdAc, hAc, _⟩ := sep_iff.mp
                (by framecalc using hR : (AcbAt stI (qPtr + 24#64) enc ⋆ _) mR)
              have hRdEA := hExtAcb mF hF i.toNat hilt P ze hk
              rw [← bv64_mul_nat_ofNat 224 i.toNat, bv64_ofNat_toNat_eq] at hRdEA
              exact sep_iff.mpr ⟨mA, mR, hu, hd, hA,
                ⟨AcbReads.mono_mem (by rw [← huF]; exact memSub_union_left hdF) hRdEA,
                 ⟨mAc, by rw [← huAc]; exact memSub_union_left hdAc, hAc⟩, hR⟩⟩
            wp_unfold
            refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hml), ?_⟩
            refine wp_call_spec hAcbOv ?_; dsimp only [vals, Arg.val]
            refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stI, (cs.exts[i.toNat]'hilt).qEnc, enc,
              FA stI ⋆ cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
                AcbAt stI (qPtr + 24#64) enc ⋆ R, hstI, hPreOv,
              fun rc stJ m1 hrc hPoolJ _ hOv1 hm1 => ?_⟩
            have hCtx1 : (CaCtxFullAt L ctx stJ ar cs ⋆ cell64 idxOut wOld ⋆
                FmpzPolyAt stJ qPtr P ⋆ AcbAt stJ (qPtr + 24#64) enc ⋆ R) m1 := by
              have h1 := sep_mono (P' := FA stJ) (fun _ h => hMonoA stI stJ _ hPoolJ.2 h)
                (by framecalc using hm1 : (FA stI ⋆ _) m1)
              have h2 := sep_mono (P' := FmpzPolyAt stJ qPtr P)
                (fun _ h => FmpzPolyAt.mono hPoolJ.2 h)
                (by framecalc using h1 : (FmpzPolyAt stI qPtr P ⋆ _) m1)
              have h3 := sep_mono (P' := AcbAt stJ (qPtr + 24#64) enc)
                (fun _ h => AcbAt.mono hPoolJ.2 h)
                (by framecalc using h2 : (AcbAt stI (qPtr + 24#64) enc ⋆ _) m1)
              have h4 := hReA stJ (cell64 idxOut wOld ⋆ FmpzPolyAt stJ qPtr P ⋆
                AcbAt stJ (qPtr + 24#64) enc ⋆ R) m1 (by framecalc using h3)
              framecalc using h4
            dsimp only; fbranch hOv hNoOv
            · have hrc1 : rc = 1#64 := by
                rcases hrc with rfl | rfl
                · exact absurd rfl hOv
                · rfl
              have hWe := hwf.2.2.2.2.2.1 i.toNat hilt
              have hEvE : evalZPolyC P ze = (0, 0) := by
                have := hWe.1; rw [hk] at this; exact this.2
              have hSepE : CaQqbarQSep P ze (cs.exts[i.toNat]'hilt).qEnc := by
                have := hWe.2.2; rw [hk] at this; exact this.2.2.2
              have hzeEq : ze = z := caQqbarQSep_overlap_eq hSepE hsepP hEvE hevP (hOv1 hrc1)
              obtain ⟨hok, hstOut⟩ := store_cell64 i
                (by framecalc using hCtx1 : (cell64 idxOut wOld ⋆ _) m1)
              wp_unfold; refine ⟨hok, ?_⟩
              rw [← bv64_ofNat_toNat_eq i] at hstOut
              have hOut := hPackQ (by framecalc using hstOut :
                (FmpzPolyAt stJ qPtr P ⋆ AcbAt stJ (qPtr + 24#64) enc ⋆
                  (CaCtxFullAt L ctx stJ ar cs ⋆ cell64 idxOut (BitVec.ofNat 64 i.toNat) ⋆ R))
                  (storeMem m1 i64 idxOut i))
              exact (hQ 1#64 stJ ar cs i.toNat _ (Or.inr rfl)
                ⟨hPoolJ.1, PoolState.Extends.trans hEStI hPoolJ.2, har, ArenaState.Extends.refl ar⟩
                (CaCtxState.Extends.refl cs) id (fun hc _ => hc)).1 rfl
                ⟨cs.exts[i.toNat]'hilt, List.getElem?_eq_getElem hilt, by rw [hk, hzeEq]⟩
                (by framecalc using hOut)
            · wp_unfold; exact hJ m1 ⟨stJ, hPoolJ.1, hPoolJ.2, hCtx1⟩
          · wp_unfold; exact hJ ml ⟨stI, hstI, PoolState.Extends.refl stI, hml⟩
      · exact hJ ml ⟨stI, hstI, PoolState.Extends.refl stI, hml⟩
    · rw [helenNat] at hige; wp_unfold
      refine ⟨BitVec.ofNat 64 cs.exts.length, caCtxFullAt_load_extLen (by framecalc using hml),
        BitVec.ofNat 64 L.extCap, caCtxFullAt_load_extCap (by framecalc using hml), ?_⟩
      fbranch hfull hroom
      · have hOut := hPackQ (by framecalc using hml :
          (FmpzPolyAt stI qPtr P ⋆ AcbAt stI (qPtr + 24#64) enc ⋆
            (CaCtxFullAt L ctx stI ar cs ⋆ cell64 idxOut wOld ⋆ R)) ml)
        exact (hQ 0#64 stI ar cs 0 ml (Or.inl rfl)
          ⟨hstI, hEStI, har, ArenaState.Extends.refl ar⟩
          (CaCtxState.Extends.refl cs) id (fun hc _ => hc)).2 rfl (by framecalc using hOut)
      · rw [helenNat, hecapNat] at hroom
        have hltCap : cs.exts.length < L.extCap := by omega
        obtain ⟨_, hu⟩ := caCtxFullAt_unpack (by framecalc using hml :
          (CaCtxFullAt L ctx stI ar cs ⋆ (cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
            AcbAt stI (qPtr + 24#64) enc ⋆ R)) ml)
        have hSpTail := region_ext_tail_split hltCap hwf.1.2.2.2.2.1
          (by framecalc using hu : (region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
            (224 * (L.extCap - cs.exts.length)) ⋆ _) ml)
        obtain ⟨w0, w1, w2, w3, w27, hCells⟩ := region224_split_ext_qqbar
          (by framecalc using hSpTail :
            (region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length)) 224 ⋆ _) ml)
        let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length)
        have hePtrEq : L.extsPtr + BitVec.ofNat 64 cs.exts.length * 224 = ePtr := by
          dsimp only [ePtr]; exact congrArg (L.extsPtr + ·) (bv64_mul_nat_ofNat 224 cs.exts.length)
        let hval := (BitVec.ofNat 64 P.length <<< 8#64) ^^^ 0x517CC1B727220A95#64
        obtain ⟨ok0, ok1, ok2, ok3, s2, s3⟩ := ca_store4_ext
          (v0 := 0#64) (v1 := 64#64) (v2 := 0xFFFFFFFFFFFFFFFF#64) (v3 := hval)
          (by framecalc using hCells : (cell64 ePtr w0 ⋆ cell64 (ePtr + 8#64) w1 ⋆
            cell64 (ePtr + 16#64) w2 ⋆ cell64 (ePtr + 24#64) w3 ⋆ _) ml)
        obtain ⟨mQctx, mRestQ, huQctx, hdQctx, ⟨hq1, hq2, hq3, hQm⟩, hRestQ⟩ := sep_iff.mp
          (by framecalc using s3 :
            (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
              stI ar ⋆ _)
            (storeMem (storeMem (storeMem (storeMem ml i64 ePtr 0#64) i64 (ePtr + 8#64) 64#64)
              i64 (ePtr + 16#64) 0xFFFFFFFFFFFFFFFF#64) i64 (ePtr + 24#64) hval))
        have hS3Flat := sep_iff.mpr ⟨mQctx, mRestQ, huQctx, hdQctx, hQm, hRestQ⟩
        let P_ctx := cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
          cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
          cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
          cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ BiPool.At L.poolPtr stI ⋆
          region L.scrPtr L.scrCap ⋆ cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
          cell64 (ctx + 16#64) L.qctxPtr ⋆ cell64 (ctx + 24#64) L.extsPtr ⋆
          cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
          cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctx + 48#64) L.fieldsPtr ⋆
          cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
          cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctx + 72#64) L.argsPtr ⋆
          cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
          cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctx + 96#64) cs.precLim ⋆
          cell64 (ctx + 104#64) cs.vietaLim ⋆ cell64 (ctx + 112#64) cs.trigForm ⋆
          CaExtArrayAt stI L.extsPtr cs.exts ⋆
          region (L.extsPtr + BitVec.ofNat 64 (224 * (cs.exts.length + 1)))
            (224 * (L.extCap - (cs.exts.length + 1))) ⋆
          CaFieldArrayAt stI L.fieldsPtr cs.fields ⋆
          region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
            (96 * (L.fieldCap - cs.fields.length)) ⋆
          CaArgArrayAt stI L.argsPtr cs.args cs.argSnap ⋆
          region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
            (144 * (L.argCap - cs.args.length)) ⋆
          cell64 ePtr 0#64 ⋆ cell64 (ePtr + 8#64) 64#64 ⋆
          cell64 (ePtr + 16#64) 0xFFFFFFFFFFFFFFFF#64 ⋆ cell64 (ePtr + 24#64) hval ⋆
          cell64 (ePtr + 216#64) w27 ⋆ cell64 idxOut wOld ⋆
          FmpzPolyAt stI qPtr P ⋆ AcbAt stI (qPtr + 24#64) enc ⋆ R
        have hCopyPre : (FlintArenaAt L.arenaPtr ar ⋆ QqbarHdrSlot (ePtr + 32#64) ⋆
            (fun mR => FmpzPolyReads stI mR qPtr P ∧ AcbReads stI mR (qPtr + 24#64) enc ∧
              (AcbSlot (ePtr + 136#64) ⋆ P_ctx) mR))
            (storeMem (storeMem (storeMem (storeMem ml i64 ePtr 0#64) i64 (ePtr + 8#64) 64#64)
              i64 (ePtr + 16#64) 0xFFFFFFFFFFFFFFFF#64) i64 (ePtr + 24#64) hval) := by
          obtain ⟨mA, mR, hu, hd, hA, hR⟩ := sep_iff.mp
            (by dsimp only [P_ctx]; framecalc using hS3Flat :
              ((FlintArenaAt L.arenaPtr ar ⋆ QqbarHdrSlot (ePtr + 32#64)) ⋆
                (AcbSlot (ePtr + 136#64) ⋆ P_ctx))
              (storeMem (storeMem (storeMem (storeMem ml i64 ePtr 0#64) i64 (ePtr + 8#64) 64#64)
                i64 (ePtr + 16#64) 0xFFFFFFFFFFFFFFFF#64) i64 (ePtr + 24#64) hval))
          have hRdP := fmpzPolyAt_to_reads
            (by dsimp only [P_ctx] at hR; framecalc using hR : (FmpzPolyAt stI qPtr P ⋆ _) mR)
          obtain ⟨mAc, _, huAc, hdAc, hAc, _⟩ := sep_iff.mp (by
            dsimp only [P_ctx] at hR; framecalc using hR : (AcbAt stI (qPtr + 24#64) enc ⋆ _) mR)
          exact sep_iff.mpr ⟨mA, mR, hu, hd, hA,
            ⟨hRdP, ⟨mAc, by rw [← huAc]; exact memSub_union_left hdAc, hAc⟩, hR⟩⟩
        have hldPlen3 : loadVal (storeMem (storeMem (storeMem ml i64 ePtr 0#64) i64 (ePtr + 8#64)
            64#64) i64 (ePtr + 16#64) 0xFFFFFFFFFFFFFFFF#64) i64 (qPtr + 8#64) =
            some (BitVec.ofNat 64 P.length) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, hlen, _, _⟩ := fmpzPolyAt_to_reads
            (by framecalc using s2 : (FmpzPolyAt stI qPtr P ⋆ _)
              (storeMem (storeMem (storeMem ml i64 ePtr 0#64) i64 (ePtr + 8#64) 64#64)
                i64 (ePtr + 16#64) 0xFFFFFFFFFFFFFFFF#64))
          exact hlen
        refine ⟨BitVec.ofNat 64 cs.exts.length, caCtxFullAt_load_extLen (by framecalc using hml),
          L.extsPtr, caCtxFullAt_load_exts (by framecalc using hml), ?_⟩
        rw [hePtrEq]
        refine ⟨ok0, ok1, ok2, BitVec.ofNat 64 P.length, hldPlen3, ok3,
          L.polyPtr, loadVal_cell64 (by framecalc using hS3Flat),
          L.arenaPtr, loadVal_cell64 (by framecalc using hS3Flat), ?_⟩
        refine wp_call_spec hCopyQ ?_; dsimp only [vals, Arg.val]
        refine ⟨stI, ar, P, z, enc, AcbSlot (ePtr + 136#64) ⋆ P_ctx,
          hstI, har, hlen2, hevP, hsepP, hCopyPre, fun rcC ar1 m1 hrcC har1 hEA1 => ?_⟩
        dsimp only; refine ⟨fun h1c hm1 => ?_, fun h0c hm1 => ?_⟩
        · subst h1c; fbranch hbadc _hc; · exact absurd hbadc (by decide)
          dsimp only [P_ctx] at hm1
          have hneEnc : ePtr + 136#64 ≠ qPtr + 24#64 :=
            acbSlot_ne_qqbar_enc (m := m1) (by
              have h := hPackQ (by framecalc using hm1 : (FmpzPolyAt stI qPtr P ⋆
                AcbAt stI (qPtr + 24#64) enc ⋆ (AcbSlot (ePtr + 136#64) ⋆ _)) m1)
              framecalc using h)
          have hSetPre : ((if ePtr + 136#64 = qPtr + 24#64 then AcbAt stI (ePtr + 136#64) enc
              else AcbSlot (ePtr + 136#64)) ⋆
              (fun mR => (ePtr + 136#64 ≠ qPtr + 24#64 → AcbReads stI mR (qPtr + 24#64) enc) ∧
                (FlintArenaAt L.arenaPtr ar1 ⋆ FmpzPolyAt stI (ePtr + 32#64) P ⋆
                 AcbAt stI (ePtr + 32#64 + 24#64) enc ⋆ P_ctx) mR)) m1 := by
            simp only [hneEnc, ↓reduceIte]
            obtain ⟨mS, mR, hu, hd, hS, hR⟩ := sep_iff.mp
              (by dsimp only [P_ctx]; framecalc using hm1 :
                (AcbSlot (ePtr + 136#64) ⋆ (FlintArenaAt L.arenaPtr ar1 ⋆
                  FmpzPolyAt stI (ePtr + 32#64) P ⋆
                  AcbAt stI (ePtr + 32#64 + 24#64) enc ⋆ P_ctx)) m1)
            obtain ⟨mAc, _, huAc, hdAc, hAc, _⟩ := sep_iff.mp
              (by dsimp only [P_ctx] at hR; framecalc using hR :
                (AcbAt stI (qPtr + 24#64) enc ⋆ _) mR)
            exact sep_iff.mpr ⟨mS, mR, hu, hd, hS,
              fun _ => ⟨mAc, by rw [← huAc]; exact memSub_union_left hdAc, hAc⟩, hR⟩
          wp_unfold; refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
          refine ⟨stI, enc, _, hstI, hSetPre, fun m2 hm2 => ?_⟩
          dsimp only [P_ctx] at hm2
          obtain ⟨ok27, s27⟩ := store_cell64 0#64
            (by framecalc using hm2 : (cell64 (ePtr + 216#64) w27 ⋆ _) m2)
          obtain ⟨okL, sL⟩ := store_cell64 (BitVec.ofNat 64 cs.exts.length + 1#64)
            (by framecalc using s27 : (cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆ _)
              (storeMem m2 i64 (ePtr + 216#64) 0#64))
          obtain ⟨okO, sO⟩ := store_cell64 (BitVec.ofNat 64 cs.exts.length)
            (by framecalc using sL : (cell64 idxOut wOld ⋆ _)
              (storeMem (storeMem m2 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
                (BitVec.ofNat 64 cs.exts.length + 1#64)))
          let mFin := storeMem (storeMem (storeMem m2 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
            (BitVec.ofNat 64 cs.exts.length + 1#64)) i64 idxOut (BitVec.ofNat 64 cs.exts.length)
          wp_unfold; refine ⟨ok27, okL, okO, ?_⟩
          let eNew : CaExtEntry := ⟨.qqbar P z, none, enc, enc, 64⟩
          let cs' : CaCtxState := { cs with exts := cs.exts ++ [eNew] }
          have hEncCont : enc.contains z := by obtain ⟨_, _, _, hc, _⟩ := hsepP; exact hc
          have hPne : P ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
          have hNewWfAt : eNew.WfAt cs' cs.exts.length :=
            ⟨⟨hPne, hevP⟩, hEncCont, rfl, hNormP, hlen2, hsepP⟩
          have hwf' : cs'.Wf L := caCtxState_wf_append_ext hwf hltCap hNewWfAt
          have hExtOne := sep_mono (P' := CaExtFullAt stI ePtr eNew)
            (fun _ hx => ⟨hval, 0#64, by
              dsimp only [eNew, caExtTag]
              rw [show ePtr + 32#64 + 24#64 = ePtr + 56#64 by rw [BitVec.add_assoc]; rfl] at hx
              framecalc using hx⟩)
            (by dsimp only [mFin]; framecalc using sO : ((cell64 ePtr 0#64 ⋆
              cell64 (ePtr + 8#64) 64#64 ⋆ cell64 (ePtr + 16#64) 0xFFFFFFFFFFFFFFFF#64 ⋆
              cell64 (ePtr + 24#64) hval ⋆ FmpzPolyAt stI (ePtr + 32#64) P ⋆
              AcbAt stI (ePtr + 32#64 + 24#64) enc ⋆ AcbAt stI (ePtr + 136#64) enc ⋆
              cell64 (ePtr + 216#64) 0#64) ⋆ _) mFin)
          have hArrNew := sep_mono (P' := CaExtArrayAt stI L.extsPtr cs'.exts)
            (fun m0 hx => caExtArrayAt_append.mpr (by
              have h1 : (CaExtArrayAt stI L.extsPtr cs.exts ⋆ CaExtArrayAt stI ePtr [eNew]) m0 := by
                simp only [CaExtArrayAt]; framecalc using hx
              exact h1))
            (by framecalc using hExtOne : ((CaExtArrayAt stI L.extsPtr cs.exts ⋆
              CaExtFullAt stI ePtr eNew) ⋆ _) mFin)
          have hlenEq : BitVec.ofNat 64 cs.exts.length + 1#64 =
              BitVec.ofNat 64 cs'.exts.length := by
            dsimp only [cs']; simp only [List.length_append, List.length_singleton]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show (1#64 : BitVec 64).toNat = 1 from rfl]
            rw [Nat.mod_eq_of_lt helenLt, Nat.mod_eq_of_lt (by omega)]
          rw [hlenEq] at hArrNew
          have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
            (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
            hq1 hq2 hq3 (by framecalc using hArrNew : (cell64 L.qctxPtr L.polyPtr ⋆
              cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
              cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
              cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
              cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ BiPool.At L.poolPtr stI ⋆
              FlintArenaAt L.arenaPtr ar1 ⋆ region L.scrPtr L.scrCap ⋆ _) mFin)
          have hCtx' := caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := stI) (ar := ar1)
            (cs := cs') (R := cell64 idxOut (BitVec.ofNat 64 cs.exts.length) ⋆
              FmpzPolyAt stI qPtr P ⋆ AcbAt stI (qPtr + 24#64) enc ⋆ R) (m := mFin) hwf' (by
              dsimp only [cs'] at hq' ⊢
              simp only [List.length_append, List.length_singleton] at hq' ⊢
              framecalc using hq')
          have hOut := hPackQ (by framecalc using hCtx' :
            (FmpzPolyAt stI qPtr P ⋆ AcbAt stI (qPtr + 24#64) enc ⋆
              (CaCtxFullAt L ctx stI ar1 cs' ⋆
               cell64 idxOut (BitVec.ofNat 64 cs.exts.length) ⋆ R)) mFin)
          exact (hQ 1#64 stI ar1 cs' cs.exts.length _ (Or.inr rfl)
            ⟨hstI, hEStI, har1, hEA1⟩ (caCtxState_extends_append_ext cs eNew)
            (fun hl e he a hke => by
              simp only [cs', List.mem_append, List.mem_singleton] at he
              rcases he with he | rfl
              · exact hl e he a hke
              · cases hke)
            (fun hc hcq e he => by
              simp only [cs', List.mem_append, List.mem_singleton] at he
              rcases he with he | rfl
              · exact hc e he
              · exact hcq)).1 rfl ⟨eNew, by simp [cs'], rfl⟩
            (by dsimp only [mFin] at hOut; framecalc using hOut)
        · subst h0c; fbranch _hc hbadc
          · dsimp only [P_ctx] at hm1
            obtain ⟨D, hReg⟩ := ext_qqbar_oom_to_region224 (by framecalc using hm1 :
              (cell64 ePtr 0#64 ⋆ cell64 (ePtr + 8#64) 64#64 ⋆
               cell64 (ePtr + 16#64) 0xFFFFFFFFFFFFFFFF#64 ⋆ cell64 (ePtr + 24#64) hval ⋆
               QqbarSlot (ePtr + 32#64) ⋆ AcbSlot (ePtr + 136#64) ⋆
               cell64 (ePtr + 216#64) w27 ⋆ _) m1)
            have hTail := region_ext_tail_merge hltCap hwf.1.2.2.2.2.1
              (by framecalc using hReg : (region ePtr 224 ⋆
                region (L.extsPtr + BitVec.ofNat 64 (224 * (cs.exts.length + 1)))
                  (224 * (L.extCap - (cs.exts.length + 1))) ⋆ _) m1)
            have hAr2 := arena_absorb_memDom (by framecalc using hTail :
              (FlintArenaAt L.arenaPtr ar1 ⋆ MemDom D ⋆ _) m1)
            have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr)
              (arb := L.arbPtr) (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr)
              (cap := L.scrCap) hq1 hq2 hq3 (by framecalc using hAr2 :
                (cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
                 cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
                 cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
                 cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ BiPool.At L.poolPtr stI ⋆
                 FlintArenaAt L.arenaPtr (ar1.retire D) ⋆ region L.scrPtr L.scrCap ⋆ _) m1)
            have hCtx' := caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := stI)
              (ar := ar1.retire D) (cs := cs) (R := cell64 idxOut wOld ⋆ FmpzPolyAt stI qPtr P ⋆
                AcbAt stI (qPtr + 24#64) enc ⋆ R) (m := m1) hwf (by framecalc using hq')
            have hOut := hPackQ (by framecalc using hCtx' :
              (FmpzPolyAt stI qPtr P ⋆ AcbAt stI (qPtr + 24#64) enc ⋆
                (CaCtxFullAt L ctx stI (ar1.retire D) cs ⋆ cell64 idxOut wOld ⋆ R)) m1)
            exact (hQ 0#64 stI (ar1.retire D) cs 0 m1 (Or.inl rfl)
              ⟨hstI, hEStI, ArenaState.Wf.retire har1,
               ArenaState.Extends.trans hEA1 (ArenaState.Extends.retire ar1 D)⟩
              (CaCtxState.Extends.refl cs) id (fun hc _ => hc)).2 rfl (by framecalc using hOut)
          · exact absurd rfl hbadc
  · wp_unfold; exact hJ 0#64 m ⟨st, hst, PoolState.Extends.refl st, Nat.zero_le _, hm0⟩

/-! ## 10. `ca_ctx_ext_find_or_add_unary_wp` (Fn 10) -/

private theorem ca_loadVal_head_mem {p w : BitVec 64} {m : Mem 64}
    (h : loadVal m i64 p = some w) : p ∈ m := by
  rw [loadVal, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, _⟩ := h
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, _⟩ := hi
  simpa using Mem.mem_of_loadBytes hbs (show 0 < 8 by decide)

private theorem ca_unary_slot_ne_arg {L : CaCtxLayout} {ctx dstArg argPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {arg : CaElemRef}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctx st ar cs 0 1 ⋆ CaFullSlot dstArg ⋆ R1 ⋆
      CaReadPre L st cs argPtr arg R2) m) : dstArg ≠ argPtr := by
  intro heq; subst heq
  obtain ⟨mCtx, mRest, _, hd1, hCtx, hRest⟩ := sep_iff.mp
    (by framecalc using hm :
      (CaCtxCoreAt L ctx st ar cs 0 1 ⋆
        (CaFullSlot dstArg ⋆ (R1 ⋆ CaReadPre L st cs dstArg arg R2))) m)
  obtain ⟨mS, mB, hu2, hd2, hS, hB⟩ := sep_iff.mp hRest
  obtain ⟨_, mR, hu3, _, _, hRd, _⟩ := sep_iff.mp hB
  have hmemS : dstArg ∈ mS := by
    obtain ⟨D, hD⟩ := hS; obtain ⟨mH, _, rfl, _, hH, _⟩ := sep_iff.mp hD
    unfold CaHdrSlot at hH; obtain ⟨bs, hlen, hbs⟩ := hH
    rw [union_eq, mem_union_iff]; left; rw [hbs, mem_At_iff]; exact ⟨0, by omega, by simp⟩
  have hRdMem : ∀ x0 m0, CaReads st m0 dstArg x0 → dstArg ∈ m0 := fun x0 m0 hr => by
    have ⟨w, hw⟩ : ∃ w, loadVal m0 i64 dstArg = some w := by
      cases x0 with
      | rat _ => exact ⟨0#64, hr.1⟩
      | nf fi _ => exact ⟨BitVec.ofNat 64 fi, hr.1⟩
      | mpolyQ fi _ _ => exact ⟨BitVec.ofNat 64 fi, hr.1⟩
      | special _ => exact hr.1
    exact ca_loadVal_head_mem hw
  rcases hRd with hr | ⟨aidx, hlt, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hld0, _⟩
  · have hmB : dstArg ∈ mB := by rw [← hu3, union_eq, mem_union_iff]; exact Or.inr (hRdMem _ mR hr)
    exact (eq_empty_iff_forall_not_mem.mp hd2 dstArg)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hmemS, hmB⟩)
  · have hmCtx : (CaCtxCoreAt L ctx st ar cs 0 1 ⋆ emp) mCtx := by framecalc using hCtx
    obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hmCtx
    have harg := caArgArrayAt_getElem_reads (i := aidx) hlt
      (by framecalc using hu : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
    rw [← hp] at harg
    have hmem2 : dstArg ∈ mRest := by
      rw [← hu2, union_eq, mem_union_iff]; exact Or.inl hmemS
    exact (eq_empty_iff_forall_not_mem.mp hd1 dstArg)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hRdMem _ mCtx harg, hmem2⟩)
  · have hmB : dstArg ∈ mB := by
      rw [← hu3, union_eq, mem_union_iff]; exact Or.inr (ca_loadVal_head_mem hld0)
    exact (eq_empty_iff_forall_not_mem.mp hd2 dstArg)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hmemS, hmB⟩)

private theorem caCtxFullAt_split_arg_slot {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : cs.args.length < L.argCap) (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m) :
    (CaCtxCoreAt L ctx st ar cs 0 1 ⋆
      CaHdrSlot (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length)) ⋆ R) m := by
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  have hSp := region_arg_tail_split hlt hwf.1.2.2.2.2.2.2.2
    (by framecalc using hu : (region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length)) ⋆ _) m)
  have hCore := caCtxCoreAt_pack (L := L) (ctxPtr := ctx) (st := st) (ar := ar) (cs := cs)
    (fSkip := 0) (aSkip := 1)
    (R := CaHdrSlot (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length)) ⋆ R) (m := m)
    hwf (by simpa using hwf.2.2.1) (by omega)
    (by simp only [Nat.add_zero]; framecalc using hSp)
  framecalc using hCore

private theorem caCtxCoreAt_merge_arg_slot {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : cs.args.length < L.argCap)
    (hm : (CaCtxCoreAt L ctx st ar cs 0 1 ⋆
      CaHdrSlot (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length)) ⋆ R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ R) m := by
  obtain ⟨hwf, _, _, hu⟩ := caCtxCoreAt_unpack (by framecalc using hm :
    (CaCtxCoreAt L ctx st ar cs 0 1 ⋆
      (CaHdrSlot (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length)) ⋆ R)) m)
  have hMg := region_arg_tail_merge hlt hwf.1.2.2.2.2.2.2.2
    (by framecalc using hu :
      (CaHdrSlot (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length)) ⋆
       region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + 1)))
         (144 * (L.argCap - (cs.args.length + 1))) ⋆ _) m)
  exact caCtxFullAt_pack hwf (by simp only [Nat.add_zero] at hMg; framecalc using hMg)

theorem ca_ctx_ext_find_or_add_unary_wp (Γ : Env)
    (hStrEq : Γ.Has "ca_structural_equal" caStructuralEqualFullSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndetSpec) :
    ∀ xs m Q X, caCtxExtFindOrAddUnaryFullSpec xs m Q X →
      Func.wp Γ ca_ctx_ext_find_or_add_unary.body xs m Q X := by
  rintro ⟨ctx, idxOut, kind, argPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, wOld, arg, zArg, R, hst, har, hkind, hargWf, hargSc, hargDen, hm, hQ⟩
  have hwf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have helenLt : cs.exts.length < 2 ^ 64 := by
    have := hwf.2.1; have := hwf.1.2.2.2.2.1; omega
  have hecapLt : L.extCap < 2 ^ 64 := by have := hwf.1.2.2.2.2.1; omega
  have halenLt : cs.args.length < 2 ^ 64 := by
    have := hwf.2.2.2.1; have := hwf.1.2.2.2.2.2.2.2; omega
  have hacapLt : L.argCap < 2 ^ 64 := by have := hwf.1.2.2.2.2.2.2.2; omega
  have helenNat : (BitVec.ofNat 64 cs.exts.length).toNat = cs.exts.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt helenLt]
  have hecapNat : (BitVec.ofNat 64 L.extCap).toNat = L.extCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hecapLt]
  have halenNat : (BitVec.ofNat 64 cs.args.length).toNat = cs.args.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt halenLt]
  have hacapNat : (BitVec.ofNat 64 L.argCap).toNat = L.argCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacapLt]
  let kRef : CaExtKind :=
    if kind = 3#64 then .expOf zArg else if kind = 4#64 then .logOf zArg else .sqrtOf zArg
  have hkTag : caExtTag kRef = kind := by
    rcases hkind with rfl | rfl | rfl <;> rfl
  have hDropRead : ∀ {ar' m'}, (CaCtxFullAt L ctx st ar' cs ⋆ cell64 idxOut wOld ⋆
      CaReadPre L st cs argPtr arg R) m' →
      (CaCtxFullAt L ctx st ar' cs ⋆ cell64 idxOut wOld ⋆ R) m' := by
    intro ar' m' hm'
    have h := sep_mono (P' := R) (fun _ h => h.2)
      (by framecalc using hm' : (CaReadPre L st cs argPtr arg R ⋆ _) m')
    framecalc using h
  dsimp only [Func.wp, ca_ctx_ext_find_or_add_unary, ca_ctx_ext_find_or_add_unary_body]
  fwhile_vars (μ := fun i => cs.exts.length - i.toNat)
    (inv := fun i ml => ml = m ∧ i.toNat ≤ cs.exts.length)
  · rintro ⟨hml, hile⟩; subst ml
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]
    refine ⟨BitVec.ofNat 64 cs.exts.length, caCtxFullAt_load_extLen (by framecalc using hm), ?_⟩
    fbranch hilt hige
    · rw [helenNat] at hilt
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hldK : loadVal m i64 (L.extsPtr + i * 224#64) =
          some (caExtTag (cs.exts[i.toNat]'hilt).kind) := by
        have h0 := caCtxFullAt_load_ext_kind (m := m) hilt (by framecalc using hm)
        rw [← bv64_mul_nat_ofNat 224 i.toNat, bv64_ofNat_toNat_eq] at h0; exact h0
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      rw [wp_load]; dsimp only [Arg.val]
      refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hm), ?_⟩
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      refine wp_join0 (fun m' => m' = m)
        (fun _ (m' : Mem 64) (hm' : m' = m) => by
          subst m'; wp_unfold; exact hBack (i + 1#64) m (by rw [hi1]; omega)
            ⟨rfl, by rw [hi1]; omega⟩)
        (fun J hJ => ?_)
      wp_unfold
      refine ⟨caExtTag (cs.exts[i.toNat]'hilt).kind, hldK, ?_⟩
      fbranch hkEq hkNe
      · have hldArg : loadVal m i64 (L.extsPtr + i * 224#64 + 16#64) =
            some (match (cs.exts[i.toNat]'hilt).argIdx with
              | some a => BitVec.ofNat 64 a | none => 0xFFFFFFFFFFFFFFFF#64) := by
          have h0 := caCtxFullAt_load_ext_argIdx (m := m) hilt (by framecalc using hm)
          rw [← bv64_mul_nat_ofNat 224 i.toNat, bv64_ofNat_toNat_eq] at h0; exact h0
        refine ⟨_, hldArg, ?_⟩
        fbranch hHasArg hNoArg
        · have hWe := hwf.2.2.2.2.2.1 i.toNat hilt
          have hArgInfo : ∃ (aidx : Nat) (aElem : CaElemRef) (zE : CComplex),
              (cs.exts[i.toNat]'hilt).argIdx = some aidx ∧ aidx < cs.args.length ∧
              cs.args[aidx]? = some aElem ∧ CaElemWf cs aElem ∧ caDen cs.toRef aElem = some zE ∧
              (cs.exts[i.toNat]'hilt).kind =
                if kind = 3#64 then .expOf zE
                else if kind = 4#64 then .logOf zE else .sqrtOf zE := by
            rcases hkind with rfl | rfl | rfl <;>
              (cases hki : (cs.exts[i.toNat]'hilt).kind with
               | expOf zE | logOf zE | sqrtOf zE =>
                 simp [hki, caExtTag] at hkEq
                 try (have h2 := hWe.2.2; rw [hki] at h2
                      obtain ⟨aidx, aElem, haI, hgetA, hwfA, _, hdenA, _⟩ := h2
                      have halt : aidx < cs.args.length := by
                        apply Classical.byContradiction; intro h
                        rw [List.getElem?_eq_none (by omega)] at hgetA; cases hgetA
                      exact ⟨aidx, aElem, zE, haI, halt, hgetA, hwfA, hdenA, by simp⟩)
               | qqbar _ _ | constPi | constLog2 =>
                 simp [hki, caExtTag] at hkEq
               | atanOf _ | atanhOf _ =>
                 have h2 := hWe.2.2; rw [hki] at h2; exact False.elim h2)
          obtain ⟨aidx, aElem, zE, haIdx, haLt, hgetA, hwfA, hdenA, hkE⟩ := hArgInfo
          have hldArg2 : loadVal m i64 (L.extsPtr + i * 224#64 + 16#64) =
              some (BitVec.ofNat 64 aidx) := by rw [haIdx] at hldArg; exact hldArg
          have hPair : (CaCtxFullAt L ctx st ar cs ⋆ CaReadPairPre L st cs
              (L.argsPtr + BitVec.ofNat 64 aidx * 144#64) argPtr aElem arg
              (cell64 idxOut wOld ⋆ R)) m := by
            obtain ⟨mC, mRest, hu, hd, hC, hRest⟩ := sep_iff.mp
              (by framecalc using hm :
                (CaCtxFullAt L ctx st ar cs ⋆
                  (cell64 idxOut wOld ⋆ CaReadPre L st cs argPtr arg R)) m)
            obtain ⟨mO, mR, hu2, hd2, hO, hRd, hR⟩ := sep_iff.mp hRest
            have hRd2 : CaReadable L st cs (mO.union mR) argPtr arg :=
              CaReadable.mono_mem memSub_union_right hRd
            have hRd1 : CaReadable L st cs (mO.union mR)
                (L.argsPtr + BitVec.ofNat 64 aidx * 144#64) aElem :=
              Or.inr (Or.inl ⟨aidx, haLt, by rw [bv64_mul_nat_ofNat 144 aidx], hgetA⟩)
            exact sep_iff.mpr ⟨mC, mO.union mR, hu2 ▸ hu, hu2 ▸ hd, hC,
              hRd1, hRd2, sep_iff.mpr ⟨mO, mR, rfl, hd2, hO, hR⟩⟩
          refine ⟨L.argsPtr, caCtxFullAt_load_args (by framecalc using hm),
            BitVec.ofNat 64 aidx, hldArg2, ?_⟩
          refine wp_call_spec hStrEq ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ar, cs, aElem, arg, cell64 idxOut wOld ⋆ R, hst, har, hwfA, hargWf,
            hPair, fun rc hrc hEq => ?_⟩
          dsimp only; fbranch hMatch hNoMatch
          · have hrc1 : rc = 1#64 := by
              rcases hrc with rfl | rfl
              · exact absurd rfl hMatch
              · rfl
            have haEq : aElem = arg := hEq hrc1
            have hzEq : zE = zArg := Option.some.inj (hdenA.symm.trans (haEq ▸ hargDen))
            obtain ⟨hok, hstOut⟩ := store_cell64 i
              (by framecalc using hm : (cell64 idxOut wOld ⋆ _) m)
            wp_unfold; refine ⟨hok, ?_⟩
            rw [← bv64_ofNat_toNat_eq i] at hstOut
            have hOut := sep_mono (P' := R) (fun _ h => h.2)
              (by framecalc using hstOut :
                (CaReadPre L st cs argPtr arg R ⋆ _) (storeMem m i64 idxOut i))
            exact (hQ 1#64 ar cs i.toNat _ (Or.inr rfl) har (ArenaState.Extends.refl ar)
              (CaCtxState.Extends.refl cs) id (fun hl _ => hl)).1 rfl
              ⟨cs.exts[i.toNat]'hilt, List.getElem?_eq_getElem hilt, by rw [hkE, hzEq]⟩
              (by framecalc using hOut)
          · wp_unfold; exact hJ m rfl
        · exact hJ m rfl
      · exact hJ m rfl
    · rw [helenNat] at hige; wp_unfold
      refine ⟨BitVec.ofNat 64 cs.exts.length, caCtxFullAt_load_extLen (by framecalc using hm),
        BitVec.ofNat 64 L.extCap, caCtxFullAt_load_extCap (by framecalc using hm), ?_⟩
      fbranch hEfull hEroom
      · exact (hQ 0#64 ar cs 0 m (Or.inl rfl) har (ArenaState.Extends.refl ar)
          (CaCtxState.Extends.refl cs) id (fun hl _ => hl)).2 rfl (hDropRead hm)
      · refine ⟨BitVec.ofNat 64 cs.args.length, caCtxFullAt_load_argLen (by framecalc using hm),
          BitVec.ofNat 64 L.argCap, caCtxFullAt_load_argCap (by framecalc using hm), ?_⟩
        fbranch hAfull hAroom
        · exact (hQ 0#64 ar cs 0 m (Or.inl rfl) har (ArenaState.Extends.refl ar)
            (CaCtxState.Extends.refl cs) id (fun hl _ => hl)).2 rfl (hDropRead hm)
        · rw [helenNat, hecapNat] at hEroom
          rw [halenNat, hacapNat] at hAroom
          have hEltCap : cs.exts.length < L.extCap := by omega
          have hAltCap : cs.args.length < L.argCap := by omega
          let dstArg := L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length)
          have hdstEq : L.argsPtr + BitVec.ofNat 64 cs.args.length * 144 = dstArg := by
            dsimp only [dstArg]
            exact congrArg (L.argsPtr + ·) (bv64_mul_nat_ofNat 144 cs.args.length)
          have hCore0 := caCtxFullAt_split_arg_slot hAltCap
            (by framecalc using hm :
              (CaCtxFullAt L ctx st ar cs ⋆
                (cell64 idxOut wOld ⋆ CaReadPre L st cs argPtr arg R)) m)
          refine ⟨BitVec.ofNat 64 cs.args.length, caCtxFullAt_load_argLen (by framecalc using hm),
            L.argsPtr, caCtxFullAt_load_args (by framecalc using hm), ?_⟩
          rw [hdstEq]
          refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
          refine ⟨st, CaCtxCoreAt L ctx st ar cs 0 1 ⋆ cell64 idxOut wOld ⋆
            CaReadPre L st cs argPtr arg R, hst, by framecalc using hCore0, fun m1 hm1 => ?_⟩
          dsimp only
          have hm1Sl := sep_mono (P' := CaFullSlot dstArg)
            (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h))
            (by framecalc using hm1 : (CaInitAt st dstArg ⋆ _) m1)
          have hneDst : dstArg ≠ argPtr := ca_unary_slot_ne_arg (by framecalc using hm1Sl :
            (CaCtxCoreAt L ctx st ar cs 0 1 ⋆ CaFullSlot dstArg ⋆ cell64 idxOut wOld ⋆
              CaReadPre L st cs argPtr arg R) m1)
          have hCopyPre : (CaCtxCoreAt L ctx st ar cs 0 1 ⋆
              CaUnaryPre L st cs dstArg argPtr arg (cell64 idxOut wOld ⋆ R)) m1 := by
            obtain ⟨mC, mRest, hu, hd, hC, hRest⟩ := sep_iff.mp
              (by framecalc using hm1Sl : (CaCtxCoreAt L ctx st ar cs 0 1 ⋆
                (CaFullSlot dstArg ⋆ (cell64 idxOut wOld ⋆ CaReadPre L st cs argPtr arg R))) m1)
            obtain ⟨mS, mB, hu2, hd2, hS, hB⟩ := sep_iff.mp hRest
            obtain ⟨mO, mR, hu3, hd3, hO, hRd, hR⟩ := sep_iff.mp hB
            have hRd2 : CaReadable L st cs mB argPtr arg :=
              CaReadable.mono_mem (by rw [← hu3]; exact memSub_union_right) hRd
            refine sep_iff.mpr ⟨mC, mRest, hu, hd, hC, ?_⟩
            unfold CaUnaryPre; simp only [hneDst, ↓reduceIte]
            exact sep_iff.mpr ⟨mS, mB, hu2, hd2, hS, fun _ => hRd2,
              sep_iff.mpr ⟨mO, mR, hu3, hd3, hO, hR⟩⟩
          have hldArgs1 : loadVal m1 i64 (ctx + 72#64) = some L.argsPtr := by
            obtain ⟨_, _, _, hu1⟩ := caCtxCoreAt_unpack (by framecalc using hm1Sl :
              (CaCtxCoreAt L ctx st ar cs 0 1 ⋆ _) m1)
            exact loadVal_cell64 (by framecalc using hu1)
          wp_unfold; refine ⟨L.argsPtr, hldArgs1, ?_⟩; rw [hdstEq]
          refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
          refine Or.inr ⟨L, st, ar, cs, arg, cell64 idxOut wOld ⋆ R, hst, har, hargWf,
            hCopyPre, fun rcC ar1 m2 hrcC har1 hEA1 => ?_⟩
          dsimp only; refine ⟨fun h1c hm2 => ?_, fun h0c hm2 => ?_⟩
          · subst h1c; fbranch hbadc _hc; · exact absurd hbadc (by decide)
            obtain ⟨mNew, mRest2, huNew, hdNew, hNew, hRest2⟩ := sep_iff.mp
              (by framecalc using hm2 : (CaFullAt st dstArg arg ⋆
                (CaCtxCoreAt L ctx st ar1 cs 0 1 ⋆ cell64 idxOut wOld ⋆ R)) m2)
            let snap' : Nat → Mem 64 := fun k => if k = cs.args.length then mNew else cs.argSnap k
            obtain ⟨_, _, _, hu2⟩ := caCtxCoreAt_unpack (by framecalc using hm2 :
              (CaCtxCoreAt L ctx st ar1 cs 0 1 ⋆
                (CaFullAt st dstArg arg ⋆ cell64 idxOut wOld ⋆ R)) m2)
            have hArgApp : (CaArgArrayAt st L.argsPtr (cs.args ++ [arg]) snap' 0 ⋆
                (cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
                 cell64 (ctx + 16#64) L.qctxPtr ⋆ cell64 (ctx + 24#64) L.extsPtr ⋆
                 cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
                 cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
                 cell64 (ctx + 48#64) L.fieldsPtr ⋆
                 cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
                 cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
                 cell64 (ctx + 72#64) L.argsPtr ⋆
                 cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
                 cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
                 cell64 (ctx + 96#64) cs.precLim ⋆ cell64 (ctx + 104#64) cs.vietaLim ⋆
                 cell64 (ctx + 112#64) cs.trigForm ⋆
                 CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr
                   L.scrCap st ar1 ⋆
                 CaExtArrayAt st L.extsPtr cs.exts ⋆
                 region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
                   (224 * (L.extCap - cs.exts.length)) ⋆
                 CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
                 region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
                   (96 * (L.fieldCap - cs.fields.length)) ⋆
                 region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + 1)))
                   (144 * (L.argCap - (cs.args.length + 1))) ⋆
                 cell64 idxOut wOld ⋆ R)) m2 := by
              obtain ⟨_, _, _, huR2⟩ := caCtxCoreAt_unpack (by framecalc using hRest2 :
                (CaCtxCoreAt L ctx st ar1 cs 0 1 ⋆ (cell64 idxOut wOld ⋆ R)) mRest2)
              obtain ⟨mOldA, mOther, huOA, hdOA, hOldA, hOther⟩ := sep_iff.mp
                (by simp only [Nat.add_zero] at huR2
                    framecalc using huR2 :
                      (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mRest2)
              have hOldA' : CaArgArrayAt st L.argsPtr cs.args snap' 0 mOldA :=
                caArgArrayAt_congr (fun k hk => by simp [snap', Nat.ne_of_lt hk]) hOldA
              have hNew1 : CaArgArrayAt st (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
                  [arg] snap' (0 + cs.args.length) mNew := by
                simp only [CaArgArrayAt, sep_emp, Nat.zero_add, snap', ↓reduceIte]
                exact ⟨trivial, hNew⟩
              have hdNO : mOldA.inter mNew = ∅ := by
                rw [inter_eq]; ext k; simp only [getElem?_inter]
                by_cases hk : k ∈ mNew
                · have hnO : mOldA[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmO => by
                    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
                      (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmO)
                    have hrV : mRest2[k]? = some v :=
                      (by rw [← huOA]; exact memSub_union_left hdOA : memSub mOldA mRest2) k v hv
                    exact (eq_empty_iff_forall_not_mem.mp hdNew k) (by
                      rw [inter_eq, mem_inter_iff]
                      exact ⟨hk, Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hrV]; rfl)⟩)
                  simp only [hk, ↓reduceIte, hnO, getElem?_empty]
                · simp only [hk, ↓reduceIte, getElem?_empty]
              have hApp : CaArgArrayAt st L.argsPtr (cs.args ++ [arg]) snap' 0
                  (mOldA.union mNew) := caArgArrayAt_append.mpr
                (sep_iff.mpr ⟨mOldA, mNew, rfl, hdNO, hOldA', hNew1⟩)
              have hTot := by
                have hdAO : (mOldA.union mNew).inter mOther = ∅ := by
                  rw [inter_eq]; ext k; simp only [getElem?_inter]
                  by_cases hk : k ∈ mOther
                  · have hnU : (mOldA.union mNew)[k]? = none :=
                      Std.ExtHashMap.getElem?_eq_none fun hmU => by
                        rw [union_eq, mem_union_iff] at hmU
                        rcases hmU with hmO | hmN
                        · exact (eq_empty_iff_forall_not_mem.mp hdOA k)
                            (by rw [inter_eq, mem_inter_iff]; exact ⟨hmO, hk⟩)
                        · have hrk : k ∈ mRest2 := by
                            rw [← huOA, union_eq, mem_union_iff]; exact Or.inr hk
                          exact (eq_empty_iff_forall_not_mem.mp hdNew k)
                            (by rw [inter_eq, mem_inter_iff]; exact ⟨hmN, hrk⟩)
                    simp only [hk, ↓reduceIte, hnU, getElem?_empty]
                  · simp only [hk, ↓reduceIte, getElem?_empty]
                have huAO : (mOldA.union mNew).union mOther = m2 := by
                  ext k; simp only [union_eq, getElem?_union, ← huNew, ← huOA]
                  cases hmO : mOther[k]? with
                  | some v =>
                    have hnN : mNew[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmN =>
                      (eq_empty_iff_forall_not_mem.mp hdNew k) (by
                        rw [inter_eq, mem_inter_iff]; refine ⟨hmN, ?_⟩
                        rw [← huOA, union_eq, mem_union_iff]
                        exact Or.inr
                          (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmO]; rfl)))
                    simp [hnN]
                  | none =>
                    cases hmN : mNew[k]? with
                    | some v =>
                      have hnA : mOldA[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmA =>
                        (eq_empty_iff_forall_not_mem.mp hdNO k) (by
                          rw [inter_eq, mem_inter_iff]
                          exact ⟨hmA,
                            Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmN]; rfl)⟩)
                      simp [hnA]
                    | none => simp
                exact sep_iff.mpr ⟨mOldA.union mNew, mOther, huAO, hdAO, hApp, hOther⟩
              framecalc using hTot
            obtain ⟨okAl, sAl⟩ := store_cell64 (BitVec.ofNat 64 cs.args.length + 1#64)
              (by framecalc using hArgApp : (cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
                _) m2)
            let m2a := storeMem m2 i64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length + 1#64)
            have hSpTail := region_ext_tail_split (m := m2a) hEltCap hwf.1.2.2.2.2.1
              (by dsimp only [m2a]; framecalc using sAl :
                (region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
                (224 * (L.extCap - cs.exts.length)) ⋆ _) m2a)
            obtain ⟨w0, w1, w2, w3, w4, w5, w6, w27, hCells⟩ := region224_split_ext_empty (m := m2a)
              (by framecalc using hSpTail :
                (region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length)) 224 ⋆ _) m2a)
            let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length)
            have hePtrEq : L.extsPtr + BitVec.ofNat 64 cs.exts.length * 224 = ePtr := by
              dsimp only [ePtr]
              exact congrArg (L.extsPtr + ·) (bv64_mul_nat_ofNat 224 cs.exts.length)
            let hval := (kind <<< 32#64) ^^^ BitVec.ofNat 64 cs.args.length
            obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, s6⟩ := ca_store7_ext (m := m2a)
              (v0 := kind) (v1 := 0#64) (v2 := BitVec.ofNat 64 cs.args.length) (v3 := hval)
              (v4 := 0#64) (v5 := 0#64) (v6 := 0#64) (by framecalc using hCells :
                (cell64 ePtr w0 ⋆ cell64 (ePtr + 8#64) w1 ⋆ cell64 (ePtr + 16#64) w2 ⋆
                 cell64 (ePtr + 24#64) w3 ⋆ cell64 (ePtr + 32#64) w4 ⋆ cell64 (ePtr + 40#64) w5 ⋆
                 cell64 (ePtr + 48#64) w6 ⋆ _) m2a)
            wp_unfold
            refine ⟨okAl, BitVec.ofNat 64 cs.exts.length, loadVal_cell64 (by framecalc using sAl),
              L.extsPtr, loadVal_cell64 (by framecalc using sAl), ?_⟩
            rw [hePtrEq]; refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ?_⟩
            refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
            refine ⟨st, _, hst, by dsimp only [m2a, hval] at s6; framecalc using s6,
              fun m3 hm3 => ?_⟩
            dsimp only; wp_unfold
            refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
            refine ⟨st, _, hst, by framecalc using hm3, fun m4 hm4 => ?_⟩
            dsimp only
            obtain ⟨ok27, s27⟩ := store_cell64 0#64
              (by framecalc using hm4 : (cell64 (ePtr + 216#64) w27 ⋆ _) m4)
            obtain ⟨okL, sL⟩ := store_cell64 (BitVec.ofNat 64 cs.exts.length + 1#64)
              (by framecalc using s27 :
                (cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆ _)
                (storeMem m4 i64 (ePtr + 216#64) 0#64))
            obtain ⟨okO, sO⟩ := store_cell64 (BitVec.ofNat 64 cs.exts.length)
              (by framecalc using sL : (cell64 idxOut wOld ⋆ _)
                (storeMem (storeMem m4 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
                  (BitVec.ofNat 64 cs.exts.length + 1#64)))
            let mFin := storeMem (storeMem (storeMem m4 i64 (ePtr + 216#64) 0#64) i64 (ctx + 32#64)
              (BitVec.ofNat 64 cs.exts.length + 1#64)) i64 idxOut (BitVec.ofNat 64 cs.exts.length)
            wp_unfold; refine ⟨ok27, okL, okO, ?_⟩
            let eNew : CaExtEntry :=
              ⟨kRef, some cs.args.length, (.indet, .indet), (.indet, .indet), 0⟩
            let cs' : CaCtxState := { cs with
              exts := cs.exts ++ [eNew], args := cs.args ++ [arg], argSnap := snap' }
            have hExt' := caCtxState_extends_append_arg_ext cs arg eNew mNew
            have hNewWfAt : eNew.WfAt cs' cs.exts.length := by
              have hKw : kRef.Wf := by rcases hkind with rfl | rfl | rfl <;> trivial
              refine ⟨hKw, ⟨trivial, trivial⟩, ?_⟩
              have hFiLt : caElemFieldIdx arg < cs.fields.length := (caElemWf_field_lt hwf hargWf).1
              have hBase : ∃ aidx argElem, eNew.argIdx = some aidx ∧
                  cs'.args[aidx]? = some argElem ∧ CaElemWf cs' argElem ∧
                  caFieldScale cs' (caElemFieldIdx argElem) = 1 ∧
                  caDen cs'.toRef argElem = some zArg ∧
                  ∀ f : CaFieldEntry, cs'.fields[caElemFieldIdx argElem]? = some f →
                    ∀ k ∈ f.extIdxs, k < cs.exts.length :=
                ⟨cs.args.length, arg, rfl, by simp [cs'], caElemWf_mono_ctx hExt' hargWf,
                 by rwa [caFieldScale_mono_ctx hExt' hFiLt],
                 caDen_mono_ctx hwf hExt' hargDen, fun f hf k hk => by
                   have hfw := hwf.2.2.2.2.2.2.1 f (List.mem_of_getElem? hf)
                   cases f with
                   | qq => simp [CaFieldEntry.extIdxs] at hk
                   | nf e0 _ =>
                     simp only [CaFieldEntry.extIdxs, List.mem_singleton] at hk; subst hk
                     obtain ⟨_, _, _, hget, _⟩ := hfw.2
                     apply Classical.byContradiction; intro h
                     rw [List.getElem?_eq_none (by omega)] at hget; cases hget
                   | mpoly es _ _ _ _ => exact hfw.2.1 k hk⟩
              rcases hkind with rfl | rfl | rfl <;> exact hBase
            have hwf' : cs'.Wf L := caCtxState_wf_append_arg_ext hwf hEltCap hAltCap hargWf hNewWfAt
            have hEmp := sep_mono (P' := FmpzPolyEmptySlot (ePtr + 32#64))
              (fun _ hx => ⟨0#64, by rw [show ePtr + 32#64 + 8#64 = ePtr + 40#64 by
                rw [BitVec.add_assoc]; rfl, show ePtr + 32#64 + 16#64 = ePtr + 48#64 by
                rw [BitVec.add_assoc]; rfl]; exact hx⟩)
              (by dsimp only [mFin]; framecalc using sO : ((cell64 (ePtr + 32#64) 0#64 ⋆
                cell64 (ePtr + 40#64) 0#64 ⋆ cell64 (ePtr + 48#64) 0#64) ⋆ _) mFin)
            have hExtOne := sep_mono (P' := CaExtFullAt st ePtr eNew)
              (fun _ hx => ⟨hval, 0#64, by
                dsimp only [eNew]; rw [hkTag]
                rcases hkind with rfl | rfl | rfl <;>
                  (dsimp only [kRef]; simp only [show ¬(4#64 = 3#64) by decide,
                    show ¬(5#64 = 3#64) by decide, show ¬(5#64 = 4#64) by decide, ↓reduceIte];
                   framecalc using hx)⟩)
              (by framecalc using hEmp : ((cell64 ePtr kind ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
                cell64 (ePtr + 16#64) (BitVec.ofNat 64 cs.args.length) ⋆
                cell64 (ePtr + 24#64) hval ⋆
                FmpzPolyEmptySlot (ePtr + 32#64) ⋆ AcbAt st (ePtr + 56#64) (.indet, .indet) ⋆
                AcbAt st (ePtr + 136#64) (.indet, .indet) ⋆ cell64 (ePtr + 216#64) 0#64) ⋆ _) mFin)
            have hArrNew := sep_mono (P' := CaExtArrayAt st L.extsPtr cs'.exts)
              (fun m0 hx => caExtArrayAt_append.mpr (by
                have h1 : (CaExtArrayAt st L.extsPtr cs.exts ⋆ CaExtArrayAt st ePtr [eNew]) m0 := by
                  simp only [CaExtArrayAt]; framecalc using hx
                exact h1))
              (by framecalc using hExtOne : ((CaExtArrayAt st L.extsPtr cs.exts ⋆
                CaExtFullAt st ePtr eNew) ⋆ _) mFin)
            have hElenEq : BitVec.ofNat 64 cs.exts.length + 1#64 =
                BitVec.ofNat 64 cs'.exts.length := by
              dsimp only [cs']; simp only [List.length_append, List.length_singleton]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                show (1#64 : BitVec 64).toNat = 1 from rfl]
              rw [Nat.mod_eq_of_lt helenLt, Nat.mod_eq_of_lt (by omega)]
            have hAlenEq : BitVec.ofNat 64 cs.args.length + 1#64 =
                BitVec.ofNat 64 cs'.args.length := by
              dsimp only [cs']; simp only [List.length_append, List.length_singleton]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                show (1#64 : BitVec 64).toNat = 1 from rfl]
              rw [Nat.mod_eq_of_lt halenLt, Nat.mod_eq_of_lt (by omega)]
            rw [hElenEq, hAlenEq] at hArrNew
            have hCtx' := caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := st) (ar := ar1)
              (cs := cs') (R := cell64 idxOut (BitVec.ofNat 64 cs.exts.length) ⋆ R) (m := mFin)
              hwf' (by
                dsimp only [cs'] at hArrNew ⊢
                simp only [List.length_append, List.length_singleton] at hArrNew ⊢
                framecalc using hArrNew)
            exact (hQ 1#64 ar1 cs' cs.exts.length mFin (Or.inr rfl) har1 hEA1 hExt'
              (fun hc e he => by
                simp only [cs', List.mem_append, List.mem_singleton] at he
                rcases he with he | rfl
                · exact hc e he
                · rcases hkind with rfl | rfl | rfl <;> trivial)
              (fun hl hnz e he a hke => by
                simp only [cs', List.mem_append, List.mem_singleton] at he
                rcases he with he | rfl
                · exact hl e he a hke
                · rcases hkind with rfl | rfl | rfl
                  · cases hke
                  · cases hke; exact hnz rfl
                  · cases hke)).1 rfl ⟨eNew, by simp [cs'], rfl⟩ (by framecalc using hCtx')
          · subst h0c; fbranch _hc hbadc
            · obtain ⟨ar2, har2, hEA2, hHdr2⟩ := caCtxCoreAt_retire_slot (m := m2) har1
                (by framecalc using hm2 : (CaCtxCoreAt L ctx st ar1 cs 0 1 ⋆
                  CaFullSlot dstArg ⋆ (cell64 idxOut wOld ⋆ R)) m2)
              have hCtx2 := caCtxCoreAt_merge_arg_slot (m := m2) hAltCap (by framecalc using hHdr2)
              exact (hQ 0#64 ar2 cs 0 m2 (Or.inl rfl) har2 (ArenaState.Extends.trans hEA1 hEA2)
                (CaCtxState.Extends.refl cs) id (fun hl _ => hl)).2 rfl (by framecalc using hCtx2)
            · exact absurd rfl hbadc
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩

end

end LeanQbe.T.Examples.Flint.Proofs

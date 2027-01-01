/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportWpKit
public import LeanQbe.T.Examples.BRep.Proofs.StepImportLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportRealWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportIdxWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGeomWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportPointAxWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proof — `brep_stepimp_parse_ax2` (`StepImportAx2Wp.lean`)

100% Tier-1 full functional WP proof (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for function `22` (`brep_stepimp_parse_ax2`, EXPORT 4) of `BRep/Src/StepImport.lean`.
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
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.StepImpKit
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared Index & `StepImpAx2At` Framing Helpers -/

public theorem si_ent_load_field {entsPtr : BitVec 64} {ents : List StepImpEntModel}
    {m : Mem 64} {i : Nat} (hEnts : StepImpEntsRoAt entsPtr ents m) (hi : i < ents.length) :
    let e := ents[i]'hi
    loadVal m i32 (entsPtr + BitVec.ofNat 64 i * 16) = some (BitVec.ofNat 32 e.entityId) ∧
    loadVal m i32 (entsPtr + BitVec.ofNat 64 i * 16 + 4) = some (BitVec.ofNat 32 e.kind) ∧
    loadVal m i32 (entsPtr + BitVec.ofNat 64 i * 16 + 8) = some (BitVec.ofNat 32 e.payloadOff) ∧
    loadVal m i32 (entsPtr + BitVec.ofNat 64 i * 16 + 12) =
      some (BitVec.ofNat 32 e.payloadLen) := by
  have hMax := hEnts.1
  have hE := hEnts.2 i hi
  have hMul : BitVec.ofNat 64 i * 16 = BitVec.ofNat 64 (16 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, si_bv64_ofNat_toNat (by unfold stepImpMaxEnts at hMax; omega),
      si_bv64_ofNat_toNat (by unfold stepImpMaxEnts at hMax; omega)]
    change (i * 16) % 2 ^ 64 = 16 * i
    rw [Nat.mod_eq_of_lt (by unfold stepImpMaxEnts at hMax; omega), Nat.mul_comm]
  rw [hMul]; exact ⟨hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2⟩

public theorem si_idx_buf_ro {idxPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {R : Mem 64 → Prop}
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) :
    ∀ mR, R mR → StepImpBufAt bufPtr raw mR :=
  fun mR hmR => (hRo mR hmR).2.2.2.2.2.2.2.2.2.1

public theorem si_ro_lift_buf {P R : Mem 64 → Prop} {bufPtr : BitVec 64} {raw : List UInt8}
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR) :
    ∀ m', (P ⋆ R) m' → StepImpBufAt bufPtr raw m' := by
  intro m' hm'; rw [sep_comm] at hm'; obtain ⟨mR, hmR, hEq⟩ := sep_extract_eq2 hm'
  have hb := hRo mR hmR; exact ⟨hb.1, fun i hi => loadVal_frame hEq (hb.2 i hi)⟩

public theorem si_ro_lift_idx {P R : Mem 64 → Prop} {idxPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) :
    ∀ m', (P ⋆ R) m' → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents m' := by
  intro m' hm'
  have hp := stepImpIdxRo_props hm' hRo
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

public theorem si_ent_getD {ents : List StepImpEntModel} {i : Nat} (hi : i < ents.length) :
    ents.getD i default = ents[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

public theorem si_ptr_add_ne_zero {p : BitVec 64} {off : Nat}
    (hoff : 0 < off) (hWrap : p.toNat + off < 2 ^ 64) :
    p + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, si_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt hWrap] at h1
  simp at h1; omega

public theorem si_store_vec3_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {p : BitVec 64} {x y z : Int} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p 24 ⋆ R) m)
    (hk : ∀ m', (StepImpVec3At p { xS6 := x, yS6 := y, zS6 := z } ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm (BitVec.ofInt 64 x)) (Arg.var p)
      (Expr.store (t := i64) (Arg.imm (BitVec.ofInt 64 y)) (Arg.var (p + 8))
        (Expr.store (t := i64) (Arg.imm (BitVec.ofInt 64 z)) (Arg.var (p + 16)) k))) m := by
  rw [region24_split] at hm
  have hm0 : (stepImpSlot64 p ⋆
    (stepImpSlot64 (p + 8#64) ⋆ (stepImpSlot64 (p + 16#64) ⋆ R))) m := by
    rwa [sep_assoc, sep_assoc] at hm
  apply wp_store_slot64 (val := BitVec.ofInt 64 x) hm0; intro m1 hm1
  have hm1' : (stepImpSlot64 (p + 8#64) ⋆ (cell64 p (BitVec.ofInt 64 x) ⋆
      (stepImpSlot64 (p + 16#64) ⋆ R))) m1 := by
    rwa [← sep_assoc, sep_comm (cell64 p _), sep_assoc] at hm1
  apply wp_store_slot64 (val := BitVec.ofInt 64 y) hm1'; intro m2 hm2
  have hm2' : (stepImpSlot64 (p + 16#64) ⋆ ((cell64 p (BitVec.ofInt 64 x) ⋆
      cell64 (p + 8#64) (BitVec.ofInt 64 y)) ⋆ R)) m2 := by
    have h1 : ((cell64 (p + 8#64) (BitVec.ofInt 64 y) ⋆ cell64 p (BitVec.ofInt 64 x)) ⋆
        (stepImpSlot64 (p + 16#64) ⋆ R)) m2 := by rwa [← sep_assoc] at hm2
    rw [sep_comm (cell64 (p + 8#64) _)] at h1
    rw [sep_comm, sep_assoc] at h1
    rwa [sep_comm R] at h1
  apply wp_store_slot64 (val := BitVec.ofInt 64 z) hm2'; intro m3 hm3
  have hm3' : (StepImpVec3At p { xS6 := x, yS6 := y, zS6 := z } ⋆ R) m3 := by
    unfold StepImpVec3At
    rwa [← sep_assoc, sep_comm (cell64 (p + 16#64) _)] at hm3
  exact hk m3 hm3'

private theorem si_region24_to_cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 24 ⋆ R) m) :
    ∃ v0 v1 v2 : BitVec 64,
      (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ R) m := by
  rw [region24_split] at h
  obtain ⟨m0, mR, hu0, hd0, hM0, hMR⟩ := sep_iff.mp h
  obtain ⟨m01, m2, hu1, hd1, hM01, ⟨v2, h2⟩⟩ := sep_iff.mp hM0
  obtain ⟨m00, m1, hu2, hd2, ⟨v0, h0⟩, ⟨v1, h1⟩⟩ := sep_iff.mp hM01
  exact ⟨v0, v1, v2, sep_iff.mpr ⟨m0, mR, hu0, hd0,
    sep_iff.mpr ⟨m01, m2, hu1, hd1, sep_iff.mpr ⟨m00, m1, hu2, hd2, h0, h1⟩, h2⟩, hMR⟩⟩

private theorem si_ax2_of_default_cells {outPtr : BitVec 64} {orig : StepImpVec3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (outPtr + 48#64) 1000000#64 ⋆
          (cell64 (outPtr + 56#64) 0#64 ⋆
           (cell64 (outPtr + 64#64) 0#64 ⋆
            (cell64 (outPtr + 24#64) 0#64 ⋆
             (cell64 (outPtr + 32#64) 0#64 ⋆
              (cell64 (outPtr + 40#64) 1000000#64 ⋆
               (StepImpVec3At outPtr orig ⋆ R))))))) m) :
    (StepImpAx2At outPtr
      { orig := orig, ax := stepImpDefaultAx, refDir := stepImpDefaultRef } ⋆ R) m := by
  have hDefAx : StepImpVec3At (outPtr + 24#64) stepImpDefaultAx =
      (cell64 (outPtr + 24#64) 0#64 ⋆ cell64 (outPtr + 32#64) 0#64 ⋆
       cell64 (outPtr + 40#64) 1000000#64) := by
    funext m'; unfold StepImpVec3At stepImpDefaultAx
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hDefRef : StepImpVec3At (outPtr + 48#64) stepImpDefaultRef =
      (cell64 (outPtr + 48#64) 1000000#64 ⋆ cell64 (outPtr + 56#64) 0#64 ⋆
       cell64 (outPtr + 64#64) 0#64) := by
    funext m'; unfold StepImpVec3At stepImpDefaultRef
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hAx : StepImpAx2At outPtr
      { orig := orig, ax := stepImpDefaultAx, refDir := stepImpDefaultRef } =
      (StepImpVec3At outPtr orig ⋆ StepImpVec3At (outPtr + 24#64) stepImpDefaultAx ⋆
       StepImpVec3At (outPtr + 48#64) stepImpDefaultRef) := rfl
  rw [hAx, hDefAx, hDefRef]
  have hPerm : (cell64 (outPtr + 48#64) 1000000#64 ⋆
      (cell64 (outPtr + 56#64) 0#64 ⋆ (cell64 (outPtr + 64#64) 0#64 ⋆
       (cell64 (outPtr + 24#64) 0#64 ⋆ (cell64 (outPtr + 32#64) 0#64 ⋆
        (cell64 (outPtr + 40#64) 1000000#64 ⋆ (StepImpVec3At outPtr orig ⋆ R))))))) =
      ((StepImpVec3At outPtr orig ⋆
        (cell64 (outPtr + 24#64) 0#64 ⋆ cell64 (outPtr + 32#64) 0#64 ⋆
         cell64 (outPtr + 40#64) 1000000#64) ⋆
        (cell64 (outPtr + 48#64) 1000000#64 ⋆ cell64 (outPtr + 56#64) 0#64 ⋆
         cell64 (outPtr + 64#64) 0#64)) ⋆ R) := by sep_perm!
  exact hPerm ▸ h

private theorem si_ax2_to_r72 {p : BitVec 64} {ax : StepImpAx2Model} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpAx2At p ax ⋆ R) m) : (region p 72 ⋆ R) m :=
  sep_mono (fun _ ha => ax2_to_region72 ha) h

private theorem si_ax2_focus_ax {p : BitVec 64} {ax : StepImpAx2Model} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpAx2At p ax ⋆ R) m) :
    (region (p + 24#64) 24 ⋆ (StepImpVec3At p ax.orig ⋆
      (StepImpVec3At (p + 48#64) ax.refDir ⋆ R))) m := by
  unfold StepImpAx2At at h
  have h1 : (StepImpVec3At p ax.orig ⋆
      (StepImpVec3At (p + 24#64) ax.ax ⋆ (StepImpVec3At (p + 48#64) ax.refDir ⋆ R))) m := by
    rwa [sep_assoc, sep_assoc] at h
  have h2 : (StepImpVec3At (p + 24#64) ax.ax ⋆
      (StepImpVec3At p ax.orig ⋆ (StepImpVec3At (p + 48#64) ax.refDir ⋆ R))) m := by
    rwa [← sep_assoc, sep_comm (StepImpVec3At p _), sep_assoc] at h1
  exact sep_mono (fun _ hv => vec3_to_region24 hv) h2

private theorem si_ax2_unfocus_ax {p : BitVec 64} {v0 v1 v2 : StepImpVec3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpVec3At (p + 24#64) v1 ⋆ (StepImpVec3At p v0 ⋆
      (StepImpVec3At (p + 48#64) v2 ⋆ R))) m) :
    (StepImpAx2At p { orig := v0, ax := v1, refDir := v2 } ⋆ R) m := by
  unfold StepImpAx2At
  rwa [← sep_assoc, sep_comm (StepImpVec3At (p + 24#64) _), sep_assoc, ← sep_assoc,
    ← sep_assoc] at h

private theorem si_ax2_fail_ax {p : BitVec 64} {v0 v2 : StepImpVec3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 24#64) 24 ⋆ (StepImpVec3At p v0 ⋆
      (StepImpVec3At (p + 48#64) v2 ⋆ R))) m) :
    (region p 72 ⋆ R) m := by
  rw [region72_split_ax2]
  have h1 : (region (p + 24#64) 24 ⋆ (region p 24 ⋆ (region (p + 48#64) 24 ⋆ R))) m := by
    refine sep_mono_r ?_ h
    exact fun _ hm1 => sep_mono (fun _ hv => vec3_to_region24 hv)
      (sep_mono_r (fun _ hm2 => sep_mono (fun _ hv => vec3_to_region24 hv) hm2) hm1)
  rwa [← sep_assoc, sep_comm (region (p + 24#64) 24), sep_assoc, ← sep_assoc, ← sep_assoc] at h1

private theorem si_ax2_focus_ref {p : BitVec 64} {ax : StepImpAx2Model} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpAx2At p ax ⋆ R) m) :
    (region (p + 48#64) 24 ⋆ ((StepImpVec3At p ax.orig ⋆
      StepImpVec3At (p + 24#64) ax.ax) ⋆ R)) m := by
  unfold StepImpAx2At at h
  have h1 : (StepImpVec3At (p + 48#64) ax.refDir ⋆
      ((StepImpVec3At p ax.orig ⋆ StepImpVec3At (p + 24#64) ax.ax) ⋆ R)) m := by
    rw [sep_assoc] at h
    rwa [← sep_assoc, sep_comm (StepImpVec3At p _ ⋆ _), sep_assoc] at h
  exact sep_mono (fun _ hv => vec3_to_region24 hv) h1

private theorem si_ax2_unfocus_ref {p : BitVec 64} {v0 v1 v2 : StepImpVec3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpVec3At (p + 48#64) v2 ⋆ ((StepImpVec3At p v0 ⋆
      StepImpVec3At (p + 24#64) v1) ⋆ R)) m) :
    (StepImpAx2At p { orig := v0, ax := v1, refDir := v2 } ⋆ R) m := by
  unfold StepImpAx2At
  rwa [← sep_assoc, sep_comm (StepImpVec3At (p + 48#64) _)] at h

private theorem si_ax2_fail_ref {p : BitVec 64} {v0 v1 : StepImpVec3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 48#64) 24 ⋆ ((StepImpVec3At p v0 ⋆
      StepImpVec3At (p + 24#64) v1) ⋆ R)) m) :
    (region p 72 ⋆ R) m := by
  rw [region72_split_ax2]
  have h1 : (region (p + 48#64) 24 ⋆ ((region p 24 ⋆ region (p + 24#64) 24) ⋆ R)) m := by
    refine sep_mono_r ?_ h
    exact fun _ hm1 => sep_mono (fun _ hv =>
      sep_mono (fun _ ha => vec3_to_region24 ha)
        (sep_mono_r (fun _ hb => vec3_to_region24 hb) hv)) hm1
  rwa [← sep_assoc, sep_comm (region (p + 48#64) 24)] at h1

/-! ## 2. Modular Pure Helpers & Optional-Direction WP Lemmas -/

private noncomputable def siAx2OptDir (raw : List UInt8) (ents : List StepImpEntModel)
    (defV : StepImpVec3Model) (pos : Nat) : Option (StepImpVec3Model × Nat) :=
  if stepImpByteAt raw pos == 36 then some (defV, pos + 1)
  else do
    let (dId, pD) ← stepImpParseRef raw pos
    let dI ← stepImpFindEntity ents dId
    let dEnt := ents.getD dI default
    if dEnt.kind != stepImpKDirection then none
    let v ← stepImpParsePoint3Pure raw dEnt.payloadOff
    some (v, pD)

private noncomputable def siAx2RefTail (raw : List UInt8) (ents : List StepImpEntModel)
    (orig ax : StepImpVec3Model) (p5 : Nat) : Option StepImpAx2Model := do
  let p6 ← stepImpSkipWs raw p5
  if p6 ≥ raw.length then none
  if stepImpByteAt raw p6 == 41 then
    some { orig := orig, ax := ax, refDir := stepImpDefaultRef }
  else
    let p7 ← stepImpMatchChunk raw p6 44 1
    let p8 ← stepImpSkipWs raw p7
    if p8 ≥ raw.length then none
    let (refDir, p9) ← siAx2OptDir raw ents stepImpDefaultRef p8
    let p10 ← stepImpSkipWs raw p9
    let _ ← stepImpMatchChunk raw p10 41 1
    some { orig := orig, ax := ax, refDir := refDir }

private noncomputable def siAx2AxTail (raw : List UInt8) (ents : List StepImpEntModel)
    (orig : StepImpVec3Model) (p1 : Nat) : Option StepImpAx2Model := do
  let p2 ← stepImpSkipWs raw p1
  if p2 ≥ raw.length then none
  if stepImpByteAt raw p2 == 41 then
    some { orig := orig, ax := stepImpDefaultAx, refDir := stepImpDefaultRef }
  else
    let p3 ← stepImpMatchChunk raw p2 44 1
    let p4 ← stepImpSkipWs raw p3
    if p4 ≥ raw.length then none
    let (ax, p5) ← siAx2OptDir raw ents stepImpDefaultAx p4
    siAx2RefTail raw ents orig ax p5

private theorem si_parseAx2Pure_eq {raw : List UInt8} {ents : List StepImpEntModel} {eid : Nat}
    (hMax : raw.length ≤ stepImpMaxLen) (hEntMax : ents.length ≤ stepImpMaxEnts) :
    stepImpParseAx2Pure raw ents eid = (do
      let ei ← stepImpFindEntity ents eid
      let ent := ents.getD ei default
      if ent.kind != stepImpKAxis2Placement3D then none
      let p0 ← stepImpSkipOpenName raw ent.payloadOff
      let (locId, p1) ← stepImpParseRef raw p0
      let locI ← stepImpFindEntity ents locId
      let locEnt := ents.getD locI default
      if locEnt.kind != stepImpKCartesianPoint then none
      let orig ← stepImpParsePoint3Pure raw locEnt.payloadOff
      siAx2AxTail raw ents orig p1) := by
  have hOptBind : ∀ {α : Type} (defV : StepImpVec3Model) (pos : Nat)
      (k : StepImpVec3Model × Nat → Option α),
      (siAx2OptDir raw ents defV pos >>= k) =
      (if stepImpByteAt raw pos == 36 then k (defV, pos + 1)
       else do
         let (dId, pD) ← stepImpParseRef raw pos
         let dI ← stepImpFindEntity ents dId
         let dEnt := ents.getD dI default
         if dEnt.kind != stepImpKDirection then none
         let v ← stepImpParsePoint3Pure raw dEnt.payloadOff
         k (v, pD)) := by
    intro α defV pos k
    unfold siAx2OptDir
    by_cases h36 : (stepImpByteAt raw pos == 36) = true
    · simp [h36]
    · simp only [Bool.eq_false_iff.mpr h36, Bool.false_eq_true, ↓reduceIte]
      cases hR : stepImpParseRef raw pos with
      | none => rfl
      | some pr =>
        simp only [bind, Option.bind]
        cases hI : stepImpFindEntity ents pr.1 with
        | none => rfl
        | some dI =>
          by_cases hK : ((ents.getD dI default).kind != stepImpKDirection) = true
          · simp only [hK, ↓reduceIte]
          · simp only [Bool.eq_false_iff.mpr hK, Bool.false_eq_true, ↓reduceIte]
            cases stepImpParsePoint3Pure raw (ents.getD dI default).payloadOff <;> rfl
  have hRefEq : ∀ orig ax p5,
      (do
        let p6 ← stepImpSkipWs raw p5
        if p6 ≥ raw.length then none
        if stepImpByteAt raw p6 == 41 then
          some { orig := orig, ax := ax, refDir := stepImpDefaultRef }
        else
          let p7 ← stepImpMatchChunk raw p6 44 1
          let p8 ← stepImpSkipWs raw p7
          if p8 ≥ raw.length then none
          let (refDir, p9) ←
            if stepImpByteAt raw p8 == 36 then some (stepImpDefaultRef, p8 + 1)
            else do
              let (rId, pR) ← stepImpParseRef raw p8
              let rI ← stepImpFindEntity ents rId
              let rEnt := ents.getD rI default
              if rEnt.kind != stepImpKDirection then none
              let v ← stepImpParsePoint3Pure raw rEnt.payloadOff
              some (v, pR)
          let p10 ← stepImpSkipWs raw p9
          let _ ← stepImpMatchChunk raw p10 41 1
          some { orig := orig, ax := ax, refDir := refDir }) =
      siAx2RefTail raw ents orig ax p5 := by
    intro orig ax p5
    unfold siAx2RefTail
    cases stepImpSkipWs raw p5 with
    | none => rfl
    | some p6 =>
      dsimp only [bind, Option.bind]; split
      · rfl
      · split
        · rfl
        · cases stepImpMatchChunk raw p6 44 1 with
          | none => rfl
          | some p7 =>
            dsimp only [bind, Option.bind]
            cases stepImpSkipWs raw p7 with
            | none => rfl
            | some p8 =>
              dsimp only [bind, Option.bind]; split
              · rfl
              · have hB := hOptBind stepImpDefaultRef p8 (fun pr => do
                    let p10 ← stepImpSkipWs raw pr.2
                    let _ ← stepImpMatchChunk raw p10 41 1
                    some ({ orig := orig, ax := ax, refDir := pr.1 } : StepImpAx2Model))
                exact hB.symm
  unfold stepImpParseAx2Pure
  simp only [show ¬ (raw.length > stepImpMaxLen) by omega,
    show ¬ (ents.length > stepImpMaxEnts) by omega, decide_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte]
  unfold siAx2AxTail
  cases stepImpFindEntity ents eid with
  | none => rfl
  | some ei =>
    dsimp only [bind, Option.bind]; split
    · rfl
    · cases stepImpSkipOpenName raw (ents.getD ei default).payloadOff with
      | none => rfl
      | some p0 =>
        dsimp only [bind, Option.bind]
        cases stepImpParseRef raw p0 with
        | none => rfl
        | some lp =>
          dsimp only [bind, Option.bind]
          cases stepImpFindEntity ents lp.1 with
          | none => rfl
          | some locI =>
            dsimp only [bind, Option.bind]; split
            · rfl
            · cases stepImpParsePoint3Pure raw (ents.getD locI default).payloadOff with
              | none => rfl
              | some orig =>
                dsimp only [bind, Option.bind]
                cases stepImpSkipWs raw lp.2 with
                | none => rfl
                | some p2 =>
                  dsimp only [bind, Option.bind]; split
                  · rfl
                  · split
                    · rfl
                    · cases stepImpMatchChunk raw p2 44 1 with
                      | none => rfl
                      | some p3 =>
                        dsimp only [bind, Option.bind]
                        cases stepImpSkipWs raw p3 with
                        | none => rfl
                        | some p4 =>
                          dsimp only [bind, Option.bind]; split
                          · rfl
                          · have hB := hOptBind stepImpDefaultAx p4 (fun pr =>
                              siAx2RefTail raw ents orig pr.1 pr.2)
                            refine Eq.trans ?_ hB.symm
                            by_cases h36 : (stepImpByteAt raw p4 == 36) = true
                            · simp only [h36, ↓reduceIte]; exact hRefEq _ _ _
                            · simp only [Bool.eq_false_iff.mpr h36, Bool.false_eq_true, ↓reduceIte,
                                bind, Option.bind]
                              cases stepImpParseRef raw p4 with
                              | none => rfl
                              | some ap =>
                                dsimp only
                                cases stepImpFindEntity ents ap.1 with
                                | none => rfl
                                | some axI =>
                                  dsimp only; split
                                  · rfl
                                  · cases stepImpParsePoint3Pure raw
                                      (ents.getD axI default).payloadOff with
                                    | none => rfl
                                    | some v => exact hRefEq orig v ap.2

/-- Shared WP lemma for the `if (buf[pos] == '$') pos+1 else parse_ref + DIRECTION` block
used for both `out->ax` (`vecOff = 24`) and `out->ref_dir` (`vecOff = 48`). -/
private theorem wp_ax2_opt_dir {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {bufPtr entsPtr outPtr vecOff : BitVec 64} {raw : List UInt8}
    {ents : List StepImpEntModel} {p : Nat} {defV : StepImpVec3Model}
    {Rest : Mem 64 → Prop} {m : Mem 64} {J : Cont [i64]}
    {hEq36 hEq0 hEqErr hNeDir hNeOk : Ty.bool = i64.mask}
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec)
    (hBufNe : bufPtr ≠ 0#64) (hVecNe : outPtr + vecOff ≠ 0#64)
    (hMax : raw.length ≤ stepImpMaxLen) (hEntMax : ents.length ≤ stepImpMaxEnts)
    (hPlt : p < raw.length) (hBufM : StepImpBufAt bufPtr raw m)
    (hEntsM : StepImpEntsRoAt entsPtr ents m)
    (hRoRest : ∀ mR, Rest mR → StepImpBufAt bufPtr raw mR)
    (hmDef : (StepImpVec3At (outPtr + vecOff) defV ⋆ Rest) m)
    (hCont : match siAx2OptDir raw ents defV p with
      | none =>
        ∀ m', (region (outPtr + vecOff) 24 ⋆ Rest) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some (v, pNext) =>
        ∀ m', pNext ≤ raw.length → (StepImpVec3At (outPtr + vecOff) v ⋆ Rest) m' →
          J (BitVec.ofNat 64 pNext, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 p), ())) fun pB =>
      Expr.load (t := i8) (Arg.var pB.1) fun ld =>
      Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ld, ())) fun z =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool hEq36)
        (Arg.var z.1, Arg.imm 36, ())) fun c36 =>
      Expr.jnz (Arg.var c36.1)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var (BitVec.ofNat 64 p), Arg.imm 1, ())) fun p1 =>
          Expr.jump J (Arg.var p1.1, ()))
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var (BitVec.ofNat 64 p), ())
          fun rf =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool hEq0)
          (Arg.var rf.1, Arg.imm 0, ())) fun c0 =>
        Expr.jnz (Arg.var c0.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
            (Arg.var rf.1, Arg.imm 0xFFFFFFFF#64, ())) fun dId =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
            (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 ents.length), Arg.var dId.1, ())
            fun di =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool hEqErr)
            (Arg.var di.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cE =>
          Expr.jnz (Arg.var cE.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
              (Arg.var di.1, Arg.imm 16, ())) fun off16 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var entsPtr, Arg.var off16.1, ())) fun ePtr =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var ePtr.1, Arg.imm 4, ())) fun kPtr =>
            Expr.load (t := i32) (Arg.var kPtr.1) fun kLd =>
            Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool hNeDir)
              (Arg.var kLd, Arg.imm 3, ())) fun cK =>
            Expr.jnz (Arg.var cK.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                (Arg.var di.1, Arg.imm 16, ())) fun off16b =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var entsPtr, Arg.var off16b.1, ())) fun ePtr2 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var ePtr2.1, Arg.imm 8, ())) fun poPtr =>
              Expr.load (t := i32) (Arg.var poPtr.1) fun poLd =>
              Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var poLd, ())) fun po64 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var outPtr, Arg.imm vecOff, ())) fun vPtr =>
              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_point3"
                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var po64.1,
                 Arg.var vPtr.1, ()) fun rc =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool hNeOk)
                (Arg.var rc.1, Arg.imm 1, ())) fun cRc =>
              Expr.jnz (Arg.var cRc.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
                  (Arg.var rf.1, Arg.imm 32, ())) fun pNext =>
                  Expr.jump J (Arg.var pNext.1, ()))))))) m := by
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  have hPnat : (BitVec.ofNat 64 p).toNat = p := si_bv64_ofNat_toNat (by omega)
  have hPne := si_bv64_ofNat_ne_err (Nat.le_of_lt hPlt) hMax
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_buf_byte hBufM (by rw [hPnat]; exact hPlt)
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h36 : stepImpByteAt raw p = 36 := by
        have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 36)
        rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)] at h; exact h
      have hPp1 : BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [si_bv64_add1 (by rw [hPnat]; omega), hPnat, si_bv64_ofNat_toNat (by omega)]
      rw [hPp1]
      have hSome : siAx2OptDir raw ents defV p = some (defV, p + 1) := by
        simp [siAx2OptDir, h36]
      rw [hSome] at hCont
      exact hCont m (by omega) hmDef
    · ftactic =>
      have hNe36 : stepImpByteAt raw p ≠ 36 := by
        intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 36)
        apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)]; exact heq
      apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
        (posBv := BitVec.ofNat 64 p) (Or.inr (by rw [hPnat]; omega))
      dsimp only [Arg.val]; simp only [hPne, ↓reduceIte]; rw [hPnat]
      cases hRf : stepImpParseRef raw p with
      | none =>
        simp only [stepImpOptRefBv]
        sym => fsteps_nogrp; ftactic =>
        have hNone : siAx2OptDir raw ents defV p = none := by simp [siAx2OptDir, hNe36, hRf]
        rw [hNone] at hCont
        exact hCont m (sep_mono (fun _ hv => vec3_to_region24 hv) hmDef)
      | some dPair =>
        rcases dPair with ⟨dId, pD⟩
        simp only [stepImpOptRefBv]
        have hDb := si_parseRef_bounds (Nat.le_of_lt hPlt) hRf
        have hDNe := si_optRef_ne_zero (en := pD) hDb.1 hDb.2.1
        have hDLo := si_bv64_pack32_lo (en := pD) hDb.2.1
        have hDHi := si_bv64_pack32_shr (en := pD) (id := dId)
          (by unfold stepImpMaxLen at hMax; omega) hDb.2.1
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_stepimp_find_entity hFind hNEq hEntsM
        dsimp only [Arg.val]; rw [hDLo]
        cases hDI : stepImpFindEntity ents dId with
        | none =>
          simp only [stepImpOptOffBv, stepImpErr]
          sym => fsteps_nogrp; ftactic =>
          have hNone : siAx2OptDir raw ents defV p = none := by simp [siAx2OptDir, hNe36, hRf, hDI]
          rw [hNone] at hCont
          exact hCont m (sep_mono (fun _ hv => vec3_to_region24 hv) hmDef)
        | some dI =>
          simp only [stepImpOptOffBv]
          have hDLt := si_findEntity_lt hDI
          have hDIdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hDLt)
            (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
          have hDFld := si_ent_load_field hEntsM hDLt
          have hDInfo := hEntsM.2 dI hDLt
          sym => fsteps_nogrp; ftactic =>
          refine ⟨BitVec.ofNat 32 (ents[dI]'hDLt).kind, hDFld.2.1, ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hNeD : (ents[dI]'hDLt).kind ≠ stepImpKDirection := by
                intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
              have hNone : siAx2OptDir raw ents defV p = none := by
                unfold siAx2OptDir
                simp only [beq_eq_false_iff_ne.mpr hNe36, Bool.false_eq_true, ↓reduceIte,
                  hRf, hDI, bind, Option.bind, si_ent_getD hDLt, bne_iff_ne, eq_true hNeD]
              rw [hNone] at hCont
              exact hCont m (sep_mono (fun _ hv => vec3_to_region24 hv) hmDef)
            · ftactic =>
              have hEqD : (ents[dI]'hDLt).kind = stepImpKDirection := by
                have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDInfo.2.1] at h; exact h
              refine ⟨BitVec.ofNat 32 (ents[dI]'hDLt).payloadOff, hDFld.2.2.1, ?_⟩
              have hDOffNat : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (ents[dI]'hDLt).payloadOff)).toNat =
                  (ents[dI]'hDLt).payloadOff := by
                rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDInfo.2.2.1]
              apply wp_call_stepimp_parse_point3 hPt3 hBufNe hVecNe hLenEq hMax
                (sep_mono (fun _ hv => vec3_to_region24 hv) hmDef) hRoRest
              · intro hVN m1 hm1
                dsimp only [Arg.val] at hVN; rw [hDOffNat] at hVN
                dsimp only [stepImpErrSyntaxRc]
                sym => fsteps_nogrp; ftactic =>
                have hNone : siAx2OptDir raw ents defV p = none := by
                  unfold siAx2OptDir
                  simp only [beq_eq_false_iff_ne.mpr hNe36, Bool.false_eq_true, ↓reduceIte,
                    hRf, hDI, bind, Option.bind, si_ent_getD hDLt, hEqD,
                    bne_self_eq_false, hVN]
                rw [hNone] at hCont
                exact hCont m1 hm1
              · intro v hVS m1 hm1
                dsimp only [Arg.val] at hVS; rw [hDOffNat] at hVS
                dsimp only [stepImpOkRc]
                sym => fsteps_nogrp; ftactic =>
                have hEqP : ((BitVec.ofNat 64 pD <<< (32 : Nat)) |||
                    BitVec.ofNat 64 dId) >>> (32 : BitVec 64) = BitVec.ofNat 64 pD := by
                  apply BitVec.eq_of_toNat_eq
                  rw [show (32 : BitVec 64) = 32#64 from rfl, hDHi,
                    si_bv64_ofNat_toNat (by omega)]
                change J (((BitVec.ofNat 64 pD <<< (32 : Nat)) |||
                    BitVec.ofNat 64 dId) >>> (32 : BitVec 64), ()) m1
                rw [hEqP]
                have hSome : siAx2OptDir raw ents defV p = some (v, pD) := by
                  unfold siAx2OptDir
                  simp only [beq_eq_false_iff_ne.mpr hNe36, Bool.false_eq_true, ↓reduceIte,
                    hRf, hDI, bind, Option.bind, si_ent_getD hDLt, hEqD,
                    bne_self_eq_false, hVS]
                rw [hSome] at hCont
                exact hCont m1 hDb.2.2.2 hm1

/-- Helper for the `ref_dir` + closing `')'` tail of `brep_stepimp_parse_ax2`. -/
private theorem wp_ax2_ref_tail {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {idxPtr bufPtr entsPtr outPtr p5Bv : BitVec 64} {raw : List UInt8}
    {ents : List StepImpEntModel} {orig ax : StepImpVec3Model}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : Ty.bool = i64.mask}
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hOut48Ne : outPtr + 48#64 ≠ 0#64) (h5le : p5Bv.toNat ≤ raw.length)
    (hm4 : (StepImpAx2At outPtr
      { orig := orig, ax := ax, refDir := stepImpDefaultRef } ⋆ R) m4)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hPost : match siAx2RefTail raw ents orig ax p5Bv.toNat with
      | none => ∀ m', (region outPtr 72 ⋆ R) m' → Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ax2 => ∀ m', (StepImpAx2At outPtr ax2 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p5Bv, ()) fun r6 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (Arg.var r6.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h2)
          (Arg.var r6.1, Arg.var (BitVec.ofNat 64 raw.length), ())) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var bufPtr, Arg.var r6.1, ())) fun bp6 =>
          Expr.load (t := i8) (Arg.var bp6.1) fun ld6 =>
          Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ld6, ())) fun z6 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
            (Arg.var z6.1, Arg.imm 41, ())) fun c3 =>
          Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 1, ()))
            (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r6.1,
               Arg.imm 44, Arg.imm 1, ()) fun r7 =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r7.1, ()) fun r8 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
              (Arg.var r8.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c4 =>
            Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h5)
                (Arg.var r8.1, Arg.var (BitVec.ofNat 64 raw.length), ())) fun c5 =>
              Expr.jnz (Arg.var c5.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun p9 =>
                    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                      (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p9.1, ())
                      fun r10 =>
                    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                      "brep_stepimp_match_chunk"
                      (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r10.1,
                       Arg.imm 41, Arg.imm 1, ()) fun r11 =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h6)
                      (Arg.var r11.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c6 =>
                    Expr.jnz (Arg.var c6.1) (Expr.ret (Arg.imm 6, ())) (Expr.ret (Arg.imm 1, ())))
                    Blocks.nil)
                  fun Js =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var bufPtr, Arg.var r8.1, ())) fun pB =>
                  Expr.load (t := i8) (Arg.var pB.1) fun ld =>
                  Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ld, ())) fun z =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h7)
                    (Arg.var z.1, Arg.imm 36, ())) fun c36 =>
                  Expr.jnz (Arg.var c36.1)
                    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                      (Arg.var r8.1, Arg.imm 1, ())) fun p1 =>
                      Expr.jump Js.1 (Arg.var p1.1, ()))
                    (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
                      (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r8.1, ())
                      fun rf =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h8)
                      (Arg.var rf.1, Arg.imm 0, ())) fun c0 =>
                    Expr.jnz (Arg.var c0.1) (Expr.ret (Arg.imm 6, ()))
                      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
                        (Arg.var rf.1, Arg.imm 0xFFFFFFFF#64, ())) fun dId =>
                      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
                        (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 ents.length), Arg.var dId.1, ())
                        fun di =>
                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h9)
                        (Arg.var di.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cE =>
                      Expr.jnz (Arg.var cE.1) (Expr.ret (Arg.imm 6, ()))
                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                          (Arg.var di.1, Arg.imm 16, ())) fun off16 =>
                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var entsPtr, Arg.var off16.1, ())) fun ePtr =>
                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var ePtr.1, Arg.imm 4, ())) fun kPtr =>
                        Expr.load (t := i32) (Arg.var kPtr.1) fun kLd =>
                        Expr.let_ (Op.mk (sig := [i32, i32])
                          (OpCode.cmp CmpOp.ne i32 Ty.bool h10)
                          (Arg.var kLd, Arg.imm 3, ())) fun cK =>
                        Expr.jnz (Arg.var cK.1) (Expr.ret (Arg.imm 6, ()))
                          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                            (Arg.var di.1, Arg.imm 16, ())) fun off16b =>
                          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                            (Arg.var entsPtr, Arg.var off16b.1, ())) fun ePtr2 =>
                          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                            (Arg.var ePtr2.1, Arg.imm 8, ())) fun poPtr =>
                          Expr.load (t := i32) (Arg.var poPtr.1) fun poLd =>
                          Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64)
                            (Arg.var poLd, ())) fun po64 =>
                          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                            (Arg.var outPtr, Arg.imm 48, ())) fun vPtr =>
                          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                            "brep_stepimp_parse_point3"
                            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length),
                             Arg.var po64.1, Arg.var vPtr.1, ()) fun rc =>
                          Expr.let_ (Op.mk (sig := [i64, i64])
                            (OpCode.cmp CmpOp.ne i64 Ty.bool h11)
                            (Arg.var rc.1, Arg.imm 1, ())) fun cRc =>
                          Expr.jnz (Arg.var cRc.1) (Expr.ret (Arg.imm 6, ()))
                            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
                              (Arg.var rf.1, Arg.imm 32, ())) fun pNext =>
                              Expr.jump Js.1 (Arg.var pNext.1, ())))))))))))) m4 := by
  have hP4 := stepImpIdxRo_props hm4 hRo
  rcases hP4 with ⟨_, hBufNe, _, hMax, hEntMax, _, _, _, _, hBuf4, hEnts4, _⟩
  have hLt64 := si_maxLen_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have h5ne := si_bv64_ne_err h5le hMax
  apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf4 (posBv := p5Bv) (Or.inr h5le)
  dsimp only [Arg.val]; simp only [h5ne, ↓reduceIte]
  cases h6 : stepImpSkipWs raw p5Bv.toNat with
  | none =>
    simp only [stepImpOptOffBv, stepImpErr]
    sym => fsteps_nogrp; ftactic =>
    unfold siAx2RefTail at hPost; simp only [h6, bind, Option.bind] at hPost
    exact hPost m4 (si_ax2_to_r72 hm4)
  | some p6 =>
    simp only [stepImpOptOffBv]
    have h6b := si_skipWs_bounds h5le h6
    have h6ne := si_bv64_ofNat_ne_err h6b.2 hMax
    have h6nat := si_bv64_ofNat_toNat (n := p6) (by omega)
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hGe : p6 ≥ raw.length := by rw [← h6nat, ← hLenEq]; c0_grind
        unfold siAx2RefTail at hPost
        simp only [h6, bind, Option.bind, hGe, ↓reduceIte] at hPost
        exact hPost m4 (si_ax2_to_r72 hm4)
      · ftactic =>
        have h6lt : p6 < raw.length := by rw [← h6nat, ← hLenEq]; c0_grind
        apply wp_load_buf_byte hBuf4 (by rw [h6nat]; exact h6lt)
        sym =>
          fsteps_nogrp
          · ftactic =>
            have h41 : stepImpByteAt raw p6 = 41 := by
              have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 41)
              rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)] at h; exact h
            unfold siAx2RefTail at hPost
            simp only [h6, bind, Option.bind, show ¬ (p6 ≥ raw.length) by omega,
              ↓reduceIte, h41, beq_self_eq_true] at hPost
            exact hPost m4 hm4
          · ftactic =>
            have hNe41 : stepImpByteAt raw p6 ≠ 41 := by
              intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 41)
              apply BitVec.eq_of_toNat_eq
              rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)]; exact heq
            apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf4 (posBv := BitVec.ofNat 64 p6)
            dsimp only [Arg.val]; simp only [h6ne, ↓reduceIte]; rw [h6nat]
            simp only [show (44 : BitVec 64).toNat = 44 from rfl,
              show (1 : BitVec 64).toNat = 1 from rfl]
            cases h7 : stepImpMatchChunk raw p6 44 1 with
            | none =>
              simp only [stepImpOptOffBv]
              apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf4 (Or.inl rfl)
              dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
              sym => fsteps_nogrp; ftactic =>
              unfold siAx2RefTail at hPost
              simp only [h6, bind, Option.bind, show ¬ (p6 ≥ raw.length) by omega,
                ↓reduceIte, beq_eq_false_iff_ne.mpr hNe41, Bool.false_eq_true, h7] at hPost
              exact hPost m4 (si_ax2_to_r72 hm4)
            | some p7 =>
              simp only [stepImpOptOffBv]
              have h7b := si_matchChunk_bounds h7
              have h7ne := si_bv64_ofNat_ne_err h7b.2 hMax
              have h7nat := si_bv64_ofNat_toNat (n := p7) (by omega)
              apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf4
                (posBv := BitVec.ofNat 64 p7) (Or.inr (by rw [h7nat]; exact h7b.2))
              dsimp only [Arg.val]; simp only [h7ne, ↓reduceIte]; rw [h7nat]
              cases h8 : stepImpSkipWs raw p7 with
              | none =>
                simp only [stepImpOptOffBv, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                unfold siAx2RefTail at hPost
                simp only [h6, bind, Option.bind, show ¬ (p6 ≥ raw.length) by omega,
                  ↓reduceIte, beq_eq_false_iff_ne.mpr hNe41, Bool.false_eq_true, h7, h8] at hPost
                exact hPost m4 (si_ax2_to_r72 hm4)
              | some p8 =>
                simp only [stepImpOptOffBv]
                have h8b := si_skipWs_bounds h7b.2 h8
                have h8ne := si_bv64_ofNat_ne_err h8b.2 hMax
                have h8nat := si_bv64_ofNat_toNat (n := p8) (by omega)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hGe : p8 ≥ raw.length := by rw [← h8nat, ← hLenEq]; c0_grind
                    unfold siAx2RefTail at hPost
                    simp only [h6, bind, Option.bind, show ¬ (p6 ≥ raw.length) by omega,
                      ↓reduceIte, beq_eq_false_iff_ne.mpr hNe41, Bool.false_eq_true,
                      h7, h8, hGe] at hPost
                    exact hPost m4 (si_ax2_to_r72 hm4)
                  · ftactic =>
                    have h8lt : p8 < raw.length := by rw [← h8nat, ← hLenEq]; c0_grind
                    have hTailUnf : siAx2RefTail raw ents orig ax p5Bv.toNat = (do
                        let (refDir, p9) ← siAx2OptDir raw ents stepImpDefaultRef p8
                        let p10 ← stepImpSkipWs raw p9
                        let _ ← stepImpMatchChunk raw p10 41 1
                        some { orig := orig, ax := ax, refDir := refDir }) := by
                      unfold siAx2RefTail
                      simp only [h6, bind, Option.bind, show ¬ (p6 ≥ raw.length) by omega,
                        ↓reduceIte, beq_eq_false_iff_ne.mpr hNe41, Bool.false_eq_true,
                        h7, h8, show ¬ (p8 ≥ raw.length) by omega]
                    apply wp_join_group (ts := [i64])
                      (P := fun (p9Bv, ()) m5 =>
                        ∃ refDir, p9Bv.toNat ≤ raw.length ∧
                          siAx2OptDir raw ents stepImpDefaultRef p8 = some (refDir, p9Bv.toNat) ∧
                          (StepImpAx2At outPtr
                            { orig := orig, ax := ax, refDir := refDir } ⋆ R) m5)
                    · rintro _ ⟨p9Bv, ⟨⟩⟩ m5 ⟨refDir, h9le, hRefEq, hm5⟩
                      have hBuf5 := (stepImpIdxRo_props hm5 hRo).2.2.2.2.2.2.2.2.2.1
                      have h9ne := si_bv64_ne_err h9le hMax
                      apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf5 (posBv :=
                        p9Bv) (Or.inr h9le)
                      dsimp only [Arg.val]; simp only [h9ne, ↓reduceIte]
                      cases h10 : stepImpSkipWs raw p9Bv.toNat with
                      | none =>
                        simp only [stepImpOptOffBv]
                        apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf5 (posBv := stepImpErr)
                        dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                        sym => fsteps_nogrp; ftactic =>
                        rw [hTailUnf] at hPost
                        simp only [hRefEq, bind, Option.bind, h10] at hPost
                        exact hPost m5 (si_ax2_to_r72 hm5)
                      | some p10 =>
                        simp only [stepImpOptOffBv]
                        have h10b := si_skipWs_bounds h9le h10
                        have h10ne := si_bv64_ofNat_ne_err h10b.2 hMax
                        have h10nat := si_bv64_ofNat_toNat (n := p10) (by omega)
                        apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf5
                          (posBv := BitVec.ofNat 64 p10)
                        dsimp only [Arg.val]; simp only [h10ne, ↓reduceIte]; rw [h10nat]
                        simp only [show (41 : BitVec 64).toNat = 41 from rfl,
                          show (1 : BitVec 64).toNat = 1 from rfl]
                        cases h11 : stepImpMatchChunk raw p10 41 1 with
                        | none =>
                          simp only [stepImpOptOffBv, stepImpErr]
                          sym => fsteps_nogrp; ftactic =>
                          rw [hTailUnf] at hPost
                          simp only [hRefEq, bind, Option.bind, h10, h11] at hPost
                          exact hPost m5 (si_ax2_to_r72 hm5)
                        | some p11 =>
                          simp only [stepImpOptOffBv]
                          have h11b := si_matchChunk_bounds h11
                          have h11ne := si_bv64_ofNat_ne_err h11b.2 hMax
                          sym => fsteps_nogrp; ftactic =>
                          rw [hTailUnf] at hPost
                          simp only [hRefEq, bind, Option.bind, h10, h11] at hPost
                          exact hPost m5 hm5
                    · intro Jp9 hJp9
                      have hm4Focus : (StepImpVec3At (outPtr + 48#64) stepImpDefaultRef ⋆
                          ((StepImpVec3At outPtr orig ⋆ StepImpVec3At (outPtr + 24#64) ax) ⋆
                            R)) m4 := by
                        unfold StepImpAx2At at hm4
                        rw [sep_assoc] at hm4
                        rwa [← sep_assoc, sep_comm (StepImpVec3At outPtr _ ⋆ _), sep_assoc] at hm4
                      exact wp_ax2_opt_dir hFind hParseRef hPt3 hBufNe hOut48Ne hMax hEntMax
                        h8lt hBuf4 hEnts4 (si_ro_lift_buf (si_idx_buf_ro hRo)) hm4Focus
                        (by
                          cases hOpt : siAx2OptDir raw ents stepImpDefaultRef p8 with
                          | none =>
                            intro m' hm'
                            rw [hTailUnf] at hPost; simp only [hOpt, bind, Option.bind] at hPost
                            exact hPost m' (si_ax2_fail_ref hm')
                          | some pr =>
                            intro m' h9le hm'
                            exact hJp9 (BitVec.ofNat 64 pr.2, ()) m' ⟨pr.1,
                              by rw [si_bv64_ofNat_toNat (by omega)]; exact h9le,
                              by rw [si_bv64_ofNat_toNat (by omega)]; exact hOpt,
                              si_ax2_unfocus_ref hm'⟩)

#assert_std3 si_idx_buf_ro
#assert_std3 si_ro_lift_buf
#assert_std3 si_ro_lift_idx
#assert_std3 si_ent_getD
#assert_std3 si_ent_load_field
#assert_std3 si_ptr_add_ne_zero
#assert_std3 si_store_vec3_imm

/-! ## 3. Function 22 (`brep_stepimp_parse_ax2_wp`, EXPORT 4) -/

/-- 22. [EXPORT 4] `brep_stepimp_parse_ax2_wp` -/
public theorem brep_stepimp_parse_ax2_wp (Γ : Env)
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec) :
    ∀ xs m Q X, brepStepimpParseAx2Spec xs m Q X →
      Func.wp Γ brep_stepimp_parse_ax2.body xs m Q X := by
  dsimp [brep_stepimp_parse_ax2]
  rintro ⟨idxPtr, eidBv, outPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_stepimp_parse_ax2_body
  rcases hPre with ⟨hBad, hQ⟩ | ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hOutWrap, hm, hRo, hPost⟩
  · sym =>
      fsteps_nogrp
      all_goals (ftactic =>
        first
        | exact hQ
        | (exfalso; rcases hBad with h | h
           · exact (by assumption : idxPtr ≠ 0) h
           · exact (by assumption : outPtr ≠ 0) h))
  · have hP := stepImpIdxRo_props hm hRo
    rcases hP with ⟨hIdxNe, hBufNe, hEntsNe, hMax, hEntMax, hL0, hL8, hL16, hL24, hBufM, hEntsM,
      hSl⟩
    have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
    have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
    have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
    have hOut24Ne : outPtr + 24#64 ≠ 0#64 := si_ptr_add_ne_zero (by decide) (by omega)
    have hOut48Ne : outPtr + 48#64 ≠ 0#64 := si_ptr_add_ne_zero (by decide) (by omega)
    have hPureUnf := si_parseAx2Pure_eq (eid := eidBv.toNat) hMax hEntMax
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_ro64 hL0
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_ro64 hL16
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_ro64 hL8
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; unfold stepImpMaxLen at hMax; rw [hLenEq] at *; c0_grind
      ftactic =>
    apply wp_load_ro64 hL24
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; unfold stepImpMaxEnts at hEntMax; rw [hNEq] at *; c0_grind
      ftactic =>
    apply wp_load_ro64 hL0
    apply wp_load_ro64 hL8
    apply wp_load_ro64 hL16
    apply wp_load_ro64 hL24
    apply wp_call_stepimp_find_entity hFind hNEq hEntsM
    dsimp only [Arg.val]
    cases hEi : stepImpFindEntity ents eidBv.toNat with
    | none =>
      simp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      rw [hPureUnf] at hPost; simp only [hEi, bind, Option.bind] at hPost
      exact hPost m hm
    | some ei =>
      simp only [stepImpOptOffBv]
      have hEiLt := si_findEntity_lt hEi
      have hEiNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hEiLt)
        (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
      have hEiFld := si_ent_load_field hEntsM hEiLt
      have hEiInfo := hEntsM.2 ei hEiLt
      have hEiSl : (ents[ei]'hEiLt).payloadOff ≤ raw.length := by
        have := hSl ei hEiLt; omega
      sym => fsteps_nogrp; ftactic =>
      refine ⟨BitVec.ofNat 32 (ents[ei]'hEiLt).kind, hEiFld.2.1, ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hNeK : (ents[ei]'hEiLt).kind ≠ stepImpKAxis2Placement3D := by
            intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
          rw [hPureUnf] at hPost
          simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, bne_iff_ne,
            eq_true hNeK, ↓reduceIte] at hPost
          exact hPost m hm
        ftactic =>
      have hEqK : (ents[ei]'hEiLt).kind = stepImpKAxis2Placement3D := by
        have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEiInfo.2.1] at h; exact h
      refine ⟨BitVec.ofNat 32 (ents[ei]'hEiLt).payloadOff, hEiFld.2.2.1, ?_⟩
      have hPoffNat : (BitVec.setWidth 64
          (BitVec.ofNat 32 (ents[ei]'hEiLt).payloadOff)).toNat =
          (ents[ei]'hEiLt).payloadOff := by
        rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEiInfo.2.2.1]
      have hPoffNe := si_bv64_ne_err (by rw [hPoffNat]; exact hEiSl) hMax
      apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM
        (Or.inr (by rw [hPoffNat]; exact hEiSl))
      dsimp only [Arg.val]; simp only [hPoffNe, ↓reduceIte]; rw [hPoffNat]
      cases h0 : stepImpSkipOpenName raw (ents[ei]'hEiLt).payloadOff with
      | none =>
        simp only [stepImpOptOffBv]
        apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (Or.inl rfl)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        sym => fsteps_nogrp; ftactic =>
        rw [hPureUnf] at hPost
        simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0] at hPost
        exact hPost m hm
      | some p0 =>
        simp only [stepImpOptOffBv]
        have h0b := si_skipOpenName_bounds hEiSl h0
        have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
        have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
        apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
          (Or.inr (by rw [h0nat]; exact h0b.2))
        dsimp only [Arg.val]; simp only [h0ne, ↓reduceIte]; rw [h0nat]
        cases h1 : stepImpParseRef raw p0 with
        | none =>
          simp only [stepImpOptRefBv]
          sym => fsteps_nogrp; ftactic =>
          rw [hPureUnf] at hPost
          simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0, h1] at hPost
          exact hPost m hm
        | some locPair =>
          rcases locPair with ⟨locId, p1⟩
          simp only [stepImpOptRefBv]
          have h1b := si_parseRef_bounds h0b.2 h1
          have hRf1Ne := si_optRef_ne_zero (en := p1) h1b.1 h1b.2.1
          have hLocLo := si_bv64_pack32_lo (en := p1) h1b.2.1
          have hLocHi := si_bv64_pack32_shr (en := p1) (id := locId)
            (by unfold stepImpMaxLen at hMax; omega) h1b.2.1
          sym => fsteps_nogrp; ftactic =>
              apply wp_call_stepimp_find_entity hFind hNEq hEntsM
              dsimp only [Arg.val]
              rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl, hLocLo]
              cases hLocI : stepImpFindEntity ents locId with
              | none =>
                simp only [stepImpOptOffBv, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                rw [hPureUnf] at hPost
                simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                  h0, h1, hLocI] at hPost
                exact hPost m hm
              | some locI =>
                simp only [stepImpOptOffBv]
                have hLocLt := si_findEntity_lt hLocI
                have hLocNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hLocLt)
                  (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
                have hLocFld := si_ent_load_field hEntsM hLocLt
                have hLocInfo := hEntsM.2 locI hLocLt
                sym => fsteps_nogrp; ftactic =>
                    refine ⟨BitVec.ofNat 32 (ents[locI]'hLocLt).kind, hLocFld.2.1, ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hNeCp : (ents[locI]'hLocLt).kind ≠
                          stepImpKCartesianPoint := by
                          intro h
                          apply (by assumption : ¬ BitVec.ofNat 32 _ = _)
                          rw [h]; rfl
                        rw [hPureUnf] at hPost
                        simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                          ↓reduceIte, h0, h1, hLocI, si_ent_getD hLocLt,
                          bne_iff_ne, eq_true hNeCp] at hPost
                        exact hPost m hm
                      · ftactic =>
                        have hEqCp : (ents[locI]'hLocLt).kind = stepImpKCartesianPoint := by
                          have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLocInfo.2.1] at h; exact h
                        refine ⟨BitVec.ofNat 32
                          (ents[locI]'hLocLt).payloadOff, hLocFld.2.2.1, ?_⟩
                        have hLocOffNat : (BitVec.setWidth 64
                            (BitVec.ofNat 32
                              (ents[locI]'hLocLt).payloadOff)).toNat =
                            (ents[locI]'hLocLt).payloadOff := by
                          rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt hLocInfo.2.2.1]
                        have hmSplit : (region outPtr 24 ⋆ (region (outPtr + 24#64) 24 ⋆
                             (region (outPtr + 48#64) 24 ⋆ R))) m := by
                          rw [region72_split_ax2] at hm
                          rwa [sep_assoc, sep_assoc] at hm
                        apply wp_call_stepimp_parse_point3 hPt3 hBufNe hOutNe
                          hLenEq hMax hmSplit
                          (si_ro_lift_buf
                            (si_ro_lift_buf (si_idx_buf_ro hRo)))
                        · intro hOrigN m1 hm1
                          dsimp only [Arg.val] at hOrigN
                          rw [hLocOffNat] at hOrigN
                          dsimp only [stepImpErrSyntaxRc]
                          sym => fsteps_nogrp; ftactic =>
                          rw [hPureUnf] at hPost
                          simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0, h1,
                            hLocI, si_ent_getD hLocLt, hEqCp, hOrigN] at hPost
                          have hm1R : (region outPtr 72 ⋆ R) m1 := by
                            rw [region72_split_ax2]
                            rwa [← sep_assoc, ← sep_assoc] at hm1
                          exact hPost m1 hm1R
                        · intro orig hOrigS m1 hm1
                          dsimp only [Arg.val] at hOrigS
                          rw [hLocOffNat] at hOrigS
                          dsimp only [stepImpOkRc]
                          have hm1' : (region (outPtr + 24#64) 24 ⋆ (region (outPtr + 48#64) 24 ⋆
                               (StepImpVec3At outPtr orig ⋆ R))) m1 := by
                            have hEq : (StepImpVec3At outPtr orig ⋆ (region (outPtr + 24#64) 24 ⋆
                                 (region (outPtr + 48#64) 24 ⋆ R))) =
                                (region (outPtr + 24#64) 24 ⋆
                                (region (outPtr + 48#64) 24 ⋆
                                 (StepImpVec3At outPtr orig ⋆ R))) := by
                                   sep_perm!
                            exact hEq ▸ hm1
                          rcases si_region24_to_cells hm1' with ⟨a0, a1, a2, hm1a⟩
                          have hm1b : (region (outPtr + 48#64) 24 ⋆ (cell64 (outPtr + 24#64) a0 ⋆
                               cell64 (outPtr + 32#64) a1 ⋆
                               cell64 (outPtr + 40#64) a2 ⋆
                               StepImpVec3At outPtr orig ⋆ R)) m1 := by
                            simp only [BitVec.add_assoc, show (24#64 + 8#64 : BitVec 64) =
                                32#64 from rfl,
                              show (24#64 + 16#64 : BitVec 64) = 40#64 from rfl] at hm1a
                            have hEq : (cell64 (outPtr + 24#64) a0 ⋆ cell64 (outPtr + 32#64) a1 ⋆
                                cell64 (outPtr + 40#64) a2 ⋆
                                (region (outPtr + 48#64) 24 ⋆ (StepImpVec3At outPtr orig ⋆ R))) =
                                (region (outPtr + 48#64) 24 ⋆
                                (cell64 (outPtr + 24#64) a0 ⋆ cell64 (outPtr + 32#64) a1 ⋆
                                 cell64 (outPtr + 40#64) a2 ⋆
                                 StepImpVec3At outPtr orig ⋆ R)) := by
                                   sep_perm!
                            exact hEq ▸ hm1a
                          rcases si_region24_to_cells hm1b with ⟨r0, r1, r2, hm1c⟩
                          simp only [BitVec.add_assoc,
                            show (48#64 + 8#64 : BitVec 64) = 56#64 from rfl,
                            show (48#64 + 16#64 : BitVec 64) = 64#64 from rfl] at hm1c
                          clear hm1 hm1' hm1a hm1b
                          sym => fsteps_nogrp; ftactic =>
                          rename_i m3 hm3
                          have hm3Ax2 := si_ax2_of_default_cells hm3
                          have hP3 := stepImpIdxRo_props hm3Ax2 hRo
                          have hBuf3 := hP3.2.2.2.2.2.2.2.2.2.1
                          have hEnts3 := hP3.2.2.2.2.2.2.2.2.2.2.1
                          have hAfterOrig : stepImpParseAx2Pure raw ents
                            eidBv.toNat = siAx2AxTail raw ents orig p1 := by
                            rw [hPureUnf]
                            simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0, h1,
                              hLocI, si_ent_getD hLocLt, hEqCp, hOrigS]
                          rw [hAfterOrig] at hPost
                          have hSh32 : (32 : BitVec 64) = 32#64 := rfl
                          have hP1Ne := si_bv64_ne_err
                            (p := ((BitVec.ofNat 64 p1 <<< (32 : Nat)) |||
                              BitVec.ofNat 64 locId) >>> (32 : BitVec 64))
                            (by rw [hSh32, hLocHi]; exact h1b.2.2.2) hMax
                          apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3
                            (posBv := ((BitVec.ofNat 64 p1 <<< (32 : Nat)) |||
                              BitVec.ofNat 64 locId) >>> (32 : BitVec 64))
                            (Or.inr (by rw [hSh32, hLocHi]; exact h1b.2.2.2))
                          dsimp only [Arg.val]
                          simp only [hP1Ne, ↓reduceIte]; rw [hSh32, hLocHi]
                          cases h2 : stepImpSkipWs raw p1 with
                          | none =>
                            simp only [stepImpOptOffBv, stepImpErr]
                            sym => fsteps_nogrp; ftactic =>
                            unfold siAx2AxTail at hPost
                            simp only [h2, bind, Option.bind] at hPost
                            exact hPost m3 (si_ax2_to_r72 hm3Ax2)
                          | some p2 =>
                            simp only [stepImpOptOffBv]
                            have h2b := si_skipWs_bounds h1b.2.2.2 h2
                            have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
                            have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hGe : p2 ≥ raw.length := by
                                  rw [← h2nat, ← hLenEq]; c0_grind
                                unfold siAx2AxTail at hPost
                                simp only [h2, bind, Option.bind, hGe, ↓reduceIte] at hPost
                                exact hPost m3 (si_ax2_to_r72 hm3Ax2)
                              · ftactic =>
                                have h2lt : p2 < raw.length := by
                                  rw [← h2nat, ← hLenEq]; c0_grind
                                apply wp_load_buf_byte hBuf3
                                  (by rw [h2nat]; exact h2lt)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have h41 : stepImpByteAt raw p2 = 41 := by
                                      have h := congrArg BitVec.toNat
                                        (by assumption : BitVec.setWidth 64 _
                                          = 41)
                                      rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)] at h
                                      exact h
                                    unfold siAx2AxTail at hPost
                                    simp only [h2, bind, Option.bind,
                                      show ¬ (p2 ≥ raw.length) by omega,
                                      ↓reduceIte, h41, beq_self_eq_true] at hPost
                                    exact hPost m3 hm3Ax2
                                  · ftactic =>
                                    have hNe41 : stepImpByteAt raw p2 ≠ 41 := by
                                      intro heq
                                      apply (by assumption : ¬
                                        BitVec.setWidth 64 _ = 41)
                                      apply BitVec.eq_of_toNat_eq
                                      rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)]
                                      exact heq
                                    apply wp_call_stepimp_match_chunk hMatch
                                      hLenEq hBuf3
                                      (posBv := BitVec.ofNat 64 p2)
                                    dsimp only [Arg.val]
                                    simp only [h2ne, ↓reduceIte]; rw [h2nat]
                                    simp only [show (44 : BitVec 64).toNat = 44 from rfl,
                                      show (1 : BitVec 64).toNat = 1 from rfl]
                                    cases h3 : stepImpMatchChunk raw p2 44 1
                                      with
                                    | none =>
                                      simp only [stepImpOptOffBv]
                                      apply wp_call_stepimp_skip_ws hSkipWs
                                        hLenEq hBuf3 (Or.inl rfl)
                                      dsimp only [Arg.val]
                                      simp only [↓reduceIte, stepImpErr]
                                      sym => fsteps_nogrp; ftactic =>
                                      unfold siAx2AxTail at hPost
                                      simp only [h2, bind, Option.bind,
                                        show ¬ (p2 ≥ raw.length) by omega,
                                        ↓reduceIte, beq_eq_false_iff_ne.mpr hNe41,
                                            Bool.false_eq_true, h3] at hPost
                                      exact hPost m3 (si_ax2_to_r72 hm3Ax2)
                                    | some p3 =>
                                      simp only [stepImpOptOffBv]
                                      have h3b := si_matchChunk_bounds h3
                                      have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
                                      have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
                                      apply wp_call_stepimp_skip_ws hSkipWs
                                        hLenEq hBuf3
                                        (posBv := BitVec.ofNat 64 p3)
                                          (Or.inr
                                            (by rw [h3nat]; exact h3b.2))
                                      dsimp only [Arg.val]
                                      simp only [h3ne, ↓reduceIte]
                                      rw [h3nat]
                                      cases h4 : stepImpSkipWs raw p3 with
                                      | none =>
                                        simp only [stepImpOptOffBv, stepImpErr]
                                        sym => fsteps_nogrp; ftactic =>
                                        unfold siAx2AxTail at hPost
                                        simp only [h2, bind, Option.bind,
                                          show ¬ (p2 ≥ raw.length) by omega,
                                          ↓reduceIte, beq_eq_false_iff_ne.mpr hNe41,
                                              Bool.false_eq_true,
                                          h3, h4] at hPost
                                        exact hPost m3 (si_ax2_to_r72 hm3Ax2)
                                      | some p4 =>
                                        simp only [stepImpOptOffBv]
                                        have h4b := si_skipWs_bounds h3b.2 h4
                                        have h4ne := si_bv64_ofNat_ne_err h4b.2 hMax
                                        have h4nat := si_bv64_ofNat_toNat (n := p4) (by omega)
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                            have hGe : p4 ≥ raw.length := by
                                              rw [← h4nat, ← hLenEq]
                                              c0_grind
                                            unfold siAx2AxTail at hPost
                                            simp only [h2, bind, Option.bind,
                                              show ¬ (p2 ≥ raw.length) by omega,
                                              ↓reduceIte, beq_eq_false_iff_ne.mpr
                                                  hNe41, Bool.false_eq_true,
                                              h3, h4, hGe] at hPost
                                            exact hPost m3
                                              (si_ax2_to_r72 hm3Ax2)
                                          · ftactic =>
                                            have h4lt : p4 < raw.length := by
                                              rw [← h4nat, ← hLenEq]
                                              c0_grind
                                            have hAxUnf : siAx2AxTail raw
                                              ents orig p1 = (do
                                                let (ax, p5) ← siAx2OptDir
                                                  raw ents stepImpDefaultAx
                                                    p4
                                                siAx2RefTail raw ents orig ax
                                                  p5) := by
                                              unfold siAx2AxTail
                                              simp only [h2, bind, Option.bind,
                                                  show ¬ (p2 ≥ raw.length) by omega,
                                                ↓reduceIte, beq_eq_false_iff_ne.mpr
                                                    hNe41, Bool.false_eq_true,
                                                h3, h4, show ¬
                                                  (p4 ≥ raw.length) by omega]
                                            apply wp_join_group (ts := [i64])
                                              (P := fun (p5Bv, ()) m4 =>
                                                ∃ ax, p5Bv.toNat ≤ raw.length
                                                  ∧
                                                  siAx2OptDir raw ents
                                                    stepImpDefaultAx p4 =
                                                    some (ax, p5Bv.toNat) ∧
                                                  (StepImpAx2At outPtr
                                                    { orig := orig, ax := ax, refDir :=
                                                        stepImpDefaultRef } ⋆ R) m4)
                                            · rintro _ ⟨p5Bv, ⟨⟩⟩ m4 ⟨ax, h5le, hAxEq, hm4⟩
                                              rw [hAxUnf] at hPost
                                              simp only [hAxEq, bind, Option.bind] at hPost
                                              exact wp_ax2_ref_tail hFind
                                                hParseRef hPt3 hSkipWs hMatch
                                                hOut48Ne h5le hm4 hRo hPost
                                            · intro Jp5 hJp5
                                              have hm3Focus :
                                                (StepImpVec3At (outPtr + 24#64) stepImpDefaultAx ⋆
                                                  (StepImpVec3At outPtr orig
                                                    ⋆
                                                   (StepImpVec3At (outPtr + 48#64) stepImpDefaultRef
                                                       ⋆ R))) m3 := by
                                                unfold StepImpAx2At at hm3Ax2
                                                have hA :
                                                  (StepImpVec3At outPtr orig
                                                    ⋆
                                                    (StepImpVec3At (outPtr + 24#64) stepImpDefaultAx
                                                        ⋆
                                                     (StepImpVec3At (outPtr +
                                                       48#64) stepImpDefaultRef ⋆ R))) m3 := by
                                                  rwa [sep_assoc, sep_assoc] at hm3Ax2
                                                rwa [← sep_assoc, sep_comm
                                                    (StepImpVec3At outPtr _), sep_assoc] at hA
                                              exact wp_ax2_opt_dir hFind
                                                hParseRef hPt3 hBufNe
                                                  hOut24Ne hMax hEntMax
                                                h4lt hBuf3 hEnts3
                                                  (si_ro_lift_buf
                                                    (si_ro_lift_buf
                                                      (si_idx_buf_ro hRo)))
                                                hm3Focus
                                                (by
                                                  cases hOpt : siAx2OptDir
                                                    raw ents stepImpDefaultAx
                                                      p4 with
                                                  | none =>
                                                    intro m' hm'
                                                    rw [hAxUnf] at hPost
                                                    simp only [hOpt, bind, Option.bind] at hPost
                                                    exact hPost m'
                                                      (si_ax2_fail_ax hm')
                                                  | some pr =>
                                                    intro m' h5le hm'
                                                    exact hJp5
                                                      (BitVec.ofNat 64 pr.2, ()) m' ⟨pr.1,
                                                      by
                                                        rw [si_bv64_ofNat_toNat (by omega)]
                                                        exact h5le,
                                                      by
                                                        rw [si_bv64_ofNat_toNat (by omega)]
                                                        exact hOpt,
                                                      si_ax2_unfocus_ax hm'⟩)

#assert_std3 brep_stepimp_parse_ax2_wp

end LeanQbe.T.Examples.BRep.Proofs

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
public import LeanQbe.T.Examples.BRep.Proofs.StepImportAx2Wp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSurfWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportEdgeWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportEdgeCurveWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proofs — Scene Loop / Face / Shell (`StepImportSceneLoopFaceWp.lean`)

Tier-1 full functional WP proofs for Tier D topology extractors `25a, 25, 26`:
* `25a`: `brep_stepimp_extract_loop_edges` (`EDGE_LOOP` → `ORIENTED_EDGE` → `EDGE_CURVE`)
* `25`:  `brep_stepimp_extract_face` (`ADVANCED_FACE` → surface + bounds → `EDGE_LOOP`)
* `26`:  `brep_stepimp_extract_shell` (`CLOSED_SHELL` / `OPEN_SHELL` → `ADVANCED_FACE`s)

Also exports reusable `StepImpSceneOutAt` / `StepImpSceneOutRaw` framing & monotonicity lemmas
used by `StepImportSceneTopWp.lean` (`27a, 27b, 27c, 27`).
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

/-! ## 1. Pure Monotonicity & Preservation Lemmas for Tier D Models -/

public theorem si_parseEdgeCurve_sameSense_le1 {raw : List UInt8} {ents : List StepImpEntModel}
    {ecId : Nat} {ed : StepImpEdgeModel}
    (h : stepImpParseEdgeCurvePure raw ents ecId = some ed) : ed.sameSense ≤ 1 := by
  unfold stepImpParseEdgeCurvePure at h
  split at h
  · cases h
  · dsimp only [bind, Option.bind] at h
    cases hEi : stepImpFindEntity ents ecId with
    | none => simp [hEi] at h
    | some ei =>
      simp only [hEi] at h
      split at h
      · cases h
      · cases h0 : stepImpSkipOpenName raw (ents.getD ei default).payloadOff with
        | none => rw [h0] at h; cases h
        | some p0 =>
          rw [h0] at h; dsimp only at h
          cases h1 : stepImpParseRef raw p0 with
          | none => simp [h1] at h
          | some pr0 =>
            simp only [h1] at h
            cases h2 : stepImpSkipWs raw pr0.2 with
            | none => simp [h2] at h
            | some p2 =>
              simp only [h2] at h
              cases h3 : stepImpMatchChunk raw p2 44 1 with
              | none => simp [h3] at h
              | some p3 =>
                simp only [h3] at h
                cases h4 : stepImpParseRef raw p3 with
                | none => simp [h4] at h
                | some pr1 =>
                  simp only [h4] at h
                  cases h5 : stepImpSkipWs raw pr1.2 with
                  | none => simp [h5] at h
                  | some p5 =>
                    simp only [h5] at h
                    cases h6 : stepImpMatchChunk raw p5 44 1 with
                    | none => simp [h6] at h
                    | some p6 =>
                      simp only [h6] at h
                      cases h7 : stepImpParseRef raw p6 with
                      | none => simp [h7] at h
                      | some prG =>
                        simp only [h7] at h
                        cases h8 : stepImpSkipWs raw prG.2 with
                        | none => simp [h8] at h
                        | some p8 =>
                          simp only [h8] at h
                          cases h9 : stepImpMatchChunk raw p8 44 1 with
                          | none => simp [h9] at h
                          | some p9 =>
                            simp only [h9] at h
                            cases hB : stepImpParseBool raw p9 with
                            | none => simp [hB] at h
                            | some prB =>
                              have hSsLe : prB.1 ≤ 1 :=
                                (si_parseBool_bounds (si_matchChunk_bounds h9).2 hB).1
                              simp only [hB] at h
                              have hTail : ∀ (v0 v1 : StepImpVec3Model) (gi : Nat),
                                  (let gEnt := ents.getD gi default
                                   let gk := gEnt.kind
                                   if gk == stepImpKLine then do
                                     let lp0 ← stepImpSkipOpenName raw gEnt.payloadOff
                                     let (ptId, lp1) ← stepImpParseRef raw lp0
                                     let lp2 ← stepImpSkipWs raw lp1
                                     let lp3 ← stepImpMatchChunk raw lp2 44 1
                                     let (vecId, _) ← stepImpParseRef raw lp3
                                     let ptI ← stepImpFindEntity ents ptId
                                     let vecI ← stepImpFindEntity ents vecId
                                     let ptE := ents.getD ptI default
                                     let vecE := ents.getD vecI default
                                     if ptE.kind != stepImpKCartesianPoint ||
                                       vecE.kind != stepImpKVector then none
                                     let orig ← stepImpParsePoint3Pure raw ptE.payloadOff
                                     let vp0 ← stepImpSkipOpenName raw vecE.payloadOff
                                     let (dirId, vp1) ← stepImpParseRef raw vp0
                                     let dirI ← stepImpFindEntity ents dirId
                                     let dirE := ents.getD dirI default
                                     if dirE.kind != stepImpKDirection then none
                                     let ax ← stepImpParsePoint3Pure raw dirE.payloadOff
                                     let vp2 ← stepImpSkipWs raw vp1
                                     let vp3 ← stepImpMatchChunk raw vp2 44 1
                                     let vp4 ← stepImpSkipWs raw vp3
                                     let (mag, _) ← stepImpParseFixedS6Core raw vp4
                                     some ({
                                       entityId := ecId, curveKind := gk, sameSense := prB.1,
                                       bsDeg := 0, v0 := v0, v1 := v1,
                                       ax2 := {
                                         orig := orig, ax := ax,
                                         refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } },
                                       r1S6 := mag, r2S6 := 0,
                                       v0Id := pr0.1, v1Id := pr1.1 } : StepImpEdgeModel)
                                   else if gk == stepImpKCircle || gk == stepImpKEllipse then do
                                     let cp0 ← stepImpSkipOpenName raw gEnt.payloadOff
                                     let (axId, cp1) ← stepImpParseRef raw cp0
                                     let ax2 ← stepImpParseAx2Pure raw ents axId
                                     let cp2 ← stepImpSkipWs raw cp1
                                     let cp3 ← stepImpMatchChunk raw cp2 44 1
                                     let cp4 ← stepImpSkipWs raw cp3
                                     let (r1, cp5) ← stepImpParseFixedS6Core raw cp4
                                     let cp6 ← stepImpSkipWs raw cp5
                                     if gk == stepImpKEllipse then
                                       let cp7 ← stepImpMatchChunk raw cp6 44 1
                                       let cp8 ← stepImpSkipWs raw cp7
                                       let (r2, cp9) ← stepImpParseFixedS6Core raw cp8
                                       let cp10 ← stepImpSkipWs raw cp9
                                       let _ ← stepImpMatchChunk raw cp10 41 1
                                       some {
                                         entityId := ecId, curveKind := gk, sameSense := prB.1,
                                         bsDeg := 0, v0 := v0, v1 := v1, ax2 := ax2,
                                         r1S6 := r1, r2S6 := r2, v0Id := pr0.1, v1Id := pr1.1 }
                                     else
                                       let _ ← stepImpMatchChunk raw cp6 41 1
                                       some {
                                         entityId := ecId, curveKind := gk, sameSense := prB.1,
                                         bsDeg := 0, v0 := v0, v1 := v1, ax2 := ax2,
                                         r1S6 := r1, r2S6 := 0, v0Id := pr0.1, v1Id := pr1.1 }
                                   else if gk == stepImpKBSplineCurve then do
                                     let bp0 ←
                                       match stepImpSkipOpenName raw gEnt.payloadOff with
                                       | some p => some p
                                       | none =>
                                         if gEnt.payloadOff + gEnt.payloadLen ≤ raw.length &&
                                           gEnt.payloadLen ≥ 2 then
                                           stepImpFindComplexBSpline raw gEnt.payloadOff
                                             (gEnt.payloadOff + gEnt.payloadLen) false
                                         else none
                                     let bp1 ← stepImpSkipWs raw bp0
                                     let dEn ← stepImpU64End raw bp1
                                     let deg := stepImpU64Val raw bp1 dEn
                                     some {
                                       entityId := ecId, curveKind := gk, sameSense := prB.1,
                                       bsDeg := deg % 2 ^ 32, v0 := v0, v1 := v1,
                                       ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
                                       v0Id := pr0.1, v1Id := pr1.1 }
                                   else none) = some ed → ed.sameSense = prB.1 := by
                                intro v0 v1 gi hg
                                have hBind : ∀ {α β : Type} {o : Option α} {f : α →
                                  Option β} {y : β},
                                    (o >>= f) = some y → ∃ x, f x = some y := by
                                  intro α β o f y ho
                                  cases o with | none => cases ho | some x => exact ⟨x, ho⟩
                                dsimp only at hg
                                split at hg
                                · rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                  rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                  rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                  rcases hBind hg with ⟨_, hg⟩; split at hg
                                  · cases hg
                                  · rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                    rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                    split at hg
                                    · cases hg
                                    · rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                      rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                      rcases hBind hg with ⟨_, hg⟩; cases hg; rfl
                                · split at hg
                                  · rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                    rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                    rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                    rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                    split at hg
                                    · rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                      rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                      rcases hBind hg with ⟨_, hg⟩; cases hg; rfl
                                    · rcases hBind hg with ⟨_, hg⟩; cases hg; rfl
                                  · split at hg
                                    · split at hg
                                      · rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                        rcases hBind hg with ⟨_, hg⟩; cases hg; rfl
                                      · split at hg
                                        · rcases hBind hg with ⟨_, hg⟩; rcases hBind hg with ⟨_, hg⟩
                                          rcases hBind hg with ⟨_, hg⟩; cases hg; rfl
                                        · cases hg
                                    · cases hg
                              have hBind : ∀ {α β : Type} {o : Option α} {f : α → Option β} {y : β},
                                  (o >>= f) = some y → ∃ x, f x = some y := by
                                intro α β o f y ho
                                cases o with | none => cases ho | some x => exact ⟨x, ho⟩
                              rcases hBind h with ⟨_, h⟩; rcases hBind h with ⟨_, h⟩
                              rcases hBind h with ⟨_, h⟩; rcases hBind h with ⟨_, h⟩
                              split at h
                              · cases h
                              · rcases hBind h with ⟨_, h⟩; rcases hBind h with ⟨_, h⟩
                                rcases hBind h with ⟨_, h⟩; rcases hBind h with ⟨_, h⟩
                                split at h
                                · cases h
                                · rcases hBind h with ⟨v0, h⟩; rcases hBind h with ⟨v1, h⟩
                                  rcases hBind h with ⟨gi0, h⟩
                                  split at h
                                  · rcases hBind h with ⟨_, h⟩; rcases hBind h with ⟨gi, h⟩
                                    rw [hTail v0 v1 gi h]; exact hSsLe
                                  · rw [hTail v0 v1 gi0 h]; exact hSsLe

public theorem si_loopEdgesFuel_pres {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} :
    ∀ {fuel p : Nat} {st st' : StepImpSceneOutModel},
      stepImpExtractLoopEdgesFuel raw ents caps fuel p st = .ok st' →
      st'.verts = st.verts ∧ st'.faces = st.faces ∧ st'.shells = st.shells ∧
      st'.solids = st.solids ∧ st'.xforms = st.xforms ∧ st.edges.length ≤ st'.edges.length
  | 0, _, _, _, h => by cases h
  | fuel + 1, p, st, st', h =>
    by
    unfold stepImpExtractLoopEdgesFuel at h
    cases hR : stepImpParseRef raw p with
    | none => simp [hR] at h
    | some pr =>
      simp only [hR] at h
      cases hO : stepImpFindEntity ents pr.1 with
      | none => simp [hO] at h
      | some oeI =>
        simp only [hO] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · have ih := si_loopEdgesFuel_pres h
                      simp only [List.length_append, List.length_singleton] at ih
                      exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, by omega⟩
                    · split at h
                      · cases h
                        exact ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩
                      · cases h

public theorem si_loopEdgesPure_pres {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {lpE : StepImpEntModel} {st st' : StepImpSceneOutModel}
    (h : stepImpExtractLoopEdgesPure raw ents caps lpE st = .ok st') :
    st'.verts = st.verts ∧ st'.faces = st.faces ∧ st'.shells = st.shells ∧
    st'.solids = st.solids ∧ st'.xforms = st.xforms ∧ st.edges.length ≤ st'.edges.length := by
  unfold stepImpExtractLoopEdgesPure at h
  split at h
  · cases h
  · exact si_loopEdgesFuel_pres h

public theorem si_boundsFuel_pres {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} :
    ∀ {fuel bp nb nb' : Nat} {st st' : StepImpSceneOutModel},
      stepImpExtractBoundsFuel raw ents caps fuel bp nb st = .ok (nb', st') →
      st'.verts = st.verts ∧ st'.faces = st.faces ∧ st'.shells = st.shells ∧
      st'.solids = st.solids ∧ st'.xforms = st.xforms ∧ st.edges.length ≤ st'.edges.length ∧
      nb ≤ nb'
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, bp, nb, nb', st, st', h =>
    by
    unfold stepImpExtractBoundsFuel at h
    cases hR : stepImpParseRef raw bp with
    | none => simp [hR] at h
    | some pr =>
      simp only [hR] at h
      cases hB : stepImpFindEntity ents pr.1 with
      | none => simp [hB] at h
      | some bi =>
        simp only [hB] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i lpI _
              split at h
              · cases h
              · cases h
              · rename_i st1 hRes
                have h1 : st1.verts = st.verts ∧ st1.faces = st.faces ∧ st1.shells = st.shells ∧
                    st1.solids = st.solids ∧ st1.xforms = st.xforms ∧
                    st.edges.length ≤ st1.edges.length := by
                  split at hRes
                  · split at hRes
                    · cases hRes
                    · exact si_loopEdgesFuel_pres hRes
                  · cases hRes; exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
                cases hW : stepImpSkipWs raw pr.2 with
                | none => rw [hW] at h; cases h
                | some pN =>
                  rw [hW] at h; dsimp only at h
                  split at h
                  · cases h
                  · split at h
                    · have ih := si_boundsFuel_pres h
                      exact ⟨ih.1.trans h1.1, ih.2.1.trans h1.2.1, ih.2.2.1.trans h1.2.2.1,
                        ih.2.2.2.1.trans h1.2.2.2.1, ih.2.2.2.2.1.trans h1.2.2.2.2.1,
                        Nat.le_trans h1.2.2.2.2.2 ih.2.2.2.2.2.1, by omega⟩
                    · split at h
                      · cases h
                        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
                          by omega⟩
                      · cases h

public theorem si_extractFace_pres {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {afId shIdx : Nat} {st st' : StepImpSceneOutModel}
    (h : stepImpExtractFacePure raw ents caps afId shIdx st = .ok st') :
    st'.verts = st.verts ∧ st'.shells = st.shells ∧ st'.solids = st.solids ∧
    st'.xforms = st.xforms ∧ st.faces.length + 1 = st'.faces.length := by
  unfold stepImpExtractFacePure at h
  cases hA : stepImpFindEntity ents afId with
  | none => simp [hA] at h
  | some afI =>
    simp only [hA] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i bp ss surf _
          cases hB : stepImpExtractBoundsFuel raw ents caps (raw.length - bp + 1) bp 0 st with
          | errCap => rw [hB] at h; cases h
          | errSyntax => rw [hB] at h; cases h
          | ok pr =>
            rw [hB] at h; cases h
            have hb := si_boundsFuel_pres hB
            refine ⟨hb.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, ?_⟩
            simp only [List.length_append, List.length_singleton, hb.2.1]

public theorem si_shellFacesFuel_pres {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {nsh : Nat} :
    ∀ {fuel pos : Nat} {st st' : StepImpSceneOutModel},
      stepImpExtractShellFacesFuel raw ents caps nsh fuel pos st = .ok st' →
      st'.verts = st.verts ∧ st'.shells = st.shells ∧ st'.solids = st.solids ∧
      st'.xforms = st.xforms ∧ st.faces.length ≤ st'.faces.length
  | 0, _, _, _, h => by cases h
  | fuel + 1, pos, st, st', h =>
    by
    unfold stepImpExtractShellFacesFuel at h
    cases hR : stepImpParseRef raw pos with
    | none => simp [hR] at h
    | some pr =>
      simp only [hR] at h
      cases hF : stepImpExtractFacePure raw ents caps pr.1 nsh st with
      | errCap => simp [hF] at h
      | errSyntax => simp [hF] at h
      | ok st1 =>
        simp only [hF] at h
        have hf := si_extractFace_pres hF
        cases hW : stepImpSkipWs raw pr.2 with
        | none => simp [hW] at h
        | some pN =>
          simp only [hW] at h
          split at h
          · cases h
          · split at h
            · have ih := si_shellFacesFuel_pres h
              exact ⟨ih.1.trans hf.1, ih.2.1.trans hf.2.1, ih.2.2.1.trans hf.2.2.1,
                ih.2.2.2.1.trans hf.2.2.2.1, by omega⟩
            · split at h
              · cases h
                exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, by omega⟩
              · cases h

public theorem si_extractShell_pres {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {csId solIdx fvo : Nat} {st st' : StepImpSceneOutModel}
    (h : stepImpExtractShellPure raw ents caps csId solIdx fvo st = .ok st') :
    st'.verts = st.verts ∧ st'.solids = st.solids ∧ st'.xforms = st.xforms ∧
    st.shells.length + 1 = st'.shells.length := by
  unfold stepImpExtractShellPure at h
  cases hC : stepImpFindEntity ents csId with
  | none => simp [hC] at h
  | some csI =>
    simp only [hC] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i p0 _
          cases hS : stepImpExtractShellFacesFuel raw ents caps st.shells.length (raw.length - p0 +
            1) p0 st with
          | errCap => rw [hS] at h; cases h
          | errSyntax => rw [hS] at h; cases h
          | ok st1 =>
            rw [hS] at h; cases h
            have hs := si_shellFacesFuel_pres hS
            refine ⟨hs.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
            simp only [List.length_append, List.length_singleton, hs.2.1]

public theorem si_voidsFuel_pres {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {nsol : Nat} :
    ∀ {fuel sp : Nat} {st st' : StepImpSceneOutModel},
      stepImpExtractVoidsFuel raw ents caps nsol fuel sp st = .ok st' →
      st'.verts = st.verts ∧ st'.solids = st.solids ∧ st'.xforms = st.xforms ∧
      st.shells.length ≤ st'.shells.length
  | 0, _, _, _, h => by cases h
  | fuel + 1, sp, st, st', h =>
    by
    unfold stepImpExtractVoidsFuel at h
    cases hR : stepImpParseRef raw sp with
    | none => simp [hR] at h
    | some pr =>
      simp only [hR] at h
      cases hO : stepImpFindEntity ents pr.1 with
      | none => simp [hO] at h
      | some ocsI =>
        simp only [hO] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i vcsId fvo _
            cases hS : stepImpExtractShellPure raw ents caps vcsId nsol fvo st with
            | errCap => rw [hS] at h; cases h
            | errSyntax => rw [hS] at h; cases h
            | ok st1 =>
              rw [hS] at h
              have hs := si_extractShell_pres hS
              cases hW : stepImpSkipWs raw pr.2 with
              | none => simp [hW] at h
              | some pN =>
                simp only [hW] at h
                split at h
                · cases h
                · split at h
                  · have ih := si_voidsFuel_pres h
                    exact ⟨ih.1.trans hs.1, ih.2.1.trans hs.2.1, ih.2.2.1.trans hs.2.2.1, by omega⟩
                  · split at h
                    · cases h
                      exact ⟨hs.1, hs.2.1, hs.2.2.1, by omega⟩
                    · cases h

/-! ## 2. `StepImpSceneOutAt` Read-Only Projections, Slot Framing & Edge Helpers -/

public theorem si_maxOut_lt : stepImpMaxOut + 1024 < 2 ^ 64 := by unfold stepImpMaxOut; decide

public theorem si_slot_ptr_ok {base : BitVec 64} {n cap stride : Nat}
    (hLt : n < cap) (hPtr : cap > 0 → base ≠ 0#64) (hWrap : base.toNat + cap * stride < 2 ^ 64)
    (hStr : stride > 0) :
    let p := base + BitVec.ofNat 64 (n * stride)
    p ≠ 0#64 ∧ p.toNat = base.toNat + n * stride ∧ p.toNat + stride < 2 ^ 64 ∧
    base + BitVec.ofNat 64 n * BitVec.ofNat 64 stride = p := by
  have hBaseNe : base ≠ 0#64 := hPtr (by omega)
  have hBasePos : 1 ≤ base.toNat := by
    have : base.toNat ≠ 0 := fun h0 => hBaseNe (BitVec.eq_of_toNat_eq h0)
    omega
  have hMulLe : (n + 1) * stride ≤ cap * stride := Nat.mul_le_mul_right stride hLt
  have hNS : n * stride + stride = (n + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
  have hSumLt : base.toNat + n * stride + stride < 2 ^ 64 := by omega
  have hOffNat : (BitVec.ofNat 64 (n * stride)).toNat = n * stride :=
    si_bv64_ofNat_toNat (by omega)
  have hPToNat : (base + BitVec.ofNat 64 (n * stride)).toNat = base.toNat + n * stride := by
    rw [BitVec.toNat_add, hOffNat, Nat.mod_eq_of_lt (by omega)]
  have hPNe : base + BitVec.ofNat 64 (n * stride) ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0; rw [hPToNat] at this; simp at this; omega
  have hMulBv : BitVec.ofNat 64 n * BitVec.ofNat 64 stride = BitVec.ofNat 64 (n * stride) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mul_mod]
  exact ⟨hPNe, hPToNat, by omega, by rw [hMulBv]⟩

/-- Read-only descriptor & array-bound facts extracted from `(StepImpSceneOutAt ⋆ R) m`. -/
public structure SceneLoadProps (outPtr : BitVec 64) (ptrs : StepImpScenePtrs)
    (caps : StepImpSceneCaps) (st : StepImpSceneOutModel) (m : Mem 64) : Prop where
  hOutNe : outPtr ≠ 0#64
  lVertsPtr : loadVal m i64 outPtr = some ptrs.vertsPtr
  lCapVerts : loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 caps.capVerts)
  lNVerts : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 st.verts.length)
  lEdgesPtr : loadVal m i64 (outPtr + 24#64) = some ptrs.edgesPtr
  lCapEdges : loadVal m i64 (outPtr + 32#64) = some (BitVec.ofNat 64 caps.capEdges)
  lNEdges : loadVal m i64 (outPtr + 40#64) = some (BitVec.ofNat 64 st.edges.length)
  lFacesPtr : loadVal m i64 (outPtr + 48#64) = some ptrs.facesPtr
  lCapFaces : loadVal m i64 (outPtr + 56#64) = some (BitVec.ofNat 64 caps.capFaces)
  lNFaces : loadVal m i64 (outPtr + 64#64) = some (BitVec.ofNat 64 st.faces.length)
  lShellsPtr : loadVal m i64 (outPtr + 72#64) = some ptrs.shellsPtr
  lCapShells : loadVal m i64 (outPtr + 80#64) = some (BitVec.ofNat 64 caps.capShells)
  lNShells : loadVal m i64 (outPtr + 88#64) = some (BitVec.ofNat 64 st.shells.length)
  lSolidsPtr : loadVal m i64 (outPtr + 96#64) = some ptrs.solidsPtr
  lCapSolids : loadVal m i64 (outPtr + 104#64) = some (BitVec.ofNat 64 caps.capSolids)
  lNSolids : loadVal m i64 (outPtr + 112#64) = some (BitVec.ofNat 64 st.solids.length)
  lXformsPtr : loadVal m i64 (outPtr + 120#64) = some ptrs.xformsPtr
  lCapXforms : loadVal m i64 (outPtr + 128#64) = some (BitVec.ofNat 64 caps.capXforms)
  lNXforms : loadVal m i64 (outPtr + 136#64) = some (BitVec.ofNat 64 st.xforms.length)
  hVertsLe : st.verts.length ≤ caps.capVerts
  hCapVerts : caps.capVerts ≤ stepImpMaxOut
  hVertsPtr : caps.capVerts > 0 → ptrs.vertsPtr ≠ 0#64
  hVertsWrap : ptrs.vertsPtr.toNat + caps.capVerts * 32 < 2 ^ 64
  hEdgesLe : st.edges.length ≤ caps.capEdges
  hCapEdges : caps.capEdges ≤ stepImpMaxOut
  hEdgesPtr : caps.capEdges > 0 → ptrs.edgesPtr ≠ 0#64
  hEdgesWrap : ptrs.edgesPtr.toNat + caps.capEdges * 160 < 2 ^ 64
  hFacesLe : st.faces.length ≤ caps.capFaces
  hCapFaces : caps.capFaces ≤ stepImpMaxOut
  hFacesPtr : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64
  hFacesWrap : ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64
  hShellsLe : st.shells.length ≤ caps.capShells
  hCapShells : caps.capShells ≤ stepImpMaxOut
  hShellsPtr : caps.capShells > 0 → ptrs.shellsPtr ≠ 0#64
  hShellsWrap : ptrs.shellsPtr.toNat + caps.capShells * 24 < 2 ^ 64
  hSolidsLe : st.solids.length ≤ caps.capSolids
  hCapSolids : caps.capSolids ≤ stepImpMaxOut
  hSolidsPtr : caps.capSolids > 0 → ptrs.solidsPtr ≠ 0#64
  hSolidsWrap : ptrs.solidsPtr.toNat + caps.capSolids * 16 < 2 ^ 64
  hXformsLe : st.xforms.length ≤ caps.capXforms
  hCapXforms : caps.capXforms ≤ stepImpMaxOut
  hXformsPtr : caps.capXforms > 0 → ptrs.xformsPtr ≠ 0#64
  hXformsWrap : ptrs.xformsPtr.toNat + caps.capXforms * 160 < 2 ^ 64

private theorem si_cell64_load {p v : BitVec 64} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ Q) m) : loadVal m i64 p = some v :=
  LeanQbe.T.loadVal_cell (t := i64) (by decide) h

public theorem wp_load_ro32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {p : BitVec 64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hLoad : loadVal m i32 p = some v) (hA : a.val = p := by rfl)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 a k) m :=
  ⟨v, by rwa [hA], hk⟩

public theorem si_scene_load_props {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m) :
    SceneLoadProps outPtr ptrs caps st m := by
  obtain ⟨mS, mR, hu, hd, hmS, _⟩ := sep_iff.mp h
  rcases hmS with ⟨hOutNe, hSep⟩
  have hAll : (cell64 outPtr ptrs.vertsPtr ⋆
    cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
    cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
    cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
    cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
    cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
    cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
    cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
    cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
    cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
    cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
    cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
    cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
    cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
    cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
    cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
    cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
    cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
    StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
    StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
    StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
    StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
    StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
    StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms ⋆ R) m := by
    have := sep_iff.mpr ⟨mS, mR, hu, hd, hSep, by assumption⟩
    exact sep_cast (by sep_perm!) this
  obtain ⟨_, mXf, _, _, hm23, hmXf⟩ := sep_iff.mp hSep
  obtain ⟨_, mSol, _, _, hm22, hmSol⟩ := sep_iff.mp hm23
  obtain ⟨_, mSh, _, _, hm21, hmSh⟩ := sep_iff.mp hm22
  obtain ⟨_, mFc, _, _, hm20, hmFc⟩ := sep_iff.mp hm21
  obtain ⟨_, mEd, _, _, hm19, hmEd⟩ := sep_iff.mp hm20
  obtain ⟨_, mVt, _, _, _, hmVt⟩ := sep_iff.mp hm19
  exact
    { hOutNe := hOutNe
      lVertsPtr := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lCapVerts := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lNVerts := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lEdgesPtr := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lCapEdges := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lNEdges := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lFacesPtr := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lCapFaces := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lNFaces := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lShellsPtr := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lCapShells := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lNShells := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lSolidsPtr := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lCapSolids := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lNSolids := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lXformsPtr := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lCapXforms := si_cell64_load (sep_cast (by sep_perm!) hAll)
      lNXforms := si_cell64_load (sep_cast (by sep_perm!) hAll)
      hVertsLe := hmVt.1, hCapVerts := hmVt.2.1, hVertsPtr := hmVt.2.2.1, hVertsWrap := hmVt.2.2.2.1
      hEdgesLe := hmEd.1, hCapEdges := hmEd.2.1, hEdgesPtr := hmEd.2.2.1, hEdgesWrap := hmEd.2.2.2.1
      hFacesLe := hmFc.1, hCapFaces := hmFc.2.1, hFacesPtr := hmFc.2.2.1, hFacesWrap := hmFc.2.2.2.1
      hShellsLe := hmSh.1, hCapShells := hmSh.2.1, hShellsPtr := hmSh.2.2.1, hShellsWrap :=
        hmSh.2.2.2.1
      hSolidsLe := hmSol.1, hCapSolids := hmSol.2.1, hSolidsPtr := hmSol.2.2.1, hSolidsWrap :=
        hmSol.2.2.2.1
      hXformsLe := hmXf.1, hCapXforms := hmXf.2.1, hXformsPtr := hmXf.2.2.1, hXformsWrap :=
        hmXf.2.2.2.1 }

public theorem si_scene_to_raw_frame {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m) :
    (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, sceneOutAt_to_raw hm1, hm2⟩

/-- Helper to read/flip `same_sense` (`+8`) inside `StepImpEdgeAt`. -/
private def EdgeNoSs (p : BitVec 64) (ed : StepImpEdgeModel) : Mem 64 → Prop :=
  stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
  stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
  stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
  StepImpVec3At (p + 16#64) ed.v0 ⋆
  StepImpVec3At (p + 40#64) ed.v1 ⋆
  StepImpAx2At (p + 64#64) ed.ax2 ⋆
  cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
  cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
  stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
  stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)

private theorem si_edge_split_ss (p : BitVec 64) (ed : StepImpEdgeModel) :
    StepImpEdgeAt p ed =
      (cell (t := i32) (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆ EdgeNoSs p ed) := by
  have h1 : StepImpEdgeAt p ed =
    (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
     stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
     stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
     StepImpVec3At (p + 16#64) ed.v0 ⋆
     StepImpVec3At (p + 40#64) ed.v1 ⋆
     StepImpAx2At (p + 64#64) ed.ax2 ⋆
     cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
     cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
     stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
     stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)) := rfl
  have h2 : EdgeNoSs p ed =
    (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
     stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
     stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
     StepImpVec3At (p + 16#64) ed.v0 ⋆
     StepImpVec3At (p + 40#64) ed.v1 ⋆
     StepImpAx2At (p + 64#64) ed.ax2 ⋆
     cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
     cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
     stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
     stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)) := rfl
  rw [h1, h2]; sep_perm!

public theorem si_region24_to_6u32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 24 ⋆ R) m) :
    ∃ u0 u1 u2 u3 u4 u5 : BitVec 32,
      (cell (t := i32) p u0 ⋆ cell (t := i32) (p + 4#64) u1 ⋆
       cell (t := i32) (p + 8#64) u2 ⋆ cell (t := i32) (p + 12#64) u3 ⋆
       cell (t := i32) (p + 16#64) u4 ⋆ cell (t := i32) (p + 20#64) u5 ⋆ R) m := by
  have hs1 := region_split (a := p) (n1 := 16) (n2 := 8) (by decide)
  have hs2 := region_split (a := p + 16#64) (n1 := 4) (n2 := 4) (by decide)
  have ha : p + 16#64 + 4#64 = p + 20#64 := by bv_omega
  rw [ha] at hs2
  rw [hs1, hs2, region16_split_4u32] at h
  have h1 : (region p 4 ⋆ (region (p + 4#64) 4 ⋆ (region (p + 8#64) 4 ⋆
      (region (p + 12#64) 4 ⋆ (region (p + 16#64) 4 ⋆ (region (p + 20#64) 4 ⋆ R)))))) m :=
    sep_cast (by sep_perm!) h
  obtain ⟨m0, mr0, hu0, hd0, h0, hr0⟩ := sep_iff.mp h1
  obtain ⟨u0, hc0⟩ := region_to_cell_bits (b := 4) h0
  obtain ⟨m1, mr1, hu1, hd1, h1', hr1⟩ := sep_iff.mp hr0
  obtain ⟨u1, hc1⟩ := region_to_cell_bits (b := 4) h1'
  obtain ⟨m2, mr2, hu2, hd2, h2, hr2⟩ := sep_iff.mp hr1
  obtain ⟨u2, hc2⟩ := region_to_cell_bits (b := 4) h2
  obtain ⟨m3, mr3, hu3, hd3, h3, hr3⟩ := sep_iff.mp hr2
  obtain ⟨u3, hc3⟩ := region_to_cell_bits (b := 4) h3
  obtain ⟨m4, mr4, hu4, hd4, h4, hr4⟩ := sep_iff.mp hr3
  obtain ⟨u4, hc4⟩ := region_to_cell_bits (b := 4) h4
  obtain ⟨m5, mr5, hu5, hd5, h5, hr5⟩ := sep_iff.mp hr4
  obtain ⟨u5, hc5⟩ := region_to_cell_bits (b := 4) h5
  have hRight : (cell (t := i32) p u0 ⋆ (cell (t := i32) (p + 4#64) u1 ⋆
      (cell (t := i32) (p + 8#64) u2 ⋆ (cell (t := i32) (p + 12#64) u3 ⋆
        (cell (t := i32) (p + 16#64) u4 ⋆ (cell (t := i32) (p + 20#64) u5 ⋆ R)))))) m :=
    sep_iff.mpr ⟨m0, mr0, hu0, hd0, hc0,
      sep_iff.mpr ⟨m1, mr1, hu1, hd1, hc1,
        sep_iff.mpr ⟨m2, mr2, hu2, hd2, hc2,
          sep_iff.mpr ⟨m3, mr3, hu3, hd3, hc3,
            sep_iff.mpr ⟨m4, mr4, hu4, hd4, hc4,
              sep_iff.mpr ⟨m5, mr5, hu5, hd5, hc5, hr5⟩⟩⟩⟩⟩⟩
  exact ⟨u0, u1, u2, u3, u4, u5, sep_cast (by sep_perm!) hRight⟩

public theorem si_region128_split_face {p : BitVec 64} :
    region p 128 = (region p 24 ⋆ region (p + 24#64) 104) :=
  region_split (a := p) (n1 := 24) (n2 := 104) (by decide)

/-! ## 3. Function 25a (`brep_stepimp_extract_loop_edges_wp`) -/

private noncomputable def siParseOePayload (raw : List UInt8) (poff : Nat) : Option (Nat × Nat) :=
  do
  let oep0 ← stepImpSkipOpenName raw poff
  let oep1 ← stepImpMatchChunk raw oep0 42 1
  let oep2 ← stepImpSkipWs raw oep1
  let oep3 ← stepImpMatchChunk raw oep2 44 1
  let oep4 ← stepImpSkipWs raw oep3
  let oep5 ← stepImpMatchChunk raw oep4 42 1
  let oep6 ← stepImpSkipWs raw oep5
  let oep7 ← stepImpMatchChunk raw oep6 44 1
  let (ecId, oep8) ← stepImpParseRef raw oep7
  let oep9 ← stepImpSkipWs raw oep8
  let oep10 ← stepImpMatchChunk raw oep9 44 1
  let (oeb, _) ← stepImpParseBool raw oep10
  some (ecId, oeb)

/-- Helper parsing `ORIENTED_EDGE` payload `('',*,*,#ec,.T./.F.)`. -/
private theorem wp_loop_edges_parse_oe {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {bufPtr : BitVec 64} {raw : List UInt8} {poff : Nat} {m : Mem 64}
    {h1 h2 : Ty.bool = i64.mask}
    {kCont : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hParseBool : Γ.Has "brep_stepimp_parse_bool" brepStepimpParseBoolSpec)
    (hMax : raw.length ≤ stepImpMaxLen) (hPoLe : poff ≤ raw.length)
    (hBufM : StepImpBufAt bufPtr raw m)
    (hNone : siParseOePayload raw poff = none → Q (6, ()) m)
    (hSome : ∀ ecId oeb rfEcBv oebBv,
      siParseOePayload raw poff = some (ecId, oeb) →
      (rfEcBv &&& 0xFFFFFFFF#64).toNat = ecId →
      ((oebBv >>> 1#64) &&& 1#64).toNat = oeb → oeb ≤ 1 →
      wp Γ Q X (kCont (rfEcBv, ()) (oebBv, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var (BitVec.ofNat 64 poff),
          ()) fun r0 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r0.1, Arg.imm 42, Arg.imm 1,
          ()) fun r1 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r1.1, ()) fun r2 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r2.1, Arg.imm 44, Arg.imm 1,
          ()) fun r3 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r3.1, ()) fun r4 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r4.1, Arg.imm 42, Arg.imm 1,
          ()) fun r5 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r5.1, ()) fun r6 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r6.1, Arg.imm 44, Arg.imm 1,
          ()) fun r7 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r7.1, ()) fun rEc =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (Arg.var rEc.1, Arg.imm 0, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
          (Arg.var rEc.1, Arg.imm 32, ())) fun rEcHi =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var rEcHi.1, ()) fun r9 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r9.1, Arg.imm 44,
            Arg.imm 1, ()) fun r10 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_bool"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r10.1, ()) fun rOeb =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h2)
          (Arg.var rOeb.1, Arg.imm 0, ())) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ())) (kCont rEc rOeb))) m := by
  have hLt64 := si_maxLen_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hPoNat : (BitVec.ofNat 64 poff).toNat = poff := si_bv64_ofNat_toNat (by omega)
  have hPoNe := si_bv64_ofNat_ne_err hPoLe hMax
  -- Chain the 8 prefix calls cleanly via `Option` bind propagation
  have hStepMatch : ∀ {o : Option Nat} {ch : Nat},
      (∀ p, o = some p → p ≤ raw.length) →
      (if stepImpOptOffBv o = stepImpErr then stepImpErr
       else stepImpOptOffBv (stepImpMatchChunk raw (stepImpOptOffBv o).toNat ch 1)) =
      stepImpOptOffBv (o >>= fun p => stepImpMatchChunk raw p ch 1) := by
    intro o ch hB; cases o with
    | none => simp [stepImpOptOffBv]
    | some q =>
      have hq := hB q rfl
      rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
        si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
  have hStepWs : ∀ {o : Option Nat},
      (∀ p, o = some p → p ≤ raw.length) →
      (if stepImpOptOffBv o = stepImpErr then stepImpErr
       else stepImpOptOffBv (stepImpSkipWs raw (stepImpOptOffBv o).toNat)) =
      stepImpOptOffBv (o >>= stepImpSkipWs raw) := by
    intro o hB; cases o with
    | none => simp [stepImpOptOffBv]
    | some q =>
      have hq := hB q rfl
      rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
        si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
  have hStepRef : ∀ {o : Option Nat},
      (∀ p, o = some p → p ≤ raw.length) →
      (if stepImpOptOffBv o = stepImpErr then 0#64
       else stepImpOptRefBv (stepImpParseRef raw (stepImpOptOffBv o).toNat)) =
      stepImpOptRefBv (o >>= stepImpParseRef raw) := by
    intro o hB; cases o with
    | none => simp [stepImpOptOffBv, stepImpOptRefBv]
    | some q =>
      have hq := hB q rfl
      rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
        si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
  have hStepBool : ∀ {o : Option Nat},
      (∀ p, o = some p → p ≤ raw.length) →
      (if stepImpOptOffBv o = stepImpErr then 0#64
       else stepImpOptBoolBv (stepImpParseBool raw (stepImpOptOffBv o).toNat)) =
      stepImpOptBoolBv (o >>= stepImpParseBool raw) := by
    intro o hB; cases o with
    | none => simp [stepImpOptOffBv, stepImpOptBoolBv]
    | some q =>
      have hq := hB q rfl
      rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
        si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
  have hOptValid : ∀ {o : Option Nat}, (∀ p, o = some p → p ≤ raw.length) →
      stepImpOptOffBv o = stepImpErr ∨ (stepImpOptOffBv o).toNat ≤ raw.length := by
    intro o hB; cases o with
    | none => left; rfl
    | some q => right; dsimp only [stepImpOptOffBv]; rw [si_bv64_ofNat_toNat (by
                        have := hB q rfl; omega)]; exact hB q rfl
  let o0 := stepImpSkipOpenName raw poff
  have hB0 : ∀ p, o0 = some p → p ≤ raw.length := fun _ h => (si_skipOpenName_bounds hPoLe h).2
  let o1 := o0 >>= fun p => stepImpMatchChunk raw p 42 1
  have hB1 : ∀ p, o1 = some p → p ≤ raw.length := fun _ h => by
    cases h0 : o0 with
    | none => simp [o1, h0] at h
    | some q => simp only [o1, h0] at h; exact (si_matchChunk_bounds h).2
  let o2 := o1 >>= stepImpSkipWs raw
  have hB2 : ∀ p, o2 = some p → p ≤ raw.length := fun _ h => by
    cases h1' : o1 with
    | none => simp [o2, h1'] at h
    | some q => simp only [o2, h1'] at h; exact (si_skipWs_bounds (hB1 q h1') h).2
  let o3 := o2 >>= fun p => stepImpMatchChunk raw p 44 1
  have hB3 : ∀ p, o3 = some p → p ≤ raw.length := fun _ h => by
    cases h2' : o2 with
    | none => simp [o3, h2'] at h
    | some q => simp only [o3, h2'] at h; exact (si_matchChunk_bounds h).2
  let o4 := o3 >>= stepImpSkipWs raw
  have hB4 : ∀ p, o4 = some p → p ≤ raw.length := fun _ h => by
    cases h3' : o3 with
    | none => simp [o4, h3'] at h
    | some q => simp only [o4, h3'] at h; exact (si_skipWs_bounds (hB3 q h3') h).2
  let o5 := o4 >>= fun p => stepImpMatchChunk raw p 42 1
  have hB5 : ∀ p, o5 = some p → p ≤ raw.length := fun _ h => by
    cases h4' : o4 with
    | none => simp [o5, h4'] at h
    | some q => simp only [o5, h4'] at h; exact (si_matchChunk_bounds h).2
  let o6 := o5 >>= stepImpSkipWs raw
  have hB6 : ∀ p, o6 = some p → p ≤ raw.length := fun _ h => by
    cases h5' : o5 with
    | none => simp [o6, h5'] at h
    | some q => simp only [o6, h5'] at h; exact (si_skipWs_bounds (hB5 q h5') h).2
  let o7 := o6 >>= fun p => stepImpMatchChunk raw p 44 1
  have hB7 : ∀ p, o7 = some p → p ≤ raw.length := fun _ h => by
    cases h6' : o6 with
    | none => simp [o7, h6'] at h
    | some q => simp only [o7, h6'] at h; exact (si_matchChunk_bounds h).2
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM (posBv := BitVec.ofNat 64 poff)
    (Or.inr (by rw [hPoNat]; exact hPoLe))
  rw [ite_eq_right hPoNe, hPoNat]
  apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o0)
  dsimp only [Arg.val]
  rw [show (42 : BitVec 64).toNat = 42 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    hStepMatch hB0]
  apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (posBv := stepImpOptOffBv o1) (hOptValid hB1)
  rw [hStepWs hB1]
  apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o2)
  dsimp only [Arg.val]
  rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    hStepMatch hB2]
  apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (posBv := stepImpOptOffBv o3) (hOptValid hB3)
  rw [hStepWs hB3]
  apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o4)
  dsimp only [Arg.val]
  rw [show (42 : BitVec 64).toNat = 42 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    hStepMatch hB4]
  apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (posBv := stepImpOptOffBv o5) (hOptValid hB5)
  rw [hStepWs hB5]
  apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o6)
  dsimp only [Arg.val]
  rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    hStepMatch hB6]
  apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (posBv :=
    stepImpOptOffBv o7) (hOptValid hB7)
  rw [hStepRef hB7]
  have hOeEq : siParseOePayload raw poff = (do
      let (ecId, oep8) ← o7 >>= stepImpParseRef raw
      let (oeb, _) ← ((stepImpSkipWs raw oep8 >>= fun p => stepImpMatchChunk raw p 44 1) >>=
        stepImpParseBool raw)
      some (ecId, oeb)) := by
    unfold siParseOePayload; dsimp only [o7, o6, o5, o4, o3, o2, o1, o0, bind, Option.bind]
    cases stepImpSkipOpenName raw poff with
    | none => rfl
    | some q0 =>
      dsimp only; cases stepImpMatchChunk raw q0 42 1 with
      | none => rfl
      | some q1 =>
        dsimp only; cases stepImpSkipWs raw q1 with
        | none => rfl
        | some q2 =>
          dsimp only; cases stepImpMatchChunk raw q2 44 1 with
          | none => rfl
          | some q3 =>
            dsimp only; cases stepImpSkipWs raw q3 with
            | none => rfl
            | some q4 =>
              dsimp only; cases stepImpMatchChunk raw q4 42 1 with
              | none => rfl
              | some q5 =>
                dsimp only; cases stepImpSkipWs raw q5 with
                | none => rfl
                | some q6 =>
                  dsimp only; cases stepImpMatchChunk raw q6 44 1 with
                  | none => rfl
                  | some q7 =>
                    dsimp only; cases stepImpParseRef raw q7 with
                    | none => rfl
                    | some pr =>
                      dsimp only; cases stepImpSkipWs raw pr.2 with
                      | none => rfl
                      | some q9 =>
                        dsimp only; cases stepImpMatchChunk raw q9 44 1 with
                        | none => rfl
                        | some q10 => rfl
  cases hEc : (o7 >>= stepImpParseRef raw) with
  | none =>
    dsimp only [stepImpOptRefBv]
    sym => fsteps_nogrp; ftactic =>
    rw [hOeEq, hEc]; rfl
  | some prEc =>
    rcases prEc with ⟨ecId, oep8⟩
    dsimp only [stepImpOptRefBv]
    have hEcB : 1 ≤ ecId ∧ ecId < 2 ^ 32 ∧ oep8 ≤ raw.length := by
      cases h7' : o7 with
      | none => simp [h7'] at hEc
      | some q7 =>
        simp only [h7'] at hEc
        have hb := si_parseRef_bounds (hB7 q7 h7') hEc; exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
    have hEcNe := si_optRef_ne_zero (en := oep8) hEcB.1 hEcB.2.1
    have hEcLo := si_bv64_pack32_lo (en := oep8) hEcB.2.1
    have hEcHi := si_bv64_pack32_shr (en := oep8) (id := ecId)
      (by unfold stepImpMaxLen at hMax; omega) hEcB.2.1
    have hSh32 : (32 : BitVec 64) = 32#64 := rfl
    sym => fsteps_nogrp; ftactic =>
    have hP8Ne := si_bv64_ne_err
      (p := ((BitVec.ofNat 64 oep8 <<< (32 : Nat)) ||| BitVec.ofNat 64 ecId) >>> (32 : BitVec 64))
      (by rw [hSh32, hEcHi]; exact hEcB.2.2) hMax
    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
      (posBv := ((BitVec.ofNat 64 oep8 <<< (32 : Nat)) ||| BitVec.ofNat 64 ecId) >>>
        (32 : BitVec 64))
      (Or.inr (by rw [hSh32, hEcHi]; exact hEcB.2.2))
    rw [ite_eq_right hP8Ne, hSh32, hEcHi]
    let o9 := stepImpSkipWs raw oep8
    have hB9 : ∀ p, o9 = some p → p ≤ raw.length := fun _ h => (si_skipWs_bounds hEcB.2.2 h).2
    let o10 := o9 >>= fun p => stepImpMatchChunk raw p 44 1
    have hB10 : ∀ p, o10 = some p → p ≤ raw.length := fun _ h => by
      cases h9' : o9 with
      | none => simp [o10, h9'] at h
      | some q => simp only [o10, h9'] at h; exact (si_matchChunk_bounds h).2
    apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o9)
    dsimp only [Arg.val]
    rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
      hStepMatch hB9]
    apply wp_call_stepimp_parse_bool hParseBool hLenEq hBufM (posBv :=
      stepImpOptOffBv o10) (hOptValid hB10)
    rw [hStepBool hB10]
    cases hOb : (o10 >>= stepImpParseBool raw) with
    | none =>
      dsimp only [stepImpOptBoolBv]
      sym => fsteps_nogrp; ftactic =>
      have hSub : siParseOePayload raw poff = none := by
        rw [hOeEq, hEc]
        change (o10 >>= stepImpParseBool raw >>= fun pr => some (ecId, pr.1)) = none
        rw [hOb]; rfl
      exact hSub
    | some prOb =>
      rcases prOb with ⟨oeb, obEn⟩
      dsimp only [stepImpOptBoolBv]
      have hObB : oeb ≤ 1 ∧ obEn ≤ raw.length := by
        cases h10' : o10 with
        | none => simp [h10'] at hOb
        | some q =>
          simp only [h10'] at hOb
          have hb := si_parseBool_bounds (hB10 q h10') hOb; exact ⟨hb.1, hb.2.2⟩
      have hObNe := si_optBool_ne_zero (en := obEn) hObB.1
      have hObBit := si_bv64_pack2_bit1 (en := obEn) (b := oeb)
        (by unfold stepImpMaxLen at hMax; omega) hObB.1
      sym => fsteps_nogrp; ftactic =>
      have hSub : siParseOePayload raw poff = some (ecId, oeb) := by
        rw [hOeEq, hEc]
        change (o10 >>= stepImpParseBool raw >>= fun pr => some (ecId, pr.1)) = some (ecId, oeb)
        rw [hOb]; rfl
      exact hSome ecId oeb _ _ hSub hEcLo hObBit hObB.1

private theorem si_edges_weaken {outPtr edgesPtr : BitVec 64} {caps : StepImpSceneCaps}
    {stX : StepImpSceneOutModel} {R : Mem 64 → Prop} {mX : Mem 64}
    (hX : (cell64 (outPtr + 24#64) edgesPtr ⋆
      cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
      cell64 (outPtr + 40#64) (BitVec.ofNat 64 stX.edges.length) ⋆
      StepImpRecArray 160 StepImpEdgeAt edgesPtr stX.edges caps.capEdges ⋆ R) mX) :
    (cell64 (outPtr + 24#64) edgesPtr ⋆ cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
     stepImpSlot64 (outPtr + 40#64) ⋆ region edgesPtr (caps.capEdges * 160) ⋆ R) mX := by
  have h1 : (cell64 (outPtr + 24#64) edgesPtr ⋆
    (cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
      (cell64 (outPtr + 40#64) (BitVec.ofNat 64 stX.edges.length) ⋆
       (StepImpRecArray 160 StepImpEdgeAt edgesPtr stX.edges caps.capEdges ⋆ R)))) mX :=
    sep_cast (by sep_perm!) hX
  obtain ⟨m1, mr1, hu1, hd1, hm1, hmr1⟩ := sep_iff.mp h1
  obtain ⟨m2, mr2, hu2, hd2, hm2, hmr2⟩ := sep_iff.mp hmr1
  obtain ⟨m3, mr3, hu3, hd3, hm3, hmr3⟩ := sep_iff.mp hmr2
  obtain ⟨m4, mr4, hu4, hd4, hm4, hmr4⟩ := sep_iff.mp hmr3
  have hRight : (cell64 (outPtr + 24#64) edgesPtr ⋆
      (cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       (stepImpSlot64 (outPtr + 40#64) ⋆
        (region edgesPtr (caps.capEdges * 160) ⋆ R)))) mX :=
    sep_iff.mpr ⟨m1, mr1, hu1, hd1, hm1,
      sep_iff.mpr ⟨m2, mr2, hu2, hd2, hm2,
        sep_iff.mpr ⟨m3, mr3, hu3, hd3, ⟨_, hm3⟩,
          sep_iff.mpr ⟨m4, mr4, hu4, hd4,
            recArray_to_region (fun _ _ _ => edge_to_region160) (by decide) hm4, hmr4⟩⟩⟩⟩
  exact sep_cast (by sep_perm!) hRight

/-- Helper for the capacity check, `parse_edge_curve`, optional `same_sense` flip,
`out->n_edges` increment, and `','`/`')'` step of `brep_stepimp_extract_loop_edges`. -/
private theorem wp_loop_edges_commit {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {J : Cont [i64, i64]}
    {idxPtr bufPtr entsPtr outPtr edgesPtr rfOeBv rfEcBv oebBv dn : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {stL : StepImpSceneOutModel}
    {ecId oeb pAfterRef : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {h1 h2 h3 h4 h5 h6 h7 : Ty.bool = i64.mask}
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hEdgeCurve : Γ.Has "brep_stepimp_parse_edge_curve" brepStepimpParseEdgeCurveSpec)
    (hMax : raw.length ≤ stepImpMaxLen)
    (hEcLo : (rfEcBv &&& 0xFFFFFFFF#64).toNat = ecId)
    (hObBit : ((oebBv >>> 1#64) &&& 1#64).toNat = oeb) (_hObLe : oeb ≤ 1)
    (hOeHi : (rfOeBv >>> 32#64).toNat = pAfterRef) (hPaLe : pAfterRef ≤ raw.length)
    (hml : (cell64 (outPtr + 24#64) edgesPtr ⋆
            cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
            cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
            StepImpRecArray 160 StepImpEdgeAt edgesPtr stL.edges caps.capEdges ⋆ R) ml)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hCap : stL.edges.length ≥ caps.capEdges →
      ∀ m', (cell64 (outPtr + 24#64) edgesPtr ⋆
        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
             stepImpSlot64 (outPtr + 40#64) ⋆ region edgesPtr (caps.capEdges * 160) ⋆ R) m' →
        Q (5, ()) m')
    (hEcNone : stL.edges.length < caps.capEdges → stepImpParseEdgeCurvePure raw ents ecId = none →
      ∀ m', (cell64 (outPtr + 24#64) edgesPtr ⋆
        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
             stepImpSlot64 (outPtr + 40#64) ⋆ region edgesPtr (caps.capEdges * 160) ⋆ R) m' →
        Q (6, ()) m')
    (hWsFail : ∀ ed0, stL.edges.length < caps.capEdges →
      stepImpParseEdgeCurvePure raw ents ecId = some ed0 →
      (match stepImpSkipWs raw pAfterRef with
       | none => True
       | some pNext => pNext ≥ raw.length ∨
           (stepImpByteAt raw pNext ≠ 44 ∧ stepImpByteAt raw pNext ≠ 41)) →
      ∀ m', (cell64 (outPtr + 24#64) edgesPtr ⋆
        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
             stepImpSlot64 (outPtr + 40#64) ⋆ region edgesPtr (caps.capEdges * 160) ⋆ R) m' →
        Q (6, ()) m')
    (hNextComma : ∀ ed0 pNext m', stL.edges.length < caps.capEdges →
      stepImpParseEdgeCurvePure raw ents ecId = some ed0 →
      stepImpSkipWs raw pAfterRef = some pNext → pNext < raw.length →
      stepImpByteAt raw pNext = 44 →
      (cell64 (outPtr + 24#64) edgesPtr ⋆ cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 ({ stL with edges := stL.edges ++
         [if oeb == 0 then { ed0 with sameSense := 1 - ed0.sameSense } else ed0] }).edges.length) ⋆
       StepImpRecArray 160 StepImpEdgeAt edgesPtr ({ stL with edges := stL.edges ++
         [if oeb == 0 then { ed0 with sameSense := 1 -
           ed0.sameSense } else ed0] }).edges caps.capEdges ⋆ R) m' →
      J (BitVec.ofNat 64 pNext + 1#64, dn, ()) m')
    (hNextClose : ∀ ed0 pNext m', stL.edges.length < caps.capEdges →
      stepImpParseEdgeCurvePure raw ents ecId = some ed0 →
      stepImpSkipWs raw pAfterRef = some pNext → pNext < raw.length →
      stepImpByteAt raw pNext = 41 →
      (cell64 (outPtr + 24#64) edgesPtr ⋆ cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 ({ stL with edges := stL.edges ++
         [if oeb == 0 then { ed0 with sameSense := 1 - ed0.sameSense } else ed0] }).edges.length) ⋆
       StepImpRecArray 160 StepImpEdgeAt edgesPtr ({ stL with edges := stL.edges ++
         [if oeb == 0 then { ed0 with sameSense := 1 -
           ed0.sameSense } else ed0] }).edges caps.capEdges ⋆ R) m' →
      J (BitVec.ofNat 64 pNext, 1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 40,
        ())) fun p40 =>
      Expr.load i64 (Arg.var p40.1) fun ne =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 32,
        ())) fun p32 =>
      Expr.load i64 (Arg.var p32.1) fun cap =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h1)
        (Arg.var ne, Arg.var cap, ())) fun cCap =>
      Expr.jnz (Arg.var cCap.1) (Expr.ret (Arg.imm 5, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 24,
          ())) fun p24 =>
        Expr.load i64 (Arg.var p24.1) fun ePtr =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
          (Arg.var rfEcBv, Arg.imm 0xFFFFFFFF#64, ())) fun ecIdBv =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var ne, Arg.imm 160,
          ())) fun eMul =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ePtr, Arg.var eMul.1,
          ())) fun eSlot =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_edge_curve"
          (Arg.var idxPtr, Arg.var ecIdBv.1, Arg.var eSlot.1, ()) fun rcEc =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h2)
          (Arg.var rcEc.1, Arg.imm 1, ())) fun cEc =>
        Expr.jnz (Arg.var cEc.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ne, Arg.imm 1,
                ())) fun ne1 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 40,
                ())) fun p40b =>
              Expr.store (t := i64) (Arg.var ne1.1) (Arg.var p40b.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
                  (Arg.var rfOeBv, Arg.imm 32, ())) fun pAft =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var pAft.1,
                    ()) fun pW =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
                  (Arg.var pW.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cW1 =>
                Expr.jnz (Arg.var cW1.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h4)
                    (Arg.var pW.1, Arg.var (BitVec.ofNat 64 raw.length), ())) fun cW2 =>
                  Expr.jnz (Arg.var cW2.1) (Expr.ret (Arg.imm 6, ()))
                    (Expr.group (sig := [[i64, i64]])
                      (fun _ => Blocks.cons (fun pr => Expr.jump J (Arg.var pr.1, Arg.var pr.2.1,
                        ())) Blocks.nil)
                      fun Js =>
                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var bufPtr,
                        Arg.var pW.1, ())) fun pa =>
                      Expr.load i8 (Arg.var pa.1) fun b1 =>
                      Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var b1, ())) fun b1z =>
                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h5)
                        (Arg.var b1z.1, Arg.imm 44, ())) fun c44 =>
                      Expr.jnz (Arg.var c44.1)
                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var pW.1,
                          Arg.imm 1, ())) fun pW1 =>
                         Expr.jump Js.1 (Arg.var pW1.1, Arg.var dn, ()))
                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var bufPtr,
                          Arg.var pW.1, ())) fun pb =>
                         Expr.load i8 (Arg.var pb.1) fun b2 =>
                         Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var b2,
                           ())) fun b2z =>
                         Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h6)
                           (Arg.var b2z.1, Arg.imm 41, ())) fun c41 =>
                         Expr.jnz (Arg.var c41.1) (Expr.jump Js.1 (Arg.var pW.1, Arg.imm 1, ()))
                           (Expr.ret (Arg.imm 6, ()))))))) Blocks.nil)
            fun Jf =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64) (Arg.var oebBv, Arg.imm 1,
              ())) fun ob1 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64) (Arg.var ob1.1, Arg.imm 1,
              ())) fun ob2 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h7)
              (Arg.var ob2.1, Arg.imm 0, ())) fun cOb =>
            Expr.jnz (Arg.var cOb.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var ne, Arg.imm 160,
                ())) fun fm1 =>
               Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ePtr, Arg.var fm1.1,
                 ())) fun fs1 =>
               Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var ne, Arg.imm 160,
                 ())) fun fm2 =>
               Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ePtr, Arg.var fm2.1,
                 ())) fun fs2 =>
               Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var fs2.1, Arg.imm 8,
                 ())) fun fp2 =>
               Expr.load i32 (Arg.var fp2.1) fun oldSs =>
               Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.sub i32) (Arg.imm 1, Arg.var oldSs,
                 ())) fun newSs =>
               Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var fs1.1, Arg.imm 8,
                 ())) fun fp1 =>
               Expr.store (t := i32) (Arg.var newSs.1) (Arg.var fp1.1) (Expr.jump Jf.1 ()))
              (Expr.jump Jf.1 ())))) ml := by
  have hLt64 := si_maxLen_lt; have hOutLt64 := si_maxOut_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  obtain ⟨mA, mRest, huA, hdA, hmA, hmRest⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hml :
      (StepImpRecArray 160 StepImpEdgeAt edgesPtr stL.edges caps.capEdges ⋆
       (cell64 (outPtr + 24#64) edgesPtr ⋆ cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆ R)) ml)
  have hEdLe := hmA.1; have hCapMax := hmA.2.1
  have hEdPtrNe := hmA.2.2.1; have hEdWrap := hmA.2.2.2.1
  have hNeNat : (BitVec.ofNat 64 stL.edges.length).toNat = stL.edges.length :=
    si_bv64_ofNat_toNat (by omega)
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hGe : stL.edges.length ≥ caps.capEdges := by
        have hc : caps.capEdges % 2 ^ 64 ≤ stL.edges.length % 2 ^ 64 := by assumption
        unfold stepImpMaxOut at hCapMax; omega
      exact hCap hGe ml (si_edges_weaken hml)
    · ftactic =>
      have hLt : stL.edges.length < caps.capEdges := by
        have hc : ¬ caps.capEdges % 2 ^ 64 ≤ stL.edges.length % 2 ^ 64 := by assumption
        unfold stepImpMaxOut at hCapMax; omega
      have hSlot := si_slot_ptr_ok hLt hEdPtrNe hEdWrap (by decide)
      dsimp only at hSlot
      have hPop := recArray_pop_slot (by decide) hLt hmA
      have hmPop : (region (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160)) 160 ⋆
          (StepImpRecList 160 StepImpEdgeAt edgesPtr stL.edges ⋆
           region (edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160))
             ((caps.capEdges - (stL.edges.length + 1)) * 160) ⋆
           cell64 (outPtr + 24#64) edgesPtr ⋆
           cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
           cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆ R)) ml := by
        have := sep_iff.mpr ⟨mA, mRest, huA, hdA, hPop, hmRest⟩
        exact sep_cast (by sep_perm!) this
      have hRoPop : ∀ mR',
          (StepImpRecList 160 StepImpEdgeAt edgesPtr stL.edges ⋆
           region (edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160))
             ((caps.capEdges - (stL.edges.length + 1)) * 160) ⋆
           cell64 (outPtr + 24#64) edgesPtr ⋆
           cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
           cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆ R) mR' →
          StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR' :=
        fun mR' hR' =>
          si_ro_lift_idx
            (P := StepImpRecList 160 StepImpEdgeAt edgesPtr stL.edges ⋆
                  region (edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160))
                    ((caps.capEdges - (stL.edges.length + 1)) * 160) ⋆
                  cell64 (outPtr + 24#64) edgesPtr ⋆
                  cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                  cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length))
            hRo mR' (sep_cast (by sep_perm!) hR')
      have hSlotEq : edgesPtr + BitVec.ofNat 64 stL.edges.length * 160#64 =
          edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160) := hSlot.2.2.2
      apply wp_call_stepimp_parse_edge_curve hEdgeCurve hSlot.1 hSlot.2.2.1
        (eidBv := rfEcBv &&& 0xFFFFFFFF#64) (outPtr := edgesPtr +
          BitVec.ofNat 64 (stL.edges.length * 160))
        hmPop hRoPop rfl rfl (by dsimp only [Arg.val]; exact hSlotEq)
      · intro hEcN m1 hm1
        rw [hEcLo] at hEcN
        dsimp only [stepImpErrSyntaxRc]
        sym => fsteps_nogrp; ftactic =>
        have hRej : (StepImpRecArray 160 StepImpEdgeAt edgesPtr stL.edges caps.capEdges ⋆
            (cell64 (outPtr + 24#64) edgesPtr ⋆
              cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
             cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆ R)) m1 := by
          obtain ⟨mB, mC, huB, hdB, hmB, hmC⟩ := sep_iff.mp
            (sep_cast (by sep_perm!) hm1 :
              ((StepImpRecList 160 StepImpEdgeAt edgesPtr stL.edges ⋆
                (region (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160)) 160 ⋆
                 region (edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160))
                   ((caps.capEdges - (stL.edges.length + 1)) * 160))) ⋆
               (cell64 (outPtr + 24#64) edgesPtr ⋆
                 cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆ R)) m1)
          have hRem : (caps.capEdges - stL.edges.length) * 160 =
              160 + (caps.capEdges - (stL.edges.length + 1)) * 160 := by
            have : caps.capEdges - stL.edges.length = 1 +
              (caps.capEdges - (stL.edges.length + 1)) := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          have hOff2 : edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160) + 160#64 =
              edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1
            rw [Nat.add_mul, Nat.one_mul]
          have hReg : (region (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160))
              ((caps.capEdges - stL.edges.length) * 160)) =
              (region (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160)) 160 ⋆
               region (edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160))
                 ((caps.capEdges - (stL.edges.length + 1)) * 160)) := by
            rw [hRem, region_split (by unfold stepImpMaxOut at hCapMax; omega), hOff2]
          exact sep_iff.mpr ⟨mB, mC, huB, hdB,
            ⟨hEdLe, hCapMax, hEdPtrNe, hEdWrap, by rwa [hReg]⟩, hmC⟩
        exact hEcNone hLt hEcN m1 (si_edges_weaken (sep_cast (by sep_perm!) hRej))
      · intro ed0 hEcS m1 hm1
        rw [hEcLo] at hEcS
        have hSsLe := si_parseEdgeCurve_sameSense_le1 hEcS
        dsimp only [stepImpOkRc]
        let edF : StepImpEdgeModel :=
          if oeb == 0 then { ed0 with sameSense := 1 - ed0.sameSense } else ed0
        let st1 : StepImpSceneOutModel := { stL with edges := stL.edges ++ [edF] }
        sym => fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [])
          (P := fun () m2 =>
            (StepImpEdgeAt (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160)) edF ⋆
             (StepImpRecList 160 StepImpEdgeAt edgesPtr stL.edges ⋆
              region (edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160))
                ((caps.capEdges - (stL.edges.length + 1)) * 160) ⋆
              cell64 (outPtr + 24#64) edgesPtr ⋆
              cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
              cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆ R)) m2)
        · rintro _ ⟨⟩ m2 hm2
          have hm2n : (cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
              (StepImpEdgeAt (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160)) edF ⋆
               StepImpRecList 160 StepImpEdgeAt edgesPtr stL.edges ⋆
               region (edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160))
                 ((caps.capEdges - (stL.edges.length + 1)) * 160) ⋆
               cell64 (outPtr + 24#64) edgesPtr ⋆
               cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆ R)) m2 :=
            sep_cast (by sep_perm!) hm2
          clear hm2
          sym => fsteps_nogrp; ftactic =>
          rename_i m3 hm3
          have hAdd1 : BitVec.ofNat 64 stL.edges.length + 1#64 =
              BitVec.ofNat 64 (stL.edges.length + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hNeNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          rw [hAdd1] at hm3
          have hm3Arr : (cell64 (outPtr + 24#64) edgesPtr ⋆
              cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
              cell64 (outPtr + 40#64) (BitVec.ofNat 64 st1.edges.length) ⋆
              StepImpRecArray 160 StepImpEdgeAt edgesPtr st1.edges caps.capEdges ⋆ R) m3 := by
            have hLen1 : st1.edges.length = stL.edges.length + 1 := by simp [st1]
            rw [hLen1]
            obtain ⟨mP, mQ, huP, hdP, hmP, hmQ⟩ := sep_iff.mp
              (sep_cast (by sep_perm!) hm3 :
                ((StepImpEdgeAt (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160)) edF ⋆
                  (StepImpRecList 160 StepImpEdgeAt edgesPtr stL.edges ⋆
                   region (edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160))
                     ((caps.capEdges - (stL.edges.length + 1)) * 160))) ⋆
                 (cell64 (outPtr + 24#64) edgesPtr ⋆
                  cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                  cell64 (outPtr + 40#64) (BitVec.ofNat 64 (stL.edges.length + 1)) ⋆ R)) m3)
            exact sep_cast (by sep_perm!)
              (sep_iff.mpr ⟨mP, mQ, huP, hdP,
                recArray_push_slot hLt hCapMax hEdPtrNe hEdWrap hmP, hmQ⟩)
          have hBuf3 := (stepImpIdxRo_props (sep_cast (by sep_perm!) hm3Arr :
            ((cell64 (outPtr + 24#64) edgesPtr ⋆
              cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
              cell64 (outPtr + 40#64) (BitVec.ofNat 64 st1.edges.length) ⋆
              StepImpRecArray 160 StepImpEdgeAt edgesPtr st1.edges caps.capEdges) ⋆
                R) m3) hRo).2.2.2.2.2.2.2.2.2.1
          have hSh32 : (32 : BitVec 64) = 32#64 := rfl
          have hPaNe := si_bv64_ne_err (p := rfOeBv >>> (32 : BitVec 64))
            (by rw [hSh32, hOeHi]; exact hPaLe) hMax
          apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3
            (posBv := rfOeBv >>> (32 : BitVec 64))
            (Or.inr (by rw [hSh32, hOeHi]; exact hPaLe))
          rw [ite_eq_right hPaNe, hSh32, hOeHi]
          cases hWn : stepImpSkipWs raw pAfterRef with
          | none =>
            dsimp only [stepImpOptOffBv, stepImpErr]
            sym => fsteps_nogrp; ftactic =>
            exact hWsFail ed0 hLt hEcS (by rw [hWn]; trivial) m3 (si_edges_weaken hm3Arr)
          | some pNext =>
            dsimp only [stepImpOptOffBv]
            have hWnb := si_skipWs_bounds hPaLe hWn
            have hWnNe := si_bv64_ofNat_ne_err hWnb.2 hMax
            have hWnNat := si_bv64_ofNat_toNat (n := pNext) (by omega)
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hGeL : pNext ≥ raw.length := by
                  have hc : raw.length % 2 ^ 64 ≤ pNext % 2 ^ 64 := by assumption
                  unfold stepImpMaxLen at hMax; omega
                exact hWsFail ed0 hLt hEcS (by rw [hWn]; exact Or.inl hGeL) m3
                  (si_edges_weaken hm3Arr)
              · ftactic =>
                have hLtL : pNext < raw.length := by
                  have hc : ¬ raw.length % 2 ^ 64 ≤ pNext % 2 ^ 64 := by assumption
                  unfold stepImpMaxLen at hMax; omega
                apply wp_join_group (ts := [i64, i64]) (P := J)
                · rintro _ ⟨p', dn', ⟨⟩⟩ mJ hJ; exact hJ
                · intro Jc hJc
                  have hLdByte := hBuf3.2 pNext hLtL
                  sym => fsteps_nogrp; ftactic =>
                  refine ⟨(raw[pNext]'hLtL).toBitVec, hLdByte, ?_⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have h44 : stepImpByteAt raw pNext = 44 := by
                        have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 44)
                        rw [si_bv64_byte_load] at h; exact h
                      exact hNextComma ed0 pNext m3 hLt hEcS hWn hLtL h44 hm3Arr
                    · ftactic =>
                      have hNe44 : stepImpByteAt raw pNext ≠ 44 := by
                        intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 44)
                        apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load, h]; rfl
                      refine ⟨(raw[pNext]'hLtL).toBitVec, hLdByte, ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have h41 : stepImpByteAt raw pNext = 41 := by
                            have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ =
                              41)
                            rw [si_bv64_byte_load] at h; exact h
                          exact hNextClose ed0 pNext m3 hLt hEcS hWn hLtL h41 hm3Arr
                        · ftactic =>
                          have hNe41 : stepImpByteAt raw pNext ≠ 41 := by
                            intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 41)
                            apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load, h]; rfl
                          exact hWsFail ed0 hLt hEcS (by rw [hWn]; exact Or.inr ⟨hNe44, hNe41⟩)
                            m3 (si_edges_weaken hm3Arr)
        · intro Jf hJf
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hOb0 : oeb = 0 := by
                have h := congrArg BitVec.toNat (by assumption : (oebBv >>> 1 &&& 1#64) = 0)
                rw [show (oebBv >>> (1 : Nat)) = (oebBv >>> 1#64) from rfl, hObBit] at h
                exact h
              have hEdEq : edF = { ed0 with sameSense := 1 - ed0.sameSense } := by simp [edF, hOb0]
              rw [si_edge_split_ss] at hm1
              have hm1s : (cell (t := i32) (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160) +
                8#64)
                  (BitVec.ofNat 32 ed0.sameSense) ⋆
                  (EdgeNoSs (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160)) ed0 ⋆
                   StepImpRecList 160 StepImpEdgeAt edgesPtr stL.edges ⋆
                   region (edgesPtr + BitVec.ofNat 64 ((stL.edges.length + 1) * 160))
                     ((caps.capEdges - (stL.edges.length + 1)) * 160) ⋆
                   cell64 (outPtr + 24#64) edgesPtr ⋆
                   cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                   cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆ R)) m1 :=
                sep_cast (by sep_perm!) hm1
              clear hm1
              have hSlotEq' : edgesPtr + BitVec.ofNat 64 stL.edges.length * (160 : BitVec 64) =
                  edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160) := hSlotEq
              dsimp only; rw [hSlotEq']
              sym => fsteps_nogrp; ftactic =>
              rename_i m2 hm2
              have hFlip : 1#32 - BitVec.ofNat 32 ed0.sameSense =
                  BitVec.ofNat 32 (1 - ed0.sameSense) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                have : ed0.sameSense = 0 ∨ ed0.sameSense = 1 := by omega
                rcases this with hs | hs <;> simp [hs]
              rw [hFlip] at hm2
              have hNo : EdgeNoSs (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160))
                  { ed0 with sameSense := 1 - ed0.sameSense } =
                  EdgeNoSs (edgesPtr + BitVec.ofNat 64 (stL.edges.length * 160)) ed0 := rfl
              rw [hEdEq, si_edge_split_ss, hNo]; exact sep_cast (by sep_perm!) hm2
            · ftactic =>
              have hObNe0 : oeb ≠ 0 := by
                intro h0; apply (by assumption : ¬ (oebBv >>> 1 &&& 1#64) = 0)
                apply BitVec.eq_of_toNat_eq
                rw [show (oebBv >>> (1 : Nat)) = (oebBv >>> 1#64) from rfl,
                  show (1 : BitVec 64) = 1#64 from rfl, hObBit, h0]; rfl
              have hEdEq : edF = ed0 := by simp [edF, beq_eq_false_iff_ne.mpr hObNe0]
              rw [hEdEq]; exact hm1

/-- 25a. `brep_stepimp_extract_loop_edges_wp` -/
public theorem brep_stepimp_extract_loop_edges_wp (Γ : Env)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hParseBool : Γ.Has "brep_stepimp_parse_bool" brepStepimpParseBoolSpec)
    (hEdgeCurve : Γ.Has "brep_stepimp_parse_edge_curve" brepStepimpParseEdgeCurveSpec) :
    ∀ xs m Q X, brepStepimpExtractLoopEdgesSpec xs m Q X →
      Func.wp Γ brep_stepimp_extract_loop_edges.body xs m Q X := by
  dsimp [brep_stepimp_extract_loop_edges]
  rintro ⟨idxPtr, lpBv, outPtr, ⟨⟩⟩ m Q X
    ⟨bufPtr, entsPtr, edgesPtr, raw, ents, caps, st, R, hLpLt, hm, hRo, hPost⟩
  unfold Func.wp brep_stepimp_extract_loop_edges_body
  have hIdxP := stepImpIdxRo_props (sep_cast (by sep_perm!) hm :
    ((cell64 (outPtr + 24#64) edgesPtr ⋆ cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
      cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
      StepImpRecArray 160 StepImpEdgeAt edgesPtr st.edges caps.capEdges) ⋆ R) m) hRo
  rcases hIdxP with ⟨_, _, _, hMax, hEntMax, hL0, hL8, hL16, hL24, hBufM, hEntsM, hSl⟩
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  have hLpFld := si_ent_load_field hEntsM hLpLt
  have hLpInfo := hEntsM.2 lpBv.toNat hLpLt
  have hLpSl := hSl lpBv.toNat hLpLt
  have hLpBvEq : BitVec.ofNat 64 lpBv.toNat = lpBv := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hLpBvEq] at hLpFld
  apply wp_load_ro64 hL0
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL8
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL16
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL24
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro32 hLpFld.2.2.1
  have hPoffNat : (BitVec.setWidth 64
      (BitVec.ofNat 32 (ents[lpBv.toNat]'hLpLt).payloadOff)).toNat =
      (ents[lpBv.toNat]'hLpLt).payloadOff := by
    rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLpInfo.2.2.1]
  have hPoffNe := si_bv64_ne_err (by rw [hPoffNat]; omega) hMax
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM
    (posBv := BitVec.setWidth 64 (BitVec.ofNat 32 (ents[lpBv.toNat]'hLpLt).payloadOff))
    (Or.inr (by rw [hPoffNat]; omega))
  rw [ite_eq_right hPoffNe, hPoffNat]
  cases hS0 : stepImpSkipOpenName raw (ents[lpBv.toNat]'hLpLt).payloadOff with
  | none =>
    dsimp only [stepImpOptOffBv]
    apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpErr)
    rw [ite_eq_left rfl]; dsimp only [stepImpErr]
    sym => fsteps_nogrp; ftactic =>
    unfold stepImpExtractLoopEdgesPure at hPost
    simp only [si_ent_getD hLpLt, hS0, bind, Option.bind] at hPost
    exact hPost m (si_edges_weaken hm)
  | some p0 =>
    dsimp only [stepImpOptOffBv]
    have h0b := si_skipOpenName_bounds (by omega) hS0
    have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
    have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
    apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := BitVec.ofNat 64 p0)
    rw [ite_eq_right h0ne, h0nat]; dsimp only [Arg.val]
    rw [show (40 : BitVec 64).toNat = 40 from rfl, show (1 : BitVec 64).toNat = 1 from rfl]
    cases hM0 : stepImpMatchChunk raw p0 40 1 with
    | none =>
      dsimp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      unfold stepImpExtractLoopEdgesPure at hPost
      simp only [si_ent_getD hLpLt, hS0, hM0, bind, Option.bind] at hPost
      exact hPost m (si_edges_weaken hm)
    | some elP0 =>
      dsimp only [stepImpOptOffBv]
      have hEl0b := si_matchChunk_bounds hM0
      have hEl0Ne := si_bv64_ofNat_ne_err hEl0b.2 hMax
      have hEl0Nat := si_bv64_ofNat_toNat (n := elP0) (by omega)
      sym => fsteps_nogrp; ftactic =>
      floop_inv
        (inv := fun (p, dn, ()) ml =>
          ∃ (stL : StepImpSceneOutModel) (fuel : Nat),
            (cell64 (outPtr + 24#64) edgesPtr ⋆
             cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
             cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
             StepImpRecArray 160 StepImpEdgeAt edgesPtr stL.edges caps.capEdges ⋆ R) ml ∧
            p.toNat ≤ raw.length ∧ (dn = 0 ∨ dn = 1) ∧
            (dn = 0 → raw.length - p.toNat + 1 ≤ fuel ∧
              stepImpExtractLoopEdgesPure raw ents caps (ents.getD lpBv.toNat default) st =
                stepImpExtractLoopEdgesFuel raw ents caps fuel p.toNat stL) ∧
            (dn = 1 →
              stepImpExtractLoopEdgesPure raw ents caps (ents.getD lpBv.toNat default) st =
                .ok stL))
        (μ := fun (p, dn, ()) => (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
      · fjump
        refine ⟨st, raw.length - elP0 + 1, hm, by rw [hEl0Nat]; exact hEl0b.2, Or.inl rfl,
          fun _ => ⟨by rw [hEl0Nat]; exact Nat.le_refl _, by
            unfold stepImpExtractLoopEdgesPure
            simp only [si_ent_getD hLpLt, hS0, hM0, bind, Option.bind, hEl0Nat]⟩,
          fun h => absurd h (by decide)⟩
      · rename_i ml hMeas stL fuel hml hPLe hDn hE0 hE1
        have hIdxL := stepImpIdxRo_props (sep_cast (by sep_perm!) hml :
          ((cell64 (outPtr + 24#64) edgesPtr ⋆
            cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
            cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
            StepImpRecArray 160 StepImpEdgeAt edgesPtr stL.edges caps.capEdges) ⋆ R) ml) hRo
        rcases hIdxL with ⟨_, _, _, _, _, _, _, _, _, hBufL, hEntsL, _⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hd0 : dn = 0 := by assumption
            obtain ⟨hFuelGe, hResEq⟩ := hE0 hd0
            cases fuel with
            | zero => omega
            | succ fuel' =>
              have hPne := si_bv64_ne_err hPLe hMax
              apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufL (posBv := p) (Or.inr hPLe)
              rw [ite_eq_right hPne]
              cases hRfOe : stepImpParseRef raw p.toNat with
              | none =>
                dsimp only [stepImpOptRefBv]
                sym => fsteps_nogrp; ftactic =>
                rw [hResEq] at hPost; unfold stepImpExtractLoopEdgesFuel at hPost
                simp only [hRfOe] at hPost; exact hPost ml (si_edges_weaken hml)
              | some prOe =>
                rcases prOe with ⟨oeId, pAfterRef⟩
                dsimp only [stepImpOptRefBv]
                have hOeb := si_parseRef_bounds hPLe hRfOe
                have hOeNe := si_optRef_ne_zero (en := pAfterRef) hOeb.1 hOeb.2.1
                have hOeLo := si_bv64_pack32_lo (en := pAfterRef) hOeb.2.1
                have hOeHi := si_bv64_pack32_shr (en := pAfterRef) (id := oeId)
                  (by unfold stepImpMaxLen at hMax; omega) hOeb.2.1
                sym => fsteps_nogrp; ftactic =>
                apply wp_call_stepimp_find_entity hFind hNEq hEntsL
                dsimp only [Arg.val]
                rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl, hOeLo]
                cases hOeI : stepImpFindEntity ents oeId with
                | none =>
                  dsimp only [stepImpOptOffBv, stepImpErr]
                  sym => fsteps_nogrp; ftactic =>
                  rw [hResEq] at hPost; unfold stepImpExtractLoopEdgesFuel at hPost
                  simp only [hRfOe, hOeI] at hPost; exact hPost ml (si_edges_weaken hml)
                | some oeI =>
                  dsimp only [stepImpOptOffBv]
                  have hOeLt := si_findEntity_lt hOeI
                  have hOeIdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hOeLt)
                    (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
                  have hOeFld := si_ent_load_field hEntsL hOeLt
                  have hOeInfo := hEntsL.2 oeI hOeLt
                  have hOeSl := hSl oeI hOeLt
                  sym => fsteps_nogrp; ftactic =>
                  refine ⟨BitVec.ofNat 32 (ents[oeI]'hOeLt).kind, hOeFld.2.1, ?_⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hNeK : (ents[oeI]'hOeLt).kind ≠ stepImpKOrientedEdge := by
                        intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
                      rw [hResEq] at hPost; unfold stepImpExtractLoopEdgesFuel at hPost
                      simp only [hRfOe, hOeI, si_ent_getD hOeLt, bne_iff_ne, eq_true hNeK,
                        ↓reduceIte] at hPost
                      exact hPost ml (si_edges_weaken hml)
                    · ftactic =>
                      have hEqK : (ents[oeI]'hOeLt).kind = stepImpKOrientedEdge := by
                        have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOeInfo.2.1] at h; exact h
                      refine ⟨BitVec.ofNat 32 (ents[oeI]'hOeLt).payloadOff, hOeFld.2.2.1, ?_⟩
                      have hOePoEq : BitVec.setWidth 64
                          (BitVec.ofNat 32 (ents[oeI]'hOeLt).payloadOff) =
                          BitVec.ofNat 64 (ents[oeI]'hOeLt).payloadOff := by
                        apply BitVec.eq_of_toNat_eq
                        rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt hOeInfo.2.2.1, Nat.mod_eq_of_lt (by omega)]
                      sym => fsteps_nogrp; ftactic =>
                      rw [hOePoEq]; dsimp only
                      apply wp_loop_edges_parse_oe hSkipName hSkipWs hMatch hParseRef hParseBool
                        hMax (by omega) hBufL
                      · intro hOeNone
                        rw [hResEq] at hPost; unfold stepImpExtractLoopEdgesFuel at hPost
                        simp only [hRfOe, hOeI, si_ent_getD hOeLt, hEqK, bne_self_eq_false,
                          Bool.false_eq_true, ↓reduceIte] at hPost
                        have hN : (do
                            let oep0 ← stepImpSkipOpenName raw (ents[oeI]'hOeLt).payloadOff
                            let oep1 ← stepImpMatchChunk raw oep0 42 1
                            let oep2 ← stepImpSkipWs raw oep1
                            let oep3 ← stepImpMatchChunk raw oep2 44 1
                            let oep4 ← stepImpSkipWs raw oep3
                            let oep5 ← stepImpMatchChunk raw oep4 42 1
                            let oep6 ← stepImpSkipWs raw oep5
                            let oep7 ← stepImpMatchChunk raw oep6 44 1
                            let (ecId, oep8) ← stepImpParseRef raw oep7
                            let oep9 ← stepImpSkipWs raw oep8
                            let oep10 ← stepImpMatchChunk raw oep9 44 1
                            let (oeb, _) ← stepImpParseBool raw oep10
                            some (ecId, oeb)) = none := hOeNone
                        rw [hN] at hPost; exact hPost ml (si_edges_weaken hml)
                      · intro ecId oeb rfEcBv oebBv hOeSome hEcLo hObBit hObLe
                        dsimp only
                        have hOeSome' : (do
                            let oep0 ← stepImpSkipOpenName raw (ents[oeI]'hOeLt).payloadOff
                            let oep1 ← stepImpMatchChunk raw oep0 42 1
                            let oep2 ← stepImpSkipWs raw oep1
                            let oep3 ← stepImpMatchChunk raw oep2 44 1
                            let oep4 ← stepImpSkipWs raw oep3
                            let oep5 ← stepImpMatchChunk raw oep4 42 1
                            let oep6 ← stepImpSkipWs raw oep5
                            let oep7 ← stepImpMatchChunk raw oep6 44 1
                            let (ecId, oep8) ← stepImpParseRef raw oep7
                            let oep9 ← stepImpSkipWs raw oep8
                            let oep10 ← stepImpMatchChunk raw oep9 44 1
                            let (oeb, _) ← stepImpParseBool raw oep10
                            some (ecId, oeb)) = some (ecId, oeb) := hOeSome
                        have hStepUnf : stepImpExtractLoopEdgesPure raw ents caps
                            (ents.getD lpBv.toNat default) st =
                            (if stL.edges.length ≥ caps.capEdges then .errCap
                             else match stepImpParseEdgeCurvePure raw ents ecId with
                               | none => .errSyntax
                               | some ed0 =>
                                 let ed := if oeb == 0 then { ed0 with sameSense := 1 -
                                   ed0.sameSense } else ed0
                                 let st' := { stL with edges := stL.edges ++ [ed] }
                                 match stepImpSkipWs raw pAfterRef with
                                 | none => .errSyntax
                                 | some pNext =>
                                   if pNext ≥ raw.length then .errSyntax
                                   else if stepImpByteAt raw pNext == 44 then
                                     stepImpExtractLoopEdgesFuel raw ents caps fuel' (pNext + 1) st'
                                   else if stepImpByteAt raw pNext == 41 then .ok st'
                                   else .errSyntax) := by
                          rw [hResEq, stepImpExtractLoopEdgesFuel.eq_2]
                          dsimp only
                          rw [hRfOe]; dsimp only
                          rw [hOeI]; dsimp only
                          rw [si_ent_getD hOeLt, hEqK]
                          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                          rw [hOeSome']; rfl
                        apply wp_loop_edges_commit hSkipWs hEdgeCurve hMax hEcLo hObBit hObLe
                          hOeHi hOeb.2.2.2 hml hRo
                        · intro hGe m' hm'
                          rw [hStepUnf, ite_eq_left hGe] at hPost; exact hPost m' hm'
                        · intro hLt hEcN m' hm'
                          rw [hStepUnf, ite_eq_right (by omega), hEcN] at hPost; exact hPost m' hm'
                        · intro ed0 hLt hEcS hBad m' hm'
                          rw [hStepUnf, ite_eq_right (by omega), hEcS] at hPost
                          cases hW : stepImpSkipWs raw pAfterRef with
                          | none => simp only [hW] at hPost; exact hPost m' hm'
                          | some pN =>
                            rw [hW] at hBad; simp only [hW] at hPost
                            rcases hBad with hGeL | ⟨hN44, hN41⟩
                            · simp only [hGeL, ↓reduceIte] at hPost; exact hPost m' hm'
                            · simp only [beq_eq_false_iff_ne.mpr hN44, beq_eq_false_iff_ne.mpr hN41,
                                Bool.false_eq_true, ↓reduceIte] at hPost
                              by_cases hG : pN ≥ raw.length
                              · simp only [hG, ↓reduceIte] at hPost; exact hPost m' hm'
                              · simp only [hG, ↓reduceIte] at hPost; exact hPost m' hm'
                        · intro ed0 pNext m' hLt hEcS hWn hLtL h44 hm'
                          have hWnb := si_skipWs_bounds hOeb.2.2.2 hWn
                          have hWnNat := si_bv64_ofNat_toNat (n := pNext) (by omega)
                          have hP1Nat : (BitVec.ofNat 64 pNext + 1#64).toNat = pNext + 1 := by
                            rw [BitVec.toNat_add, hWnNat]; simp; omega
                          apply hMeas (BitVec.ofNat 64 pNext + 1#64, dn, ()) m'
                          · dsimp only; simp only [hd0, ↓reduceIte, hP1Nat]; omega
                          · exact ⟨_, fuel', hm', by rw [hP1Nat]; omega, Or.inl hd0,
                              fun _ => ⟨by rw [hP1Nat]; omega, by
                                rw [hStepUnf, ite_eq_right (by omega), hEcS]
                                simp only [hWn, show ¬ (pNext ≥ raw.length) by omega, ↓reduceIte,
                                  h44, beq_self_eq_true, hP1Nat]⟩,
                              fun h => absurd (hd0.symm.trans h) (by decide)⟩
                        · intro ed0 pNext m' hLt hEcS hWn hLtL h41 hm'
                          have hWnb := si_skipWs_bounds hOeb.2.2.2 hWn
                          have hWnNat := si_bv64_ofNat_toNat (n := pNext) (by omega)
                          have h1Ne0 : (1#64 : BitVec 64) ≠ 0 := by decide
                          apply hMeas (BitVec.ofNat 64 pNext, 1#64, ()) m'
                          · dsimp only; simp only [hd0, h1Ne0, ↓reduceIte, hWnNat]; omega
                          · exact ⟨_, fuel', hm', by rw [hWnNat]; omega, Or.inr rfl,
                              fun h => absurd h h1Ne0, fun _ => by
                                rw [hStepUnf, ite_eq_right (by omega), hEcS]
                                simp only [hWn, show ¬ (pNext ≥ raw.length) by omega, ↓reduceIte,
                                  h41, show (41 == 44) = false by decide, Bool.false_eq_true,
                                  beq_self_eq_true]⟩
          · ftactic =>
            have hd1 : dn = 1 := by
              rcases hDn with h0 | h1
              · exfalso; exact (by assumption : dn ≠ 0) h0
              · exact h1
            have hOk := hE1 hd1
            rw [hOk] at hPost; exact hPost ml hml

public theorem wp_call_stepimp_extract_loop_edges {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aLp aOut : Arg Val i64} {idxPtr lpBv outPtr bufPtr entsPtr edgesPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_extract_loop_edges" brepStepimpExtractLoopEdgesSpec)
    (hLpLt : lpBv.toNat < ents.length)
    (hm : (cell64 (outPtr + 24#64) edgesPtr ⋆
           cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
           cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
           StepImpRecArray 160 StepImpEdgeAt edgesPtr st.edges caps.capEdges ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aLp.val = lpBv := by rfl)
    (h3 : aOut.val = outPtr := by rfl)
    (hkOk : ∀ st', stepImpExtractLoopEdgesPure raw ents caps (ents.getD lpBv.toNat default) st =
      .ok st' →
      ∀ m', (cell64 (outPtr + 24#64) edgesPtr ⋆
             cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
             cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
             StepImpRecArray 160 StepImpEdgeAt edgesPtr st'.edges caps.capEdges ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m')
    (hkCap : stepImpExtractLoopEdgesPure raw ents caps (ents.getD lpBv.toNat default) st = .errCap →
      ∀ m', (cell64 (outPtr + 24#64) edgesPtr ⋆
             cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
             stepImpSlot64 (outPtr + 40#64) ⋆
             region edgesPtr (caps.capEdges * 160) ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrCapRc, PUnit.unit)) m')
    (hkSyn : stepImpExtractLoopEdgesPure raw ents caps (ents.getD lpBv.toNat default) st =
      .errSyntax →
      ∀ m', (cell64 (outPtr + 24#64) edgesPtr ⋆
             cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
             stepImpSlot64 (outPtr + 40#64) ⋆
             region edgesPtr (caps.capEdges * 160) ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_extract_loop_edges" (aIdx, aLp, aOut, PUnit.unit) k) m := by
  cases hR : stepImpExtractLoopEdgesPure raw ents caps (ents.getD lpBv.toNat default) st with
  | ok st' =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧
        (cell64 (outPtr + 24#64) edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
         cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
         StepImpRecArray 160 StepImpEdgeAt edgesPtr st'.edges caps.capEdges ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkOk st' hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractLoopEdgesSpec, vals]; rw [h1, h2, h3]
    refine ⟨bufPtr, entsPtr, edgesPtr, raw, ents, caps, st, R, hLpLt, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errCap =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrCapRc ∧
        (cell64 (outPtr + 24#64) edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
         stepImpSlot64 (outPtr + 40#64) ⋆ region edgesPtr (caps.capEdges * 160) ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkCap hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractLoopEdgesSpec, vals]; rw [h1, h2, h3]
    refine ⟨bufPtr, entsPtr, edgesPtr, raw, ents, caps, st, R, hLpLt, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errSyntax =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧
        (cell64 (outPtr + 24#64) edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
         stepImpSlot64 (outPtr + 40#64) ⋆ region edgesPtr (caps.capEdges * 160) ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSyn hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractLoopEdgesSpec, vals]; rw [h1, h2, h3]
    refine ⟨bufPtr, entsPtr, edgesPtr, raw, ents, caps, st, R, hLpLt, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

#assert_std3 si_parseEdgeCurve_sameSense_le1
#assert_std3 si_loopEdgesFuel_pres
#assert_std3 si_loopEdgesPure_pres
#assert_std3 si_boundsFuel_pres
#assert_std3 si_extractFace_pres
#assert_std3 si_shellFacesFuel_pres
#assert_std3 si_extractShell_pres
#assert_std3 si_voidsFuel_pres
#assert_std3 si_maxOut_lt
#assert_std3 si_slot_ptr_ok
#assert_std3 wp_load_ro32
#assert_std3 si_scene_load_props
#assert_std3 si_scene_to_raw_frame
#assert_std3 si_region24_to_6u32
#assert_std3 si_region128_split_face
#assert_std3 brep_stepimp_extract_loop_edges_wp
#assert_std3 wp_call_stepimp_extract_loop_edges

end LeanQbe.T.Examples.BRep.Proofs

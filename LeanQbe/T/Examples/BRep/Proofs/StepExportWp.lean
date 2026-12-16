/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExport
public import LeanQbe.T.Examples.BRep.Spec.StepExport
public import LeanQbe.T.Examples.BRep.Proofs.StepExportMath
import LeanQbe.T.Examples.BRep.Proofs.StepExportCoreWp
import LeanQbe.T.Examples.BRep.Proofs.StepExportValidateWp
import LeanQbe.T.Examples.BRep.Proofs.StepExportEmit1Wp
import LeanQbe.T.Examples.BRep.Proofs.StepExportEmit2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Top-Level `brep_step_export_canonical` WP, Full `29`-Fn `SegCert` & End-to-End Theorems
  (`BRep/Proofs/StepExportWp.lean`)

Closes the verified C0 canonical `GeomVert`-ID STEP AP214 serializer (`<= std3`, `0 sorry`,
`#assert_std3`, FrameCalc V2.8 — zero `bv_omega`, zero `sep_ac`):
* `brep_step_export_canonical_wp` (`29`): exact buffer-length safety, fail-safe `BREP_ERR_OOM` /
  `BREP_ERR_CERT_FAIL`, and byte-for-byte correspondence with `stepExportBytes sc`.
* `brepStepExportSegCert`: full `29`-function `SegCert [] brepStepExport_fns brepStepExportSpecs`.
* `brep_step_export_canonical_soundness`: end-to-end guarantee combining valid ISO-10303-21 / AP214
  framing, exact buffer length, zero vertex aliasing (`GeomVert ↔ CARTESIAN_POINT` bijection),
  zero degenerate `EDGE_CURVE`s, and closed `EDGE_LOOP` vertex chains!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Src.StepExport
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Ref
open scoped LeanQbe.T.FC

/-! ## 1. Call Combinators for Validators & Section Emitters -/

private theorem wp_call_validate_ve {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc : Arg Val i64} {descPtr : BitVec 64} {sc : StepSceneModel} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_validate_verts_edges" brepStepValidateVertsEdgesSpec)
    (hm : (StepSceneAt descPtr sc ⋆ R) m) (hDesc : aDesc.val = descPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 → StepVertsEdgesValid sc) →
      (rc = 6#64 → ¬ StepVertsEdgesValid sc) → wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_step_validate_verts_edges" (aDesc, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' =>
      m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧ (rc = 1#64 → StepVertsEdgesValid sc) ∧
      (rc = 6#64 → ¬ StepVertsEdgesValid sc), X, ?_,
    fun (rc, _) _ ⟨hm', hDisj, hOk, hFail⟩ => hm' ▸ hk rc hDisj hOk hFail,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepValidateVertsEdgesSpec, vals]
  rw [hDesc]
  exact ⟨sc, R, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

private theorem wp_call_validate_topo {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc : Arg Val i64} {descPtr : BitVec 64} {sc : StepSceneModel} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_validate_topo" brepStepValidateTopoSpec)
    (hVE : StepVertsEdgesValid sc)
    (hm : (StepSceneAt descPtr sc ⋆ R) m) (hDesc : aDesc.val = descPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 → StepTopoValid sc) →
      (rc = 6#64 → ¬ StepTopoValid sc) → wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_step_validate_topo" (aDesc, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' =>
      m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧ (rc = 1#64 → StepTopoValid sc) ∧
      (rc = 6#64 → ¬ StepTopoValid sc), X, ?_,
    fun (rc, _) _ ⟨hm', hDisj, hOk, hFail⟩ => hm' ▸ hk rc hDisj hOk hFail,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepValidateTopoSpec, vals]
  rw [hDesc]
  exact ⟨sc, R, hVE, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

private theorem wp_call_validate_loops {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc : Arg Val i64} {descPtr : BitVec 64} {sc : StepSceneModel} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_validate_loops" brepStepValidateLoopsSpec)
    (hTopo : StepTopoValid sc)
    (hm : (StepSceneAt descPtr sc ⋆ R) m) (hDesc : aDesc.val = descPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 → StepLoopsClosedValid sc) →
      (rc = 6#64 → ¬ StepLoopsClosedValid sc) → wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_step_validate_loops" (aDesc, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' =>
      m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧ (rc = 1#64 → StepLoopsClosedValid sc) ∧
      (rc = 6#64 → ¬ StepLoopsClosedValid sc), X, ?_,
    fun (rc, _) _ ⟨hm', hDisj, hOk, hFail⟩ => hm' ▸ hk rc hDisj hOk hFail,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepValidateLoopsSpec, vals]
  rw [hDesc]
  exact ⟨sc, R, hTopo, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

private theorem wp_call_emit_hdr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_header" brepStepEmitHeaderSpec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ stepHeaderBytes) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_step_emit_header" (aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' =>
      (StepBufState buf cap.toNat pos' (emitted ++ stepHeaderBytes) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitHeaderSpec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

private theorem wp_call_emit_hdr_ap242 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_header_ap242" brepStepEmitHeaderAp242Spec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ stepHeaderAp242Bytes) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_step_emit_header_ap242" (aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' =>
      (StepBufState buf cap.toNat pos' (emitted ++ stepHeaderAp242Bytes) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitHeaderAp242Spec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

private theorem wp_call_emit_ftr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_emit_footer" brepStepEmitFooterSpec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ stepFooterBytes) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_step_emit_footer" (aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' =>
      (StepBufState buf cap.toNat pos' (emitted ++ stepFooterBytes) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepEmitFooterSpec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

private theorem wp_call_section {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {nm : String} {secBytes : StepSceneModel → List UInt8}
    {aDesc aBuf aCap aPos : Arg Val i64} {descPtr buf cap pos : BitVec 64}
    {sc : StepSceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has nm (fun (d, b, c, p, ()) m0 Q0 _ =>
      ∃ (sc0 : StepSceneModel) (em0 : List UInt8) (R0 : Mem 64 → Prop),
        StepSceneValid sc0 ∧
        (StepBufState b c.toNat p em0 ⋆ StepSceneAt d sc0 ⋆ R0) m0 ∧
        ∀ (p' : BitVec 64) (m' : Mem 64),
          (StepBufState b c.toNat p' (em0 ++ secBytes sc0) ⋆ StepSceneAt d sc0 ⋆ R0) m' →
          Q0 (p', ()) m' : Spec [i64, i64, i64, i64] [i64]))
    (hValid : StepSceneValid sc)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ StepSceneAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hBuf : aBuf.val = buf := by rfl)
    (hCap : aCap.val = cap := by rfl) (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ secBytes sc) ⋆
        StepSceneAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      nm (aDesc, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos' (emitted ++ secBytes sc) ⋆
      StepSceneAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [vals]
  rw [hDesc, hBuf, hCap, hPos]
  exact ⟨sc, emitted, R, hValid, hm, fun _ _ h' => h'⟩

/-! ## 2. Top-Level `brep_step_export_canonical_wp` (`29`) -/

/-- 29. `brep_step_export_canonical_wp`: exact byte-for-byte STEP AP214 serialization with
strict `[buf, buf + cap)` safety and fail-safe `BREP_ERR_OOM` / `BREP_ERR_CERT_FAIL`. -/
public theorem brep_step_export_canonical_wp (Γ : Env)
    (hValVE : Γ.Has "brep_step_validate_verts_edges" brepStepValidateVertsEdgesSpec)
    (hValTopo : Γ.Has "brep_step_validate_topo" brepStepValidateTopoSpec)
    (hValLoops : Γ.Has "brep_step_validate_loops" brepStepValidateLoopsSpec)
    (hHdr : Γ.Has "brep_step_emit_header" brepStepEmitHeaderSpec)
    (hHdr242 : Γ.Has "brep_step_emit_header_ap242" brepStepEmitHeaderAp242Spec)
    (hVerts : Γ.Has "brep_step_emit_verts" brepStepEmitVertsSpec)
    (hEdges : Γ.Has "brep_step_emit_edges" brepStepEmitEdgesSpec)
    (hHes : Γ.Has "brep_step_emit_hes" brepStepEmitHesSpec)
    (hLoops : Γ.Has "brep_step_emit_loops" brepStepEmitLoopsSpec)
    (hFaces : Γ.Has "brep_step_emit_faces" brepStepEmitFacesSpec)
    (hShells : Γ.Has "brep_step_emit_shells" brepStepEmitShellsSpec)
    (hFtr : Γ.Has "brep_step_emit_footer" brepStepEmitFooterSpec) :
    ∀ xs m Q X, brepStepExportCanonicalSpec xs m Q X →
      Func.wp Γ brep_step_export_canonical.body xs m Q X := by
  dsimp [brep_step_export_canonical]
  rintro ⟨descPtr, bufPtr, capBv, outLenPtr, ⟨⟩⟩ m Q X ⟨sc, oldLen, R, hm, hQ⟩
  unfold Func.wp brep_step_export_canonical_body
  have hmCell : (cell64 outLenPtr oldLen ⋆
      (region bufPtr capBv.toNat ⋆ StepSceneAt descPtr sc ⋆ R)) m := by fperm hm
  have hst0 := store_cell64 (a := outLenPtr) (v0 := oldLen) (v := 0#64) hmCell
  refine ⟨hst0.1, ?_⟩
  dsimp only [Arg.val]
  let m0 := storeMem m i64 outLenPtr 0#64
  have hm0 : (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
      StepSceneAt descPtr sc ⋆ R) m0 := by
    have h := hst0.2; fperm h
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr (Or.inl rfl)
    · ftactic => intro h; exact absurd h (by decide)
    · ftactic =>
        intro _
        have hgt : stepMaxCap < capBv.toNat := by
          have hm : (0x0FFFFFFFFFFFFFFF : BitVec 64).toNat = stepMaxCap := rfl; omega
        exact ⟨Or.inl hgt, hm0⟩
    · ftactic => intro h; exact absurd h (by decide)
    · ftactic =>
        have hCapLe : capBv.toNat ≤ stepMaxCap := by
          have hm : (0x0FFFFFFFFFFFFFFF : BitVec 64).toNat = stepMaxCap := rfl; omega
        apply wp_call_validate_ve hValVE (by fperm hm0 : (StepSceneAt descPtr sc ⋆
            (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m0)
        intro rc1 hD1 hOk1 hFail1
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inr (Or.inr rfl)
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic =>
              intro _
              have hRc6 : rc1 = 6#64 := hD1.resolve_left (by assumption)
              exact ⟨hCapLe, fun hSc => hFail1 hRc6 hSc.1.1, hm0⟩
          · ftactic =>
              have hVE : StepVertsEdgesValid sc := hOk1 (by assumption)
              apply wp_call_validate_topo hValTopo hVE (by fperm hm0 : (StepSceneAt descPtr sc ⋆
                  (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m0)
              intro rc2 hD2 hOk2 hFail2
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr (Or.inr rfl)
                · ftactic => intro h; exact absurd h (by decide)
                · ftactic => intro h; exact absurd h (by decide)
                · ftactic =>
                    intro _
                    have hRc6 : rc2 = 6#64 := hD2.resolve_left (by assumption)
                    exact ⟨hCapLe, fun hSc => hFail2 hRc6 hSc.1, hm0⟩
                · ftactic =>
                    have hTopo : StepTopoValid sc := hOk2 (by assumption)
                    apply wp_call_validate_loops hValLoops hTopo
                      (by fperm hm0 : (StepSceneAt descPtr sc ⋆
                        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m0)
                    intro rc3 hD3 hOk3 hFail3
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr (Or.inr rfl)
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic =>
                          intro _
                          have hRc6 : rc3 = 6#64 := hD3.resolve_left (by assumption)
                          exact ⟨hCapLe, fun hSc => hFail3 hRc6 hSc.2, hm0⟩
                      · ftactic =>
                          have hValid : StepSceneValid sc := ⟨hTopo, hOk3 (by assumption)⟩
                          have hmBuf0 : (StepBufState bufPtr capBv.toNat 0#64 [] ⋆
                              (StepSceneAt descPtr sc ⋆ cell64 outLenPtr 0#64 ⋆ R)) m0 :=
                            stepBufState_init hCapLe (by fperm hm0)
                          have hScIn := stepSceneAt_in_frame
                            (by fperm hm0 : (StepSceneAt descPtr sc ⋆
                              (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m0)
                          rcases hScIn with ⟨_, hFl64, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                            _, _, lFlags, _, _, _, _, _⟩
                          apply wp_join_group (ts := [i64])
                            (P := fun (p1, ()) m1 =>
                              (StepBufState bufPtr capBv.toNat p1
                                ([] ++ stepSceneHeaderBytes sc) ⋆ StepSceneAt descPtr sc ⋆
                                (cell64 outLenPtr 0#64 ⋆ R)) m1)
                          · rintro _Jh ⟨p1, ⟨⟩⟩ m1 h1'
                            apply wp_call_section hVerts hValid h1'; intro p2 m2 h2
                            apply wp_call_section hEdges hValid h2; intro p3 m3 h3
                            apply wp_call_section hHes hValid h3; intro p4 m4 h4
                            apply wp_call_section hLoops hValid h4; intro p5 m5 h5
                            apply wp_call_section hFaces hValid h5; intro p6 m6 h6
                            apply wp_call_section hShells hValid h6; intro p7 m7 h7
                            have h7' : (StepBufState bufPtr capBv.toNat p7
                                ([] ++ stepSceneHeaderBytes sc ++ stepVertsBytes sc ++
                                  stepEdgesBytes sc ++ stepHesBytes sc ++ stepLoopsBytes sc ++
                                  stepFacesBytes sc ++ stepShellsBytes sc) ⋆
                                (StepSceneAt descPtr sc ⋆ cell64 outLenPtr 0#64 ⋆ R)) m7 := by
                              fperm h7
                            apply wp_call_emit_ftr hFtr h7'; intro p8 m8 h8
                            have hAll : (StepBufState bufPtr capBv.toNat p8 (stepExportBytes sc) ⋆
                                (StepSceneAt descPtr sc ⋆ cell64 outLenPtr 0#64 ⋆ R)) m8 := by
                              unfold stepExportBytes
                              simpa only [List.nil_append, List.append_assoc] using h8
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inr (Or.inl rfl)
                              · ftactic => intro h; exact absurd h (by decide)
                              · ftactic =>
                                  intro _
                                  have hOvf : p8 = stepOvf := by assumption
                                  subst hOvf
                                  obtain ⟨hLt, hReg⟩ := stepBufState_extract_ovf hAll
                                  exact ⟨Or.inr ⟨hValid, hLt⟩, by fperm hReg⟩
                              · ftactic => intro h; exact absurd h (by decide)
                              · ftactic => exact Or.inl rfl
                              · ftactic =>
                                  rename_i hmPost
                                  intro _
                                  have hNeOvf : p8 ≠ stepOvf := by assumption
                                  obtain ⟨_, hLenLe, hPosEq, _⟩ :=
                                    stepBufState_extract_ok hNeOvf hAll
                                  refine ⟨hValid, hCapLe, hLenLe, ?_⟩
                                  obtain ⟨_, _, _, hBytes'⟩ := stepBufState_extract_ok hNeOvf
                                    (by fperm hmPost : (StepBufState bufPtr capBv.toNat p8
                                      (stepExportBytes sc) ⋆
                                      (StepSceneAt descPtr sc ⋆ cell64 outLenPtr p8 ⋆ R)) _)
                                  rw [hPosEq] at hBytes'
                                  fperm hBytes'
                              · ftactic => intro h; exact absurd h (by decide)
                              · ftactic => intro h; exact absurd h (by decide)
                          · intro Jh hJh
                            sym => fsteps_nogrp; ftactic =>
                            apply wp_load64_st lFlags
                            have hAndMod : ((BitVec.ofNat 64 sc.flags &&& 1#64) : BitVec 64).toNat =
                                sc.flags % 2 := by
                              rw [BitVec.toNat_and, bv64_ofNat_toNat_st hFl64,
                                show (1#64 : BitVec 64).toNat = 1 from rfl]
                              simp [Nat.and_two_pow_sub_one_eq_mod sc.flags 1]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hMod1 : sc.flags % 2 = 1 := by
                                    have hNe : (BitVec.ofNat 64 sc.flags &&& 1#64) ≠ 0#64 := by
                                      assumption
                                    have hNeN :
                                        (BitVec.ofNat 64 sc.flags &&& 1#64).toNat ≠ 0 := by
                                      intro h0
                                      exact hNe (BitVec.eq_of_toNat_eq (by simpa using h0))
                                    omega
                                  apply wp_call_emit_hdr_ap242 hHdr242 hmBuf0; intro p1 m1 h1
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      unfold stepSceneHeaderBytes
                                      rw [ite_eq_left hMod1]
                                      fperm h1
                              · ftactic =>
                                  have hMod0 : sc.flags % 2 ≠ 1 := by
                                    have hEq : (BitVec.ofNat 64 sc.flags &&& 1#64) = 0#64 := by
                                      assumption
                                    have hEqN := congrArg BitVec.toNat hEq
                                    rw [hAndMod] at hEqN
                                    change sc.flags % 2 = 0 at hEqN
                                    omega
                                  apply wp_call_emit_hdr hHdr hmBuf0; intro p1 m1 h1
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      unfold stepSceneHeaderBytes
                                      rw [ite_eq_right hMod0]
                                      fperm h1

#assert_std3 brep_step_export_canonical_wp

/-! ## 3. Complete `29`-Function `SegCert` (`brepStepExportSegCert`) -/

private theorem has_of_own {Γ : Env} (hOwn : Env.Sat Γ brepStepExportSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ brepStepExportSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Complete unconditional `29`-function `SegCert` for the verified STEP AP214 serializer
(`0` externs, `0` exits, `<= std3`, `0 sorry`). -/
public theorem brepStepExportSegCert :
    SegCert [] brepStepExport_fns brepStepExportSpecs := by
  intro Γ _ hOwn
  have hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hDecLen : Γ.Has "brep_step_dec_len" brepStepDecLenSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hU64 : Γ.Has "brep_step_put_u64" brepStepPutU64Spec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hZpad : Γ.Has "brep_step_put_u64_zpad6" brepStepPutU64Zpad6Spec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hU64Fix : Γ.Has "brep_step_put_u64_fixed6" brepStepPutU64Fixed6Spec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hFix : Γ.Has "brep_step_put_fixed6" brepStepPutFixed6Spec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hRef : Γ.Has "brep_step_put_ref" brepStepPutRefSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hFixSep : Γ.Has "brep_step_put_fixed6_sep" brepStepPutFixed6SepSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hBool : Γ.Has "brep_step_put_bool" brepStepPutBoolSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hProd : Γ.Has "brep_step_emit_root_prod" brepStepEmitRootProdSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hUnits : Γ.Has "brep_step_emit_root_units" brepStepEmitRootUnitsSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hOrigin : Γ.Has "brep_step_emit_root_origin" brepStepEmitRootOriginSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hHdr : Γ.Has "brep_step_emit_header" brepStepEmitHeaderSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hHdr242 : Γ.Has "brep_step_emit_header_ap242" brepStepEmitHeaderAp242Spec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hFtr : Γ.Has "brep_step_emit_footer" brepStepEmitFooterSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hValVE : Γ.Has "brep_step_validate_verts_edges" brepStepValidateVertsEdgesSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hValTopo : Γ.Has "brep_step_validate_topo" brepStepValidateTopoSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hValLoops : Γ.Has "brep_step_validate_loops" brepStepValidateLoopsSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hVertOne : Γ.Has "brep_step_emit_vert_one" brepStepEmitVertOneSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hVerts : Γ.Has "brep_step_emit_verts" brepStepEmitVertsSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hEdgeOne : Γ.Has "brep_step_emit_edge_one" brepStepEmitEdgeOneSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hEdges : Γ.Has "brep_step_emit_edges" brepStepEmitEdgesSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hHes : Γ.Has "brep_step_emit_hes" brepStepEmitHesSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hLoopOne : Γ.Has "brep_step_emit_loop_one" brepStepEmitLoopOneSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hLoops : Γ.Has "brep_step_emit_loops" brepStepEmitLoopsSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hFaceFrame : Γ.Has "brep_step_emit_face_frame" brepStepEmitFaceFrameSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hFaceSurf : Γ.Has "brep_step_emit_face_surf" brepStepEmitFaceSurfSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hFaceOne : Γ.Has "brep_step_emit_face_one" brepStepEmitFaceOneSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hFaces : Γ.Has "brep_step_emit_faces" brepStepEmitFacesSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hShellOne : Γ.Has "brep_step_emit_shell_one" brepStepEmitShellOneSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  have hShells : Γ.Has "brep_step_emit_shells" brepStepEmitShellsSpec :=
    has_of_own hOwn (by simp [brepStepExportSpecs]) (by xfree)
  simp only [TableImpl, brepStepExport_fns, brepStepExportSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_step_put_chunk_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_put_str16_wp Γ hChunk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_dec_len_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_put_u64_wp Γ hDecLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_put_u64_zpad6_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_put_u64_fixed6_wp Γ hChunk hU64 hZpad⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_put_fixed6_wp Γ hChunk hU64Fix⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_put_ref_wp Γ hChunk hU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_put_fixed6_sep_wp Γ hChunk hFix⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_put_bool_wp Γ hChunk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_root_prod_wp Γ hChunk hStr16⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_root_units_wp Γ hChunk hStr16⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_root_origin_wp Γ hChunk hStr16⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_header_wp Γ hChunk hStr16 hProd hUnits hOrigin⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_header_ap242_wp Γ hChunk hStr16 hProd hUnits hOrigin⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_footer_wp Γ hChunk hStr16⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_validate_verts_edges_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_validate_topo_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_validate_loops_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_vert_one_wp Γ hChunk hStr16 hU64 hRef hFixSep⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_verts_wp Γ hVertOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_edge_one_wp Γ hChunk hStr16 hU64 hU64Fix hRef hFixSep⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_edges_wp Γ hEdgeOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_hes_wp Γ hChunk hStr16 hRef hBool⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_loop_one_wp Γ hChunk hStr16 hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_loops_wp Γ hLoopOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_face_frame_wp Γ hChunk hStr16 hRef hFixSep⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_face_surf_wp Γ hChunk hStr16 hU64 hU64Fix hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_face_one_wp Γ hChunk hStr16 hU64 hRef hBool
      hFaceFrame hFaceSurf⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_faces_wp Γ hFaceOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_shell_one_wp Γ hChunk hStr16 hU64 hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_emit_shells_wp Γ hChunk hStr16 hRef hShellOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_export_canonical_wp Γ hValVE hValTopo hValLoops
      hHdr hHdr242 hVerts hEdges hHes hLoops hFaces hShells hFtr⟩,
    trivial⟩

#assert_std3 brepStepExportSegCert

/-! ## 4. End-to-End Semantic Soundness Corollary (`<= std3`) -/

/-- Whenever `brep_step_export_canonical` succeeds (`rc = 1#64`), the emitted bytes `out`
stored in `[buf, buf + out.length)` simultaneously satisfy:
1. **Valid ISO-10303-21 / AP214 Ed.3 or AP242 framing** (prefix `"ISO-10303-21;\nHEADER;\n"`,
   AP214 Ed.3 when `flags % 2 = 0` or AP242 MIM LF when `flags % 2 = 1`, `"ENDSEC;\nDATA;\n"`,
   `#9/#10/#11/#13` strictly `StepComplexSorted` under `StepRelSpec`, `ABSR` + `SDR` roots, and
   suffix `"ENDSEC;\nEND-ISO-10303-21;\n"`).
2. **Exact canonical `GeomVert ↔ CARTESIAN_POINT` / `VERTEX_POINT` bijection (zero vertex
   aliasing!)** strictly disjoint from `#1..#17` root entities and every face placement
   `CARTESIAN_POINT` (`stepFaceCpId`), with every active `GeomVert i` appearing verbatim in `out`.
3. **Zero degenerate `EDGE_CURVE`s** (`stepVpId vStart ≠ stepVpId vEnd`) and **strictly closed
   `EDGE_LOOP` vertex chains** (`>= 2` half-edges, consecutive `VERTEX_POINT` IDs match). -/
public theorem brep_step_export_canonical_soundness {sc : StepSceneModel} (hV : StepSceneValid sc) :
    let out := stepExportBytes sc
    (∃ suf, out = asciiBytes "ISO-10303-21;\nHEADER;\n" ++ suf) ∧
    (sc.flags % 2 = 0 →
      ∃ pre suf, out = pre ++ asciiBytes "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }" ++ suf) ∧
    (sc.flags % 2 = 1 →
      ∃ pre suf, out = pre ++
        asciiBytes "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }" ++
        suf) ∧
    (∃ pre suf, out = pre ++ asciiBytes "ENDSEC;\nDATA;\n" ++ suf) ∧
    (∃ pre suf, out = pre ++ stepAbsrSdrBytes sc ++ suf) ∧
    (∃ pre, out = pre ++ asciiBytes "ENDSEC;\nEND-ISO-10303-21;\n") ∧
    (StepComplexSorted ["LENGTH_UNIT", "NAMED_UNIT", "SI_UNIT"] ∧
     StepComplexSorted ["NAMED_UNIT", "PLANE_ANGLE_UNIT", "SI_UNIT"] ∧
     StepComplexSorted ["NAMED_UNIT", "SI_UNIT", "SOLID_ANGLE_UNIT"] ∧
     StepComplexSorted
       ["GEOMETRIC_REPRESENTATION_CONTEXT", "GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT",
        "GLOBAL_UNIT_ASSIGNED_CONTEXT", "REPRESENTATION_CONTEXT"]) ∧
    (∀ i j, stepCpId i = stepCpId j → i = j) ∧
    (∀ i, geomVertOfCpId (stepCpId i) = some i) ∧
    (∀ id i, geomVertOfCpId id = some i → stepCpId i = id) ∧
    (∀ (i : Nat) (hi : i < sc.verts.length),
      17 < stepCpId i ∧
      (∀ f, stepCpId i ≠ stepFaceCpId sc.verts.length sc.edges.length sc.hes.length
        sc.loops.length f) ∧
      ∃ pre suf, out = pre ++ stepVertOneBytes i (sc.verts[i]'hi) ++ suf) ∧
    (∀ (e : Nat) (he : e < sc.edges.length),
      let ed := sc.edges[e]'he
      stepVpId ed.vStart ≠ stepVpId ed.vEnd ∧
      geomVertOfVpId (stepVpId ed.vStart) = some ed.vStart ∧
      geomVertOfVpId (stepVpId ed.vEnd) = some ed.vEnd ∧
      ∃ pre suf, out = pre ++ stepEdgeOneBytes sc.verts.length e ed ++ suf) ∧
    (∀ (l : Nat) (hl : l < sc.loops.length),
      let lp := sc.loops[l]'hl
      2 ≤ lp.heCnt ∧
      ∀ k, k < lp.heCnt →
        stepVpId (stepHeEndVert sc (lp.heStart + k)) =
          stepVpId (stepHeStartVert sc (lp.heStart + (if k + 1 = lp.heCnt then 0 else k + 1)))) :=
  ⟨stepExportBytes_starts_with_iso sc,
   stepExportBytes_contains_ap214_schema sc,
   stepExportBytes_contains_ap242_schema sc,
   stepExportBytes_contains_data_sec sc,
   stepExportBytes_contains_absr_sdr sc,
   stepExportBytes_ends_with_end_iso sc,
   stepExport_root_complex_sorted,
   fun _ _ h => stepCpId_injective h,
   geomVertOfCpId_leftInv,
   fun _ _ h => geomVertOfCpId_rightInv h,
   fun i hi => ⟨by unfold stepCpId; omega,
     fun _ => stepCpId_ne_faceCpId hi, stepExportBytes_contains_vert_record sc i hi⟩,
   fun e he =>
     let ⟨hNe, hS, hE, _, _⟩ := stepSceneValid_zero_degenerate_edges hV e he
     ⟨hNe, hS, hE, stepExportBytes_contains_edge_record sc e he⟩,
   fun l hl => stepSceneValid_closed_loops hV l hl⟩

#assert_std3 brep_step_export_canonical_soundness

/-- Completeness & anti-stub guarantee for `brepStepExportCanonicalSpec`:
any return code `rc` satisfying the postcondition of `brep_step_export_canonical` is completely
determined by `(StepSceneValid sc, cap, (stepExportBytes sc).length)` — excluding any stub
that vacuously returns `6#64` (`BREP_ERR_CERT_FAIL`) or `0#64` (`BREP_ERR_OOM`)! -/
public theorem brep_step_export_canonical_complete {sc : StepSceneModel} {cap : Nat}
    {rc : BitVec 64}
    (hRange : rc = 1#64 ∨ rc = 0#64 ∨ rc = 6#64)
    (hOk : rc = 1#64 → StepSceneValid sc ∧ cap ≤ stepMaxCap ∧ (stepExportBytes sc).length ≤ cap)
    (hOom : rc = 0#64 →
      stepMaxCap < cap ∨ (StepSceneValid sc ∧ cap < (stepExportBytes sc).length))
    (hFail : rc = 6#64 → cap ≤ stepMaxCap ∧ ¬ StepSceneValid sc) :
    (rc = 1#64 ↔ StepSceneValid sc ∧ cap ≤ stepMaxCap ∧ (stepExportBytes sc).length ≤ cap) ∧
    (rc = 6#64 ↔ cap ≤ stepMaxCap ∧ ¬ StepSceneValid sc) ∧
    (StepSceneValid sc ∧ cap ≤ stepMaxCap →
      rc ≠ 6#64 ∧
      (rc = 1#64 ↔ (stepExportBytes sc).length ≤ cap) ∧
      (rc = 0#64 ↔ cap < (stepExportBytes sc).length)) := by
  have h1 : rc = 1#64 ↔
      StepSceneValid sc ∧ cap ≤ stepMaxCap ∧ (stepExportBytes sc).length ≤ cap := by
    refine ⟨hOk, fun ⟨hV, hCap, hLen⟩ => ?_⟩
    rcases hRange with rfl | rfl | rfl
    · rfl
    · exfalso
      rcases hOom rfl with hGt | ⟨_, hLt⟩ <;> omega
    · exact absurd hV (hFail rfl).2
  have h6 : rc = 6#64 ↔ cap ≤ stepMaxCap ∧ ¬ StepSceneValid sc := by
    refine ⟨hFail, fun ⟨hCap, hNV⟩ => ?_⟩
    rcases hRange with rfl | rfl | rfl
    · exact absurd (hOk rfl).1 hNV
    · exfalso
      rcases hOom rfl with hGt | ⟨hV, _⟩
      · omega
      · exact hNV hV
    · rfl
  refine ⟨h1, h6, fun ⟨hV, hCap⟩ => ?_⟩
  refine ⟨fun hEq => (h6.mp hEq).2 hV, ?_, ?_⟩
  · constructor
    · intro hEq; exact (h1.mp hEq).2.2
    · intro hLe; exact h1.mpr ⟨hV, hCap, hLe⟩
  · constructor
    · intro hEq
      rcases hOom hEq with hGt | ⟨_, hLt⟩
      · omega
      · exact hLt
    · intro hLt
      rcases hRange with rfl | rfl | rfl
      · have := (h1.mp rfl).2.2; omega
      · rfl
      · exact absurd hV (h6.mp rfl).2

#assert_std3 brep_step_export_canonical_complete

end LeanQbe.T.Examples.BRep.Proofs

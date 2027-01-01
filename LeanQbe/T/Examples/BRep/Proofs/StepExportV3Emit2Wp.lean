/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Math
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3CoreWp
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Emit1Wp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Validate2Wp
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
# FrameCalc V2.10 WP Proofs — Tiers 5–7 Edge, Half-Edge & Loop Emitters (`StepExportV3Emit2Wp.lean`)

Verifies functions `25`–`28` of `BRep/Src/StepExportV3.lean` (`<= std3`, `0 sorry`, `#assert_std3`):
* `brep_stepv3_emit_edge_bspline_wp` (`25`): Tier 5a (`B_SPLINE_CURVE_WITH_KNOTS`)
* `brep_stepv3_emit_edge_rat_bspline_wp` (`26`): Tier 5b (`RATIONAL_B_SPLINE_CURVE` complex entity)
* `brep_stepv3_emit_edge_one_wp` (`27`): Tier 5c (`LINE`/`CIRCLE`/`ELLIPSE`/B-spline +
  optional `SURFACE_CURVE` + `EDGE_CURVE`)
* `brep_stepv3_emit_edges_hes_loops_wp` (`28`): Tiers 5–7 (`edges`, `ORIENTED_EDGE`, `EDGE_LOOP`,
  `FACE_OUTER_BOUND` / `FACE_BOUND`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Edge / Half-Edge / Loop `BitVec 64` ID Arithmetic & Chunk Identities -/

private theorem stepV3_bv64_edgeBlock {nv nc np2 npc : Nat} {ei : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hei : ei.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) + ei * (7 : BitVec 64)).toNat =
      stepV3EdgeBase nv nc np2 npc + 7 * ei.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hE := stepV3_bv64_edgeBase hnv hnc hnp2 hnpc
  have h7 : (ei * (7 : BitVec 64)).toNat = ei.toNat * 7 :=
    stepV3_bv64_mul_const_toNat (c := 7) (by omega) (by decide)
  rw [stepV3_bv64_add_toNat (by
      rw [hE, h7]; unfold stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hE, h7]; omega

private theorem stepV3_bv64_edgeOff {nv nc np2 npc offN : Nat} {ei off : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hei : ei.toNat ≤ stepV3MaxCount)
    (hoff : off.toNat = offN) (hoff6 : offN ≤ 6) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) + ei * (7 : BitVec 64) +
      off).toNat = stepV3EdgeBase nv nc np2 npc + 7 * ei.toNat + offN := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hB := stepV3_bv64_edgeBlock hnv hnc hnp2 hnpc hei
  rw [stepV3_bv64_add_toNat (by
      rw [hB, hoff]; unfold stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hB, hoff]

private theorem stepV3_edge_ctrl_fit {nv nc st cnt k : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount)
    (hRng : st + cnt ≤ nc) (hk : k < cnt) :
    stepV3CtrlBase nv + st + k < 2 ^ 64 := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl; unfold stepV3CtrlBase; omega

private theorem stepV3_edge_bs_rng {sc : StepV3SceneModel} {e : Nat} (he : e < sc.edges.length)
    (hValid : StepV3SceneValid sc)
    (hKind : (sc.edges.getD e default).curveKind = stepV3CurveBSpline) :
    (sc.edges[e]'he).bsCtrlSt + (sc.edges[e]'he).bsCtrlCnt ≤ sc.ctrlPts.length ∧
    (sc.edges[e]'he).bsKnotSt + (sc.edges[e]'he).bsKnotCnt ≤ sc.knots.length := by
  rw [stepV3GetD_eq_getElem sc.edges e he] at hKind
  have hEv := (hValid.1.1.2.2.1 e he).2.2.2.2.2.2.2.2
  rcases hEv with h1 | h2 | h3 | h4 | h5
  · exfalso; rw [h1.1] at hKind; exact absurd hKind (by decide)
  · exfalso; rw [h2.1] at hKind; exact absurd hKind (by decide)
  · exfalso; rw [h3.1] at hKind; exact absurd hKind (by decide)
  · exact ⟨h4.2.2.2.2.1, h4.2.2.2.2.2.2.1⟩
  · exfalso; rw [h5.1] at hKind; exact absurd hKind (by decide)

private theorem stepV3_edge_rat_rng {sc : StepV3SceneModel} {e : Nat} (he : e < sc.edges.length)
    (hValid : StepV3SceneValid sc)
    (hKind : (sc.edges.getD e default).curveKind = stepV3CurveRatBSpline) :
    (sc.edges[e]'he).bsCtrlSt + (sc.edges[e]'he).bsCtrlCnt ≤ sc.ctrlPts.length ∧
    (sc.edges[e]'he).bsKnotSt + (sc.edges[e]'he).bsKnotCnt ≤ sc.knots.length := by
  rw [stepV3GetD_eq_getElem sc.edges e he] at hKind
  have hEv := (hValid.1.1.2.2.1 e he).2.2.2.2.2.2.2.2
  rcases hEv with h1 | h2 | h3 | h4 | h5
  · exfalso; rw [h1.1] at hKind; exact absurd hKind (by decide)
  · exfalso; rw [h2.1] at hKind; exact absurd hKind (by decide)
  · exfalso; rw [h3.1] at hKind; exact absurd hKind (by decide)
  · exfalso; rw [h4.1] at hKind; exact absurd hKind (by decide)
  · exact ⟨h5.2.2.2.2.1, h5.2.2.2.2.2.2.1⟩

private theorem stepV3_c_bs_tail_end :
    stepV3ChunkBytesLE (0x4550534E552E2C29 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x292E444549464943 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x0000000000000A3B : BitVec 64).toNat (2 : BitVec 64).toNat) =
    stepV3AsciiBytes "),.UNSPECIFIED.);\n" := by decide

private theorem stepV3_c_dir (tl : List UInt8) :
    stepV3ChunkBytesLE (0x495443455249443D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x00002C2727284E4F : BitVec 64).toNat (6 : BitVec 64).toNat ++ tl) =
    stepV3AsciiBytes "=DIRECTION(''," ++ tl := by rw [← List.append_assoc]; rfl

private theorem stepV3_c_vec (tl : List UInt8) :
    stepV3ChunkBytesLE (0x28524F544345563D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x00000000002C2727 : BitVec 64).toNat (3 : BitVec 64).toNat ++ tl) =
    stepV3AsciiBytes "=VECTOR(''," ++ tl := by rw [← List.append_assoc]; rfl

private theorem stepV3_c_line (tl : List UInt8) :
    stepV3ChunkBytesLE (0x672728454E494C3D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x0000000000005F63 : BitVec 64).toNat (2 : BitVec 64).toNat ++ tl) =
    stepV3AsciiBytes "=LINE('gc_" ++ tl := by rw [← List.append_assoc]; rfl

private theorem stepV3_c_circ (tl : List UInt8) :
    stepV3ChunkBytesLE (0x28454C435249433D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x000000005F636727 : BitVec 64).toNat (4 : BitVec 64).toNat ++ tl) =
    stepV3AsciiBytes "=CIRCLE('gc_" ++ tl := by rw [← List.append_assoc]; rfl

private theorem stepV3_c_ell (tl : List UInt8) :
    stepV3ChunkBytesLE (0x455350494C4C453D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x0000005F63672728 : BitVec 64).toNat (5 : BitVec 64).toNat ++ tl) =
    stepV3AsciiBytes "=ELLIPSE('gc_" ++ tl := by rw [← List.append_assoc]; rfl

private theorem stepV3_c_sc_hdr (tl : List UInt8) :
    stepV3ChunkBytesLE (0x454341465255533D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x272845565255435F : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x0000000000002C27 : BitVec 64).toNat (2 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=SURFACE_CURVE(''," ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_sc_tail :
    stepV3ChunkBytesLE (0x45565255432E2C29 : BitVec 64).toNat (8 : BitVec 64).toNat ++
    stepV3ChunkBytesLE (0x000A3B292E44335F : BitVec 64).toNat (7 : BitVec 64).toNat =
    stepV3AsciiBytes "),.CURVE_3D.);\n" := by decide

private theorem stepV3_c_ec_hdr (tl : List UInt8) :
    stepV3ChunkBytesLE (0x55435F454744453D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F63652728455652 : BitVec 64).toNat 8 ++ tl) =
    stepV3AsciiBytes "=EDGE_CURVE('ec_" ++ tl := by rw [← List.append_assoc]; rfl

private theorem stepV3_c_t_end :
    stepV3ChunkBytesLE (0x000A3B292E542E2C : BitVec 64).toNat (7 : BitVec 64).toNat =
    stepV3AsciiBytes ",.T.);\n" := by decide

private theorem stepV3_c_oe_hdr (tl : List UInt8) :
    stepV3ChunkBytesLE (0x45544E4549524F3D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x2728454744455F44 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x00002C2A2C2A2C27 : BitVec 64).toNat (6 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=ORIENTED_EDGE('',*,*," ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_el_hdr :
    stepV3ChunkBytesLE (0x4F4C5F454744453D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    stepV3ChunkBytesLE (0x00282C272728504F : BitVec 64).toNat (7 : BitVec 64).toNat =
    stepV3AsciiBytes "=EDGE_LOOP('',(" := by decide

private theorem stepV3_c_fob (tl : List UInt8) :
    stepV3ChunkBytesLE (0x554F5F454341463D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4E554F425F524554 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x0000002C27272844 : BitVec 64).toNat (5 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=FACE_OUTER_BOUND(''," ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_fb (tl : List UInt8) :
    stepV3ChunkBytesLE (0x4F425F454341463D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x002C272728444E55 : BitVec 64).toNat (7 : BitVec 64).toNat ++ tl) =
    stepV3AsciiBytes "=FACE_BOUND(''," ++ tl := by rw [← List.append_assoc]; rfl

private theorem stepV3_c_fob_end :
    stepV3ChunkBytesLE (0x554F5F454341463D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4E554F425F524554 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x0000002C27272844 : BitVec 64).toNat (5 : BitVec 64).toNat) =
    stepV3AsciiBytes "=FACE_OUTER_BOUND(''," := by decide

private theorem stepV3_c_fb_end :
    stepV3ChunkBytesLE (0x4F425F454341463D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    stepV3ChunkBytesLE (0x002C272728444E55 : BitVec 64).toNat (7 : BitVec 64).toNat =
    stepV3AsciiBytes "=FACE_BOUND(''," := by decide

private theorem stepV3_wp_group_jump1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {J : Cont [i64]} {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (h : ∀ J' : Cont [i64], (∀ x m', J (x, ()) m' → J' (x, ()) m') →
      wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun p => .jump J (Arg.var p.1, ())) Blocks.nil) entry) m :=
  wp_join_state1 (fun x : BitVec 64 => x) (fun x m' => J (x, ()) m') (fun _ _ _ hJ => hJ)
    (fun J' hJ' => h J' fun x m' hm' => hJ' x m' hm')

private theorem stepV3_freeze_P {A P R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ P ⋆ R) m) :
    ∃ mP : Mem 64, P mP ∧ (A ⋆ (Eq mP ⋆ R)) m := by
  have h1 : (P ⋆ (A ⋆ R)) m := by fperm hm
  obtain ⟨mP, hmP, hEq⟩ := sep_extract_eq2 h1
  exact ⟨mP, hmP, by fperm hEq⟩

private theorem stepV3_thaw_P {A P R : Mem 64 → Prop} {mP m : Mem 64} (hmP : P mP)
    (hm : (A ⋆ (Eq mP ⋆ R)) m) : (A ⋆ P ⋆ R) m := by
  have h1 : (Eq mP ⋆ (A ⋆ R)) m := by fperm hm
  have h2 : (P ⋆ (A ⋆ R)) m := sep_eq_subst hmP h1
  fperm h2

private abbrev stepV3RatMid2Str : String :=
  "),.UNSPECIFIED.)CURVE()GEOMETRIC_REPRESENTATION_ITEM()" ++ "RATIONAL_B_SPLINE_CURVE(("

private theorem stepV3_c_rat_mid2_bytes :
    stepV3ChunkBytesLE (0x4550534E552E2C29 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x292E444549464943 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4729284556525543 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x43495254454D4F45 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x455345525045525F : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F4E4F495441544E : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x415229284D455449 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x425F4C414E4F4954 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F454E494C50535F : BitVec 64).toNat (8 : BitVec 64).toNat ++
    stepV3ChunkBytesLE (0x0028284556525543 : BitVec 64).toNat (7 : BitVec 64).toNat)))))))) =
    stepV3AsciiBytes stepV3RatMid2Str := by decide

private theorem stepV3_rat_mid2_str_eq :
    stepV3AsciiBytes stepV3RatMid2Str =
    stepV3AsciiBytes
      "),.UNSPECIFIED.)CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((" := by
  decide

/-! ## 2. Function `25`: `brep_stepv3_emit_edge_bspline_wp` -/

/-- 25. `brep_stepv3_emit_edge_bspline_wp` (Tier 5a: non-rational B-spline curve). -/
public theorem brep_stepv3_emit_edge_bspline_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hFix : Γ.Has "brep_stepv3_put_fixed" brepStepV3PutFixedSpec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec) :
    ∀ xs m Q X, brepStepV3EmitEdgeBSplineSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_edge_bspline.body xs m Q X := by
  dsimp [brep_stepv3_emit_edge_bspline]
  rintro ⟨descPtr, eiBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X
    ⟨sc, emitted, P, R, hValid, hEi, hKind, hP, hm, hQ⟩
  obtain ⟨mSc, hmP, hmF⟩ := stepV3_freeze_P hm
  have hmSc := hP mSc hmP
  have hCnts := hValid.1.1.1
  have hFlMax := hCnts.1
  have hNvMax := hCnts.2.2.1; have hNcMax := hCnts.2.2.2.1; have hNkMax := hCnts.2.2.2.2.1
  have hNp2Max := hCnts.2.2.2.2.2.1; have hNpcMax := hCnts.2.2.2.2.2.2.1
  have hNeMax := hCnts.2.2.2.2.2.2.2.2.1
  have ⟨hCtrlRng, hKnotRng⟩ := stepV3_edge_bs_rng hEi hValid hKind
  have hBaseC := stepV3_bv64_ctrlBase hNvMax
  have hCrvId := stepV3_bv64_edgeOff (off := (4 : BitVec 64)) (offN := 4) hNvMax hNcMax hNp2Max
    hNpcMax (stepV3_le_max_of_lt hEi hNeMax) rfl (by decide)
  rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, kP, _, _, eP, _, _, _, _, _,
    _, lnv, _, lnc, lkP, _, _, lnp2, _, lnpc, leP, _, _, _, _, _, _, _, _, _, _, _, lfl,
    _, _, hKaF, _, _, hEaF, _, _, _, _, _⟩
  rcases hmSc.2 with ⟨_, _, kP', _, _, eP', _, _, _, _, _,
    _, _, _, _, lkP', hkNz, _, _, _, _, leP', heNz, _, _, _, _, _, _, _, _, _, _⟩
  have hKP : kP' = kP := Option.some.inj (lkP'.symm.trans lkP); subst kP'
  have hEP : eP' = eP := Option.some.inj (leP'.symm.trans leP); subst eP'
  have hEa := hEaF heNz
  have hEd := hEa.2 eiBv.toNat hEi; rw [← stepV3_bv64_mul_eq eP eiBv 144] at hEd
  rcases hEd with ⟨_, _, _, _, _, _, hDeg32, hCst32, hCcnt32, hKst32, hKcnt32, _, _, _, _,
    _, _, _, _, _, _, lDeg, lCst, lCcnt, lKst, lKcnt, _, _, _, _, _⟩
  let ed := sc.edges[eiBv.toNat]'hEi
  clear hCnts hValid hKind lkP' leP' heNz hEaF hEa
  dsimp only [Func.wp, brep_stepv3_emit_edge_bspline_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lfl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnv)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnp2)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnpc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF leP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lkP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lDeg)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lCst)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lCcnt)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lKst)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lKcnt)
    fsteps_nogrp
    ftactic =>
      clear lfl lnv lnc lnp2 lnpc leP lkP lDeg lCst lCcnt lKst lKcnt
      apply stepV3_wp_call_put_ref hRef hmF; intro p1 m1 h1
      apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
      apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
      apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
      apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
      apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
      apply stepV3_wp_call_put_u64 hU64 h6; intro p7 m7 h7
      apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
      let em0 := emitted ++
        stepV3RefBytes (stepV3EdgeBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length + 7 * eiBv.toNat + 4) ++
        stepV3AsciiBytes "=B_SPLINE_CURVE_WITH_KNOTS('gc_" ++ stepV3DecNatBytes eiBv.toNat ++
        stepV3AsciiBytes "'," ++ stepV3DecNatBytes ed.bsDeg ++ stepV3AsciiBytes ",("
      have h8' : (StepV3BufState bufPtr capBv.toNat p8 em0 ⋆ (Eq mSc ⋆ R)) m8 := by
        dsimp only [Arg.val] at h8
        rw [hCrvId, stepV3_bv32_zext64_toNat _ hDeg32] at h8
        simpa only [em0, List.append_assoc, stepV3_c_bs_gc, stepV3_c_qc, stepV3_c_cparen] using h8
      clear hmF h1 h2 h3 h4 h5 h6 h7 h8 hDeg32 hCrvId
      let fCp : Nat → List UInt8 := fun k =>
        (if k = 0 then [] else stepV3AsciiBytes ",") ++
        stepV3RefBytes (stepV3CtrlBase sc.verts.length + ed.bsCtrlSt + 1 * k)
      floop_inv
        (inv := fun (posK, k, ()) mK => k.toNat ≤ ed.bsCtrlCnt ∧
          (StepV3BufState bufPtr capBv.toNat posK
            (em0 ++ stepV3RangeBytes k.toNat fCp) ⋆ (Eq mSc ⋆ R)) mK)
        (μ := fun (_, k, ()) => ed.bsCtrlCnt - k.toNat)
      · fjump; refine ⟨Nat.zero_le _, ?_⟩
        change (StepV3BufState bufPtr capBv.toNat _ (em0 ++ []) ⋆ _) _
        rw [List.append_nil]; exact h8'
      · rename_i mK ihK hkLe hmK
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt := stepV3_bv_lt_zext hCcnt32 (by assumption)
              apply stepV3_wp_put_opt_comma hChunk hmK; intro posJ mJ hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply stepV3_wp_call_put_ref hRef hJ; intro pR mR hR
                  have hId := stepV3_bs_idseq_add hBaseC (stepV3_bv32_zext64_toNat _ hCst32)
                    (stepV3_edge_ctrl_fit hNvMax hNcMax hCtrlRng hkLt)
                  have hR' : (StepV3BufState bufPtr capBv.toNat pR
                      (em0 ++ stepV3RangeBytes (k.toNat + 1) fCp) ⋆ (Eq mSc ⋆ R)) mR := by
                    dsimp only [Arg.val] at hR; rw [hId] at hR
                    rw [← stepV3_range_append_step]; dsimp only [fCp]
                    simpa only [List.append_assoc] using hR
                  clear hJ hR hmK
                  have hk1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hCcnt32) hkLt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change ed.bsCtrlCnt - (k + 1).toNat < ed.bsCtrlCnt - k.toNat
                        rw [hk1]; exact stepV3_meas_step hkLt
                    · ftactic =>
                        refine ⟨by rw [hk1]; exact hkLt, ?_⟩; rw [hk1]; exact hR'
          · ftactic =>
              have hkEnd := stepV3_bv_eq_zext hCcnt32 hkLe (by assumption)
              rw [hkEnd] at hmK; clear hkLe hkEnd ihK h8' hCst32 hCcnt32 hCtrlRng
              apply stepV3_wp_call_put_str16 hStr16 hmK; intro p9 m9 h9
              apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
              apply stepV3_wp_call_put_chunk hChunk h10; intro p11 m11 h11
              let em1 := em0 ++
                stepV3IdSeqBytes (stepV3CtrlCpId sc.verts.length ed.bsCtrlSt) 1 ed.bsCtrlCnt ++
                stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.,("
              have h11' : (StepV3BufState bufPtr capBv.toNat p11 em1 ⋆ (Eq mSc ⋆ R)) m11 := by
                dsimp only [Arg.val] at h11
                dsimp only [em1, stepV3IdSeqBytes, stepV3CtrlCpId, fCp] at h11 ⊢
                simpa only [List.append_assoc, stepV3_c_bs_mid] using h11
              clear hmK h9 h10 h11
              let fKM : Nat → List UInt8 := fun j =>
                (if j = 0 then [] else stepV3AsciiBytes ",") ++
                stepV3DecNatBytes (sc.knots.getD (ed.bsKnotSt + j) default).mult
              floop_inv
                (inv := fun (posJ, j, ()) mJ => j.toNat ≤ ed.bsKnotCnt ∧
                  (StepV3BufState bufPtr capBv.toNat posJ
                    (em1 ++ stepV3RangeBytes j.toNat fKM) ⋆ (Eq mSc ⋆ R)) mJ)
                (μ := fun (_, j, ()) => ed.bsKnotCnt - j.toNat)
              · fjump; refine ⟨Nat.zero_le _, ?_⟩
                change (StepV3BufState bufPtr capBv.toNat _ (em1 ++ []) ⋆ _) _
                rw [List.append_nil]; exact h11'
              · rename_i mJ ihJ hjLe hmJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjLt := stepV3_bv_lt_zext hKcnt32 (by assumption)
                      apply stepV3_wp_put_opt_comma hChunk hmJ; intro posC mC hC
                      have hKLt := stepV3_add_lt_of_le hKnotRng hjLt
                      have hIdx := stepV3_knot_idx_add (stepV3_bv32_zext64_toNat _ hKst32)
                        (stepV3_add_lt64_of_le_max hNkMax hKnotRng hjLt)
                      have hKa := hKaF (hkNz (stepV3_pos_of_lt hKLt))
                      have ⟨_, hM64, _, lM⟩ := stepV3_knot_at_bv hIdx hKa hKLt
                      clear hKa hKLt hIdx hmJ
                      sym =>
                        fsteps_nogrp
                        ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hC lM)
                        fsteps_nogrp
                        ftactic =>
                          apply stepV3_wp_call_put_u64 hU64 hC; intro pU mU hU
                          have hU' : (StepV3BufState bufPtr capBv.toNat pU
                              (em1 ++ stepV3RangeBytes (j.toNat + 1) fKM) ⋆ (Eq mSc ⋆ R)) mU := by
                            dsimp only [Arg.val] at hU
                            rw [stepV3_bv64_ofNat_toNat hM64] at hU
                            rw [← stepV3_range_append_step]; dsimp only [fKM]
                            simpa only [List.append_assoc] using hU
                          clear hC hU lM hM64
                          have hj1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hKcnt32) hjLt
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                change ed.bsKnotCnt - (j + 1).toNat < ed.bsKnotCnt - j.toNat
                                rw [hj1]; exact stepV3_meas_step hjLt
                            · ftactic =>
                                refine ⟨by rw [hj1]; exact hjLt, ?_⟩; rw [hj1]; exact hU'
                  · ftactic =>
                      have hjEnd := stepV3_bv_eq_zext hKcnt32 hjLe (by assumption)
                      rw [hjEnd] at hmJ; clear hjLe hjEnd ihJ h11'
                      apply stepV3_wp_call_put_chunk hChunk hmJ; intro p12 m12 h12
                      let em2 := em1 ++ stepV3KnotMultsBytes sc.knots ed.bsKnotSt ed.bsKnotCnt ++
                        stepV3AsciiBytes "),("
                      have h12' : (StepV3BufState bufPtr capBv.toNat p12 em2 ⋆
                          (Eq mSc ⋆ R)) m12 := by
                        dsimp only [Arg.val] at h12
                        dsimp only [em2, stepV3KnotMultsBytes, fKM] at h12 ⊢
                        simpa only [List.append_assoc, stepV3_c_pcp] using h12
                      clear hmJ h12
                      let fKV : Nat → List UInt8 := fun j =>
                        (if j = 0 then [] else stepV3AsciiBytes ",") ++
                        stepV3FixedI64Bytes (stepV3IsScale3 sc.flags)
                          (sc.knots.getD (ed.bsKnotSt + j) default).uS
                      floop_inv
                        (inv := fun (posJ2, j2, ()) mJ2 => j2.toNat ≤ ed.bsKnotCnt ∧
                          (StepV3BufState bufPtr capBv.toNat posJ2
                            (em2 ++ stepV3RangeBytes j2.toNat fKV) ⋆ (Eq mSc ⋆ R)) mJ2)
                        (μ := fun (_, j2, ()) => ed.bsKnotCnt - j2.toNat)
                      · fjump; refine ⟨Nat.zero_le _, ?_⟩
                        change (StepV3BufState bufPtr capBv.toNat _ (em2 ++ []) ⋆ _) _
                        rw [List.append_nil]; exact h12'
                      · rename_i mJ2 ihJ2 hj2Le hmJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hj2Lt := stepV3_bv_lt_zext hKcnt32 (by assumption)
                              apply stepV3_wp_put_opt_comma hChunk hmJ2; intro posC mC hC
                              have hKLt := stepV3_add_lt_of_le hKnotRng hj2Lt
                              have hIdx := stepV3_knot_idx_add (stepV3_bv32_zext64_toNat _ hKst32)
                                (stepV3_add_lt64_of_le_max hNkMax hKnotRng hj2Lt)
                              have hKa := hKaF (hkNz (stepV3_pos_of_lt hKLt))
                              have ⟨hUb, _, lU, _⟩ := stepV3_knot_at_bv hIdx hKa hKLt
                              clear hKa hKLt hIdx hmJ2
                              sym =>
                                fsteps_nogrp
                                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hC lU)
                                fsteps_nogrp
                                ftactic =>
                                  apply stepV3_wp_call_put_fixed_fr hFix hFlMax hC; intro pU mU hU
                                  have hU' : (StepV3BufState bufPtr capBv.toNat pU
                                      (em2 ++ stepV3RangeBytes (j2.toNat + 1) fKV) ⋆
                                      (Eq mSc ⋆ R)) mU := by
                                    dsimp only [Arg.val] at hU
                                    rw [stepV3_bv64_ofInt_toInt hUb] at hU
                                    rw [← stepV3_range_append_step]; dsimp only [fKV]
                                    simpa only [List.append_assoc] using hU
                                  clear hC hU lU hUb
                                  have hj21 := stepV3_bv64_succ_lt
                                    (stepV3_lt64_of_lt32 hKcnt32) hj2Lt
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        change ed.bsKnotCnt - (j2 + 1).toNat <
                                          ed.bsKnotCnt - j2.toNat
                                        rw [hj21]; exact stepV3_meas_step hj2Lt
                                    · ftactic =>
                                        refine ⟨by rw [hj21]; exact hj2Lt, ?_⟩; rw [hj21]; exact hU'
                          · ftactic =>
                              have hj2End := stepV3_bv_eq_zext hKcnt32 hj2Le (by assumption)
                              rw [hj2End] at hmJ2; clear hj2Le hj2End ihJ2 h12' hKst32 hKcnt32
                              apply stepV3_wp_call_put_str16 hStr16 hmJ2; intro p13 m13 h13
                              apply stepV3_wp_call_put_chunk hChunk h13; intro p14 m14 h14
                              apply hQ p14 m14; refine stepV3_thaw_P hmP ?_
                              dsimp only [Arg.val] at h14
                              unfold stepV3EdgeBSplineBytes
                              rw [stepV3GetD_eq_getElem sc.edges eiBv.toNat hEi]
                              dsimp only [em2, em1, em0, stepV3KnotValsBytes, fKV] at h14 ⊢
                              simpa only [List.append_assoc, stepV3_c_bs_tail_end] using h14

/-! ## 3. Function `26`: `brep_stepv3_emit_edge_rat_bspline_wp` -/

/-- Tail helper for `emit_edge_rat_bspline` (weights loop + `REPRESENTATION_ITEM('gc_<e>')`). -/
private theorem stepV3_wp_rat_weights_tail {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {hLt : Ty.bool = i64.mask} {hCmp : Ty.bool = i64.mask}
    {buf cap pos ei cP cstBv ccntBv : BitVec 64} {flags cst ccnt : Nat}
    {cpts : List StepV3CtrlPtModel} {em : List UInt8} {mSc m : Mem 64} {R : Mem 64 → Prop}
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hU64Fix : Γ.Has "brep_stepv3_put_u64_fixed" brepStepV3PutU64FixedSpec)
    (hFl : flags ≤ stepV3MaxFlags) (hNcMax : cpts.length ≤ stepV3MaxCount)
    (hCst32 : cst < 2 ^ 32) (hCcnt32 : ccnt < 2 ^ 32)
    (hCstEq : cstBv = BitVec.zeroExtend 64 (BitVec.ofNat 32 cst))
    (hCcntEq : ccntBv = BitVec.zeroExtend 64 (BitVec.ofNat 32 ccnt))
    (hRng : cst + ccnt ≤ cpts.length)
    (hCaF : 0 < cpts.length → StepV3CtrlPtArrayAt cP cpts mSc)
    (hm : (StepV3BufState buf cap.toNat pos em ⋆ (Eq mSc ⋆ R)) m)
    (hDone : ∀ p' m',
      (StepV3BufState buf cap.toNat p'
        (em ++ stepV3WeightsBytes (stepV3IsScale3 flags) cpts cst ccnt ++
          stepV3AsciiBytes "))REPRESENTATION_ITEM('gc_" ++ stepV3DecNatBytes ei.toNat ++
          stepV3AsciiBytes "'));\n") ⋆ (Eq mSc ⋆ R)) m' →
      Q (p', ()) m') :
    wp Γ Q X
      (.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun pw =>
          .let_ (Op.mk (sig := [i64, i64]) (.cmp .ult i64 .bool hLt)
            (Arg.var pw.2.1, Arg.var ccntBv, ())) fun c =>
          .jnz (Arg.var c.1)
            (.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun pC =>
                .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                  (Arg.var cstBv, Arg.var pw.2.1, ())) fun q1 =>
                .let_ (Op.mk (sig := [i64, i64]) (.mul i64)
                  (Arg.var q1.1, Arg.imm 32, ())) fun q2 =>
                .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                  (Arg.var cP, Arg.var q2.1, ())) fun q3 =>
                .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                  (Arg.var q3.1, Arg.imm 24, ())) fun q4 =>
                .load i64 (Arg.var q4.1) fun ld =>
                .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_u64_fixed"
                  (Arg.var buf, Arg.var cap, Arg.var pC.1, Arg.var ld,
                    Arg.var ((BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64)), ())
                  fun pU =>
                .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                  (Arg.var pw.2.1, Arg.imm 1, ())) fun w1 =>
                .jump Js.1 (Arg.var pU.1, Arg.var w1.1, ())) Blocks.nil)
              fun Jc =>
              .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool hCmp)
                (Arg.var pw.2.1, Arg.imm 0, ())) fun pc =>
              .jnz (Arg.var pc.1)
                (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
                  (Arg.var buf, Arg.var cap, Arg.var pw.1, Arg.imm 44, Arg.imm 1, ()) fun p1 =>
                  .jump Jc.1 (Arg.var p1.1, ()))
                (.jump Jc.1 (Arg.var pw.1, ())))
            (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
              (Arg.var buf, Arg.var cap, Arg.var pw.1, Arg.imm 0x5345525045522929,
                Arg.imm 0x4E4F495441544E45, ()) fun t1 =>
             .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
              (Arg.var buf, Arg.var cap, Arg.var t1.1, Arg.imm 0x6727284D4554495F, Arg.imm 8, ())
              fun t2 =>
             .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
              (Arg.var buf, Arg.var cap, Arg.var t2.1, Arg.imm 0x0000000000005F63, Arg.imm 2, ())
              fun t3 =>
             .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_u64"
              (Arg.var buf, Arg.var cap, Arg.var t3.1, Arg.var ei, ()) fun t4 =>
             .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
              (Arg.var buf, Arg.var cap, Arg.var t4.1, Arg.imm 0x0000000A3B292927, Arg.imm 5, ())
              fun t5 => .ret (Arg.var t5.1, ()))) Blocks.nil)
        fun Js => .jump Js.1 (Arg.var pos, Arg.imm 0, ())) m := by
  subst hCstEq hCcntEq
  let fW : Nat → List UInt8 := fun w =>
    (if w = 0 then [] else stepV3AsciiBytes ",") ++
    stepV3FixedU64Bytes (stepV3IsScale3 flags) (cpts.getD (cst + w) default).wS
  floop_inv
    (inv := fun (posW, w, ()) mW => w.toNat ≤ ccnt ∧
      (StepV3BufState buf cap.toNat posW (em ++ stepV3RangeBytes w.toNat fW) ⋆ (Eq mSc ⋆ R)) mW)
    (μ := fun (_, w, ()) => ccnt - w.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    change (StepV3BufState buf cap.toNat _ (em ++ []) ⋆ _) _
    rw [List.append_nil]; exact hm
  · rename_i mW ihW hwLe hmW
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hwLt := stepV3_bv_lt_zext hCcnt32 (by assumption)
          apply stepV3_wp_put_opt_comma hChunk hmW; intro posC mC hC
          have hCLt := stepV3_add_lt_of_le hRng hwLt
          have hIdx := stepV3_knot_idx_add (stepV3_bv32_zext64_toNat _ hCst32)
            (stepV3_add_lt64_of_le_max hNcMax hRng hwLt)
          have ⟨hW64, lW⟩ := stepV3_ctrl_w_at_bv hIdx (hCaF (stepV3_pos_of_lt hCLt)) hCLt
          clear hCLt hIdx hmW
          sym =>
            fsteps_nogrp
            ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hC lW)
            fsteps_nogrp
            ftactic =>
              apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFl hC; intro pU mU hU
              have hU' : (StepV3BufState buf cap.toNat pU
                  (em ++ stepV3RangeBytes (w.toNat + 1) fW) ⋆ (Eq mSc ⋆ R)) mU := by
                dsimp only [Arg.val] at hU
                rw [stepV3_bv64_ofNat_toNat hW64] at hU
                rw [← stepV3_range_append_step]; dsimp only [fW]
                simpa only [List.append_assoc] using hU
              clear hC hU lW hW64
              have hw1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hCcnt32) hwLt
              sym =>
                fsteps_nogrp
                · ftactic =>
                    change ccnt - (w + 1).toNat < ccnt - w.toNat
                    rw [hw1]; exact stepV3_meas_step hwLt
                · ftactic =>
                    refine ⟨by rw [hw1]; exact hwLt, ?_⟩; rw [hw1]; exact hU'
      · ftactic =>
          have hwEnd := stepV3_bv_eq_zext hCcnt32 hwLe (by assumption)
          rw [hwEnd] at hmW; clear hwLe hwEnd ihW
          apply stepV3_wp_call_put_str16 hStr16 hmW; intro t1 mt1 ht1
          apply stepV3_wp_call_put_chunk hChunk ht1; intro t2 mt2 ht2
          apply stepV3_wp_call_put_chunk hChunk ht2; intro t3 mt3 ht3
          apply stepV3_wp_call_put_u64 hU64 ht3; intro t4 mt4 ht4
          apply stepV3_wp_call_put_chunk hChunk ht4; intro t5 mt5 ht5
          apply hDone t5 mt5
          dsimp only [Arg.val] at ht5
          dsimp only [stepV3WeightsBytes, fW] at ht5 ⊢
          simpa only [List.append_assoc, stepV3_c_rat_tail1, stepV3_c_rat_tail2] using ht5

/-- 26. `brep_stepv3_emit_edge_rat_bspline_wp` (Tier 5b: rational NURBS complex entity). -/
public theorem brep_stepv3_emit_edge_rat_bspline_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hU64Fix : Γ.Has "brep_stepv3_put_u64_fixed" brepStepV3PutU64FixedSpec)
    (hFix : Γ.Has "brep_stepv3_put_fixed" brepStepV3PutFixedSpec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec) :
    ∀ xs m Q X, brepStepV3EmitEdgeRatBSplineSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_edge_rat_bspline.body xs m Q X := by
  dsimp [brep_stepv3_emit_edge_rat_bspline]
  rintro ⟨descPtr, eiBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X
    ⟨sc, emitted, P, R, hValid, hEi, hKind, hP, hm, hQ⟩
  obtain ⟨mSc, hmP, hmF⟩ := stepV3_freeze_P hm
  have hmSc := hP mSc hmP
  have hCnts := hValid.1.1.1
  have hFlMax := hCnts.1
  have hNvMax := hCnts.2.2.1; have hNcMax := hCnts.2.2.2.1; have hNkMax := hCnts.2.2.2.2.1
  have hNp2Max := hCnts.2.2.2.2.2.1; have hNpcMax := hCnts.2.2.2.2.2.2.1
  have hNeMax := hCnts.2.2.2.2.2.2.2.2.1
  have ⟨hCtrlRng, hKnotRng⟩ := stepV3_edge_rat_rng hEi hValid hKind
  have hBaseC := stepV3_bv64_ctrlBase hNvMax
  have hCrvId := stepV3_bv64_edgeOff (off := (4 : BitVec 64)) (offN := 4) hNvMax hNcMax hNp2Max
    hNpcMax (stepV3_le_max_of_lt hEi hNeMax) rfl (by decide)
  rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, cP, kP, _, _, eP, _, _, _, _, _,
    _, lnv, lcP, lnc, lkP, _, _, lnp2, _, lnpc, leP, _, _, _, _, _, _, _, _, _, _, _, lfl,
    _, hCaF, hKaF, _, _, hEaF, _, _, _, _, _⟩
  rcases hmSc.2 with ⟨_, cP', kP', _, _, eP', _, _, _, _, _,
    _, _, lcP', hcNz, lkP', hkNz, _, _, _, _, leP', heNz, _, _, _, _, _, _, _, _, _, _⟩
  have hCP : cP' = cP := Option.some.inj (lcP'.symm.trans lcP); subst cP'
  have hKP : kP' = kP := Option.some.inj (lkP'.symm.trans lkP); subst kP'
  have hEP : eP' = eP := Option.some.inj (leP'.symm.trans leP); subst eP'
  have hEa := hEaF heNz
  have hEd := hEa.2 eiBv.toNat hEi; rw [← stepV3_bv64_mul_eq eP eiBv 144] at hEd
  rcases hEd with ⟨_, _, _, _, _, _, hDeg32, hCst32, hCcnt32, hKst32, hKcnt32, _, _, _, _,
    _, _, _, _, _, _, lDeg, lCst, lCcnt, lKst, lKcnt, _, _, _, _, _⟩
  let ed := sc.edges[eiBv.toNat]'hEi
  clear hCnts hValid hKind lcP' lkP' leP' heNz hEaF hEa
  dsimp only [Func.wp, brep_stepv3_emit_edge_rat_bspline_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lfl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnv)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnp2)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnpc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF leP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lkP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lcP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lDeg)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lCst)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lCcnt)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lKst)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lKcnt)
    fsteps_nogrp
    ftactic =>
      clear lfl lnv lnc lnp2 lnpc leP lkP lcP lDeg lCst lCcnt lKst lKcnt
      apply stepV3_wp_call_put_ref hRef hmF; intro p1 m1 h1
      apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
      apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
      apply stepV3_wp_call_put_u64 hU64 h3; intro p4 m4 h4
      apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
      let em0 := emitted ++
        stepV3RefBytes (stepV3EdgeBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length + 7 * eiBv.toNat + 4) ++
        stepV3AsciiBytes "=(BOUNDED_CURVE()B_SPLINE_CURVE(" ++
        stepV3DecNatBytes ed.bsDeg ++ stepV3AsciiBytes ",("
      have h5' : (StepV3BufState bufPtr capBv.toNat p5 em0 ⋆ (Eq mSc ⋆ R)) m5 := by
        dsimp only [Arg.val] at h5
        rw [hCrvId, stepV3_bv32_zext64_toNat _ hDeg32] at h5
        simpa only [em0, List.append_assoc, stepV3_c_rat_hdr, stepV3_c_cparen] using h5
      clear hmF h1 h2 h3 h4 h5 hDeg32 hCrvId
      let fCp : Nat → List UInt8 := fun k =>
        (if k = 0 then [] else stepV3AsciiBytes ",") ++
        stepV3RefBytes (stepV3CtrlBase sc.verts.length + ed.bsCtrlSt + 1 * k)
      floop_inv
        (inv := fun (posK, k, ()) mK => k.toNat ≤ ed.bsCtrlCnt ∧
          (StepV3BufState bufPtr capBv.toNat posK
            (em0 ++ stepV3RangeBytes k.toNat fCp) ⋆ (Eq mSc ⋆ R)) mK)
        (μ := fun (_, k, ()) => ed.bsCtrlCnt - k.toNat)
      · fjump; refine ⟨Nat.zero_le _, ?_⟩
        change (StepV3BufState bufPtr capBv.toNat _ (em0 ++ []) ⋆ _) _
        rw [List.append_nil]; exact h5'
      · rename_i mK ihK hkLe hmK
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt := stepV3_bv_lt_zext hCcnt32 (by assumption)
              apply stepV3_wp_put_opt_comma hChunk hmK; intro posJ mJ hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply stepV3_wp_call_put_ref hRef hJ; intro pR mR hR
                  have hId := stepV3_bs_idseq_add hBaseC (stepV3_bv32_zext64_toNat _ hCst32)
                    (stepV3_edge_ctrl_fit hNvMax hNcMax hCtrlRng hkLt)
                  have hR' : (StepV3BufState bufPtr capBv.toNat pR
                      (em0 ++ stepV3RangeBytes (k.toNat + 1) fCp) ⋆ (Eq mSc ⋆ R)) mR := by
                    dsimp only [Arg.val] at hR; rw [hId] at hR
                    rw [← stepV3_range_append_step]; dsimp only [fCp]
                    simpa only [List.append_assoc] using hR
                  clear hJ hR hmK
                  have hk1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hCcnt32) hkLt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change ed.bsCtrlCnt - (k + 1).toNat < ed.bsCtrlCnt - k.toNat
                        rw [hk1]; exact stepV3_meas_step hkLt
                    · ftactic =>
                        refine ⟨by rw [hk1]; exact hkLt, ?_⟩; rw [hk1]; exact hR'
          · ftactic =>
              have hkEnd := stepV3_bv_eq_zext hCcnt32 hkLe (by assumption)
              rw [hkEnd] at hmK; clear hkLe hkEnd ihK h5'
              apply stepV3_wp_call_put_str16 hStr16 hmK; intro p6 m6 h6
              apply stepV3_wp_call_put_str16 hStr16 h6; intro p7 m7 h7
              apply stepV3_wp_call_put_str16 hStr16 h7; intro p8 m8 h8
              apply stepV3_wp_call_put_chunk hChunk h8; intro p9 m9 h9
              let em1 := em0 ++
                stepV3IdSeqBytes (stepV3CtrlCpId sc.verts.length ed.bsCtrlSt) 1 ed.bsCtrlCnt ++
                stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS(("
              have h9' : (StepV3BufState bufPtr capBv.toNat p9 em1 ⋆ (Eq mSc ⋆ R)) m9 := by
                dsimp only [Arg.val] at h9
                dsimp only [em1, stepV3IdSeqBytes, stepV3CtrlCpId, fCp] at h9 ⊢
                simpa only [List.append_assoc, stepV3_c_rat_mid1] using h9
              clear hmK h6 h7 h8 h9
              let fKM : Nat → List UInt8 := fun j =>
                (if j = 0 then [] else stepV3AsciiBytes ",") ++
                stepV3DecNatBytes (sc.knots.getD (ed.bsKnotSt + j) default).mult
              floop_inv
                (inv := fun (posJ, j, ()) mJ => j.toNat ≤ ed.bsKnotCnt ∧
                  (StepV3BufState bufPtr capBv.toNat posJ
                    (em1 ++ stepV3RangeBytes j.toNat fKM) ⋆ (Eq mSc ⋆ R)) mJ)
                (μ := fun (_, j, ()) => ed.bsKnotCnt - j.toNat)
              · fjump; refine ⟨Nat.zero_le _, ?_⟩
                change (StepV3BufState bufPtr capBv.toNat _ (em1 ++ []) ⋆ _) _
                rw [List.append_nil]; exact h9'
              · rename_i mJ ihJ hjLe hmJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjLt := stepV3_bv_lt_zext hKcnt32 (by assumption)
                      apply stepV3_wp_put_opt_comma hChunk hmJ; intro posC mC hC
                      have hKLt := stepV3_add_lt_of_le hKnotRng hjLt
                      have hIdx := stepV3_knot_idx_add (stepV3_bv32_zext64_toNat _ hKst32)
                        (stepV3_add_lt64_of_le_max hNkMax hKnotRng hjLt)
                      have hKa := hKaF (hkNz (stepV3_pos_of_lt hKLt))
                      have ⟨_, hM64, _, lM⟩ := stepV3_knot_at_bv hIdx hKa hKLt
                      clear hKa hKLt hIdx hmJ
                      sym =>
                        fsteps_nogrp
                        ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hC lM)
                        fsteps_nogrp
                        ftactic =>
                          apply stepV3_wp_call_put_u64 hU64 hC; intro pU mU hU
                          have hU' : (StepV3BufState bufPtr capBv.toNat pU
                              (em1 ++ stepV3RangeBytes (j.toNat + 1) fKM) ⋆ (Eq mSc ⋆ R)) mU := by
                            dsimp only [Arg.val] at hU
                            rw [stepV3_bv64_ofNat_toNat hM64] at hU
                            rw [← stepV3_range_append_step]; dsimp only [fKM]
                            simpa only [List.append_assoc] using hU
                          clear hC hU lM hM64
                          have hj1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hKcnt32) hjLt
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                change ed.bsKnotCnt - (j + 1).toNat < ed.bsKnotCnt - j.toNat
                                rw [hj1]; exact stepV3_meas_step hjLt
                            · ftactic =>
                                refine ⟨by rw [hj1]; exact hjLt, ?_⟩; rw [hj1]; exact hU'
                  · ftactic =>
                      have hjEnd := stepV3_bv_eq_zext hKcnt32 hjLe (by assumption)
                      rw [hjEnd] at hmJ; clear hjLe hjEnd ihJ h9'
                      apply stepV3_wp_call_put_chunk hChunk hmJ; intro p10 m10 h10
                      let em2 := em1 ++ stepV3KnotMultsBytes sc.knots ed.bsKnotSt ed.bsKnotCnt ++
                        stepV3AsciiBytes "),("
                      have h10' : (StepV3BufState bufPtr capBv.toNat p10 em2 ⋆
                          (Eq mSc ⋆ R)) m10 := by
                        dsimp only [Arg.val] at h10
                        dsimp only [em2, stepV3KnotMultsBytes, fKM] at h10 ⊢
                        simpa only [List.append_assoc, stepV3_c_pcp] using h10
                      clear hmJ h10
                      let fKV : Nat → List UInt8 := fun j =>
                        (if j = 0 then [] else stepV3AsciiBytes ",") ++
                        stepV3FixedI64Bytes (stepV3IsScale3 sc.flags)
                          (sc.knots.getD (ed.bsKnotSt + j) default).uS
                      floop_inv
                        (inv := fun (posJ2, j2, ()) mJ2 => j2.toNat ≤ ed.bsKnotCnt ∧
                          (StepV3BufState bufPtr capBv.toNat posJ2
                            (em2 ++ stepV3RangeBytes j2.toNat fKV) ⋆ (Eq mSc ⋆ R)) mJ2)
                        (μ := fun (_, j2, ()) => ed.bsKnotCnt - j2.toNat)
                      · fjump; refine ⟨Nat.zero_le _, ?_⟩
                        change (StepV3BufState bufPtr capBv.toNat _ (em2 ++ []) ⋆ _) _
                        rw [List.append_nil]; exact h10'
                      · rename_i mJ2 ihJ2 hj2Le hmJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hj2Lt := stepV3_bv_lt_zext hKcnt32 (by assumption)
                              apply stepV3_wp_put_opt_comma hChunk hmJ2; intro posC mC hC
                              have hKLt := stepV3_add_lt_of_le hKnotRng hj2Lt
                              have hIdx := stepV3_knot_idx_add (stepV3_bv32_zext64_toNat _ hKst32)
                                (stepV3_add_lt64_of_le_max hNkMax hKnotRng hj2Lt)
                              have hKa := hKaF (hkNz (stepV3_pos_of_lt hKLt))
                              have ⟨hUb, _, lU, _⟩ := stepV3_knot_at_bv hIdx hKa hKLt
                              clear hKa hKLt hIdx hmJ2
                              sym =>
                                fsteps_nogrp
                                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hC lU)
                                fsteps_nogrp
                                ftactic =>
                                  apply stepV3_wp_call_put_fixed_fr hFix hFlMax hC; intro pU mU hU
                                  have hU' : (StepV3BufState bufPtr capBv.toNat pU
                                      (em2 ++ stepV3RangeBytes (j2.toNat + 1) fKV) ⋆
                                      (Eq mSc ⋆ R)) mU := by
                                    dsimp only [Arg.val] at hU
                                    rw [stepV3_bv64_ofInt_toInt hUb] at hU
                                    rw [← stepV3_range_append_step]; dsimp only [fKV]
                                    simpa only [List.append_assoc] using hU
                                  clear hC hU lU hUb
                                  have hj21 := stepV3_bv64_succ_lt
                                    (stepV3_lt64_of_lt32 hKcnt32) hj2Lt
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        change ed.bsKnotCnt - (j2 + 1).toNat <
                                          ed.bsKnotCnt - j2.toNat
                                        rw [hj21]; exact stepV3_meas_step hj2Lt
                                    · ftactic =>
                                        refine ⟨by rw [hj21]; exact hj2Lt, ?_⟩; rw [hj21]; exact hU'
                          · ftactic =>
                              have hj2End := stepV3_bv_eq_zext hKcnt32 hj2Le (by assumption)
                              rw [hj2End] at hmJ2; clear hj2Le hj2End ihJ2 h10' hKst32 hKcnt32
                              apply stepV3_wp_call_put_str16 hStr16 hmJ2; intro p11 m11 h11
                              apply stepV3_wp_call_put_str16 hStr16 h11; intro p12 m12 h12
                              apply stepV3_wp_call_put_str16 hStr16 h12; intro p13 m13 h13
                              apply stepV3_wp_call_put_str16 hStr16 h13; intro p14 m14 h14
                              apply stepV3_wp_call_put_chunk hChunk h14; intro p15 m15 h15
                              apply stepV3_wp_call_put_chunk hChunk h15; intro p16 m16 h16
                              let em3 := em2 ++ stepV3KnotValsBytes (stepV3IsScale3 sc.flags)
                                sc.knots ed.bsKnotSt ed.bsKnotCnt ++
                                stepV3AsciiBytes stepV3RatMid2Str
                              have h16' : (StepV3BufState bufPtr capBv.toNat p16 em3 ⋆
                                  (Eq mSc ⋆ R)) m16 := by
                                dsimp only [Arg.val] at h16
                                dsimp only [em3, stepV3KnotValsBytes, fKV] at h16 ⊢
                                simpa only [List.append_assoc, stepV3_c_rat_mid2_bytes] using h16
                              clear hmJ2 h11 h12 h13 h14 h15 h16
                              apply stepV3_wp_rat_weights_tail hChunk hStr16 hU64 hU64Fix
                                hFlMax hNcMax hCst32 hCcnt32 rfl rfl hCtrlRng
                                (fun hPos => hCaF (hcNz hPos)) h16'
                              intro pF mF hF
                              apply hQ pF mF; refine stepV3_thaw_P hmP ?_
                              unfold stepV3EdgeRatBSplineBytes
                              rw [stepV3GetD_eq_getElem sc.edges eiBv.toNat hEi]
                              dsimp only [em3, em2, em1, em0] at hF ⊢
                              rw [stepV3_rat_mid2_str_eq] at hF
                              simpa only [List.append_assoc] using hF

/-! ## 4. Function `27`: `brep_stepv3_emit_edge_one_wp` -/

private theorem stepV3_edge_kind_eq5 {sc : StepV3SceneModel} {e : Nat} (he : e < sc.edges.length)
    (hValid : StepV3SceneValid sc)
    (h1 : (sc.edges[e]'he).curveKind ≠ 1) (h2 : (sc.edges[e]'he).curveKind ≠ 2)
    (h3 : (sc.edges[e]'he).curveKind ≠ 3) (h4 : (sc.edges[e]'he).curveKind ≠ 4) :
    (sc.edges[e]'he).curveKind = stepV3CurveRatBSpline := by
  have hEv := (hValid.1.1.2.2.1 e he).2.2.2.2.2.2.2.2
  rcases hEv with ha | hb | hc | hd | hf
  · exact absurd ha.1 h1
  · exact absurd hb.1 h2
  · exact absurd hc.1 h3
  · exact absurd hd.1 h4
  · exact hf.1

private theorem stepV3_bv64_pc_idseq {nv nc np2 pcs : Nat} {k : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hpcs32 : pcs < 2 ^ 32) (hpcsRng : pcs + k.toNat < stepV3MaxCount + 1) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 +
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 pcs) + k) * (3 : BitVec 64) +
      (2 : BitVec 64)).toNat = stepV3PcEntId nv nc np2 pcs + 3 * k.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hB := stepV3_bv64_pcBase hnv hnc hnp2
  have hPz := stepV3_bv32_zext64_toNat pcs hpcs32
  have hAdd : (BitVec.zeroExtend 64 (BitVec.ofNat 32 pcs) + k).toNat = pcs + k.toNat := by
    rw [stepV3_bv64_add_toNat (by rw [hPz]; omega), hPz]
  have h3 : ((BitVec.zeroExtend 64 (BitVec.ofNat 32 pcs) + k) * (3 : BitVec 64)).toNat =
      (pcs + k.toNat) * 3 := by
    rw [BitVec.toNat_mul, hAdd, show (3 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hA : ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 +
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 pcs) + k) * (3 : BitVec 64)).toNat =
      stepV3PcBase nv nc np2 + (pcs + k.toNat) * 3 := by
    rw [stepV3_bv64_add_toNat (by
      rw [hB, h3]; unfold stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega), hB, h3]
  unfold stepV3PcEntId
  rw [stepV3_bv64_add_toNat (by
      rw [hA, show (2 : BitVec 64).toNat = 2 from rfl]
      unfold stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hA, show (2 : BitVec 64).toNat = 2 from rfl]; omega

private theorem stepV3_bv64_zext_cpId {v : Nat} (hv32 : v < 2 ^ 32) (hvMax : v ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.zeroExtend 64 (BitVec.ofNat 32 v) * (2 : BitVec 64)).toNat =
      stepV3CpId v := by
  have hZ := stepV3_bv32_zext64_toNat v hv32
  simpa [hZ] using stepV3_bv64_cpId (v := BitVec.zeroExtend 64 (BitVec.ofNat 32 v)) (by omega)

private theorem stepV3_bv64_zext_vpId {v : Nat} (hv32 : v < 2 ^ 32) (hvMax : v ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.zeroExtend 64 (BitVec.ofNat 32 v) * (2 : BitVec 64) +
      (1 : BitVec 64)).toNat = stepV3VpId v := by
  have hZ := stepV3_bv32_zext64_toNat v hv32
  simpa [hZ] using stepV3_bv64_vpId (v := BitVec.zeroExtend 64 (BitVec.ofNat 32 v)) (by omega)

private theorem stepV3_edge_base_fit3 {nv nc np2 npc : Nat} {ei : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hei : ei.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      ei * (7 : BitVec 64)).toNat + 3 < 2 ^ 64 := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  rw [stepV3_bv64_edgeBlock hnv hnc hnp2 hnpc hei]
  unfold stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega

private theorem stepV3_zext_ne_c {x : Nat} {c : BitVec 64}
    (hx : x < 2 ^ 32) (h : ¬ BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = c) : x ≠ c.toNat :=
  fun heq => h ((stepV3_zext_eq_iff hx).mpr heq)

private theorem stepV3_zext_gt0_iff {x : Nat} (hx : x < 2 ^ 32) :
    (0 : BitVec 64).toNat < x % 2 ^ 32 % 2 ^ 64 ↔ 0 < x := by
  have h64 := stepV3_lt64_of_lt32 hx
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt h64]; rfl

private theorem stepV3_vec3_ax_eq {eP ei : BitVec 64} {v : StepV3Vec3Model} {m : Mem 64}
    (h : StepV3Vec3At ((eP + ei * 144#64 + 56#64) + 24#64) v m) :
    StepV3Vec3At (eP + ei * 144#64 + 80#64) v m := by
  have hEq : (eP + ei * 144#64 + 56#64) + 24#64 = eP + ei * 144#64 + 80#64 := by
    rw [BitVec.add_assoc]; rfl
  rwa [hEq] at h

private theorem stepV3_wp_edge_one_sc_ec {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {hGt hLt hNe : Ty.bool = i64.mask}
    {buf cap pos ei eP basePc crvId scId ecId vsBv veBv : BitVec 64}
    {nv nc np2 npc pcs pcc vs ve ebN : Nat} {em1 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hNvMax : nv ≤ stepV3MaxCount) (hNcMax : nc ≤ stepV3MaxCount)
    (hNp2Max : np2 ≤ stepV3MaxCount) (hNpcMax : npc ≤ stepV3MaxCount)
    (hPcs32 : pcs < 2 ^ 32) (hPcc32 : pcc < 2 ^ 32)
    (hPcRng : pcc > 0 → pcs + pcc ≤ npc)
    (hBasePcEq : basePc = (20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) +
      BitVec.ofNat 64 nc + BitVec.ofNat 64 np2)
    (hCrvId : crvId.toNat = ebN + 4) (hScId : scId.toNat = ebN + 5)
    (hEcId : ecId.toNat = ebN + 6)
    (hVpVs : ((20 : BitVec 64) + vsBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat = stepV3VpId vs)
    (hVpVe : ((20 : BitVec 64) + veBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat = stepV3VpId ve)
    (lPcc : ∀ m', (StepV3BufState buf cap.toNat pos em1 ⋆ R) m' →
      loadVal m' i32 (eP + ei * 144#64 + 48#64) = some (BitVec.ofNat 32 pcc))
    (lPcs : ∀ m', (StepV3BufState buf cap.toNat pos em1 ⋆ R) m' →
      loadVal m' i32 (eP + ei * 144#64 + 44#64) = some (BitVec.ofNat 32 pcs))
    (hm : (StepV3BufState buf cap.toNat pos em1 ⋆ R) m)
    (hDone : ∀ p' m',
      (StepV3BufState buf cap.toNat p'
        (em1 ++
          (if pcc > 0 then
            stepV3RefBytes (ebN + 5) ++ stepV3AsciiBytes "=SURFACE_CURVE(''," ++
              stepV3RefBytes (ebN + 4) ++ stepV3AsciiBytes ",(" ++
              stepV3IdSeqBytes (stepV3PcEntId nv nc np2 pcs) 3 pcc ++
              stepV3AsciiBytes "),.CURVE_3D.);\n"
          else []) ++
          stepV3RefBytes (ebN + 6) ++ stepV3AsciiBytes "=EDGE_CURVE('ec_" ++
          stepV3DecNatBytes ei.toNat ++ stepV3AsciiBytes "'," ++
          stepV3RefBytes (stepV3VpId vs) ++ stepV3AsciiBytes "," ++
          stepV3RefBytes (stepV3VpId ve) ++ stepV3AsciiBytes "," ++
          stepV3RefBytes (if pcc > 0 then ebN + 5 else ebN + 4) ++
          stepV3AsciiBytes ",.T.);\n") ⋆ R) m' →
      Q (p', ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var ei, Arg.imm 144, ())) fun a1 =>
       .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var eP, Arg.var a1.1, ())) fun a2 =>
       .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var a2.1, Arg.imm 48, ())) fun a3 =>
       .load i32 (Arg.var a3.1) fun ld =>
       .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun pccV =>
       .group (sig := [[i64, i64]])
         (fun _ => Blocks.cons (fun pg =>
           .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
             (Arg.var buf, Arg.var cap, Arg.var pg.1, Arg.var ecId, ()) fun c1 =>
           .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
             (Arg.var buf, Arg.var cap, Arg.var c1.1, Arg.imm 0x55435F454744453D,
               Arg.imm 0x5F63652728455652, ()) fun c2 =>
           .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_u64"
             (Arg.var buf, Arg.var cap, Arg.var c2.1, Arg.var ei, ()) fun c3 =>
           .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
             (Arg.var buf, Arg.var cap, Arg.var c3.1, Arg.imm 0x0000000000002C27, Arg.imm 2, ())
             fun c4 =>
           .let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var vsBv, Arg.imm 2, ())) fun v1 =>
           .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.imm 20, Arg.var v1.1, ())) fun v2 =>
           .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var v2.1, Arg.imm 1, ())) fun v3 =>
           .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
             (Arg.var buf, Arg.var cap, Arg.var c4.1, Arg.var v3.1, ()) fun c5 =>
           .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
             (Arg.var buf, Arg.var cap, Arg.var c5.1, Arg.imm 44, Arg.imm 1, ()) fun c6 =>
           .let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var veBv, Arg.imm 2, ())) fun w1 =>
           .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.imm 20, Arg.var w1.1, ())) fun w2 =>
           .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var w2.1, Arg.imm 1, ())) fun w3 =>
           .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
             (Arg.var buf, Arg.var cap, Arg.var c6.1, Arg.var w3.1, ()) fun c7 =>
           .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
             (Arg.var buf, Arg.var cap, Arg.var c7.1, Arg.imm 44, Arg.imm 1, ()) fun c8 =>
           .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
             (Arg.var buf, Arg.var cap, Arg.var c8.1, Arg.var pg.2.1, ()) fun c9 =>
           .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
             (Arg.var buf, Arg.var cap, Arg.var c9.1, Arg.imm 0x000A3B292E542E2C, Arg.imm 7, ())
             fun c10 => .ret (Arg.var c10.1, ())) Blocks.nil)
         fun J2 =>
         .let_ (Op.mk (sig := [i64, i64]) (.cmp .ugt i64 .bool hGt)
           (Arg.var pccV.1, Arg.imm 0, ())) fun cg =>
         .jnz (Arg.var cg.1)
           (.let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var ei, Arg.imm 144, ())) fun b1 =>
            .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var eP, Arg.var b1.1, ())) fun b2 =>
            .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var b2.1, Arg.imm 44, ())) fun b3 =>
            .load i32 (Arg.var b3.1) fun ld =>
            .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun pcsV =>
            .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
              (Arg.var buf, Arg.var cap, Arg.var pos, Arg.var scId, ()) fun s1 =>
            .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
              (Arg.var buf, Arg.var cap, Arg.var s1.1, Arg.imm 0x454341465255533D,
                Arg.imm 0x272845565255435F, ()) fun s2 =>
            .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
              (Arg.var buf, Arg.var cap, Arg.var s2.1, Arg.imm 0x0000000000002C27, Arg.imm 2, ())
              fun s3 =>
            .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
              (Arg.var buf, Arg.var cap, Arg.var s3.1, Arg.var crvId, ()) fun s4 =>
            .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
              (Arg.var buf, Arg.var cap, Arg.var s4.1, Arg.imm 0x000000000000282C, Arg.imm 2, ())
              fun s5 =>
            .group (sig := [[i64, i64]])
              (fun Jk => Blocks.cons (fun pk =>
                .let_ (Op.mk (sig := [i64, i64]) (.cmp .ult i64 .bool hLt)
                  (Arg.var pk.2.1, Arg.var pccV.1, ())) fun cl =>
                .jnz (Arg.var cl.1)
                  (.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun pC =>
                      .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                        (Arg.var pcsV.1, Arg.var pk.2.1, ())) fun r1 =>
                      .let_ (Op.mk (sig := [i64, i64]) (.mul i64)
                        (Arg.var r1.1, Arg.imm 3, ())) fun r2 =>
                      .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                        (Arg.var basePc, Arg.var r2.1, ())) fun r3 =>
                      .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                        (Arg.var r3.1, Arg.imm 2, ())) fun r4 =>
                      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
                        (Arg.var buf, Arg.var cap, Arg.var pC.1, Arg.var r4.1, ()) fun pR =>
                      .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                        (Arg.var pk.2.1, Arg.imm 1, ())) fun k1 =>
                      .jump Jk.1 (Arg.var pR.1, Arg.var k1.1, ())) Blocks.nil)
                    fun Jc =>
                    .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool hNe)
                      (Arg.var pk.2.1, Arg.imm 0, ())) fun cn =>
                    .jnz (Arg.var cn.1)
                      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
                        (Arg.var buf, Arg.var cap, Arg.var pk.1, Arg.imm 44, Arg.imm 1, ())
                        fun p1 => .jump Jc.1 (Arg.var p1.1, ()))
                      (.jump Jc.1 (Arg.var pk.1, ())))
                  (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
                    (Arg.var buf, Arg.var cap, Arg.var pk.1, Arg.imm 0x45565255432E2C29,
                      Arg.imm 8, ()) fun s6 =>
                   .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
                    (Arg.var buf, Arg.var cap, Arg.var s6.1, Arg.imm 0x000A3B292E44335F,
                      Arg.imm 7, ()) fun s7 =>
                   .jump J2.1 (Arg.var s7.1, Arg.var scId, ()))) Blocks.nil)
              fun Jk => .jump Jk.1 (Arg.var s5.1, Arg.imm 0, ()))
           (.jump J2.1 (Arg.var pos, Arg.var crvId, ()))) m := by
  subst hBasePcEq
  let scBytes : List UInt8 :=
    if pcc > 0 then
      stepV3RefBytes (ebN + 5) ++ stepV3AsciiBytes "=SURFACE_CURVE(''," ++
        stepV3RefBytes (ebN + 4) ++ stepV3AsciiBytes ",(" ++
        stepV3IdSeqBytes (stepV3PcEntId nv nc np2 pcs) 3 pcc ++
        stepV3AsciiBytes "),.CURVE_3D.);\n"
    else []
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (lPcc m hm)
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (fun (pg : BitVec 64 × BitVec 64) => (pg.1, pg.2, ()))
        (fun (pos2, grBv) m2 =>
          grBv.toNat = (if pcc > 0 then ebN + 5 else ebN + 4) ∧
          (StepV3BufState buf cap.toNat pos2 (em1 ++ scBytes) ⋆ R) m2) ?_ ?_
      · intro _ ⟨pos2, grBv⟩ m2 ⟨hGrEq, h2⟩
        apply stepV3_wp_call_put_ref hRef h2; intro c1 m1 h1
        apply stepV3_wp_call_put_str16 hStr16 h1; intro c2 m2' h2'
        apply stepV3_wp_call_put_u64 hU64 h2'; intro c3 m3 h3
        apply stepV3_wp_call_put_chunk hChunk h3; intro c4 m4 h4
        sym =>
          fsteps_nogrp
          ftactic =>
            apply stepV3_wp_call_put_ref hRef h4; intro c5 m5 h5
            apply stepV3_wp_call_put_chunk hChunk h5; intro c6 m6 h6
            sym =>
              fsteps_nogrp
              ftactic =>
                apply stepV3_wp_call_put_ref hRef h6; intro c7 m7 h7
                apply stepV3_wp_call_put_chunk hChunk h7; intro c8 m8 h8
                apply stepV3_wp_call_put_ref hRef h8; intro c9 m9 h9
                apply stepV3_wp_call_put_chunk hChunk h9; intro c10 m10 h10
                apply hDone c10 m10
                dsimp only [Arg.val] at h10; rw [hEcId, hVpVs, hVpVe, hGrEq] at h10
                dsimp only [scBytes] at h10 ⊢
                simpa only [List.append_assoc, stepV3_c_ec_hdr, stepV3_c_qc, stepV3_chunk_comma,
                  stepV3_c_t_end] using h10
      · intro _ hJ2
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hGt0 : pcc > 0 := (stepV3_zext_gt0_iff hPcc32).mp (by assumption)
              have hPR := hPcRng hGt0
              sym =>
                fsteps_nogrp
                ftactic => apply stepV3_wp_load32 (lPcs m hm)
                fsteps_nogrp
                ftactic =>
                  apply stepV3_wp_call_put_ref hRef hm; intro s1 ms1 hs1
                  apply stepV3_wp_call_put_str16 hStr16 hs1; intro s2 ms2 hs2
                  apply stepV3_wp_call_put_chunk hChunk hs2; intro s3 ms3 hs3
                  apply stepV3_wp_call_put_ref hRef hs3; intro s4 ms4 hs4
                  apply stepV3_wp_call_put_chunk hChunk hs4; intro s5 ms5 hs5
                  let emS := em1 ++ stepV3RefBytes (ebN + 5) ++
                    stepV3AsciiBytes "=SURFACE_CURVE(''," ++ stepV3RefBytes (ebN + 4) ++
                    stepV3AsciiBytes ",("
                  have hs5' : (StepV3BufState buf cap.toNat s5 emS ⋆ R) ms5 := by
                    dsimp only [Arg.val] at hs5; rw [hScId, hCrvId] at hs5
                    simpa only [emS, List.append_assoc, stepV3_c_sc_hdr, stepV3_c_cparen] using hs5
                  clear hm hs1 hs2 hs3 hs4 hs5
                  let fPc : Nat → List UInt8 := fun k =>
                    (if k = 0 then [] else stepV3AsciiBytes ",") ++
                    stepV3RefBytes (stepV3PcEntId nv nc np2 pcs + 3 * k)
                  floop_inv
                    (inv := fun (posK, k, ()) mK => k.toNat ≤ pcc ∧
                      (StepV3BufState buf cap.toNat posK
                        (emS ++ stepV3RangeBytes k.toNat fPc) ⋆ R) mK)
                    (μ := fun (_, k, ()) => pcc - k.toNat)
                  · fjump; refine ⟨Nat.zero_le _, ?_⟩
                    change (StepV3BufState buf cap.toNat _ (emS ++ []) ⋆ _) _
                    rw [List.append_nil]; exact hs5'
                  · rename_i mK ihK hkLe hmK
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hkLt := stepV3_bv_lt_zext hPcc32 (by assumption)
                          apply stepV3_wp_put_opt_comma hChunk hmK; intro posJ mJ hJ
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply stepV3_wp_call_put_ref hRef hJ; intro pR mR hR
                              have hId := stepV3_bv64_pc_idseq hNvMax hNcMax hNp2Max hPcs32
                                (Nat.lt_of_lt_of_le (stepV3_add_lt_of_le hPR hkLt)
                                  (Nat.le_trans hNpcMax (Nat.le_succ _)))
                              have hR' : (StepV3BufState buf cap.toNat pR
                                  (emS ++ stepV3RangeBytes (k.toNat + 1) fPc) ⋆ R) mR := by
                                dsimp only [Arg.val] at hR; rw [hId] at hR
                                rw [← stepV3_range_append_step]; dsimp only [fPc]
                                simpa only [List.append_assoc] using hR
                              clear hJ hR hmK
                              have hk1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hPcc32) hkLt
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    change pcc - (k + 1).toNat < pcc - k.toNat
                                    rw [hk1]; exact stepV3_meas_step hkLt
                                · ftactic =>
                                    refine ⟨by rw [hk1]; exact hkLt, ?_⟩; rw [hk1]; exact hR'
                      · ftactic =>
                          have hkEnd := stepV3_bv_eq_zext hPcc32 hkLe (by assumption)
                          rw [hkEnd] at hmK; clear hkLe hkEnd ihK hs5'
                          apply stepV3_wp_call_put_chunk hChunk hmK; intro s6 ms6 hs6
                          apply stepV3_wp_call_put_chunk hChunk hs6; intro s7 ms7 hs7
                          apply hJ2 (s7, scId) ms7
                          refine ⟨by rw [ite_eq_left hGt0]; exact hScId, ?_⟩
                          dsimp only [Arg.val] at hs7; dsimp only [scBytes]
                          rw [ite_eq_left hGt0]
                          dsimp only [emS, stepV3IdSeqBytes, fPc] at hs7 ⊢
                          simpa only [List.append_assoc, stepV3_c_sc_tail] using hs7
          · ftactic =>
              have hNGt : ¬ pcc > 0 := fun h =>
                (by assumption : ¬ (0 : BitVec 64).toNat < _)
                  ((stepV3_zext_gt0_iff hPcc32).mpr h)
              apply hJ2 (pos, crvId) m
              refine ⟨by rw [ite_eq_right hNGt]; exact hCrvId, ?_⟩
              dsimp only [scBytes]; rw [ite_eq_right hNGt, List.append_nil]; exact hm

/-- 27. `brep_stepv3_emit_edge_one_wp` (Tier 5c: curve dispatch + `SURFACE_CURVE` + `EC`). -/
public theorem brep_stepv3_emit_edge_one_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hU64Fix : Γ.Has "brep_stepv3_put_u64_fixed" brepStepV3PutU64FixedSpec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hVec3 : Γ.Has "brep_stepv3_put_vec3" brepStepV3PutVec3Spec)
    (hAx2 : Γ.Has "brep_stepv3_emit_ax2" brepStepV3EmitAx2Spec)
    (hBS : Γ.Has "brep_stepv3_emit_edge_bspline" brepStepV3EmitEdgeBSplineSpec)
    (hRat : Γ.Has "brep_stepv3_emit_edge_rat_bspline" brepStepV3EmitEdgeRatBSplineSpec) :
    ∀ xs m Q X, brepStepV3EmitEdgeOneSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_edge_one.body xs m Q X := by
  dsimp [brep_stepv3_emit_edge_one]
  rintro ⟨descPtr, eiBv, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hEi, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepV3Scene_freeze hm
  have hCnts := hValid.1.1.1
  have hFlMax := hCnts.1
  have hNvMax := hCnts.2.2.1; have hNcMax := hCnts.2.2.2.1; have hNp2Max := hCnts.2.2.2.2.2.1
  have hNpcMax := hCnts.2.2.2.2.2.2.1; have hNeMax := hCnts.2.2.2.2.2.2.2.2.1
  have hEdV := hValid.1.1.2.2.1 eiBv.toNat hEi
  have hVsLt : (sc.edges[eiBv.toNat]'hEi).vStart < sc.verts.length := hEdV.2.1
  have hVeLt : (sc.edges[eiBv.toNat]'hEi).vEnd < sc.verts.length := hEdV.2.2.1
  have hPcRng : (sc.edges[eiBv.toNat]'hEi).pcCnt > 0 →
      (sc.edges[eiBv.toNat]'hEi).pcStart + (sc.edges[eiBv.toNat]'hEi).pcCnt ≤ sc.pcurves.length :=
    hEdV.2.2.2.2.2.2.2.1
  have heiMax := stepV3_le_max_of_lt hEi hNeMax
  have hEb := stepV3_bv64_edgeBlock hNvMax hNcMax hNp2Max hNpcMax heiMax
  have hEb1 := stepV3_bv64_edgeOff (off := (1 : BitVec 64)) (offN := 1) hNvMax hNcMax hNp2Max
    hNpcMax heiMax rfl (by decide)
  have hEb3 := stepV3_bv64_edgeOff (off := (3 : BitVec 64)) (offN := 3) hNvMax hNcMax hNp2Max
    hNpcMax heiMax rfl (by decide)
  have hCrvId := stepV3_bv64_edgeOff (off := (4 : BitVec 64)) (offN := 4) hNvMax hNcMax hNp2Max
    hNpcMax heiMax rfl (by decide)
  have hScId := stepV3_bv64_edgeOff (off := (5 : BitVec 64)) (offN := 5) hNvMax hNcMax hNp2Max
    hNpcMax heiMax rfl (by decide)
  have hEcId := stepV3_bv64_edgeOff (off := (6 : BitVec 64)) (offN := 6) hNvMax hNcMax hNp2Max
    hNpcMax heiMax rfl (by decide)
  have hFit3 := stepV3_edge_base_fit3 hNvMax hNcMax hNp2Max hNpcMax heiMax
  rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, eP, _, _, _, _, _,
    _, lnv, _, lnc, _, _, _, lnp2, _, lnpc, leP, _, _, _, _, _, _, _, _, _, _, _, lfl,
    _, _, _, _, _, hEaF, _, _, _, _, _⟩
  rcases hmSc.2 with ⟨_, _, _, _, _, eP', _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, leP', heNz, _, _, _, _, _, _, _, _, _, _⟩
  have hEP : eP' = eP := Option.some.inj (leP'.symm.trans leP); subst eP'
  have hEa := hEaF heNz
  have hEd := hEa.2 eiBv.toNat hEi; rw [← stepV3_bv64_mul_eq eP eiBv 144] at hEd
  rcases hEd with ⟨_, hCk32, hVs32, hVe32, _, _, _, _, _, _, _, hPcs32, hPcc32, hP064, hP164,
    _, lCk, lVs, lVe, _, _, _, _, _, _, _, lPcs, lPcc, hFrAt, lP0, lP1⟩
  let ed := sc.edges[eiBv.toNat]'hEi
  have hCpVs := stepV3_bv64_zext_cpId hVs32 (stepV3_le_max_of_lt hVsLt hNvMax)
  have hVpVs := stepV3_bv64_zext_vpId hVs32 (stepV3_le_max_of_lt hVsLt hNvMax)
  have hVpVe := stepV3_bv64_zext_vpId hVe32 (stepV3_le_max_of_lt hVeLt hNvMax)
  clear hCnts hEdV leP' heNz hEaF hEa hVsLt hVeLt hm
  let ebN := stepV3EdgeBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
    sc.pcurves.length + 7 * eiBv.toNat
  let crvBytes : List UInt8 :=
    if ed.curveKind = stepV3CurveLine then
      stepV3RefBytes ebN ++ stepV3AsciiBytes "=DIRECTION(''," ++
        stepV3Vec3Bytes (stepV3IsScale3 sc.flags) ed.frame.ax ++ stepV3AsciiBytes ");\n" ++
      stepV3RefBytes (ebN + 1) ++ stepV3AsciiBytes "=VECTOR(''," ++
        stepV3RefBytes ebN ++ stepV3AsciiBytes "," ++
        stepV3FixedU64Bytes (stepV3IsScale3 sc.flags) ed.param0S ++ stepV3AsciiBytes ");\n" ++
      stepV3RefBytes (ebN + 4) ++ stepV3AsciiBytes "=LINE('gc_" ++
        stepV3DecNatBytes eiBv.toNat ++ stepV3AsciiBytes "'," ++
        stepV3RefBytes (stepV3CpId ed.vStart) ++ stepV3AsciiBytes "," ++
        stepV3RefBytes (ebN + 1) ++ stepV3AsciiBytes ");\n"
    else if ed.curveKind = stepV3CurveCircle then
      stepV3Ax2Bytes (stepV3IsScale3 sc.flags) ebN ed.frame ++
      stepV3RefBytes (ebN + 4) ++ stepV3AsciiBytes "=CIRCLE('gc_" ++
        stepV3DecNatBytes eiBv.toNat ++ stepV3AsciiBytes "'," ++
        stepV3RefBytes (ebN + 3) ++ stepV3AsciiBytes "," ++
        stepV3FixedU64Bytes (stepV3IsScale3 sc.flags) ed.param0S ++ stepV3AsciiBytes ");\n"
    else if ed.curveKind = stepV3CurveEllipse then
      stepV3Ax2Bytes (stepV3IsScale3 sc.flags) ebN ed.frame ++
      stepV3RefBytes (ebN + 4) ++ stepV3AsciiBytes "=ELLIPSE('gc_" ++
        stepV3DecNatBytes eiBv.toNat ++ stepV3AsciiBytes "'," ++
        stepV3RefBytes (ebN + 3) ++ stepV3AsciiBytes "," ++
        stepV3FixedU64Bytes (stepV3IsScale3 sc.flags) ed.param0S ++ stepV3AsciiBytes "," ++
        stepV3FixedU64Bytes (stepV3IsScale3 sc.flags) ed.param1S ++ stepV3AsciiBytes ");\n"
    else if ed.curveKind = stepV3CurveBSpline then
      stepV3EdgeBSplineBytes sc eiBv.toNat
    else
      stepV3EdgeRatBSplineBytes sc eiBv.toNat
  dsimp only [Func.wp, brep_stepv3_emit_edge_one_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lfl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnv)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnp2)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnpc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF leP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lCk)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lVs)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmF lVe)
    fsteps_nogrp
    ftactic =>
      clear lfl lnv lnc lnp2 lnpc leP lCk lVs lVe
      refine wp_join_state1 (fun x : BitVec 64 => x) (fun pos1 m1 =>
        (StepV3BufState bufPtr capBv.toNat pos1 (emitted ++ crvBytes) ⋆ (Eq mSc ⋆ R)) m1) ?_ ?_
      · intro _ pos1 m1 h1
        clear hFrAt lP0 lP1 hP064 hP164 hCk32 hEb hEb1 hEb3 hFit3 hCpVs hmF hValid
        apply stepV3_wp_edge_one_sc_ec hChunk hStr16 hU64 hRef hNvMax hNcMax hNp2Max hNpcMax
          hPcs32 hPcc32 hPcRng rfl hCrvId hScId hEcId hVpVs hVpVe
          (fun _ h => stepV3_load_from_frozen h lPcc)
          (fun _ h => stepV3_load_from_frozen h lPcs) h1
        intro pF mF hF
        apply hQ pF mF; refine stepV3Scene_thaw hmSc ?_
        unfold stepV3EdgeOneBytes
        rw [stepV3GetD_eq_getElem sc.edges eiBv.toNat hEi]
        dsimp only [crvBytes, ebN, stepV3EdgeBSplineBytes, stepV3EdgeRatBSplineBytes] at hF ⊢
        rw [stepV3GetD_eq_getElem sc.edges eiBv.toNat hEi] at hF
        simpa only [List.append_assoc] using hF
      · intro _ hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hEq1 : ed.curveKind = stepV3CurveLine :=
                (stepV3_zext_eq_iff hCk32 (c := 1#64)).mp (by assumption)
              apply stepV3_wp_call_put_ref hRef hmF; intro p1 m1 h1
              apply stepV3_wp_call_put_chunk hChunk h1; intro p2 m2 h2
              apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply stepV3_wp_call_put_vec3_fr hVec3 hFlMax (stepV3_vec3_ax_eq hFrAt.2.1) h3
                  intro p4 m4 h4
                  apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
                  apply stepV3_wp_call_put_ref hRef h5; intro p6 m6 h6
                  apply stepV3_wp_call_put_chunk hChunk h6; intro p7 m7 h7
                  apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                  apply stepV3_wp_call_put_ref hRef h8; intro p9 m9 h9
                  apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
                  clear hmF h1 h2 h3 h4 h5 h6 h7 h8 h9
                  sym =>
                    fsteps_nogrp
                    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h10 lP0)
                    fsteps_nogrp
                    ftactic =>
                      apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h10; intro p11 m11 h11
                      apply stepV3_wp_call_put_chunk hChunk h11; intro p12 m12 h12
                      apply stepV3_wp_call_put_ref hRef h12; intro p13 m13 h13
                      apply stepV3_wp_call_put_chunk hChunk h13; intro p14 m14 h14
                      apply stepV3_wp_call_put_chunk hChunk h14; intro p15 m15 h15
                      apply stepV3_wp_call_put_u64 hU64 h15; intro p16 m16 h16
                      apply stepV3_wp_call_put_chunk hChunk h16; intro p17 m17 h17
                      clear h10 h11 h12 h13 h14 h15 h16
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply stepV3_wp_call_put_ref hRef h17; intro p18 m18 h18
                          apply stepV3_wp_call_put_chunk hChunk h18; intro p19 m19 h19
                          apply stepV3_wp_call_put_ref hRef h19; intro p20 m20 h20
                          apply stepV3_wp_call_put_chunk hChunk h20; intro p21 m21 h21
                          apply hJ1 p21 m21
                          dsimp only [Arg.val, lift2] at h21
                          rw [hEb, hEb1, hCrvId, hCpVs, stepV3_bv64_ofNat_toNat hP064] at h21
                          dsimp only [crvBytes, ebN]
                          rw [ite_eq_left hEq1]
                          simpa only [List.append_assoc, stepV3_c_dir, stepV3_c_vec, stepV3_c_line,
                            stepV3_c_qc, stepV3_chunk_comma, stepV3_c_end1] using h21
          · ftactic =>
              have hNe1 : ed.curveKind ≠ stepV3CurveLine :=
                stepV3_zext_ne_c (c := 1#64) hCk32 (by assumption)
              apply stepV3_wp_group_jump1; intro _ hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hEq2 : ed.curveKind = stepV3CurveCircle :=
                      (stepV3_zext_eq_iff hCk32 (c := 2#64)).mp (by assumption)
                    apply stepV3_wp_call_emit_ax2_fr hAx2 hFlMax hFit3 hFrAt hmF; intro p1 m1 h1
                    apply stepV3_wp_call_put_ref hRef h1; intro p2 m2 h2
                    apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                    apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
                    apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
                    apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
                    apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
                    apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                    clear hmF h1 h2 h3 h4 h5 h6 h7
                    sym =>
                      fsteps_nogrp
                      ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h8 lP0)
                      fsteps_nogrp
                      ftactic =>
                        apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h8; intro p9 m9 h9
                        apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
                        apply hJ2 p10 m10; apply hJ1 p10 m10
                        dsimp only [Arg.val, lift2] at h10
                        rw [hEb, hEb3, hCrvId, stepV3_bv64_ofNat_toNat hP064] at h10
                        dsimp only [crvBytes, ebN]
                        rw [ite_eq_right hNe1, ite_eq_left hEq2]
                        simpa only [List.append_assoc, stepV3_c_circ, stepV3_c_qc,
                          stepV3_chunk_comma, stepV3_c_end1] using h10
                · ftactic =>
                    have hNe2 : ed.curveKind ≠ stepV3CurveCircle :=
                      stepV3_zext_ne_c (c := 2#64) hCk32 (by assumption)
                    apply stepV3_wp_group_jump1; intro _ hJ3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hEq3 : ed.curveKind = stepV3CurveEllipse :=
                            (stepV3_zext_eq_iff hCk32 (c := 3#64)).mp (by assumption)
                          apply stepV3_wp_call_emit_ax2_fr hAx2 hFlMax hFit3 hFrAt hmF
                          intro p1 m1 h1
                          apply stepV3_wp_call_put_ref hRef h1; intro p2 m2 h2
                          apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                          apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
                          apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
                          apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
                          apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
                          apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                          clear hmF h1 h2 h3 h4 h5 h6 h7
                          sym =>
                            fsteps_nogrp
                            ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h8 lP0)
                            fsteps_nogrp
                            ftactic =>
                              apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h8
                              intro p9 m9 h9
                              apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
                              sym =>
                                fsteps_nogrp
                                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen h10 lP1)
                                fsteps_nogrp
                                ftactic =>
                                  apply stepV3_wp_call_put_u64_fixed_fr hU64Fix hFlMax h10
                                  intro p11 m11 h11
                                  apply stepV3_wp_call_put_chunk hChunk h11; intro p12 m12 h12
                                  apply hJ3 p12 m12; apply hJ2 p12 m12; apply hJ1 p12 m12
                                  dsimp only [Arg.val, lift2] at h12
                                  rw [hEb, hEb3, hCrvId, stepV3_bv64_ofNat_toNat hP064,
                                    stepV3_bv64_ofNat_toNat hP164] at h12
                                  dsimp only [crvBytes, ebN]
                                  rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_left hEq3]
                                  simpa only [List.append_assoc, stepV3_c_ell, stepV3_c_qc,
                                    stepV3_chunk_comma, stepV3_c_end1] using h12
                      · ftactic =>
                          have hNe3 : ed.curveKind ≠ stepV3CurveEllipse :=
                            stepV3_zext_ne_c (c := 3#64) hCk32 (by assumption)
                          apply stepV3_wp_group_jump1; intro _ hJ4
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hEq4 : ed.curveKind = stepV3CurveBSpline :=
                                  (stepV3_zext_eq_iff hCk32 (c := 4#64)).mp (by assumption)
                                have hKind4 : (sc.edges.getD eiBv.toNat default).curveKind =
                                    stepV3CurveBSpline := by
                                  rw [stepV3GetD_eq_getElem sc.edges eiBv.toNat hEi]; exact hEq4
                                apply stepV3_wp_call_emit_edge_bspline hBS hValid hEi hKind4 hmSc
                                  hmF
                                intro p1 m1 h1
                                apply hJ4 p1 m1; apply hJ3 p1 m1; apply hJ2 p1 m1; apply hJ1 p1 m1
                                dsimp only [crvBytes]
                                rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hNe3,
                                  ite_eq_left hEq4]
                                exact h1
                            · ftactic =>
                                have hNe4 : ed.curveKind ≠ stepV3CurveBSpline :=
                                  stepV3_zext_ne_c (c := 4#64) hCk32 (by assumption)
                                have hKind5 : (sc.edges.getD eiBv.toNat default).curveKind =
                                    stepV3CurveRatBSpline := by
                                  rw [stepV3GetD_eq_getElem sc.edges eiBv.toNat hEi]
                                  exact stepV3_edge_kind_eq5 hEi hValid hNe1 hNe2 hNe3 hNe4
                                apply stepV3_wp_call_emit_edge_rat_bspline hRat hValid hEi hKind5
                                  hmSc hmF
                                intro p1 m1 h1
                                apply hJ4 p1 m1; apply hJ3 p1 m1; apply hJ2 p1 m1; apply hJ1 p1 m1
                                dsimp only [crvBytes]
                                rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hNe3,
                                  ite_eq_right hNe4]
                                exact h1

/-! ## 5. Function `28`: `brep_stepv3_emit_edges_hes_loops_wp` -/

private theorem stepV3_bv64_oeId {nv nc np2 npc ne : Nat} {h : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hh : h.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + h).toNat =
      stepV3OeId nv nc np2 npc ne h.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hH := stepV3_bv64_heBase hnv hnc hnp2 hnpc hne
  unfold stepV3OeId
  rw [stepV3_bv64_add_toNat (by
    rw [hH]; unfold stepV3HeBase stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hH]

private theorem stepV3_bv64_edgeEcId_zext {nv nc np2 npc ge : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hge32 : ge < 2 ^ 32) (hgeMax : ge ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.zeroExtend 64 (BitVec.ofNat 32 ge) * (7 : BitVec 64) + (6 : BitVec 64)).toNat =
      stepV3EdgeEcId nv nc np2 npc ge := by
  have hZ := stepV3_bv32_zext64_toNat ge hge32
  have h := stepV3_bv64_edgeOff (ei := BitVec.zeroExtend 64 (BitVec.ofNat 32 ge))
    (off := (6 : BitVec 64)) (offN := 6) hnv hnc hnp2 hnpc (by omega) rfl (by decide)
  unfold stepV3EdgeEcId stepV3EdgeSubId; simpa [hZ] using h

private theorem stepV3_bv64_elId {nv nc np2 npc ne nh : Nat} {l : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hl : l.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      l * (2 : BitVec 64)).toNat = stepV3ElId nv nc np2 npc ne nh l.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hL := stepV3_bv64_loopBase hnv hnc hnp2 hnpc hne hnh
  have h2 : (l * (2 : BitVec 64)).toNat = l.toNat * 2 :=
    stepV3_bv64_mul_const_toNat (c := 2) (by omega) (by decide)
  unfold stepV3ElId
  rw [stepV3_bv64_add_toNat (by
      rw [hL, h2]
      unfold stepV3LoopBase stepV3HeBase stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase
      omega),
    hL, h2]; omega

private theorem stepV3_bv64_fbId {nv nc np2 npc ne nh : Nat} {l : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hl : l.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      l * (2 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepV3FbId nv nc np2 npc ne nh l.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hE := stepV3_bv64_elId hnv hnc hnp2 hnpc hne hnh hl
  unfold stepV3FbId
  rw [stepV3_bv64_add_toNat (by
      rw [hE, show (1 : BitVec 64).toNat = 1 from rfl]
      unfold stepV3ElId stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase
      omega),
    hE, show (1 : BitVec 64).toNat = 1 from rfl]
  unfold stepV3ElId; rfl

private theorem stepV3_he_oe_fit {nv nc np2 npc ne nh hs hc k : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hRng : hs + hc ≤ nh) (hk : k < hc) :
    stepV3HeBase nv nc np2 npc ne + hs + k < 2 ^ 64 := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  unfold stepV3HeBase stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega

private theorem stepV3_wp_loop_fb_tail {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {hNe hEq : Ty.bool = i64.mask} {buf cap pos elId l : BitVec 64} {io : Nat}
    {J : Cont [i64, i64]} {em : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hIo32 : io < 2 ^ 32)
    (hm : (StepV3BufState buf cap.toNat pos em ⋆ R) m)
    (hOvf : ∀ m', (StepV3BufState buf cap.toNat stepV3Ovf
      (em ++ stepV3AsciiBytes (if io ≠ 0 then "=FACE_OUTER_BOUND(''," else "=FACE_BOUND('',") ++
        stepV3RefBytes elId.toNat ++ stepV3AsciiBytes ",.T.);\n") ⋆ R) m' →
      Q (18446744073709551615, ()) m')
    (hOk : ∀ p' m', (StepV3BufState buf cap.toNat p'
      (em ++ stepV3AsciiBytes (if io ≠ 0 then "=FACE_OUTER_BOUND(''," else "=FACE_BOUND('',") ++
        stepV3RefBytes elId.toNat ++ stepV3AsciiBytes ",.T.);\n") ⋆ R) m' →
      J (p', l + 1, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun p6 =>
          .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
            (Arg.var buf, Arg.var cap, Arg.var p6.1, Arg.var elId, ()) fun p7 =>
          .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
            (Arg.var buf, Arg.var cap, Arg.var p7.1, Arg.imm 0x000A3B292E542E2C, Arg.imm 7, ())
            fun p8 =>
          .let_ (Op.mk (sig := [i64, i64]) (.cmp .eq i64 .bool hEq)
            (Arg.var p8.1, Arg.imm 18446744073709551615, ())) fun co =>
          .jnz (Arg.var co.1) (.ret (Arg.imm 18446744073709551615, ()))
            (.let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var l, Arg.imm 1, ())) fun l1 =>
              .jump J (Arg.var p8.1, Arg.var l1.1, ()))) Blocks.nil)
        fun Jk =>
        .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool hNe)
          (Arg.var (BitVec.zeroExtend 64 (BitVec.ofNat 32 io)), Arg.imm 0, ())) fun cn =>
        .jnz (Arg.var cn.1)
          (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
            (Arg.var buf, Arg.var cap, Arg.var pos, Arg.imm 0x554F5F454341463D,
              Arg.imm 0x4E554F425F524554, ()) fun pa =>
           .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
            (Arg.var buf, Arg.var cap, Arg.var pa.1, Arg.imm 0x0000002C27272844, Arg.imm 5, ())
            fun pb => .jump Jk.1 (Arg.var pb.1, ()))
          (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
            (Arg.var buf, Arg.var cap, Arg.var pos, Arg.imm 0x4F425F454341463D, Arg.imm 8, ())
            fun pa =>
           .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
            (Arg.var buf, Arg.var cap, Arg.var pa.1, Arg.imm 0x002C272728444E55, Arg.imm 7, ())
            fun pb => .jump Jk.1 (Arg.var pb.1, ()))) m := by
  let kw := if io ≠ 0 then "=FACE_OUTER_BOUND(''," else "=FACE_BOUND('',"
  refine wp_join_state1 (fun x : BitVec 64 => x) (fun p6 m6 =>
    (StepV3BufState buf cap.toNat p6 (em ++ stepV3AsciiBytes kw) ⋆ R) m6) ?_ ?_
  · intro _ p6 m6 h6
    apply stepV3_wp_call_put_ref hRef h6; intro p7 m7 h7
    apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
    have h8' : (StepV3BufState buf cap.toNat p8
        (em ++ stepV3AsciiBytes kw ++ stepV3RefBytes elId.toNat ++
          stepV3AsciiBytes ",.T.);\n") ⋆ R) m8 := by
      dsimp only [Arg.val] at h8
      simpa only [List.append_assoc, stepV3_c_t_end] using h8
    clear h6 h7 h8
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hO : p8 = stepV3Ovf := by assumption
          subst hO; exact h8'
      · ftactic => exact h8'
  · intro _ hJkw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hNe0 : io ≠ 0 := stepV3_zext_ne_c (c := 0#64) hIo32 (by assumption)
          apply stepV3_wp_call_put_str16 hStr16 hm; intro pa ma ha
          apply stepV3_wp_call_put_chunk hChunk ha; intro pb mb hb
          apply hJkw pb mb; dsimp only [Arg.val] at hb
          dsimp only [kw]; rw [ite_eq_left hNe0]
          simpa only [List.append_assoc, stepV3_c_fob_end] using hb
      · ftactic =>
          have hEq0 : io = 0 := (stepV3_zext_eq_iff hIo32 (c := 0#64)).mp (by assumption)
          apply stepV3_wp_call_put_chunk hChunk hm; intro pa ma ha
          apply stepV3_wp_call_put_chunk hChunk ha; intro pb mb hb
          apply hJkw pb mb; dsimp only [Arg.val] at hb
          dsimp only [kw]; rw [ite_eq_right (fun h => h hEq0)]
          simpa only [List.append_assoc, stepV3_c_fb_end] using hb

/-- 28. `brep_stepv3_emit_edges_hes_loops_wp` (Tiers 5..7). -/
public theorem brep_stepv3_emit_edges_hes_loops_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hBool : Γ.Has "brep_stepv3_put_bool" brepStepV3PutBoolSpec)
    (hEdgeOne : Γ.Has "brep_stepv3_emit_edge_one" brepStepV3EmitEdgeOneSpec) :
    ∀ xs m Q X, brepStepV3EmitEdgesHesLoopsSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_edges_hes_loops.body xs m Q X := by
  dsimp [brep_stepv3_emit_edges_hes_loops]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  have hCnts := hValid.1.1.1
  have hNvMax := hCnts.2.2.1; have hNcMax := hCnts.2.2.2.1; have hNp2Max := hCnts.2.2.2.2.2.1
  have hNpcMax := hCnts.2.2.2.2.2.2.1; have hNeMax := hCnts.2.2.2.2.2.2.2.2.1
  have hNhMax := hCnts.2.2.2.2.2.2.2.2.2.2.1
  have hNlMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hne64 := stepV3_lt64_of_le_max hNeMax
  have hnh64 := stepV3_lt64_of_le_max hNhMax
  have hnl64 := stepV3_lt64_of_le_max hNlMax
  have hHeValid := hValid.2.2.2.2.2.2
  have hLpValid := hValid.2.2.2.1
  let fE : Nat → List UInt8 := fun e => stepV3EdgeOneBytes sc e
  let fH : Nat → List UInt8 := fun h =>
    let he := sc.hes.getD h default
    stepV3RefBytes (stepV3OeId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length sc.edges.length h) ++
    stepV3AsciiBytes "=ORIENTED_EDGE('',*,*," ++
    stepV3RefBytes (stepV3EdgeEcId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length he.geomEdgeId) ++
    stepV3AsciiBytes "," ++ stepV3BoolBytes he.sense ++ stepV3AsciiBytes ");\n"
  let fL : Nat → List UInt8 := fun l =>
    let lp := sc.loops.getD l default
    let elId := stepV3ElId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length sc.edges.length sc.hes.length l
    let fbId := stepV3FbId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
      sc.pcurves.length sc.edges.length sc.hes.length l
    let kw := if lp.isOuter ≠ 0 then "=FACE_OUTER_BOUND(''," else "=FACE_BOUND('',"
    stepV3RefBytes elId ++ stepV3AsciiBytes "=EDGE_LOOP('',(" ++
      stepV3IdSeqBytes (stepV3OeId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
        sc.pcurves.length sc.edges.length lp.heStart) 1 lp.heCnt ++
      stepV3AsciiBytes "));\n" ++
    stepV3RefBytes fbId ++ stepV3AsciiBytes kw ++
      stepV3RefBytes elId ++ stepV3AsciiBytes ",.T.);\n"
  obtain ⟨mSc0, hmSc0, hmF0⟩ := stepV3Scene_freeze hm
  have lne0 : loadVal m i64 (descPtr + 88#64) = some (BitVec.ofNat 64 sc.edges.length) := by
    rcases hmSc0.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, lne, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _⟩
    exact stepV3_load_from_frozen hmF0 lne
  clear hmSc0 hmF0 hCnts
  dsimp only [Func.wp, brep_stepv3_emit_edges_hes_loops_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lne0
    fsteps_nogrp
    ftactic =>
      clear lne0
      floop_inv
        (inv := fun (pos, e, ()) ml => e.toNat ≤ sc.edges.length ∧
          (StepV3BufState bufPtr capBv.toNat pos (emitted ++ stepV3RangeBytes e.toNat fE) ⋆
            StepV3SceneLiveAt descPtr sc ⋆ R) ml)
        (μ := fun (_, e, ()) => sc.edges.length - e.toNat)
      · fjump; refine ⟨Nat.zero_le _, ?_⟩
        have h0 : stepV3RangeBytes (0 : BitVec 64).toNat fE = [] := rfl
        rw [h0, List.append_nil]; exact hm
      · rename_i ml ihE heLe hmE
        sym =>
          fsteps_nogrp
          · ftactic =>
              have heLt := stepV3_bv_lt_ofNat (by assumption) hne64
              apply stepV3_wp_call_emit_edge_one hEdgeOne hValid heLt hmE; intro p1 m1 h1
              have h1' : (StepV3BufState bufPtr capBv.toNat p1
                  (emitted ++ stepV3RangeBytes (e.toNat + 1) fE) ⋆
                  StepV3SceneLiveAt descPtr sc ⋆ R) m1 := by
                rw [← stepV3_range_append_step]; exact h1
              clear hmE h1
              have he1 := stepV3_bv64_succ_lt hne64 heLt
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hOvf : p1 = stepV3Ovf := by assumption
                    subst hOvf
                    have hA := stepV3BufState_ovf_range
                      (by omega : e.toNat + 1 ≤ sc.edges.length) h1'
                    have hB := stepV3_buf_ovf_append_mid (xs := stepV3RangeBytes sc.hes.length fH ++
                      stepV3RangeBytes sc.loops.length fL) hA
                    dsimp only [fE, fH, fL] at hB
                    unfold stepV3EdgesHesLoopsBytes; dsimp only
                    rw [← show stepV3Ovf = (18446744073709551615 : BitVec 64) from rfl]
                    simpa only [List.append_assoc] using hB
                · ftactic =>
                    change sc.edges.length - (e + 1).toNat < sc.edges.length - e.toNat
                    rw [he1]; exact stepV3_meas_step heLt
                · ftactic =>
                    refine ⟨by rw [he1]; exact heLt, ?_⟩; rw [he1]; exact h1'
          · ftactic =>
              have heEnd := stepV3_bv_eq_of_not_lt heLe (by assumption) hne64
              rw [heEnd] at hmE; clear heLe heEnd ihE hValid hm
              obtain ⟨mSc, hmSc, hmF⟩ := stepV3Scene_freeze hmE
              rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, hP, lP, _, _, _,
                _, lnv, _, lnc, _, _, _, lnp2, _, lnpc, _, _, lhP, lnh, llP, lnl, _, _, _, _, _, _,
                _, _, _, _, _, _, _, hHaF, hLaF, _, _, _⟩
              rcases hmSc.2 with ⟨_, _, _, _, _, _, hP', lP', _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, lhP', hhNz, llP', hlNz, _, _, _, _, _, _⟩
              have hHP : hP' = hP := Option.some.inj (lhP'.symm.trans lhP); subst hP'
              have hLP : lP' = lP := Option.some.inj (llP'.symm.trans llP); subst lP'
              have hHa := hHaF hhNz; have hLa := hLaF hlNz
              clear hmE lhP' llP' hhNz hlNz hHaF hLaF
              let emE := emitted ++ stepV3RangeBytes sc.edges.length fE
              have hBaseH := stepV3_bv64_heBase hNvMax hNcMax hNp2Max hNpcMax hNeMax
              sym =>
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnv)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnc)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnp2)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnpc)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lhP)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnh)
                fsteps_nogrp
                ftactic =>
                  clear lnv lnc lnp2 lnpc lhP lnh
                  floop_inv
                    (inv := fun (pos, h, ()) ml2 => h.toNat ≤ sc.hes.length ∧
                      (StepV3BufState bufPtr capBv.toNat pos
                        (emE ++ stepV3RangeBytes h.toNat fH) ⋆ (Eq mSc ⋆ R)) ml2)
                    (μ := fun (_, h, ()) => sc.hes.length - h.toNat)
                  · fjump; refine ⟨Nat.zero_le _, ?_⟩
                    change (StepV3BufState bufPtr capBv.toNat _ (emE ++ []) ⋆ _) _
                    rw [List.append_nil]; exact hmF
                  · rename_i ml2 ihH hhLe hmH
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hhLt := stepV3_bv_lt_ofNat (by assumption) hnh64
                          have hHe := hHa.2 h.toNat hhLt; rw [← stepV3_bv64_mul_eq hP h 32] at hHe
                          rcases hHe with ⟨hGe32, hSn32, _, _, _, _, _, lGe, lSn, _, _, _, _, _⟩
                          have hGeLt : (sc.hes[h.toNat]'hhLt).geomEdgeId < sc.edges.length :=
                            (hHeValid h.toNat hhLt).1
                          have hOe := stepV3_bv64_oeId hNvMax hNcMax hNp2Max hNpcMax hNeMax
                            (stepV3_le_max_of_lt hhLt hNhMax)
                          have hEc := stepV3_bv64_edgeEcId_zext hNvMax hNcMax hNp2Max hNpcMax
                            hGe32 (stepV3_le_max_of_lt hGeLt hNeMax)
                          sym =>
                            ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmH lGe)
                            fsteps_nogrp
                            ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmH lSn)
                            fsteps_nogrp
                            ftactic =>
                              clear lGe lSn hGeLt
                              apply stepV3_wp_call_put_ref hRef hmH; intro p1 m1 h1
                              apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
                              apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply stepV3_wp_call_put_ref hRef h3; intro p4 m4 h4
                                  apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
                                  apply stepV3_wp_call_put_bool hBool h5; intro p6 m6 h6
                                  apply stepV3_wp_call_put_chunk hChunk h6; intro p7 m7 h7
                                  have h7' : (StepV3BufState bufPtr capBv.toNat p7
                                      (emE ++ stepV3RangeBytes (h.toNat + 1) fH) ⋆
                                      (Eq mSc ⋆ R)) m7 := by
                                    dsimp only [Arg.val] at h7
                                    rw [hOe, hEc, stepV3_bv32_zext64_toNat _ hSn32] at h7
                                    rw [← stepV3_range_append_step]
                                    have hOne : fH h.toNat =
                                        stepV3RefBytes (stepV3OeId sc.verts.length sc.ctrlPts.length
                                          sc.pcurvePts.length sc.pcurves.length sc.edges.length
                                          h.toNat) ++
                                        stepV3AsciiBytes "=ORIENTED_EDGE('',*,*," ++
                                        stepV3RefBytes (stepV3EdgeEcId sc.verts.length
                                          sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
                                          (sc.hes[h.toNat]'hhLt).geomEdgeId) ++
                                        stepV3AsciiBytes "," ++
                                        stepV3BoolBytes (sc.hes[h.toNat]'hhLt).sense ++
                                        stepV3AsciiBytes ");\n" := by
                                      dsimp only [fH]
                                      rw [stepV3GetD_eq_getElem sc.hes h.toNat hhLt]
                                    rw [hOne]
                                    simpa only [List.append_assoc, stepV3_c_oe_hdr,
                                      stepV3_chunk_comma, stepV3_c_end1] using h7
                                  clear hmH h1 h2 h3 h4 h5 h6 h7 hGe32 hSn32
                                  have hh1 := stepV3_bv64_succ_lt hnh64 hhLt
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hOvf : p7 = stepV3Ovf := by assumption
                                        subst hOvf; refine stepV3Scene_thaw hmSc ?_
                                        have hA := stepV3_ovf_range_fr hhLt h7'
                                        have hB := stepV3BufState_ovf_append
                                          (xs := stepV3RangeBytes sc.loops.length fL) hA
                                        dsimp only [emE, fE, fH, fL] at hB
                                        unfold stepV3EdgesHesLoopsBytes; dsimp only
                                        rw [← show stepV3Ovf =
                                          (18446744073709551615 : BitVec 64) from rfl]
                                        simpa only [List.append_assoc] using hB
                                    · ftactic =>
                                        change sc.hes.length - (h + 1).toNat <
                                          sc.hes.length - h.toNat
                                        rw [hh1]; exact stepV3_meas_step hhLt
                                    · ftactic =>
                                        refine ⟨by rw [hh1]; exact hhLt, ?_⟩; rw [hh1]; exact h7'
                      · ftactic =>
                          have hhEnd := stepV3_bv_eq_of_not_lt hhLe (by assumption) hnh64
                          rw [hhEnd] at hmH; clear hhLe hhEnd ihH hHa hHeValid hmF
                          let emEH := emE ++ stepV3RangeBytes sc.hes.length fH
                          sym =>
                            fsteps_nogrp
                            ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmH llP)
                            fsteps_nogrp
                            ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmH lnl)
                            fsteps_nogrp
                            ftactic =>
                              clear llP lnl
                              floop_inv
                                (inv := fun (pos, l, ()) ml3 => l.toNat ≤ sc.loops.length ∧
                                  (StepV3BufState bufPtr capBv.toNat pos
                                    (emEH ++ stepV3RangeBytes l.toNat fL) ⋆ (Eq mSc ⋆ R)) ml3)
                                (μ := fun (_, l, ()) => sc.loops.length - l.toNat)
                              · fjump; refine ⟨Nat.zero_le _, ?_⟩
                                change (StepV3BufState bufPtr capBv.toNat _ (emEH ++ []) ⋆ _) _
                                rw [List.append_nil]; exact hmH
                              · rename_i ml3 ihL hlLe hmL
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hlLt := stepV3_bv_lt_ofNat (by assumption) hnl64
                                      have hLp := hLa.2 l.toNat hlLt
                                      rw [← stepV3_bv64_mul_eq lP l 16] at hLp
                                      rcases hLp with ⟨hHs32, hHc32, hIo32, _, lHs, lHc, lIo, _⟩
                                      have hHRng : (sc.loops[l.toNat]'hlLt).heStart +
                                          (sc.loops[l.toNat]'hlLt).heCnt ≤ sc.hes.length :=
                                        (hLpValid l.toNat hlLt).2.2.1
                                      let lp := sc.loops[l.toNat]'hlLt
                                      have hlMax := stepV3_le_max_of_lt hlLt hNlMax
                                      have hElId := stepV3_bv64_elId hNvMax hNcMax hNp2Max hNpcMax
                                        hNeMax hNhMax hlMax
                                      have hFbId := stepV3_bv64_fbId hNvMax hNcMax hNp2Max hNpcMax
                                        hNeMax hNhMax hlMax
                                      sym =>
                                        ftactic =>
                                          apply stepV3_wp_load32 (stepV3_load_from_frozen hmL lHs)
                                        fsteps_nogrp
                                        ftactic =>
                                          apply stepV3_wp_load32 (stepV3_load_from_frozen hmL lHc)
                                        fsteps_nogrp
                                        ftactic =>
                                          apply stepV3_wp_load32 (stepV3_load_from_frozen hmL lIo)
                                        fsteps_nogrp
                                        ftactic =>
                                          clear lHs lHc lIo hlMax
                                          apply stepV3_wp_call_put_ref hRef hmL; intro p1 m1 h1
                                          apply stepV3_wp_call_put_chunk hChunk h1; intro p2 m2 h2
                                          apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                                          let emL0 := emEH ++ stepV3RangeBytes l.toNat fL ++
                                            stepV3RefBytes (stepV3ElId sc.verts.length
                                              sc.ctrlPts.length sc.pcurvePts.length
                                              sc.pcurves.length sc.edges.length sc.hes.length
                                              l.toNat) ++
                                            stepV3AsciiBytes "=EDGE_LOOP('',("
                                          have h3' : (StepV3BufState bufPtr capBv.toNat p3 emL0 ⋆
                                              (Eq mSc ⋆ R)) m3 := by
                                            dsimp only [Arg.val] at h3; rw [hElId] at h3
                                            simpa only [emL0, List.append_assoc, stepV3_c_el_hdr]
                                              using h3
                                          clear hmL h1 h2 h3
                                          let fHe : Nat → List UInt8 := fun k =>
                                            (if k = 0 then [] else stepV3AsciiBytes ",") ++
                                            stepV3RefBytes (stepV3HeBase sc.verts.length
                                              sc.ctrlPts.length sc.pcurvePts.length
                                              sc.pcurves.length sc.edges.length +
                                              lp.heStart + 1 * k)
                                          floop_inv
                                            (inv := fun (posK, k, ()) mK => k.toNat ≤ lp.heCnt ∧
                                              (StepV3BufState bufPtr capBv.toNat posK
                                                (emL0 ++ stepV3RangeBytes k.toNat fHe) ⋆
                                                (Eq mSc ⋆ R)) mK)
                                            (μ := fun (_, k, ()) => lp.heCnt - k.toNat)
                                          · fjump; refine ⟨Nat.zero_le _, ?_⟩
                                            change (StepV3BufState bufPtr capBv.toNat _
                                              (emL0 ++ []) ⋆ _) _
                                            rw [List.append_nil]; exact h3'
                                          · rename_i mK ihK hkLe hmK
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hkLt := stepV3_bv_lt_zext hHc32
                                                    (by assumption)
                                                  apply stepV3_wp_put_opt_comma hChunk hmK
                                                  intro posJ mJ hJ
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply stepV3_wp_call_put_ref hRef hJ
                                                      intro pR mR hR
                                                      have hId := stepV3_bs_idseq_add hBaseH
                                                        (stepV3_bv32_zext64_toNat _ hHs32)
                                                        (stepV3_he_oe_fit hNvMax hNcMax hNp2Max
                                                          hNpcMax hNeMax hNhMax hHRng hkLt)
                                                      have hR' : (StepV3BufState bufPtr capBv.toNat
                                                          pR (emL0 ++ stepV3RangeBytes (k.toNat + 1)
                                                            fHe) ⋆ (Eq mSc ⋆ R)) mR := by
                                                        dsimp only [Arg.val] at hR; rw [hId] at hR
                                                        rw [← stepV3_range_append_step]
                                                        dsimp only [fHe]
                                                        simpa only [List.append_assoc] using hR
                                                      clear hJ hR hmK
                                                      have hk1 := stepV3_bv64_succ_lt
                                                        (stepV3_lt64_of_lt32 hHc32) hkLt
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            change lp.heCnt - (k + 1).toNat <
                                                              lp.heCnt - k.toNat
                                                            rw [hk1]; exact stepV3_meas_step hkLt
                                                        · ftactic =>
                                                            refine ⟨by rw [hk1]; exact hkLt, ?_⟩
                                                            rw [hk1]; exact hR'
                                              · ftactic =>
                                                  have hkEnd := stepV3_bv_eq_zext hHc32 hkLe
                                                    (by assumption)
                                                  rw [hkEnd] at hmK
                                                  clear hkLe hkEnd ihK h3' hHs32 hHc32 hHRng
                                                  apply stepV3_wp_call_put_chunk hChunk hmK
                                                  intro p4 m4 h4
                                                  apply stepV3_wp_call_put_ref hRef h4
                                                  intro p5 m5 h5
                                                  let emL1 := emL0 ++
                                                    stepV3IdSeqBytes (stepV3OeId sc.verts.length
                                                      sc.ctrlPts.length sc.pcurvePts.length
                                                      sc.pcurves.length sc.edges.length lp.heStart)
                                                      1 lp.heCnt ++
                                                    stepV3AsciiBytes "));\n" ++
                                                    stepV3RefBytes (stepV3FbId sc.verts.length
                                                      sc.ctrlPts.length sc.pcurvePts.length
                                                      sc.pcurves.length sc.edges.length
                                                      sc.hes.length l.toNat)
                                                  have h5' : (StepV3BufState bufPtr capBv.toNat p5
                                                      emL1 ⋆ (Eq mSc ⋆ R)) m5 := by
                                                    dsimp only [Arg.val] at h5; rw [hFbId] at h5
                                                    dsimp only [emL1, stepV3IdSeqBytes, stepV3OeId,
                                                      fHe] at h5 ⊢
                                                    simpa only [List.append_assoc, stepV3_c_end2]
                                                      using h5
                                                  clear hmK h4 h5
                                                  have hEqLp : emL1 ++
                                                      stepV3AsciiBytes (if lp.isOuter ≠ 0 then
                                                        "=FACE_OUTER_BOUND('',"
                                                      else "=FACE_BOUND('',") ++
                                                      stepV3RefBytes ((20 : BitVec 64) +
                                                        BitVec.ofNat 64 sc.verts.length * 2 +
                                                        BitVec.ofNat 64 sc.ctrlPts.length +
                                                        BitVec.ofNat 64 sc.pcurvePts.length +
                                                        BitVec.ofNat 64 sc.pcurves.length * 3 +
                                                        BitVec.ofNat 64 sc.edges.length * 7 +
                                                        BitVec.ofNat 64 sc.hes.length +
                                                        l * 2).toNat ++
                                                      stepV3AsciiBytes ",.T.);\n" =
                                                      emEH ++
                                                        stepV3RangeBytes (l.toNat + 1) fL := by
                                                    rw [hElId, ← stepV3_range_append_step]
                                                    dsimp only [emL1, emL0]
                                                    have hOne : fL l.toNat =
                                                        stepV3RefBytes (stepV3ElId sc.verts.length
                                                          sc.ctrlPts.length sc.pcurvePts.length
                                                          sc.pcurves.length sc.edges.length
                                                          sc.hes.length l.toNat) ++
                                                        stepV3AsciiBytes "=EDGE_LOOP('',(" ++
                                                        stepV3IdSeqBytes (stepV3OeId
                                                          sc.verts.length sc.ctrlPts.length
                                                          sc.pcurvePts.length sc.pcurves.length
                                                          sc.edges.length lp.heStart) 1 lp.heCnt ++
                                                        stepV3AsciiBytes "));\n" ++
                                                        stepV3RefBytes (stepV3FbId sc.verts.length
                                                          sc.ctrlPts.length sc.pcurvePts.length
                                                          sc.pcurves.length sc.edges.length
                                                          sc.hes.length l.toNat) ++
                                                        stepV3AsciiBytes (if lp.isOuter ≠ 0 then
                                                          "=FACE_OUTER_BOUND('',"
                                                        else "=FACE_BOUND('',") ++
                                                        stepV3RefBytes (stepV3ElId sc.verts.length
                                                          sc.ctrlPts.length sc.pcurvePts.length
                                                          sc.pcurves.length sc.edges.length
                                                          sc.hes.length l.toNat) ++
                                                        stepV3AsciiBytes ",.T.);\n" := by
                                                      dsimp only [fL, lp]
                                                      rw [stepV3GetD_eq_getElem sc.loops l.toNat
                                                        hlLt]
                                                    rw [hOne]; simp only [List.append_assoc]
                                                  apply stepV3_wp_loop_fb_tail hChunk hStr16 hRef
                                                    hIo32 h5'
                                                  · intro m8 h8; rw [hEqLp] at h8
                                                    apply hQ _ m8; refine stepV3Scene_thaw hmSc ?_
                                                    have hA := stepV3_ovf_range_fr hlLt h8
                                                    dsimp only [emEH, emE, fE, fH, fL] at hA
                                                    unfold stepV3EdgesHesLoopsBytes; dsimp only
                                                    rw [← show stepV3Ovf =
                                                      (18446744073709551615 : BitVec 64) from rfl]
                                                    simpa only [List.append_assoc] using hA
                                                  · intro p8 m8 h8; rw [hEqLp] at h8
                                                    have hl1 := stepV3_bv64_succ_lt hnl64 hlLt
                                                    apply ihL (p8, l + 1, ()) m8
                                                    · change sc.loops.length - (l + 1).toNat <
                                                        sc.loops.length - l.toNat
                                                      rw [hl1]; exact stepV3_meas_step hlLt
                                                    · refine ⟨by rw [hl1]; exact hlLt, ?_⟩
                                                      rw [hl1]; exact h8
                                  · ftactic =>
                                      have hlEnd := stepV3_bv_eq_of_not_lt hlLe (by assumption)
                                        hnl64
                                      rw [hlEnd] at hmL
                                      refine stepV3Scene_thaw hmSc ?_
                                      dsimp only [emEH, emE, fE, fH, fL] at hmL
                                      unfold stepV3EdgesHesLoopsBytes; dsimp only
                                      simpa only [List.append_assoc] using hmL

#assert_std3 brep_stepv3_emit_edge_bspline_wp
#assert_std3 brep_stepv3_emit_edge_rat_bspline_wp
#assert_std3 brep_stepv3_emit_edge_one_wp
#assert_std3 brep_stepv3_emit_edges_hes_loops_wp

end LeanQbe.T.Examples.BRep.Proofs

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ProfileProd
public import LeanQbe.T.Examples.BRep.Proofs.ProfileProdMath
public import LeanQbe.T.Examples.BRep.Proofs.ProfileProdCoreWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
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
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Extrude & Revolve-Verts WP Proofs (`BRep/Proofs/ProfileProdExtrudeWp.lean`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.ProfileProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
/-! ## 1. Raw Append, Framing, Pointer, & List Helpers -/
local macro "fstep_load " h:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym => fsteps_nogrp; ftactic => apply wp_load64_pp $h; ($k:tacticSeq)))
local macro "fstep_loads2 " h1:term:arg h2:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp; ftactic => apply wp_load64_pp $h1
    fsteps_nogrp; ftactic => apply wp_load64_pp $h2
    fsteps_nogrp; ftactic => ($k:tacticSeq)))
local macro "fstep_loads4 " h1:term:arg h2:term:arg h3:term:arg h4:term:arg
    " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp; ftactic => apply wp_load64_pp $h1
    fsteps_nogrp; ftactic => apply wp_load64_pp $h2
    fsteps_nogrp; ftactic => apply wp_load64_pp $h3
    fsteps_nogrp; ftactic => apply wp_load64_pp $h4
    fsteps_nogrp; ftactic => ($k:tacticSeq)))
local macro "fstep_loads5 " h1:term:arg h2:term:arg h3:term:arg h4:term:arg h5:term:arg
    " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp; ftactic => apply wp_load64_pp $h1
    fsteps_nogrp; ftactic => apply wp_load64_pp $h2
    fsteps_nogrp; ftactic => apply wp_load64_pp $h3
    fsteps_nogrp; ftactic => apply wp_load64_pp $h4
    fsteps_nogrp; ftactic => apply wp_load64_pp $h5
    fsteps_nogrp; ftactic => ($k:tacticSeq)))
private abbrev wl := @wp_load64_pp
private abbrev ws := @wp_store64_arg_pp
local macro "fstep_loads8 " a:term:arg b:term:arg c:term:arg d:term:arg e:term:arg f:term:arg
    g:term:arg h:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
   fsteps_nogrp; ftactic => apply wl $a
   fsteps_nogrp; ftactic => apply wl $b
   fsteps_nogrp; ftactic => apply wl $c
   fsteps_nogrp; ftactic => apply wl $d
   fsteps_nogrp; ftactic => apply wl $e
   fsteps_nogrp; ftactic => apply wl $f
   fsteps_nogrp; ftactic => apply wl $g
   fsteps_nogrp; ftactic => apply wl $h
   fsteps_nogrp; ftactic => ($k:tacticSeq)))
local macro "fstep_loads9 " a:term:arg b:term:arg c:term:arg d:term:arg e:term:arg f:term:arg
    g:term:arg h:term:arg i:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
   fsteps_nogrp; ftactic => apply wl $a
   fsteps_nogrp; ftactic => apply wl $b
   fsteps_nogrp; ftactic => apply wl $c
   fsteps_nogrp; ftactic => apply wl $d
   fsteps_nogrp; ftactic => apply wl $e
   fsteps_nogrp; ftactic => apply wl $f
   fsteps_nogrp; ftactic => apply wl $g
   fsteps_nogrp; ftactic => apply wl $h
   fsteps_nogrp; ftactic => apply wl $i
   fsteps_nogrp; ftactic => ($k:tacticSeq)))
local macro "fstep_store4 " a:term:arg b:term:arg c:term:arg d:term:arg
    " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
   fsteps_nogrp; ftactic => apply ws $a
   fsteps_nogrp; ftactic => apply ws $b
   fsteps_nogrp; ftactic => apply ws $c
   fsteps_nogrp; ftactic => apply ws $d; ($k:tacticSeq)))
local macro "fstep_store8 " a:term:arg b:term:arg c:term:arg d:term:arg e:term:arg f:term:arg
    g:term:arg h:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
   fsteps_nogrp; ftactic => apply ws $a
   fsteps_nogrp; ftactic => apply ws $b
   fsteps_nogrp; ftactic => apply ws $c
   fsteps_nogrp; ftactic => apply ws $d
   fsteps_nogrp; ftactic => apply ws $e
   fsteps_nogrp; ftactic => apply ws $f
   fsteps_nogrp; ftactic => apply ws $g
   fsteps_nogrp; ftactic => apply ws $h; ($k:tacticSeq)))
local macro "fstep_store8_l7 " a:term:arg b:term:arg c:term:arg d:term:arg e:term:arg f:term:arg
    g:term:arg l:term:arg h:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
   fsteps_nogrp; ftactic => apply ws $a
   fsteps_nogrp; ftactic => apply ws $b
   fsteps_nogrp; ftactic => apply ws $c
   fsteps_nogrp; ftactic => apply ws $d
   fsteps_nogrp; ftactic => apply ws $e
   fsteps_nogrp; ftactic => apply ws $f
   fsteps_nogrp; ftactic => apply ws $g
   fsteps_nogrp; ftactic => apply wl $l
   fsteps_nogrp; ftactic => apply ws $h; ($k:tacticSeq)))
private theorem bv64_ptr_succ32 (b : BitVec 64) (n : Nat) :
    b + BitVec.ofNat 64 (32 * (n + 1)) = b + BitVec.ofNat 64 (32 * n) + 32#64 := by
  rw [BitVec.add_assoc]; congr 1; wnf_omega
private theorem bv64_ptr_succ64 (b : BitVec 64) (n : Nat) :
    b + BitVec.ofNat 64 (64 * (n + 1)) = b + BitVec.ofNat 64 (64 * n) + 64#64 := by
  rw [BitVec.add_assoc]; congr 1; wnf_omega
public theorem vert3_append_raw {base p : BitVec 64} {xs : List ProfVert3Model} {rem : Nat}
    (hrem : 0 < rem) (hp : p = base + BitVec.ofNat 64 (32 * xs.length))
    (w0 w1 w2 w3 : BitVec 64) (v : ProfVert3Model)
    (hIn : profProdInI64Range v.x ∧ profProdInI64Range v.y ∧
      profProdInI64Range v.z ∧ profProdInI64Range v.w)
    (hw : [w0, w1, w2, w3] = [BitVec.ofInt 64 v.x, BitVec.ofInt 64 v.y,
      BitVec.ofInt 64 v.z, BitVec.ofInt 64 v.w])
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProfVert3ArrayAt base xs ⋆
      ProfVert3Slots (base + BitVec.ofNat 64 (32 * xs.length)) rem ⋆ R) m) :
    Store4Ok m p w0 w1 w2 w3 (ProfVert3ArrayAt base (xs ++ [v]) ⋆
      ProfVert3Slots (base + BitVec.ofNat 64 (32 * (xs.length + 1))) (rem - 1) ⋆ R) := by
  subst hp; obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  rw [hk] at hm; simp only [ProfVert3Slots] at hm
  obtain ⟨o0, o1, o2, o3, h4⟩ := vert3_store_raw w0 w1 w2 w3 v hIn hw (fperm% hm)
  refine ⟨o0, o1, o2, o3, ?_⟩
  rw [profVert3ArrayAt_append, show rem - 1 = k by omega, bv64_ptr_succ32]
  simp only [ProfVert3ArrayAt]; fperm h4
public theorem surf_append_raw {base p : BitVec 64} {xs : List ProfSurfModel} {rem : Nat}
    (hrem : 0 < rem) (hp : p = base + BitVec.ofNat 64 (64 * xs.length))
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (sf : ProfSurfModel)
    (hIn : sf.kind < 2 ^ 64 ∧ profProdInI64Range sf.p0 ∧ profProdInI64Range sf.p1 ∧
      profProdInI64Range sf.p2 ∧ profProdInI64Range sf.p3 ∧ profProdInI64Range sf.orient ∧
      sf.tag0 < 2 ^ 64 ∧ sf.tag1 < 2 ^ 64)
    (hw : [w0, w1, w2, w3, w4, w5, w6, w7] = [BitVec.ofNat 64 sf.kind, BitVec.ofInt 64 sf.p0,
      BitVec.ofInt 64 sf.p1, BitVec.ofInt 64 sf.p2, BitVec.ofInt 64 sf.p3,
      BitVec.ofInt 64 sf.orient, BitVec.ofNat 64 sf.tag0, BitVec.ofNat 64 sf.tag1])
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProfSurfArrayAt base xs ⋆
      ProfSurfSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    HeStore8Ok m p w0 w1 w2 w3 w4 w5 w6 w7 (ProfSurfArrayAt base (xs ++ [sf]) ⋆
      ProfSurfSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) := by
  subst hp; obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  rw [hk] at hm; simp only [ProfSurfSlots] at hm
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, _, h8⟩ :=
    surf_store_raw w0 w1 w2 w3 w4 w5 w6 w7 sf hIn hw (fperm% hm)
  refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, ?_⟩
  rw [profSurfArrayAt_append, show rem - 1 = k by omega, bv64_ptr_succ64]
  simp only [ProfSurfArrayAt]; fperm h8
public theorem face_append_raw {base p : BitVec 64} {xs : List ProfFaceModel} {rem : Nat}
    (hrem : 0 < rem) (hp : p = base + BitVec.ofNat 64 (32 * xs.length))
    (w0 w1 w2 w3 : BitVec 64) (f : ProfFaceModel)
    (hIn : f.surfId < 2 ^ 64 ∧ f.firstHe < 2 ^ 64 ∧ f.nLoops < 2 ^ 64 ∧ f.originTag < 2 ^ 64)
    (hw : [w0, w1, w2, w3] = [BitVec.ofNat 64 f.surfId, BitVec.ofNat 64 f.firstHe,
      BitVec.ofNat 64 f.nLoops, BitVec.ofNat 64 f.originTag])
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProfFaceArrayAt base xs ⋆
      ProfFaceSlots (base + BitVec.ofNat 64 (32 * xs.length)) rem ⋆ R) m) :
    Store4Ok m p w0 w1 w2 w3 (ProfFaceArrayAt base (xs ++ [f]) ⋆
      ProfFaceSlots (base + BitVec.ofNat 64 (32 * (xs.length + 1))) (rem - 1) ⋆ R) := by
  subst hp; obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  rw [hk] at hm; simp only [ProfFaceSlots] at hm
  obtain ⟨o0, o1, o2, o3, h4⟩ := face_store_raw w0 w1 w2 w3 f hIn hw (fperm% hm)
  refine ⟨o0, o1, o2, o3, ?_⟩
  rw [profFaceArrayAt_append, show rem - 1 = k by omega, bv64_ptr_succ32]
  simp only [ProfFaceArrayAt]; fperm h4
public theorem he_append_raw {base p : BitVec 64} {xs : List ProfHeModel} {rem : Nat}
    (hrem : 0 < rem) (hp : p = base + BitVec.ofNat 64 (64 * xs.length))
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (h : ProfHeModel)
    (hIn : h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
      h.prev < 2 ^ 64 ∧ h.face < 2 ^ 64 ∧ h.loop < 2 ^ 64 ∧ h.flags < 2 ^ 64)
    (hw : [w0, w1, w2, w3, w4, w5, w6, w7] = [BitVec.ofNat 64 h.v0, BitVec.ofNat 64 h.v1,
      BitVec.ofNat 64 h.twin, BitVec.ofNat 64 h.next, BitVec.ofNat 64 h.prev,
      BitVec.ofNat 64 h.face, BitVec.ofNat 64 h.loop, BitVec.ofNat 64 h.flags])
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProfHeArrayAt base xs ⋆
      ProfHeSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    HeStore8Ok m p w0 w1 w2 w3 w4 w5 w6 w7 (ProfHeArrayAt base (xs ++ [h]) ⋆
      ProfHeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) := by
  subst hp; obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  rw [hk] at hm; simp only [ProfHeSlots] at hm
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, h8⟩ :=
    he_store_raw w0 w1 w2 w3 w4 w5 w6 w7 h hIn hw (fperm% hm)
  refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, ?_⟩
  rw [profHeArrayAt_append, show rem - 1 = k by omega, bv64_ptr_succ64]
  simp only [ProfHeArrayAt]; fperm h8
@[expose] public def Hold (P : Mem 64 → Prop) : Mem 64 → Prop := P
@[expose] public def Sep7 (A B C D E F G : Mem 64 → Prop) : Mem 64 → Prop :=
  A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G
public theorem sep7_unpack {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (Sep7 A B C D E F G ⋆ R) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m := by
  unfold Sep7 at h; have hE : ((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) ⋆ R) = (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) :=
    by sep_perm!
  exact hE ▸ h
section
variable {A A' B B' C C' D D' E E' F F' G G' R : Mem 64 → Prop} {m : Mem 64}
local macro "mk_s7 " p:ident q:ident x:ident x':ident s':term:arg r:term:arg : command =>
  `(private theorem $p (h : (Sep7 A B C D E F G ⋆ R) m) : ($x ⋆ Hold ($r ⋆ R)) m := by
      unfold Sep7 Hold at *; fperm h
    private theorem $q (h : ($x' ⋆ Hold ($r ⋆ R)) m) : ($s' ⋆ R) m := by
      unfold Sep7 Hold at *; fperm h)
mk_s7 sep7_pull1 sep7_put1 A A' (Sep7 A' B C D E F G) (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G)
mk_s7 sep7_pull2 sep7_put2 B B' (Sep7 A B' C D E F G) (A ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G)
mk_s7 sep7_pull3 sep7_put3 C C' (Sep7 A B C' D E F G) (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G)
mk_s7 sep7_pull4 sep7_put4 D D' (Sep7 A B C D' E F G) (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ G)
mk_s7 sep7_pull5 sep7_put5 E E' (Sep7 A B C D E' F G) (A ⋆ B ⋆ C ⋆ D ⋆ F ⋆ G)
mk_s7 sep7_pull6 sep7_put6 F F' (Sep7 A B C D E F' G) (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G)
mk_s7 sep7_pull7 sep7_put7 G G' (Sep7 A B C D E F G') (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F)
end
/-! ## 2. `brep_prof_extrude_emit_quad_wp` (`4a`) & `brep_prof_extrude_emit_loop_wp` (`4`) -/
private theorem profExtrudeSideSurf_inRange {z0 : Int} {s : ProfSegModel}
    (hz0 : profCoordOk z0) (hs : ProfSegWf 0 s) (he64 : s.entityId < 2 ^ 64) :
    let sf := profExtrudeSideSurf z0 s
    sf.kind < 2 ^ 64 ∧ profProdInI64Range sf.p0 ∧ profProdInI64Range sf.p1 ∧
    profProdInI64Range sf.p2 ∧ profProdInI64Range sf.p3 ∧ profProdInI64Range sf.orient ∧
    sf.tag0 < 2 ^ 64 ∧ sf.tag1 < 2 ^ 64 := by
  rcases hs with ⟨_, hx0, hy0, hx1, hy1, hcx, hcy, _, _, _⟩
  have hsq := profSqDist2D_bounds hx0 hy0 hcx hcy
  have hsh := profShoelaceTerm_bounds hx0 hy0 hx1 hy1
  unfold profCoordOk profCoordBound at hz0 hx0 hy0 hx1 hy1 hcx hcy
  unfold profCoordBound at hsq hsh; dsimp only; unfold profExtrudeSideSurf profProdInI64Range
  by_cases hk : s.kind = 0
  · simp only [hk, ite_true, profSurfPlane, profTagWall]
    have hmul : (s.x1 - s.x0) * s.y0 - (s.y1 - s.y0) * s.x0 = s.x1 * s.y0 - s.x0 * s.y1 := by grind
    rw [hmul]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, he64⟩
  · simp only [hk, ite_false, profSurfCylinder, profTagWall]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega, he64⟩; split <;> omega
public theorem brep_prof_extrude_emit_quad_wp (Γ : Env) :
    ∀ xs m Q X, brepProfExtrudeEmitQuadSpec xs m Q X →
      Func.wp Γ brep_prof_extrude_emit_quad.body xs m Q X := by
  dsimp [brep_prof_extrude_emit_quad]
  rintro ⟨hesPtr, mBv, sBv, spBv, snBv, isArcBv, ⟨⟩⟩ m Q X
    ⟨R, hmMax, hsLt, hspLt, hsnLt, hArcLe, hm0, hQ⟩
  unfold profMaxSegs at hmMax
  let mN := mBv.toNat; let sN := sBv.toNat; let spN := spBv.toNat
  let snN := snBv.toNat; let arcN := isArcBv.toNat; let qb := 2 * mN + 4 * sN
  let base := hesPtr + BitVec.ofNat 64 (64 * qb)
  let qbBv := (2 : BitVec 64) * mBv + (4 : BitVec 64) * sBv
  have hmEq : mBv = BitVec.ofNat 64 mN := (bv64_ofNat_toNat_eq_pp mBv).symm
  have hsEq : sBv = BitVec.ofNat 64 sN := (bv64_ofNat_toNat_eq_pp sBv).symm
  have hspEq : spBv = BitVec.ofNat 64 spN := (bv64_ofNat_toNat_eq_pp spBv).symm
  have hsnEq : snBv = BitVec.ofNat 64 snN := (bv64_ofNat_toNat_eq_pp snBv).symm
  have haEq : isArcBv = BitVec.ofNat 64 arcN := (bv64_ofNat_toNat_eq_pp isArcBv).symm
  have hQbBv : qbBv = BitVec.ofNat 64 qb := by
    dsimp only [qbBv]; rw [hmEq, hsEq]; change BitVec.ofNat 64 2 * _ + BitVec.ofNat 64 4 * _ = _
    rw [bv64_mul_eq_ofNat_pp, bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp]
  have hSfBv : (2 : BitVec 64) + sBv = BitVec.ofNat 64 (2 + sN) := by
    rw [hsEq]; change BitVec.ofNat 64 2 + _ = _; rw [bv64_add_eq_ofNat_pp]
  have hT0Bv : mBv + sBv = BitVec.ofNat 64 (mN + sN) := by rw [hmEq, hsEq, bv64_add_eq_ofNat_pp]
  have hT1Bv : mBv + snBv = BitVec.ofNat 64 (mN + snN) := by rw [hmEq, hsnEq, bv64_add_eq_ofNat_pp]
  have hQk : ∀ k, qbBv + BitVec.ofNat 64 k = BitVec.ofNat 64 (qb + k) :=
    fun k => by rw [hQbBv, bv64_add_eq_ofNat_pp]
  have hQ1Bv : qbBv + (1 : BitVec 64) = BitVec.ofNat 64 (qb + 1) := hQk 1
  have hQ2Bv : qbBv + (2 : BitVec 64) = BitVec.ofNat 64 (qb + 2) := hQk 2
  have hQ3Bv : qbBv + (3 : BitVec 64) = BitVec.ofNat 64 (qb + 3) := hQk 3
  have hTw1Bv : (2 : BitVec 64) * mBv + (4 : BitVec 64) * snBv + (3 : BitVec 64) =
      BitVec.ofNat 64 (2 * mN + 4 * snN + 3) := by
    rw [hmEq, hsnEq]
    change BitVec.ofNat 64 2 * _ + BitVec.ofNat 64 4 * _ + BitVec.ofNat 64 3 = _
    rw [bv64_mul_eq_ofNat_pp, bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp, bv64_add_eq_ofNat_pp]
  have hTw3Bv : (2 : BitVec 64) * mBv + (4 : BitVec 64) * spBv + (1 : BitVec 64) =
      BitVec.ofNat 64 (2 * mN + 4 * spN + 1) := by
    rw [hmEq, hspEq]
    change BitVec.ofNat 64 2 * _ + BitVec.ofNat 64 4 * _ + BitVec.ofNat 64 1 = _
    rw [bv64_mul_eq_ofNat_pp, bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp, bv64_add_eq_ofNat_pp]
  let h0 : ProfHeModel := ⟨sN, snN, sN, qb + 1, qb + 3, 2 + sN, 0, arcN⟩
  let h1 : ProfHeModel := ⟨snN, mN + snN, 2 * mN + 4 * snN + 3, qb + 2, qb, 2 + sN, 0, 0⟩
  let h2 : ProfHeModel := ⟨mN + snN, mN + sN, mN + sN, qb + 3, qb + 1, 2 + sN, 0, arcN⟩
  let h3 : ProfHeModel := ⟨mN + sN, sN, 2 * mN + 4 * spN + 1, qb, qb + 2, 2 + sN, 0, 0⟩
  have hmA0 : (ProfHeArrayAt base [] ⋆ ProfHeSlots (base + BitVec.ofNat 64 (64 * 0)) 4 ⋆ R) m := by
    simp only [ProfHeArrayAt, Nat.mul_zero, BitVec.add_zero]; fperm hm0
  have hPtrK : ∀ k < 4, hesPtr + (qbBv + BitVec.ofNat 64 k) * (64 : BitVec 64) =
      base + BitVec.ofNat 64 (64 * k) := fun k hk => by
    rw [hQk k, bv64_idx64_pp _ _ (qb + k) (bv64_ofNat_toNat_pp (by dsimp [qb, mN, sN]; omega)),
      bv64_ptr_shift_pp]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hm1⟩ := he_append_raw
    (p := hesPtr + qbBv * (64 : BitVec 64)) (by omega)
    (by rw [hQbBv, bv64_idx64_pp _ _ qb
      (bv64_ofNat_toNat_pp (by dsimp [qb, mN, sN]; omega))]; simp [base])
    sBv snBv sBv (qbBv + (1 : BitVec 64)) (qbBv + (3 : BitVec 64)) ((2 : BitVec 64) + sBv) 0#64
    isArcBv h0 (by dsimp [h0, qb, mN, sN, snN, arcN]; omega)
    (by dsimp only [h0]; rw [hQ1Bv, hQ3Bv, hSfBv, hsEq, hsnEq, haEq]) hmA0
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hm2⟩ := he_append_raw
    (p := hesPtr + (qbBv + (1 : BitVec 64)) * (64 : BitVec 64)) (by omega) (hPtrK 1 (by omega))
    snBv (mBv + snBv) ((2 : BitVec 64) * mBv + (4 : BitVec 64) * snBv + (3 : BitVec 64))
    (qbBv + (2 : BitVec 64)) qbBv ((2 : BitVec 64) + sBv) 0#64 0#64
    h1 (by dsimp [h1, qb, mN, sN, snN]; omega)
    (by dsimp only [h1]; rw [hT1Bv, hTw1Bv, hQ2Bv, hQbBv, hSfBv, hsnEq]) hm1
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hm3⟩ := he_append_raw
    (p := hesPtr + (qbBv + (2 : BitVec 64)) * (64 : BitVec 64)) (by omega) (hPtrK 2 (by omega))
    (mBv + snBv) (mBv + sBv) (mBv + sBv) (qbBv + (3 : BitVec 64)) (qbBv + (1 : BitVec 64))
    ((2 : BitVec 64) + sBv) 0#64 isArcBv h2 (by dsimp [h2, qb, mN, sN, snN, arcN]; omega)
    (by dsimp only [h2]; rw [hQ3Bv, hQ1Bv, hSfBv, hT1Bv, hT0Bv, haEq]) hm2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, hm4⟩ := he_append_raw
    (p := hesPtr + (qbBv + (3 : BitVec 64)) * (64 : BitVec 64)) (by omega) (hPtrK 3 (by omega))
    (mBv + sBv) sBv ((2 : BitVec 64) * mBv + (4 : BitVec 64) * spBv + (1 : BitVec 64)) qbBv
    (qbBv + (2 : BitVec 64)) ((2 : BitVec 64) + sBv) 0#64 0#64 h3
    (by dsimp [h3, qb, mN, sN, spN]; omega)
    (by dsimp only [h3]; rw [hTw3Bv, hQ2Bv, hQbBv, hSfBv, hT0Bv, hsEq]) hm3
  unfold Func.wp brep_prof_extrude_emit_quad_body
  fstep_store8 a0 a1 a2 a3 a4 a5 a6 a7 =>
  fstep_store8 b0 b1 b2 b3 b4 b5 b6 b7 =>
  fstep_store8 c0 c1 c2 c3 c4 c5 c6 c7 =>
  fstep_store8 d0 d1 d2 d3 d4 d5 d6 d7 =>
  sym => fsteps_nogrp; ftactic =>
    rw [show 4 - 1 - 1 - 1 - 1 = 0 by omega] at hm4
    simp only [List.nil_append, List.cons_append, ProfHeSlots, sep_emp] at hm4
    unfold profExtrudeSideQuadHes; fperm hm4
private theorem extrude_emit_loop_he_in {mTot lpIdx st cnt j isArc : Nat}
    (hm : mTot ≤ 65536) (hst : st + cnt ≤ mTot) (hj : j < cnt)
    (hlp : lpIdx < 2 ^ 64) (ha : isArc ≤ 1) :
    let sp := profLoopPrevIdx st cnt j; let sn := profLoopNextIdx st cnt j
    let hb := profExtrudeBotCapHe mTot lpIdx (st + j) sp sn isArc
    let ht := profExtrudeTopCapHe mTot lpIdx (st + j) sp sn isArc
    (hb.v0 < 2 ^ 64 ∧ hb.v1 < 2 ^ 64 ∧ hb.twin < 2 ^ 64 ∧ hb.next < 2 ^ 64 ∧
     hb.prev < 2 ^ 64 ∧ hb.face < 2 ^ 64 ∧ hb.loop < 2 ^ 64 ∧ hb.flags < 2 ^ 64) ∧
    (ht.v0 < 2 ^ 64 ∧ ht.v1 < 2 ^ 64 ∧ ht.twin < 2 ^ 64 ∧ ht.next < 2 ^ 64 ∧
     ht.prev < 2 ^ 64 ∧ ht.face < 2 ^ 64 ∧ ht.loop < 2 ^ 64 ∧ ht.flags < 2 ^ 64) := by
  dsimp only [profExtrudeBotCapHe, profExtrudeTopCapHe, profLoopPrevIdx, profLoopNextIdx]
  refine ⟨⟨by split <;> omega, by omega, by omega, by split <;> omega, by split <;> omega,
    by omega, hlp, by omega⟩, ⟨by omega, by split <;> omega, by omega, by split <;> omega,
    by split <;> omega, by omega, hlp, by omega⟩⟩
private theorem extrude_emit_loop_sh_len (f : Nat → List ProfHeModel)
    (hf : ∀ k, (f k).length = 4) : ∀ n, ((List.range n).flatMap f).length = 4 * n
  | 0 => by simp
  | k + 1 => by
      rw [list_range_succ_flatMap_pp, List.length_append, extrude_emit_loop_sh_len f hf k, hf]
      omega
private theorem extrude_emit_loop_step_sh {shBase : BitVec 64} {cnt j : Nat}
    {f : Nat → List ProfHeModel} {g : List ProfHeModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : ((List.range j).flatMap f).length = 4 * j) (hEq : f j = g)
    (hm : (ProfHeArrayAt (shBase + BitVec.ofNat 64 (64 * (4 * j))) g ⋆
      (ProfHeArrayAt shBase ((List.range j).flatMap f) ⋆
        ProfHeSlots (shBase + BitVec.ofNat 64 (64 * (4 * j)) + BitVec.ofNat 64 (64 * 4))
          (4 * (cnt - j - 1)) ⋆ R)) m) :
    ((ProfHeArrayAt shBase ((List.range (j + 1)).flatMap f) ⋆
      ProfHeSlots (shBase + BitVec.ofNat 64 (64 * (4 * (j + 1))))
        (4 * (cnt - (j + 1)))) ⋆ R) m := by
  have hPtr : shBase + BitVec.ofNat 64 (64 * (4 * j)) + BitVec.ofNat 64 (64 * 4) =
      shBase + BitVec.ofNat 64 (64 * (4 * (j + 1))) := by
    rw [bv64_ptr_shift_pp, show 4 * j + 4 = 4 * (j + 1) by omega]
  rw [list_range_succ_flatMap_pp, profHeArrayAt_append, hLen, ← hPtr, hEq,
    show cnt - (j + 1) = cnt - j - 1 by omega]
  fperm hm
private theorem extrude_side_surf_plane_words {z0 : Int} {s : ProfSegModel} (hk0 : s.kind = 0) :
    let sf := profExtrudeSideSurf z0 s
    [1#64, BitVec.ofInt 64 s.y1 - BitVec.ofInt 64 s.y0,
      -(BitVec.ofInt 64 s.x1 - BitVec.ofInt 64 s.x0), 0#64,
      (BitVec.ofInt 64 s.x1 - BitVec.ofInt 64 s.x0) * BitVec.ofInt 64 s.y0 -
      (BitVec.ofInt 64 s.y1 - BitVec.ofInt 64 s.y0) * BitVec.ofInt 64 s.x0,
      1#64, 2#64, BitVec.ofNat 64 s.entityId] =
    [BitVec.ofNat 64 sf.kind, BitVec.ofInt 64 sf.p0, BitVec.ofInt 64 sf.p1,
      BitVec.ofInt 64 sf.p2, BitVec.ofInt 64 sf.p3, BitVec.ofInt 64 sf.orient,
      BitVec.ofNat 64 sf.tag0, BitVec.ofNat 64 sf.tag1] := by
  simp only [profExtrudeSideSurf, hk0, ite_true]
  rw [bv64_ofInt_sub_pp, bv64_ofInt_sub_pp, bv64_neg_ofInt_pp,
      bv64_ofInt_mul_pp, bv64_ofInt_mul_pp, bv64_ofInt_sub_pp]; rfl
private theorem extrude_side_surf_cyl_words {z0 : Int} {s : ProfSegModel} (hkNe : s.kind ≠ 0) :
    let sf := profExtrudeSideSurf z0 s
    [2#64, BitVec.ofInt 64 s.cx, BitVec.ofInt 64 s.cy, BitVec.ofInt 64 z0,
      (BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) *
        (BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) +
      (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy) *
        (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy),
      BitVec.ofInt 64 (if s.kind = 1 then 1 else -1), 2#64, BitVec.ofNat 64 s.entityId] =
    [BitVec.ofNat 64 sf.kind, BitVec.ofInt 64 sf.p0, BitVec.ofInt 64 sf.p1,
      BitVec.ofInt 64 sf.p2, BitVec.ofInt 64 sf.p3, BitVec.ofInt 64 sf.orient,
      BitVec.ofNat 64 sf.tag0, BitVec.ofNat 64 sf.tag1] := by
  simp only [profExtrudeSideSurf, hkNe, ite_false]
  rw [bv64_ofInt_sub_pp, bv64_ofInt_sub_pp, bv64_ofInt_mul_pp,
      bv64_ofInt_mul_pp, bv64_ofInt_add_pp]; rfl
public theorem brep_prof_extrude_emit_loop_wp (Γ : Env)
    (hEmitQuad : Γ.Has "brep_prof_extrude_emit_quad" brepProfExtrudeEmitQuadSpec) :
    ∀ xs m Q X, brepProfExtrudeEmitLoopSpec xs m Q X →
      Func.wp Γ brep_prof_extrude_emit_loop.body xs m Q X := by
  dsimp [brep_prof_extrude_emit_loop]
  rintro ⟨segsPtr, lpPtr, extPtr, bufsPtr, mBv, loopIdxBv, ⟨⟩⟩ m Q X
    ⟨segs, lp, ext, vertsPtr, surfsPtr, facesPtr, hesPtr, vCap, sCap, fCap, hCap, R,
     hmEq, hLpWf, hExtWf, hm0, hRro, hQ⟩
  subst hmEq
  rcases hLpWf with ⟨_, hLenMax, _, hCnt2, hStLe, hCntLe, hSegsWf, _, _⟩
  rcases hExtWf with ⟨hz0b, hz1b, _⟩
  have hLen64 : segs.length < 2 ^ 64 := by unfold profMaxSegs at hLenMax; omega
  have hLenN := bv64_ofNat_toNat_pp hLen64
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have hz0R : profProdInI64Range ext.z0 := by
    unfold profProdInI64Range profCoordOk profCoordBound at *; omega
  have hz1R : profProdInI64Range ext.z1 := by
    unfold profProdInI64Range profCoordOk profCoordBound at *; omega
  have h1R : profProdInI64Range 1 := by unfold profProdInI64Range; omega
  let st := lp.segStart; let cnt := lp.segCount; let mTot := segs.length
  have hMaxM : mTot ≤ 65536 := hLenMax; have hCnt2' : 2 ≤ cnt := hCnt2
  have hStLe' : st ≤ mTot := hStLe; have hCntLe' : cnt ≤ mTot - st := hCntLe
  let bvBase := vertsPtr + BitVec.ofNat 64 (32 * st)
  let tvBase := vertsPtr + BitVec.ofNat 64 (32 * (mTot + st))
  let sfBase := surfsPtr + BitVec.ofNat 64 (64 * (2 + st))
  let faBase := facesPtr + BitVec.ofNat 64 (32 * (2 + st))
  let bhBase := hesPtr + BitVec.ofNat 64 (64 * st)
  let thBase := hesPtr + BitVec.ofNat 64 (64 * (mTot + st))
  let shBase := hesPtr + BitVec.ofNat 64 (64 * (2 * mTot + 4 * st))
  have hm0S : (Sep7 (ProfVert3Slots bvBase cnt) (ProfVert3Slots tvBase cnt)
      (ProfSurfSlots sfBase cnt) (ProfFaceSlots faBase cnt) (ProfHeSlots bhBase cnt)
      (ProfHeSlots thBase cnt) (ProfHeSlots shBase (4 * cnt)) ⋆ R) m := by unfold Sep7; fperm hm0
  obtain ⟨mW, mR, hu0, hdj0, hW0, hRm⟩ := sep_iff.mp hm0S
  have hmEq0 : (Sep7 (ProfVert3Slots bvBase cnt) (ProfVert3Slots tvBase cnt)
      (ProfSurfSlots sfBase cnt) (ProfFaceSlots faBase cnt) (ProfHeSlots bhBase cnt)
      (ProfHeSlots thBase cnt) (ProfHeSlots shBase (4 * cnt)) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mW, mR, hu0, hdj0, hW0, rfl⟩
  obtain ⟨hSegArrR, hLpRoR, hExtRoR, hBufsRoR⟩ := hRro mR hRm
  rcases hLpRoR with ⟨hst64, hcnt64, _, hlid64, lstR, lcntR, _, llidR⟩
  rcases hExtRoR with ⟨_, _, _, _, lz0R, lz1R, _, _⟩
  rcases hBufsRoR with ⟨_, _, _, _, lvpR, _, lspR, _, lfpR, _, lhpR, _⟩
  have hstN := bv64_ofNat_toNat_pp hst64; have hcntN := bv64_ofNat_toNat_pp hcnt64
  have lvp := loadVal_sep_right_pp hmEq0 lvpR; have lsp := loadVal_sep_right_pp hmEq0 lspR
  have lfp := loadVal_sep_right_pp hmEq0 lfpR; have lhp := loadVal_sep_right_pp hmEq0 lhpR
  have lz0 := loadVal_sep_right_pp hmEq0 lz0R; have lz1 := loadVal_sep_right_pp hmEq0 lz1R
  have lst := loadVal_sep_right_pp hmEq0 lstR; have lcnt := loadVal_sep_right_pp hmEq0 lcntR
  have llid := loadVal_sep_right_pp hmEq0 llidR
  let flagFn := fun k => if (segs.getD (st + k) default).kind = 0 then 0 else profHeFlagArc
  let botHeFn := fun k => profExtrudeBotCapHe mTot loopIdxBv.toNat (st + k)
    (profLoopPrevIdx st cnt k) (profLoopNextIdx st cnt k) (flagFn k)
  let topHeFn := fun k => profExtrudeTopCapHe mTot loopIdxBv.toNat (st + k)
    (profLoopPrevIdx st cnt k) (profLoopNextIdx st cnt k) (flagFn k)
  let sideHeFn := fun k => profExtrudeSideQuadHes mTot (st + k)
    (profLoopPrevIdx st cnt k) (profLoopNextIdx st cnt k) (flagFn k)
  let sl := fun j => (segs.drop st).take j
  let BvP := fun j => ProfVert3ArrayAt bvBase ((sl j).map (profExtrudeBotVert ext.z0)) ⋆
    ProfVert3Slots (bvBase + BitVec.ofNat 64 (32 * j)) (cnt - j)
  let TvP := fun j => ProfVert3ArrayAt tvBase ((sl j).map (profExtrudeTopVert ext.z1)) ⋆
    ProfVert3Slots (tvBase + BitVec.ofNat 64 (32 * j)) (cnt - j)
  let SfP := fun j => ProfSurfArrayAt sfBase ((sl j).map (profExtrudeSideSurf ext.z0)) ⋆
    ProfSurfSlots (sfBase + BitVec.ofNat 64 (64 * j)) (cnt - j)
  let FaP := fun j => ProfFaceArrayAt faBase ((List.range j).map fun k =>
      profExtrudeSideFace mTot lp.loopId (st + k)) ⋆
    ProfFaceSlots (faBase + BitVec.ofNat 64 (32 * j)) (cnt - j)
  let BhP := fun j => ProfHeArrayAt bhBase ((List.range j).map botHeFn) ⋆
    ProfHeSlots (bhBase + BitVec.ofNat 64 (64 * j)) (cnt - j)
  let ThP := fun j => ProfHeArrayAt thBase ((List.range j).map topHeFn) ⋆
    ProfHeSlots (thBase + BitVec.ofNat 64 (64 * j)) (cnt - j)
  let ShP := fun j => ProfHeArrayAt shBase ((List.range j).flatMap sideHeFn) ⋆
    ProfHeSlots (shBase + BitVec.ofNat 64 (64 * (4 * j))) (4 * (cnt - j))
  unfold Func.wp brep_prof_extrude_emit_loop_body
  fstep_loads9 lvp lsp lfp lhp lz0 lz1 lst lcnt llid =>
      floop_inv
        (inv := fun (jBv, ()) ml =>
          jBv.toNat ≤ cnt ∧
          (Sep7 (BvP jBv.toNat) (TvP jBv.toNat) (SfP jBv.toNat) (FaP jBv.toNat)
            (BhP jBv.toNat) (ThP jBv.toNat) (ShP jBv.toNat) ⋆ Eq mR) ml)
        (μ := fun (jBv, ()) => cnt - jBv.toNat)
      · fjump; refine ⟨by omega, ?_⟩; rw [h0N]
        dsimp only [BvP, TvP, SfP, FaP, BhP, ThP, ShP, sl]
        simp only [List.take_zero, List.map_nil, List.range_zero, List.flatMap_nil,
          ProfVert3ArrayAt, ProfSurfArrayAt, ProfFaceArrayAt, ProfHeArrayAt,
          Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sep]; exact hmEq0
      · rename_i ml ih hjLe hInvM
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hjLt : jBv.toNat < cnt := by omega
              have hj1N := bv64_add1_toNat_pp (x := jBv) (by omega)
              have hSAddN : (BitVec.ofNat 64 st + jBv).toNat = st + jBv.toNat := by
                rw [bv64_add_toNat_pp (by rw [hstN]; omega), hstN]
              have hSLt : st + jBv.toNat < mTot := by omega
              let curS := segs[st + jBv.toNat]'hSLt
              have hCurD : segs.getD (st + jBv.toNat) default = curS := list_getD_eq_pp segs _ hSLt
              have hCurWf : ProfSegWf 0 curS := by rw [← hCurD]; exact (hSegsWf jBv.toNat hjLt).1
              have hSlLen : ((segs.drop st).take jBv.toNat).length = jBv.toNat := by simp; omega
              have hShLen := extrude_emit_loop_sh_len sideHeFn (fun _ => rfl) jBv.toNat
              apply wp_join_group (ts := [i64])
                (P := fun (jpBv, ()) m1 => ml = m1 ∧
                  jpBv.toNat = (if jBv.toNat = 0 then cnt - 1 else jBv.toNat - 1))
              · rintro _Jp ⟨jpBv, ⟨⟩⟩ m1 ⟨rfl, hJpN⟩
                apply wp_join_group (ts := [i64])
                  (P := fun (jnBv, ()) m2 => ml = m2 ∧
                    jnBv.toNat = (if jBv.toNat + 1 = cnt then 0 else jBv.toNat + 1))
                · rintro _Jn ⟨jnBv, ⟨⟩⟩ m2 ⟨rfl, hJnN⟩
                  have hSegArrM := profSegRoArr_lift_eq hInvM hSegArrR
                  have hCurRo : ProfSegRoAt
                      (segsPtr + (BitVec.ofNat 64 st + jBv) * (64 : BitVec 64)) curS ml := by
                    simpa only [curS, hSAddN] using
                      segRoArr_at_bv_pp hSegArrM (BitVec.ofNat 64 st + jBv) (by omega)
                  rcases hCurRo with ⟨hk64, hx0r, hy0r, hx1r, hy1r, hcxr, hcyr, he64,
                    lk, lx0, ly0, lx1, ly1, lcx, lcy, le⟩
                  have hkN := bv64_ofNat_toNat_pp hk64
                  have hSpN : (BitVec.ofNat 64 st + jpBv).toNat =
                      profLoopPrevIdx st cnt jBv.toNat := by
                    unfold profLoopPrevIdx
                    rw [bv64_add_toNat_pp (by rw [hstN]; split at hJpN <;> omega), hstN, hJpN]
                  have hSnN : (BitVec.ofNat 64 st + jnBv).toNat =
                      profLoopNextIdx st cnt jBv.toNat := by
                    unfold profLoopNextIdx
                    rw [bv64_add_toNat_pp (by rw [hstN]; split at hJnN <;> omega), hstN, hJnN]
                  have hSpBv : BitVec.ofNat 64 st + jpBv =
                      BitVec.ofNat 64 (profLoopPrevIdx st cnt jBv.toNat) :=
                    BitVec.eq_of_toNat_eq (by
                      rw [hSpN, bv64_ofNat_toNat_pp (by unfold profLoopPrevIdx; split <;> omega)])
                  have hSnBv : BitVec.ofNat 64 st + jnBv =
                      BitVec.ofNat 64 (profLoopNextIdx st cnt jBv.toNat) :=
                    BitVec.eq_of_toNat_eq (by
                      rw [hSnN, bv64_ofNat_toNat_pp (by unfold profLoopNextIdx; split <;> omega)])
                  have hSBv : BitVec.ofNat 64 st + jBv = BitVec.ofNat 64 (st + jBv.toNat) :=
                    BitVec.eq_of_toNat_eq (by rw [hSAddN, bv64_ofNat_toNat_pp (by omega)])
                  have hTvAddN : (BitVec.ofNat 64 mTot + (BitVec.ofNat 64 st + jBv)).toNat =
                      mTot + (st + jBv.toNat) := by
                    rw [bv64_add_toNat_pp (by rw [hLenN, hSAddN]; omega), hLenN, hSAddN]
                  have hSfIdxN : ((2 : BitVec 64) + (BitVec.ofNat 64 st + jBv)).toNat =
                      2 + (st + jBv.toNat) := by
                    rw [bv64_add_toNat_pp (by rw [hSAddN]; change 2 + _ < _; omega), hSAddN]; rfl
                  fstep_loads8 lk lx0 ly0 lx1 ly1 lcx lcy le =>
                      have hBvP0 := sep7_pull1 hInvM
                      obtain ⟨bv0, bv1, bv2, bv3, hmBv1⟩ := vert3_append_raw (base := bvBase)
                        (p := vertsPtr + (BitVec.ofNat 64 st + jBv) * (32 : BitVec 64))
                        (xs := (sl jBv.toNat).map (profExtrudeBotVert ext.z0))
                        (rem := cnt - jBv.toNat) (by omega)
                        (by rw [List.length_map, hSlLen, bv64_idx32_pp _ _ _ hSAddN,
                                bv64_ptr_shift_pp])
                        (BitVec.ofInt 64 curS.x0) (BitVec.ofInt 64 curS.y0)
                        (BitVec.ofInt 64 ext.z0) 1#64 (profExtrudeBotVert ext.z0 curS)
                        ⟨hx0r, hy0r, hz0R, h1R⟩ rfl
                        (by dsimp only [BvP] at hBvP0; rw [List.length_map, hSlLen]; fperm hBvP0)
                      have hmBv := sep7_put1 (A' := BvP (jBv.toNat + 1)) (by
                        dsimp only [BvP, sl]; rw [list_take_succ_drop_pp segs st jBv.toNat hSLt,
                          List.map_append, List.map_cons, List.map_nil,
                          show cnt - (jBv.toNat + 1) = cnt - jBv.toNat - 1 by omega]
                        rw [List.length_map, hSlLen] at hmBv1; fperm hmBv1)
                      fstep_store4 bv0 bv1 bv2 bv3 =>
                      refine wp_let_mem hmBv fun m1 hmBv => ?_
                      have hTvP0 := sep7_pull2 hmBv
                      obtain ⟨tv0, tv1, tv2, tv3, hmTv1⟩ := vert3_append_raw (base := tvBase)
                        (p := vertsPtr +
                          (BitVec.ofNat 64 mTot + (BitVec.ofNat 64 st + jBv)) * (32 : BitVec 64))
                        (xs := (sl jBv.toNat).map (profExtrudeTopVert ext.z1))
                        (rem := cnt - jBv.toNat) (by omega)
                        (by rw [List.length_map, hSlLen, bv64_idx32_pp _ _ _ hTvAddN,
                                bv64_ptr_shift_pp, Nat.add_assoc])
                        (BitVec.ofInt 64 curS.x0) (BitVec.ofInt 64 curS.y0)
                        (BitVec.ofInt 64 ext.z1) 1#64 (profExtrudeTopVert ext.z1 curS)
                        ⟨hx0r, hy0r, hz1R, h1R⟩ rfl
                        (by dsimp only [TvP] at hTvP0; rw [List.length_map, hSlLen]; fperm hTvP0)
                      have hmTv := sep7_put2 (B' := TvP (jBv.toNat + 1)) (by
                        dsimp only [TvP, sl]; rw [list_take_succ_drop_pp segs st jBv.toNat hSLt,
                          List.map_append, List.map_cons, List.map_nil,
                          show cnt - (jBv.toNat + 1) = cnt - jBv.toNat - 1 by omega]
                        rw [List.length_map, hSlLen] at hmTv1; fperm hmTv1)
                      fstep_store4 tv0 tv1 tv2 tv3 =>
                      refine wp_let_mem hmTv fun m2 hmTv => ?_
                      have hSfR := profExtrudeSideSurf_inRange hz0b hCurWf he64
                      have hSfP0 := sep7_pull3 hmTv
                      let curArc := if curS.kind = 0 then 0 else profHeFlagArc
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_join_group (ts := [i64])
                        (P := fun (isArcBv, ()) m3 => isArcBv = BitVec.ofNat 64 curArc ∧
                          (Sep7 (BvP (jBv.toNat + 1)) (TvP (jBv.toNat + 1)) (SfP (jBv.toNat + 1))
                            (FaP jBv.toNat) (BhP jBv.toNat) (ThP jBv.toNat) (ShP jBv.toNat) ⋆
                            Eq mR) m3)
                      · rintro _Js ⟨isArcBv, ⟨⟩⟩ m3 ⟨rfl, hm3⟩
                        let curF := profExtrudeSideFace mTot lp.loopId (st + jBv.toNat)
                        have hPackLt : profPackOriginTag profTagWall lp.loopId (st + jBv.toNat) <
                            2 ^ 64 := by
                          unfold profPackOriginTag profTagWall
                          have := Nat.mod_lt lp.loopId (Nat.two_pow_pos 24)
                          have := Nat.mod_lt (st + jBv.toNat) (Nat.two_pow_pos 24); omega
                        have hSfIdxBv : (2 : BitVec 64) + (BitVec.ofNat 64 st + jBv) =
                            BitVec.ofNat 64 (2 + (st + jBv.toNat)) :=
                          BitVec.eq_of_toNat_eq (by rw [hSfIdxN, bv64_ofNat_toNat_pp (by omega)])
                        have hQBaseBv : (2 : BitVec 64) * BitVec.ofNat 64 mTot +
                            (4 : BitVec 64) * (BitVec.ofNat 64 st + jBv) =
                            BitVec.ofNat 64 (2 * mTot + 4 * (st + jBv.toNat)) := by
                          rw [hSBv]; change BitVec.ofNat 64 2 * _ + BitVec.ofNat 64 4 * _ = _
                          rw [bv64_mul_eq_ofNat_pp, bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp]
                        have hFaP0 := sep7_pull4 hm3
                        obtain ⟨fa0, fa1, fa2, fa3, hmFa1⟩ := face_append_raw (base := faBase)
                          (p := facesPtr +
                            ((2 : BitVec 64) + (BitVec.ofNat 64 st + jBv)) * (32 : BitVec 64))
                          (xs := (List.range jBv.toNat).map fun k =>
                            profExtrudeSideFace mTot lp.loopId (st + k))
                          (rem := cnt - jBv.toNat) (by omega)
                          (by rw [List.length_map, List.length_range, bv64_idx32_pp _ _ _ hSfIdxN,
                                  bv64_ptr_shift_pp, Nat.add_assoc])
                          ((2 : BitVec 64) + (BitVec.ofNat 64 st + jBv))
                          ((2 : BitVec 64) * BitVec.ofNat 64 mTot +
                            (4 : BitVec 64) * (BitVec.ofNat 64 st + jBv)) 1#64
                          (((2 : BitVec 64) <<< (48 : BitVec 64)) |||
                            ((BitVec.ofNat 64 lp.loopId &&& (16777215 : BitVec 64)) <<<
                              (24 : BitVec 64)) |||
                            ((BitVec.ofNat 64 st + jBv) &&& (16777215 : BitVec 64))) curF
                          ⟨by dsimp only [curF, profExtrudeSideFace, mTot, st]; omega,
                           by dsimp only [curF, profExtrudeSideFace, mTot, st]; omega,
                           by dsimp only [curF, profExtrudeSideFace, mTot, st]; omega, hPackLt⟩
                          (by dsimp only [curF, profExtrudeSideFace]; rw [hSfIdxBv, hQBaseBv, hSBv]
                              exact congrArg (fun t => [BitVec.ofNat 64 (2 + (st + jBv.toNat)),
                                BitVec.ofNat 64 (2 * mTot + 4 * (st + jBv.toNat)), 1#64, t])
                                (profPackOriginTag_bv64 2 lp.loopId (st + jBv.toNat)
                                  (by omega) hlid64 (by omega)))
                          (by dsimp only [FaP] at hFaP0
                              rw [List.length_map, List.length_range]; fperm hFaP0)
                        have hmFa := sep7_put4 (D' := FaP (jBv.toNat + 1)) (by
                          dsimp only [FaP, curF]; rw [list_range_succ_map_pp,
                            show cnt - (jBv.toNat + 1) = cnt - jBv.toNat - 1 by omega]
                          rw [List.length_map, List.length_range] at hmFa1; fperm hmFa1)
                        fstep_store4 fa0 fa1 fa2 fa3 =>
                        refine wp_let_mem hmFa fun m4 hmFa => ?_
                        have hLpIdxBv := bv64_ofNat_toNat_eq_pp loopIdxBv
                        have hHeIn := extrude_emit_loop_he_in (st := st) (lpIdx := loopIdxBv.toNat)
                          (isArc := curArc) hMaxM (by omega) hjLt loopIdxBv.isLt
                          (by unfold curArc profHeFlagArc; split <;> omega)
                        have hBhP0 := sep7_pull5 hmFa
                        obtain ⟨bh0, bh1, bh2, bh3, bh4, bh5, bh6, bh7, hmBh1⟩ :=
                          he_append_raw (base := bhBase)
                            (p := hesPtr + (BitVec.ofNat 64 st + jBv) * (64 : BitVec 64))
                            (xs := (List.range jBv.toNat).map botHeFn)
                            (rem := cnt - jBv.toNat) (by omega)
                            (by rw [List.length_map, List.length_range,
                                    bv64_idx64_pp _ _ _ hSAddN, bv64_ptr_shift_pp])
                            (BitVec.ofNat 64 st + jnBv) (BitVec.ofNat 64 st + jBv)
                            ((2 : BitVec 64) * BitVec.ofNat 64 mTot +
                              (4 : BitVec 64) * (BitVec.ofNat 64 st + jBv))
                            (BitVec.ofNat 64 st + jpBv) (BitVec.ofNat 64 st + jnBv)
                            0#64 loopIdxBv (BitVec.ofNat 64 curArc) (botHeFn jBv.toNat)
                            (by dsimp only [botHeFn, flagFn]; rw [hCurD]; exact hHeIn.1)
                            (by simp only [botHeFn, flagFn, profExtrudeBotCapHe, hCurD, curArc]
                                rw [hQBaseBv, hSnBv, hSBv, hSpBv, hLpIdxBv])
                            (by dsimp only [BhP] at hBhP0
                                rw [List.length_map, List.length_range]; fperm hBhP0)
                        have hmBh := sep7_put5 (E' := BhP (jBv.toNat + 1)) (by
                          dsimp only [BhP]; rw [list_range_succ_map_pp,
                            show cnt - (jBv.toNat + 1) = cnt - jBv.toNat - 1 by omega]
                          rw [List.length_map, List.length_range] at hmBh1; fperm hmBh1)
                        fstep_store8 bh0 bh1 bh2 bh3 bh4 bh5 bh6 bh7 =>
                        refine wp_let_mem hmBh fun m5 hmBh => ?_
                        have hQ2Bv : (2 : BitVec 64) * BitVec.ofNat 64 mTot +
                            (4 : BitVec 64) * (BitVec.ofNat 64 st + jBv) + (2 : BitVec 64) =
                            BitVec.ofNat 64 (2 * mTot + 4 * (st + jBv.toNat) + 2) := by
                          rw [hQBaseBv]; change _ + BitVec.ofNat 64 2 = _; rw [bv64_add_eq_ofNat_pp]
                        have hThP0 := sep7_pull6 hmBh
                        obtain ⟨th0, th1, th2, th3, th4, th5, th6, th7, hmTh1⟩ :=
                          he_append_raw (base := thBase)
                            (p := hesPtr +
                              (BitVec.ofNat 64 mTot + (BitVec.ofNat 64 st + jBv)) *
                                (64 : BitVec 64))
                            (xs := (List.range jBv.toNat).map topHeFn)
                            (rem := cnt - jBv.toNat) (by omega)
                            (by rw [List.length_map, List.length_range, bv64_idx64_pp _ _ _ hTvAddN,
                                    bv64_ptr_shift_pp, Nat.add_assoc])
                            (BitVec.ofNat 64 mTot + (BitVec.ofNat 64 st + jBv))
                            (BitVec.ofNat 64 mTot + (BitVec.ofNat 64 st + jnBv))
                            ((2 : BitVec 64) * BitVec.ofNat 64 mTot +
                              (4 : BitVec 64) * (BitVec.ofNat 64 st + jBv) + (2 : BitVec 64))
                            (BitVec.ofNat 64 mTot + (BitVec.ofNat 64 st + jnBv))
                            (BitVec.ofNat 64 mTot + (BitVec.ofNat 64 st + jpBv))
                            1#64 loopIdxBv (BitVec.ofNat 64 curArc) (topHeFn jBv.toNat)
                            (by dsimp only [topHeFn, flagFn]; rw [hCurD]; exact hHeIn.2)
                            (by simp only [topHeFn, flagFn, profExtrudeTopCapHe, hCurD, curArc]
                                rw [hQ2Bv, hSBv, hSnBv, hSpBv, bv64_add_eq_ofNat_pp,
                                    bv64_add_eq_ofNat_pp, bv64_add_eq_ofNat_pp, hLpIdxBv])
                            (by dsimp only [ThP] at hThP0
                                rw [List.length_map, List.length_range]; fperm hThP0)
                        have hmTh := sep7_put6 (F' := ThP (jBv.toNat + 1)) (by
                          dsimp only [ThP]; rw [list_range_succ_map_pp,
                            show cnt - (jBv.toNat + 1) = cnt - jBv.toNat - 1 by omega]
                          rw [List.length_map, List.length_range] at hmTh1; fperm hmTh1)
                        fstep_store8 th0 th1 th2 th3 th4 th5 th6 th7 =>
                        refine wp_let_mem hmTh fun m6 hmTh => ?_
                        have hShP0 := sep7_pull7 hmTh; dsimp only [ShP] at hShP0
                        rw [show 4 * (cnt - jBv.toNat) = 4 + 4 * (cnt - jBv.toNat - 1) by omega,
                          profHeSlots_split] at hShP0
                        have hQPtrEq : hesPtr + BitVec.ofNat 64
                            (64 * (2 * (BitVec.ofNat 64 mTot).toNat +
                              4 * (BitVec.ofNat 64 st + jBv).toNat)) =
                            shBase + BitVec.ofNat 64 (64 * (4 * jBv.toNat)) := by
                          rw [hLenN, hSAddN, bv64_ptr_shift_pp]; congr 2; omega
                        have hArcN : (BitVec.ofNat 64 curArc).toNat = curArc :=
                          bv64_ofNat_toNat_pp (by unfold curArc profHeFlagArc; split <;> omega)
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hEmitQuad
                        dsimp only [vals, Arg.val, lift2, brepProfExtrudeEmitQuadSpec]
                        refine ⟨_, by rw [hLenN]; exact hLenMax, by rw [hSAddN, hLenN]; omega,
                          by rw [hSpN, hLenN]; unfold profLoopPrevIdx; split <;> omega,
                          by rw [hSnN, hLenN]; unfold profLoopNextIdx; split <;> omega,
                          by rw [hArcN]; unfold curArc profHeFlagArc; split <;> omega,
                          by rw [hQPtrEq]; fperm hShP0, fun m4 hm4 => ?_⟩
                        sym =>
                          fsteps
                          · ftactic => omega
                          · ftactic =>
                              refine ⟨by omega, ?_⟩
                              rw [hQPtrEq, hLenN, hSAddN, hSpN, hSnN, hArcN] at hm4; rw [hj1N]
                              exact sep7_put7 (G' := ShP (jBv.toNat + 1))
                                (extrude_emit_loop_step_sh hShLen
                                  (by simp only [sideHeFn, flagFn, curArc, hCurD]; rfl)
                                  (fperm% hm4))
                      · intro Js hJs; sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hk0 : curS.kind = 0 := by
                                have h := congrArg BitVec.toNat
                                  (by assumption : BitVec.ofNat 64 curS.kind = 0#64)
                                rwa [hkN] at h
                              obtain ⟨sf0, sf1, sf2, sf3, sf4, sf5, sf6, sf7, hmSf1⟩ :=
                                surf_append_raw (base := sfBase)
                                  (p := surfsPtr +
                                    ((2 : BitVec 64) + (BitVec.ofNat 64 st + jBv)) *
                                      (64 : BitVec 64))
                                  (xs := (sl jBv.toNat).map (profExtrudeSideSurf ext.z0))
                                  (rem := cnt - jBv.toNat) (by omega)
                                  (by rw [List.length_map, hSlLen, bv64_idx64_pp _ _ _ hSfIdxN,
                                          bv64_ptr_shift_pp, Nat.add_assoc])
                                  1#64 (BitVec.ofInt 64 curS.y1 - BitVec.ofInt 64 curS.y0)
                                  (-(BitVec.ofInt 64 curS.x1 - BitVec.ofInt 64 curS.x0)) 0#64
                                  ((BitVec.ofInt 64 curS.x1 - BitVec.ofInt 64 curS.x0) *
                                    BitVec.ofInt 64 curS.y0 -
                                   (BitVec.ofInt 64 curS.y1 - BitVec.ofInt 64 curS.y0) *
                                    BitVec.ofInt 64 curS.x0)
                                  1#64 2#64 (BitVec.ofNat 64 curS.entityId)
                                  (profExtrudeSideSurf ext.z0 curS) hSfR
                                  (extrude_side_surf_plane_words hk0)
                                  (by dsimp only [SfP] at hSfP0
                                      rw [List.length_map, hSlLen]; fperm hSfP0)
                              have hmSf := sep7_put3 (C' := SfP (jBv.toNat + 1)) (by
                                dsimp only [SfP, sl]; rw [list_take_succ_drop_pp segs st jBv.toNat
                                  hSLt, List.map_append, List.map_cons, List.map_nil,
                                  show cnt - (jBv.toNat + 1) = cnt - jBv.toNat - 1 by omega]
                                rw [List.length_map, hSlLen] at hmSf1; fperm hmSf1)
                              fstep_store8 sf0 sf1 sf2 sf3 sf4 sf5 sf6 sf7 =>
                              sym => fsteps_nogrp; ftactic => exact ⟨by simp [curArc, hk0], hmSf⟩
                          · ftactic =>
                              have hkNe : curS.kind ≠ 0 := fun h =>
                                (by assumption : BitVec.ofNat 64 curS.kind ≠ 0#64) (by simp [h])
                              apply wp_join_group (ts := [i64])
                                (P := fun (oriBv, ()) m2 =>
                                  (SfP jBv.toNat ⋆ Hold (BvP (jBv.toNat + 1) ⋆ TvP (jBv.toNat + 1) ⋆
                                    FaP jBv.toNat ⋆ BhP jBv.toNat ⋆ ThP jBv.toNat ⋆ ShP jBv.toNat ⋆
                                    Eq mR)) m2 ∧
                                  oriBv = BitVec.ofInt 64 (if curS.kind = 1 then 1 else -1))
                              · rintro _Jo ⟨oriBv, ⟨⟩⟩ m2 ⟨hSfP2, rfl⟩
                                obtain ⟨sf0, sf1, sf2, sf3, sf4, sf5, sf6, sf7, hmSf1⟩ :=
                                  surf_append_raw (base := sfBase)
                                    (p := surfsPtr +
                                      ((2 : BitVec 64) + (BitVec.ofNat 64 st + jBv)) *
                                        (64 : BitVec 64))
                                    (xs := (sl jBv.toNat).map (profExtrudeSideSurf ext.z0))
                                    (rem := cnt - jBv.toNat) (by omega)
                                    (by rw [List.length_map, hSlLen, bv64_idx64_pp _ _ _ hSfIdxN,
                                            bv64_ptr_shift_pp, Nat.add_assoc])
                                    2#64 (BitVec.ofInt 64 curS.cx) (BitVec.ofInt 64 curS.cy)
                                    (BitVec.ofInt 64 ext.z0)
                                    ((BitVec.ofInt 64 curS.x0 - BitVec.ofInt 64 curS.cx) *
                                      (BitVec.ofInt 64 curS.x0 - BitVec.ofInt 64 curS.cx) +
                                     (BitVec.ofInt 64 curS.y0 - BitVec.ofInt 64 curS.cy) *
                                      (BitVec.ofInt 64 curS.y0 - BitVec.ofInt 64 curS.cy))
                                    (BitVec.ofInt 64 (if curS.kind = 1 then 1 else -1)) 2#64
                                    (BitVec.ofNat 64 curS.entityId)
                                    (profExtrudeSideSurf ext.z0 curS) hSfR
                                    (extrude_side_surf_cyl_words hkNe)
                                    (by dsimp only [SfP] at hSfP2
                                        rw [List.length_map, hSlLen]; fperm hSfP2)
                                have hmSf := sep7_put3 (C' := SfP (jBv.toNat + 1)) (by
                                  dsimp only [SfP, sl]; rw [list_take_succ_drop_pp segs st jBv.toNat
                                    hSLt, List.map_append, List.map_cons, List.map_nil,
                                    show cnt - (jBv.toNat + 1) = cnt - jBv.toNat - 1 by omega]
                                  rw [List.length_map, hSlLen] at hmSf1; fperm hmSf1)
                                fstep_store8 sf0 sf1 sf2 sf3 sf4 sf5 sf6 sf7 =>
                                sym => fsteps_nogrp; ftactic =>
                                  exact ⟨by dsimp only [curArc]; simp [hkNe]; rfl, hmSf⟩
                              · intro Jo hJo; clear hInvM hmBv hmTv hBvP0 hTvP0; sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hk1 : curS.kind = 1 := by
                                        have h := congrArg BitVec.toNat
                                          (by assumption : BitVec.ofNat 64 curS.kind = 1#64)
                                        rwa [hkN] at h
                                      exact ⟨hSfP0, by simp [hk1]⟩
                                  · ftactic =>
                                      have hkNe1 : curS.kind ≠ 1 := fun h =>
                                        (by assumption : BitVec.ofNat 64 curS.kind ≠ 1#64)
                                          (by simp [h])
                                      exact ⟨hSfP0, by simp [hkNe1]⟩
                · intro Jn hJn; clear hInvM; sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have heq : jBv.toNat + 1 = cnt := by
                          have h := congrArg BitVec.toNat (by assumption :
                            jBv + (1 : BitVec 64) = BitVec.ofNat 64 cnt)
                          rwa [hj1N, hcntN] at h
                        exact ⟨rfl, by simp [heq]⟩
                    · ftactic =>
                        have hne : jBv.toNat + 1 ≠ cnt := fun h =>
                          (by assumption : jBv + (1 : BitVec 64) ≠ BitVec.ofNat 64 cnt)
                            (BitVec.eq_of_toNat_eq (by rw [hj1N, hcntN, h]))
                        exact ⟨rfl, by
                          change (jBv + (1 : BitVec 64)).toNat = _; rw [hj1N]; simp [hne]⟩
              · intro Jp hJp; clear hInvM; sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hSub := BitVec.toNat_sub_of_le (x := jBv) (y := 1#64)
                        (BitVec.le_def.mpr (by change 1 ≤ _; omega))
                      exact ⟨rfl, by rw [ite_eq_right_iff.mpr (fun h => by omega)]; exact hSub⟩
                  · ftactic =>
                      have hSub := BitVec.toNat_sub_of_le (x := BitVec.ofNat 64 cnt) (y := 1#64)
                        (BitVec.le_def.mpr (by change 1 ≤ _; rw [hcntN]; omega))
                      rw [hcntN] at hSub
                      exact ⟨rfl, by rw [ite_eq_left_iff.mpr (fun h => by omega)]; exact hSub⟩
          · ftactic =>
              have hjEnd : jBv.toNat = cnt := by omega
              rw [hjEnd] at hInvM; dsimp only [BvP, TvP, SfP, FaP, BhP, ThP, ShP, sl] at hInvM
              simp only [Nat.sub_self, Nat.mul_zero, ProfVert3Slots, ProfSurfSlots, ProfFaceSlots,
                ProfHeSlots, sep_emp] at hInvM
              exact sep7_unpack (sep_eq_to_pred_pp hRm hInvM)
/-! ## 3. Shared Framing, Prefix, & BitVec Helpers for Producers (`5`, `9`–`13`) -/
@[expose] public def Sep2 (A B : Mem 64 → Prop) : Mem 64 → Prop := A ⋆ B
@[expose] public def Sep3 (A B C : Mem 64 → Prop) : Mem 64 → Prop := A ⋆ B ⋆ C
public theorem sep2_pull1 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (Sep2 A B ⋆ R) m) : (A ⋆ Hold (B ⋆ R)) m := by unfold Sep2 Hold at *; fperm h
public theorem sep2_put1 {A' B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A' ⋆ Hold (B ⋆ R)) m) : (Sep2 A' B ⋆ R) m := by unfold Sep2 Hold at *; fperm h
public theorem sep2_pull2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (Sep2 A B ⋆ R) m) : (B ⋆ Hold (A ⋆ R)) m := by unfold Sep2 Hold at *; fperm h
public theorem sep2_put2 {A B' R : Mem 64 → Prop} {m : Mem 64}
    (h : (B' ⋆ Hold (A ⋆ R)) m) : (Sep2 A B' ⋆ R) m := by unfold Sep2 Hold at *; fperm h
public theorem sep3_pull1 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (Sep3 A B C ⋆ R) m) : (A ⋆ Hold (B ⋆ C ⋆ R)) m := by unfold Sep3 Hold at *; fperm h
public theorem sep3_put1 {A' B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A' ⋆ Hold (B ⋆ C ⋆ R)) m) : (Sep3 A' B C ⋆ R) m := by unfold Sep3 Hold at *; fperm h
public theorem sep3_pull2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (Sep3 A B C ⋆ R) m) : (B ⋆ Hold (A ⋆ C ⋆ R)) m := by unfold Sep3 Hold at *; fperm h
public theorem sep3_put2 {A B' C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B' ⋆ Hold (A ⋆ C ⋆ R)) m) : (Sep3 A B' C ⋆ R) m := by unfold Sep3 Hold at *; fperm h
public theorem sep3_pull3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (Sep3 A B C ⋆ R) m) : (C ⋆ Hold (A ⋆ B ⋆ R)) m := by unfold Sep3 Hold at *; fperm h
public theorem sep3_put3 {A B C' R : Mem 64 → Prop} {m : Mem 64}
    (h : (C' ⋆ Hold (A ⋆ B ⋆ R)) m) : (Sep3 A B C' ⋆ R) m := by unfold Sep3 Hold at *; fperm h
public theorem sep7_split
    {A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 E1 E2 E3 F1 F2 F3 G1 G2 G3 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (Sep7 (A1 ⋆ A2 ⋆ A3) (B1 ⋆ B2 ⋆ B3) (C1 ⋆ C2 ⋆ C3) (D1 ⋆ D2 ⋆ D3)
      (E1 ⋆ E2 ⋆ E3) (F1 ⋆ F2 ⋆ F3) (G1 ⋆ G2 ⋆ G3) ⋆ R) m) :
    (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ G2 ⋆
      Hold ((A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ G1) ⋆
            (A3 ⋆ B3 ⋆ C3 ⋆ D3 ⋆ E3 ⋆ F3 ⋆ G3) ⋆ R)) m := by
  unfold Sep7 Hold at *; fperm h
public theorem sep7_join
    {A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 E1 E2 E3 F1 F2 F3 G1 G2 G3 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ G2 ⋆
      Hold ((A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ G1) ⋆
            (A3 ⋆ B3 ⋆ C3 ⋆ D3 ⋆ E3 ⋆ F3 ⋆ G3) ⋆ R)) m) :
    (Sep7 (A1 ⋆ A2 ⋆ A3) (B1 ⋆ B2 ⋆ B3) (C1 ⋆ C2 ⋆ C3) (D1 ⋆ D2 ⋆ D3)
      (E1 ⋆ E2 ⋆ E3) (F1 ⋆ F2 ⋆ F3) (G1 ⋆ G2 ⋆ G3) ⋆ R) m := by
  unfold Hold Sep7 at *; fperm h
private theorem profExtrudeLoop_lens_pp (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (mTot k : Nat) (hk : k ≤ loops.length) :
    let cur := ((loops.take k).map ProfLoopModel.segCount).sum
    ((loops.take k).flatMap (fun q => profExtrudeLoopSideFaces q mTot)).length = cur ∧
    ((List.range k).flatMap fun i =>
      profExtrudeLoopBotHes segs (loops.getD i default) mTot i).length = cur ∧
    ((List.range k).flatMap fun i =>
      profExtrudeLoopTopHes segs (loops.getD i default) mTot i).length = cur ∧
    ((loops.take k).flatMap (fun q => profExtrudeLoopSideHes segs q mTot)).length = 4 * cur := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < loops.length := by omega
    have hq : (profExtrudeLoopSideHes segs (loops[k]'hlt) mTot).length =
        4 * (loops[k]'hlt).segCount := by
      unfold profExtrudeLoopSideHes
      have hgen : ∀ n, ((List.range n).flatMap fun j =>
          profExtrudeSideQuadHes mTot ((loops[k]'hlt).segStart + j)
            (profLoopPrevIdx (loops[k]'hlt).segStart (loops[k]'hlt).segCount j)
            (profLoopNextIdx (loops[k]'hlt).segStart (loops[k]'hlt).segCount j)
            (if (segs.getD ((loops[k]'hlt).segStart + j) default).kind = 0 then 0
             else profHeFlagArc)).length = 4 * n := by
        intro n; induction n with
        | zero => simp
        | succ t iht =>
          rw [list_range_succ_flatMap_pp, List.length_append, iht]
          simp [profExtrudeSideQuadHes]; omega
      exact hgen _
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hTk : ((loops.take (k + 1)).map ProfLoopModel.segCount).sum =
        ((loops.take k).map ProfLoopModel.segCount).sum + (loops[k]'hlt).segCount := by
      rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hTk, List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, h1]
      simp [profExtrudeLoopSideFaces]
    · rw [hTk, list_range_succ_flatMap_pp, List.length_append, h2, list_getD_eq_pp loops k hlt]
      simp [profExtrudeLoopBotHes]
    · rw [hTk, list_range_succ_flatMap_pp, List.length_append, h3, list_getD_eq_pp loops k hlt]
      simp [profExtrudeLoopTopHes]
    · rw [hTk, List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, h4, hq]; omega
public theorem sep_pull_right_eq {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ D)) m) : ((A ⋆ B ⋆ C) ⋆ D) m := by fperm h
public theorem profPackOriginTag_cap_lt64 (k : Nat) (hk : k < 2 ^ 16) :
    profPackOriginTag k 0 0 < 2 ^ 64 := by
  unfold profPackOriginTag; simp only [Nat.zero_mod, Nat.zero_mul, Nat.add_zero]
  have : k * 2 ^ 48 < 2 ^ 16 * 2 ^ 48 := Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos 48)
  exact Nat.lt_of_lt_of_eq this (by rw [← Nat.pow_add])
private abbrev extrudeLoopInv7 (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
    (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (ext : ProfExtrudeParamsModel) (k : Nat) : Mem 64 → Prop :=
  let mTot := segs.length
  let cur := ((loops.take k).map ProfLoopModel.segCount).sum
  Sep7
    (ProfVert3ArrayAt vertsPtr ((segs.take cur).map (profExtrudeBotVert ext.z0)) ⋆
      ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * cur)) (mTot - cur))
    (ProfVert3ArrayAt (vertsPtr + BitVec.ofNat 64 (32 * mTot))
        ((segs.take cur).map (profExtrudeTopVert ext.z1)) ⋆
      ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * (mTot + cur))) (mTot - cur))
    (ProfSurfArrayAt (surfsPtr + BitVec.ofNat 64 (64 * 2))
        ((segs.take cur).map (profExtrudeSideSurf ext.z0)) ⋆
      ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * (2 + cur))) (mTot - cur))
    (ProfFaceArrayAt (facesPtr + BitVec.ofNat 64 (32 * 2))
        ((loops.take k).flatMap (profExtrudeLoopSideFaces · mTot)) ⋆
      ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (2 + cur))) (mTot - cur))
    (ProfHeArrayAt hesPtr ((List.range k).flatMap fun i =>
        profExtrudeLoopBotHes segs (loops.getD i default) mTot i) ⋆
      ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * cur)) (mTot - cur))
    (ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * mTot)) ((List.range k).flatMap fun i =>
        profExtrudeLoopTopHes segs (loops.getD i default) mTot i) ⋆
      ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (mTot + cur))) (mTot - cur))
    (ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * (2 * mTot)))
        ((loops.take k).flatMap (profExtrudeLoopSideHes segs · mTot)) ⋆
      ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (2 * mTot + 4 * cur))) (4 * (mTot - cur)))
private abbrev extrudePre7 (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
    (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (ext : ProfExtrudeParamsModel) (l st : Nat) : Mem 64 → Prop :=
  let mTot := segs.length
  ProfVert3ArrayAt vertsPtr ((segs.take st).map (profExtrudeBotVert ext.z0)) ⋆
  ProfVert3ArrayAt (vertsPtr + BitVec.ofNat 64 (32 * mTot))
    ((segs.take st).map (profExtrudeTopVert ext.z1)) ⋆
  ProfSurfArrayAt (surfsPtr + BitVec.ofNat 64 (64 * 2))
    ((segs.take st).map (profExtrudeSideSurf ext.z0)) ⋆
  ProfFaceArrayAt (facesPtr + BitVec.ofNat 64 (32 * 2))
    ((loops.take l).flatMap (profExtrudeLoopSideFaces · mTot)) ⋆
  ProfHeArrayAt hesPtr ((List.range l).flatMap fun i =>
    profExtrudeLoopBotHes segs (loops.getD i default) mTot i) ⋆
  ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * mTot)) ((List.range l).flatMap fun i =>
    profExtrudeLoopTopHes segs (loops.getD i default) mTot i) ⋆
  ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * (2 * mTot)))
    ((loops.take l).flatMap (profExtrudeLoopSideHes segs · mTot))
private abbrev extrudeRem7 (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
    (mTot pos : Nat) : Mem 64 → Prop :=
  ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * pos)) (mTot - pos) ⋆
  ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * (mTot + pos))) (mTot - pos) ⋆
  ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * (2 + pos))) (mTot - pos) ⋆
  ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (2 + pos))) (mTot - pos) ⋆
  ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * pos)) (mTot - pos) ⋆
  ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (mTot + pos))) (mTot - pos) ⋆
  ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (2 * mTot + 4 * pos))) (4 * (mTot - pos))
private theorem extrude_loop_split_pp {vertsPtr surfsPtr facesPtr hesPtr : BitVec 64}
    {segs : List ProfSegModel} {loops : List ProfLoopModel} {ext : ProfExtrudeParamsModel}
    {l st cnt : Nat} {Fixed : Mem 64 → Prop} {ml : Mem 64}
    (hCur : ((loops.take l).map ProfLoopModel.segCount).sum = st)
    (hBnd : st + cnt ≤ segs.length)
    (hInv : (extrudeLoopInv7 vertsPtr surfsPtr facesPtr hesPtr loops segs ext l ⋆ Fixed) ml) :
    let mTot := segs.length
    (ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * st)) cnt ⋆
     ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * (mTot + st))) cnt ⋆
     ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * (2 + st))) cnt ⋆
     ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (2 + st))) cnt ⋆
     ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * st)) cnt ⋆
     ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (mTot + st))) cnt ⋆
     ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (2 * mTot + 4 * st))) (4 * cnt) ⋆
     Hold (extrudePre7 vertsPtr surfsPtr facesPtr hesPtr loops segs ext l st ⋆
           extrudeRem7 vertsPtr surfsPtr facesPtr hesPtr mTot (st + cnt) ⋆ Fixed)) ml := by
  dsimp only [extrudeLoopInv7, extrudePre7, extrudeRem7] at hInv ⊢; let mTot := segs.length
  have hSub1 : segs.length - st = cnt + (segs.length - (st + cnt)) := by omega
  have hSub4 : 4 * (segs.length - st) = 4 * cnt + 4 * (segs.length - (st + cnt)) := by omega
  have hAdd4 : 2 * segs.length + 4 * st + 4 * cnt = 2 * segs.length + 4 * (st + cnt) := by omega
  rw [hCur] at hInv
  rw [hSub4, hSub1, profVert3Slots_split, profVert3Slots_split, profSurfSlots_split,
    profFaceSlots_split, profHeSlots_split, profHeSlots_split, profHeSlots_split] at hInv
  simp only [bv64_ptr_shift_pp, hAdd4, Nat.add_assoc, ← sep_assoc] at hInv
  exact sep7_split hInv
private theorem extrude_loop_join_pp {vertsPtr surfsPtr facesPtr hesPtr : BitVec 64}
    {segs : List ProfSegModel} {loops : List ProfLoopModel} {ext : ProfExtrudeParamsModel}
    {l st cnt : Nat} {Fixed : Mem 64 → Prop} {m2 : Mem 64}
    (hlLt : l < loops.length) (_hSt : (loops[l]'hlLt).segStart = st)
    (_hCnt : (loops[l]'hlLt).segCount = cnt)
    (hCur : ((loops.take l).map ProfLoopModel.segCount).sum = st)
    (hCurN : ((loops.take (l + 1)).map ProfLoopModel.segCount).sum = st + cnt)
    (hBnd : st + cnt ≤ segs.length)
    (hm2 :
      let mTot := segs.length
      (ProfVert3ArrayAt (vertsPtr + BitVec.ofNat 64 (32 * st))
          (((segs.drop st).take cnt).map (profExtrudeBotVert ext.z0)) ⋆
       ProfVert3ArrayAt (vertsPtr + BitVec.ofNat 64 (32 * (mTot + st)))
          (((segs.drop st).take cnt).map (profExtrudeTopVert ext.z1)) ⋆
       ProfSurfArrayAt (surfsPtr + BitVec.ofNat 64 (64 * (2 + st)))
          (((segs.drop st).take cnt).map (profExtrudeSideSurf ext.z0)) ⋆
       ProfFaceArrayAt (facesPtr + BitVec.ofNat 64 (32 * (2 + st)))
          (profExtrudeLoopSideFaces (loops[l]'hlLt) mTot) ⋆
       ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * st))
          (profExtrudeLoopBotHes segs (loops[l]'hlLt) mTot l) ⋆
       ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * (mTot + st)))
          (profExtrudeLoopTopHes segs (loops[l]'hlLt) mTot l) ⋆
       ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * (2 * mTot + 4 * st)))
          (profExtrudeLoopSideHes segs (loops[l]'hlLt) mTot) ⋆
       Hold (extrudePre7 vertsPtr surfsPtr facesPtr hesPtr loops segs ext l st ⋆
             extrudeRem7 vertsPtr surfsPtr facesPtr hesPtr mTot (st + cnt) ⋆ Fixed)) m2) :
    (extrudeLoopInv7 vertsPtr surfsPtr facesPtr hesPtr loops segs ext (l + 1) ⋆ Fixed) m2 := by
  dsimp only [extrudeLoopInv7, extrudePre7, extrudeRem7] at hm2 ⊢; let mTot := segs.length
  have hJ := sep7_join hm2
  have hLens := profExtrudeLoop_lens_pp loops segs mTot l (by omega)
  have hTakeLen : (segs.take st).length = st := by simp; omega
  have hLpD := list_getD_eq_pp loops l hlLt
  rw [hCurN, list_take_add_pp, List.map_append, List.map_append, List.map_append,
    List.take_succ_eq_append_getElem hlLt, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, list_range_succ_flatMap_pp, list_range_succ_flatMap_pp,
    profVert3ArrayAt_append, profVert3ArrayAt_append, profSurfArrayAt_append,
    profFaceArrayAt_append, profHeArrayAt_append, profHeArrayAt_append, profHeArrayAt_append,
    List.length_map, List.length_map, List.length_map, hTakeLen, hLens.1, hLens.2.1,
    hLens.2.2.1, hLens.2.2.2, hCur, hLpD, bv64_ptr_shift_pp, bv64_ptr_shift_pp,
    bv64_ptr_shift_pp, bv64_ptr_shift_pp, bv64_ptr_shift_pp]
  exact hJ
private theorem extrude_cap_split_pp {cntPtr vertsPtr surfsPtr facesPtr hesPtr : BitVec 64}
    {vCap sCap fCap hCap mTot : Nat} {cnt : ProfCountsModel} {mR mC : Mem 64}
    (hv : 2 * mTot ≤ vCap) (hs : 2 + mTot ≤ sCap) (hf : 2 + mTot ≤ fCap) (hh : 6 * mTot ≤ hCap)
    (hm : ((ProfCountsAt cntPtr cnt ⋆
      ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap) ⋆ Eq mR) mC) :
    (ProfSurfSlot surfsPtr ⋆ ProfSurfSlot (surfsPtr + 64#64) ⋆
     ProfFaceSlot facesPtr ⋆ ProfFaceSlot (facesPtr + 32#64) ⋆
     Hold (ProfCountsAt cntPtr cnt ⋆ ProfVert3Slots vertsPtr mTot ⋆
       ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * mTot)) mTot ⋆
       ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * (2 * mTot))) (vCap - 2 * mTot) ⋆
       ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * 2)) mTot ⋆
       ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * (2 + mTot))) (sCap - (2 + mTot)) ⋆
       ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * 2)) mTot ⋆
       ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (2 + mTot))) (fCap - (2 + mTot)) ⋆
       ProfHeSlots hesPtr mTot ⋆ ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * mTot)) mTot ⋆
       ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (2 * mTot))) (4 * mTot) ⋆
       ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (6 * mTot))) (hCap - 6 * mTot) ⋆
       Eq mR)) mC := by
  unfold ProfOutMem at hm
  rw [show vCap = (mTot + mTot) + (vCap - 2 * mTot) by omega, profVert3Slots_split,
    profVert3Slots_split, show mTot + mTot = 2 * mTot by omega,
    show sCap = (2 + mTot) + (sCap - (2 + mTot)) by omega, profSurfSlots_split,
    profSurfSlots_split, show fCap = (2 + mTot) + (fCap - (2 + mTot)) by omega,
    profFaceSlots_split, profFaceSlots_split,
    show hCap = ((mTot + mTot) + 4 * mTot) + (hCap - 6 * mTot) by omega,
    profHeSlots_split, profHeSlots_split, profHeSlots_split,
    show mTot + mTot = 2 * mTot by omega, show 2 * mTot + 4 * mTot = 6 * mTot by omega] at hm
  simp only [ProfSurfSlots, ProfFaceSlots, sep_emp, Hold] at hm ⊢
  exact Eq.mp (congrFun (by sep_perm!) mC) hm
/-! ## 4. `brep_prof_produce_extrude_wp` (`5`) -/
private theorem profExtrudeCapSurfs_inRange {ext : ProfExtrudeParamsModel}
    (hz0 : profProdInI64Range ext.z0) (hz1 : profCoordOk ext.z1)
    (hbt : ext.botTag < 2 ^ 64) (htt : ext.topTag < 2 ^ 64) :
    let s0 := profExtrudeBotCapSurf ext; let s1 := profExtrudeTopCapSurf ext
    (s0.kind < 2 ^ 64 ∧ profProdInI64Range s0.p0 ∧ profProdInI64Range s0.p1 ∧
     profProdInI64Range s0.p2 ∧ profProdInI64Range s0.p3 ∧ profProdInI64Range s0.orient ∧
     s0.tag0 < 2 ^ 64 ∧ s0.tag1 < 2 ^ 64) ∧
    (s1.kind < 2 ^ 64 ∧ profProdInI64Range s1.p0 ∧ profProdInI64Range s1.p1 ∧
     profProdInI64Range s1.p2 ∧ profProdInI64Range s1.p3 ∧ profProdInI64Range s1.orient ∧
     s1.tag0 < 2 ^ 64 ∧ s1.tag1 < 2 ^ 64) := by
  dsimp only [profExtrudeBotCapSurf, profExtrudeTopCapSurf, profSurfPlane, profTagCap0,
    profTagCap1, profProdInI64Range] at hz0 ⊢; unfold profCoordOk profCoordBound at hz1
  exact ⟨⟨by omega, by omega, by omega, by omega, hz0, by omega, by omega, hbt⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, htt⟩⟩
public theorem brep_prof_produce_extrude_wp (Γ : Env)
    (hChkProf : Γ.Has "brep_prof_check_profile_2d" brepProfCheckProfile2DSpec)
    (hEmitLoop : Γ.Has "brep_prof_extrude_emit_loop" brepProfExtrudeEmitLoopSpec) :
    ∀ xs m Q X, brepProfProduceExtrudeSpec xs m Q X →
      Func.wp Γ brep_prof_produce_extrude.body xs m Q X := by
  dsimp [brep_prof_produce_extrude]
  rintro ⟨inpPtr, extPtr, bufsPtr, cntPtr, ⟨⟩⟩ m Q X
    ⟨loops, segs, ext, vertsPtr, surfsPtr, facesPtr, hesPtr, vCap, sCap, fCap, hCap, R,
     hm0, hRro, hQ⟩
  obtain ⟨mW, mR, hu0, hdj0, hW0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : ((ProfCountsSlot cntPtr ⋆
      ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mW, mR, hu0, hdj0, hW0, rfl⟩
  obtain ⟨hInpR, hExtR, hBufsR⟩ := hRro mR hRm
  rcases hInpR with ⟨loopsPtr, segsPtr, lLpP, lNLp, lSgP, lNSg, hLArrR, hSArrR⟩
  have hL64 : loops.length < 2 ^ 64 := by have := hLArrR.1; omega
  have hS64 : segs.length < 2 ^ 64 := by have := hSArrR.1; omega
  rcases hExtR with ⟨hz0r, hz1r, hbt64, htt64, lz0R, lz1R, lbtR, lttR⟩
  rcases hBufsR with ⟨hvC64, hsC64, hfC64, hhC64, lvpR, lvCR, lspR, lsCR, lfpR, lfCR, lhpR, lhCR⟩
  have hInpM := profInputRo_lift_eq hmEq0
    ⟨loopsPtr, segsPtr, lLpP, lNLp, lSgP, lNSg, hLArrR, hSArrR⟩
  have lz0 := loadVal_sep_right_pp hmEq0 lz0R; have lz1 := loadVal_sep_right_pp hmEq0 lz1R
  have lLp := loadVal_sep_right_pp hmEq0 lLpP; have lNL := loadVal_sep_right_pp hmEq0 lNLp
  have lSg := loadVal_sep_right_pp hmEq0 lSgP; have lNS := loadVal_sep_right_pp hmEq0 lNSg
  have hNLN := bv64_ofNat_toNat_pp hL64; have hNSN := bv64_ofNat_toNat_pp hS64
  have hvCN := bv64_ofNat_toNat_pp hvC64; have hsCN := bv64_ofNat_toNat_pp hsC64
  have hfCN := bv64_ofNat_toNat_pp hfC64; have hhCN := bv64_ofNat_toNat_pp hhC64
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have h6N : BitVec.toNat (6 : BitVec 64) = 6 := rfl
  have hQ0 : OpaqueProp (∀ (rc : BitVec 64) m',
      let cnt := profExtrudeCounts loops.length segs.length
      let valid := ProfInputWf 0 loops segs ∧ ProfExtrudeParamsWf ext
      let capOk := cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧ cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap
      (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ (valid ∧ capOk)) →
      (rc = 5#64 ↔ (valid ∧ ¬ capOk)) → (rc = 6#64 ↔ ¬ valid) →
      (rc = 1#64 → (ProfCountsAt cntPtr cnt ⋆
        ProfOutWritten vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap
          (profExtrudeVerts segs ext) (profExtrudeSurfs segs ext)
          (profExtrudeFaces loops segs.length) (profExtrudeHes loops segs) ⋆ R) m') →
      (rc = 5#64 → (ProfCountsAt cntPtr cnt ⋆
        ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m') →
      (rc = 6#64 → (ProfCountsSlot cntPtr ⋆
        ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  let fail6 := fun (hNV : ¬ (ProfInputWf 0 loops segs ∧ ProfExtrudeParamsWf ext)) =>
    hQ0.val 6#64 m (Or.inr (Or.inr rfl)) ⟨(fun h => by cases h), fun h => absurd h.1 hNV⟩
      ⟨(fun h => by cases h), fun h => absurd h.1 hNV⟩ ⟨(fun _ => hNV), fun _ => rfl⟩
      (fun h => by cases h) (fun h => by cases h) (fun _ => hm0)
  unfold Func.wp brep_prof_produce_extrude_body
  sym =>
    fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hChkProf
    refine ⟨loops, segs, hInpM, fun rc hRc hIff => ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic => exact fun h => (by assumption : rc ≠ 1#64) (hIff.mpr h.1)
      ftactic =>
        have hInpWf : ProfInputWf 0 loops segs := hIff.mp (by assumption)
        fstep_load lz0 =>
        fstep_load lz1 =>
        sym =>
          fsteps_nogrp
          · ftactic => exact fun h => bv64_coord_fail_pp hz0r (by omega) h.2.1
          · ftactic => exact fun h => bv64_coord_fail_pp hz1r (by omega) h.2.2.1
          · ftactic =>
              have hGe := (bv64_ofInt_sle_true_iff_pp hz1r hz0r).mp (by assumption)
              exact fun h => by have := h.2.2.2; omega
          ftactic =>
            have hz0Ok := bv64_coord_ok_pp hz0r (by omega)
            have hz1Ok := bv64_coord_ok_pp hz1r (by omega)
            have hzLt : ext.z0 < ext.z1 := by
              have := (bv64_ofInt_sle_false_iff_pp hz1r hz0r).mp (by assumption); omega
            have hExtWf : ProfExtrudeParamsWf ext := ⟨hz0Ok, hz1Ok, hzLt⟩
            have hValid : ProfInputWf 0 loops segs ∧ ProfExtrudeParamsWf ext := ⟨hInpWf, hExtWf⟩
            rcases hInpWf with ⟨_, hL1, hLMax, hS2, hSMax, hPart, hLpAll⟩
            have hLpAllO : OpaqueProp (∀ l (hl : l < loops.length), let lp := loops[l]'hl
              (l = 0 → lp.isHole = 0) ∧ (0 < l → lp.isHole = 1) ∧ ProfLoopWf 0 segs lp) := ⟨hLpAll⟩
            clear hLpAll
            let mTot := segs.length; let nL := loops.length; let nH := nL - 1
            let cnt := profExtrudeCounts nL mTot
            have hMMax : mTot ≤ 65536 := hSMax; have hLMax' : nL ≤ 65536 := hLMax
            have hNHBv : BitVec.ofNat 64 nL - (1 : BitVec 64) = BitVec.ofNat 64 nH :=
              bv64_sub_ofNat_pp (by omega) hL64
            have hNVBv : (2 : BitVec 64) * BitVec.ofNat 64 mTot = BitVec.ofNat 64 (2 * mTot) :=
              bv64_mul_eq_ofNat_pp 2 mTot
            have hNSBv : (2 : BitVec 64) + BitVec.ofNat 64 mTot = BitVec.ofNat 64 (2 + mTot) :=
              bv64_add_eq_ofNat_pp 2 mTot
            have hNHsBv : (6 : BitVec 64) * BitVec.ofNat 64 mTot = BitVec.ofNat 64 (6 * mTot) :=
              bv64_mul_eq_ofNat_pp 6 mTot
            have hNRBv : (2 : BitVec 64) * (BitVec.ofNat 64 nL - (1 : BitVec 64)) =
                BitVec.ofNat 64 (2 * nH) := by rw [hNHBv]; exact bv64_mul_eq_ofNat_pp 2 nH
            have hNEBv : (3 : BitVec 64) * BitVec.ofNat 64 mTot = BitVec.ofNat 64 (3 * mTot) :=
              bv64_mul_eq_ofNat_pp 3 mTot
            have hEuBv : (2 : BitVec 64) -
                (2 : BitVec 64) * (BitVec.ofNat 64 nL - (1 : BitVec 64)) =
                BitVec.ofInt 64 ((2 : Int) - 2 * (nH : Int)) := by
              rw [hNHBv, bv64_ofNat_eq_ofInt_pp nH]
              change BitVec.ofInt 64 2 - BitVec.ofInt 64 2 * _ = _
              rw [bv64_ofInt_mul_pp, bv64_ofInt_sub_pp]
            obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hmC⟩ := counts_store_raw
              ((2 : BitVec 64) * BitVec.ofNat 64 mTot) ((2 : BitVec 64) + BitVec.ofNat 64 mTot)
              ((2 : BitVec 64) + BitVec.ofNat 64 mTot) ((6 : BitVec 64) * BitVec.ofNat 64 mTot)
              ((2 : BitVec 64) * (BitVec.ofNat 64 nL - (1 : BitVec 64)))
              ((2 : BitVec 64) - (2 : BitVec 64) * (BitVec.ofNat 64 nL - (1 : BitVec 64)))
              ((3 : BitVec 64) * BitVec.ofNat 64 mTot) 0#64 cnt
              (by dsimp only [cnt, profExtrudeCounts]
                  exact ⟨by omega, by omega, by omega, by omega, by omega,
                    by unfold profProdInI64Range; omega, by omega, by omega⟩)
              (by dsimp only [cnt, profExtrudeCounts]
                  rw [hNVBv, hNSBv, hNHsBv, hEuBv, hNRBv, hNEBv])
              (fperm% hmEq0 : (ProfCountsSlot cntPtr ⋆ _) m)
            fstep_loads4 lLp lNL lSg lNS =>
            fstep_store8 c0 c1 c2 c3 c4 c5 c6 c7 =>
            refine wp_let_mem hmC fun mC hmC => ?_
            have hmCEq : ((ProfCountsAt cntPtr cnt ⋆
                ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap) ⋆ Eq mR) mC := by
              fperm hmC
            have lvC1 := loadVal_sep_right_pp hmCEq lvCR
            have lsC1 := loadVal_sep_right_pp hmCEq lsCR
            have lfC1 := loadVal_sep_right_pp hmCEq lfCR
            have lhC1 := loadVal_sep_right_pp hmCEq lhCR
            have lsp1 := loadVal_sep_right_pp hmCEq lspR
            have lfp1 := loadVal_sep_right_pp hmCEq lfpR
            have hNVN : ((2 : BitVec 64) * BitVec.ofNat 64 mTot).toNat = 2 * mTot := by
              rw [hNVBv]; exact bv64_ofNat_toNat_pp (by omega)
            have hNS2N : ((2 : BitVec 64) + BitVec.ofNat 64 mTot).toNat = 2 + mTot := by
              rw [hNSBv]; exact bv64_ofNat_toNat_pp (by omega)
            have hNHsN : ((6 : BitVec 64) * BitVec.ofNat 64 mTot).toNat = 6 * mTot := by
              rw [hNHsBv]; exact bv64_ofNat_toNat_pp (by omega)
            let fail5 := fun (hNC : ¬ (cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧
                cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap)) =>
              hQ0.val 5#64 mC (Or.inr (Or.inl rfl)) ⟨(fun h => by cases h), fun h => absurd h.2 hNC⟩
                ⟨(fun _ => ⟨hValid, hNC⟩), fun _ => rfl⟩
                ⟨(fun h => by cases h), fun h => absurd hValid h⟩ (fun h => by cases h)
                (fun _ => by have hF := sep_eq_to_pred_pp hRm hmCEq; fperm hF) (fun h => by cases h)
            sym =>
              fsteps_nogrp; ftactic => apply wp_load64_pp lvC1
              fsteps_nogrp
              · ftactic =>
                  exact fail5 fun h => by
                    dsimp only [mTot, cnt, profExtrudeCounts] at *; rw [hvCN, hNVN, h2N] at *; omega
              ftactic => apply wp_load64_pp lsC1
              fsteps_nogrp
              · ftactic =>
                  exact fail5 fun h => by
                    dsimp only [mTot, cnt, profExtrudeCounts] at *; rw [hsCN, hNS2N, h2N] at *
                    omega
              ftactic => apply wp_load64_pp lfC1
              fsteps_nogrp
              · ftactic =>
                  exact fail5 fun h => by
                    dsimp only [mTot, cnt, profExtrudeCounts] at *; rw [hfCN, hNS2N, h2N] at *
                    omega
              ftactic => apply wp_load64_pp lhC1
              fsteps_nogrp
              · ftactic =>
                  exact fail5 fun h => by
                    dsimp only [mTot, cnt, profExtrudeCounts] at *; rw [hhCN, hNHsN, h6N] at *
                    omega
              ftactic =>
                have hVCap : 2 * mTot ≤ vCap := by
                  dsimp only [mTot] at *; rw [hvCN, hNVN, h2N] at *; omega
                have hSCap : 2 + mTot ≤ sCap := by
                  dsimp only [mTot] at *; rw [hsCN, hNS2N, h2N] at *; omega
                have hFCap : 2 + mTot ≤ fCap := by
                  dsimp only [mTot] at *; rw [hfCN, hNS2N, h2N] at *; omega
                have hHCap : 6 * mTot ≤ hCap := by
                  dsimp only [mTot] at *; rw [hhCN, hNHsN, h6N] at *; omega
                have hCapOk : cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧
                    cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap := ⟨hVCap, hSCap, hFCap, hHCap⟩
                have hmSplit := extrude_cap_split_pp hVCap hSCap hFCap hHCap hmCEq
                have ⟨hSf0R, hSf1R⟩ := profExtrudeCapSurfs_inRange hz0r hz1Ok hbt64 htt64
                have hS0Ptr : surfsPtr + (0 : BitVec 64) * (64 : BitVec 64) = surfsPtr := by simp
                have hS1Ptr : surfsPtr + (1 : BitVec 64) * (64 : BitVec 64) = surfsPtr + 64#64 := by
                  simp
                have hF0Ptr : facesPtr + (0 : BitVec 64) * (32 : BitVec 64) = facesPtr := by simp
                have hF1Ptr : facesPtr + (1 : BitVec 64) * (32 : BitVec 64) = facesPtr + 32#64 := by
                  simp
                obtain ⟨s00, s01, s02, s03, s04, s05, s06, s07, ⟨P07, hP07⟩, hmS0⟩ :=
                  surf_store_raw (p := surfsPtr + (0 : BitVec 64) * (64 : BitVec 64))
                    1#64 0#64 0#64 (-1#64) (BitVec.ofInt 64 ext.z0) 1#64 0#64
                    (BitVec.ofNat 64 ext.botTag) (profExtrudeBotCapSurf ext) hSf0R rfl
                    (by rw [hS0Ptr]; fperm hmSplit)
                have lbtMid := loadVal_sep_right_pp (by
                  unfold Hold at hP07
                  exact Eq.mp (congrFun (by sep_perm!) _) hP07 : (_ ⋆ Eq mR) _) lbtR
                fstep_loads2 lsp1 lfp1 =>
                fstep_store8_l7 s00 s01 s02 s03 s04 s05 s06 lbtMid s07 =>
                refine wp_let_mem hmS0 fun mS0 hmS0 => ?_
                obtain ⟨s10, s11, s12, s13, s14, s15, s16, s17, ⟨P17, hP17⟩, hmS1⟩ :=
                  surf_store_raw (p := surfsPtr + (1 : BitVec 64) * (64 : BitVec 64))
                    1#64 0#64 0#64 1#64 (-(BitVec.ofInt 64 ext.z1)) 1#64 1#64
                    (BitVec.ofNat 64 ext.topTag) (profExtrudeTopCapSurf ext) hSf1R
                    (by dsimp only [profExtrudeTopCapSurf]; rw [bv64_neg_ofInt_pp]; rfl)
                    (by rw [hS1Ptr]; fperm hmS0)
                have lttMid := loadVal_sep_right_pp (by
                  unfold Hold at hP17
                  exact Eq.mp (congrFun (by sep_perm!) _) hP17 : (_ ⋆ Eq mR) _) lttR
                fstep_store8_l7 s10 s11 s12 s13 s14 s15 s16 lttMid s17 =>
                refine wp_let_mem hmS1 fun mS1 hmS1 => ?_
                obtain ⟨f00, f01, f02, f03, hmF0⟩ := face_store_raw
                  (p := facesPtr + (0 : BitVec 64) * (32 : BitVec 64))
                  0#64 0#64 (BitVec.ofNat 64 nL) 0#64
                  ⟨0, 0, nL, profPackOriginTag profTagCap0 0 0⟩
                  ⟨Nat.two_pow_pos 64, Nat.two_pow_pos 64, hL64,
                    profPackOriginTag_cap_lt64 profTagCap0 (by decide)⟩ rfl
                  (by rw [hF0Ptr]; fperm hmS1)
                fstep_store4 f00 f01 f02 f03 =>
                refine wp_let_mem hmF0 fun mF0 hmF0 => ?_
                obtain ⟨f10, f11, f12, f13, hmF1⟩ := face_store_raw
                  (p := facesPtr + (1 : BitVec 64) * (32 : BitVec 64)) 1#64 (BitVec.ofNat 64 mTot)
                  (BitVec.ofNat 64 nL) ((1 : BitVec 64) <<< (48 : BitVec 64))
                  ⟨1, mTot, nL, profPackOriginTag profTagCap1 0 0⟩
                  ⟨by show 1 < 2 ^ 64; omega, hS64, hL64,
                    profPackOriginTag_cap_lt64 profTagCap1 (by decide)⟩ rfl
                  (by rw [hF1Ptr]; fperm hmF0)
                fstep_store4 f10 f11 f12 f13 =>
                refine wp_let_mem hmF1 fun mF1 hmF1 => ?_
                rw [hS0Ptr, hS1Ptr, hF0Ptr, hF1Ptr] at hmF1
                let FixedBody := Hold (ProfCountsAt cntPtr cnt ⋆
                  ProfSurfAt surfsPtr (profExtrudeBotCapSurf ext) ⋆
                  ProfSurfAt (surfsPtr + 64#64) (profExtrudeTopCapSurf ext) ⋆
                  ProfFaceAt facesPtr ⟨0, 0, nL, profPackOriginTag profTagCap0 0 0⟩ ⋆
                  ProfFaceAt (facesPtr + 32#64) ⟨1, mTot, nL, profPackOriginTag profTagCap1 0 0⟩ ⋆
                  ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * (2 * mTot))) (vCap - 2 * mTot) ⋆
                  ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * (2 + mTot))) (sCap - (2 + mTot)) ⋆
                  ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (2 + mTot))) (fCap - (2 + mTot)) ⋆
                  ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (6 * mTot))) (hCap - 6 * mTot))
                let Fixed := Hold (FixedBody ⋆ Eq mR)
                let cur := fun k => ((loops.take k).map ProfLoopModel.segCount).sum
                have hmLoop0 : (extrudeLoopInv7 vertsPtr surfsPtr facesPtr hesPtr
                    loops segs ext 0 ⋆ Fixed) mF1 := by
                  dsimp only [extrudeLoopInv7, Fixed, FixedBody]
                  simp only [List.take_zero, List.map_nil, List.sum_nil, List.flatMap_nil,
                    List.range_zero, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, BitVec.add_zero,
                    ProfVert3ArrayAt, ProfSurfArrayAt, ProfFaceArrayAt, ProfHeArrayAt, emp_sep,
                    Sep7, Hold] at hmF1 ⊢
                  exact Eq.mp (congrFun (by sep_perm!) mF1) hmF1
                clear hm0 hmEq0 hmC hmCEq hmSplit hmS0 hmS1 hmF0 hmF1 fail6 fail5
                  s00 s01 s02 s03 s04 s05 s06 s07 s10 s11 s12 s13 s14 s15 s16 s17
                  f00 f01 f02 f03 f10 f11 f12 f13 c0 c1 c2 c3 c4 c5 c6 c7
                  lbtMid lttMid lvC1 lsC1 lfC1 lhC1 lsp1 lfp1 lz0 lz1 lLp lNL lSg lNS
                sym =>
                  fsteps_nogrp; ftactic =>
                  floop_inv
                    (inv := fun (lBv, ()) ml => lBv.toNat ≤ nL ∧
                      (extrudeLoopInv7 vertsPtr surfsPtr facesPtr hesPtr loops segs ext lBv.toNat ⋆
                        Fixed) ml)
                    (μ := fun (lBv, ()) => nL - lBv.toNat)
                  · fjump; exact ⟨by omega, by rw [h0N]; exact hmLoop0⟩
                  · rename_i ml ih hlLe hInvM
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hlLt : lBv.toNat < nL := by omega
                          let lp := loops[lBv.toNat]'hlLt
                          have hLpWf : ProfLoopWf 0 segs lp := (hLpAllO.val lBv.toNat hlLt).2.2
                          have hPG := profLoopsPartition_getElem loops 0 mTot hPart lBv.toNat hlLt
                          have hCurEq : cur lBv.toNat = lp.segStart := by
                            dsimp only [cur, lp]; omega
                          have hCurNext : cur (lBv.toNat + 1) = lp.segStart + lp.segCount := by
                            dsimp only [cur]
                            rw [List.take_succ_eq_append_getElem hlLt, List.map_append,
                              List.sum_append]
                            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                              Nat.add_zero]; exact congrArg (· + lp.segCount) hCurEq
                          have hStCnt : lp.segStart + lp.segCount ≤ mTot := hPG.2.1
                          have hmCall := extrude_loop_split_pp hCurEq hStCnt hInvM
                          apply wp_call_of_spec; apply hEmitLoop
                          dsimp only [vals, Arg.val, lift2, brepProfExtrudeEmitLoopSpec]
                          refine ⟨segs, lp, ext, vertsPtr, surfsPtr, facesPtr, hesPtr, vCap, sCap,
                            fCap, hCap, _, rfl, hLpWf, hExtWf, hmCall, fun mH hH => ?_,
                            fun m2 hm2 => ?_⟩
                          · dsimp only [Fixed] at hH; unfold Hold at hH
                            have hEqH := sep_pull_right_eq hH
                            exact ⟨profSegRoArr_lift_eq hEqH hSArrR,
                              loopRoArr_at_bv_pp (profLoopRoArr_lift_eq hEqH hLArrR) lBv hlLt,
                              profExtrudeParamsRo_lift_eq hEqH ⟨hz0r, hz1r, hbt64, htt64, lz0R,
                                lz1R, lbtR, lttR⟩,
                              profOutBufsRo_lift_eq hEqH ⟨hvC64, hsC64, hfC64, hhC64, lvpR, lvCR,
                                lspR, lsCR, lfpR, lfCR, lhpR, lhCR⟩⟩
                          · have hl1N := bv64_add1_toNat_pp (x := lBv) (by omega)
                            have hNextM := extrude_loop_join_pp hlLt rfl rfl hCurEq hCurNext hStCnt
                              hm2
                            exact ih (lBv + (1 : BitVec 64), ()) m2
                              (by dsimp only; rw [hl1N]; omega)
                              ⟨by rw [hl1N]; omega, by rw [hl1N]; exact hNextM⟩
                      · ftactic =>
                          have hlEnd : lBv.toNat = nL := by omega
                          have hSumM : ((loops.take loops.length).map ProfLoopModel.segCount).sum =
                              mTot := by
                            rw [List.take_length]
                            have := (profLoopsPartition_sum loops 0 mTot hPart).2; omega
                          have hCurEnd : cur nL = mTot := hSumM
                          have hLensEnd :=
                            profExtrudeLoop_lens_pp loops segs mTot nL (Nat.le_refl _)
                          rw [hlEnd] at hInvM; dsimp only [extrudeLoopInv7] at hInvM
                          dsimp only [cur] at hCurEnd
                          rw [hCurEnd] at hInvM; dsimp only [mTot, nL] at hInvM
                          simp only [List.take_length, Nat.sub_self, Nat.mul_zero, ProfVert3Slots,
                            ProfSurfSlots, ProfFaceSlots, ProfHeSlots, sep_emp] at hInvM
                          have hVLen : (profExtrudeVerts segs ext).length = 2 * mTot := by
                            simp [profExtrudeVerts, mTot]; omega
                          have hSLen : (profExtrudeSurfs segs ext).length = 2 + mTot := by
                            simp [profExtrudeSurfs, mTot]; omega
                          have hFLen : (profExtrudeFaces loops mTot).length = 2 + mTot := by
                            have h1 := hLensEnd.1; dsimp only [nL] at h1
                            rw [hSumM, List.take_length] at h1
                            simp only [profExtrudeFaces, List.length_append, List.length_cons,
                              List.length_nil, h1]
                          have hHLen : (profExtrudeHes loops segs).length = 6 * mTot :=
                            profExtrudeHes_length hPart
                          apply hQ0.val 1#64 ml (Or.inl rfl)
                            ⟨(fun _ => ⟨hValid, hCapOk⟩), fun _ => rfl⟩
                            ⟨(fun h => by cases h), fun h => absurd hCapOk h.2⟩
                            ⟨(fun h => by cases h), fun h => absurd hValid h⟩
                            (fun _ => ?_) (fun h => by cases h) (fun h => by cases h)
                          unfold ProfOutWritten; rw [hVLen, hSLen, hFLen, hHLen]
                          unfold profExtrudeVerts profExtrudeSurfs profExtrudeFaces profExtrudeHes
                          rw [profVert3ArrayAt_append, List.length_map, profSurfArrayAt_append,
                            profFaceArrayAt_append, profHeArrayAt_append, profHeArrayAt_append,
                            List.length_append, hLensEnd.2.1, hLensEnd.2.2.1, hSumM,
                            show mTot + mTot = 2 * mTot by omega]
                          simp only [ProfSurfArrayAt, ProfFaceArrayAt, List.length_cons,
                            List.length_nil, sep_emp]
                          dsimp only [Fixed, FixedBody, mTot, nL] at hInvM ⊢
                          unfold Sep7 Hold at hInvM
                          exact sep_eq_to_pred_pp hRm (Eq.mp (congrFun (by sep_perm!) ml) hInvM)
/-! ## 5. `revolve_measure`, `revolve_emit_verts`, `emit_cap_surfs`, & `write_band_*` -/
public theorem profCountsAt_loads_pp {p : BitVec 64} {c : ProfCountsModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProfCountsAt p c ⋆ R) m) :
    loadVal m i64 p = some (BitVec.ofNat 64 c.nVerts) ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 c.nSurfs) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 c.nFaces) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.nHes) := by
  obtain ⟨ma, mb, hu, hdj, ⟨_, _, _, _, _, _, _, _, harr⟩, hmb⟩ := sep_iff.mp hm
  rw [array64_eight_eq_pp] at harr
  have h0 := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  exact ⟨loadVal_cell64 (fperm% h0 : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% h0 : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h0 : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h0 : (cell64 (p + 24#64) _ ⋆ _) m)⟩
public theorem brep_prof_revolve_measure_wp (Γ : Env)
    (hChkProf : Γ.Has "brep_prof_check_profile_2d" brepProfCheckProfile2DSpec)
    (hChkRev : Γ.Has "brep_prof_check_revolve_params" brepProfCheckRevolveParamsSpec) :
    ∀ xs m Q X, brepProfRevolveMeasureSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_measure.body xs m Q X := by
  dsimp [brep_prof_revolve_measure]
  rintro ⟨inpPtr, revPtr, cntPtr, ⟨⟩⟩ m Q X ⟨loops, segs, rev, R, hm0, hRro, hQ⟩
  obtain ⟨mW, mR, hu0, hdj0, hW0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : (ProfCountsSlot cntPtr ⋆ Eq mR) m := sep_iff.mpr ⟨mW, mR, hu0, hdj0, hW0, rfl⟩
  obtain ⟨hInpR, hRevR⟩ := hRro mR hRm
  have hInpM := profInputRo_lift_eq hmEq0 hInpR
  have hRevM := profRevolveParamsRo_lift_eq hmEq0 hRevR
  rcases hInpR with ⟨loopsPtr, segsPtr, lLpP, lNLp, lSgP, lNSg, hLArrR, hSArrR⟩
  have hL64 : loops.length < 2 ^ 64 := by have := hLArrR.1; omega
  have hS64 : segs.length < 2 ^ 64 := by have := hSArrR.1; omega
  have ⟨hf64, hq64, htnr, htdr, _, _, _, _, lfR, lqR, ltnR, _, _, _, _, _⟩ := hRevR
  have lNL := loadVal_sep_right_pp hmEq0 lNLp; have lSg := loadVal_sep_right_pp hmEq0 lSgP
  have lNS := loadVal_sep_right_pp hmEq0 lNSg; have lf := loadVal_sep_right_pp hmEq0 lfR
  have lq := loadVal_sep_right_pp hmEq0 lqR; have ltn := loadVal_sep_right_pp hmEq0 ltnR
  have hSegArrM := profSegRoArr_lift_eq hmEq0 hSArrR
  have hfN := bv64_ofNat_toNat_pp hf64; have hNSN := bv64_ofNat_toNat_pp hS64
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h0r : profProdInI64Range 0 := by unfold profProdInI64Range; omega
  let fail6 := fun (hNV : ¬ (ProfInputWf 1 loops segs ∧ ProfRevolveParamsWf rev)) =>
    hQ 6#64 m (Or.inr rfl) (fail6_iff_pp hNV) (fun h => by cases h) (fun _ => hm0)
  unfold Func.wp brep_prof_revolve_measure_body
  sym =>
    fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hChkProf
    refine ⟨loops, segs, hInpM, fun rc1 _ hIff1 => ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic => exact fail6 fun h => (by assumption : rc1 ≠ 1#64) (hIff1.mpr h.1)
      ftactic =>
        have hInpWf : ProfInputWf 1 loops segs := hIff1.mp (by assumption)
        apply wp_call_of_spec; apply hChkRev
        refine ⟨rev, hRevM, fun rc2 _ hIff2 => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact fail6 fun h => (by assumption : rc2 ≠ 1#64) (hIff2.mpr h.2)
          ftactic =>
            have hRevWf : ProfRevolveParamsWf rev := hIff2.mp (by assumption)
            have hValid : ProfInputWf 1 loops segs ∧ ProfRevolveParamsWf rev := ⟨hInpWf, hRevWf⟩
            rcases hInpWf with ⟨_, hL1, hLMax, _, hSMax, _, _⟩
            have ⟨hfLe, hf0Wf⟩ := hRevWf
            let nSec := profRevNumSectors rev; let nSt := profRevNumStations rev
            let capCnt := if rev.full360 = 1 then 0 else 2
            let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
            let nRings := if rev.full360 = 1 then 0 else 2 * (loops.length - 1)
            have hSecLe : nSec ≤ 4 := by
              dsimp only [nSec]; unfold profRevNumSectors; by_cases h1 : rev.full360 = 1
              · simp [h1]
              · have := hf0Wf (by omega); simp [h1]; split <;> omega
            fstep_loads4 lNL lSg lNS lf =>
            apply wp_join_group (ts := [i64, i64, i64, i64, i64])
              (P := fun (nsBv, nstBv, ccBv, chBv, nrBv, ()) m1 => m = m1 ∧
                nsBv = BitVec.ofNat 64 nSec ∧ nstBv = BitVec.ofNat 64 nSt ∧
                ccBv = BitVec.ofNat 64 capCnt ∧ chBv = BitVec.ofNat 64 capHes ∧
                nrBv = BitVec.ofNat 64 nRings)
            rotate_left
            · intro Jp hJp
              dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, lift2]
              constructor
              · intro hc0
                have hf0 : rev.full360 = 0 := by
                  have h := congrArg BitVec.toNat (of_decide_eq_true hc0); rwa [hfN] at h
                refine ⟨_, lq, fun Js hJs => ⟨_, ltn, ?_, ?_⟩⟩
                · intro hc1; apply hJs.1; apply hJp; dsimp only [vals, Arg.val, Prod.fst, lift2]
                  have hpos := (bv64_ofInt_slt_true_iff_pp h0r htnr).mp hc1
                  have hns :
                      BitVec.ofNat 64 rev.qQuads + (1 : BitVec 64) = BitVec.ofNat 64 nSec := by
                    change _ + BitVec.ofNat 64 1 = _; rw [bv64_add_eq_ofNat_pp]
                    simp [nSec, profRevNumSectors, hf0, hpos]
                  refine ⟨rfl, hns, ?_, by simp [capCnt, hf0], ?_, ?_⟩
                  · rw [hns]; change _ + BitVec.ofNat 64 1 = _; rw [bv64_add_eq_ofNat_pp]
                    simp [nSt, nSec, profRevNumStations, hf0]
                  · change BitVec.ofNat 64 2 * _ = _; rw [bv64_mul_eq_ofNat_pp]; simp [capHes, hf0]
                  · change BitVec.ofNat 64 2 *
                        (BitVec.ofNat 64 loops.length - BitVec.ofNat 64 1) = _
                    rw [bv64_sub_ofNat_pp hL1 hL64, bv64_mul_eq_ofNat_pp]; simp [nRings, hf0]
                · intro hc1; apply hJs.1; apply hJp; dsimp only [vals, Arg.val, Prod.fst, lift2]
                  have hle := (bv64_ofInt_slt_false_iff_pp h0r htnr).mp hc1
                  have hns : BitVec.ofNat 64 rev.qQuads = BitVec.ofNat 64 nSec := by
                    simp [nSec, profRevNumSectors, hf0, show ¬ (0 < rev.tNum) by omega]
                  refine ⟨rfl, hns, ?_, by simp [capCnt, hf0], ?_, ?_⟩
                  · rw [hns]; change _ + BitVec.ofNat 64 1 = _; rw [bv64_add_eq_ofNat_pp]
                    simp [nSt, nSec, profRevNumStations, hf0]
                  · change BitVec.ofNat 64 2 * _ = _; rw [bv64_mul_eq_ofNat_pp]; simp [capHes, hf0]
                  · change BitVec.ofNat 64 2 *
                        (BitVec.ofNat 64 loops.length - BitVec.ofNat 64 1) = _
                    rw [bv64_sub_ofNat_pp hL1 hL64, bv64_mul_eq_ofNat_pp]; simp [nRings, hf0]
              · intro hc0; apply hJp
                have hf1 : rev.full360 = 1 := by
                  have hne : rev.full360 ≠ 0 := fun h => of_decide_eq_false hc0 (by simp [h]); omega
                exact ⟨rfl, by simp [nSec, profRevNumSectors, hf1],
                  by simp [nSt, profRevNumStations, hf1], by simp [capCnt, hf1],
                  by simp [capHes, hf1], by simp [nRings, hf1]⟩
            rintro _Jp ⟨nsBv, nstBv, ccBv, chBv, nrBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            sym =>
              fsteps_nogrp; ftactic =>
              floop_inv
                (inv := fun (nvBv, naBv, bhBv, sBv, ()) ml => m = ml ∧ sBv.toNat ≤ segs.length ∧
                  nvBv = BitVec.ofNat 64 (profRevVertPrefix nSt segs sBv.toNat) ∧
                  naBv = BitVec.ofNat 64 (profRevActivePrefix segs sBv.toNat) ∧
                  bhBv = BitVec.ofNat 64 (profRevHePrefix nSec segs sBv.toNat))
                (μ := fun (_, _, _, sBv, ()) => segs.length - sBv.toNat)
              · fjump; exact ⟨rfl, by omega, by rw [h0N]; rfl, by rw [h0N]; rfl, by rw [h0N]; rfl⟩
              · rename_i hsLe hnvEq hnaEq hbhEq
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hsLt : sBv.toNat < segs.length := by omega
                      let curS := segs[sBv.toNat]'hsLt
                      have hCurD : segs.getD sBv.toNat default = curS := list_getD_eq_pp segs _ hsLt
                      rcases segRoArr_at_bv_pp hSegArrM sBv hsLt with
                        ⟨_, hx0r, _, hx1r, _, _, _, _, _, lx0, _, lx1, _, _, _, _⟩
                      have hs1N := bv64_add1_toNat_pp (x := sBv) (by omega)
                      fstep_loads2 lx0 lx1 =>
                      apply wp_join_group (ts := [i64]) (P := fun (nv', ()) m2 => m = m2 ∧
                        nv' = BitVec.ofNat 64 (profRevVertPrefix nSt segs (sBv.toNat + 1)))
                      rotate_left
                      · intro Jv hJv
                        dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits,
                          lift2]
                        constructor
                        · intro hc1; apply hJv
                          have h0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp (of_decide_eq_true hc1)
                          refine ⟨rfl, ?_⟩; rw [hnvEq]; change _ + BitVec.ofNat 64 1 = _
                          rw [bv64_add_eq_ofNat_pp]
                          simp only [profRevVertPrefix, hCurD, profRevVertStride, curS, h0,
                            ite_true]
                        · intro hc1; apply hJv
                          have hn0 : curS.x0 ≠ 0 := fun h =>
                            of_decide_eq_false hc1 ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
                          refine ⟨rfl, ?_⟩; rw [hnvEq, bv64_add_eq_ofNat_pp]
                          simp only [profRevVertPrefix, hCurD, profRevVertStride, hn0, ite_false]
                      rintro _Jv ⟨nv', ⟨⟩⟩ m2 ⟨rfl, hnv'⟩
                      apply wp_join_group (ts := [i64, i64]) (P := fun (na', bh', ()) m3 => m = m3 ∧
                        na' = BitVec.ofNat 64 (profRevActivePrefix segs (sBv.toNat + 1)) ∧
                        bh' = BitVec.ofNat 64 (profRevHePrefix nSec segs (sBv.toNat + 1)))
                      rotate_left
                      · intro Ja hJa
                        dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits,
                          lift2]
                        constructor
                        · intro hc1
                          have hNe0 : ¬ (curS.x0 = 0 ∧ curS.x1 = 0) := fun ⟨h0, h1⟩ =>
                            of_decide_eq_true hc1 ((bv64_or_eq_zero_iff_pp _ _).mpr
                              ⟨(bv64_ofInt_eq_zero_iff_pp hx0r).mpr h0,
                               (bv64_ofInt_eq_zero_iff_pp hx1r).mpr h1⟩)
                          intro Js hJs
                          have hStep : ∀ hcBv, hcBv = BitVec.ofNat 64 (profRevSegHeCnt curS) →
                              Js.fst (hcBv, ()) m := fun hcBv hEq => hJs.1 _ _ (hJa _ _ ⟨rfl,
                            by rw [hnaEq]; change _ + BitVec.ofNat 64 1 = _
                               rw [bv64_add_eq_ofNat_pp]
                               simp only [profRevActivePrefix, hCurD, profRevSegActive, hNe0,
                                 ite_false],
                            by dsimp only [Arg.val, Prod.fst, lift2]
                               rw [hbhEq, hEq, bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp]
                               simp only [profRevHePrefix, hCurD]⟩)
                          constructor
                          · intro hc2; apply hStep
                            have h0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp (of_decide_eq_true hc2)
                            have hn1 : curS.x1 ≠ 0 := fun h1 => hNe0 ⟨h0, h1⟩
                            unfold profRevSegHeCnt; simp [curS, h0, hn1]
                          · intro hc2; intro Js2 hJs2; constructor
                            · intro hc3; apply hJs2.1; apply hStep
                              have h1 := (bv64_ofInt_eq_zero_iff_pp hx1r).mp (of_decide_eq_true hc3)
                              have hn0 : curS.x0 ≠ 0 := fun h0 => hNe0 ⟨h0, h1⟩
                              unfold profRevSegHeCnt; simp [curS, hn0, h1]
                            · intro hc3; apply hJs2.1; apply hStep
                              have hn0 : curS.x0 ≠ 0 := fun h =>
                                of_decide_eq_false hc2 ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
                              have hn1 : curS.x1 ≠ 0 := fun h =>
                                of_decide_eq_false hc3 ((bv64_ofInt_eq_zero_iff_pp hx1r).mpr h)
                              unfold profRevSegHeCnt; simp [hn0, hn1]
                        · intro hc1; apply hJa
                          have ⟨h0b, h1b⟩ := (bv64_or_eq_zero_iff_pp (BitVec.ofInt 64 curS.x0)
                            (BitVec.ofInt 64 curS.x1)).mp (Classical.byContradiction fun h =>
                              of_decide_eq_false hc1 h)
                          have hx0z := (bv64_ofInt_eq_zero_iff_pp hx0r).mp h0b
                          have hx1z := (bv64_ofInt_eq_zero_iff_pp hx1r).mp h1b
                          exact ⟨rfl,
                            by rw [hnaEq]; simp only [profRevActivePrefix, hCurD, profRevSegActive,
                              curS, hx0z, hx1z, and_self, ite_true, Nat.add_zero],
                            by rw [hbhEq]; simp only [profRevHePrefix, hCurD, profRevSegHeCnt,
                              curS, hx0z, hx1z, and_self, ite_true, Nat.mul_zero, Nat.add_zero]⟩
                      rintro _Ja ⟨na', bh', ⟨⟩⟩ m3 ⟨rfl, hna', hbh'⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic => omega
                        · ftactic => rw [hs1N]; exact ⟨rfl, by omega, hnv', hna', hbh'⟩
                  · ftactic =>
                      have hsEnd : sBv.toNat = segs.length := by omega
                      rw [hsEnd] at hnvEq hnaEq hbhEq; subst hnvEq hnaEq hbhEq
                      have hB := profRevPrefix_bounds_pp segs rev hRevWf segs.length
                      unfold profMaxSegs at hSMax hLMax
                      let cnt := profRevCounts loops.length segs rev
                      let wV := BitVec.ofNat 64 (profRevVertPrefix nSt segs segs.length)
                      let wS := BitVec.ofNat 64 capCnt +
                        BitVec.ofNat 64 (profRevActivePrefix segs segs.length)
                      let wF := BitVec.ofNat 64 capCnt + BitVec.ofNat 64 nSec *
                        BitVec.ofNat 64 (profRevActivePrefix segs segs.length)
                      let wH := BitVec.ofNat 64 capHes +
                        BitVec.ofNat 64 (profRevHePrefix nSec segs segs.length)
                      let wE := wH >>> (1 : BitVec 64)
                      have hNSf : wS = BitVec.ofNat 64 cnt.nSurfs := bv64_add_eq_ofNat_pp _ _
                      have hNFa : wF = BitVec.ofNat 64 cnt.nFaces := by
                        dsimp only [wF]; rw [bv64_mul_eq_ofNat_pp, bv64_add_eq_ofNat_pp]; rfl
                      have hNHs : wH = BitVec.ofNat 64 cnt.nHes := bv64_add_eq_ofNat_pp _ _
                      have hNEd : wE = BitVec.ofNat 64 cnt.nEdges := by
                        dsimp only [wE]; rw [hNHs]; exact bv64_ushr1_pp (by
                          dsimp only [cnt, profRevCounts, capHes]; split <;> omega)
                      have hEu : wV - wE + wF - BitVec.ofNat 64 nRings =
                          BitVec.ofInt 64 cnt.euler := by
                        dsimp only [wV]
                        rw [hNEd, hNFa, bv64_ofNat_eq_ofInt_pp, bv64_ofNat_eq_ofInt_pp,
                          bv64_ofNat_eq_ofInt_pp, bv64_ofNat_eq_ofInt_pp, bv64_ofInt_sub_pp,
                          bv64_ofInt_add_pp, bv64_ofInt_sub_pp]; rfl
                      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hmC⟩ := counts_store_raw wV wS wF wH
                        (BitVec.ofNat 64 nRings) (wV - wE + wF - BitVec.ofNat 64 nRings) wE 0#64 cnt
                        (by dsimp only [cnt, profRevCounts, profProdInI64Range]
                            have hMulB : profRevNumSectors rev *
                                profRevActivePrefix segs segs.length ≤ 4 * 65536 :=
                              Nat.mul_le_mul hSecLe (by omega)
                            refine ⟨by omega, by split <;> omega, by split <;> omega,
                              by split <;> omega, by split <;> omega, by split <;> omega,
                              by split <;> omega, by omega⟩)
                        (by rw [hEu, hNEd, hNSf, hNFa, hNHs]; rfl) hmEq0
                      fstep_store8 c0 c1 c2 c3 c4 c5 c6 c7 =>
                      refine wp_let_mem hmC fun mC hmC => ?_
                      sym => fsteps_nogrp; ftactic =>
                        exact hQ 1#64 mC (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩
                          (fun _ => sep_eq_to_pred_pp hRm hmC) (fun h => by cases h)
public theorem brep_prof_revolve_emit_verts_wp (Γ : Env)
    (hStXy : Γ.Has "brep_prof_revolve_station_xy" brepProfRevolveStationXySpec) :
    ∀ xs m Q X, brepProfRevolveEmitVertsSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_emit_verts.body xs m Q X := by
  dsimp [brep_prof_revolve_emit_verts]
  rintro ⟨inpPtr, revPtr, vertsPtr, ⟨⟩⟩ m Q X ⟨loops, segs, rev, R, hInpWf, hRevWf, hm0, hRro, hQ⟩
  obtain ⟨mW, mR, hu0, hdj0, hW0, hRm⟩ := sep_iff.mp hm0
  let nSt := profRevNumStations rev; let totV := profRevVertPrefix nSt segs segs.length
  have hmEq0 : (ProfVert3Slots vertsPtr totV ⋆ Eq mR) m := sep_iff.mpr ⟨mW, mR, hu0, hdj0, hW0, rfl⟩
  obtain ⟨hInpR, hRevR⟩ := hRro mR hRm
  rcases hInpR with ⟨_, segsPtr, _, _, lSgP, lNSg, _, hSArrR⟩
  have hS64 : segs.length < 2 ^ 64 := by have := hSArrR.1; omega
  have ⟨hf64, _, htnr, _, _, _, _, _, lfR, lqR, ltnR, _, _, _, _, _⟩ := hRevR
  have lSg := loadVal_sep_right_pp hmEq0 lSgP; have lNS := loadVal_sep_right_pp hmEq0 lNSg
  have lf := loadVal_sep_right_pp hmEq0 lfR; have lq := loadVal_sep_right_pp hmEq0 lqR
  have ltn := loadVal_sep_right_pp hmEq0 ltnR
  have hfN := bv64_ofNat_toNat_pp hf64; have hNSN := bv64_ofNat_toNat_pp hS64
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h0r : profProdInI64Range 0 := by unfold profProdInI64Range; omega
  have h1r : profProdInI64Range 1 := by unfold profProdInI64Range; omega
  rcases hInpWf with ⟨_, _, _, _, hSMax, hPart, hLpAll⟩
  have hSegWfAll : OpaqueProp (∀ i (hi : i < segs.length), ProfSegWf 1 (segs[i]'hi)) := ⟨by
    intro i hi
    obtain ⟨l, hl, j, hj, hsi⟩ :=
      profLoopsPartition_locate loops 0 segs.length hPart i (by omega) hi
    have hw := ((hLpAll l hl).2.2.2.2.2.2.2.2.1 j hj).1
    rw [← hsi, list_getD_eq_pp segs i hi] at hw; exact hw⟩
  clear hLpAll
  have hStLe : nSt ≤ 5 := by
    dsimp only [nSt]; unfold profRevNumStations profRevNumSectors; rcases hRevWf with ⟨hf, h0⟩
    by_cases h1 : rev.full360 = 1
    · simp [h1]
    · have := h0 (by omega); simp [h1]; split <;> omega
  have hTotBnd : totV ≤ 5 * segs.length := (profRevPrefix_bounds_pp segs rev hRevWf segs.length).1
  unfold profMaxSegs at hSMax
  unfold Func.wp brep_prof_revolve_emit_verts_body
  fstep_loads2 lSg lNS =>
  apply wp_join_group (ts := [i64])
    (P := fun (nStBv, ()) m1 => m = m1 ∧ nStBv = BitVec.ofNat 64 nSt)
  rotate_left
  · intro Js hJs
    dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, lift2]
    refine ⟨_, lf, ?_, ?_⟩
    · intro hc0
      have hf0 : rev.full360 = 0 := by
        have h := congrArg BitVec.toNat (of_decide_eq_true hc0); rwa [hfN] at h
      refine ⟨_, lq, fun Jt hJt => ⟨_, ltn, ?_, ?_⟩⟩
      · intro hc1; apply hJt.1; apply hJs; dsimp only [Arg.val, Prod.fst]
        have hpos := (bv64_ofInt_slt_true_iff_pp h0r htnr).mp hc1
        refine ⟨rfl, ?_⟩; change _ + BitVec.ofNat 64 1 + BitVec.ofNat 64 1 = _
        rw [bv64_add_eq_ofNat_pp, bv64_add_eq_ofNat_pp]
        simp [nSt, profRevNumStations, profRevNumSectors, hf0, hpos]
      · intro hc1; apply hJt.1; apply hJs; dsimp only [Arg.val, Prod.fst]
        have hle := (bv64_ofInt_slt_false_iff_pp h0r htnr).mp hc1
        refine ⟨rfl, ?_⟩; change _ + BitVec.ofNat 64 1 = _; rw [bv64_add_eq_ofNat_pp]
        simp [nSt, profRevNumStations, profRevNumSectors, hf0, show ¬ (0 < rev.tNum) by omega]
    · intro hc0; apply hJs
      have hf1 : rev.full360 = 1 := by
        have hne : rev.full360 ≠ 0 := fun h => of_decide_eq_false hc0 (by simp [h])
        have := hRevWf.1; omega
      exact ⟨rfl, by simp [nSt, profRevNumStations, hf1]⟩
  rintro _Js ⟨nStBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
  sym =>
    fsteps_nogrp; ftactic =>
    floop_inv
      (inv := fun (vCurBv, sBv, ()) ml => sBv.toNat ≤ segs.length ∧
        vCurBv = BitVec.ofNat 64 (profRevVertPrefix nSt segs sBv.toNat) ∧
        (ProfVert3ArrayAt vertsPtr ((segs.take sBv.toNat).flatMap (profRevSegVerts rev)) ⋆
         ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * profRevVertPrefix nSt segs sBv.toNat))
           (totV - profRevVertPrefix nSt segs sBv.toNat) ⋆ Eq mR) ml)
      (μ := fun (_, sBv, ()) => segs.length - sBv.toNat)
    · fjump; refine ⟨by omega, by rw [h0N]; rfl, ?_⟩
      rw [h0N]; simp only [List.take_zero, List.flatMap_nil, profRevVertPrefix, Nat.mul_zero,
        BitVec.add_zero, Nat.sub_zero, ProfVert3ArrayAt, emp_sep]; exact hmEq0
    · rename_i ml ih hsLe hvCurEq hInvM
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hsLt : sBv.toNat < segs.length := by omega
            let curS := segs[sBv.toNat]'hsLt
            have hCurD : segs.getD sBv.toNat default = curS := list_getD_eq_pp segs _ hsLt
            have hCurWf := hSegWfAll.val sBv.toNat hsLt
            have hEqML : ((ProfVert3ArrayAt vertsPtr
                ((segs.take sBv.toNat).flatMap (profRevSegVerts rev)) ⋆
              ProfVert3Slots (vertsPtr +
                  BitVec.ofNat 64 (32 * profRevVertPrefix nSt segs sBv.toNat))
                (totV - profRevVertPrefix nSt segs sBv.toNat)) ⋆ Eq mR) ml := by fperm hInvM
            rcases segRoArr_at_bv_pp (profSegRoArr_lift_eq hEqML hSArrR) sBv hsLt with
              ⟨_, hx0r, hy0r, _, _, _, _, _, _, lx0, ly0, _, _, _, _, _⟩
            have hPreLen := profRevVerts_take_len_pp segs rev sBv.toNat hsLe
            have hMono :=
              (profRevPrefix_mono_pp nSt segs (by omega : sBv.toNat + 1 ≤ segs.length)).1
            have hVcN : vCurBv.toNat = profRevVertPrefix nSt segs sBv.toNat := by
              rw [hvCurEq]; exact bv64_ofNat_toNat_pp (by
                have := (profRevPrefix_mono_pp nSt segs hsLe).1; omega)
            have hs1N := bv64_add1_toNat_pp (x := sBv) (by omega)
            fstep_loads2 lx0 ly0 =>
            apply wp_join_group (ts := [i64]) (P := fun (vc', ()) ml' =>
              vc' = BitVec.ofNat 64 (profRevVertPrefix nSt segs (sBv.toNat + 1)) ∧
              (ProfVert3ArrayAt vertsPtr
                ((segs.take (sBv.toNat + 1)).flatMap (profRevSegVerts rev)) ⋆
               ProfVert3Slots (vertsPtr + BitVec.ofNat 64
                (32 * profRevVertPrefix nSt segs (sBv.toNat + 1)))
                (totV - profRevVertPrefix nSt segs (sBv.toNat + 1)) ⋆ Eq mR) ml')
            rotate_left
            · intro Jv hJv; sym =>
                fsteps_nogrp
                · ftactic =>
                    have hx0z := (bv64_ofInt_eq_zero_iff_pp hx0r).mp (by assumption)
                    have hStep : profRevVertPrefix nSt segs (sBv.toNat + 1) =
                        profRevVertPrefix nSt segs sBv.toNat + 1 := by
                      simp only [profRevVertPrefix, hCurD, profRevVertStride, curS, hx0z, ite_true]
                    obtain ⟨v0, v1, v2, v3, hmV⟩ := vert3_append_raw (base := vertsPtr)
                      (p := vertsPtr + vCurBv * (32 : BitVec 64))
                      (xs := (segs.take sBv.toNat).flatMap (profRevSegVerts rev))
                      (rem := totV - profRevVertPrefix nSt segs sBv.toNat) (by omega)
                      (by rw [hPreLen, bv64_idx32_pp _ _ _ hVcN]) 0#64 0#64
                      (BitVec.ofInt 64 curS.y0) 1#64 ⟨0, 0, curS.y0, 1⟩ ⟨h0r, h0r, hy0r, h1r⟩ rfl
                      (by rw [hPreLen]; exact hInvM)
                    fstep_store4 v0 v1 v2 v3 =>
                    refine wp_let_mem hmV fun m2 hmV => ?_
                    sym => fsteps_nogrp; ftactic =>
                      refine ⟨by rw [hvCurEq, hStep]; exact bv64_add_eq_ofNat_pp _ 1, ?_⟩
                      have hSV : profRevSegVerts rev curS = [⟨0, 0, curS.y0, 1⟩] := by
                        unfold profRevSegVerts; simp [curS, hx0z]
                      rw [List.take_succ_eq_append_getElem hsLt, List.flatMap_append,
                        List.flatMap_cons, List.flatMap_nil, List.append_nil, hStep,
                        show segs[sBv.toNat]'hsLt = curS from rfl, hSV]
                      rw [hPreLen, show totV - profRevVertPrefix nSt segs sBv.toNat - 1 =
                        totV - (profRevVertPrefix nSt segs sBv.toNat + 1) by omega] at hmV
                      exact hmV
                · ftactic =>
                    have hx0Ne : curS.x0 ≠ 0 := fun h =>
                      (by assumption : BitVec.ofInt 64 curS.x0 ≠ 0#64)
                        ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
                    have hStep : profRevVertPrefix nSt segs (sBv.toNat + 1) =
                        profRevVertPrefix nSt segs sBv.toNat + nSt := by
                      simp only [profRevVertPrefix, hCurD, profRevVertStride, hx0Ne, ite_false]
                    let vBase :=
                      vertsPtr + BitVec.ofNat 64 (32 * profRevVertPrefix nSt segs sBv.toNat)
                    let RemK := Hold (ProfVert3ArrayAt vertsPtr
                        ((segs.take sBv.toNat).flatMap (profRevSegVerts rev)) ⋆
                      ProfVert3Slots (vertsPtr + BitVec.ofNat 64
                        (32 * (profRevVertPrefix nSt segs sBv.toNat + nSt)))
                        (totV - (profRevVertPrefix nSt segs sBv.toNat + nSt)) ⋆ Eq mR)
                    have hmK0 :
                        (ProfVert3ArrayAt vBase [] ⋆ ProfVert3Slots vBase nSt ⋆ RemK) ml := by
                      rw [show totV - profRevVertPrefix nSt segs sBv.toNat =
                        nSt + (totV - (profRevVertPrefix nSt segs sBv.toNat + nSt)) by omega,
                        profVert3Slots_split, bv64_ptr_shift_pp] at hInvM
                      simp only [ProfVert3ArrayAt, emp_sep, RemK, Hold, vBase]
                      exact Eq.mp (congrFun (by sep_perm!) ml) hInvM
                    sym =>
                      fsteps_nogrp; ftactic =>
                      floop_inv
                        (inv := fun (kBv, ()) ml2 => kBv.toNat ≤ nSt ∧
                          (ProfVert3ArrayAt vBase ((List.range kBv.toNat).map fun i =>
                            profRevStationVert rev i curS.x0 curS.y0) ⋆
                           ProfVert3Slots (vBase + BitVec.ofNat 64 (32 * kBv.toNat))
                            (nSt - kBv.toNat) ⋆ RemK) ml2)
                        (μ := fun (kBv, ()) => nSt - kBv.toNat)
                      · fjump; exact ⟨by omega, by rw [h0N]; simp only [List.range_zero,
                          List.map_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; exact hmK0⟩
                      · rename_i ml2 ih2 hkLe hInvK
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hkLt : kBv.toNat < nSt := by
                                have hStN : (BitVec.ofNat 64 nSt).toNat = nSt :=
                                  bv64_ofNat_toNat_pp (by omega)
                                omega
                              have hAddN : (vCurBv + kBv).toNat =
                                  profRevVertPrefix nSt segs sBv.toNat + kBv.toNat := by
                                rw [bv64_add_toNat_pp (by omega), hVcN]
                              have hSlotK : (ProfVert3Slot
                                  (vertsPtr + (vCurBv + kBv) * (32 : BitVec 64)) ⋆
                                  Hold (ProfVert3ArrayAt vBase ((List.range kBv.toNat).map
                                    fun i => profRevStationVert rev i curS.x0 curS.y0) ⋆
                                   ProfVert3Slots (vBase + BitVec.ofNat 64 (32 * (kBv.toNat + 1)))
                                    (nSt - (kBv.toNat + 1)) ⋆ RemK)) ml2 := by
                                rw [show nSt - kBv.toNat = 1 + (nSt - (kBv.toNat + 1)) by omega,
                                  profVert3Slots_split] at hInvK
                                simp only [ProfVert3Slots, sep_emp, Hold] at hInvK ⊢
                                rw [bv64_idx32_pp _ _ _ hAddN, ← bv64_ptr_shift_pp]
                                rw [bv64_ptr_shift_pp vBase] at hInvK
                                exact Eq.mp (congrFun (by sep_perm!) ml2) hInvK
                              apply wp_call_of_spec; apply hStXy
                              dsimp only [vals, Arg.val, lift2, brepProfRevolveStationXySpec]
                              refine ⟨rev, _, hRevWf, hkLt,
                                by rw [bv64_ofInt_toInt_pp hx0r]
                                   exact (hCurWf.2.2.2.2.2.2.2.2.1 rfl).1,
                                by rw [bv64_ofInt_toInt_pp hx0r]; exact hCurWf.2.1.2,
                                by rw [bv64_ofInt_toInt_pp hy0r]; exact hCurWf.2.2.1,
                                hSlotK, fun mH hH => by
                                  dsimp only [RemK] at hH; unfold Hold at hH
                                  exact profRevolveParamsRo_lift_eq (sep_pull_right_eq hH) hRevR,
                                fun ml3 hml3 => ?_⟩
                              have hk1N := bv64_add1_toNat_pp (x := kBv) (by omega)
                              sym =>
                                fsteps_nogrp
                                · ftactic => omega
                                · ftactic =>
                                    refine ⟨by omega, ?_⟩; rw [hk1N]
                                    rw [bv64_idx32_pp _ _ _ hAddN, ← bv64_ptr_shift_pp,
                                      bv64_ofInt_toInt_pp hx0r, bv64_ofInt_toInt_pp hy0r] at hml3
                                    rw [list_range_succ_map_pp, profVert3ArrayAt_append,
                                      List.length_map, List.length_range]
                                    simp only [ProfVert3ArrayAt, sep_emp]; unfold Hold at hml3
                                    exact Eq.mp (congrFun (by sep_perm!) ml3) hml3
                          · ftactic =>
                              have hkEnd : kBv.toNat = nSt := by
                                have hStN : (BitVec.ofNat 64 nSt).toNat = nSt :=
                                  bv64_ofNat_toNat_pp (by omega)
                                omega
                              rw [hkEnd, Nat.sub_self] at hInvK
                              simp only [ProfVert3Slots, sep_emp, RemK, Hold] at hInvK
                              refine ⟨by rw [hvCurEq, hStep]; exact bv64_add_eq_ofNat_pp _ _, ?_⟩
                              have hSV : profRevSegVerts rev curS =
                                  (List.range nSt).map (fun i =>
                                    profRevStationVert rev i curS.x0 curS.y0) := by
                                unfold profRevSegVerts; simp [hx0Ne]; rfl
                              rw [List.take_succ_eq_append_getElem hsLt, List.flatMap_append,
                                List.flatMap_cons, List.flatMap_nil, List.append_nil,
                                profVert3ArrayAt_append, hPreLen, hStep,
                                show segs[sBv.toNat]'hsLt = curS from rfl, hSV]
                              exact Eq.mp (congrFun (by sep_perm!) ml2) hInvK
            rintro _Jv ⟨vc', ⟨⟩⟩ ml' ⟨hvc', hInv'⟩
            sym =>
              fsteps_nogrp
              · ftactic => omega
              · ftactic => rw [hs1N]; exact ⟨by omega, hvc', hInv'⟩
        · ftactic =>
            have hsEnd : sBv.toNat = segs.length := by omega
            rw [hsEnd] at hvCurEq hInvM; subst hvCurEq; dsimp only [totV] at hInvM
            simp only [List.take_length, Nat.sub_self, ProfVert3Slots, sep_emp] at hInvM
            exact hQ ml (sep_eq_to_pred_pp hRm hInvM)
private theorem profRevEndCapSurf_inRange {rev : ProfRevolveParamsModel}
    (hWf : ProfRevolveParamsWf rev) (hf0 : rev.full360 = 0) (hc1 : rev.cap1Tag < 2 ^ 64) :
    let sf := profRevEndCapSurf rev
    sf.kind < 2 ^ 64 ∧ profProdInI64Range sf.p0 ∧ profProdInI64Range sf.p1 ∧
    profProdInI64Range sf.p2 ∧ profProdInI64Range sf.p3 ∧ profProdInI64Range sf.orient ∧
    sf.tag0 < 2 ^ 64 ∧ sf.tag1 < 2 ^ 64 := by
  have h0 := hWf.2 hf0; have hD0 : 0 ≤ rev.tDen * rev.tDen := Int.mul_nonneg (by omega) (by omega)
  have hN0 : 0 ≤ rev.tNum * rev.tNum := Int.mul_nonneg (by omega) (by omega)
  have hSq : rev.tDen * rev.tDen ≤ 16384 * 16384 := by
    unfold profCayleyDenBound at h0; exact Int.mul_le_mul h0.2.2.1 h0.2.2.1 (by omega) (by omega)
  have hSqN : rev.tNum * rev.tNum ≤ 16384 * 16384 := by
    unfold profCayleyDenBound at h0
    exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have h2NT : 2 * rev.tNum * rev.tDen ≤ 2 * 16384 * 16384 := by
    have h1 : rev.tNum * rev.tDen ≤ 16384 * 16384 := by
      unfold profCayleyDenBound at h0
      exact Int.mul_le_mul (by omega) h0.2.2.1 (by omega) (by omega)
    rw [Int.mul_assoc]; omega
  have h2NT0 : 0 ≤ 2 * rev.tNum * rev.tDen :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) h0.2.2.2.1) (by omega)
  rcases rev with ⟨f360, qq, tn, td, c0, c1, p0, p1⟩
  dsimp only at hWf hf0 hc1 h0 hD0 hN0 hSq hSqN h2NT h2NT0 ⊢
  unfold profRevEndCapSurf profSurfPlane profTagCap1 profProdInI64Range; dsimp only
  by_cases htn : 0 < tn <;> simp only [htn, ite_true, ite_false, profRevEndTrig] <;>
    (rcases qq with _ | _ | _ | _ <;> simp only [] <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, hc1⟩)
public theorem brep_prof_revolve_emit_cap_surfs_wp (Γ : Env) :
    ∀ xs m Q X, brepProfRevolveEmitCapSurfsSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_emit_cap_surfs.body xs m Q X := by
  dsimp [brep_prof_revolve_emit_cap_surfs]
  rintro ⟨revPtr, bufsPtr, nLoopsBv, mBv, ⟨⟩⟩ m Q X
    ⟨rev, vertsPtr, surfsPtr, facesPtr, hesPtr, vCap, sCap, fCap, hCap, R,
     hRevWf, hf0, hm0, hRro, hQ⟩
  obtain ⟨mW, mR, hu0, hdj0, hW0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : ((ProfSurfSlots surfsPtr 2 ⋆ ProfFaceSlots facesPtr 2) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mW, mR, hu0, hdj0, hW0, rfl⟩
  obtain ⟨hRevR, hBufsR⟩ := hRro mR hRm
  rcases hRevR with ⟨_, hq64, htnr, htdr, hc064, hc164, _, _, _, lqR, ltnR, ltdR, lc0R, lc1R, _, _⟩
  rcases hBufsR with ⟨_, _, _, _, _, _, lspR, _, lfpR, _, _, _⟩
  have hParWf := hRevWf.2 hf0; let nSec := profRevNumSectors rev
  have lsp := loadVal_sep_right_pp hmEq0 lspR; have lfp := loadVal_sep_right_pp hmEq0 lfpR
  have lq := loadVal_sep_right_pp hmEq0 lqR; have ltn := loadVal_sep_right_pp hmEq0 ltnR
  have ltd := loadVal_sep_right_pp hmEq0 ltdR; have hqN := bv64_ofNat_toNat_pp hq64
  have h0r : profProdInI64Range 0 := by unfold profProdInI64Range; omega
  have hS0Ptr : surfsPtr + (0 : BitVec 64) * (64 : BitVec 64) = surfsPtr := by simp
  have hS1Ptr : surfsPtr + (1 : BitVec 64) * (64 : BitVec 64) = surfsPtr + 64#64 := by simp
  have hF0Ptr : facesPtr + (0 : BitVec 64) * (32 : BitVec 64) = facesPtr := by simp
  have hF1Ptr : facesPtr + (1 : BitVec 64) * (32 : BitVec 64) = facesPtr + 32#64 := by simp
  have hmSpl : (ProfSurfSlot surfsPtr ⋆ ProfSurfSlot (surfsPtr + 64#64) ⋆
      ProfFaceSlot facesPtr ⋆ ProfFaceSlot (facesPtr + 32#64) ⋆ Eq mR) m := by
    simp only [ProfSurfSlots, ProfFaceSlots, sep_emp] at hmEq0
    exact Eq.mp (congrFun (by sep_perm!) m) hmEq0
  unfold Func.wp brep_prof_revolve_emit_cap_surfs_body
  fstep_loads5 lsp lfp lq ltn ltd =>
  apply wp_join_group (ts := [i64])
    (P := fun (nSecBv, ()) m1 => m = m1 ∧ nSecBv = BitVec.ofNat 64 nSec)
  rotate_left
  · intro Jns hJns
    dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, lift2]; constructor
    · intro hc1; apply hJns; have hpos := (bv64_ofInt_slt_true_iff_pp h0r htnr).mp hc1
      refine ⟨rfl, ?_⟩; change _ + BitVec.ofNat 64 1 = _; rw [bv64_add_eq_ofNat_pp]
      simp [nSec, profRevNumSectors, hf0, hpos]
    · intro hc1; apply hJns; have hle := (bv64_ofInt_slt_false_iff_pp h0r htnr).mp hc1
      exact ⟨rfl, by simp [nSec, profRevNumSectors, hf0, show ¬ (0 < rev.tNum) by omega]⟩
  rintro _Jns ⟨nSecBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
  let sf0 := profRevStartCapSurf rev
  have hSf0R : sf0.kind < 2 ^ 64 ∧ profProdInI64Range sf0.p0 ∧ profProdInI64Range sf0.p1 ∧
      profProdInI64Range sf0.p2 ∧ profProdInI64Range sf0.p3 ∧ profProdInI64Range sf0.orient ∧
      sf0.tag0 < 2 ^ 64 ∧ sf0.tag1 < 2 ^ 64 := by
    dsimp only [sf0, profRevStartCapSurf, profSurfPlane, profTagCap0, profProdInI64Range]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, hc064⟩
  obtain ⟨s00, s01, s02, s03, s04, s05, s06, s07, ⟨P07, hP07⟩, hmS0⟩ :=
    surf_store_raw (p := surfsPtr + (0 : BitVec 64) * (64 : BitVec 64))
      1#64 0#64 (-1#64) 0#64 0#64 1#64 0#64 (BitVec.ofNat 64 rev.cap0Tag)
      (profRevStartCapSurf rev) hSf0R rfl (by rw [hS0Ptr]; fperm hmSpl)
  have lc0Mid := loadVal_sep_right_pp (Eq.mp (congrFun (by sep_perm!) _) hP07 : (_ ⋆ Eq mR) _) lc0R
  fstep_store8_l7 s00 s01 s02 s03 s04 s05 s06 lc0Mid s07 =>
  refine wp_let_mem hmS0 fun mS0 hmS0 => ?_
  let endPair := if 0 < rev.tNum then ((profRevEndTrig rev).1, (profRevEndTrig rev).2.1)
    else match rev.qQuads with | 1 => (0, 1) | 2 => (-1, 0) | _ => (0, -1)
  sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64, i64]) (P := fun (rcBv, rsBv, ()) m2 => mS0 = m2 ∧
    rcBv = BitVec.ofInt 64 endPair.1 ∧ rsBv = BitVec.ofInt 64 endPair.2)
  rotate_left
  · intro Jtr hJtr
    have hcnEq : BitVec.ofInt 64 rev.tDen * BitVec.ofInt 64 rev.tDen -
        BitVec.ofInt 64 rev.tNum * BitVec.ofInt 64 rev.tNum =
        BitVec.ofInt 64 (rev.tDen * rev.tDen - rev.tNum * rev.tNum) := by
      rw [bv64_ofInt_mul_pp, bv64_ofInt_mul_pp, bv64_ofInt_sub_pp]
    have hsnEq : (2 : BitVec 64) * BitVec.ofInt 64 rev.tNum * BitVec.ofInt 64 rev.tDen =
        BitVec.ofInt 64 (2 * rev.tNum * rev.tDen) := by
      change BitVec.ofInt 64 2 * BitVec.ofInt 64 rev.tNum * BitVec.ofInt 64 rev.tDen = _
      rw [bv64_ofInt_mul_pp, bv64_ofInt_mul_pp]
    have hqEq : ∀ k < 4, BitVec.ofNat 64 rev.qQuads = BitVec.ofNat 64 k → rev.qQuads = k :=
      fun k hk h => by
        have := congrArg BitVec.toNat h; rwa [hqN, bv64_ofNat_toNat_pp (by omega)] at this
    have hqNe : ∀ k < 4, BitVec.ofNat 64 rev.qQuads ≠ BitVec.ofNat 64 k → rev.qQuads ≠ k :=
      fun _ _ hne h => hne (by simp [h])
    sym =>
      fsteps
      · ftactic =>
          have hpos := (bv64_ofInt_slt_true_iff_pp h0r htnr).mp (by assumption)
          have hq0 := hqEq 0 (by omega) (by assumption)
          exact ⟨rfl, by simp only [endPair, hpos, ite_true, profRevEndTrig, hq0]; exact hcnEq,
                      by simp only [endPair, hpos, ite_true, profRevEndTrig, hq0]; exact hsnEq⟩
      · ftactic =>
          have hpos := (bv64_ofInt_slt_true_iff_pp h0r htnr).mp (by assumption)
          have hq1 := hqEq 1 (by omega) (by assumption)
          exact ⟨rfl,
            by simp only [endPair, hpos, ite_true, profRevEndTrig, hq1]
               rw [hsnEq, bv64_neg_ofInt_pp],
            by simp only [endPair, hpos, ite_true, profRevEndTrig, hq1]; exact hcnEq⟩
      · ftactic =>
          have hpos := (bv64_ofInt_slt_true_iff_pp h0r htnr).mp (by assumption)
          have hq2 := hqEq 2 (by omega) (by assumption)
          exact ⟨rfl,
            by simp only [endPair, hpos, ite_true, profRevEndTrig, hq2]
               rw [hcnEq, bv64_neg_ofInt_pp],
            by simp only [endPair, hpos, ite_true, profRevEndTrig, hq2]
               rw [hsnEq, bv64_neg_ofInt_pp]⟩
      · ftactic =>
          have hpos := (bv64_ofInt_slt_true_iff_pp h0r htnr).mp (by assumption)
          have hn0 := hqNe 0 (by omega) (by assumption)
          have hn1 := hqNe 1 (by omega) (by assumption)
          have hn2 := hqNe 2 (by omega) (by assumption)
          have hq3 : rev.qQuads = 3 := by omega
          exact ⟨rfl,
            by simp only [endPair, hpos, ite_true, profRevEndTrig, hq3]; exact hsnEq,
            by simp only [endPair, hpos, ite_true, profRevEndTrig, hq3]
               rw [hcnEq, bv64_neg_ofInt_pp]⟩
      · ftactic =>
          have hle := (bv64_ofInt_slt_false_iff_pp h0r htnr).mp (by assumption)
          have hq1 := hqEq 1 (by omega) (by assumption)
          exact ⟨rfl, by simp [endPair, show ¬ (0 < rev.tNum) by omega, hq1],
                      by simp [endPair, show ¬ (0 < rev.tNum) by omega, hq1]⟩
      · ftactic =>
          have hle := (bv64_ofInt_slt_false_iff_pp h0r htnr).mp (by assumption)
          have hq2 := hqEq 2 (by omega) (by assumption)
          exact ⟨rfl, by simp [endPair, show ¬ (0 < rev.tNum) by omega, hq2],
                      by simp [endPair, show ¬ (0 < rev.tNum) by omega, hq2]⟩
      · ftactic =>
          have hle := (bv64_ofInt_slt_false_iff_pp h0r htnr).mp (by assumption)
          have hn1 := hqNe 1 (by omega) (by assumption)
          have hn2 := hqNe 2 (by omega) (by assumption)
          have hq3 : rev.qQuads = 3 := by omega
          exact ⟨rfl, by simp [endPair, show ¬ (0 < rev.tNum) by omega, hq3],
                      by simp [endPair, show ¬ (0 < rev.tNum) by omega, hq3]⟩
  rintro _Jtr ⟨rcBv, rsBv, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl⟩
  have hSf1R := profRevEndCapSurf_inRange hRevWf hf0 hc164
  have hEndEq : profRevEndCapSurf rev =
      ⟨profSurfPlane, -endPair.2, endPair.1, 0, 0, 1, profTagCap1, rev.cap1Tag⟩ := by
    dsimp only [endPair]; unfold profRevEndCapSurf; by_cases htn : 0 < rev.tNum
    · simp only [htn, ite_true]
    · simp only [htn, ite_false]; rcases rev.qQuads with _ | _ | _ | _ <;> rfl
  obtain ⟨s10, s11, s12, s13, s14, s15, s16, s17, ⟨P17, hP17⟩, hmS1⟩ :=
    surf_store_raw (p := surfsPtr + (1 : BitVec 64) * (64 : BitVec 64))
      1#64 (-(BitVec.ofInt 64 endPair.2)) (BitVec.ofInt 64 endPair.1) 0#64 0#64 1#64 1#64
      (BitVec.ofNat 64 rev.cap1Tag) (profRevEndCapSurf rev) hSf1R
      (by rw [hEndEq]; dsimp only; rw [bv64_neg_ofInt_pp]; rfl) (by rw [hS1Ptr]; fperm hmS0)
  have lc1Mid := loadVal_sep_right_pp (Eq.mp (congrFun (by sep_perm!) _) hP17 : (_ ⋆ Eq mR) _) lc1R
  fstep_store8_l7 s10 s11 s12 s13 s14 s15 s16 lc1Mid s17 =>
  refine wp_let_mem hmS1 fun mS1 hmS1 => ?_
  obtain ⟨f00, f01, f02, f03, hmF0⟩ := face_store_raw
    (p := facesPtr + (0 : BitVec 64) * (32 : BitVec 64)) 0#64 0#64 nLoopsBv 0#64
    ⟨0, 0, nLoopsBv.toNat, profPackOriginTag profTagCap0 0 0⟩
    ⟨Nat.two_pow_pos 64, Nat.two_pow_pos 64, nLoopsBv.isLt,
      profPackOriginTag_cap_lt64 profTagCap0 (by decide)⟩
    (by rw [bv64_ofNat_toNat_eq_pp nLoopsBv]; rfl) (by rw [hF0Ptr]; fperm hmS1)
  fstep_store4 f00 f01 f02 f03 =>
  refine wp_let_mem hmF0 fun mF0 hmF0 => ?_
  obtain ⟨f10, f11, f12, f13, hmF1⟩ := face_store_raw
    (p := facesPtr + (1 : BitVec 64) * (32 : BitVec 64)) 1#64 mBv nLoopsBv
    ((1 : BitVec 64) <<< (48 : BitVec 64))
    ⟨1, mBv.toNat, nLoopsBv.toNat, profPackOriginTag profTagCap1 0 0⟩
    ⟨by show 1 < 2 ^ 64; omega, mBv.isLt, nLoopsBv.isLt,
      profPackOriginTag_cap_lt64 profTagCap1 (by decide)⟩
    (by rw [bv64_ofNat_toNat_eq_pp mBv, bv64_ofNat_toNat_eq_pp nLoopsBv]; rfl)
    (by rw [hF1Ptr]; fperm hmF0)
  fstep_store4 f10 f11 f12 f13 =>
  refine wp_let_mem hmF1 fun mF1 hmF1 => ?_
  rw [hS0Ptr, hS1Ptr, hF0Ptr, hF1Ptr] at hmF1
  sym => fsteps_nogrp; ftactic =>
    simp only [ProfSurfArrayAt, ProfFaceArrayAt, sep_emp]
    exact sep_eq_to_pred_pp hRm (Eq.mp (congrFun (by sep_perm!) mF1) hmF1)
private theorem bv64_unpack32_pp (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 64 (a * 2 ^ 32 + b) >>> (32 : BitVec 64) = BitVec.ofNat 64 a ∧
    BitVec.ofNat 64 (a * 2 ^ 32 + b) &&& (4294967295 : BitVec 64) = BitVec.ofNat 64 b :=
  ⟨by rw [show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, bv64_ushr_eq (by omega) (by omega)]
      congr 1; omega,
   by rw [show (4294967295 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl,
        bv64_and_mask_eq (by omega) (by omega)]; congr 1; omega⟩
private theorem bv64_hb_add_pp {x : BitVec 64} {k : Nat} :
    x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x.toNat + k) := by
  have h := bv64_add_eq_ofNat_pp x.toNat k; rw [bv64_ofNat_toNat_eq_pp] at h; exact h
private theorem bv64_he_ptr_off {hesPtr hbaseBv : BitVec 64} {k : Nat}
    (hk : hbaseBv.toNat + k < 2 ^ 64) :
    hesPtr + (hbaseBv + BitVec.ofNat 64 k) * (64 : BitVec 64) =
      hesPtr + hbaseBv * (64 : BitVec 64) + BitVec.ofNat 64 (64 * k) := by
  have hAdd : (hbaseBv + BitVec.ofNat 64 k).toNat = hbaseBv.toNat + k := by
    rw [bv64_hb_add_pp, bv64_ofNat_toNat_pp hk]
  rw [bv64_idx64_pp _ _ hbaseBv.toNat rfl, bv64_idx64_pp _ _ _ hAdd, bv64_ptr_shift_pp]
private theorem bv64_unpack_bits_pp {pk s w : Nat} (hpk : pk < 2 ^ 64) (hs : s < 64)
    (hw : w ≤ 64) :
    (BitVec.ofNat 64 pk >>> BitVec.ofNat 64 s) &&& BitVec.ofNat 64 (2 ^ w - 1) =
      BitVec.ofNat 64 ((pk / 2 ^ s) % 2 ^ w) := by
  rw [bv64_ushr_eq hpk hs, bv64_and_mask_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpk) hw]
public theorem brep_prof_revolve_write_band_tri_wp (Γ : Env) :
    ∀ xs m Q X, brepProfRevolveWriteBandTriSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_write_band_tri.body xs m Q X := by
  dsimp [brep_prof_revolve_write_band_tri]
  rintro ⟨hesPtr, hbaseBv, v01Bv, v2FidBv, tw01Bv, tw2FlBv, ⟨⟩⟩ m Q X
    ⟨v0, v1, v2, fid, tw0, tw1, tw2, fl0, fl1, fl2, R, hHb, hv0, hv1, hv2, hfid, htw0, htw1, htw2,
     hf0, hf1, hf2, hv01, hv2f, htw01, htw2f, hm0, hQ⟩
  subst hv01 hv2f htw01 htw2f
  have ⟨huV0, huV1⟩ := bv64_unpack32_pp v0 v1 hv0 hv1
  have ⟨huV2, huFid⟩ := bv64_unpack32_pp v2 fid hv2 hfid
  have ⟨huTw0, huTw1⟩ := bv64_unpack32_pp tw0 tw1 htw0 htw1
  let pk := tw2 * 2 ^ 32 + fl0 * 256 + fl1 * 16 + fl2
  have hPkLt : pk < 2 ^ 64 := by dsimp only [pk]; omega
  have huTw2 : BitVec.ofNat 64 pk >>> (32 : BitVec 64) = BitVec.ofNat 64 tw2 := by
    rw [show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, bv64_ushr_eq hPkLt (by omega)]
    congr 1; dsimp only [pk]; omega
  have huFl0 : (BitVec.ofNat 64 pk >>> (8 : BitVec 64)) &&& (15 : BitVec 64) =
      BitVec.ofNat 64 fl0 := by
    have h := bv64_unpack_bits_pp hPkLt (s := 8) (w := 4) (by omega) (by omega)
    exact h.trans (congrArg _ (by dsimp only [pk]; omega))
  have huFl1 : (BitVec.ofNat 64 pk >>> (4 : BitVec 64)) &&& (15 : BitVec 64) =
      BitVec.ofNat 64 fl1 := by
    have h := bv64_unpack_bits_pp hPkLt (s := 4) (w := 4) (by omega) (by omega)
    exact h.trans (congrArg _ (by dsimp only [pk]; omega))
  have huFl2 : BitVec.ofNat 64 pk &&& (15 : BitVec 64) = BitVec.ofNat 64 fl2 :=
    (bv64_and_mask_eq hPkLt (w := 4) (by omega)).trans (congrArg _ (by dsimp only [pk]; omega))
  have hHb1 : hbaseBv + (1 : BitVec 64) = BitVec.ofNat 64 (hbaseBv.toNat + 1) := bv64_hb_add_pp
  have hHb2 : hbaseBv + (2 : BitVec 64) = BitVec.ofNat 64 (hbaseBv.toNat + 2) := bv64_hb_add_pp
  have hP1 : hesPtr + (hbaseBv + (1 : BitVec 64)) * (64 : BitVec 64) =
      hesPtr + hbaseBv * (64 : BitVec 64) + 64#64 := bv64_he_ptr_off (k := 1) (by omega)
  have hP2 : hesPtr + (hbaseBv + (2 : BitVec 64)) * (64 : BitVec 64) =
      hesPtr + hbaseBv * (64 : BitVec 64) + 64#64 + 64#64 := by
    change hesPtr + (hbaseBv + BitVec.ofNat 64 2) * (64 : BitVec 64) = _
    rw [bv64_he_ptr_off (k := 2) (by omega), BitVec.add_assoc (hesPtr + hbaseBv * 64)]; rfl
  let wV01 := BitVec.ofNat 64 (v0 * 2 ^ 32 + v1); let wV2f := BitVec.ofNat 64 (v2 * 2 ^ 32 + fid)
  let wTw01 := BitVec.ofNat 64 (tw0 * 2 ^ 32 + tw1); let wPk := BitVec.ofNat 64 pk
  simp only [ProfHeSlots, sep_emp] at hm0
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hm1⟩ := he_store_raw
    (p := hesPtr + hbaseBv * (64 : BitVec 64)) (wV01 >>> (32 : BitVec 64))
    (wV01 &&& (4294967295 : BitVec 64)) (wTw01 >>> (32 : BitVec 64)) (hbaseBv + (1 : BitVec 64))
    (hbaseBv + (2 : BitVec 64)) (wV2f &&& (4294967295 : BitVec 64)) 0#64
    ((wPk >>> (8 : BitVec 64)) &&& (15 : BitVec 64))
    ⟨v0, v1, tw0, hbaseBv.toNat + 1, hbaseBv.toNat + 2, fid, 0, fl0⟩
    (by dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩) (by rw [huV0, huV1, huTw0, hHb1, hHb2, huFid, huFl0]) (fperm% hm0)
  unfold Func.wp brep_prof_revolve_write_band_tri_body
  fstep_store8 a0 a1 a2 a3 a4 a5 a6 a7 =>
  refine wp_let_mem hm1 fun m1 hm1 => ?_
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hm2⟩ := he_store_raw
    (p := hesPtr + (hbaseBv + (1 : BitVec 64)) * (64 : BitVec 64))
    (wV01 &&& (4294967295 : BitVec 64)) (wV2f >>> (32 : BitVec 64))
    (wTw01 &&& (4294967295 : BitVec 64)) (hbaseBv + (2 : BitVec 64)) hbaseBv
    (wV2f &&& (4294967295 : BitVec 64)) 0#64 ((wPk >>> (4 : BitVec 64)) &&& (15 : BitVec 64))
    ⟨v1, v2, tw1, hbaseBv.toNat + 2, hbaseBv.toNat, fid, 0, fl1⟩
    (by dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩) (by rw [huV1, huV2, huTw1, hHb2, bv64_ofNat_toNat_eq_pp hbaseBv, huFid, huFl1])
    (by rw [hP1]; fperm hm1)
  fstep_store8 b0 b1 b2 b3 b4 b5 b6 b7 =>
  refine wp_let_mem hm2 fun m2 hm2 => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hm3⟩ := he_store_raw
    (p := hesPtr + (hbaseBv + (2 : BitVec 64)) * (64 : BitVec 64)) (wV2f >>> (32 : BitVec 64))
    (wV01 >>> (32 : BitVec 64)) (wPk >>> (32 : BitVec 64)) hbaseBv (hbaseBv + (1 : BitVec 64))
    (wV2f &&& (4294967295 : BitVec 64)) 0#64 (wPk &&& (15 : BitVec 64))
    ⟨v2, v0, tw2, hbaseBv.toNat, hbaseBv.toNat + 1, fid, 0, fl2⟩
    (by dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩) (by rw [huV2, huV0, huTw2, bv64_ofNat_toNat_eq_pp hbaseBv, hHb1, huFid, huFl2])
    (by rw [hP2]; fperm hm2)
  fstep_store8 c0 c1 c2 c3 c4 c5 c6 c7 =>
  refine wp_let_mem hm3 fun m3 hm3 => ?_
  rw [hP1, hP2] at hm3
  sym => fsteps_nogrp; ftactic => simp only [ProfHeArrayAt, sep_emp]; fperm hm3
public theorem brep_prof_revolve_write_band_quad_wp (Γ : Env) :
    ∀ xs m Q X, brepProfRevolveWriteBandQuadSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_write_band_quad.body xs m Q X := by
  dsimp [brep_prof_revolve_write_band_quad]
  rintro ⟨hesPtr, hbaseBv, ab0Bv, ba1Bv, twBrBv, twTlBv, ⟨⟩⟩ m Q X
    ⟨a0, b0, b1, a1, twB, twR, twT, twL, fid, arcFl, R, hHb, ha0, hb0, hb1, ha1, htwB, htwR, htwT,
     htwL, hfid, harc, hab0, hba1, htwBr, htwTl, hm0, hQ⟩
  subst hab0 hba1 htwBr htwTl
  have ⟨huA0, huB0⟩ := bv64_unpack32_pp a0 b0 ha0 hb0
  have ⟨huB1, huA1⟩ := bv64_unpack32_pp b1 a1 hb1 ha1
  have ⟨huTwB, huTwR⟩ := bv64_unpack32_pp twB twR htwB htwR
  let pk := twT * 2 ^ 42 + twL * 2 ^ 21 + fid * 2 + arcFl
  have hPkLt : pk < 2 ^ 64 := by dsimp only [pk]; omega
  have huTwT : (BitVec.ofNat 64 pk >>> (42 : BitVec 64)) &&& (2097151 : BitVec 64) =
      BitVec.ofNat 64 twT :=
    (bv64_unpack_bits_pp hPkLt (s := 42) (w := 21) (by omega) (by omega)).trans
      (congrArg _ (by dsimp only [pk]; omega))
  have huTwL : (BitVec.ofNat 64 pk >>> (21 : BitVec 64)) &&& (2097151 : BitVec 64) =
      BitVec.ofNat 64 twL :=
    (bv64_unpack_bits_pp hPkLt (s := 21) (w := 21) (by omega) (by omega)).trans
      (congrArg _ (by dsimp only [pk]; omega))
  have huFid : (BitVec.ofNat 64 pk >>> (1 : BitVec 64)) &&& (1048575 : BitVec 64) =
      BitVec.ofNat 64 fid :=
    (bv64_unpack_bits_pp hPkLt (s := 1) (w := 20) (by omega) (by omega)).trans
      (congrArg _ (by dsimp only [pk]; omega))
  have huArc : BitVec.ofNat 64 pk &&& (1 : BitVec 64) = BitVec.ofNat 64 arcFl :=
    (bv64_and_mask_eq hPkLt (w := 1) (by omega)).trans (congrArg _ (by dsimp only [pk]; omega))
  have hHb1 : hbaseBv + (1 : BitVec 64) = BitVec.ofNat 64 (hbaseBv.toNat + 1) := bv64_hb_add_pp
  have hHb2 : hbaseBv + (2 : BitVec 64) = BitVec.ofNat 64 (hbaseBv.toNat + 2) := bv64_hb_add_pp
  have hHb3 : hbaseBv + (3 : BitVec 64) = BitVec.ofNat 64 (hbaseBv.toNat + 3) := bv64_hb_add_pp
  have hP1 : hesPtr + (hbaseBv + (1 : BitVec 64)) * (64 : BitVec 64) =
      hesPtr + hbaseBv * (64 : BitVec 64) + 64#64 := bv64_he_ptr_off (k := 1) (by omega)
  have hP2 : hesPtr + (hbaseBv + (2 : BitVec 64)) * (64 : BitVec 64) =
      hesPtr + hbaseBv * (64 : BitVec 64) + 64#64 + 64#64 := by
    change hesPtr + (hbaseBv + BitVec.ofNat 64 2) * (64 : BitVec 64) = _
    rw [bv64_he_ptr_off (k := 2) (by omega), BitVec.add_assoc (hesPtr + hbaseBv * 64)]; rfl
  have hP3 : hesPtr + (hbaseBv + (3 : BitVec 64)) * (64 : BitVec 64) =
      hesPtr + hbaseBv * (64 : BitVec 64) + 64#64 + 64#64 + 64#64 := by
    change hesPtr + (hbaseBv + BitVec.ofNat 64 3) * (64 : BitVec 64) = _
    rw [bv64_he_ptr_off (k := 3) (by omega), BitVec.add_assoc (hesPtr + hbaseBv * 64),
      BitVec.add_assoc (hesPtr + hbaseBv * 64)]; rfl
  let wAb0 := BitVec.ofNat 64 (a0 * 2 ^ 32 + b0); let wBa1 := BitVec.ofNat 64 (b1 * 2 ^ 32 + a1)
  let wBr := BitVec.ofNat 64 (twB * 2 ^ 32 + twR); let wPk := BitVec.ofNat 64 pk
  simp only [ProfHeSlots, sep_emp] at hm0
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm1⟩ := he_store_raw
    (p := hesPtr + hbaseBv * (64 : BitVec 64)) (wAb0 >>> (32 : BitVec 64))
    (wAb0 &&& (4294967295 : BitVec 64)) (wBr >>> (32 : BitVec 64)) (hbaseBv + (1 : BitVec 64))
    (hbaseBv + (3 : BitVec 64)) ((wPk >>> (1 : BitVec 64)) &&& (1048575 : BitVec 64)) 0#64 2#64
    ⟨a0, b0, twB, hbaseBv.toNat + 1, hbaseBv.toNat + 3, fid, 0, profHeFlagSeam⟩
    (by dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by unfold profHeFlagSeam; omega⟩)
    (by rw [huA0, huB0, huTwB, hHb1, hHb3, huFid]; rfl) (fperm% hm0)
  unfold Func.wp brep_prof_revolve_write_band_quad_body
  fstep_store8 o0 o1 o2 o3 o4 o5 o6 o7 =>
  refine wp_let_mem hm1 fun m1 hm1 => ?_
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hm2⟩ := he_store_raw
    (p := hesPtr + (hbaseBv + (1 : BitVec 64)) * (64 : BitVec 64))
    (wAb0 &&& (4294967295 : BitVec 64)) (wBa1 >>> (32 : BitVec 64))
    (wBr &&& (4294967295 : BitVec 64)) (hbaseBv + (2 : BitVec 64)) hbaseBv
    ((wPk >>> (1 : BitVec 64)) &&& (1048575 : BitVec 64)) 0#64 (wPk &&& (1 : BitVec 64))
    ⟨b0, b1, twR, hbaseBv.toNat + 2, hbaseBv.toNat, fid, 0, arcFl⟩
    (by dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩) (by rw [huB0, huB1, huTwR, hHb2, bv64_ofNat_toNat_eq_pp hbaseBv, huFid, huArc])
    (by rw [hP1]; fperm hm1)
  fstep_store8 p0 p1 p2 p3 p4 p5 p6 p7 =>
  refine wp_let_mem hm2 fun m2 hm2 => ?_
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hm3⟩ := he_store_raw
    (p := hesPtr + (hbaseBv + (2 : BitVec 64)) * (64 : BitVec 64)) (wBa1 >>> (32 : BitVec 64))
    (wBa1 &&& (4294967295 : BitVec 64)) ((wPk >>> (42 : BitVec 64)) &&& (2097151 : BitVec 64))
    (hbaseBv + (3 : BitVec 64)) (hbaseBv + (1 : BitVec 64))
    ((wPk >>> (1 : BitVec 64)) &&& (1048575 : BitVec 64)) 0#64 2#64
    ⟨b1, a1, twT, hbaseBv.toNat + 3, hbaseBv.toNat + 1, fid, 0, profHeFlagSeam⟩
    (by dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by unfold profHeFlagSeam; omega⟩)
    (by rw [huB1, huA1, huTwT, hHb3, hHb1, huFid]; rfl) (by rw [hP2]; fperm hm2)
  fstep_store8 q0 q1 q2 q3 q4 q5 q6 q7 =>
  refine wp_let_mem hm3 fun m3 hm3 => ?_
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hm4⟩ := he_store_raw
    (p := hesPtr + (hbaseBv + (3 : BitVec 64)) * (64 : BitVec 64))
    (wBa1 &&& (4294967295 : BitVec 64)) (wAb0 >>> (32 : BitVec 64))
    ((wPk >>> (21 : BitVec 64)) &&& (2097151 : BitVec 64)) hbaseBv (hbaseBv + (2 : BitVec 64))
    ((wPk >>> (1 : BitVec 64)) &&& (1048575 : BitVec 64)) 0#64 (wPk &&& (1 : BitVec 64))
    ⟨a1, a0, twL, hbaseBv.toNat, hbaseBv.toNat + 2, fid, 0, arcFl⟩
    (by dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩) (by rw [huA1, huA0, huTwL, bv64_ofNat_toNat_eq_pp hbaseBv, hHb2, huFid, huArc])
    (by rw [hP3]; fperm hm3)
  fstep_store8 r0 r1 r2 r3 r4 r5 r6 r7 =>
  refine wp_let_mem hm4 fun m4 hm4 => ?_
  rw [hP1, hP2, hP3] at hm4
  sym => fsteps_nogrp; ftactic => simp only [ProfHeArrayAt, sep_emp]; fperm hm4
public theorem profRevCap_hes_inRange {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {lp : ProfLoopModel} {l j : Nat}
    (hSMax : segs.length ≤ profMaxSegs) (hRevWf : ProfRevolveParamsWf rev) (hf0 : rev.full360 = 0)
    (hStCnt : lp.segStart + lp.segCount ≤ segs.length)
    (hjLt : j < lp.segCount) (hl64 : l < 2 ^ 64) :
    let h0 := profRevStartCapHe rev segs l (lp.segStart + j)
      (profLoopPrevIdx lp.segStart lp.segCount j) (profLoopNextIdx lp.segStart lp.segCount j)
    let h1 := profRevEndCapHe rev segs l (lp.segStart + j)
      (profLoopPrevIdx lp.segStart lp.segCount j) (profLoopNextIdx lp.segStart lp.segCount j)
    (h0.v0 < 2 ^ 64 ∧ h0.v1 < 2 ^ 64 ∧ h0.twin < 2 ^ 64 ∧ h0.next < 2 ^ 64 ∧
     h0.prev < 2 ^ 64 ∧ h0.face < 2 ^ 64 ∧ h0.loop < 2 ^ 64 ∧ h0.flags < 2 ^ 64) ∧
    (h1.v0 < 2 ^ 64 ∧ h1.v1 < 2 ^ 64 ∧ h1.twin < 2 ^ 64 ∧ h1.next < 2 ^ 64 ∧
     h1.prev < 2 ^ 64 ∧ h1.face < 2 ^ 64 ∧ h1.loop < 2 ^ 64 ∧ h1.flags < 2 ^ 64) := by
  have ⟨hBV, _, hBH⟩ := profRevPrefix_bounds_pp segs rev hRevWf segs.length
  unfold profMaxSegs at hSMax
  have hsNLt : profLoopNextIdx lp.segStart lp.segCount j < segs.length := by
    unfold profLoopNextIdx; split <;> omega
  have hsPLt : profLoopPrevIdx lp.segStart lp.segCount j < segs.length := by
    unfold profLoopPrevIdx; split <;> omega
  have hMV := (profRevPrefix_mono_pp (profRevNumStations rev) segs
    (by omega : lp.segStart + j ≤ segs.length)).1
  have hMVN := (profRevPrefix_mono_pp (profRevNumStations rev) segs
    (by omega : profLoopNextIdx lp.segStart lp.segCount j ≤ segs.length)).1
  have hMH := (profRevPrefix_mono_pp (profRevNumStations rev) segs
    (by omega : lp.segStart + j ≤ segs.length)).2.2 (profRevNumSectors rev)
  have hSecLe : profRevNumSectors rev ≤ 4 := by
    unfold profRevNumSectors; have := hRevWf.2 hf0; simp [hf0]; split <;> omega
  have hhc : profRevSegHeCnt (segs.getD (lp.segStart + j) default) ≤ 4 := by
    unfold profRevSegHeCnt; split <;> (try split) <;> omega
  have hMul16 := Nat.mul_le_mul (by omega : profRevNumSectors rev - 1 ≤ 4) hhc
  dsimp only; unfold profRevStartCapHe profRevEndCapHe; dsimp only
  refine ⟨⟨by unfold profRevVertAt; dsimp only; split <;> omega,
    by unfold profRevVertAt; dsimp only; split <;> omega,
    by unfold profRevSegHeBase; dsimp only; simp only [hf0, (by decide : (0 : Nat) ≠ 1), ite_false]
       split <;> omega,
    by omega, by omega, by omega, hl64, by unfold profHeFlagArc; split <;> omega⟩,
    ⟨by unfold profRevVertAt; dsimp only; split <;> omega,
    by unfold profRevVertAt; dsimp only; split <;> omega,
    by unfold profRevSegHeBase; dsimp only; simp only [hf0, (by decide : (0 : Nat) ≠ 1), ite_false]
       split <;> (try split) <;> omega,
    by omega, by omega, by omega, hl64, by unfold profHeFlagArc; split <;> omega⟩⟩
public theorem profRevBandFaces_seg_len (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
    (st lid : Nat) : ∀ m,
    ((List.range m).flatMap fun j => let s := st + j
        if profRevSegHeCnt (segs.getD s default) = 0 then []
        else (List.range (profRevNumSectors rev)).map fun i =>
          ({ surfId := (if rev.full360 = 1 then 0 else 2) + profRevActivePrefix segs s
           , firstHe := profRevSegHeBase rev segs s + i * profRevSegHeCnt (segs.getD s default)
           , nLoops := 1, originTag := profPackOriginTag profTagWall lid (s * 4 + i) } :
            ProfFaceModel)).length =
      profRevNumSectors rev *
        (profRevActivePrefix segs (st + m) - profRevActivePrefix segs st) := by
  intro m; induction m with
  | zero => simp
  | succ t iht =>
    rw [list_range_succ_flatMap_pp, List.length_append, iht,
      show st + (t + 1) = (st + t) + 1 by omega]
    have hMo := (profRevPrefix_mono_pp (profRevNumStations rev) segs (by omega : st ≤ st + t)).2.1
    simp only [profRevActivePrefix, profRevSegHeCnt, profRevSegActive]
    split
    · simp
    · split <;> (
        simp only [List.length_map, List.length_range, ite_false,
          (by decide : (3 : Nat) ≠ 0), (by decide : (4 : Nat) ≠ 0)]
        rw [show profRevActivePrefix segs (st + t) + 1 - profRevActivePrefix segs st =
          (profRevActivePrefix segs (st + t) - profRevActivePrefix segs st) + 1 by omega,
          Nat.mul_add, Nat.mul_one])
public theorem profRevBandFaces_loop_len (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) (hPart : profLoopsPartition loops 0 segs.length) :
    ∀ k, k ≤ loops.length →
      ((loops.take k).flatMap fun lp => (List.range lp.segCount).flatMap fun j =>
          let s := lp.segStart + j
          if profRevSegHeCnt (segs.getD s default) = 0 then []
          else (List.range (profRevNumSectors rev)).map fun i =>
            ({ surfId := (if rev.full360 = 1 then 0 else 2) + profRevActivePrefix segs s
             , firstHe := profRevSegHeBase rev segs s + i * profRevSegHeCnt (segs.getD s default)
             , nLoops := 1, originTag := profPackOriginTag profTagWall lp.loopId (s * 4 + i) } :
              ProfFaceModel)).length =
      profRevNumSectors rev *
        profRevActivePrefix segs ((loops.take k).map ProfLoopModel.segCount).sum := by
  intro k hk; induction k with
  | zero => simp [profRevActivePrefix]
  | succ k ihk =>
    have hlt : k < loops.length := by omega
    have hPG := profLoopsPartition_getElem loops 0 segs.length hPart k hlt
    have hStEq : ((loops.take k).map ProfLoopModel.segCount).sum = (loops[k]'hlt).segStart := by
      omega
    have hMo := (profRevPrefix_mono_pp (profRevNumStations rev) segs
      (by omega : (loops[k]'hlt).segStart ≤ (loops[k]'hlt).segStart + (loops[k]'hlt).segCount)).2.1
    rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, ihk (by omega),
      profRevBandFaces_seg_len segs rev (loops[k]'hlt).segStart (loops[k]'hlt).loopId
        (loops[k]'hlt).segCount,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, hStEq, ← Nat.mul_add]
    congr 1; omega
@[expose] public def bandSurfFn (s : ProfSegModel) : List ProfSurfModel :=
  if profRevSegActive s = 0 then [] else [profRevClassifySeg s]
@[expose] public def bandSegFaces (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
    (lid s : Nat) : List ProfFaceModel :=
  let hc := profRevSegHeCnt (segs.getD s default)
  if hc = 0 then []
  else (List.range (profRevNumSectors rev)).map fun i =>
    ⟨(if rev.full360 = 1 then 0 else 2) + profRevActivePrefix segs s,
     profRevSegHeBase rev segs s + i * hc, 1, profPackOriginTag profTagWall lid (s * 4 + i)⟩
@[expose] public def bandSegHes (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
    (lp : ProfLoopModel) (j : Nat) : List ProfHeModel :=
  let s := lp.segStart + j
  (List.range (profRevNumSectors rev)).flatMap fun k =>
    profRevBandSectorHes rev segs s (profLoopPrevIdx lp.segStart lp.segCount j)
      (profLoopNextIdx lp.segStart lp.segCount j) k (profRevBandFaceId rev segs s k)
public theorem bandSecHes_range_len (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (s sP sN : Nat) : ∀ m,
    ((List.range m).flatMap fun k =>
      profRevBandSectorHes rev segs s sP sN k (profRevBandFaceId rev segs s k)).length =
      m * profRevSegHeCnt (segs.getD s default)
  | 0 => by simp
  | m + 1 => by
    rw [list_range_succ_flatMap_pp, List.length_append, bandSecHes_range_len rev segs s sP sN m,
      profRevBandSectorHes_len, Nat.succ_mul]
public theorem bandHes_seg_len (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
    (lp : ProfLoopModel) : ∀ m,
    ((List.range m).flatMap (bandSegHes segs rev lp)).length =
      profRevHePrefix (profRevNumSectors rev) segs (lp.segStart + m) -
        profRevHePrefix (profRevNumSectors rev) segs lp.segStart
  | 0 => by simp
  | m + 1 => by
    rw [list_range_succ_flatMap_pp, List.length_append, bandHes_seg_len segs rev lp m,
      show (bandSegHes segs rev lp m).length = profRevNumSectors rev *
        profRevSegHeCnt (segs.getD (lp.segStart + m) default) from
        bandSecHes_range_len rev segs _ _ _ _,
      show lp.segStart + (m + 1) = (lp.segStart + m) + 1 by omega]
    have hMo := (profRevPrefix_mono_pp (profRevNumStations rev) segs
      (by omega : lp.segStart ≤ lp.segStart + m)).2.2 (profRevNumSectors rev)
    simp only [profRevHePrefix]; omega
public theorem bandHes_loop_len (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) (hPart : profLoopsPartition loops 0 segs.length) : ∀ k,
    k ≤ loops.length →
    ((loops.take k).flatMap fun lp =>
      (List.range lp.segCount).flatMap (bandSegHes segs rev lp)).length =
      profRevHePrefix (profRevNumSectors rev) segs ((loops.take k).map ProfLoopModel.segCount).sum
  | 0, _ => by simp [profRevHePrefix]
  | k + 1, hk => by
    have hlt : k < loops.length := by omega
    have hPG := profLoopsPartition_getElem loops 0 segs.length hPart k hlt
    have hStEq : ((loops.take k).map ProfLoopModel.segCount).sum = (loops[k]'hlt).segStart := by
      omega
    have hMo := (profRevPrefix_mono_pp (profRevNumStations rev) segs
      (by omega : (loops[k]'hlt).segStart ≤
        (loops[k]'hlt).segStart + (loops[k]'hlt).segCount)).2.2 (profRevNumSectors rev)
    rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, bandHes_loop_len loops segs rev hPart
        k (by omega), bandHes_seg_len, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hStEq]; omega
public theorem sep_pull_fa {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ (B ⋆ C)) ⋆ Hold D) m) : (B ⋆ Hold (A ⋆ C ⋆ Hold D)) m := by
  unfold Hold at h ⊢; exact Eq.mp (congrFun (by sep_perm!) m) h
public theorem sep_put_fa {A B C Y Z : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ Hold (A ⋆ C ⋆ Hold (Y ⋆ Z))) m) : ((((A ⋆ B) ⋆ C) ⋆ Y) ⋆ Z) m := by
  unfold Hold at h; exact Eq.mp (congrFun (by sep_perm!) m) h
public theorem sep_put_he {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ Hold (A ⋆ C ⋆ Hold D)) m) : (((A ⋆ B) ⋆ C) ⋆ D) m := by
  unfold Hold at h; exact Eq.mp (congrFun (by sep_perm!) m) h
public theorem bandSeg_unpack_pp {lj sfV hPk : BitVec 64} {l j sf vc vn hC hP hn : Nat}
    (hl : l < 2 ^ 32) (hj : j < 2 ^ 32) (hsf : sf < 2 ^ 17) (hvc : vc < 2 ^ 19)
    (hvn : vn < 2 ^ 19) (hhc : hC < 2 ^ 21) (hhp : hP < 2 ^ 21) (hhn : hn < 2 ^ 21)
    (hlj : lj = BitVec.ofNat 64 (l * 2 ^ 32 + j))
    (hsfV : sfV = BitVec.ofNat 64 (sf * 2 ^ 38 + vc * 2 ^ 19 + vn))
    (hhPk : hPk = BitVec.ofNat 64 (hC * 2 ^ 42 + hP * 2 ^ 21 + hn)) :
    lj >>> (32 : Nat) = BitVec.ofNat 64 l ∧ lj &&& (4294967295 : BitVec 64) = BitVec.ofNat 64 j ∧
    sfV >>> (38 : Nat) = BitVec.ofNat 64 sf ∧
    (sfV >>> (19 : Nat)) &&& (524287 : BitVec 64) = BitVec.ofNat 64 vc ∧
    sfV &&& (524287 : BitVec 64) = BitVec.ofNat 64 vn ∧
    hPk >>> (42 : Nat) = BitVec.ofNat 64 hC ∧
    (hPk >>> (21 : Nat)) &&& (2097151 : BitVec 64) = BitVec.ofNat 64 hP ∧
    hPk &&& (2097151 : BitVec 64) = BitVec.ofNat 64 hn := by
  subst hlj hsfV hhPk; have ⟨a, b⟩ := bv64_unpack32_pp l j hl hj
  have m19 : (524287 : BitVec 64) = BitVec.ofNat 64 (2 ^ 19 - 1) := rfl
  have m21 : (2097151 : BitVec 64) = BitVec.ofNat 64 (2 ^ 21 - 1) := rfl
  have hU := @bv64_ushr_nat_eq; have hM := @bv64_and_mask_eq
  refine ⟨a, b, by rw [hU (by omega)]; congr 1; omega,
    by rw [hU (by omega), m19, hM (by omega) (by omega)]; congr 1; omega,
    by rw [m19, hM (by omega) (by omega)]; congr 1; omega,
    by rw [hU (by omega)]; congr 1; omega,
    by rw [hU (by omega), m21, hM (by omega) (by omega)]; congr 1; omega,
    by rw [m21, hM (by omega) (by omega)]; congr 1; omega⟩
#assert_std3 brep_prof_extrude_emit_quad_wp
#assert_std3 brep_prof_extrude_emit_loop_wp
#assert_std3 brep_prof_produce_extrude_wp
#assert_std3 brep_prof_revolve_measure_wp
#assert_std3 brep_prof_revolve_emit_verts_wp
#assert_std3 brep_prof_revolve_emit_cap_surfs_wp
#assert_std3 brep_prof_revolve_write_band_tri_wp
#assert_std3 brep_prof_revolve_write_band_quad_wp
#assert_std3 vert3_append_raw
#assert_std3 surf_append_raw
#assert_std3 face_append_raw
#assert_std3 he_append_raw
#assert_std3 Hold
#assert_std3 Sep2
#assert_std3 Sep3
#assert_std3 Sep7
#assert_std3 sep2_pull1
#assert_std3 sep2_put1
#assert_std3 sep2_pull2
#assert_std3 sep2_put2
#assert_std3 sep3_pull1
#assert_std3 sep3_put1
#assert_std3 sep3_pull2
#assert_std3 sep3_put2
#assert_std3 sep3_pull3
#assert_std3 sep3_put3
#assert_std3 sep7_unpack
#assert_std3 sep7_split
#assert_std3 sep7_join
#assert_std3 sep_pull_right_eq
#assert_std3 profPackOriginTag_cap_lt64
#assert_std3 profCountsAt_loads_pp
#assert_std3 profRevCap_hes_inRange
#assert_std3 profRevBandFaces_seg_len
#assert_std3 profRevBandFaces_loop_len
#assert_std3 bandSurfFn
#assert_std3 bandSegFaces
#assert_std3 bandSegHes
#assert_std3 bandSecHes_range_len
#assert_std3 bandHes_seg_len
#assert_std3 bandHes_loop_len
#assert_std3 sep_pull_fa
#assert_std3 sep_put_fa
#assert_std3 sep_put_he
#assert_std3 bandSeg_unpack_pp
end LeanQbe.T.Examples.BRep.Proofs

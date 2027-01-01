/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalSegsWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalArrLinkWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalArrTraceWp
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
# FrameCalc V2.10 Layer 1 2D Periodic-UV Planar Arrangement Builder WP Proof (`11`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalArrWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proof for Fn `11`:
11. `vkce_arrange_uv_2d_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private structure VkceArr2Hold (P : Prop) : Prop where
  val : P

/-- Helper 11c0: Segment validity Loop 1 (continuation-parameterized, keeps main decl `<= 450` L).
-/
private theorem vkce_arr_loop1_seg_valid_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pSegs : BitVec 64} {segs : List VkceUvSegModel} {uPeriod : Int}
    {m : Mem 64} {cont : Expr Val Cont [i64]}
    (hSegs1 : 1 ≤ segs.length) (hSegsMax : segs.length ≤ 512)
    (hRuPer : vkceInI64 uPeriod)
    (hSegsM : VkceUvSegRoArrayAt pSegs segs m)
    (hFail : ¬ (∀ k, (hk : k < segs.length) → VkceUvSegValid uPeriod (segs[k]'hk)) → Q (3#64, ()) m)
    (hCont : (∀ k, (hk : k < segs.length) → VkceUvSegValid uPeriod (segs[k]'hk)) →
      wp Γ Q X cont m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun J1 => Blocks.cons
          (fun i =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                        args := (Arg.var i.1, Arg.var (BitVec.ofNat 64 segs.length), ()) } fun ci =>
            Expr.jnz (Arg.var ci.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var i.1,
                Arg.imm 48, ()) } fun o0 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSegs,
                 Arg.var o0.1, ()) } fun a0 =>
               Expr.load i64 (Arg.var a0.1) fun u0 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var i.1,
                 Arg.imm 48, ()) } fun o1 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSegs,
                 Arg.var o1.1, ()) } fun a1 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a1.1,
                 Arg.imm 8, ()) } fun f1 =>
               Expr.load i64 (Arg.var f1.1) fun v0 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var i.1,
                 Arg.imm 48, ()) } fun o2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSegs,
                 Arg.var o2.1, ()) } fun a2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a2.1,
                 Arg.imm 16, ()) } fun f2 =>
               Expr.load i64 (Arg.var f2.1) fun u1 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var i.1,
                 Arg.imm 48, ()) } fun o3 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSegs,
                 Arg.var o3.1, ()) } fun a3 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a3.1,
                 Arg.imm 24, ()) } fun f3 =>
               Expr.load i64 (Arg.var f3.1) fun v1 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var u0,
                 Arg.imm 268435456, ()) } fun su0 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                 (Arg.var su0.1, Arg.imm 536870912, ()) } fun cu0 =>
               Expr.jnz (Arg.var cu0.1) (Expr.ret (Arg.imm 3, ()))
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v0,
                   Arg.imm 268435456, ()) } fun sv0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                    (Arg.var sv0.1, Arg.imm 536870912, ()) } fun cv0 =>
                  Expr.jnz (Arg.var cv0.1) (Expr.ret (Arg.imm 3, ()))
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var u1,
                      Arg.imm 268435456, ()) } fun su1 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                       (Arg.var su1.1, Arg.imm 536870912, ()) } fun cu1 =>
                     Expr.jnz (Arg.var cu1.1) (Expr.ret (Arg.imm 3, ()))
                       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var v1,
                         Arg.imm 268435456, ()) } fun sv1 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                                    args := (Arg.var sv1.1, Arg.imm 536870912, ()) } fun cv1 =>
                        Expr.jnz (Arg.var cv1.1) (Expr.ret (Arg.imm 3, ()))
                          (Expr.group (sig := [[]])
                            (fun _ => Blocks.cons
                              (fun _ =>
                                Expr.group (sig := [[]])
                                  (fun _ => Blocks.cons
                                    (fun _ =>
                                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                        (Arg.var i.1, Arg.imm 1, ()) } fun i1 =>
                                      Expr.jump J1.1 (Arg.var i1.1, ()))
                                    Blocks.nil)
                                  (fun Jp =>
                                    Expr.let_ { sig := [i64, i64], code :=
                                                OpCode.cmp .sgt i64 .bool rfl, args :=
                                        (Arg.var (BitVec.ofInt 64 uPeriod), Arg.imm 0,
                                          ()) } fun cp =>
                                    Expr.jnz (Arg.var cp.1)
                                      (Expr.let_ (Op.mk
                                    (OpCode.cmp .slt i64 .bool rfl)
                                    (Arg.var u0, Arg.imm 0, ())) fun c0 =>
                                       Expr.jnz (Arg.var c0.1) (Expr.ret (Arg.imm 3, ()))
                                         (Expr.let_ (Op.mk
                                    (OpCode.cmp .sgt i64 .bool rfl)
                                    (Arg.var u0, Arg.var (BitVec.ofInt 64 uPeriod), ())) fun c1 =>
                                          Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 3, ()))
                                            (Expr.let_ (Op.mk
                                    (OpCode.cmp .slt i64 .bool rfl)
                                    (Arg.var u1, Arg.imm 0, ())) fun c2 =>
                                             Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 3, ()))
                                               (Expr.let_ (Op.mk
                                    (OpCode.cmp .sgt i64 .bool rfl)
                                    (Arg.var u1, Arg.var (BitVec.ofInt 64 uPeriod), ())) fun c3 =>
                                                Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 3,
                                                  ())) (Expr.jump Jp.1 ())))))
                                      (Expr.jump Jp.1 ())))
                              Blocks.nil)
                            (fun Jnd =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                                          args := (Arg.var u0, Arg.var u1, ()) } fun eu =>
                              Expr.jnz (Arg.var eu.1)
                                (Expr.let_ (Op.mk
                                  (OpCode.cmp .eq i64 .bool rfl)
                                  (Arg.var v0, Arg.var v1, ())) fun ev =>
                                 Expr.jnz (Arg.var ev.1) (Expr.ret (Arg.imm 3,
                                   ())) (Expr.jump Jnd.1 ()))
                                (Expr.jump Jnd.1 ())))))))
              cont)
          Blocks.nil)
        (fun J1 => Expr.jump J1.1 (Arg.imm 0, ()))) m := by
  have hFailH : VkceArr2Hold _ := ⟨hFail⟩; clear hFail
  have hContH : VkceArr2Hold _ := ⟨hCont⟩; clear hCont
  apply vkce_wp_while_nat (ts := [i64])
    (I := fun (iBv, ()) ml =>
      m = ml ∧ iBv.toNat ≤ segs.length ∧
      ∀ k, k < iBv.toNat → VkceUvSegValid uPeriod (segs.getD k default))
    (V := fun (iBv, ()) _ => segs.length - iBv.toNat)
  · refine ⟨rfl, by simp [Arg.val], fun _ h => by simp [Arg.val] at h⟩
  · rintro _J1 ⟨iBv, ⟨⟩⟩ _ ⟨rfl, hiLe, hPrevS⟩ ih1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hiLt : iBv.toNat < segs.length := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
          have hSi := hSegsM iBv.toNat hiLt; rw [← vkce_bv64_mul_off pSegs iBv 48] at hSi
          rcases hSi with ⟨ru0, rv0, ru1, rv1, _, _, lu0, lv0, lu1, lv1, _, _⟩
          sym =>
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lu0
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lv0
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lu1
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lv1
            fsteps_nogrp
            · ftactic => exact hFailH.val fun hAll => vkce_bv64_shift_fail ru0 (B :=
                268435456) (by decide) hc (hAll iBv.toNat hiLt).1
            · ftactic => exact hFailH.val fun hAll => vkce_bv64_shift_fail rv0 (B :=
                268435456) (by decide) hc (hAll iBv.toNat hiLt).2.1
            · ftactic => exact hFailH.val fun hAll => vkce_bv64_shift_fail ru1 (B :=
                268435456) (by decide) hc (hAll iBv.toNat hiLt).2.2.1
            · ftactic => exact hFailH.val fun hAll => vkce_bv64_shift_fail rv1 (B :=
                268435456) (by decide) hc (hAll iBv.toNat hiLt).2.2.2.1
            · ftactic =>
                rename_i hu0B hv0B hu1B
                have hu0In : VkceArr2Hold _ := ⟨vkce_bv64_shift_ok ru0 (B :=
                  268435456) (by decide) hu0B⟩
                have hv0In : VkceArr2Hold _ := ⟨vkce_bv64_shift_ok rv0 (B :=
                  268435456) (by decide) hv0B⟩
                have hu1In : VkceArr2Hold _ := ⟨vkce_bv64_shift_ok ru1 (B :=
                  268435456) (by decide) hu1B⟩
                have hv1In : VkceArr2Hold _ := ⟨vkce_bv64_shift_ok rv1 (B :=
                  268435456) (by decide) hc⟩
                apply wp_join_group (ts := [])
                  (P := fun () ml => m = ml ∧
                    ¬ ((segs[iBv.toNat]'hiLt).u0 = (segs[iBv.toNat]'hiLt).u1 ∧
                       (segs[iBv.toNat]'hiLt).v0 = (segs[iBv.toNat]'hiLt).v1))
                · rintro _ ⟨⟩ _ ⟨rfl, hNonDeg⟩
                  apply wp_join_group (ts := [])
                    (P := fun () ml => m = ml ∧
                      (0 < uPeriod → 0 ≤ (segs[iBv.toNat]'hiLt).u0 ∧
                        (segs[iBv.toNat]'hiLt).u0 ≤ uPeriod ∧
                        0 ≤ (segs[iBv.toNat]'hiLt).u1 ∧ (segs[iBv.toNat]'hiLt).u1 ≤ uPeriod))
                  · rintro _ ⟨⟩ _ ⟨rfl, hPerOk⟩
                    sym =>
                      fsteps_nogrp; ftactic =>
                        have hi1 : (iBv + (1 : BitVec 64)).toNat = iBv.toNat + 1 :=
                          vkce_bv64_add1_toNat (x := iBv) (by omega)
                        refine ⟨⟨rfl, by rw [hi1]; omega, ?_⟩, by rw [hi1]; omega⟩
                        intro k hk; rw [hi1] at hk
                        by_cases heq : k = iBv.toNat
                        · subst heq;
                            simp only [List.getD_eq_getElem?_getD, hiLt, getElem?_pos,
                              Option.getD_some]
                          exact ⟨hu0In.val, hv0In.val, hu1In.val, hv1In.val, hNonDeg, hPerOk⟩
                        · exact hPrevS k (by omega)
                  · intro _ _; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i hPerPosB
                          have hPerPos : 0 < uPeriod := (vkce_bv64_slt_iff (⟨by decide,
                            by decide⟩ : vkceInI64 0) hRuPer).mp hPerPosB
                          have hBad : (segs[iBv.toNat]'hiLt).u0 < 0 :=
                            (vkce_bv64_slt_iff ru0 (⟨by decide, by decide⟩ : vkceInI64 0)).mp hc
                          exact hFailH.val fun hAll => by have :=
                            (hAll iBv.toNat hiLt).2.2.2.2.2 hPerPos; omega
                      · ftactic =>
                          rename_i hPerPosB _
                          have hPerPos : 0 < uPeriod := (vkce_bv64_slt_iff (⟨by decide,
                            by decide⟩ : vkceInI64 0) hRuPer).mp hPerPosB
                          have hBad : uPeriod < (segs[iBv.toNat]'hiLt).u0 :=
                            (vkce_bv64_slt_iff hRuPer ru0).mp hc
                          exact hFailH.val fun hAll => by have :=
                            (hAll iBv.toNat hiLt).2.2.2.2.2 hPerPos; omega
                      · ftactic =>
                          rename_i hPerPosB _ _
                          have hPerPos : 0 < uPeriod := (vkce_bv64_slt_iff (⟨by decide,
                            by decide⟩ : vkceInI64 0) hRuPer).mp hPerPosB
                          have hBad : (segs[iBv.toNat]'hiLt).u1 < 0 :=
                            (vkce_bv64_slt_iff ru1 (⟨by decide, by decide⟩ : vkceInI64 0)).mp hc
                          exact hFailH.val fun hAll => by have :=
                            (hAll iBv.toNat hiLt).2.2.2.2.2 hPerPos; omega
                      · ftactic =>
                          rename_i hPerPosB _ _ _
                          have hPerPos : 0 < uPeriod := (vkce_bv64_slt_iff (⟨by decide,
                            by decide⟩ : vkceInI64 0) hRuPer).mp hPerPosB
                          have hBad : uPeriod < (segs[iBv.toNat]'hiLt).u1 :=
                            (vkce_bv64_slt_iff hRuPer ru1).mp hc
                          exact hFailH.val fun hAll => by have :=
                            (hAll iBv.toNat hiLt).2.2.2.2.2 hPerPos; omega
                      · ftactic =>
                          rename_i hPerPosB hn1 hn2 hn3
                          have hGe0 : 0 ≤ (segs[iBv.toNat]'hiLt).u0 := by
                            by_cases h : (segs[iBv.toNat]'hiLt).u0 < 0
                            · have hT := (vkce_bv64_slt_iff ru0 (⟨by decide,
                                by decide⟩ : vkceInI64 0)).mpr h
                              change (BitVec.ofInt 64 _).slt (0 : BitVec 64) = true at hT
                              rw [hT] at hn1; cases hn1
                            · omega
                          have hLe0 : (segs[iBv.toNat]'hiLt).u0 ≤ uPeriod := by
                            by_cases h : uPeriod < (segs[iBv.toNat]'hiLt).u0
                            · have hT := (vkce_bv64_slt_iff hRuPer ru0).mpr h
                              change (BitVec.ofInt 64 _).slt (BitVec.ofInt 64 _) = true at hT
                              rw [hT] at hn2; cases hn2
                            · omega
                          have hGe1 : 0 ≤ (segs[iBv.toNat]'hiLt).u1 := by
                            by_cases h : (segs[iBv.toNat]'hiLt).u1 < 0
                            · have hT := (vkce_bv64_slt_iff ru1 (⟨by decide,
                                by decide⟩ : vkceInI64 0)).mpr h
                              change (BitVec.ofInt 64 _).slt (0 : BitVec 64) = true at hT
                              rw [hT] at hn3; cases hn3
                            · omega
                          have hLe1 : (segs[iBv.toNat]'hiLt).u1 ≤ uPeriod := by
                            by_cases h : uPeriod < (segs[iBv.toNat]'hiLt).u1
                            · have hT := (vkce_bv64_slt_iff hRuPer ru1).mpr h
                              change (BitVec.ofInt 64 _).slt (BitVec.ofInt 64 _) = true at hT
                              rw [hT] at hc; cases hc
                            · omega
                          exact ⟨rfl, fun _ => ⟨hGe0, hLe0, hGe1, hLe1⟩⟩
                      · ftactic =>
                          refine ⟨rfl, fun hPos => ?_⟩
                          have hT := (vkce_bv64_slt_iff (⟨by decide,
                            by decide⟩ : vkceInI64 0) hRuPer).mpr hPos
                          change (0 : BitVec 64).slt (BitVec.ofInt 64 _) = true at hT
                          rw [hT] at hc; cases hc
                · intro _ _; sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i heqU
                        have eU : (segs[iBv.toNat]'hiLt).u0 = (segs[iBv.toNat]'hiLt).u1 :=
                          (vkce_bv64_ofInt_eq_iff ru0 ru1).mp heqU
                        have eV : (segs[iBv.toNat]'hiLt).v0 = (segs[iBv.toNat]'hiLt).v1 :=
                          (vkce_bv64_ofInt_eq_iff rv0 rv1).mp hc
                        exact hFailH.val fun hAll => (hAll iBv.toNat hiLt).2.2.2.2.1 ⟨eU, eV⟩
                    · ftactic => refine ⟨rfl, fun ⟨_, eV⟩ =>
                        hc ((vkce_bv64_ofInt_eq_iff rv0 rv1).mpr eV)⟩
                    · ftactic => refine ⟨rfl, fun ⟨eU, _⟩ =>
                        hc ((vkce_bv64_ofInt_eq_iff ru0 ru1).mpr eU)⟩
      · ftactic =>
          have hiEq : iBv.toNat = segs.length := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
          exact hContH.val fun k hk => by
            have h := hPrevS k (by omega)
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h

/-- Helper 11c1: Vertex linear dedup search loop `while (f < n_verts) { if (verts[f]==(uc,vc)) {
id=f; break; } f++; }`. -/
private theorem vkce_arr_vert_search_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {vPtr nVBv : BitVec 64} {verts : List VkceUvPtModel} {uc vc : Int}
    {Frame : Mem 64 → Prop} {m : Mem 64} {Jbr : Cont [i64, i64]}
    (mkBrk : BitVec 64 → BitVec 64 → Tup (Arg Val) [i64, i64])
    (hVLen : verts.length = nVBv.toNat) (hVLe : verts.length ≤ 1024)
    (hUc : vkceInI64 uc) (hVc : vkceInI64 vc)
    (hMem : (VkceUvPtArrayAt vPtr verts ⋆ Frame) m)
    (hFound : ∀ fBv : BitVec 64, fBv.toNat < verts.length →
      vkceFindVert verts ⟨uc, vc⟩ = some fBv.toNat → Jbr (vals (mkBrk fBv fBv)) m)
    (hNotFound : ∀ fBv : BitVec 64,
      vkceFindVert verts ⟨uc, vc⟩ = none → Jbr (vals (mkBrk nVBv fBv)) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jf => Blocks.cons
          (fun f =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl, args :=
              (Arg.var f.1, Arg.var nVBv, ()) } fun cf =>
            Expr.jnz (Arg.var cf.1)
              (Expr.group (sig := [[]])
                (fun _ => Blocks.cons
                  (fun _ =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var f.1,
                      Arg.imm 1, ()) } fun f1 =>
                    Expr.jump Jf.1 (Arg.var f1.1, ()))
                  Blocks.nil)
                (fun Jnx =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var f.1,
                    Arg.imm 16, ()) } fun off0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vPtr,
                    Arg.var off0.1, ()) } fun a0 =>
                  Expr.load i64 (Arg.var a0.1) fun vu =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
                    (Arg.var vu, Arg.var (BitVec.ofInt 64 uc), ()) } fun cu =>
                  Expr.jnz (Arg.var cu.1)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var f.1,
                      Arg.imm 16, ()) } fun off1 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vPtr,
                       Arg.var off1.1, ()) } fun a1 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a1.1,
                       Arg.imm 8, ()) } fun a1v =>
                     Expr.load i64 (Arg.var a1v.1) fun vv =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
                       (Arg.var vv, Arg.var (BitVec.ofInt 64 vc), ()) } fun cv =>
                     Expr.jnz (Arg.var cv.1)
                       (Expr.jump Jbr (mkBrk f.1 f.1))
                       (Expr.jump Jnx.1 ()))
                    (Expr.jump Jnx.1 ())))
              (Expr.jump Jbr (mkBrk nVBv f.1)))
          Blocks.nil)
        (fun Jf => Expr.jump Jf.1 (Arg.imm 0, ()))) m := by
  let pt : VkceUvPtModel := ⟨uc, vc⟩
  have hMemH : VkceArr2Hold _ := ⟨hMem⟩; clear hMem
  have hFoundH : VkceArr2Hold _ := ⟨hFound⟩; clear hFound
  have hNotFoundH : VkceArr2Hold _ := ⟨hNotFound⟩; clear hNotFound
  apply vkce_wp_while_nat (ts := [i64])
    (I := fun (fBv, ()) mf =>
      m = mf ∧ fBv.toNat ≤ verts.length ∧
      ∀ j, j < fBv.toNat → verts.getD j default ≠ pt)
    (V := fun (fBv, ()) _ => verts.length - fBv.toNat)
  · dsimp only [vals, Arg.val]
    have h0N : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨rfl, by rw [h0N]; omega, fun _ h => by rw [h0N] at h; omega⟩
  · rintro _Jf ⟨fBv, ⟨⟩⟩ _ ⟨rfl, hfLe, hPrevF⟩ ihF
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hfLt : fBv.toNat < verts.length := by rw [hVLen]; exact hc
          have hLoadF := vkce_ptArray_load hMemH.val hfLt
          rw [← vkce_bv64_mul_off vPtr fBv 16] at hLoadF
          apply wp_join_group (ts := [])
            (P := fun () mf => m = mf ∧ verts[fBv.toNat]'hfLt ≠ pt)
          · rintro _ ⟨⟩ _ ⟨rfl, hNePt⟩
            sym =>
              fsteps_nogrp; ftactic =>
                have hf1 : (fBv + (1 : BitVec 64)).toNat = fBv.toNat + 1 :=
                  vkce_bv64_add1_toNat (x := fBv) (by omega)
                refine ⟨⟨rfl, by rw [hf1]; omega, ?_⟩, by rw [hf1]; omega⟩
                intro j hj; rw [hf1] at hj
                by_cases heq : j = fBv.toNat
                · subst heq
                  simp only [List.getD_eq_getElem?_getD, hfLt, getElem?_pos, Option.getD_some]
                  exact hNePt
                · exact hPrevF j (by omega)
          · intro _ _; sym =>
              fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadF.2.2.1
              fsteps_nogrp
              · fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadF.2.2.2
                fsteps_nogrp
                · ftactic =>
                    rename_i hEqU
                    have eU := (vkce_bv64_ofInt_eq_iff hLoadF.1 hUc).mp hEqU
                    have eV := (vkce_bv64_ofInt_eq_iff hLoadF.2.1 hVc).mp hc
                    have hEqPt : verts[fBv.toNat]'hfLt = pt := by
                      cases hPt : verts[fBv.toNat]'hfLt; simp [hPt] at eU eV; simp [pt, eU, eV]
                    have hPrevF' : ∀ j, (hj : j < fBv.toNat) → verts[j]'(by omega) ≠ pt :=
                      fun j hj => by
                      have h := hPrevF j hj;
                        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                          Option.getD_some] at h
                    exact hFoundH.val fBv hfLt (vkce_findVert_of_first_eq verts pt hfLt hEqPt
                      hPrevF')
                · ftactic =>
                    refine ⟨rfl, fun h => ?_⟩
                    have : (verts[fBv.toNat]'hfLt).v = pt.v := congrArg VkceUvPtModel.v h
                    exact hc ((vkce_bv64_ofInt_eq_iff hLoadF.2.1 hVc).mpr this)
              · ftactic =>
                  refine ⟨rfl, fun h => ?_⟩
                  have : (verts[fBv.toNat]'hfLt).u = pt.u := congrArg VkceUvPtModel.u h
                  exact hc ((vkce_bv64_ofInt_eq_iff hLoadF.1 hUc).mpr this)
      · ftactic =>
          have hfEq : fBv.toNat = verts.length := by rw [hVLen]; omega
          have hPrevF' : ∀ j, (hj : j < verts.length) → verts[j]'hj ≠ pt := fun j hj => by
            have h := hPrevF j (by
              omega);
              rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
          exact hNotFoundH.val fBv (vkce_findVert_of_all_ne verts pt hPrevF')

/-- Helper 11c2: Canonicalize periodic u-coordinate `if (u_period > 0 && u == u_period) u = 0`. -/
private theorem vkce_arr_canon_u_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {u uPeriod : Int} {m : Mem 64} {J : Cont [i64]}
    (hu : vkceInI64 u) (hup : vkceInI64 uPeriod)
    (hJ : J (BitVec.ofInt 64 (vkceCanonU u uPeriod), ()) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                   args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 uPeriod), ()) } fun c0 =>
       Expr.jnz (Arg.var c0.1)
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                      args := (Arg.var (BitVec.ofInt 64 u), Arg.var (BitVec.ofInt 64 uPeriod),
                        ()) } fun c1 =>
          Expr.jnz (Arg.var c1.1)
            (Expr.jump J (Arg.imm 0, ()))
            (Expr.jump J (Arg.var (BitVec.ofInt 64 u), ())))
         (Expr.jump J (Arg.var (BitVec.ofInt 64 u), ()))) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hPerPosB
        have hPerPos : 0 < uPeriod := (vkce_bv64_slt_iff (⟨by decide,
          by decide⟩ : vkceInI64 0) hup).mp hPerPosB
        have hEqP : u = uPeriod := (vkce_bv64_ofInt_eq_iff hu hup).mp hc
        unfold vkceCanonU at hJ; rw [ite_eq_left ⟨hPerPos, hEqP⟩] at hJ; exact hJ
    · ftactic =>
        rename_i hPerPosB
        have hNeP : u ≠ uPeriod := fun h => hc ((vkce_bv64_ofInt_eq_iff hu hup).mpr h)
        unfold vkceCanonU at hJ; rw [ite_eq_right (fun ⟨_, h⟩ => hNeP h)] at hJ; exact hJ
    · ftactic =>
        have hNotPos : ¬ 0 < uPeriod := fun h => by
          have hT := (vkce_bv64_slt_iff (⟨by decide, by decide⟩ : vkceInI64 0) hup).mpr h
          change (0 : BitVec 64).slt (BitVec.ofInt 64 _) = true at hT; rw [hT] at hc; cases hc
        unfold vkceCanonU at hJ; rw [ite_eq_right (fun ⟨h, _⟩ => hNotPos h)] at hJ; exact hJ

/-- Helper 11c3: Vertex insert block `if (id == n_verts) { if (n_verts >= vert_cap) return 5;
verts[n_verts] = (uc, vc); n_verts++; }`. -/
private theorem vkce_arr_vert_insert_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {vPtr nVBv idBv : BitVec 64} {vCap : Nat} {verts : List VkceUvPtModel} {uc vc : Int}
    {Frame : Mem 64 → Prop} {m : Mem 64} {J : Cont [i64]}
    (hVLen : verts.length = nVBv.toNat) (hVLe : verts.length ≤ vCap) (hvCap64 : vCap < 2 ^ 64)
    (hV1024 : verts.length ≤ 1024)
    (hUc : vkceInI64 uc) (hVc : vkceInI64 vc)
    (hFind : match vkceFindVert verts ⟨uc, vc⟩ with
             | some idx => idBv.toNat = idx ∧ idx < verts.length
             | none => idBv = nVBv)
    (hMem : (VkceUvPtArrayAt vPtr verts ⋆
             VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
               Frame) m)
    (hFail : vkceInsertVert verts vCap ⟨uc, vc⟩ = none → Q (5#64, ()) m)
    (hCont : ∀ (nV1Bv : BitVec 64) (verts1 : List VkceUvPtModel) (m1 : Mem 64),
      vkceInsertVert verts vCap ⟨uc, vc⟩ = some (idBv.toNat, verts1) →
      verts1.length = nV1Bv.toNat → verts1.length ≤ vCap →
      verts.length ≤ verts1.length → verts1.length ≤ verts.length + 1 →
      idBv.toNat < verts1.length →
      (VkceUvPtArrayAt vPtr verts1 ⋆
       VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts1.length)) (vCap - verts1.length) ⋆
         Frame) m1 →
      J (nV1Bv, ()) m1) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                   args := (Arg.var idBv, Arg.var nVBv, ()) } fun ceq =>
       Expr.jnz (Arg.var ceq.1)
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 .bool rfl,
                      args := (Arg.var nVBv, Arg.var (BitVec.ofNat 64 vCap), ()) } fun ccap =>
          Expr.jnz (Arg.var ccap.1)
            (Expr.ret (Arg.imm 5, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nVBv,
              Arg.imm 16, ()) } fun o1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vPtr,
               Arg.var o1.1, ()) } fun a1 =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 uc)) (Arg.var a1.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nVBv,
               Arg.imm 16, ()) } fun o2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vPtr,
               Arg.var o2.1, ()) } fun a2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a2.1,
               Arg.imm 8, ()) } fun a2v =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 vc)) (Arg.var a2v.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var nVBv,
               Arg.imm 1, ()) } fun nv1 =>
             Expr.jump J (Arg.var nv1.1, ())))
         (Expr.jump J (Arg.var nVBv, ()))) m := by
  let pt : VkceUvPtModel := ⟨uc, vc⟩
  have hMemH : VkceArr2Hold _ := ⟨hMem⟩; clear hMem
  have hFailH : VkceArr2Hold _ := ⟨hFail⟩; clear hFail
  have hContH : VkceArr2Hold _ := ⟨hCont⟩; clear hCont
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hEqId
        have hNone : vkceFindVert verts pt = none := by
          cases hF : vkceFindVert verts pt with
          | none => rfl
          | some idx =>
            rw [hF] at hFind; have := congrArg BitVec.toNat hEqId
            rw [hFind.1, ← hVLen] at this; omega
        have hGe : vCap ≤ verts.length := by rw [Nat.mod_eq_of_lt hvCap64, ← hVLen] at hc; exact hc
        have hInsNone : vkceInsertVert verts vCap pt = none := by
          unfold vkceInsertVert; rw [hNone]; simp [show ¬ verts.length < vCap by omega]
        exact hFailH.val hInsNone
    · ftactic =>
        rename_i hEqId
        have hNone : vkceFindVert verts pt = none := by
          cases hF : vkceFindVert verts pt with
          | none => rfl
          | some idx =>
            rw [hF] at hFind; have := congrArg BitVec.toNat hEqId
            rw [hFind.1, ← hVLen] at this; omega
        have hLt : verts.length < vCap := by rw [Nat.mod_eq_of_lt hvCap64, ← hVLen] at hc; omega
        obtain ⟨oU, oV, hApp⟩ := vkce_arr_append_pt hLt hUc hVc hMemH.val
        have hOffV : vPtr + nVBv * 16#64 = vPtr + BitVec.ofNat 64 (16 * verts.length) := by
          rw [hVLen, vkce_bv64_mul_off]
        rw [← hOffV] at oU oV hApp
        have hAppH : VkceArr2Hold _ := ⟨hApp⟩; clear hApp
        sym =>
          fsteps_nogrp; ftactic => apply vkce_wp_store64 oU
          fsteps_nogrp; ftactic => apply vkce_wp_store64 oV
          fsteps_nogrp; ftactic =>
            have hnv1 : (nVBv + (1 : BitVec 64)).toNat = verts.length + 1 := by
              rw [vkce_bv64_add1_toNat (x := nVBv) (by omega), hVLen]
            have hIdEq : idBv.toNat = verts.length := by rw [hEqId, hVLen]
            have hL : (verts ++ [pt]).length = verts.length + 1 := by simp
            exact hContH.val (nVBv + (1 : BitVec 64)) (verts ++ [pt]) _
              (by unfold vkceInsertVert; rw [hNone, ite_eq_left hLt, hIdEq])
              (by rw [hL, hnv1]) (by omega) (by omega) (by omega) (by omega)
              (by rw [hL]; exact hAppH.val)
    · ftactic =>
        cases hF : vkceFindVert verts pt with
        | none => rw [hF] at hFind; exact absurd hFind hc
        | some idx =>
          rw [hF] at hFind
          exact hContH.val nVBv verts m
            (by unfold vkceInsertVert; rw [hF, hFind.1])
            hVLen hVLe (Nat.le_refl _) (by omega) (by rw [hFind.1]; exact hFind.2) hMemH.val

/-- Helper 11c3b: Combined vertex dedup search + conditional insert (reused for both `id0` and
`id1`). -/
private theorem vkce_arr_vert_dedup_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {vPtr nVBv : BitVec 64} {vCap : Nat} {verts : List VkceUvPtModel} {uc vc : Int}
    {Frame : Mem 64 → Prop} {m : Mem 64}
    (mkBrk : BitVec 64 → BitVec 64 → Tup (Arg Val) [i64, i64])
    (getId : Tup Val [i64, i64] → BitVec 64)
    (hGet : ∀ a b : BitVec 64, getId (vals (mkBrk a b)) = a)
    {cont : Tup Val [i64, i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hVLen : verts.length = nVBv.toNat) (hVLe : verts.length ≤ vCap) (hvCap64 : vCap < 2 ^ 64)
    (hV1024 : verts.length ≤ 1024)
    (hUc : vkceInI64 uc) (hVc : vkceInI64 vc)
    (hMem : (VkceUvPtArrayAt vPtr verts ⋆
             VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
               Frame) m)
    (hFail : vkceInsertVert verts vCap ⟨uc, vc⟩ = none → Q (5#64, ()) m)
    (hCont : ∀ (p : Tup Val [i64,
      i64]) (nv : Tup Val [i64]) (verts1 : List VkceUvPtModel) (m1 : Mem 64),
      vkceInsertVert verts vCap ⟨uc, vc⟩ = some ((getId p).toNat, verts1) →
      verts1.length = nv.1.toNat → verts1.length ≤ vCap →
      verts.length ≤ verts1.length → verts1.length ≤ verts.length + 1 →
      (getId p).toNat < verts1.length →
      (VkceUvPtArrayAt vPtr verts1 ⋆
       VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts1.length)) (vCap - verts1.length) ⋆
         Frame) m1 →
      wp Γ Q X (cont p nv) m1) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun _ => Blocks.cons
          (fun p =>
            Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun nv => cont p nv) Blocks.nil)
              (fun Jins =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                            args := (Arg.var (getId p), Arg.var nVBv, ()) } fun ceq =>
                Expr.jnz (Arg.var ceq.1)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 .bool rfl,
                               args := (Arg.var nVBv, Arg.var (BitVec.ofNat 64 vCap),
                                 ()) } fun ccap =>
                   Expr.jnz (Arg.var ccap.1)
                     (Expr.ret (Arg.imm 5, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nVBv,
                       Arg.imm 16, ()) } fun o1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vPtr,
                        Arg.var o1.1, ()) } fun a1 =>
                      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 uc)) (Arg.var a1.1) <|
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nVBv,
                        Arg.imm 16, ()) } fun o2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vPtr,
                        Arg.var o2.1, ()) } fun a2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a2.1,
                        Arg.imm 8, ()) } fun a2v =>
                      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 vc)) (Arg.var a2v.1) <|
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var nVBv,
                        Arg.imm 1, ()) } fun nv1 =>
                      Expr.jump Jins.1 (Arg.var nv1.1, ())))
                  (Expr.jump Jins.1 (Arg.var nVBv, ()))))
          Blocks.nil)
        (fun Jbr =>
          Expr.group (sig := [[i64]])
            (fun Jf => Blocks.cons
              (fun f =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl, args :=
                  (Arg.var f.1, Arg.var nVBv, ()) } fun cf =>
                Expr.jnz (Arg.var cf.1)
                  (Expr.group (sig := [[]])
                    (fun _ => Blocks.cons
                      (fun _ =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var f.1,
                          Arg.imm 1, ()) } fun f1 =>
                        Expr.jump Jf.1 (Arg.var f1.1, ()))
                      Blocks.nil)
                    (fun Jnx =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var f.1,
                        Arg.imm 16, ()) } fun off0 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vPtr,
                        Arg.var off0.1, ()) } fun a0 =>
                      Expr.load i64 (Arg.var a0.1) fun vu =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
                        (Arg.var vu, Arg.var (BitVec.ofInt 64 uc), ()) } fun cu =>
                      Expr.jnz (Arg.var cu.1)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var f.1, Arg.imm 16, ()) } fun off1 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var vPtr, Arg.var off1.1, ()) } fun a1 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var a1.1, Arg.imm 8, ()) } fun a1v =>
                         Expr.load i64 (Arg.var a1v.1) fun vv =>
                         Expr.let_ (Op.mk
                           (OpCode.cmp .eq i64 .bool rfl)
                           (Arg.var vv, Arg.var (BitVec.ofInt 64 vc), ())) fun cv =>
                         Expr.jnz (Arg.var cv.1)
                           (Expr.jump Jbr.1 (mkBrk f.1 f.1))
                           (Expr.jump Jnx.1 ()))
                        (Expr.jump Jnx.1 ())))
                  (Expr.jump Jbr.1 (mkBrk nVBv f.1)))
              Blocks.nil)
            (fun Jf => Expr.jump Jf.1 (Arg.imm 0, ())))) m := by
  let pt : VkceUvPtModel := ⟨uc, vc⟩
  apply wp_join_group (ts := [i64, i64])
    (P := fun p mf => m = mf ∧
      (match vkceFindVert verts pt with
       | some idx => (getId p).toNat = idx ∧ idx < verts.length
       | none => getId p = nVBv))
  · rintro _ p _ ⟨rfl, hFind⟩
    apply wp_join_group (ts := [i64])
      (P := fun (nV1Bv, ()) m1 =>
        ∃ verts1 : List VkceUvPtModel,
          vkceInsertVert verts vCap pt = some ((getId p).toNat, verts1) ∧
          verts1.length = nV1Bv.toNat ∧ verts1.length ≤ vCap ∧
          verts.length ≤ verts1.length ∧ verts1.length ≤ verts.length + 1 ∧
          (getId p).toNat < verts1.length ∧
          (VkceUvPtArrayAt vPtr verts1 ⋆
           VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts1.length)) (vCap - verts1.length) ⋆
             Frame) m1)
    · rintro _ ⟨nV1Bv, ⟨⟩⟩ m1 ⟨verts1, hIns, hL1, hLe1, hGe0, hUp1, hIdLt, hM1⟩
      exact hCont p (nV1Bv, ()) verts1 m1 hIns hL1 hLe1 hGe0 hUp1 hIdLt hM1
    · intro _ _hJins
      exact vkce_arr_vert_insert_wp hVLen hVLe hvCap64 hV1024 hUc hVc hFind hMem hFail
        (fun nV1Bv verts1 m1 hIns hL1 hLe1 hGe0 hUp1 hIdLt hM1 =>
          _hJins (nV1Bv, ()) m1 ⟨verts1, hIns, hL1, hLe1, hGe0, hUp1, hIdLt, hM1⟩)
  · intro _ _hJbr
    exact vkce_arr_vert_search_wp mkBrk hVLen hV1024 hUc hVc (fperm% hMem : (VkceUvPtArrayAt vPtr
      verts ⋆ _) m)
      (fun fBv hfLt hFind => _hJbr _ m ⟨rfl, by rw [hFind, hGet]; exact ⟨rfl, hfLt⟩⟩)
      (fun fBv hNone => _hJbr _ m ⟨rfl, by rw [hNone, hGet]⟩)

/-- Pure helper: appending twin pair `(he0, he1)` preserves all half-edge index & twin invariants.
-/
private theorem vkce_arr_hes_append_pair_ok {hes : List VkceUvHeModel}
    {nVerts nVerts2 nSegs i id0 id1 : Nat}
    (hHLen : hes.length = 2 * i) (hVLe : nVerts ≤ nVerts2)
    (hiLt : i < nSegs) (hId0 : id0 < nVerts2) (hId1 : id1 < nVerts2)
    (hBas : ∀ h, (hh : h < hes.length) →
      hes[h].v0 < nVerts ∧ hes[h].v1 < nVerts ∧ hes[h].twin < hes.length ∧
      hes[h].next < hes.length ∧ hes[h].prev < hes.length ∧
      hes[h].segId < nSegs ∧ hes[h].dirSense ≤ 1)
    (hTw : ∀ h, (hh : h < hes.length) → (hes.getD (hes[h].twin) default).twin = h ∧
      hes[h].twin ≠ h) :
    let h0 := 2 * i; let h1 := h0 + 1
    let he0 : VkceUvHeModel := ⟨id0, id1, h1, h0, h0, 0, i, 0⟩
    let he1 : VkceUvHeModel := ⟨id1, id0, h0, h1, h1, 0, i, 1⟩
    let hes' := hes ++ [he0, he1]
    (∀ h, (hh : h < hes'.length) →
      hes'[h].v0 < nVerts2 ∧ hes'[h].v1 < nVerts2 ∧ hes'[h].twin < hes'.length ∧
      hes'[h].next < hes'.length ∧ hes'[h].prev < hes'.length ∧
      hes'[h].segId < nSegs ∧ hes'[h].dirSense ≤ 1) ∧
    (∀ h, (hh : h < hes'.length) → (hes'.getD (hes'[h].twin) default).twin = h ∧
      hes'[h].twin ≠ h) := by
  intro h0 h1 he0 he1 hes'
  have hLenA : (hes ++ [he0, he1]).length = hes.length + 2 := by simp
  refine ⟨fun h hh => ?_, fun h hh => ?_⟩
  · have hh' : h < hes.length + 2 := by simpa [hes'] using hh
    by_cases hlt : h < hes.length
    · dsimp only [hes']; rw [List.getElem_append_left hlt]; have hb := hBas h hlt
      exact ⟨by omega, by omega, by omega, by omega, by omega, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
    · dsimp only [hes']; rw [List.getElem_append_right (by omega)]
      by_cases h0e : h = hes.length
      · subst h0e; simp [he0, h0, h1, hHLen]; omega
      · have hEqH : h = hes.length + 1 := by omega
        subst hEqH; simp [he1, h0, h1, hHLen]; omega
  · have hh' : h < hes.length + 2 := by simpa [hes'] using hh
    by_cases hlt : h < hes.length
    · have hTwLt : (hes[h]'hlt).twin < hes.length := (hBas h hlt).2.2.1
      have hPrevTw := hTw h hlt
      dsimp only [hes']; rw [List.getElem_append_left hlt]
      refine ⟨?_, hPrevTw.2⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_append_left hTwLt]
      simpa [List.getD_eq_getElem?_getD, hTwLt] using hPrevTw.1
    · dsimp only [hes']; rw [List.getElem_append_right (by omega)]
      by_cases h0e : h = hes.length
      · subst h0e
        refine ⟨?_, by simp [he0, h0, h1, hHLen]⟩
        simp [he0, he1, h0, h1, hHLen, List.getD_eq_getElem?_getD, List.getElem_append_right]
      · have hEqH : h = hes.length + 1 := by omega
        subst hEqH
        refine ⟨?_, by simp [he1, h0, h1, hHLen]⟩
        simp [he0, he1, h0, h1, hHLen, List.getD_eq_getElem?_getD, List.getElem_append_right]

/-- Pure helper: collapse half-edge / pt / ord / vis slots after `arrange_link_verts` failure. -/
private theorem vkce_arr_collapse_link_fail {pScr vPtr oPtr visPtr pHes pLoops : BitVec 64}
    {vCap nV nHes heCap loopCap nL pad : Nat} {verts : List VkceUvPtModel}
    {R : Mem 64 → Prop} {mR m : Mem 64}
    (hRmR : R mR) (hVLe : verts.length ≤ vCap) (hHeCap : nHes ≤ heCap)
    (hm : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nHes nL pad ⋆
      VkceUvPtArrayAt vPtr verts ⋆
      VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
      VkceWord64Slots oPtr nHes ⋆
      VkceWord64Slots (oPtr + BitVec.ofNat 64 (8 * nHes)) (heCap - nHes) ⋆
      VkceWord64Slots visPtr heCap ⋆
      VkceUvHeSlots pHes nHes ⋆
      VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes) ⋆
      VkceUvLoopSlots pLoops loopCap ⋆ Eq mR) m) :
    (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nHes nL pad ⋆
     VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr heCap ⋆
     VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes heCap ⋆
     VkceUvLoopSlots pLoops loopCap ⋆ R) m := by
  have hOrd : (VkceWord64Slots oPtr heCap ⋆
      (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nHes nL pad ⋆
       VkceUvPtArrayAt vPtr verts ⋆
       VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
       VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes nHes ⋆
       VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes) ⋆
       VkceUvLoopSlots pLoops loopCap ⋆ Eq mR)) m := by
    have h1 : ((VkceWord64Slots oPtr nHes ⋆
      VkceWord64Slots (oPtr + BitVec.ofNat 64 (8 * nHes)) (heCap - nHes)) ⋆
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nHes nL pad ⋆
         VkceUvPtArrayAt vPtr verts ⋆
         VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
         VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes nHes ⋆
         VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes) ⋆
         VkceUvLoopSlots pLoops loopCap ⋆ Eq mR)) m := by fperm hm
    obtain ⟨ma, mb, hu, hdj, hJ, hP⟩ := sep_iff.mp h1
    exact sep_iff.mpr ⟨ma, mb, hu, hdj, vkce_word64Slots_join hHeCap hJ, hP⟩
  have hHe : (VkceUvHeSlots pHes heCap ⋆
      (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nHes nL pad ⋆
       VkceUvPtArrayAt vPtr verts ⋆
       VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
       VkceWord64Slots oPtr heCap ⋆ VkceWord64Slots visPtr heCap ⋆
       VkceUvLoopSlots pLoops loopCap ⋆ Eq mR)) m := by
    have h1 : ((VkceUvHeSlots pHes nHes ⋆
      VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes)) ⋆
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nHes nL pad ⋆
         VkceUvPtArrayAt vPtr verts ⋆
         VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
         VkceWord64Slots oPtr heCap ⋆ VkceWord64Slots visPtr heCap ⋆
         VkceUvLoopSlots pLoops loopCap ⋆ Eq mR)) m := by fperm hOrd
    obtain ⟨ma, mb, hu, hdj, hJ, hP⟩ := sep_iff.mp h1
    exact sep_iff.mpr ⟨ma, mb, hu, hdj, vkce_heSlots_join hHeCap hJ, hP⟩
  have hPt : (VkceUvPtSlots vPtr vCap ⋆
      (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nHes nL pad ⋆
       VkceWord64Slots oPtr heCap ⋆ VkceWord64Slots visPtr heCap ⋆
       VkceUvHeSlots pHes heCap ⋆ VkceUvLoopSlots pLoops loopCap ⋆ Eq mR)) m := by
    have h1 : (VkceUvPtArrayAt vPtr verts ⋆
        (VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
         VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nHes nL pad ⋆
         VkceWord64Slots oPtr heCap ⋆ VkceWord64Slots visPtr heCap ⋆
         VkceUvHeSlots pHes heCap ⋆ VkceUvLoopSlots pLoops loopCap ⋆ Eq mR)) m := by fperm hHe
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp h1
    have h2 : ((VkceUvPtSlots vPtr verts.length ⋆
      VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length)) ⋆
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nHes nL pad ⋆
         VkceWord64Slots oPtr heCap ⋆ VkceWord64Slots visPtr heCap ⋆
         VkceUvHeSlots pHes heCap ⋆ VkceUvLoopSlots pLoops loopCap ⋆ Eq mR)) m := by
      have := sep_iff.mpr ⟨m1, m2, hu, hdj, vkce_ptArray_to_slots hA, hB⟩; fperm this
    obtain ⟨m3, m4, hu3, hdj3, hJ, hP⟩ := sep_iff.mp h2
    exact sep_iff.mpr ⟨m3, m4, hu3, hdj3, vkce_ptSlots_join hVLe hJ, hP⟩
  exact vkce_arr_collapse_raw hRmR (by fperm hPt)

/-- Helper 11c4: Post-Loop-3 stage: store `n_verts`/`n_hes`, call `arrange_link_verts`, branch to
trace. -/
private theorem vkce_arr_post_loop3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pSegs pHes pLoops pScr vPtr oPtr visPtr nVBv : BitVec 64}
    {desc : VkceUvArrDescModel} {segs : List VkceUvSegModel}
    {verts : List VkceUvPtModel} {hes : List VkceUvHeModel}
    {vCap nV0 nH0 nL0 pad0 : Nat} {R : Mem 64 → Prop} {mR m3 : Mem 64}
    {traceExpr : Expr Val Cont [i64]}
    (hLinkVerts : Γ.Has "brep_vkce_arrange_link_verts" vkceArrangeLinkVertsSpec)
    (hRmR : R mR) (hSegsRo : VkceUvSegRoArrayAt pSegs segs mR)
    (hSegs1 : 1 ≤ segs.length) (hSegsMax : segs.length ≤ 512)
    (hHeCap : 2 * segs.length ≤ desc.heCap) (hVLen : verts.length = nVBv.toNat)
    (hVLe : verts.length ≤ vCap) (hV2s : verts.length ≤ 2 * segs.length)
    (hHLen2 : hes.length = 2 * segs.length)
    (hAllSegVal : ∀ k, (hk : k < segs.length) → VkceUvSegValid desc.uPeriod (segs[k]'hk))
    (hBas3 : ∀ h, (hh : h < hes.length) →
      hes[h].v0 < verts.length ∧ hes[h].v1 < verts.length ∧ hes[h].twin < hes.length ∧
      hes[h].next < hes.length ∧ hes[h].prev < hes.length ∧
      hes[h].segId < segs.length ∧ hes[h].dirSense ≤ 1)
    (hTw3 : ∀ h, (hh : h < hes.length) → (hes.getD (hes[h].twin) default).twin = h ∧
      hes[h].twin ≠ h)
    (hMem3 : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆
      VkceUvPtArrayAt vPtr verts ⋆
      VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
      VkceWord64Slots oPtr desc.heCap ⋆ VkceWord64Slots visPtr desc.heCap ⋆
      VkceUvHeArrayAt pHes hes ⋆
      VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes.length)) (desc.heCap - hes.length) ⋆
      VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR) m3)
    (hFailLink : vkceLinkAllVerts segs hes verts.length = none →
      ∀ mFail,
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length (2 * segs.length) nL0 pad0 ⋆
         VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr desc.heCap ⋆
         VkceWord64Slots visPtr desc.heCap ⋆ VkceUvHeSlots pHes desc.heCap ⋆
         VkceUvLoopSlots pLoops desc.loopCap ⋆ R) mFail → Q (7#64, ()) mFail)
    (hContTrace : ∀ hes1 mLkOk,
      vkceLinkAllVerts segs hes verts.length = some hes1 →
      hes1.length = 2 * segs.length →
      (∀ h, (hh : h < hes1.length) →
        hes1[h].v0 < verts.length ∧ hes1[h].v1 < verts.length ∧ hes1[h].twin < hes1.length ∧
        hes1[h].next < hes1.length ∧ hes1[h].prev < hes1.length ∧
        hes1[h].segId < segs.length ∧ hes1[h].dirSense ≤ 1) →
      (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length hes1.length nL0 pad0 ⋆
       VkceUvPtArrayAt vPtr verts ⋆
       VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
       VkceWord64Slots oPtr desc.heCap ⋆ VkceWord64Slots visPtr desc.heCap ⋆
       VkceUvHeArrayAt pHes hes1 ⋆
       VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes1.length)) (desc.heCap - hes1.length) ⋆
       VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR) mLkOk →
      wp Γ Q X traceExpr mLkOk) :
    let nHesBv := BitVec.ofNat 64 segs.length * (2 : BitVec 64)
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.imm 32,
        ()) } fun pnv =>
       Expr.store (t := i64) (Arg.var nVBv) (Arg.var pnv.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.imm 40,
         ()) } fun pnh =>
       Expr.store (t := i64) (Arg.var nHesBv) (Arg.var pnh.1) <|
       Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkce_arrange_link_verts"
         (Arg.var pSegs, Arg.var pHes, Arg.var nHesBv, Arg.var pScr, ()) fun lrc =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args := (Arg.var lrc.1,
         Arg.imm 1, ()) } fun clrc =>
       Expr.jnz (Arg.var clrc.1) (Expr.ret (Arg.var lrc.1, ())) traceExpr) m3 := by
  intro nHesBv
  have hnHesBvEq : nHesBv = BitVec.ofNat 64 (2 * segs.length) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [nHesBv]; simp; omega
  obtain ⟨oNv, sNv⟩ := vkce_arr_scr_store_nv (nV' := verts.length) (by omega)
    (fperm% hMem3 : (VkceUvArrScratchHdrAt pScr _ _ _ _ _ _ _ _ ⋆ _) m3)
  rw [show BitVec.ofNat 64 verts.length = nVBv from by
    rw [hVLen];
    exact BitVec.eq_of_toNat_eq (by simp)] at sNv
  obtain ⟨oNh, sNh⟩ := vkce_arr_scr_store_nh (nH' := hes.length) (by omega) sNv
  rw [show BitVec.ofNat 64 hes.length = nHesBv from by rw [hHLen2, hnHesBvEq]] at sNh
  let Rlink : Mem 64 → Prop :=
    VkceUvPtArrayAt vPtr verts ⋆
    VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
    VkceWord64Slots (oPtr + BitVec.ofNat 64 (8 * (2 * segs.length))) (desc.heCap -
      2 * segs.length) ⋆
    VkceWord64Slots visPtr desc.heCap ⋆
    VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * (2 * segs.length))) (desc.heCap - 2 * segs.length) ⋆
    VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR
  rw [hHLen2] at sNh
  obtain ⟨ma, mb, hu, hdj, hOS, hRest⟩ :=
    sep_iff.mp (fperm% sNh : (VkceWord64Slots oPtr desc.heCap ⋆ _) _)
  have hSp := vkce_word64Slots_split hHeCap hOS
  have hSplitLink := sep_iff.mpr ⟨ma, mb, hu, hdj, hSp, hRest⟩
  have hJoinOrd : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
      (VkceWord64Slots oPtr (2 * segs.length) ⋆
       VkceWord64Slots (oPtr + BitVec.ofNat 64 (8 * (2 * segs.length))) (desc.heCap -
         2 * segs.length) ⋆ P) mz →
      (VkceWord64Slots oPtr desc.heCap ⋆ P) mz := by
    intro P mz hz
    have h1 : ((VkceWord64Slots oPtr (2 * segs.length) ⋆
        VkceWord64Slots (oPtr + BitVec.ofNat 64 (8 * (2 * segs.length))) (desc.heCap -
          2 * segs.length)) ⋆ P) mz := by fperm hz
    obtain ⟨ma, mb, hu, hdj, hJ, hP⟩ := sep_iff.mp h1
    exact sep_iff.mpr ⟨ma, mb, hu, hdj, vkce_word64Slots_join hHeCap hJ, hP⟩
  obtain ⟨mLk, mRl, huLk, hdjLk, hLkPre, hRlM⟩ :=
    sep_iff.mp (fperm% hSplitLink : ((VkceUvHeArrayAt pHes hes ⋆
      VkceWord64Slots oPtr (2 * segs.length) ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length (2 * segs.length) nL0 pad0) ⋆
        Rlink) _)
  have hSegsRl : VkceUvSegRoArrayAt pSegs segs mRl := vkce_arr_seg_frame (fperm% hRlM : (_ ⋆
    Eq mR) mRl) hSegsRo
  have hLkCallM := (fperm% (sep_iff.mpr ⟨mLk, mRl, huLk, hdjLk, hLkPre, rfl⟩) :
    (VkceUvHeArrayAt pHes hes ⋆ VkceWord64Slots oPtr (2 * segs.length) ⋆
     VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length (2 * segs.length) nL0 pad0 ⋆
       Eq mRl) _)
  have hLkCallH : VkceArr2Hold _ := ⟨hLkCallM⟩; clear hMem3 sNv sNh hSplitLink hLkPre hLkCallM
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_store64 oNv
    fsteps_nogrp; ftactic => apply vkce_wp_store64 oNh
    fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hLinkVerts; dsimp only [vals, Arg.val, vkceArrangeLinkVertsSpec]
      rw [hnHesBvEq]
      refine ⟨segs, hes, vPtr, oPtr, visPtr, vCap, verts.length, nL0, pad0, Rlink, mRl, hRlM,
        by rw [vkce_bv64_ofNat_toNat (by omega)]; exact hHLen2,
        by omega, by unfold vkceMaxSegs; omega,
        by rw [vkce_bv64_ofNat_toNat (by omega)],
        by rw [vkce_bv64_ofNat_toNat (by omega)]; omega,
        fun s hs => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs; have hv := hAllSegVal k hk
          exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩,
        fun he hmem => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem; have hb := hBas3 k hk
          exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩,
        fun h hh => by
          have hT := hTw3 h hh
          have hTwLt := (hBas3 h hh).2.2.1
          refine ⟨?_, hT.2⟩
          rw [List.getElem?_eq_getElem hTwLt, Option.map_some]
          have hEq := hT.1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTwLt, Option.getD_some] at hEq
          exact congrArg some hEq, hSegsRl,
        by rw [vkce_bv64_ofNat_toNat (by omega), ← hnHesBvEq]; exact hLkCallH.val, ?_⟩
      cases hLkRes : vkceLinkAllVerts segs hes verts.length with
      | none =>
        intro mFail hMemFail
        rw [vkce_bv64_ofNat_toNat (by omega)] at hMemFail
        dsimp only [Rlink] at hMemFail
        have hFailM := vkce_arr_collapse_link_fail (nHes := 2 * segs.length) (heCap :=
          desc.heCap) hRmR hVLe hHeCap (by fperm hMemFail)
        have hQ7 := hFailLink hLkRes mFail hFailM
        clear hMemFail hFailM
        apply wp_let_cmp _ _ _ _ _ _ rfl
        exact wp_jnz_of (fun _ => hQ7) (fun h => by cases h)
      | some hes1 =>
        intro mLkOk hMemLkOk
        rw [vkce_bv64_ofNat_toNat (by omega)] at hMemLkOk
        dsimp only [Rlink] at hMemLkOk
        have hOrdJ := hJoinOrd (fperm% hMemLkOk)
        have ⟨hH1Len, hBas1⟩ := vkce_linkAllVerts_preserves_bounds hLkRes hBas3
        have hH1Len2 : hes1.length = 2 * segs.length := by omega
        have hMPreTr : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length hes1.length
          nL0 pad0 ⋆
            VkceUvPtArrayAt vPtr verts ⋆
            VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
            VkceWord64Slots oPtr desc.heCap ⋆ VkceWord64Slots visPtr desc.heCap ⋆
            VkceUvHeArrayAt pHes hes1 ⋆
            VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes1.length)) (desc.heCap - hes1.length) ⋆
            VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR) mLkOk := by
          rw [hH1Len2]; fperm hOrdJ
        have hDone := hContTrace hes1 mLkOk hLkRes hH1Len2 hBas1 hMPreTr
        clear hMemLkOk hOrdJ hMPreTr
        apply wp_let_cmp _ _ _ _ _ _ rfl
        exact wp_jnz_of (fun h => by cases h) (fun _ => hDone)

/-- Helper 11c: Pairwise non-crossing Loop 2 (continuation-parameterized). -/
private theorem vkce_arr_loop2_noncross_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pSegs : BitVec 64} {segs : List VkceUvSegModel} {uPeriod : Int}
    {m : Mem 64} {cont : Expr Val Cont [i64]}
    (hNonCross : Γ.Has "brep_vkce_segs_noncrossing" vkceSegsNoncrossingSpec)
    (hSegs1 : 1 ≤ segs.length) (hSegsMax : segs.length ≤ 512)
    (hUp0 : 0 ≤ uPeriod) (hUpB : uPeriod ≤ 268435456)
    (hSegsRo : VkceUvSegRoArrayAt pSegs segs m)
    (hSegsVal : ∀ k, (hk : k < segs.length) → VkceUvSegValid uPeriod (segs[k]'hk))
    (hFail : ¬ (∀ i j, (hi : i < segs.length) → (hj : j < segs.length) → i < j →
        vkceSegsNoncrossingB (segs[i]'hi) (segs[j]'hj) uPeriod = true) → Q (7#64, ()) m)
    (hCont : (∀ i j, (hi : i < segs.length) → (hj : j < segs.length) → i < j →
        vkceSegsNoncrossingB (segs[i]'hi) (segs[j]'hj) uPeriod = true) → wp Γ Q X cont m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Ji => Blocks.cons
          (fun i =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                        args := (Arg.var i.1, Arg.var (BitVec.ofNat 64 segs.length), ()) } fun ci =>
            Expr.jnz (Arg.var ci.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var i.1,
                Arg.imm 1, ()) } fun j0 =>
               Expr.group (sig := [[i64]])
                 (fun Jj => Blocks.cons
                   (fun j =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                                 args := (Arg.var j.1, Arg.var (BitVec.ofNat 64 segs.length),
                                   ()) } fun cj =>
                     Expr.jnz (Arg.var cj.1)
                       (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var i.1,
                         Arg.imm 48, ()) } fun oi =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pSegs, Arg.var oi.1, ()) } fun ai =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j.1,
                          Arg.imm 48, ()) } fun oj =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pSegs, Arg.var oj.1, ()) } fun aj =>
                        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkce_segs_noncrossing"
                          (Arg.var ai.1, Arg.var aj.1, Arg.var (BitVec.ofInt 64 uPeriod),
                            ()) fun rc =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
                          (Arg.var rc.1, Arg.imm 0, ()) } fun cr =>
                        Expr.jnz (Arg.var cr.1) (Expr.ret (Arg.imm 7, ()))
                          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                            (Arg.var j.1, Arg.imm 1, ()) } fun j1 =>
                           Expr.jump Jj.1 (Arg.var j1.1, ())))
                       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var i.1,
                         Arg.imm 1, ()) } fun i1 =>
                        Expr.jump Ji.1 (Arg.var i1.1, ())))
                   Blocks.nil)
                 (fun Jj => Expr.jump Jj.1 (Arg.var j0.1, ())))
              cont)
          Blocks.nil)
        (fun Ji => Expr.jump Ji.1 (Arg.imm 0, ()))) m := by
  have hFailH : VkceArr2Hold _ := ⟨hFail⟩; clear hFail
  have hContH : VkceArr2Hold _ := ⟨hCont⟩; clear hCont
  apply vkce_wp_while_nat (ts := [i64])
    (I := fun (iBv, ()) ml =>
      m = ml ∧ iBv.toNat ≤ segs.length ∧
      ∀ a b, (ha : a < segs.length) → (hb : b < segs.length) → a < iBv.toNat → a < b →
        vkceSegsNoncrossingB (segs[a]'ha) (segs[b]'hb) uPeriod = true)
    (V := fun (iBv, ()) _ => segs.length - iBv.toNat)
  · refine ⟨rfl, by simp [Arg.val], fun _ _ _ _ h => by simp [Arg.val] at h⟩
  · rintro _Ji ⟨iBv, ⟨⟩⟩ _ ⟨rfl, hiLe, hPrevI⟩ ihI
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hiLt : iBv.toNat < segs.length := by rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
          have hi1 : (iBv + (1 : BitVec 64)).toNat = iBv.toNat + 1 := vkce_bv64_add1_toNat (x :=
            iBv) (by omega)
          apply vkce_wp_while_nat (ts := [i64])
            (I := fun (jBv, ()) mj =>
              m = mj ∧ iBv.toNat + 1 ≤ jBv.toNat ∧ jBv.toNat ≤ segs.length ∧
              ∀ b, (hb : b < segs.length) → iBv.toNat < b → b < jBv.toNat →
                vkceSegsNoncrossingB (segs[iBv.toNat]'hiLt) (segs[b]'hb) uPeriod = true)
            (V := fun (jBv, ()) _ => segs.length - jBv.toNat)
          · dsimp only [vals, Arg.val, lift2]
            refine ⟨rfl, by rw [hi1]; exact Nat.le_refl _, by rw [hi1]; omega, fun _ _ h1 h2 =>
              by rw [hi1] at h2; omega⟩
          · rintro _Jj ⟨jBv, ⟨⟩⟩ _ ⟨rfl, hjGe, hjLe, hPrevJ⟩ ihJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hjLt : jBv.toNat < segs.length := by
                    rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
                  have hSi := hSegsRo iBv.toNat hiLt; rw [← vkce_bv64_mul_off pSegs iBv 48] at hSi
                  have hSj := hSegsRo jBv.toNat hjLt; rw [← vkce_bv64_mul_off pSegs jBv 48] at hSj
                  have hVi := hSegsVal iBv.toNat hiLt; have hVj := hSegsVal jBv.toNat hjLt
                  sym =>
                    fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hNonCross;
                        dsimp only [vals, Arg.val, vkceSegsNoncrossingSpec]
                      refine ⟨segs[iBv.toNat]'hiLt, segs[jBv.toNat]'hjLt, hSi, hSj,
                        by rw [vkce_bv64_ofInt_toInt ⟨by omega, by omega⟩]; exact hUp0,
                        by rw [vkce_bv64_ofInt_toInt ⟨by omega, by omega⟩]; exact hUpB,
                        hVi.1, hVi.2.1, hVi.2.2.1, hVi.2.2.2.1, hVj.1, hVj.2.1, hVj.2.2.1,
                          hVj.2.2.2.1, ?_⟩
                      rw [vkce_bv64_ofInt_toInt ⟨by omega, by omega⟩]
                    fsteps_nogrp
                    · ftactic =>
                        have hF : vkceSegsNoncrossingB (segs[iBv.toNat]'hiLt) (segs[jBv.toNat]'hjLt)
                          uPeriod = false := by
                          cases hB : vkceSegsNoncrossingB (segs[iBv.toNat]'hiLt)
                            (segs[jBv.toNat]'hjLt) uPeriod
                          · rfl
                          · rw [hB] at hc; cases hc
                        exact hFailH.val fun hAll => by
                          have := hAll iBv.toNat jBv.toNat hiLt hjLt (by
                            omega); rw [hF] at this;
                            cases this
                    · ftactic =>
                        have hT : vkceSegsNoncrossingB (segs[iBv.toNat]'hiLt) (segs[jBv.toNat]'hjLt)
                          uPeriod = true := by
                          cases hB : vkceSegsNoncrossingB (segs[iBv.toNat]'hiLt)
                            (segs[jBv.toNat]'hjLt) uPeriod
                          · exfalso; exact hc (by rw [hB]; rfl)
                          · rfl
                        have hj1 : (jBv + (1 : BitVec 64)).toNat = jBv.toNat + 1 :=
                          vkce_bv64_add1_toNat (x := jBv) (by omega)
                        refine ⟨⟨rfl, by rw [hj1]; omega, by rw [hj1]; omega, ?_⟩, by
                          rw [hj1];
                          omega⟩
                        intro b hb hgt hlt; rw [hj1] at hlt
                        by_cases heq : b = jBv.toNat
                        · subst heq; exact hT
                        · exact hPrevJ b hb hgt (by omega)
              · ftactic =>
                  have hjEq : jBv.toNat = segs.length := by
                    rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                  refine ⟨⟨rfl, by rw [hi1]; omega, ?_⟩, by rw [hi1]; omega⟩
                  intro a b ha hb hlt hab; rw [hi1] at hlt
                  by_cases heq : a = iBv.toNat
                  · subst heq; exact hPrevJ b hb hab (by omega)
                  · exact hPrevI a b ha hb (by omega) hab
      · ftactic =>
          have hiEq : iBv.toNat = segs.length := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
          exact hContH.val (fun a b ha hb hab => hPrevI a b ha hb (by omega) hab)

/-- Pure helper: extract scratch header + desc loads across all 4 `vkceArrangeUv2dSpec` cases. -/
private theorem vkce_arr_get_loads
    {pDesc pSegs pHes pLoops pScr vPtr oPtr visPtr : BitVec 64}
    {desc : VkceUvArrDescModel} {segs : List VkceUvSegModel}
    {vCap nV0 nH0 nL0 pad0 : Nat} {R : Mem 64 → Prop} {mR m : Mem 64} {Q : Post [i64]}
    (hDescRo : VkceUvArrDescRoAt pDesc desc mR)
    (hBody :
      if vPtr = 0#64 ∨ oPtr = 0#64 ∨ visPtr = 0#64 then
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆ Eq mR) m ∧
        Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
      else if desc.nSegs = 0 ∨ vkceMaxSegs < desc.nSegs ∨ desc.uPeriod < 0 ∨
          vkceUvBound < desc.uPeriod then
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆ Eq mR) m ∧
        Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
      else if desc.heCap < 2 * desc.nSegs ∨ desc.loopCap = 0 then
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆ Eq mR) m ∧
        Q (BitVec.ofNat 64 vkceErrCapacity, ()) m
      else
        segs.length = desc.nSegs ∧ VkceUvSegRoArrayAt pSegs segs mR ∧
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆
          VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr desc.heCap ⋆
          VkceWord64Slots visPtr desc.heCap ⋆ VkceUvHeSlots pHes desc.heCap ⋆
          VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR) m ∧
        let (rc, verts, hes, loops) := vkceArrangeUv2dEval desc segs vCap
        if rc = vkceOk then
          ∀ m', (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr
              verts.length hes.length loops.length pad0 ⋆
            VkceUvPtArrayAt vPtr verts ⋆
            VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
            VkceWord64Slots oPtr desc.heCap ⋆ VkceWord64Slots visPtr desc.heCap ⋆
            VkceUvHeArrayAt pHes hes ⋆
            VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes.length)) (desc.heCap - hes.length) ⋆
            VkceUvLoopArrayAt pLoops loops ⋆
            VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length))
              (desc.loopCap - loops.length) ⋆ R) m' → Q (BitVec.ofNat 64 vkceOk, ()) m'
        else
          ∀ m' nV' nH' nL',
            (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV' nH' nL' pad0 ⋆
              VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr desc.heCap ⋆
              VkceWord64Slots visPtr desc.heCap ⋆ VkceUvHeSlots pHes desc.heCap ⋆
              VkceUvLoopSlots pLoops desc.loopCap ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m') :
    (loadVal m i64 pScr = some vPtr ∧ loadVal m i64 (pScr + 16#64) = some oPtr ∧
      loadVal m i64 (pScr + 24#64) = some visPtr ∧ vCap < 2 ^ 64 ∧
      loadVal m i64 (pScr + 8#64) = some (BitVec.ofNat 64 vCap)) ∧
    VkceUvArrDescRoAt pDesc desc m := by
  have hScr : ∀ (P : Mem 64 → Prop),
      (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆ P) m →
      loadVal m i64 pScr = some vPtr ∧ loadVal m i64 (pScr + 16#64) = some oPtr ∧
      loadVal m i64 (pScr + 24#64) = some visPtr ∧ vCap < 2 ^ 64 ∧
      loadVal m i64 (pScr + 8#64) = some (BitVec.ofNat 64 vCap) := fun _ hm => by
    have hL := vkce_arr_scr_load hm
    exact ⟨hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2, hL.1, hL.2.2.2.2.2.2.1⟩
  by_cases h1 : vPtr = 0#64 ∨ oPtr = 0#64 ∨ visPtr = 0#64
  · rw [ite_eq_left h1] at hBody; exact ⟨hScr _ hBody.1, vkce_arr_desc_frame hBody.1 hDescRo⟩
  · rw [ite_eq_right h1] at hBody
    by_cases h2 : desc.nSegs = 0 ∨ vkceMaxSegs < desc.nSegs ∨ desc.uPeriod < 0 ∨
        vkceUvBound < desc.uPeriod
    · rw [ite_eq_left h2] at hBody; exact ⟨hScr _ hBody.1, vkce_arr_desc_frame hBody.1 hDescRo⟩
    · rw [ite_eq_right h2] at hBody
      by_cases h3 : desc.heCap < 2 * desc.nSegs ∨ desc.loopCap = 0
      · rw [ite_eq_left h3] at hBody; exact ⟨hScr _ hBody.1, vkce_arr_desc_frame hBody.1 hDescRo⟩
      · rw [ite_eq_right h3] at hBody
        exact ⟨hScr _ (fperm% hBody.2.2.1), vkce_arr_desc_frame (fperm% hBody.2.2.1) hDescRo⟩

private theorem vkce_arr_allSeg_true {segs : List VkceUvSegModel} {uPeriod : Int}
    (hAll : ∀ k, (hk : k < segs.length) → VkceUvSegValid uPeriod (segs[k]'hk)) :
    (segs.all fun s =>
      decide (vkceInUv s.u0) && decide (vkceInUv s.v0) &&
      decide (vkceInUv s.u1) && decide (vkceInUv s.v1) &&
      !(s.u0 == s.u1 && s.v0 == s.v1) &&
      (if decide (0 < uPeriod) then
         decide (0 ≤ s.u0) && decide (s.u0 ≤ uPeriod) &&
         decide (0 ≤ s.u1) && decide (s.u1 ≤ uPeriod)
       else true)) = true := by
  rw [List.all_eq_true]; intro s hs
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  have hv := hAll k hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩, hv.2.2.2.1⟩, ?_⟩, ?_⟩
  · by_cases hu : segs[k].u0 = segs[k].u1
    · exact Or.inr (by simp [show segs[k].v0 ≠ segs[k].v1 from fun h => hv.2.2.2.2.1 ⟨hu, h⟩])
    · exact Or.inl (by simp [hu])
  · split
    · rename_i hP; have hp := hv.2.2.2.2.2 hP; simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    · rfl

private theorem vkce_arr_allSeg_false {segs : List VkceUvSegModel} {uPeriod : Int}
    (hBad : ¬ ∀ k, (hk : k < segs.length) → VkceUvSegValid uPeriod (segs[k]'hk)) :
    (segs.all fun s =>
      decide (vkceInUv s.u0) && decide (vkceInUv s.v0) &&
      decide (vkceInUv s.u1) && decide (vkceInUv s.v1) &&
      !(s.u0 == s.u1 && s.v0 == s.v1) &&
      (if decide (0 < uPeriod) then
         decide (0 ≤ s.u0) && decide (s.u0 ≤ uPeriod) &&
         decide (0 ≤ s.u1) && decide (s.u1 ≤ uPeriod)
       else true)) = false := by
  cases hA : (segs.all _)
  · rfl
  · exfalso; apply hBad; intro k hk
    have hMem := List.all_eq_true.mp hA (segs[k]'hk) (List.getElem_mem hk)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq] at hMem
    refine ⟨hMem.1.1.1.1.1, hMem.1.1.1.1.2, hMem.1.1.1.2, hMem.1.1.2, ?_, ?_⟩
    · rintro ⟨e1, e2⟩; rcases hMem.1.2 with h1 | h2
      · simp [e1] at h1
      · simp [e2] at h2
    · intro hP; have h2 := hMem.2
      simp only [hP, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

private theorem vkce_arr_allNC_false {segs : List VkceUvSegModel} {nSegs : Nat} {uPeriod : Int}
    (hLen : segs.length = nSegs)
    (hBad : ¬ ∀ i j, (hi : i < segs.length) → (hj : j < segs.length) → i < j →
      vkceSegsNoncrossingB (segs[i]'hi) (segs[j]'hj) uPeriod = true) :
    ((List.range nSegs).all fun i => (List.range nSegs).all fun j =>
      if i < j then vkceSegsNoncrossingB (segs.getD i default) (segs.getD j default) uPeriod
      else true) = false := by
  cases hA : ((List.range nSegs).all _)
  · rfl
  · exfalso; apply hBad; intro i j hi hj hij
    have h1 := List.all_eq_true.mp hA i (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (by omega))
    simp only [hij, ↓reduceIte, List.getD_eq_getElem?_getD, hi, hj,
      getElem?_pos, Option.getD_some] at h2
    exact h2

private theorem vkce_arr_allNC_true {segs : List VkceUvSegModel} {nSegs : Nat} {uPeriod : Int}
    (hLen : segs.length = nSegs)
    (hAll : ∀ i j, (hi : i < segs.length) → (hj : j < segs.length) → i < j →
      vkceSegsNoncrossingB (segs[i]'hi) (segs[j]'hj) uPeriod = true) :
    ((List.range nSegs).all fun i => (List.range nSegs).all fun j =>
      if i < j then vkceSegsNoncrossingB (segs.getD i default) (segs.getD j default) uPeriod
      else true) = true := by
  rw [List.all_eq_true]; intro i hi; rw [List.all_eq_true]; intro j hj
  have hiL : i < segs.length := by have := List.mem_range.mp hi; omega
  have hjL : j < segs.length := by have := List.mem_range.mp hj; omega
  split
  · rename_i hij
    simp only [List.getD_eq_getElem?_getD, hiL, hjL, getElem?_pos, Option.getD_some]
    exact hAll i j hiL hjL hij
  · rfl

private theorem vkce_arr_evalBase_eq {desc : VkceUvArrDescModel} {segs : List VkceUvSegModel}
    {vCap : Nat}
    (hns1 : 1 ≤ desc.nSegs) (hnsM : desc.nSegs ≤ 512) (hUp0 : 0 ≤ desc.uPeriod)
    (hUpB : desc.uPeriod ≤ 268435456) (hHeCap : 2 * desc.nSegs ≤ desc.heCap)
    (hLpCap : 1 ≤ desc.loopCap) (hLen : segs.length = desc.nSegs) :
    vkceArrangeUv2dEval desc segs vCap =
      if !(segs.all fun s =>
        decide (vkceInUv s.u0) && decide (vkceInUv s.v0) &&
        decide (vkceInUv s.u1) && decide (vkceInUv s.v1) &&
        !(s.u0 == s.u1 && s.v0 == s.v1) &&
        (if decide (0 < desc.uPeriod) then
           decide (0 ≤ s.u0) && decide (s.u0 ≤ desc.uPeriod) &&
           decide (0 ≤ s.u1) && decide (s.u1 ≤ desc.uPeriod)
         else true)) then (vkceErrDegenerate, [], [], [])
      else
        let allNonCross := (List.range desc.nSegs).all fun i =>
          (List.range desc.nSegs).all fun j =>
            if i < j then vkceSegsNoncrossingB (segs.getD i default) (segs.getD j default)
              desc.uPeriod else true
        if !allNonCross then (vkceErrIntersect, [], [], [])
        else match vkceBuildInitHes segs desc.uPeriod vCap with
          | none => (vkceErrCapacity, [], [], [])
          | some (verts, hes0) => match vkceLinkAllVerts segs hes0 verts.length with
            | none => (vkceErrIntersect, verts, hes0, [])
            | some hes1 => match vkceTraceAllLoops segs hes1 desc.loopCap with
              | none => (vkceErrCapacity, verts, hes1, [])
              | some (hes2, loops) => (vkceOk, verts, hes2, loops) := by
  unfold vkceArrangeUv2dEval
  rw [ite_eq_right (by unfold vkceMaxSegs; omega),
    ite_eq_right (by unfold vkceUvBound; omega), ite_eq_right (by omega)]
  rfl

/-- 11. `brep_vkce_arrange_uv_2d`: exact 2D periodic-UV planar half-edge arrangement builder WP. -/
public theorem vkce_arrange_uv_2d_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vkce_mul128_hi" vkceMul128HiSpec)
    (hAdd128 : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec)
    (hNonCross : Γ.Has "brep_vkce_segs_noncrossing" vkceSegsNoncrossingSpec)
    (hLinkVerts : Γ.Has "brep_vkce_arrange_link_verts" vkceArrangeLinkVertsSpec) :
    ∀ xs m Q X, vkceArrangeUv2dSpec xs m Q X →
      Func.wp Γ brep_vkce_arrange_uv_2d.body xs m Q X := by
  dsimp [brep_vkce_arrange_uv_2d, vkceArrangeUv2dSpec]
  rintro ⟨pDesc, pSegs, pHes, pLoops, pScr, ⟨⟩⟩ m Q X hPre
  dsimp only at hPre
  unfold Func.wp brep_vkce_arrange_uv_2d_body; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic => rw [ite_eq_left (Or.inl (show pDesc = 0#64 from hc))] at hPre; exact hPre
    · ftactic => rw [ite_eq_left (Or.inr (Or.inl (show pSegs = 0#64 from hc)))] at hPre; exact hPre
    · ftactic =>
        rw [ite_eq_left (Or.inr (Or.inr (Or.inl (show pHes = 0#64 from hc))))] at hPre;
        exact hPre
    · ftactic => rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl (show pLoops =
        0#64 from hc)))))] at hPre; exact hPre
    · ftactic => rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (show pScr =
        0#64 from hc)))))] at hPre; exact hPre
    · ftactic =>
        rename_i hNd hNs hNh hNl
        have hNotNull : ¬ (pDesc = 0#64 ∨ pSegs = 0#64 ∨ pHes = 0#64 ∨ pLoops = 0#64 ∨ pScr =
          0#64) := by
          rintro (h | h | h | h | h) <;> contradiction
        rw [ite_eq_right hNotNull] at hPre
        obtain ⟨desc, segs, vPtr, oPtr, visPtr, vCap, nV0, nH0, nL0, pad0, R, mR, hRmR, hDescRo,
          hBody⟩ := hPre
        obtain ⟨⟨lvPtr, loPtr, lvisPtr, hvCap64, lvCap⟩, ⟨rnSegs, ruPer, rheCap, rlpCap, lnSegs,
          luPer, lheCap, llpCap⟩⟩ := vkce_arr_get_loads hDescRo hBody
        have hBodyH : VkceArr2Hold _ := ⟨hBody⟩; clear hBody
        sym =>
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lvPtr
          fsteps_nogrp
          · ftactic =>
              have hB := hBodyH.val;
              rw [ite_eq_left (Or.inl (show vPtr = 0#64 from hc))] at hB; exact hB.2
          · fsteps_nogrp; ftactic => apply vkce_wp_load64 loPtr
            fsteps_nogrp
            · ftactic =>
                have hB := hBodyH.val;
                rw [ite_eq_left (Or.inr (Or.inl (show oPtr = 0#64 from hc)))] at hB; exact hB.2
            · fsteps_nogrp; ftactic => apply vkce_wp_load64 lvisPtr
              fsteps_nogrp
              · ftactic =>
                  have hB := hBodyH.val;
                  rw [ite_eq_left (Or.inr (Or.inr (show visPtr = 0#64 from hc)))] at hB; exact hB.2
              · ftactic =>
                  rename_i hvNe hoNe
                  have hPtrsOk : ¬ (vPtr = 0#64 ∨ oPtr = 0#64 ∨ visPtr = 0#64) := by
                    rintro (h | h | h) <;> contradiction
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lnSegs
                fsteps_nogrp; ftactic => apply vkce_wp_load64 luPer
                fsteps_nogrp
                · ftactic =>
                    have h0 : desc.nSegs = 0 := by
                      have := congrArg BitVec.toNat hc
                      rw [vkce_bv64_ofNat_toNat rnSegs] at this; exact this
                    have hB := hBodyH.val
                    rw [ite_eq_right hPtrsOk, ite_eq_left (Or.inl h0)] at hB; exact hB.2
                · ftactic =>
                    rw [Nat.mod_eq_of_lt rnSegs, show (512 : BitVec 64).toNat = 512 from rfl] at hc
                    have hB := hBodyH.val
                    rw [ite_eq_right hPtrsOk, ite_eq_left (Or.inr (Or.inl (by omega)))] at hB
                    exact hB.2
                · ftactic =>
                    have hNeg : desc.uPeriod < 0 := (vkce_bv64_slt_iff ruPer (⟨by decide,
                      by decide⟩ : vkceInI64 0)).mp hc
                    have hB := hBodyH.val
                    rw [ite_eq_right hPtrsOk, ite_eq_left (Or.inr (Or.inr (Or.inl hNeg)))] at hB
                    exact hB.2
                · ftactic =>
                    rename_i hnsNe0 hnsLeB hupNotNeg
                    have hUp0 : 0 ≤ desc.uPeriod := by
                      by_cases hlt : desc.uPeriod < 0
                      · have hT := (vkce_bv64_slt_iff ruPer (⟨by decide,
                          by decide⟩ : vkceInI64 0)).mpr hlt
                        change (BitVec.ofInt 64 _).slt (0 : BitVec 64) = true at hT
                        rw [hT] at hupNotNeg; cases hupNotNeg
                      · omega
                    have hUpGt : vkceUvBound < desc.uPeriod := by
                      have hNat : (BitVec.ofInt 64 desc.uPeriod).toNat = desc.uPeriod.toNat := by
                        rw [BitVec.toNat_ofInt]
                        rw [Int.emod_eq_of_lt (by omega) (by omega)]
                      rw [hNat, show (268435456 : BitVec 64).toNat = 268435456 from rfl] at hc
                      unfold vkceUvBound; omega
                    have hB := hBodyH.val
                    rw [ite_eq_right hPtrsOk, ite_eq_left (Or.inr (Or.inr (Or.inr hUpGt)))] at hB
                    exact hB.2
                · ftactic =>
                    rename_i hnsNe0 hnsLeB hupNotNeg
                    have hns1 : 1 ≤ desc.nSegs := by
                      by_cases h0 : desc.nSegs = 0
                      · exfalso; exact hnsNe0 (by rw [h0]; rfl)
                      · omega
                    have hnsMax : desc.nSegs ≤ 512 := by
                      rw [Nat.mod_eq_of_lt rnSegs, show (512 : BitVec 64).toNat = 512 from rfl]
                        at hnsLeB; omega
                    have hUp0 : 0 ≤ desc.uPeriod := by
                      by_cases hlt : desc.uPeriod < 0
                      · have hT := (vkce_bv64_slt_iff ruPer (⟨by decide,
                          by decide⟩ : vkceInI64 0)).mpr hlt
                        change (BitVec.ofInt 64 _).slt (0 : BitVec 64) = true at hT
                        rw [hT] at hupNotNeg; cases hupNotNeg
                      · omega
                    have hUpB : desc.uPeriod ≤ 268435456 := by
                      have hNat : (BitVec.ofInt 64 desc.uPeriod).toNat = desc.uPeriod.toNat := by
                        rw [BitVec.toNat_ofInt]
                        rw [Int.emod_eq_of_lt (by omega) (by omega)]
                      rw [hNat, show (268435456 : BitVec 64).toNat = 268435456 from rfl] at hc
                      omega
                    have hDescOk : ¬ (desc.nSegs = 0 ∨ vkceMaxSegs < desc.nSegs ∨ desc.uPeriod < 0 ∨
                      vkceUvBound < desc.uPeriod) := by
                      unfold vkceMaxSegs vkceUvBound; omega
                  fsteps_nogrp; ftactic => apply vkce_wp_load64 lheCap
                  fsteps_nogrp
                  · ftactic =>
                      have hLt : desc.heCap < 2 * desc.nSegs := by
                        rw [Nat.mod_eq_of_lt rheCap, Nat.mod_eq_of_lt rnSegs,
                          show (2 : BitVec 64).toNat = 2 from rfl,
                          Nat.mod_eq_of_lt (by omega : desc.nSegs * 2 < 2 ^ 64)] at hc; omega
                      have hB := hBodyH.val
                      rw [ite_eq_right hPtrsOk, ite_eq_right hDescOk,
                        ite_eq_left (Or.inl hLt)] at hB; exact hB.2
                  · fsteps_nogrp; ftactic => apply vkce_wp_load64 llpCap
                    fsteps_nogrp
                    · ftactic =>
                        have h0 : desc.loopCap = 0 := by
                          have := congrArg BitVec.toNat hc
                          rw [vkce_bv64_ofNat_toNat rlpCap] at this; exact this
                        have hB := hBodyH.val
                        rw [ite_eq_right hPtrsOk, ite_eq_right hDescOk,
                          ite_eq_left (Or.inr h0)] at hB; exact hB.2
                    · ftactic =>
                        rename_i hHeGeB
                        have hHeCap : 2 * desc.nSegs ≤ desc.heCap := by
                          rw [Nat.mod_eq_of_lt rheCap, Nat.mod_eq_of_lt rnSegs,
                            show (2 : BitVec 64).toNat = 2 from rfl,
                            Nat.mod_eq_of_lt (by omega : desc.nSegs * 2 < 2 ^ 64)] at hHeGeB; omega
                        have hLpCap : 1 ≤ desc.loopCap := by
                          by_cases h0 : desc.loopCap = 0
                          · exfalso; exact hc (by rw [h0]; rfl)
                          · omega
                        have hCapOk : ¬ (desc.heCap < 2 * desc.nSegs ∨ desc.loopCap = 0) := by omega
                        have hB := hBodyH.val
                        rw [ite_eq_right hPtrsOk, ite_eq_right hDescOk, ite_eq_right hCapOk] at hB
                        obtain ⟨hSegsLen, hSegsRo, hMemRaw, hEvalPost⟩ := hB
                        clear hBodyH
                        have hSegsM := vkce_arr_seg_frame (fperm% hMemRaw : (_ ⋆ Eq mR) m) hSegsRo
                        have hEvalBase := vkce_arr_evalBase_eq (vCap := vCap)
                          hns1 hnsMax hUp0 hUpB hHeCap hLpCap hSegsLen
                        have hFailDegen : VkceArr2Hold (¬ (∀ k, (hk : k < segs.length) →
                          VkceUvSegValid desc.uPeriod (segs[k]'hk)) → Q (3#64, ()) m) :=
                          ⟨fun hBad => by
                            rw [hEvalBase, vkce_arr_allSeg_false hBad] at hEvalPost
                            simp only [Bool.not_false, ↓reduceIte, vkceErrDegenerate] at hEvalPost
                            exact hEvalPost m nV0 nH0 nL0 (vkce_arr_collapse_raw hRmR hMemRaw)⟩
                        have hMemRawH : VkceArr2Hold _ := ⟨hMemRaw⟩; clear hMemRaw
                        have hEvalPostH : VkceArr2Hold _ := ⟨hEvalPost⟩; clear hEvalPost
                        rw [← hSegsLen]
                        apply vkce_arr_loop1_seg_valid_wp (by omega) (by omega) ruPer hSegsM
                          hFailDegen.val
                        intro hAllSegVal
                        have hAllSegB := vkce_arr_allSeg_true hAllSegVal
                        apply vkce_arr_loop2_noncross_wp hNonCross (by omega) (by omega) hUp0 hUpB
                          hSegsM hAllSegVal
                        · intro hBadNC
                          have hEP := hEvalPostH.val
                          rw [hEvalBase, hAllSegB, vkce_arr_allNC_false hSegsLen hBadNC] at hEP
                          dsimp only [vkceErrIntersect, vkceOk] at hEP
                          exact hEP m nV0 nH0 nL0 (vkce_arr_collapse_raw hRmR hMemRawH.val)
                        · intro hAllNC
                          have hAllNCT := vkce_arr_allNC_true hSegsLen hAllNC
                          -- Simplify `hEvalPost` to depend only on `vkceBuildInitHes`!
                          have hEvalMid : vkceArrangeUv2dEval desc segs vCap =
                              match vkceBuildInitHes segs desc.uPeriod vCap with
                              | none => (vkceErrCapacity, [], [], [])
                              | some (verts, hes0) =>
                                match vkceLinkAllVerts segs hes0 verts.length with
                                | none => (vkceErrIntersect, verts, hes0, [])
                                | some hes1 => match vkceTraceAllLoops segs hes1 desc.loopCap with
                                  | none => (vkceErrCapacity, verts, hes1, [])
                                  | some (hes2, loops) => (vkceOk, verts, hes2, loops) := by
                            rw [hEvalBase, hAllSegB, hAllNCT]; rfl
                          generalize hInitEq : vkceBuildInitHes segs desc.uPeriod vCap =
                            initRes at hEvalMid
                          have hCapFail3 : VkceArr2Hold (initRes = none →
                              ∀ mx nV' nH' nL',
                                (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV' nH' nL' pad0 ⋆
                                 VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr desc.heCap ⋆
                                 VkceWord64Slots visPtr desc.heCap ⋆ VkceUvHeSlots pHes desc.heCap ⋆
                                 VkceUvLoopSlots pLoops desc.loopCap ⋆ R) mx → Q (5#64, ()) mx) :=
                            ⟨fun hNone => by
                              have hEP := hEvalPostH.val; rw [hEvalMid, hNone] at hEP
                              dsimp only [vkceErrCapacity, vkceOk] at hEP; exact hEP⟩
                          have hM3Init : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0
                            nL0 pad0 ⋆
                              VkceUvPtArrayAt vPtr [] ⋆
                                VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * 0)) (vCap - 0) ⋆
                              VkceWord64Slots oPtr desc.heCap ⋆ VkceWord64Slots visPtr desc.heCap ⋆
                              VkceUvHeArrayAt pHes [] ⋆
                                VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * 0)) (desc.heCap - 0) ⋆
                              VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR) m := by
                            simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
                              VkceUvPtArrayAt, VkceUvHeArrayAt]
                            have := hMemRawH.val; fperm this
                          have hM3InitH : VkceArr2Hold _ := ⟨hM3Init⟩; clear hM3Init hMemRawH
                          sym =>
                            fsteps_nogrp; ftactic => apply vkce_wp_load64 lvPtr
                            fsteps_nogrp; ftactic => apply vkce_wp_load64 lvCap
                            fsteps_nogrp; ftactic =>
                              -- Loop 3: vertex dedup + build initial twin half-edges
                              apply vkce_wp_while_nat (ts := [i64, i64])
                                (I := fun (iBv, nVBv, ()) m3 =>
                                  iBv.toNat ≤ segs.length ∧
                                  ∃ (verts : List VkceUvPtModel) (hes : List VkceUvHeModel),
                                    verts.length = nVBv.toNat ∧ verts.length ≤ vCap ∧
                                      verts.length ≤ 2 * iBv.toNat ∧
                                    hes.length = 2 * iBv.toNat ∧
                                    (∀ h, (hh : h < hes.length) →
                                      hes[h].v0 < verts.length ∧ hes[h].v1 < verts.length ∧
                                        hes[h].twin < hes.length ∧
                                      hes[h].next < hes.length ∧ hes[h].prev < hes.length ∧
                                      hes[h].segId < segs.length ∧ hes[h].dirSense ≤ 1) ∧
                                    (∀ h, (hh : h < hes.length) →
                                      (hes.getD (hes[h].twin) default).twin = h ∧ hes[h].twin ≠ h) ∧
                                    vkceBuildInitHes.go desc.uPeriod vCap iBv.toNat verts hes
                                      (segs.drop iBv.toNat) = initRes ∧
                                    (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0
                                      pad0 ⋆
                                     VkceUvPtArrayAt vPtr verts ⋆
                                     VkceUvPtSlots (vPtr +
                                       BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
                                     VkceWord64Slots oPtr desc.heCap ⋆
                                       VkceWord64Slots visPtr desc.heCap ⋆
                                     VkceUvHeArrayAt pHes hes ⋆
                                     VkceUvHeSlots (pHes +
                                       BitVec.ofNat 64 (64 * hes.length)) (desc.heCap -
                                         hes.length) ⋆
                                     VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR) m3)
                                (V := fun (iBv, _, ()) _ => segs.length - iBv.toNat)
                              · dsimp only [vals, Arg.val]
                                have h0N : (0 : BitVec 64).toNat = 0 := rfl
                                refine ⟨by rw [h0N]; omega, [], [], by rw [h0N]; rfl, by simp,
                                  by simp, by rw [h0N]; rfl, fun _ hh => by simp at hh,
                                  fun _ hh => by simp at hh,
                                  by rw [h0N]; simpa [vkceBuildInitHes] using hInitEq, hM3InitH.val⟩
                              · rintro _J3 ⟨iBv, nVBv, ⟨⟩⟩ m3 ⟨hiLe, verts, hes, hVLen, hVLe, hV2i,
                                  hHLen,
                                  hBas3, hTw3, hGo3, hMem3⟩ ih3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hiLt : iBv.toNat < segs.length := by
                                        rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
                                      rw [List.drop_eq_getElem_cons hiLt] at hGo3
                                      unfold vkceBuildInitHes.go at hGo3
                                      have hSegs3 := vkce_arr_seg_frame (fperm% hMem3 : (_ ⋆
                                        Eq mR) m3) hSegsRo
                                      have hSi := hSegs3 iBv.toNat hiLt;
                                        rw [← vkce_bv64_mul_off pSegs iBv 48] at hSi
                                      have hVi := hAllSegVal iBv.toNat hiLt
                                      have hU0C : vkceInI64 (vkceCanonU (segs[iBv.toNat]'hiLt).u0
                                        desc.uPeriod) := by
                                        unfold vkceCanonU; split
                                        · exact ⟨by decide, by decide⟩
                                        · exact hSi.1
                                      have hU1C : vkceInI64 (vkceCanonU (segs[iBv.toNat]'hiLt).u1
                                        desc.uPeriod) := by
                                        unfold vkceCanonU; split
                                        · exact ⟨by decide, by decide⟩
                                        · exact hSi.2.2.1
                                      have hMem3H : VkceArr2Hold _ := ⟨hMem3⟩; clear hMem3
                                      sym =>
                                        fsteps_nogrp; ftactic =>
                                          apply vkce_wp_load64 hSi.2.2.2.2.2.2.1
                                        fsteps_nogrp; ftactic =>
                                          apply wp_join_group (ts := [i64])
                                            (P := fun (u0cB, ()) mC => m3 = mC ∧
                                              u0cB =
                                                BitVec.ofInt 64 (vkceCanonU
                                                  (segs[iBv.toNat]'hiLt).u0 desc.uPeriod))
                                          · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                            sym =>
                                              fsteps_nogrp; ftactic =>
                                                apply vkce_wp_load64 hSi.2.2.2.2.2.2.2.1
                                              fsteps_nogrp; ftactic =>
                                                apply vkce_wp_load64 hSi.2.2.2.2.2.2.2.2.1
                                              fsteps_nogrp; ftactic =>
                                                apply wp_join_group (ts := [i64])
                                                  (P := fun (u1cB, ()) mC => m3 = mC ∧
                                                    u1cB =
                                                      BitVec.ofInt 64 (vkceCanonU
                                                        (segs[iBv.toNat]'hiLt).u1 desc.uPeriod))
                                                · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                                  sym =>
                                                    fsteps_nogrp; ftactic =>
                                                      apply vkce_wp_load64 hSi.2.2.2.2.2.2.2.2.2.1
                                                    fsteps_nogrp; ftactic =>
                                                      -- Vertex 0 dedup + insert
                                                      -- (`vkce_arr_vert_dedup_wp`)
                                                      dsimp only
                                                      apply vkce_arr_vert_dedup_wp
                                                        (fun id f => (Arg.var id, Arg.var f,
                                                          ())) (fun p => p.1) (fun _ _ => rfl)
                                                        hVLen hVLe hvCap64 (by omega) hU0C hSi.2.1
                                                          (fperm% hMem3H.val)
                                                      · intro hInsNone
                                                        dsimp only at hGo3; rw [hInsNone] at hGo3
                                                        exact hCapFail3.val hGo3.symm m3 nV0 nH0 nL0
                                                          (vkce_arr_collapse_init hRmR hVLe (by
                                                            omega) hMem3H.val)
                                                      · rintro ⟨id0Bv, _, ⟨⟩⟩ ⟨nV1Bv,
                                                          ⟨⟩⟩ verts1 mIns0 hIns0 hV1Len hV1Le hV01
                                                            hV01Up hId0Lt hMemIns0
                                                        dsimp only at hGo3 hIns0 hV1Len hId0Lt ⊢
                                                        rw [hIns0] at hGo3; dsimp only at hGo3
                                                        have hMemIns0H : VkceArr2Hold _ :=
                                                          ⟨hMemIns0⟩; clear hMemIns0
                                                        -- Vertex 1 dedup + insert
                                                        -- (`vkce_arr_vert_dedup_wp`)
                                                        apply vkce_arr_vert_dedup_wp
                                                          (fun id f => (Arg.var f, Arg.var id,
                                                            ())) (fun p => p.2.1) (fun _ _ => rfl)
                                                          hV1Len hV1Le hvCap64 (by omega) hU1C
                                                            hSi.2.2.2.1 hMemIns0H.val
                                                        · intro hInsNone
                                                          rw [hInsNone] at hGo3
                                                          exact hCapFail3.val hGo3.symm mIns0 nV0
                                                            nH0 nL0
                                                            (vkce_arr_collapse_init (hes := hes)
                                                              hRmR hV1Le (by omega)
                                                              (by fperm hMemIns0H.val))
                                                        · rintro ⟨_, id1Bv, ⟨⟩⟩ ⟨nV2Bv,
                                                            ⟨⟩⟩ verts2 mIns1 hIns1 hV2Len hV2Le
                                                              hV12Le hV12Up hId1Lt hMemIns1
                                                          dsimp only at hIns1 hV2Len hId1Lt ⊢
                                                          rw [hIns1] at hGo3; dsimp only at hGo3
                                                          have hHeRem : desc.heCap - hes.length =
                                                            (desc.heCap - (2 * iBv.toNat + 2)) +
                                                              2 := by omega
                                                          have hMPreHe : (VkceUvHeArrayAt pHes hes ⋆
                                                              VkceUvHeSlots (pHes +
                                                                BitVec.ofNat 64 (64 * (2 *
                                                                  iBv.toNat))) ((desc.heCap -
                                                                    (2 * iBv.toNat + 2)) + 2) ⋆
                                                              (VkceUvArrScratchHdrAt pScr vPtr vCap
                                                                oPtr visPtr nV0 nH0 nL0 pad0 ⋆
                                                               VkceUvPtArrayAt vPtr verts2 ⋆
                                                               VkceUvPtSlots (vPtr +
                                                                 BitVec.ofNat 64 (16 *
                                                                   verts2.length)) (vCap -
                                                                     verts2.length) ⋆
                                                               VkceWord64Slots oPtr desc.heCap ⋆
                                                                 VkceWord64Slots visPtr desc.heCap ⋆
                                                               VkceUvLoopSlots pLoops desc.loopCap ⋆
                                                                 Eq mR)) mIns1 := by
                                                            rw [← hHeRem, ← hHLen]; fperm hMemIns1
                                                          apply vkce_arr_write_he_pair_wp (by omega)
                                                            hHLen hMPreHe
                                                          intro mAfterHe; dsimp only; intro hAfterHe
                                                          have hAfterH : VkceArr2Hold _ :=
                                                            ⟨hAfterHe⟩; clear hAfterHe
                                                          sym =>
                                                            fsteps_nogrp; ftactic =>
                                                              have hi1 : (iBv +
                                                                (1 : BitVec 64)).toNat = iBv.toNat +
                                                                  1 := vkce_bv64_add1_toNat (x :=
                                                                    iBv) (by omega)
                                                              let h0 := 2 * iBv.toNat;
                                                                let h1 := h0 + 1
                                                              let he0 : VkceUvHeModel :=
                                                                ⟨id0Bv.toNat, id1Bv.toNat, h1, h0,
                                                                  h0, 0, iBv.toNat, 0⟩
                                                              let he1 : VkceUvHeModel :=
                                                                ⟨id1Bv.toNat, id0Bv.toNat, h0, h1,
                                                                  h1, 0, iBv.toNat, 1⟩
                                                              have hNewLen : (hes ++ [he0,
                                                                he1]).length = 2 * (iBv.toNat +
                                                                  1) := by simp [hHLen]; omega
                                                              have hPairOk :=
                                                                vkce_arr_hes_append_pair_ok (id0 :=
                                                                  id0Bv.toNat) (id1 := id1Bv.toNat)
                                                                hHLen (Nat.le_trans hV01 hV12Le)
                                                                  hiLt (by omega) hId1Lt hBas3 hTw3
                                                              refine ⟨⟨by rw [hi1]; omega, verts2,
                                                                hes ++ [he0, he1], hV2Len, hV2Le,
                                                                by rw [hi1]; omega,
                                                                by rw [hi1]; exact hNewLen,
                                                                hPairOk.1, hPairOk.2,
                                                                by rw [hi1]; exact hGo3,
                                                                by
                                                                  rw [hNewLen]
                                                                  have := hAfterH.val; fperm this⟩,
                                                                by rw [hi1]; omega⟩
                                                · intro _ _hJc1
                                                  exact vkce_arr_canon_u_wp hSi.2.2.1 ruPer (_hJc1 _
                                                    m3 ⟨rfl, rfl⟩)
                                          · intro _ _hJc0
                                            exact vkce_arr_canon_u_wp hSi.1 ruPer (_hJc0 _ m3 ⟨rfl,
                                              rfl⟩)
                                  · ftactic =>
                                      have hiEq : iBv.toNat = segs.length := by
                                        rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                                      rw [hiEq, List.drop_length] at hGo3
                                      unfold vkceBuildInitHes.go at hGo3
                                      rw [← hGo3] at hEvalMid; dsimp only at hEvalMid
                                      have hHLen2 : hes.length = 2 * segs.length := by omega
                                      have hnHesBvEq : BitVec.ofNat 64 segs.length * (2 : BitVec 64)
                                        = BitVec.ofNat 64 (2 * segs.length) := by
                                        apply BitVec.eq_of_toNat_eq; simp; omega
                                      apply vkce_arr_post_loop3_wp hLinkVerts hRmR hSegsRo
                                        (by omega) (by omega) (by omega) hVLen hVLe (by omega)
                                          hHLen2 hAllSegVal hBas3 hTw3 hMem3
                                      · intro hLkNone mFail hFailM
                                        have hEP := hEvalPostH.val; rw [hEvalMid, hLkNone] at hEP
                                        dsimp only [vkceErrIntersect, vkceOk] at hEP
                                        exact hEP mFail verts.length (2 * segs.length) nL0 hFailM
                                      · intro hes1 mLkOk hLkSome hH1Len2 hBas1 hMPreTr
                                        have hEP := hEvalPostH.val; rw [hEvalMid, hLkSome] at hEP;
                                          dsimp only at hEP
                                        exact vkce_arr_trace_all_loops_wp hMulHi hAdd128 hRmR
                                          hDescRo hSegsRo
                                          (by omega) (by omega) hVLe (by omega) hLpCap hH1Len2
                                            hnHesBvEq
                                          (fun s hs => let ⟨k, hk, heq⟩ := List.getElem_of_mem hs
                                            let hv := hAllSegVal k hk
                                            heq ▸ ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩)
                                          hBas1 hMPreTr
                                          (fun hes2 loops hTr => by simp [hTr] at hEP; exact hEP)
                                          (fun hNone => by simp [hNone] at hEP; exact hEP)

#assert_std3 vkce_arrange_uv_2d_wp

end LeanQbe.T.Examples.BRep.Proofs

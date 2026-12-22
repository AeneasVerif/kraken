/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiProjWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Exact Analytic SSI Implicit UV Curve Projection Producer WP Proofs (`VKernelCurvedSsiProj2Wp`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`)
Tier-2 WP proofs for the 5 SSI projection producer functions (fns 10a, 10b, 11a, 11b, 12):
- `brep_vkssi_build_local_chart_wp` (builds local-frame rational chart `polys[4..7]`)
- `brep_vkssi_build_chart_polys_wp` (transforms to global homogeneous `(X,Y,Z,W) = polys[0..3]`)
- `brep_vkssi_eval_local_lin_wp` (builds shifted local frame `(L1,L2,L3) = polys[7..9]`)
- `brep_vkssi_eval_implicit_poly_wp` (exact cleared implicit polynomial across all 5 surface kinds)
- `brep_vkssi_project_pair_to_chart_wp` ([EXPORT] full 25-pair SSI projection producer)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Polymorphic `Arg`-Accepting Scratch Combinators & Wiring Helpers -/

private theorem vkSsi_sext_mul32 (k : Nat) (hk : k < 12) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) * (32 : BitVec 64) = BitVec.ofNat 64 (32 * k) := by
  apply BitVec.eq_of_toNat_eq
  have hse : (BitVec.signExtend 64 (BitVec.ofNat 32 k)).toNat = k := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false
      (by rw [BitVec.msb_eq_toNat]; simp [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  rw [BitVec.toNat_mul, hse, show (32 : BitVec 64).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega), vkSsi_bv64_ofNat_toNat (by omega), Nat.mul_comm]

private theorem vkSsiScr_wp_set_arg {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr : BitVec 64} {vArg : Arg Val i64}
    {nCap pCap k idx : Nat} {st : VkAlgArenaState} {mask : Nat → Bool}
    {F : Mem 64 → Prop} {m : Mem 64} {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hFromI64 : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec)
    (hk : k < 12) (hmk : mask k = true) (hidx : idx < 169) (hwf : st.Wf)
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st' else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var (polysPtr + BitVec.ofNat 64 (32 * k))) fun cLd =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun eIdx =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var eIdx.fst, Arg.imm 32, ()) } fun off =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var cLd, Arg.var off.fst, ()) } fun cellP =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkssi_bi_from_i64"
                (Arg.var arenaPtr, vArg, Arg.var cellP.fst, ())
                fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                     args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
                  Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have h0 := vkSsiScr_wp_set_i64 (valBv := vArg.val) hFromI64 hk hmk hidx hwf hm hCap hNext
  cases vArg with
  | var _ => exact h0
  | imm _ => exact h0

private theorem vkSsiScr_wp_add_scale_arg {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr : BitVec 64}
    {scaleArg flipArg : Arg Val i64}
    {nCap pCap kd ks : Nat} {st : VkAlgArenaState} {mask : Nat → Bool}
    {F : Mem 64 → Prop} {m : Mem 64} {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hkd : kd < 12) (hks : ks < 12) (hne : ks ≠ kd)
    (hmkd : mask kd = true) (hmks : mask ks = true) (hwf : st.Wf)
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st' else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      Q (5#64, ()) m')
    (hNext : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st' else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_poly2_add_scale"
        (Arg.var arenaPtr, Arg.var (polysPtr + BitVec.ofNat 64 (32 * kd)),
         Arg.var (polysPtr + BitVec.ofNat 64 (32 * ks)), scaleArg, flipArg, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have h0 := vkSsiScr_wp_add_scale (scaleBv := scaleArg.val) (flipBv := flipArg.val)
    hAddScale hkd hks hne hmkd hmks hwf hm hCap hNext
  cases scaleArg <;> cases flipArg <;> exact h0

private theorem vkSsiScr_wp_out_add_scale {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr outPtr outCPtr : BitVec 64}
    {scaleArg flipArg : Arg Val i64} {nCap pCap ks : Nat}
    {st : VkAlgArenaState} {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hks : ks < 12) (hmks : mask ks = true) (hwf : st.Wf)
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 st ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       VkSsiPoly2BufAt outPtr outCPtr 13 st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st' else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      Q (5#64, ()) m')
    (hNext : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       VkSsiPoly2BufAt outPtr outCPtr 13 st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st' else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_poly2_add_scale"
        (Arg.var arenaPtr, Arg.var outPtr, Arg.var (polysPtr + BitVec.ofNat 64 (32 * ks)),
         scaleArg, flipArg, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  apply wp_call_of_spec; apply hAddScale
  dsimp only [vals, Arg.val, brepVkSsiPoly2AddScaleSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, 13, st, _, fperm% hm,
    fun mR hmR => vkSsiProjScr_ro_at hks hmks hwf (fperm% hmR),
    fun rc st' m' hrc hwf' hext' hm' => ?_⟩
  have hExtScr : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 st' ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st' else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' := by
    have hCarve := vkSsiProjScr_carve_slot (k := 0) (by decide) (fperm% hm')
    have hUnc := vkSsiProjScr_uncarve_slot (k := 0) (mask := mask) (mask' := mask)
      (F := VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiPoly2BufAt outPtr outCPtr 13 st' ⋆ F)
      (by decide) hwf hwf' hext' (fun _ _ _ => rfl) (by
        cases h0 : mask 0
        · simp only [h0, Bool.false_eq_true, ite_false] at hCarve ⊢; exact fperm% hCarve
        · simp only [h0, ite_true] at hCarve ⊢
          exact fperm% (vkSsiPoly2BufAt_extends hwf hwf' hext' (fperm% hCarve)))
    exact fperm% hUnc
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne1
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne1
    · apply vkSsi_wp_ret1; exact hCap st' m' hwf' hext' hExtScr
  intro heq1
  simp only [CmpOp.evalBits, Arg.val] at heq1
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq1)
  subst hrc1
  exact hNext st' m' hwf' hext' hExtScr

private theorem vkSsiScr_wp_out_trim_ret {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {outPtr outCPtr : BitVec 64} {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec)
    (hm : (VkSsiPoly2BufAt outPtr outCPtr 13 st ⋆ F) m)
    (hDone : ∀ m', (VkSsiPoly2BufAt outPtr outCPtr 13 st ⋆ F) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [i64]) "brep_vkssi_poly2_trim" (Arg.var outPtr, ())
        fun p => Expr.ret (Arg.var p.fst, ())) m := by
  apply wp_call_of_spec; apply hTrim
  dsimp only [vals, Arg.val, brepVkSsiPoly2TrimSpec]
  exact ⟨outCPtr, 13, st, F, hm, fun m' hm' => hDone m' hm'⟩

private theorem vkSsi_wp_load_poly_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {scrPtr polysPtr : BitVec 64} {idx : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hidx : idx < 12)
    (hld : loadVal m i64 (scrPtr + (16 : BitVec 64)) = some polysPtr)
    (hk : wp Γ Q X (k (polysPtr + BitVec.ofNat 64 (32 * idx), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var scrPtr, Arg.imm 16, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun p2 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                   args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun p3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p3.fst, Arg.imm 32, ()) } fun p4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2, Arg.var p4.fst, ()) } k) m := by
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hld
  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [vkSsi_sext_mul32 idx (by omega)]; exact hk

private theorem vkSsiSurfRoAt_lift_eq {p : BitVec 64} {s : VkSsiSurfModel}
    {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (Eq mR ⋆ F) m) (hRo : VkSsiSurfRoAt p s mR) :
    VkSsiSurfRoAt p s m := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := hRo
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    loadVal_frame hm l0, loadVal_frame hm l1, loadVal_frame hm l2, loadVal_frame hm l3,
    loadVal_frame hm l4, loadVal_frame hm l5, loadVal_frame hm l6, loadVal_frame hm l7,
    loadVal_frame hm l8, loadVal_frame hm l9, loadVal_frame hm l10, loadVal_frame hm l11,
    loadVal_frame hm l12, loadVal_frame hm l13, loadVal_frame hm l14,
    loadVal_frame hm l15, loadVal_frame hm l16⟩

/-! ## 2. `brep_vkssi_build_local_chart` WP Proof (fn 10a) -/

/-- 10a. [Tier 2] `brep_vkssi_build_local_chart` rational local chart builder WP. -/
public theorem brep_vkssi_build_local_chart_wp (Γ : Env)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hFromI64 : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec) :
    ∀ xs m Q X, brepVkSsiBuildLocalChartSpec xs m Q X →
      Func.wp Γ brep_vkssi_build_local_chart.body xs m Q X := by
  dsimp [brep_vkssi_build_local_chart]
  rintro ⟨arenaPtr, saPtr, scrPtr, ⟨⟩⟩ m Q X ⟨limbsPtr, tmpPtr, st, sa, R, _, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiProjScrWiredAt scrPtr st 0 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
  obtain ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hldPolys, hScr0⟩ :=
    vkSsiProjScrMaskAt_load_polys
      (fperm% [VkSsiProjScrWiredAt] hmEq : (VkSsiProjScrMaskAt scrPtr st (fun k => k < 0) ⋆ _) m)
  have hRoSa := hRoR mR hRm
  have hCapAny : ∀ (stX : VkAlgArenaState) (mX : Mem 64) (maskX : Nat → Bool),
      stX.Wf → st.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if maskX i then VkSsiPoly2BufAt pI cI 13 stX else VkSsiPoly2BufSlot pI cI 13) ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := by
    intro stX mX maskX hwfX hextX hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    have hAt := vkSsiProjScrMaskAt_to_at hCl
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX hextX (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hAt))
  let mask47 : Nat → Bool :=
    fun i => if i = 7 then true else if i = 6 then true else if i = 5 then true
             else if i = 4 then true else decide (i < 0)
  have hOkAny : ∀ (stX : VkAlgArenaState) (mX : Mem 64),
      stX.Wf → st.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask47 i then VkSsiPoly2BufAt pI cI 13 stX else VkSsiPoly2BufSlot pI cI 13) ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (1#64, ()) mX := by
    intro stX mX hwfX hextX hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    have hW := vkSsiProjScrMaskAt_weaken (m2 := fun k => 4 ≤ k && k < 8)
      (fun k _ hk => by
        dsimp [mask47]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl) hCl
    exact hQ 1#64 stX mX (Or.inl rfl) hwfX hextX
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hW)) (fun hc => by cases hc)
  unfold Func.wp brep_vkssi_build_local_chart_body
  apply vkSsi_wp_load_poly_idx (idx := 4) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 5) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 6) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 7) (by decide) hldPolys
  apply vkSsiScr_wp_zero (k := 4) hZero (by decide) hwf0 (fperm% hScr0); intro m1 hm1
  apply vkSsiScr_wp_zero (k := 5) hZero (by decide) hwf0 hm1; intro m2 hm2
  apply vkSsiScr_wp_zero (k := 6) hZero (by decide) hwf0 hm2; intro m3 hm3
  apply vkSsiScr_wp_zero (k := 7) hZero (by decide) hwf0 hm3; intro m4 hm4
  have hEq4 : (Eq mR ⋆ _) m4 := fperm% hm4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hlK0, _, _, _, _, _, _, _, _, _, _, _, _, _, hlR10, hlR20⟩ := hRoSa
  have hlK := loadVal_frame hEq4 hlK0
  have hlR1 := loadVal_frame hEq4 hlR10
  have hlR2 := loadVal_frame hEq4 hlR20
  apply vkSsi_wp_add64; apply vkSsi_wp_load32 hlK; apply vkSsi_wp_zext32
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlR1
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlR2
  -- PLANE (kind == 0)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _
    apply vkSsiScr_wp_set_arg (k := 4) (idx := 1) hFromI64 (by decide) rfl (by decide) hwf0 hm4
      (hCapAny st m4 _ hwf0 (vkSsiArenaExtends_refl st) hm4)
    intro s1 m5 hw1 he1 h5
    apply vkSsiScr_wp_set_dims (k := 4) (lu := 2) (lv := 1) (by decide) rfl (by decide) (by decide)
      hw1 (fperm% h5); intro m6 h6
    apply vkSsiScr_wp_set_arg (k := 5) (idx := 13) hFromI64 (by decide) rfl (by decide) hw1
      (fperm% h6) (hCapAny s1 m6 _ hw1 he1 (fperm% h6))
    intro s2 m7 hw2 he2 h7
    apply vkSsiScr_wp_set_dims (k := 5) (lu := 1) (lv := 2) (by decide) rfl (by decide) (by decide)
      hw2 (fperm% h7); intro m8 h8
    apply vkSsiScr_wp_set_arg (k := 7) (idx := 0) hFromI64 (by decide) rfl (by decide) hw2
      (fperm% h8) (hCapAny s2 m8 _ hw2 (vkSsiArenaExtends_trans he1 he2) (fperm% h8))
    intro s3 m9 hw3 he3 h9
    apply vkSsiScr_wp_set_dims (k := 7) (lu := 1) (lv := 1) (by decide) rfl (by decide) (by decide)
      hw3 (fperm% h9); intro m10 h10
    apply vkSsi_wp_ret1
    exact hOkAny s3 m10 hw3 (vkSsiArenaExtends_trans he1 (vkSsiArenaExtends_trans he2 he3))
      (fperm% h10)
  intro _
  -- CYLINDER (kind == 1)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _
    apply vkSsiScr_wp_set_arg (k := 4) (idx := 0) hFromI64 (by decide) rfl (by decide) hwf0 hm4
      (hCapAny st m4 _ hwf0 (vkSsiArenaExtends_refl st) hm4)
    intro s1 m5 hw1 he1 h5
    apply vkSsi_wp_neg64
    apply vkSsiScr_wp_set_arg (k := 4) (idx := 2) hFromI64 (by decide) rfl (by decide) hw1 h5
      (hCapAny s1 m5 _ hw1 he1 h5)
    intro s2 m6 hw2 he2 h6
    have he02 := vkSsiArenaExtends_trans he1 he2
    apply vkSsiScr_wp_set_dims (k := 4) (lu := 3) (lv := 1) (by decide) rfl (by decide) (by decide)
      hw2 (fperm% h6); intro m7 h7
    apply vkSsi_wp_mul64
    apply vkSsiScr_wp_set_arg (k := 5) (idx := 1) hFromI64 (by decide) rfl (by decide) hw2
      (fperm% h7) (hCapAny s2 m7 _ hw2 he02 (fperm% h7))
    intro s3 m8 hw3 he3 h8
    have he03 := vkSsiArenaExtends_trans he02 he3
    apply vkSsiScr_wp_set_dims (k := 5) (lu := 2) (lv := 1) (by decide) rfl (by decide) (by decide)
      hw3 (fperm% h8); intro m9 h9
    apply vkSsiScr_wp_set_arg (k := 6) (idx := 13) hFromI64 (by decide) rfl (by decide) hw3
      (fperm% h9) (hCapAny s3 m9 _ hw3 he03 (fperm% h9))
    intro s4 m10 hw4 he4 h10
    have he04 := vkSsiArenaExtends_trans he03 he4
    apply vkSsiScr_wp_set_arg (k := 6) (idx := 15) hFromI64 (by decide) rfl (by decide) hw4 h10
      (hCapAny s4 m10 _ hw4 he04 h10)
    intro s5 m11 hw5 he5 h11
    have he05 := vkSsiArenaExtends_trans he04 he5
    apply vkSsiScr_wp_set_dims (k := 6) (lu := 3) (lv := 2) (by decide) rfl (by decide) (by decide)
      hw5 (fperm% h11); intro m12 h12
    apply vkSsiScr_wp_set_arg (k := 7) (idx := 0) hFromI64 (by decide) rfl (by decide) hw5
      (fperm% h12) (hCapAny s5 m12 _ hw5 he05 (fperm% h12))
    intro s6 m13 hw6 he6 h13
    have he06 := vkSsiArenaExtends_trans he05 he6
    apply vkSsiScr_wp_set_arg (k := 7) (idx := 2) hFromI64 (by decide) rfl (by decide) hw6 h13
      (hCapAny s6 m13 _ hw6 he06 h13)
    intro s7 m14 hw7 he7 h14
    apply vkSsiScr_wp_set_dims (k := 7) (lu := 3) (lv := 1) (by decide) rfl (by decide) (by decide)
      hw7 (fperm% h14); intro m15 h15
    apply vkSsi_wp_ret1
    exact hOkAny s7 m15 hw7 (vkSsiArenaExtends_trans he06 he7) (fperm% h15)
  intro _
  -- CONE (kind == 2)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _
    apply vkSsiScr_wp_set_arg (k := 4) (idx := 13) hFromI64 (by decide) rfl (by decide) hwf0 hm4
      (hCapAny st m4 _ hwf0 (vkSsiArenaExtends_refl st) hm4)
    intro s1 m5 hw1 he1 h5
    apply vkSsi_wp_neg64
    apply vkSsiScr_wp_set_arg (k := 4) (idx := 15) hFromI64 (by decide) rfl (by decide) hw1 h5
      (hCapAny s1 m5 _ hw1 he1 h5)
    intro s2 m6 hw2 he2 h6
    have he02 := vkSsiArenaExtends_trans he1 he2
    apply vkSsiScr_wp_set_dims (k := 4) (lu := 3) (lv := 2) (by decide) rfl (by decide) (by decide)
      hw2 (fperm% h6); intro m7 h7
    apply vkSsi_wp_mul64
    apply vkSsiScr_wp_set_arg (k := 5) (idx := 14) hFromI64 (by decide) rfl (by decide) hw2
      (fperm% h7) (hCapAny s2 m7 _ hw2 he02 (fperm% h7))
    intro s3 m8 hw3 he3 h8
    have he03 := vkSsiArenaExtends_trans he02 he3
    apply vkSsiScr_wp_set_dims (k := 5) (lu := 2) (lv := 2) (by decide) rfl (by decide) (by decide)
      hw3 (fperm% h8); intro m9 h9
    apply vkSsiScr_wp_set_arg (k := 6) (idx := 13) hFromI64 (by decide) rfl (by decide) hw3
      (fperm% h9) (hCapAny s3 m9 _ hw3 he03 (fperm% h9))
    intro s4 m10 hw4 he4 h10
    have he04 := vkSsiArenaExtends_trans he03 he4
    apply vkSsiScr_wp_set_arg (k := 6) (idx := 15) hFromI64 (by decide) rfl (by decide) hw4 h10
      (hCapAny s4 m10 _ hw4 he04 h10)
    intro s5 m11 hw5 he5 h11
    have he05 := vkSsiArenaExtends_trans he04 he5
    apply vkSsiScr_wp_set_dims (k := 6) (lu := 3) (lv := 2) (by decide) rfl (by decide) (by decide)
      hw5 (fperm% h11); intro m12 h12
    apply vkSsiScr_wp_set_arg (k := 7) (idx := 0) hFromI64 (by decide) rfl (by decide) hw5
      (fperm% h12) (hCapAny s5 m12 _ hw5 he05 (fperm% h12))
    intro s6 m13 hw6 he6 h13
    have he06 := vkSsiArenaExtends_trans he05 he6
    apply vkSsiScr_wp_set_arg (k := 7) (idx := 2) hFromI64 (by decide) rfl (by decide) hw6 h13
      (hCapAny s6 m13 _ hw6 he06 h13)
    intro s7 m14 hw7 he7 h14
    apply vkSsiScr_wp_set_dims (k := 7) (lu := 3) (lv := 1) (by decide) rfl (by decide) (by decide)
      hw7 (fperm% h14); intro m15 h15
    apply vkSsi_wp_ret1
    exact hOkAny s7 m15 hw7 (vkSsiArenaExtends_trans he06 he7) (fperm% h15)
  intro _
  -- SPHERE (kind == 3)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _
    apply vkSsi_wp_mul64
    apply vkSsiScr_wp_set_arg (k := 4) (idx := 1) hFromI64 (by decide) rfl (by decide) hwf0 hm4
      (hCapAny st m4 _ hwf0 (vkSsiArenaExtends_refl st) hm4)
    intro s1 m5 hw1 he1 h5
    apply vkSsiScr_wp_set_dims (k := 4) (lu := 2) (lv := 1) (by decide) rfl (by decide) (by decide)
      hw1 (fperm% h5); intro m6 h6
    apply vkSsi_wp_mul64
    apply vkSsiScr_wp_set_arg (k := 5) (idx := 13) hFromI64 (by decide) rfl (by decide) hw1
      (fperm% h6) (hCapAny s1 m6 _ hw1 he1 (fperm% h6))
    intro s2 m7 hw2 he2 h7
    have he02 := vkSsiArenaExtends_trans he1 he2
    apply vkSsiScr_wp_set_dims (k := 5) (lu := 1) (lv := 2) (by decide) rfl (by decide) (by decide)
      hw2 (fperm% h7); intro m8 h8
    apply vkSsiScr_wp_set_arg (k := 6) (idx := 0) hFromI64 (by decide) rfl (by decide) hw2
      (fperm% h8) (hCapAny s2 m8 _ hw2 he02 (fperm% h8))
    intro s3 m9 hw3 he3 h9
    have he03 := vkSsiArenaExtends_trans he02 he3
    apply vkSsi_wp_neg64
    apply vkSsiScr_wp_set_arg (k := 6) (idx := 2) hFromI64 (by decide) rfl (by decide) hw3 h9
      (hCapAny s3 m9 _ hw3 he03 h9)
    intro s4 m10 hw4 he4 h10
    have he04 := vkSsiArenaExtends_trans he03 he4
    apply vkSsi_wp_neg64
    apply vkSsiScr_wp_set_arg (k := 6) (idx := 26) hFromI64 (by decide) rfl (by decide) hw4 h10
      (hCapAny s4 m10 _ hw4 he04 h10)
    intro s5 m11 hw5 he5 h11
    have he05 := vkSsiArenaExtends_trans he04 he5
    apply vkSsiScr_wp_set_dims (k := 6) (lu := 3) (lv := 3) (by decide) rfl (by decide) (by decide)
      hw5 (fperm% h11); intro m12 h12
    apply vkSsiScr_wp_set_arg (k := 7) (idx := 0) hFromI64 (by decide) rfl (by decide) hw5
      (fperm% h12) (hCapAny s5 m12 _ hw5 he05 (fperm% h12))
    intro s6 m13 hw6 he6 h13
    have he06 := vkSsiArenaExtends_trans he05 he6
    apply vkSsiScr_wp_set_arg (k := 7) (idx := 2) hFromI64 (by decide) rfl (by decide) hw6 h13
      (hCapAny s6 m13 _ hw6 he06 h13)
    intro s7 m14 hw7 he7 h14
    have he07 := vkSsiArenaExtends_trans he06 he7
    apply vkSsiScr_wp_set_arg (k := 7) (idx := 26) hFromI64 (by decide) rfl (by decide) hw7 h14
      (hCapAny s7 m14 _ hw7 he07 h14)
    intro s8 m15 hw8 he8 h15
    apply vkSsiScr_wp_set_dims (k := 7) (lu := 3) (lv := 3) (by decide) rfl (by decide) (by decide)
      hw8 (fperm% h15); intro m16 h16
    apply vkSsi_wp_ret1
    exact hOkAny s8 m16 hw8 (vkSsiArenaExtends_trans he07 he8) (fperm% h16)
  intro _
  -- TORUS (kind == 4)
  apply vkSsi_wp_add64; apply vkSsi_wp_sub64
  apply vkSsiScr_wp_set_arg (k := 4) (idx := 0) hFromI64 (by decide) rfl (by decide) hwf0 hm4
    (hCapAny st m4 _ hwf0 (vkSsiArenaExtends_refl st) hm4)
  intro s1 m5 hw1 he1 h5
  apply vkSsi_wp_neg64
  apply vkSsiScr_wp_set_arg (k := 4) (idx := 2) hFromI64 (by decide) rfl (by decide) hw1 h5
    (hCapAny s1 m5 _ hw1 he1 h5)
  intro s2 m6 hw2 he2 h6
  have he02 := vkSsiArenaExtends_trans he1 he2
  apply vkSsiScr_wp_set_arg (k := 4) (idx := 26) hFromI64 (by decide) rfl (by decide) hw2 h6
    (hCapAny s2 m6 _ hw2 he02 h6)
  intro s3 m7 hw3 he3 h7
  have he03 := vkSsiArenaExtends_trans he02 he3
  apply vkSsi_wp_neg64
  apply vkSsiScr_wp_set_arg (k := 4) (idx := 28) hFromI64 (by decide) rfl (by decide) hw3 h7
    (hCapAny s3 m7 _ hw3 he03 h7)
  intro s4 m8 hw4 he4 h8
  have he04 := vkSsiArenaExtends_trans he03 he4
  apply vkSsiScr_wp_set_dims (k := 4) (lu := 3) (lv := 3) (by decide) rfl (by decide) (by decide)
    hw4 (fperm% h8); intro m9 h9
  apply vkSsi_wp_mul64
  apply vkSsiScr_wp_set_arg (k := 5) (idx := 1) hFromI64 (by decide) rfl (by decide) hw4
    (fperm% h9) (hCapAny s4 m9 _ hw4 he04 (fperm% h9))
  intro s5 m10 hw5 he5 h10
  have he05 := vkSsiArenaExtends_trans he04 he5
  apply vkSsi_wp_mul64
  apply vkSsiScr_wp_set_arg (k := 5) (idx := 27) hFromI64 (by decide) rfl (by decide) hw5 h10
    (hCapAny s5 m10 _ hw5 he05 h10)
  intro s6 m11 hw6 he6 h11
  have he06 := vkSsiArenaExtends_trans he05 he6
  apply vkSsiScr_wp_set_dims (k := 5) (lu := 2) (lv := 3) (by decide) rfl (by decide) (by decide)
    hw6 (fperm% h11); intro m12 h12
  apply vkSsi_wp_mul64
  apply vkSsiScr_wp_set_arg (k := 6) (idx := 13) hFromI64 (by decide) rfl (by decide) hw6
    (fperm% h12) (hCapAny s6 m12 _ hw6 he06 (fperm% h12))
  intro s7 m13 hw7 he7 h13
  have he07 := vkSsiArenaExtends_trans he06 he7
  apply vkSsi_wp_mul64
  apply vkSsiScr_wp_set_arg (k := 6) (idx := 15) hFromI64 (by decide) rfl (by decide) hw7 h13
    (hCapAny s7 m13 _ hw7 he07 h13)
  intro s8 m14 hw8 he8 h14
  have he08 := vkSsiArenaExtends_trans he07 he8
  apply vkSsiScr_wp_set_dims (k := 6) (lu := 3) (lv := 2) (by decide) rfl (by decide) (by decide)
    hw8 (fperm% h14); intro m15 h15
  apply vkSsiScr_wp_set_arg (k := 7) (idx := 0) hFromI64 (by decide) rfl (by decide) hw8
    (fperm% h15) (hCapAny s8 m15 _ hw8 he08 (fperm% h15))
  intro s9 m16 hw9 he9 h16
  have he09 := vkSsiArenaExtends_trans he08 he9
  apply vkSsiScr_wp_set_arg (k := 7) (idx := 2) hFromI64 (by decide) rfl (by decide) hw9 h16
    (hCapAny s9 m16 _ hw9 he09 h16)
  intro s10 m17 hw10 he10 h17
  have he010 := vkSsiArenaExtends_trans he09 he10
  apply vkSsiScr_wp_set_arg (k := 7) (idx := 26) hFromI64 (by decide) rfl (by decide) hw10 h17
    (hCapAny s10 m17 _ hw10 he010 h17)
  intro s11 m18 hw11 he11 h18
  have he011 := vkSsiArenaExtends_trans he010 he11
  apply vkSsiScr_wp_set_arg (k := 7) (idx := 28) hFromI64 (by decide) rfl (by decide) hw11 h18
    (hCapAny s11 m18 _ hw11 he011 h18)
  intro s12 m19 hw12 he12 h19
  apply vkSsiScr_wp_set_dims (k := 7) (lu := 3) (lv := 3) (by decide) rfl (by decide) (by decide)
    hw12 (fperm% h19); intro m20 h20
  apply vkSsi_wp_ret1
  exact hOkAny s12 m20 hw12 (vkSsiArenaExtends_trans he011 he12) (fperm% h20)

/-! ## 3. `brep_vkssi_build_chart_polys` & `brep_vkssi_eval_local_lin` WP Proofs (fns 10b–11a) -/

/-- 10b. [Tier 2] `brep_vkssi_build_chart_polys` global homogeneous chart builder WP. -/
public theorem brep_vkssi_build_chart_polys_wp (Γ : Env)
    (hLocal : Γ.Has "brep_vkssi_build_local_chart" brepVkSsiBuildLocalChartSpec)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec) :
    ∀ xs m Q X, brepVkSsiBuildChartPolysSpec xs m Q X →
      Func.wp Γ brep_vkssi_build_chart_polys.body xs m Q X := by
  dsimp [brep_vkssi_build_chart_polys]
  rintro ⟨arenaPtr, saPtr, scrPtr, ⟨⟩⟩ m Q X ⟨limbsPtr, tmpPtr, st, sa, R, hVal, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiProjScrWiredAt scrPtr st 0 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  have hRoSa := hRoR mR hRm
  unfold Func.wp brep_vkssi_build_chart_polys_body
  apply wp_call_of_spec; apply hLocal
  dsimp only [vals, Arg.val, brepVkSsiBuildLocalChartSpec]
  refine ⟨limbsPtr, tmpPtr, st, sa, Eq mR, hVal, hmEq, fun _ h => by subst h; exact hRoSa,
    fun rc0 st0 m0 hrc0 hwf0 hext0 hOk0 hCap0 => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc0 with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · apply vkSsi_wp_ret1
      exact hQ 5#64 st0 m0 (Or.inr rfl) hwf0 hext0 (fun hc => by cases hc)
        (fun _ => vkSsi_sep_eq_to_pred hRm (hCap0 rfl))
  intro heq0
  simp only [CmpOp.evalBits, Arg.val] at heq0
  have hrc1 : rc0 = 1#64 := Classical.byContradiction (of_decide_eq_false heq0)
  subst hrc1
  have hm1 := hOk0 rfl
  obtain ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hldPolys, hScr0⟩ :=
    vkSsiProjScrMaskAt_load_polys
      (fperm% hm1 : (VkSsiProjScrMaskAt scrPtr st0 (fun k => 4 ≤ k && k < 8) ⋆ _) m0)
  have hCapAny : ∀ (stX : VkAlgArenaState) (mX : Mem 64) (maskX : Nat → Bool),
      stX.Wf → st0.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if maskX i then VkSsiPoly2BufAt pI cI 13 stX else VkSsiPoly2BufSlot pI cI 13) ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := by
    intro stX mX maskX hwfX hextX hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX (vkSsiArenaExtends_trans hext0 hextX)
      (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (vkSsiProjScrMaskAt_to_at hCl)))
  -- Load &polys[0..7]
  apply vkSsi_wp_load_poly_idx (idx := 0) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 1) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 2) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 3) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 4) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 5) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 6) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 7) (by decide) hldPolys
  apply vkSsiScr_wp_zero (k := 0) hZero (by decide) hwf0 (fperm% hScr0); intro m1 h1
  apply vkSsiScr_wp_zero (k := 1) hZero (by decide) hwf0 h1; intro m2 h2
  apply vkSsiScr_wp_zero (k := 2) hZero (by decide) hwf0 h2; intro m3 h3
  apply vkSsiScr_wp_zero (k := 3) hZero (by decide) hwf0 h3; intro m4 h4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hlSc, hlCx, hlCy, hlCz, hlUx, hlUy, hlUz, hlVx, hlVy, hlVz,
    hlWx, hlWy, hlWz, _, _⟩ := hRoSa
  let hTr := @vkSsiArenaExtends_trans
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h4) hlSc)
  apply vkSsiScr_wp_add_scale_arg (kd := 3) (ks := 7) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hwf0 h4 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' he' h')
  intro s1 m5 hw1 he1 h5
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h5) hlCx)
  apply vkSsiScr_wp_add_scale_arg (kd := 0) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw1 h5 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he1 he') h')
  intro s2 m6 hw2 he2 h6; have he02 := hTr he1 he2
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h6) hlUx)
  apply vkSsiScr_wp_add_scale_arg (kd := 0) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw2 h6 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he02 he') h')
  intro s3 m7 hw3 he3 h7; have he03 := hTr he02 he3
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h7) hlVx)
  apply vkSsiScr_wp_add_scale_arg (kd := 0) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw3 h7 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he03 he') h')
  intro s4 m8 hw4 he4 h8; have he04 := hTr he03 he4
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h8) hlWx)
  apply vkSsiScr_wp_add_scale_arg (kd := 0) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw4 h8 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he04 he') h')
  intro s5 m9 hw5 he5 h9; have he05 := hTr he04 he5
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h9) hlCy)
  apply vkSsiScr_wp_add_scale_arg (kd := 1) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw5 h9 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he05 he') h')
  intro s6 m10 hw6 he6 h10; have he06 := hTr he05 he6
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h10) hlUy)
  apply vkSsiScr_wp_add_scale_arg (kd := 1) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw6 h10 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he06 he') h')
  intro s7 m11 hw7 he7 h11; have he07 := hTr he06 he7
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h11) hlVy)
  apply vkSsiScr_wp_add_scale_arg (kd := 1) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw7 h11 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he07 he') h')
  intro s8 m12 hw8 he8 h12; have he08 := hTr he07 he8
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h12) hlWy)
  apply vkSsiScr_wp_add_scale_arg (kd := 1) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw8 h12 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he08 he') h')
  intro s9 m13 hw9 he9 h13; have he09 := hTr he08 he9
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h13) hlCz)
  apply vkSsiScr_wp_add_scale_arg (kd := 2) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw9 h13 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he09 he') h')
  intro s10 m14 hw10 he10 h14; have he010 := hTr he09 he10
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h14) hlUz)
  apply vkSsiScr_wp_add_scale_arg (kd := 2) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw10 h14 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he010 he') h')
  intro s11 m15 hw11 he11 h15; have he011 := hTr he010 he11
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h15) hlVz)
  apply vkSsiScr_wp_add_scale_arg (kd := 2) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw11 h15 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he011 he') h')
  intro s12 m16 hw12 he12 h16; have he012 := hTr he011 he12
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h16) hlWz)
  apply vkSsiScr_wp_add_scale_arg (kd := 2) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw12 h16 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he012 he') h')
  intro s13 m17 hw13 he13 h17; have he013 := hTr he012 he13
  apply vkSsiScr_wp_trim (k := 0) hTrim (by decide) rfl hw13 (fperm% h17); intro m18 h18
  apply vkSsiScr_wp_trim (k := 1) hTrim (by decide) rfl hw13 h18; intro m19 h19
  apply vkSsiScr_wp_trim (k := 2) hTrim (by decide) rfl hw13 h19; intro m20 h20
  have hCarve3 := vkSsiProjScr_carve_slot (k := 3) (by decide) h20
  simp only [ite_true] at hCarve3
  apply wp_call_of_spec; apply hTrim
  dsimp only [vals, Arg.val, brepVkSsiPoly2TrimSpec]
  refine ⟨numsPtr + BitVec.ofNat 64 (32 * (169 * 3)), 13, s13, _, fperm% hCarve3, fun m21 h21 => ?_⟩
  have hUnc3 := vkSsiProjScr_uncarve_slot (k := 3)
    (mask := fun i => if i = 3 then true else if i = 2 then true else if i = 1 then true
                      else if i = 0 then true else (4 ≤ i && i < 8))
    (mask' := fun i => if i = 3 then true else if i = 2 then true else if i = 1 then true
                       else if i = 0 then true else (4 ≤ i && i < 8))
    (by decide) hw13 hw13 (vkSsiArenaExtends_refl s13) (fun _ _ _ => rfl)
    (by simp only [ite_true]; exact fperm% h21)
  have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi hUnc3
  have hW := vkSsiProjScrMaskAt_weaken (m2 := fun k => k < 4)
    (fun k _ hk => by
      simp only [decide_eq_true_eq] at hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl) hCl
  apply vkSsi_wp_ret1
  exact hQ 1#64 s13 m21 (Or.inl rfl) hw13 (vkSsiArenaExtends_trans hext0 he013)
    (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% [VkSsiProjScrWiredAt] hW)) (fun hc => by cases hc)

/-- 11a. [Tier 2] `brep_vkssi_eval_local_lin` shifted local-frame polynomial evaluator WP. -/
public theorem brep_vkssi_eval_local_lin_wp (Γ : Env)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec) :
    ∀ xs m Q X, brepVkSsiEvalLocalLinSpec xs m Q X →
      Func.wp Γ brep_vkssi_eval_local_lin.body xs m Q X := by
  dsimp [brep_vkssi_eval_local_lin]
  rintro ⟨arenaPtr, sbPtr, scrPtr, ⟨⟩⟩ m Q X ⟨limbsPtr, tmpPtr, st, sb, R, _, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiProjScrWiredAt scrPtr st 4 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
  obtain ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hldPolys, hScr0⟩ :=
    vkSsiProjScrMaskAt_load_polys
      (fperm% [VkSsiProjScrWiredAt] hmEq : (VkSsiProjScrMaskAt scrPtr st (fun k => k < 4) ⋆ _) m)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hlCx, hlCy, hlCz, hlUx, hlUy, hlUz, hlVx, hlVy, hlVz, hlWx, hlWy, hlWz, _, _⟩ :=
    hRoR mR hRm
  have hCapAny : ∀ (stX : VkAlgArenaState) (mX : Mem 64) (maskX : Nat → Bool),
      stX.Wf → st.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if maskX i then VkSsiPoly2BufAt pI cI 13 stX else VkSsiPoly2BufSlot pI cI 13) ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := by
    intro stX mX maskX hwfX hextX hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX hextX (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (vkSsiProjScrMaskAt_to_at hCl)))
  unfold Func.wp brep_vkssi_eval_local_lin_body
  -- Load &polys[0..9]
  apply vkSsi_wp_load_poly_idx (idx := 0) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 1) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 2) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 3) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 4) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 5) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 6) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 7) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 8) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 9) (by decide) hldPolys
  apply vkSsiScr_wp_zero (k := 4) hZero (by decide) hwf0 (fperm% hScr0); intro m1 h1
  apply vkSsiScr_wp_zero (k := 5) hZero (by decide) hwf0 h1; intro m2 h2
  apply vkSsiScr_wp_zero (k := 6) hZero (by decide) hwf0 h2; intro m3 h3
  apply vkSsiScr_wp_zero (k := 7) hZero (by decide) hwf0 h3; intro m4 h4
  apply vkSsiScr_wp_zero (k := 8) hZero (by decide) hwf0 h4; intro m5 h5
  apply vkSsiScr_wp_zero (k := 9) hZero (by decide) hwf0 h5; intro m6 h6
  -- 15 poly2_add_scale calls
  let hTr := @vkSsiArenaExtends_trans
  apply vkSsiScr_wp_add_scale_arg (kd := 4) (ks := 0) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hwf0 h6 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' he' h')
  intro s1 m7 hw1 he1 h7
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h7) hlCx)
  apply vkSsiScr_wp_add_scale_arg (kd := 4) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw1 h7 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he1 he') h')
  intro s2 m8 hw2 he2 h8; have he02 := hTr he1 he2
  apply vkSsiScr_wp_add_scale_arg (kd := 5) (ks := 1) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw2 h8 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he02 he') h')
  intro s3 m9 hw3 he3 h9; have he03 := hTr he02 he3
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h9) hlCy)
  apply vkSsiScr_wp_add_scale_arg (kd := 5) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw3 h9 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he03 he') h')
  intro s4 m10 hw4 he4 h10; have he04 := hTr he03 he4
  apply vkSsiScr_wp_add_scale_arg (kd := 6) (ks := 2) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw4 h10 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he04 he') h')
  intro s5 m11 hw5 he5 h11; have he05 := hTr he04 he5
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h11) hlCz)
  apply vkSsiScr_wp_add_scale_arg (kd := 6) (ks := 3) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw5 h11 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he05 he') h')
  intro s6 m12 hw6 he6 h12; have he06 := hTr he05 he6
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h12) hlUx)
  apply vkSsiScr_wp_add_scale_arg (kd := 7) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw6 h12 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he06 he') h')
  intro s7 m13 hw7 he7 h13; have he07 := hTr he06 he7
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h13) hlUy)
  apply vkSsiScr_wp_add_scale_arg (kd := 7) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw7 h13 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he07 he') h')
  intro s8 m14 hw8 he8 h14; have he08 := hTr he07 he8
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h14) hlUz)
  apply vkSsiScr_wp_add_scale_arg (kd := 7) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw8 h14 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he08 he') h')
  intro s9 m15 hw9 he9 h15; have he09 := hTr he08 he9
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h15) hlVx)
  apply vkSsiScr_wp_add_scale_arg (kd := 8) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw9 h15 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he09 he') h')
  intro s10 m16 hw10 he10 h16; have he010 := hTr he09 he10
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h16) hlVy)
  apply vkSsiScr_wp_add_scale_arg (kd := 8) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw10 h16 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he010 he') h')
  intro s11 m17 hw11 he11 h17; have he011 := hTr he010 he11
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h17) hlVz)
  apply vkSsiScr_wp_add_scale_arg (kd := 8) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw11 h17 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he011 he') h')
  intro s12 m18 hw12 he12 h18; have he012 := hTr he011 he12
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h18) hlWx)
  apply vkSsiScr_wp_add_scale_arg (kd := 9) (ks := 4) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw12 h18 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he012 he') h')
  intro s13 m19 hw13 he13 h19; have he013 := hTr he012 he13
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h19) hlWy)
  apply vkSsiScr_wp_add_scale_arg (kd := 9) (ks := 5) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw13 h19 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he013 he') h')
  intro s14 m20 hw14 he14 h20; have he014 := hTr he013 he14
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h20) hlWz)
  apply vkSsiScr_wp_add_scale_arg (kd := 9) (ks := 6) hAddScale (by decide) (by decide) (by decide)
    rfl rfl hw14 h20 (fun s' m' hw' he' h' => hCapAny s' m' _ hw' (hTr he014 he') h')
  intro s15 m21 hw15 he15 h21; have he015 := hTr he014 he15
  apply vkSsiScr_wp_trim (k := 7) hTrim (by decide) rfl hw15 (fperm% h21); intro m22 h22
  apply vkSsiScr_wp_trim (k := 8) hTrim (by decide) rfl hw15 h22; intro m23 h23
  have hCarve9 := vkSsiProjScr_carve_slot (k := 9) (by decide) h23
  simp only [ite_true] at hCarve9
  apply wp_call_of_spec; apply hTrim
  dsimp only [vals, Arg.val, brepVkSsiPoly2TrimSpec]
  refine ⟨numsPtr + BitVec.ofNat 64 (32 * (169 * 9)), 13, s15, _, fperm% hCarve9, fun m24 h24 => ?_⟩
  let maskAll10 : Nat → Bool := fun i =>
    if i = 9 then true else if i = 8 then true else if i = 7 then true
    else if i = 6 then true else if i = 5 then true else if i = 4 then true else decide (i < 4)
  have hUnc9 := vkSsiProjScr_uncarve_slot (k := 9) (mask := maskAll10) (mask' := maskAll10)
    (by decide) hw15 hw15 (vkSsiArenaExtends_refl s15) (fun _ _ _ => rfl)
    (by simp only [show maskAll10 9 = true from rfl, ite_true]; exact fperm% h24)
  have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi hUnc9
  have hW := vkSsiProjScrMaskAt_weaken (m2 := fun k => k < 4 || (7 ≤ k && k < 10))
    (fun k _ hk => by
      dsimp [maskAll10]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
      have : k < 4 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
      rcases this with hlt | rfl | rfl | rfl
      · by_cases h9 : k = 9; · omega
        by_cases h8 : k = 8; · omega
        by_cases h7 : k = 7; · omega
        by_cases h6 : k = 6; · omega
        by_cases h5 : k = 5; · omega
        by_cases h4 : k = 4; · omega
        simp [h9, h8, h7, h6, h5, h4, hlt]
      · rfl
      · rfl
      · rfl) hCl
  apply vkSsi_wp_ret1
  exact hQ 1#64 s15 m24 (Or.inl rfl) hw15 he015
    (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hW)) (fun hc => by cases hc)

/-! ## 4. `brep_vkssi_eval_implicit_poly` & `project_pair_to_chart` WP Proofs (fns 11b–12) -/

/-- 11b. [Tier 2] `brep_vkssi_eval_implicit_poly` exact cleared implicit curve evaluator WP. -/
public theorem brep_vkssi_eval_implicit_poly_wp (Γ : Env)
    (hLin : Γ.Has "brep_vkssi_eval_local_lin" brepVkSsiEvalLocalLinSpec)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hMul : Γ.Has "brep_vkssi_poly2_mul" brepVkSsiPoly2MulSpec)
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec) :
    ∀ xs m Q X, brepVkSsiEvalImplicitPolySpec xs m Q X →
      Func.wp Γ brep_vkssi_eval_implicit_poly.body xs m Q X := by
  dsimp [brep_vkssi_eval_implicit_poly]
  rintro ⟨arenaPtr, sbPtr, scrPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, st, sb, R, hVal, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiProjScrWiredAt scrPtr st 4 ⋆
      VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  have hRoSb := hRoR mR hRm
  unfold Func.wp brep_vkssi_eval_implicit_poly_body
  apply wp_call_of_spec; apply hLin
  dsimp only [vals, Arg.val, brepVkSsiEvalLocalLinSpec]
  refine ⟨limbsPtr, tmpPtr, st, sb, VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ Eq mR,
    hVal, fperm% hmEq, fun _ h => vkSsiSurfRoAt_lift_eq (fperm% h) hRoSb,
    fun rc0 st0 m0 hrc0 hwf0 hext0 hOk0 hCap0 => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc0 with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · apply vkSsi_wp_ret1
      exact hQ 5#64 st0 m0 (Or.inr rfl) hwf0 hext0 (fun hc => by cases hc)
        (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (hCap0 rfl)))
  intro heq0
  simp only [CmpOp.evalBits, Arg.val] at heq0
  have hrc1 : rc0 = 1#64 := Classical.byContradiction (of_decide_eq_false heq0)
  subst hrc1
  have hm1 := hOk0 rfl
  obtain ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hldPolys, hScr0⟩ :=
    vkSsiProjScrMaskAt_load_polys
      (fperm% hm1 : (VkSsiProjScrMaskAt scrPtr st0 (fun k => k < 4 || (7 ≤ k && k < 10)) ⋆ _) m0)
  have hCapBuf : ∀ (stX : VkAlgArenaState) (mX : Mem 64) (maskX : Nat → Bool),
      stX.Wf → st0.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       VkSsiPoly2BufAt outPtr outCPtr 13 stX ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if maskX i then VkSsiPoly2BufAt pI cI 13 stX else VkSsiPoly2BufSlot pI cI 13) ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := by
    intro stX mX maskX hwfX hextX hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    have hAt := vkSsiProjScrMaskAt_to_at hCl
    have hSl := vkSsiPoly2BufAt_to_slot
      (fperm% hAt : (VkSsiPoly2BufAt outPtr outCPtr 13 stX ⋆ _) mX)
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX (vkSsiArenaExtends_trans hext0 hextX)
      (fun hc => by cases hc) (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hSl))
  have hCapSlot : ∀ (stX : VkAlgArenaState) (mX : Mem 64) (maskX : Nat → Bool),
      stX.Wf → st0.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if maskX i then VkSsiPoly2BufAt pI cI 13 stX else VkSsiPoly2BufSlot pI cI 13) ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (5#64, ()) mX := by
    intro stX mX maskX hwfX hextX hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    have hAt := vkSsiProjScrMaskAt_to_at hCl
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX (vkSsiArenaExtends_trans hext0 hextX)
      (fun hc => by cases hc) (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hAt))
  have hDoneBuf : ∀ (stX : VkAlgArenaState) (mX : Mem 64) (maskX : Nat → Bool),
      stX.Wf → st0.Extends stX →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆
       VkSsiPoly2BufAt outPtr outCPtr 13 stX ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if maskX i then VkSsiPoly2BufAt pI cI 13 stX else VkSsiPoly2BufSlot pI cI 13) ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) mX →
      Q (1#64, ()) mX := by
    intro stX mX maskX hwfX hextX hmX
    have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% hmX)
    have hAt := vkSsiProjScrMaskAt_to_at hCl
    exact hQ 1#64 stX mX (Or.inl rfl) hwfX (vkSsiArenaExtends_trans hext0 hextX)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hAt)) (fun hc => by cases hc)
  -- Load &polys[3..11]
  apply vkSsi_wp_load_poly_idx (idx := 3) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 4) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 5) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 6) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 7) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 8) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 9) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 10) (by decide) hldPolys
  apply vkSsi_wp_load_poly_idx (idx := 11) (by decide) hldPolys
  -- poly2_zero(out_poly, out_poly->stride_u)
  have hLdOutSu : loadVal m0 i64 (outPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 13) := by
    obtain ⟨m1', m2', hu1', hdj1', ⟨_, _, _, ha1⟩, hF1⟩ :=
      sep_iff.mp (fperm% hScr0 : (VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ _) m0)
    have h1 : (array64 outPtr _ ⋆ _) m0 :=
      fperm% (sep_iff.mpr ⟨m1', m2', hu1', hdj1', ha1, hF1⟩ : ((_ ⋆ _) ⋆ _) m0)
    exact loadVal_array64 (i := 3) (by simp) h1
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu
  apply wp_call_of_spec; apply hZero
  dsimp only [vals, Arg.val, brepVkSsiPoly2ZeroSpec]
  refine ⟨outCPtr, st0, _, by decide, hwf0,
    by rw [show (13#64 : BitVec 64).toNat = 13 from rfl]; exact fperm% hScr0, fun m1 h1 => ?_⟩
  rw [show (13#64 : BitVec 64).toNat = 13 from rfl] at h1
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro h; simp [CmpOp.evalBits] at h
  intro _
  have h1' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st0 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 st0 ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if (i < 4 || (7 ≤ i && i < 10)) then VkSsiPoly2BufAt pI cI 13 st0
         else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) m1 :=
    fperm% h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hlK, hlSc, _, _, _, _, _, _, _, _, _, _, _, _, hlR1, hlR2⟩ := hRoSb
  apply vkSsi_wp_add64; apply vkSsi_wp_load32 (loadVal_frame (fperm% h1') hlK)
  apply vkSsi_wp_zext32
  -- PLANE (kind == 0)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _
    apply vkSsiScr_wp_out_add_scale (ks := 9) hAddScale (by decide) rfl hwf0 h1'
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' he' h')
    intro s1 m2 hw1 he1 h2
    apply vkSsiScr_wp_out_trim_ret hTrim (fperm% h2)
    intro m3 h3; exact hDoneBuf s1 m3 _ hw1 he1 (fperm% h3)
  intro _
  -- dx = L1*L1 (4), dy = L2*L2 (5)
  apply vkSsiScr_wp_mul (ka := 7) (kb := 7) (ko := 4) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hwf0 (fperm% h1')
    (fun s' m' hw' he' h' =>
      hCapBuf s' m' _ hw' he' (fperm% (vkSsiPoly2BufAt_extends hwf0 hw' he' (fperm% h'))))
  intro s1 m2 hw1 he1 h2
  have h2' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s1 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s1 ⋆ _) m2 :=
    fperm% (vkSsiPoly2BufAt_extends hwf0 hw1 he1 (fperm% h2))
  apply vkSsiScr_wp_mul (ka := 8) (kb := 8) (ko := 5) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw1 (fperm% h2')
    (fun s' m' hw' he' h' =>
      hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he1 he')
        (fperm% (vkSsiPoly2BufAt_extends hw1 hw' he' (fperm% h'))))
  intro s2 m3 hw2 he2 h3; have he02 := vkSsiArenaExtends_trans he1 he2
  have h3' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s2 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s2 ⋆ _) m3 :=
    fperm% (vkSsiPoly2BufAt_extends hw1 hw2 he2 (fperm% h3))
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlSc)
  apply vkSsi_wp_mul64
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlR1)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlR1)
  apply vkSsi_wp_mul64
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlR2)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3') hlR2)
  apply vkSsi_wp_mul64
  -- CYLINDER (kind == 1)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _
    apply vkSsiScr_wp_mul (ka := 3) (kb := 3) (ko := 6) hMul
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw2 (fperm% h3')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he02 he')
        (fperm% (vkSsiPoly2BufAt_extends hw2 hw' he' (fperm% h'))))
    intro s3 m4 hw3 he3 h4; have he03 := vkSsiArenaExtends_trans he02 he3
    have h4' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s3 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s3 ⋆ _) m4 :=
      fperm% (vkSsiPoly2BufAt_extends hw2 hw3 he3 (fperm% h4))
    apply vkSsiScr_wp_zero (k := 10) hZero (by decide) hw3 (fperm% h4'); intro m5 h5
    apply vkSsiScr_wp_add_scale_arg (kd := 10) (ks := 6) hAddScale
      (by decide) (by decide) (by decide) rfl rfl hw3 h5
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he03 he')
        (fperm% (vkSsiPoly2BufAt_extends hw3 hw' he' (fperm% h'))))
    intro s4 m6 hw4 he4 h6; have he04 := vkSsiArenaExtends_trans he03 he4
    have h6' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s4 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s4 ⋆ _) m6 :=
      fperm% (vkSsiPoly2BufAt_extends hw3 hw4 he4 (fperm% h6))
    apply vkSsiScr_wp_out_add_scale (ks := 4) hAddScale (by decide) rfl hw4 (fperm% h6')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he04 he') h')
    intro s5 m7 hw5 he5 h7; have he05 := vkSsiArenaExtends_trans he04 he5
    apply vkSsiScr_wp_out_add_scale (ks := 5) hAddScale (by decide) rfl hw5 h7
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he05 he') h')
    intro s6 m8 hw6 he6 h8; have he06 := vkSsiArenaExtends_trans he05 he6
    apply vkSsiScr_wp_out_add_scale (ks := 10) hAddScale (by decide) rfl hw6 h8
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he06 he') h')
    intro s7 m9 hw7 he7 h9
    apply vkSsiScr_wp_out_trim_ret hTrim (fperm% h9)
    intro m10 h10; exact hDoneBuf s7 m10 _ hw7 (vkSsiArenaExtends_trans he06 he7) (fperm% h10)
  intro _
  -- CONE (kind == 2)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _
    apply vkSsiScr_wp_mul (ka := 9) (kb := 9) (ko := 6) hMul
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw2 (fperm% h3')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he02 he')
        (fperm% (vkSsiPoly2BufAt_extends hw2 hw' he' (fperm% h'))))
    intro s3 m4 hw3 he3 h4; have he03 := vkSsiArenaExtends_trans he02 he3
    have h4' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s3 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s3 ⋆ _) m4 :=
      fperm% (vkSsiPoly2BufAt_extends hw2 hw3 he3 (fperm% h4))
    apply vkSsiScr_wp_out_add_scale (ks := 4) hAddScale (by decide) rfl hw3 (fperm% h4')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he03 he') h')
    intro s4 m5 hw4 he4 h5; have he04 := vkSsiArenaExtends_trans he03 he4
    apply vkSsiScr_wp_out_add_scale (ks := 5) hAddScale (by decide) rfl hw4 h5
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he04 he') h')
    intro s5 m6 hw5 he5 h6; have he05 := vkSsiArenaExtends_trans he04 he5
    apply vkSsiScr_wp_out_add_scale (ks := 6) hAddScale (by decide) rfl hw5 h6
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he05 he') h')
    intro s6 m7 hw6 he6 h7
    apply vkSsiScr_wp_out_trim_ret hTrim (fperm% h7)
    intro m8 h8; exact hDoneBuf s6 m8 _ hw6 (vkSsiArenaExtends_trans he05 he6) (fperm% h8)
  intro _
  -- SPHERE (kind == 3)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _
    apply vkSsiScr_wp_mul (ka := 9) (kb := 9) (ko := 6) hMul
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw2 (fperm% h3')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he02 he')
        (fperm% (vkSsiPoly2BufAt_extends hw2 hw' he' (fperm% h'))))
    intro s3 m4 hw3 he3 h4; have he03 := vkSsiArenaExtends_trans he02 he3
    have h4' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s3 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s3 ⋆ _) m4 :=
      fperm% (vkSsiPoly2BufAt_extends hw2 hw3 he3 (fperm% h4))
    apply vkSsiScr_wp_mul (ka := 3) (kb := 3) (ko := 11) hMul
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw3 (fperm% h4')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he03 he')
        (fperm% (vkSsiPoly2BufAt_extends hw3 hw' he' (fperm% h'))))
    intro s4 m5 hw4 he4 h5; have he04 := vkSsiArenaExtends_trans he03 he4
    have h5' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s4 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s4 ⋆ _) m5 :=
      fperm% (vkSsiPoly2BufAt_extends hw3 hw4 he4 (fperm% h5))
    apply vkSsiScr_wp_zero (k := 10) hZero (by decide) hw4 (fperm% h5'); intro m6 h6
    apply vkSsiScr_wp_add_scale_arg (kd := 10) (ks := 11) hAddScale
      (by decide) (by decide) (by decide) rfl rfl hw4 h6
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he04 he')
        (fperm% (vkSsiPoly2BufAt_extends hw4 hw' he' (fperm% h'))))
    intro s5 m7 hw5 he5 h7; have he05 := vkSsiArenaExtends_trans he04 he5
    have h7' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s5 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s5 ⋆ _) m7 :=
      fperm% (vkSsiPoly2BufAt_extends hw4 hw5 he5 (fperm% h7))
    apply vkSsiScr_wp_out_add_scale (ks := 4) hAddScale (by decide) rfl hw5 (fperm% h7')
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he05 he') h')
    intro s6 m8 hw6 he6 h8; have he06 := vkSsiArenaExtends_trans he05 he6
    apply vkSsiScr_wp_out_add_scale (ks := 5) hAddScale (by decide) rfl hw6 h8
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he06 he') h')
    intro s7 m9 hw7 he7 h9; have he07 := vkSsiArenaExtends_trans he06 he7
    apply vkSsiScr_wp_out_add_scale (ks := 6) hAddScale (by decide) rfl hw7 h9
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he07 he') h')
    intro s8 m10 hw8 he8 h10; have he08 := vkSsiArenaExtends_trans he07 he8
    apply vkSsiScr_wp_out_add_scale (ks := 10) hAddScale (by decide) rfl hw8 h10
      (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he08 he') h')
    intro s9 m11 hw9 he9 h11
    apply vkSsiScr_wp_out_trim_ret hTrim (fperm% h11)
    intro m12 h12; exact hDoneBuf s9 m12 _ hw9 (vkSsiArenaExtends_trans he08 he9) (fperm% h12)
  intro _
  -- TORUS (kind == 4)
  apply vkSsiScr_wp_add_scale_arg (kd := 4) (ks := 5) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw2 (fperm% h3')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he02 he')
      (fperm% (vkSsiPoly2BufAt_extends hw2 hw' he' (fperm% h'))))
  intro s3 m4 hw3 he3 h4; have he03 := vkSsiArenaExtends_trans he02 he3
  have h4' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s3 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s3 ⋆ _) m4 :=
    fperm% (vkSsiPoly2BufAt_extends hw2 hw3 he3 (fperm% h4))
  apply vkSsiScr_wp_trim (k := 4) hTrim (by decide) rfl hw3 (fperm% h4'); intro m5 h5
  apply vkSsiScr_wp_mul (ka := 9) (kb := 9) (ko := 5) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw3 (fperm% h5)
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he03 he')
      (fperm% (vkSsiPoly2BufAt_extends hw3 hw' he' (fperm% h'))))
  intro s4 m6 hw4 he4 h6; have he04 := vkSsiArenaExtends_trans he03 he4
  have h6' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s4 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s4 ⋆ _) m6 :=
    fperm% (vkSsiPoly2BufAt_extends hw3 hw4 he4 (fperm% h6))
  apply vkSsiScr_wp_mul (ka := 3) (kb := 3) (ko := 6) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw4 (fperm% h6')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he04 he')
      (fperm% (vkSsiPoly2BufAt_extends hw4 hw' he' (fperm% h'))))
  intro s5 m7 hw5 he5 h7; have he05 := vkSsiArenaExtends_trans he04 he5
  have h7' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s5 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s5 ⋆ _) m7 :=
    fperm% (vkSsiPoly2BufAt_extends hw4 hw5 he5 (fperm% h7))
  apply vkSsiScr_wp_zero (k := 10) hZero (by decide) hw5 (fperm% h7'); intro m8 h8
  apply vkSsiScr_wp_add_scale_arg (kd := 10) (ks := 6) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw5 h8
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he05 he')
      (fperm% (vkSsiPoly2BufAt_extends hw5 hw' he' (fperm% h'))))
  intro s6 m9 hw6 he6 h9; have he06 := vkSsiArenaExtends_trans he05 he6
  have h9' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s6 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s6 ⋆ _) m9 :=
    fperm% (vkSsiPoly2BufAt_extends hw5 hw6 he6 (fperm% h9))
  apply vkSsiScr_wp_zero (k := 11) hZero (by decide) hw6 (fperm% h9'); intro m10 h10
  apply vkSsiScr_wp_add_scale_arg (kd := 11) (ks := 4) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw6 h10
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he06 he')
      (fperm% (vkSsiPoly2BufAt_extends hw6 hw' he' (fperm% h'))))
  intro s7 m11 hw7 he7 h11; have he07 := vkSsiArenaExtends_trans he06 he7
  have h11' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s7 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s7 ⋆ _) m11 :=
    fperm% (vkSsiPoly2BufAt_extends hw6 hw7 he7 (fperm% h11))
  apply vkSsiScr_wp_add_scale_arg (kd := 11) (ks := 5) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw7 (fperm% h11')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he07 he')
      (fperm% (vkSsiPoly2BufAt_extends hw7 hw' he' (fperm% h'))))
  intro s8 m12 hw8 he8 h12; have he08 := vkSsiArenaExtends_trans he07 he8
  have h12' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s8 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s8 ⋆ _) m12 :=
    fperm% (vkSsiPoly2BufAt_extends hw7 hw8 he8 (fperm% h12))
  apply vkSsi_wp_sub64
  apply vkSsiScr_wp_add_scale_arg (kd := 11) (ks := 10) hAddScale
    (by decide) (by decide) (by decide) rfl rfl hw8 (fperm% h12')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he08 he')
      (fperm% (vkSsiPoly2BufAt_extends hw8 hw' he' (fperm% h'))))
  intro s9 m13 hw9 he9 h13; have he09 := vkSsiArenaExtends_trans he08 he9
  have h13' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s9 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s9 ⋆ _) m13 :=
    fperm% (vkSsiPoly2BufAt_extends hw8 hw9 he9 (fperm% h13))
  apply vkSsiScr_wp_trim (k := 11) hTrim (by decide) rfl hw9 (fperm% h13'); intro m14 h14
  -- out_poly = tB * tB (11 * 11 -> out_poly)
  have h14Sl := vkSsiPoly2BufAt_to_slot
    (fperm% h14 : (VkSsiPoly2BufAt outPtr outCPtr 13 s9 ⋆ _) m14)
  apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepVkSsiPoly2MulSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, 13, s9, _, fperm% h14Sl,
    fun mR' hmR' =>
      ⟨vkSsiProjScr_ro_at (k := 11) (by decide) rfl hw9 (fperm% hmR'),
       vkSsiProjScr_ro_at (k := 11) (by decide) rfl hw9 (fperm% hmR')⟩,
    fun rcM s10 m15 hrcM hw10 he10 hOkM hCapM => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrcM with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · have hCl := vkSsiProjScr_close_open hnLo hnHi hpLo hpHi (fperm% (hCapM rfl))
      have hExt := vkSsiProjScrMaskAt_extends hw9 hw10 he10 hCl
      have hAt := vkSsiProjScrMaskAt_to_at hExt
      apply vkSsi_wp_ret1
      exact hQ 5#64 s10 m15 (Or.inr rfl) hw10
        (vkSsiArenaExtends_trans hext0 (vkSsiArenaExtends_trans he09 he10))
        (fun hc => by cases hc) (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hAt))
  intro heqM
  simp only [CmpOp.evalBits, Arg.val] at heqM
  have hrcM1 : rcM = 1#64 := Classical.byContradiction (of_decide_eq_false heqM)
  subst hrcM1
  have h15 := hOkM rfl
  have he010 := vkSsiArenaExtends_trans he09 he10
  have h15' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s10 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s10 ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if (if i = 11 then true else if i = 10 then true else if i = 6 then true
             else if i = 5 then true else if i = 4 then true
             else (i < 4 || (7 ≤ i && i < 10))) then VkSsiPoly2BufAt pI cI 13 s10
         else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ Eq mR) m15 := by
    have hCarve := vkSsiProjScr_carve_slot (k := 0) (by decide) (fperm% h15)
    simp only [show (if 0 = 11 then true else if 0 = 10 then true else if 0 = 6 then true
      else if 0 = 5 then true else if 0 = 5 then true else if 0 = 4 then true
      else (decide (0 < 4) || decide (7 ≤ 0) && decide (0 < 10))) = true from rfl, ite_true]
      at hCarve
    have hUnc := vkSsiProjScr_uncarve_slot (k := 0)
      (mask := fun i => if i = 11 then true else if i = 10 then true else if i = 6 then true
        else if i = 5 then true else if i = 5 then true else if i = 4 then true
        else (i < 4 || (7 ≤ i && i < 10)))
      (mask' := fun i => if i = 11 then true else if i = 10 then true else if i = 6 then true
        else if i = 5 then true else if i = 4 then true else (i < 4 || (7 ≤ i && i < 10)))
      (F := VkSsiArenaAt arenaPtr limbsPtr tmpPtr s10 ⋆
        VkSsiPoly2BufAt outPtr outCPtr 13 s10 ⋆ Eq mR)
      (by decide) hw9 hw10 he10 (fun i _ _ => by by_cases h5 : i = 5 <;> simp [h5])
      (by simp only [show (if 0 = 11 then true else if 0 = 10 then true else if 0 = 6 then true
            else if 0 = 5 then true else if 0 = 4 then true
            else (decide (0 < 4) || decide (7 ≤ 0) && decide (0 < 10))) = true from rfl, ite_true]
          exact fperm% (vkSsiPoly2BufAt_extends hw9 hw10 he10 (fperm% hCarve)))
    exact fperm% hUnc
  -- dy = tA * dx (10 * 4 -> 5)
  apply vkSsiScr_wp_mul (ka := 10) (kb := 4) (ko := 5) hMul
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hw10 (fperm% h15')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he010 he')
      (fperm% (vkSsiPoly2BufAt_extends hw10 hw' he' (fperm% h'))))
  intro s11 m16 hw11 he11 h16; have he011 := vkSsiArenaExtends_trans he010 he11
  have h16' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s11 ⋆
      VkSsiPoly2BufAt outPtr outCPtr 13 s11 ⋆ _) m16 :=
    fperm% (vkSsiPoly2BufAt_extends hw10 hw11 he11 (fperm% h16))
  apply vkSsi_wp_mul64
  apply vkSsiScr_wp_out_add_scale (ks := 5) hAddScale (by decide) rfl hw11 (fperm% h16')
    (fun s' m' hw' he' h' => hCapBuf s' m' _ hw' (vkSsiArenaExtends_trans he011 he') h')
  intro s12 m17 hw12 he12 h17
  apply vkSsiScr_wp_out_trim_ret hTrim (fperm% h17)
  intro m18 h18; exact hDoneBuf s12 m18 _ hw12 (vkSsiArenaExtends_trans he011 he12) (fperm% h18)

private theorem vkSsi_foldr_append_slot {f : Nat → Mem 64 → Prop} {k : Nat} :
    ∀ (L : List Nat) (F : Mem 64 → Prop) (m : Mem 64),
      (f k ⋆ (L.foldr (fun i acc => f i ⋆ acc) emp ⋆ F)) m →
      ((L ++ [k]).foldr (fun i acc => f i ⋆ acc) emp ⋆ F) m
  | [], _, _, h => by
    simp only [List.nil_append, List.foldr_cons, List.foldr_nil] at h ⊢; exact fperm% h
  | a :: t, F, m, h => by
    simp only [List.cons_append, List.foldr_cons] at h ⊢
    exact fperm% (vkSsi_foldr_append_slot t (f a ⋆ F) m (fperm% h))

private theorem vkSsi_proj_wire_step {numsPtr polysPtr : BitVec 64} {k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hslotP : (array64 (polysPtr + BitVec.ofNat 64 (32 * k))
      [numsPtr + BitVec.ofNat 64 (32 * (169 * k)), (0 : BitVec 64), (0 : BitVec 64),
       (13 : BitVec 64)] ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 676 ⋆
      ((List.range k).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆ F)) m) :
    ((List.range (k + 1)).foldr (fun i acc =>
      let pI := polysPtr + BitVec.ofNat 64 (32 * i)
      let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
      VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆ F) m := by
  have hOne : (VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * k))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 ⋆
      ((List.range k).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆ F)) m := by
    have hP : ((array64 (polysPtr + BitVec.ofNat 64 (32 * k))
        [numsPtr + BitVec.ofNat 64 (32 * (169 * k)), (0 : BitVec 64), (0 : BitVec 64),
         BitVec.ofNat 64 13] ⋆
        VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) (4 * (vkAlgMaxBivLen * 13))) ⋆
        ((List.range k).foldr (fun i acc =>
          let pI := polysPtr + BitVec.ofNat 64 (32 * i)
          let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
          VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆ F)) m := fperm% hslotP
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hP
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨0, 0, by decide, h1⟩, h2⟩
  rw [List.range_succ]
  exact vkSsi_foldr_append_slot (f := fun i =>
    VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * i))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * i))) 13) (List.range k) F m hOne

private theorem vkSsi_wp_store_arr64_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {p : BitVec 64} {vArg : Arg Val i64} {ws : List (BitVec 64)}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h0 : 0 < ws.length) (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set 0 vArg.val) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var p) k) m := by
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val (i := 0) h0 hm
  simp only [Nat.mul_zero, BitVec.add_zero] at ok hm'
  exact ⟨ok, hk _ hm'⟩

private theorem vkSsi_wp_store_arr64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {p off : BitVec 64} {vArg : Arg Val i64} {ws : List (BitVec 64)} {i : Nat}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < ws.length) (hoff : off = BitVec.ofNat 64 (8 * i))
    (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set i vArg.val) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (p + off)) k) m := by
  subst hoff
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val hi hm
  exact ⟨ok, hk _ hm'⟩

private theorem vkSsi_wp_store_info_pair {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {infoPtr : BitVec 64} {v0 v3 : Arg Val i64} {J : Cont []}
    {F : Mem 64 → Prop} (hm : (VkSsiWordSlots infoPtr 4 ⋆ F) m)
    (hJ : ∀ m', (VkSsiWordSlots infoPtr 4 ⋆ F) m' → J () m') :
    wp Γ Q X
      (Expr.store v0 (Arg.var infoPtr)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var infoPtr, Arg.imm 24, ()) } fun p =>
          Expr.store v3 (Arg.var p.fst) (Expr.jump J ()))) m := by
  obtain ⟨ok0, m1⟩ := vkSsiWordSlots_store v0.val (i := 0) (by decide) hm
  simp only [Nat.mul_zero, BitVec.add_zero] at ok0 m1
  refine ⟨ok0, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok3, m2⟩ := vkSsiWordSlots_store v3.val (i := 3) (by decide) m1
  exact ⟨ok3, hJ _ m2⟩

/-- 12. [Tier 2, EXPORT] `brep_vkssi_project_pair_to_chart` full 25-pair SSI projection WP. -/
public theorem brep_vkssi_project_pair_to_chart_wp (Γ : Env)
    (hCheck : Γ.Has "brep_vkssi_check_surf" brepVkSsiCheckSurfSpec)
    (hChart : Γ.Has "brep_vkssi_build_chart_polys" brepVkSsiBuildChartPolysSpec)
    (hImpl : Γ.Has "brep_vkssi_eval_implicit_poly" brepVkSsiEvalImplicitPolySpec) :
    ∀ xs m Q X, brepVkSsiProjectPairToChartSpec xs m Q X →
      Func.wp Γ brep_vkssi_project_pair_to_chart.body xs m Q X := by
  dsimp [brep_vkssi_project_pair_to_chart]
  rintro ⟨arenaPtr, saPtr, sbPtr, outPtr, infoPtr, scrPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨hArNe, hSaNe, hSbNe, hOutNe, hInfNe, hScrNe,
      limbsPtr, tmpPtr, outCPtr, outSu, st, sa, sb, R,
      hLimNe, hTmpNe, hOCNe, hm0, hRoR, hQ⟩)
  · unfold Func.wp brep_vkssi_project_pair_to_chart_body
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h2
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h3
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h4
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h5
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h6
    exfalso
    simp only [CmpOp.evalBits, Arg.val] at h1 h2 h3 h4 h5 h6
    rcases hNull with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact of_decide_eq_false h1 rfl | exact of_decide_eq_false h2 rfl
            | exact of_decide_eq_false h3 rfl | exact of_decide_eq_false h4 rfl
            | exact of_decide_eq_false h5 rfl | exact of_decide_eq_false h6 rfl
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
        VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆
        VkSsiWordSlots infoPtr 4 ⋆ VkSsiProjScrAt scrPtr ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
    obtain ⟨hwf0, hArOpen⟩ := vkSsiArenaLimbsAt_open
      (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
    obtain ⟨hLdLim, _, _, hLdTmp⟩ :=
      vkSsiArenaHdr_loads (fperm% hArOpen : (array64 arenaPtr _ ⋆ _) m)
    obtain ⟨mO, mFO, huO, hdjO, ⟨oldLu, oldLv, houtSuLe, hOArr⟩, hFO⟩ :=
      sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
    have hO1 : (array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆ _) m :=
      fperm% (sep_iff.mpr ⟨mO, mFO, huO, hdjO, hOArr, hFO⟩ : ((_ ⋆ _) ⋆ _) m)
    have hLdOutC : loadVal m i64 outPtr = some outCPtr := by
      simpa using loadVal_array64 (i := 0) (by simp) hO1
    have hLdOutSu : loadVal m i64 (outPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 outSu) :=
      loadVal_array64 (i := 3) (by simp) hO1
    obtain ⟨mS, mFS, huS, hdjS, ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hSArr⟩,
      hFS⟩ := sep_iff.mp (fperm% hmEq : (VkSsiProjScrAt scrPtr ⋆ _) m)
    have hSOpen : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
        VkSsiWordSlots numsPtr (4 * nCap) ⋆ VkSsiWordSlots polysPtr (4 * pCap) ⋆
        VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆
        VkSsiWordSlots infoPtr 4 ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mS, mFS, huS, hdjS, hSArr, hFS⟩ : ((_ ⋆ _) ⋆ _) m)
    have hLdNums : loadVal m i64 scrPtr = some numsPtr := by
      simpa using loadVal_array64 (i := 0) (by simp) (fperm% hSOpen : (array64 scrPtr _ ⋆ _) m)
    have hLdNCap : loadVal m i64 (scrPtr + (8 : BitVec 64)) = some (BitVec.ofNat 64 nCap) :=
      loadVal_array64 (i := 1) (by simp) (fperm% hSOpen : (array64 scrPtr _ ⋆ _) m)
    have hLdPolys : loadVal m i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
      loadVal_array64 (i := 2) (by simp) (fperm% hSOpen : (array64 scrPtr _ ⋆ _) m)
    have hLdPCap : loadVal m i64 (scrPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 pCap) :=
      loadVal_array64 (i := 3) (by simp) (fperm% hSOpen : (array64 scrPtr _ ⋆ _) m)
    have hFail3 : Q (3#64, ()) m :=
      hQ 3#64 st m (Or.inr (Or.inl rfl)) hwf0 (vkSsiArenaExtends_refl st)
        (fun hc => by cases hc) (fun _ => hm0)
    have hFail5 : Q (5#64, ()) m :=
      hQ 5#64 st m (Or.inr (Or.inr (Or.inl rfl))) hwf0 (vkSsiArenaExtends_refl st)
        (fun hc => by cases hc) (fun _ => hm0)
    unfold Func.wp brep_vkssi_project_pair_to_chart_body
    -- 6 pointer null checks + 5 field null checks + 3 capacity checks
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_load64 hLdLim
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdTmp
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_load64 hLdOutC
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_load64 hLdNums
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdPolys
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail5
    intro hOutSuEq13
    have houtSu13 : outSu = 13 := by
      simp only [CmpOp.evalBits, Arg.val] at hOutSuEq13
      have h := congrArg BitVec.toNat (Classical.byContradiction (of_decide_eq_false hOutSuEq13))
      rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)] at h; exact h
    subst houtSu13
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdNCap
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail5
    intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdPCap
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail5
    intro _
    -- check_surf(sa) and check_surf(sb)
    obtain ⟨hRoSa, hRoSb⟩ := hRoR mR hRm
    have hRoSaM : VkSsiSurfRoAt saPtr sa m := vkSsiSurfRoAt_lift_eq (fperm% hmEq) hRoSa
    have hRoSbM : VkSsiSurfRoAt sbPtr sb m := vkSsiSurfRoAt_lift_eq (fperm% hmEq) hRoSb
    apply wp_call_of_spec; apply hCheck
    dsimp only [vals, Arg.val, brepVkSsiCheckSurfSpec]
    refine Or.inr ⟨hSaNe, sa, hRoSaM, fun rcA hrcA => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro hAOk
    have hValSa : VkSsiSurfValid sa := by
      simp only [CmpOp.evalBits, Arg.val] at hAOk
      have h1 : rcA = 1#64 := Classical.byContradiction (of_decide_eq_false hAOk)
      rcases hrcA with ⟨_, hv⟩ | ⟨hc, _⟩
      · exact hv
      · rw [hc] at h1; cases h1
    apply wp_call_of_spec; apply hCheck
    dsimp only [vals, Arg.val, brepVkSsiCheckSurfSpec]
    refine Or.inr ⟨hSbNe, sb, hRoSbM, fun rcB hrcB => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro hBOk
    have hValSb : VkSsiSurfValid sb := by
      simp only [CmpOp.evalBits, Arg.val] at hBOk
      have h1 : rcB = 1#64 := Classical.byContradiction (of_decide_eq_false hBOk)
      rcases hrcB with ⟨_, hv⟩ | ⟨hc, _⟩
      · exact hv
      · rw [hc] at h1; cases h1
    -- Split nums[0..4*nCap-1] and polys[0..4*pCap-1] into 12-prefix + tail
    have hSplitScr : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap,
          polysPtr, BitVec.ofNat 64 pCap] ⋆
        VkSsiWordSlots numsPtr (676 * 12) ⋆
        VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
        VkSsiWordSlots polysPtr (4 * 12) ⋆
        VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆
        VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆
        VkSsiWordSlots infoPtr 4 ⋆ Eq mR) m := by
      have hN : (VkSsiWordSlots numsPtr (676 * 12 + 4 * (nCap - 2028)) ⋆
          (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
           VkSsiWordSlots polysPtr (4 * pCap) ⋆ VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
           VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ VkSsiWordSlots infoPtr 4 ⋆ Eq mR)) m := by
        rw [show 676 * 12 + 4 * (nCap - 2028) = 4 * nCap by omega]; exact fperm% hSOpen
      have hN2 := vkSsiWordSlots_split_sep hN
      rw [show 8 * (676 * 12) = 32 * 2028 by decide] at hN2
      have hP : (VkSsiWordSlots polysPtr (4 * 12 + 4 * (pCap - 12)) ⋆
          (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
           VkSsiWordSlots numsPtr (676 * 12) ⋆
           VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
           VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆
           VkSsiWordSlots infoPtr 4 ⋆ Eq mR)) m := by
        rw [show 4 * 12 + 4 * (pCap - 12) = 4 * pCap by omega]; exact fperm% hN2
      have hP2 := vkSsiWordSlots_split_sep hP
      rw [show 8 * (4 * 12) = 32 * 12 by decide] at hP2
      exact fperm% hP2
    -- Wiring loop k = 0 .. 11
    floop_inv
      (inv := fun (kBv, ()) ml =>
        kBv.toNat ≤ 12 ∧
        (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
         (List.range kBv.toNat).foldr (fun i acc =>
           let pI := polysPtr + BitVec.ofNat 64 (32 * i)
           let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
           VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆
         VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * kBv.toNat)))
           (676 * (12 - kBv.toNat)) ⋆
         VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * kBv.toNat))
           (4 * (12 - kBv.toNat)) ⋆
         VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
         VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆
         VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆
         VkSsiWordSlots infoPtr 4 ⋆ Eq mR) ml)
      (μ := fun (kBv, ()) => 12 - kBv.toNat)
    · fjump
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.range_zero, List.foldr_nil,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      exact fperm% hSplitScr
    rename_i kBv ml ihK hkLe hmK
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hKLt
      have hkLt : kBv.toNat < 12 := by
        simp only [CmpOp.evalBits, Arg.val] at hKLt
        have h := vkSsi_ult_true hKLt; rwa [show (12 : BitVec 64).toNat = 12 from rfl] at h
      have hLdN' : loadVal ml i64 scrPtr = some numsPtr := by
        simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmK : (array64 scrPtr _ ⋆ _) ml)
      have hLdP' : loadVal ml i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
        loadVal_array64 (i := 2) (by simp) (fperm% hmK : (array64 scrPtr _ ⋆ _) ml)
      -- Split head 4 words from polys tail and head 676 words from nums tail
      have hSpP : (VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * kBv.toNat))
          (4 + 4 * (12 - (kBv.toNat + 1))) ⋆
          (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
           (List.range kBv.toNat).foldr (fun i acc =>
             let pI := polysPtr + BitVec.ofNat 64 (32 * i)
             let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
             VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆
           VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * kBv.toNat)))
             (676 * (12 - kBv.toNat)) ⋆
           VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
           VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆
           VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆
           VkSsiWordSlots infoPtr 4 ⋆ Eq mR)) ml := by
        rw [show 4 + 4 * (12 - (kBv.toNat + 1)) = 4 * (12 - kBv.toNat) by omega]; exact fperm% hmK
      have hSpP2 := vkSsiWordSlots_split_sep hSpP
      rw [vkSsi_bv64_add_ofNat,
        show 32 * kBv.toNat + 8 * 4 = 32 * (kBv.toNat + 1) by omega] at hSpP2
      have hSpN : (VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * (169 * kBv.toNat)))
          (676 + 676 * (12 - (kBv.toNat + 1))) ⋆
          (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
           (List.range kBv.toNat).foldr (fun i acc =>
             let pI := polysPtr + BitVec.ofNat 64 (32 * i)
             let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
             VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp ⋆
           VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * kBv.toNat)) 4 ⋆
           VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * (kBv.toNat + 1)))
             (4 * (12 - (kBv.toNat + 1))) ⋆
           VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
           VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆
           VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆
           VkSsiWordSlots infoPtr 4 ⋆ Eq mR)) ml := by
        rw [show 676 + 676 * (12 - (kBv.toNat + 1)) = 676 * (12 - kBv.toNat) by omega]
        exact fperm% hSpP2
      have hSpN2 := vkSsiWordSlots_split_sep hSpN
      rw [vkSsi_bv64_add_ofNat,
        show 32 * (169 * kBv.toNat) + 8 * 676 = 32 * (169 * (kBv.toNat + 1)) by omega] at hSpN2
      obtain ⟨mP4, mR4, hu4, hdj4, ⟨ws4, hlen4, ha4⟩, hR4⟩ := sep_iff.mp
        (fperm% hSpN2 : (VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * kBv.toNat)) 4 ⋆ _) ml)
      have hA4 := sep_iff.mpr ⟨mP4, mR4, hu4, hdj4, ha4, hR4⟩
      have hAddrP : polysPtr + kBv * (32 : BitVec 64) =
          polysPtr + BitVec.ofNat 64 (32 * kBv.toNat) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (32 : BitVec 64).toNat = 32 from rfl,
          Nat.mul_comm]
      have hAddrN : numsPtr + (kBv * (169 : BitVec 64)) * (32 : BitVec 64) =
          numsPtr + BitVec.ofNat 64 (32 * (169 * kBv.toNat)) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat,
          show (169 : BitVec 64).toNat = 169 from rfl, show (32 : BitVec 64).toNat = 32 from rfl]
        have h1 : (kBv.toNat * 169) % 2 ^ 64 = kBv.toNat * 169 := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdP'
      apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      apply vkSsi_wp_load64 hLdN'
      apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      dsimp only [Arg.val]; rw [hAddrP, hAddrN]
      apply vkSsi_wp_store_arr64_0 (by omega) hA4; intro m1 hm1
      have hLdP1 : loadVal m1 i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
        loadVal_array64 (i := 2) (by simp) (fperm% hm1 : (array64 scrPtr _ ⋆ _) m1)
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdP1
      apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
      dsimp only [Arg.val]; rw [hAddrP]
      apply vkSsi_wp_store_arr64 (i := 1) (off := 8#64) (by simp [hlen4]) (by decide) hm1
      intro m2 hm2
      have hLdP2 : loadVal m2 i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
        loadVal_array64 (i := 2) (by simp) (fperm% hm2 : (array64 scrPtr _ ⋆ _) m2)
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdP2
      apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
      dsimp only [Arg.val]; rw [hAddrP]
      apply vkSsi_wp_store_arr64 (i := 2) (off := 16#64) (by simp [hlen4]) (by decide) hm2
      intro m3 hm3
      have hLdP3 : loadVal m3 i64 (scrPtr + (16 : BitVec 64)) = some polysPtr :=
        loadVal_array64 (i := 2) (by simp) (fperm% hm3 : (array64 scrPtr _ ⋆ _) m3)
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdP3
      apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
      dsimp only [Arg.val]; rw [hAddrP]
      apply vkSsi_wp_store_arr64 (i := 3) (off := 24#64) (by simp [hlen4]) (by decide) hm3
      intro m4 hm4
      dsimp only [Arg.val] at hm4
      let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * kBv.toNat))
      have hWsEq : (((ws4.set 0 cK).set 1 0).set 2 0).set 3 13 =
          [cK, (0 : BitVec 64), (0 : BitVec 64), (13 : BitVec 64)] := by
        match ws4, hlen4 with | [_, _, _, _], _ => rfl
      rw [hWsEq] at hm4
      have hWired := vkSsi_proj_wire_step (fperm% hm4)
      have hk1 := vkSsi_bv64_add1_toNat (x := kBv) (by omega)
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ihK (kBv + 1#64, ()) m4 (by dsimp only; omega)
        ⟨by dsimp only; omega, by dsimp only; rw [hk1]; exact fperm% hWired⟩
    -- Exit wiring loop: k == 12
    intro hKGe
    have hkEq : kBv.toNat = 12 := by
      simp only [CmpOp.evalBits, Arg.val] at hKGe
      have := vkSsi_ult_false hKGe; rw [show (12 : BitVec 64).toNat = 12 from rfl] at this; omega
    simp only [hkEq, Nat.sub_self, Nat.mul_zero, vkSsiWordSlots_zero] at hmK
    have hWired0 : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
        VkSsiProjScrWiredAt scrPtr st 0 ⋆
        VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ VkSsiWordSlots infoPtr 4 ⋆ Eq mR) ml := by
      have hCl := vkSsiProjScr_close_open (mask := fun k => decide (k < 0)) hnLo hnHi hpLo hpHi (by
        have hEqM0 : (List.range 12).foldr (fun i acc =>
            let pI := polysPtr + BitVec.ofNat 64 (32 * i)
            let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
            (if decide (i < 0) = true then VkSsiPoly2BufAt pI cI 13 st
             else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp =
          (List.range 12).foldr (fun i acc =>
            let pI := polysPtr + BitVec.ofNat 64 (32 * i)
            let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
            VkSsiPoly2BufSlot pI cI 13 ⋆ acc) emp := rfl
        rw [hEqM0]; exact fperm% hmK)
      exact fperm% [VkSsiProjScrWiredAt] hCl
    -- Call build_chart_polys
    apply wp_call_of_spec; apply hChart
    dsimp only [vals, Arg.val, brepVkSsiBuildChartPolysSpec]
    refine ⟨limbsPtr, tmpPtr, st, sa,
      VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ VkSsiWordSlots infoPtr 4 ⋆ Eq mR,
      hValSa, fperm% hWired0, fun _ hmR => by
        obtain ⟨_, _, _, _, _, _⟩ := sep_iff.mp (fperm% hmR : (Eq mR ⋆ _) _)
        exact vkSsiSurfRoAt_lift_eq (fperm% hmR) hRoSa,
      fun rc1 st1 m1 hrc1 hwf1 hext1 hOk1 hCap1 => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hne
      rcases hrc1 with rfl | rfl
      · simp [CmpOp.evalBits] at hne
      · apply vkSsi_wp_ret1
        exact hQ 5#64 st1 m1 (Or.inr (Or.inr (Or.inl rfl))) hwf1 hext1
          (fun hc => by cases hc) (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (hCap1 rfl)))
    intro heq1
    simp only [CmpOp.evalBits, Arg.val] at heq1
    have hrc1Ok : rc1 = 1#64 := Classical.byContradiction (of_decide_eq_false heq1)
    subst hrc1Ok
    have hm1 := hOk1 rfl
    -- Call eval_implicit_poly
    apply wp_call_of_spec; apply hImpl
    dsimp only [vals, Arg.val, brepVkSsiEvalImplicitPolySpec]
    refine ⟨limbsPtr, tmpPtr, outCPtr, st1, sb, VkSsiWordSlots infoPtr 4 ⋆ Eq mR,
      hValSb, fperm% hm1, fun _ hmR => vkSsiSurfRoAt_lift_eq (fperm% hmR) hRoSb,
      fun rc2 st2 m2 hrc2 hwf2 hext2 hOk2 hCap2 => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hne
      rcases hrc2 with rfl | rfl
      · simp [CmpOp.evalBits] at hne
      · apply vkSsi_wp_ret1
        exact hQ 5#64 st2 m2 (Or.inr (Or.inr (Or.inl rfl))) hwf2
          (vkSsiArenaExtends_trans hext1 hext2) (fun hc => by cases hc)
          (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (hCap2 rfl)))
    intro heq2
    simp only [CmpOp.evalBits, Arg.val] at heq2
    have hrc2Ok : rc2 = 1#64 := Classical.byContradiction (of_decide_eq_false heq2)
    subst hrc2Ok
    have hm2 := hOk2 rfl
    -- Load out_poly->len_u, out_poly->len_v and write out_info[0..3]
    obtain ⟨mO2, mF2, huO2, hdjO2, ⟨lu, lv, _, _, _, _, _, _, haO2⟩, hFO2⟩ :=
      sep_iff.mp (fperm% hm2 : (VkSsiPoly2BufAt outPtr outCPtr 13 st2 ⋆ _) m2)
    have hOHdr : (array64 outPtr [outCPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv,
        BitVec.ofNat 64 13] ⋆ _) m2 :=
      fperm% (sep_iff.mpr ⟨mO2, mF2, huO2, hdjO2, haO2, hFO2⟩ : ((_ ⋆ _) ⋆ _) m2)
    obtain ⟨_, hldLu, hldLv, _⟩ := vkSsi_poly2_hdr_loads hOHdr
    have hDone : ∀ mF, (VkSsiWordSlots infoPtr 4 ⋆
        (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st2 ⋆
         VkSsiProjScrAt scrPtr ⋆ VkSsiPoly2BufAt outPtr outCPtr 13 st2 ⋆ Eq mR)) mF →
        Q (1#64, ()) mF := fun mF hmF =>
      hQ 1#64 st2 mF (Or.inl rfl) hwf2 (vkSsiArenaExtends_trans hext1 hext2)
        (fun _ => ⟨hValSa, hValSb, rfl, vkSsi_sep_eq_to_pred hRm (fperm% hmF)⟩)
        (fun hc => absurd rfl hc)
    have hm2Info : (VkSsiWordSlots infoPtr 4 ⋆
        (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st2 ⋆
         VkSsiProjScrAt scrPtr ⋆ VkSsiPoly2BufAt outPtr outCPtr 13 st2 ⋆ Eq mR)) m2 := fperm% hm2
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hldLu
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hldLv
    apply wp_join_group (ts := []) (P := fun () mlC => mlC = m2)
    · rintro _Jc ⟨⟩ mlC rfl
      apply vkSsi_wp_blk
      obtain ⟨ok0, mS1⟩ := vkSsiWordSlots_store (1 : BitVec 64) (i := 0) (by decide) hm2Info
      simp only [Nat.mul_zero, BitVec.add_zero] at ok0 mS1
      refine ⟨ok0, ?_⟩
      apply vkSsi_wp_add64
      obtain ⟨ok1, mS2⟩ := vkSsiWordSlots_store (0 : BitVec 64) (i := 1) (by decide) mS1
      refine ⟨ok1, ?_⟩
      apply vkSsi_wp_add64
      obtain ⟨ok2, mS3⟩ := vkSsiWordSlots_store (0 : BitVec 64) (i := 2) (by decide) mS2
      refine ⟨ok2, ?_⟩
      apply vkSsi_wp_add64
      obtain ⟨ok3, mS4⟩ := vkSsiWordSlots_store (0 : BitVec 64) (i := 3) (by decide) mS3
      refine ⟨ok3, ?_⟩
      apply vkSsi_wp_ret1; exact hDone _ mS4
    · intro Jc hJc
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_jump; exact hJc () m2 rfl
      intro _
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_jump; exact hJc () m2 rfl
      intro _
      apply vkSsi_wp_sub64; apply vkSsi_wp_sub64
      apply wp_join_group (ts := [i64]) (P := fun _ mlB => mlB = m2)
      · rintro _Jb ⟨bidegBv, ⟨⟩⟩ mlB rfl
        apply vkSsi_wp_blk; apply vkSsi_wp_add64
        apply vkSsi_wp_store_slot64 (i := 1) (off := 8#64) (by decide) (by decide) hm2Info
        intro mS1 hmS1
        apply vkSsi_wp_add64
        apply vkSsi_wp_store_slot64 (i := 2) (off := 16#64) (by decide) (by decide) hmS1
        intro mS2 hmS2
        apply wp_join_group (ts := []) (P := fun () mlE =>
          (VkSsiWordSlots infoPtr 4 ⋆
           (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st2 ⋆
            VkSsiProjScrAt scrPtr ⋆ VkSsiPoly2BufAt outPtr outCPtr 13 st2 ⋆ Eq mR)) mlE)
        · rintro _Je ⟨⟩ mlE hmE
          apply vkSsi_wp_blk; apply vkSsi_wp_ret1; exact hDone mlE hmE
        · intro Je hJe
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; exact vkSsi_wp_store_info_pair hmS2 (hJe ())
          intro _
          apply wp_join_group (ts := []) (P := fun () mlE =>
            (VkSsiWordSlots infoPtr 4 ⋆
             (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st2 ⋆
              VkSsiProjScrAt scrPtr ⋆ VkSsiPoly2BufAt outPtr outCPtr 13 st2 ⋆ Eq mR)) mlE)
          · rintro _ ⟨⟩ mlE hmE; apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJe () mlE hmE
          · intro Je2 hJe2
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _
              apply vkSsi_wp_store_slot64_0 (by decide) hmS2; intro mE1 hmE1
              apply wp_join_group (ts := [i64]) (P := fun _ mlF =>
                (VkSsiWordSlots infoPtr 4 ⋆
                 (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st2 ⋆
                  VkSsiProjScrAt scrPtr ⋆ VkSsiPoly2BufAt outPtr outCPtr 13 st2 ⋆ Eq mR)) mlF)
              · rintro _Jf ⟨flBv, ⟨⟩⟩ mlF hmF
                apply vkSsi_wp_blk; apply vkSsi_wp_add64
                apply vkSsi_wp_store_slot64 (i := 3) (off := 24#64) (by decide) (by decide) hmF
                intro mE2 hmE2; apply vkSsi_wp_jump; exact hJe2 () mE2 hmE2
              · intro Jf hJf
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _; apply vkSsi_wp_jump; exact hJf _ mE1 hmE1
                · intro _; apply vkSsi_wp_jump; exact hJf _ mE1 hmE1
            intro _
            apply wp_join_group (ts := []) (P := fun () mlE =>
              (VkSsiWordSlots infoPtr 4 ⋆
               (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st2 ⋆
                VkSsiProjScrAt scrPtr ⋆ VkSsiPoly2BufAt outPtr outCPtr 13 st2 ⋆ Eq mR)) mlE)
            · rintro _ ⟨⟩ mlE hmE; apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJe2 () mlE hmE
            · intro Je3 hJe3
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; exact vkSsi_wp_store_info_pair hmS2 (hJe3 ())
              · intro _; exact vkSsi_wp_store_info_pair hmS2 (hJe3 ())
      · intro Jb hJb
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_jump; exact hJb _ m2 rfl
        · intro _; apply vkSsi_wp_jump; exact hJb _ m2 rfl

#assert_std3 brep_vkssi_build_local_chart_wp
#assert_std3 brep_vkssi_build_chart_polys_wp
#assert_std3 brep_vkssi_eval_local_lin_wp
#assert_std3 brep_vkssi_eval_implicit_poly_wp
#assert_std3 brep_vkssi_project_pair_to_chart_wp

end LeanQbe.T.Examples.BRep.Proofs

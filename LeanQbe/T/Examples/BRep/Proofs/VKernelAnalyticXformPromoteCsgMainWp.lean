/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformSurfCsgWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteCsgWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteCsgMainHelpers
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
# FrameCalc V2.10 Polyhedral-to-CSG Main Export & Helpers WP Proofs (`16a..16`) for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformPromoteCsgMainWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100%` `#assert_std3`, all decls `<= 450` lines)
Tier-1 total-correctness WP proofs:
- `vkax_promote_csg_check_bsp_wp`
- `vkax_store_csg_node_wp`
- `vkax_promote_csg_init_wp`
- `vkax_promote_csg_leaf5_wp`
- `vkax_promote_poly_to_csg_wp` (**[EXPORT 5]**)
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 0. Local Frame & Slot Splitting Helpers -/

private theorem vkax_frame_eq_promoteCsgIn {P : Mem 64 → Prop} {mR0 m : Mem 64} {p : BitVec 64}
    {verts : List VkPolyVertModel} {bspNodes : List Bsp3DNodeModel} {gridDen : Nat}
    (h : (P ⋆ Eq mR0) m) (hIn : VkaxPromoteCsgInRoAt p verts bspNodes gridDen mR0) :
    VkaxPromoteCsgInRoAt p verts bspNodes gridDen m := by
  rcases hIn with ⟨shH, shB, vP, bP, h1, h2, h3, h4, l0, l1, l2, l3, l4, hNull, hNN, hArr⟩
  refine ⟨shH, shB, vP, bP, h1, h2, h3, h4,
    vkax_load_from_eq h l0, vkax_load_from_eq h l1, vkax_load_from_eq h l2,
    vkax_load_from_eq h l3, vkax_load_from_eq h l4, hNull, fun hne => ?_,
    fun i hi => vkax_frame_eq_bspNode h (hArr i hi)⟩
  rcases hNN hne with ⟨hbne, hvne, vCap, hle, h56, lh0, lb0, lb1, hvArr⟩
  exact ⟨hbne, hvne, vCap, hle, h56, vkax_load_from_eq h lh0, vkax_load_from_eq h lb0,
    vkax_load_from_eq h lb1, fun i hi => vkax_frame_eq_polyVert h (hvArr i hi)⟩

private theorem vkax_frame_eq_csgOutHdr {P : Mem 64 → Prop} {mR0 m : Mem 64}
    {p sPtr nPtr outSolPtr : BitVec 64} {sCap nCap : Nat}
    (h : (P ⋆ Eq mR0) m) (hO : VkaxCsgOutHdrRoAt p sPtr nPtr outSolPtr sCap nCap mR0) :
    VkaxCsgOutHdrRoAt p sPtr nPtr outSolPtr sCap nCap m := by
  rcases hO with ⟨h1, h2, h3, h4, h5, h6, l0, l1, l2, l3, l4⟩
  exact ⟨h1, h2, h3, h4, h5, h6, vkax_load_from_eq h l0, vkax_load_from_eq h l1,
    vkax_load_from_eq h l2, vkax_load_from_eq h l3, vkax_load_from_eq h l4⟩

private theorem vkax_arraySlots_split_loc {w a b : Nat} {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (VkaxArraySlots w p (a + b) ⋆ R) m) :
    (VkaxArraySlots w p a ⋆
     VkaxArraySlots w (p + BitVec.ofNat 64 (8 * w * a)) b ⋆ R) m := by
  induction a generalizing p R with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkaxArraySlots] at h ⊢; fperm h
  | succ k ih =>
    rw [Nat.succ_add] at h
    rw [show VkaxArraySlots w p (k + b + 1) =
      VkaxWord64Slots p w ⋆ VkaxArraySlots w (p + BitVec.ofNat 64 (8 * w)) (k + b) from rfl] at h
    rw [show VkaxArraySlots w p (k + 1) =
      VkaxWord64Slots p w ⋆ VkaxArraySlots w (p + BitVec.ofNat 64 (8 * w)) k from rfl]
    have h1 := ih (p := p + BitVec.ofNat 64 (8 * w)) (R := VkaxWord64Slots p w ⋆ R) (by fperm h)
    have hEq : p + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w * k) =
        p + BitVec.ofNat 64 (8 * w * (k + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (p + BitVec.ofNat 64 ·) (by rw [Nat.mul_succ, Nat.add_comm])
    rw [hEq] at h1; fperm h1

/-! ## 1. Internal Promotion Helpers (`16a`, `16b0`, `16b`, `16c`) -/

/-- 16a. `brep_vkax_promote_csg_check_bsp`: read-only `Bsp3DFlatWf` validator. -/
public theorem vkax_promote_csg_check_bsp_wp (Γ : Env) :
    ∀ xs m Q X, vkaxPromoteCsgCheckBspSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_csg_check_bsp.body xs m Q X := by
  dsimp only [brep_vkax_promote_csg_check_bsp, vkaxPromoteCsgCheckBspSpec]
  rintro ⟨inPtr, ⟨⟩⟩ m Q X ⟨verts, bspNodes, gridDen, hNnPos, hNnLe, hInRo, hQ⟩
  rcases hInRo with ⟨_, _, _, bspPtr, _, _, _, _, _, _, lBsp, lNn, _, _, _, hBspArr⟩
  have hMem0 : (emp ⋆ Eq m) m := by rw [emp_sep]
  unfold Func.wp brep_vkax_promote_csg_check_bsp_body
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 24 : BitVec 64) = inPtr + 24#64 from rfl]
  apply vkax_wp_load64 lNn
  refine vkax_promote_csg_loop1_wp (by omega)
    (by unfold vkaxMaxBspNodes at hNnLe; exact hNnLe) hMem0 lBsp hBspArr
    (fun i hi hNot =>
      hQ 3#64 ⟨fun h => absurd h (by decide), fun h => False.elim (hNot (h.2.2 i hi))⟩)
    fun hWf => hQ 1#64 ⟨fun _ => hWf, fun _ => rfl⟩

/-- 16b0. `brep_vkax_store_csg_node`: store one zero-slab `BrepVkabCsgNode` at `nodes[idx]`. -/
public theorem vkax_store_csg_node_wp (Γ : Env) :
    ∀ xs m Q X, vkaxStoreCsgNodeSpec xs m Q X →
      Func.wp Γ brep_vkax_store_csg_node.body xs m Q X := by
  dsimp only [brep_vkax_store_csg_node, vkaxStoreCsgNodeSpec]
  rintro ⟨nodesPtr, idx, op, lidx, ridx, ⟨⟩⟩ m Q X ⟨R, hIdx57, hMem, hQ⟩
  have hMul : idx * 64#64 = BitVec.ofNat 64 (64 * idx.toNat) :=
    vkax_bv64_mul_stride_var idx 64 (by decide)
  let bp := nodesPtr + BitVec.ofNat 64 (64 * idx.toNat)
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hmU⟩ :=
    vkax_word64Slots_8_unpack (fperm% hMem : (VkaxWord64Slots bp 8 ⋆ R) m)
  unfold Func.wp brep_vkax_store_csg_node_body
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (idx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * idx.toNat) from hMul]
  refine vkax_wp_store64_cell (fperm% hmU : (cell64 bp q0 ⋆ _) m) fun m1 hm1 => ?_
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (idx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * idx.toNat) from hMul,
      show (bp + 8 : BitVec 64) = bp + 8#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm1 : (cell64 (bp + 8#64) q1 ⋆ _) m1) fun m2 hm2 => ?_
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (idx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * idx.toNat) from hMul,
      show (bp + 16 : BitVec 64) = bp + 16#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm2 : (cell64 (bp + 16#64) q2 ⋆ _) m2) fun m3 hm3 => ?_
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (idx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * idx.toNat) from hMul,
      show (bp + 24 : BitVec 64) = bp + 24#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm3 : (cell64 (bp + 24#64) q3 ⋆ _) m3) fun m4 hm4 => ?_
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (idx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * idx.toNat) from hMul,
      show (bp + 32 : BitVec 64) = bp + 32#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm4 : (cell64 (bp + 32#64) q4 ⋆ _) m4) fun m5 hm5 => ?_
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (idx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * idx.toNat) from hMul,
      show (bp + 40 : BitVec 64) = bp + 40#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm5 : (cell64 (bp + 40#64) q5 ⋆ _) m5) fun m6 hm6 => ?_
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (idx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * idx.toNat) from hMul,
      show (bp + 48 : BitVec 64) = bp + 48#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm6 : (cell64 (bp + 48#64) q6 ⋆ _) m6) fun m7 hm7 => ?_
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (idx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * idx.toNat) from hMul,
      show (bp + 56 : BitVec 64) = bp + 56#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm7 : (cell64 (bp + 56#64) q7 ⋆ _) m7) fun m8 hm8 => ?_
  have hOp : BitVec.ofNat 64 op.toNat = op := BitVec.eq_of_toNat_eq (by simp)
  have hLi : BitVec.ofNat 64 lidx.toNat = lidx := BitVec.eq_of_toNat_eq (by simp)
  have hRi : BitVec.ofNat 64 ridx.toNat = ridx := BitVec.eq_of_toNat_eq (by simp)
  have hNd := vkax_csgNodeAt_of_stores (p := bp)
    (nd := ⟨op.toNat, lidx.toNat, ridx.toNat, 0, 0, 0⟩)
    op.isLt lidx.isLt ridx.isLt (by dsimp only; decide)
    (by dsimp only; unfold vkabInI64; omega) (by dsimp only; unfold vkabInI64; omega)
    (by dsimp only; rw [hOp, hLi, hRi]; fperm hm8)
  exact hQ m8 (by fperm hNd)

/-- 16b. `brep_vkax_promote_csg_init`: write canonical `surfs[0]` and constant `nodes[0..3]`. -/
public theorem vkax_promote_csg_init_wp (Γ : Env)
    (hStNode : Γ.Has "brep_vkax_store_csg_node" vkaxStoreCsgNodeSpec) :
    ∀ xs m Q X, vkaxPromoteCsgInitSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_csg_init.body xs m Q X := by
  dsimp only [brep_vkax_promote_csg_init, vkaxPromoteCsgInitSpec]
  rintro ⟨outPtr, ⟨⟩⟩ m Q X ⟨sPtr, nPtr, outSolPtr, sCap, nCap, R, hS1, hN4, hMem, hR, hQ⟩
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : ((VkaxSurfSlot sPtr ⋆ VkaxArraySlots 8 nPtr 4) ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  rcases hR mR0 hR0 with ⟨_, _, _, _, _, _, loS, _, loN, _, _⟩
  have hNSp : (VkaxSurfSlot (sPtr + BitVec.ofNat 64 (128 * 0)) ⋆
      VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * 0)) 8 ⋆
      VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * 1)) 8 ⋆
      VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * 2)) 8 ⋆
      VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * 3)) 8 ⋆ Eq mR0) m := by
    have h1 := hMem0
    rw [show VkaxArraySlots 8 nPtr 4 =
      VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * 0)) (4 - 0) by simp,
      vkax_arraySlots_cons_at 8 nPtr (by omega), vkax_arraySlots_cons_at 8 nPtr (by omega),
      vkax_arraySlots_cons_at 8 nPtr (by omega), vkax_arraySlots_cons_at 8 nPtr (by omega)] at h1
    simp only [Nat.sub_self, VkaxArraySlots] at h1
    rw [show sPtr + BitVec.ofNat 64 (128 * 0) = sPtr by simp]; fperm h1
  unfold Func.wp brep_vkax_promote_csg_init_body
  refine vkax_wp_store_canon_plane_at (outPtr := outPtr) (sPtr := sPtr) (idx := 0#64) (sid := 0)
    (by decide) rfl (by fperm hNSp) loS fun m0 hm0 => ?_
  have hCallN : ∀ {mi : Mem 64} {P : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
      {idx op l r : BitVec 64}, idx.toNat < 2 ^ 57 →
      (VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * idx.toNat)) 8 ⋆ P ⋆ Eq mR0) mi →
      (∀ m', (VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * idx.toNat))
        ⟨op.toNat, l.toNat, r.toNat, 0, 0, 0⟩ ⋆ P ⋆ Eq mR0) m' → wp Γ Q X (k (1#64, ())) m') →
      wp Γ Q X
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun np =>
         Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkax_store_csg_node"
           (Arg.var np, Arg.imm idx, Arg.imm op, Arg.imm l, Arg.imm r, ()) k) mi := by
    intro mi P k idx op l r h57 hmi hk
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmi) loN)
    apply wp_call_of_spec; apply hStNode; dsimp only [vals, Arg.val, vkaxStoreCsgNodeSpec]
    exact ⟨P ⋆ Eq mR0, h57, by fperm hmi, fun m' hm' => hk m' (by fperm hm')⟩
  refine hCallN (idx := 0#64) (op := 0#64) (l := 0#64) (r := 0#64) (by decide)
    (by simp only [show (0#64 : BitVec 64).toNat = 0 from rfl]; fperm hm0) fun m1 hm1 => ?_
  refine hCallN (idx := 1#64) (op := 0#64) (l := 0#64) (r := 1#64) (by decide)
    (by simp only [show (1#64 : BitVec 64).toNat = 1 from rfl]; fperm hm1) fun m2 hm2 => ?_
  refine hCallN (idx := 2#64) (op := 1#64) (l := 0#64) (r := 1#64) (by decide)
    (by simp only [show (2#64 : BitVec 64).toNat = 2 from rfl]; fperm hm2) fun m3 hm3 => ?_
  refine hCallN (idx := 3#64) (op := 4#64) (l := 2#64) (r := 0#64) (by decide)
    (by simp only [show (3#64 : BitVec 64).toNat = 3 from rfl]; fperm hm3) fun m4 hm4 => ?_
  have hOut : ((VkaxSurfAt sPtr (vkaxCanonPlaneSurf 0) ⋆
      VkaxArrayAt 64 VkaxCsgNodeAt nPtr vkaxConstCsgNodes) ⋆ Eq mR0) m4 := by
    unfold vkaxConstCsgNodes vkabCsgLeaf vkabCsgUnion vkabCsgComp; rw [vkax_arrayAt_4]
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl,
      show (1#64 : BitVec 64).toNat = 1 from rfl, show (2#64 : BitVec 64).toNat = 2 from rfl,
      show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl] at hm4
    rw [show sPtr + BitVec.ofNat 64 (128 * 0) = sPtr by simp,
        show nPtr + BitVec.ofNat 64 (64 * 0) = nPtr by simp] at hm4
    fperm hm4
  exact hQ m4 (vkax_eq_to_frame hR0 hOut)

/-- 16c. `brep_vkax_promote_csg_leaf5`: write dummy `surfs[sid]` and 5 constant leaf nodes. -/
public theorem vkax_promote_csg_leaf5_wp (Γ : Env)
    (hStNode : Γ.Has "brep_vkax_store_csg_node" vkaxStoreCsgNodeSpec) :
    ∀ xs m Q X, vkaxPromoteCsgLeaf5Spec xs m Q X →
      Func.wp Γ brep_vkax_promote_csg_leaf5.body xs m Q X := by
  dsimp only [brep_vkax_promote_csg_leaf5, vkaxPromoteCsgLeaf5Spec]
  rintro ⟨outPtr, sidBv, baseBv, solidBv, ⟨⟩⟩ m Q X
    ⟨sPtr, nPtr, outSolPtr, sCap, nCap, R, hSid32, hSidCap, hB5Cap, hMem, hR, hQ⟩
  dsimp only at hSid32 hSidCap hB5Cap
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : ((VkaxSurfSlot (sPtr + BitVec.ofNat 64 (128 * sidBv.toNat)) ⋆
      VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * baseBv.toNat)) 5) ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  rcases hR mR0 hR0 with ⟨_, _, _, _, hNC57, _, loS, _, loN, _, _⟩
  let cidx : Nat := if solidBv.toNat = 1 then 2 else 3
  let ndC : VkabCsgNodeModel := ⟨vkabCsgUnion, cidx, cidx, 0, 0, 0⟩
  unfold Func.wp brep_vkax_promote_csg_leaf5_body
  refine vkax_wp_store_canon_plane_at (outPtr := outPtr) (sPtr := sPtr) (idx := sidBv)
    (sid := sidBv.toNat) hSid32 (BitVec.eq_of_toNat_eq (by simp)) (by fperm hMem0) loS
    fun m0 hm0 => ?_
  apply wp_join_group (ts := [i64])
    (P := fun (cBv, ()) mC => m0 = mC ∧ cBv = BitVec.ofNat 64 cidx)
  · rintro _Jc ⟨cBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    floop_inv
      (inv := fun (k, ()) ml => k.toNat ≤ 5 ∧
        (VkaxSurfAt (sPtr + BitVec.ofNat 64 (128 * sidBv.toNat)) (vkaxCanonPlaneSurf sidBv.toNat) ⋆
         VkaxArrayAt 64 VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * baseBv.toNat))
           (List.replicate k.toNat ndC) ⋆
         VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (baseBv.toNat + k.toNat))) (5 - k.toNat) ⋆
         Eq mR0) ml)
      (μ := fun (k, ()) => 5 - k.toNat)
    · fjump
      refine ⟨by decide, ?_⟩
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.replicate_zero, VkaxArrayAt,
        Nat.add_zero, Nat.sub_zero]; fperm hm0
    rename_i ml hIH hkLe hml
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, show (5 : BitVec 64).toNat = 5 from rfl, wp_jnz]
    refine ⟨fun hLt => ?_, fun hGe => ?_⟩
    · dsimp only [Arg.val] at hLt; rw [decide_eq_true_iff] at hLt
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml) loN)
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hBkToNat : (baseBv + k).toNat = baseBv.toNat + k.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hSlot1 : (VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * (baseBv + k).toNat)) 8 ⋆
          (VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (baseBv.toNat + (k.toNat + 1))))
             (5 - (k.toNat + 1)) ⋆
           VkaxSurfAt (sPtr + BitVec.ofNat 64 (128 * sidBv.toNat))
             (vkaxCanonPlaneSurf sidBv.toNat) ⋆
           VkaxArrayAt 64 VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * baseBv.toNat))
             (List.replicate k.toNat ndC) ⋆ Eq mR0)) ml := by
        rw [hBkToNat]
        have hSub : 5 - k.toNat = (5 - (k.toNat + 1)) + 1 := by omega
        rw [hSub] at hml
        rw [show VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (baseBv.toNat + k.toNat)))
            ((5 - (k.toNat + 1)) + 1) =
            VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * (baseBv.toNat + k.toNat))) 8 ⋆
            VkaxArraySlots 8
              (nPtr + BitVec.ofNat 64 (64 * (baseBv.toNat + k.toNat)) + BitVec.ofNat 64 (8 * 8))
              (5 - (k.toNat + 1)) from rfl] at hml
        rw [BitVec.add_assoc, ← BitVec.ofNat_add,
            show 64 * (baseBv.toNat + k.toNat) + 8 * 8 =
              64 * (baseBv.toNat + (k.toNat + 1)) by omega] at hml
        fperm hml
      apply wp_call_of_spec; apply hStNode; dsimp only [vals, Arg.val, vkaxStoreCsgNodeSpec]
      refine ⟨_, by rw [hBkToNat]; omega, hSlot1, fun m1 hm1 => ?_⟩
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hk1 : (k + 1 : BitVec 64).toNat = k.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
      rw [wp_jump]; apply hIH (k + 1, ()) m1 (by rw [hk1]; omega)
      refine ⟨by rw [hk1]; omega, ?_⟩
      have hCidxEq : (BitVec.ofNat 64 cidx).toNat = cidx :=
        vkax_bv64_ofNat_toNat (by dsimp only [cidx]; split <;> omega)
      have hNdEq : (⟨(1 : BitVec 64).toNat, (BitVec.ofNat 64 cidx).toNat,
          (BitVec.ofNat 64 cidx).toNat, 0, 0, 0⟩ : VkabCsgNodeModel) = ndC := by
        dsimp only [ndC, vkabCsgUnion]; rw [hCidxEq]; rfl
      rw [hBkToNat, hNdEq] at hm1
      rw [hk1, List.replicate_succ', vkax_arrayAt_append 64 VkaxCsgNodeAt, List.length_replicate,
          BitVec.add_assoc, ← BitVec.ofNat_add,
          show 64 * baseBv.toNat + 64 * k.toNat = 64 * (baseBv.toNat + k.toNat) by omega]
      fperm hm1
    · dsimp only [Arg.val] at hGe; rw [decide_eq_false_iff_not] at hGe
      have hk5 : k.toNat = 5 := by omega
      rw [hk5] at hml; simp only [Nat.sub_self, VkaxArraySlots] at hml
      exact hQ ml (vkax_eq_to_frame hR0 (by fperm hml))
  · intro _Jc _hJc
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]
    refine ⟨fun h1 => ?_, fun h0 => ?_⟩
    · dsimp only [Arg.val] at h1; rw [decide_eq_true_iff] at h1
      have h1' : solidBv.toNat = 1 := by rw [h1]; rfl
      rw [wp_jump]; apply _hJc; dsimp only [vals, Arg.val, cidx]
      rw [vkax_ite_t h1']; exact ⟨rfl, rfl⟩
    · dsimp only [Arg.val] at h0; rw [decide_eq_false_iff_not] at h0
      have h0' : solidBv.toNat ≠ 1 := fun hc =>
        h0 (BitVec.eq_of_toNat_eq (by simpa using hc))
      rw [wp_jump]; apply _hJc; dsimp only [vals, Arg.val, cidx]
      rw [vkax_ite_f h0']; exact ⟨rfl, rfl⟩

/-! ## 2. Internal Split-Node Helper & Function 16: `brep_vkax_promote_poly_to_csg` -/

private theorem vkax_promote_csg_int_branch {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFrame : Γ.Has "brep_vkax_build_plane_frame" vkaxBuildPlaneFrameSpec)
    (hOrig : Γ.Has "brep_vkax_find_plane_orig" vkaxFindPlaneOrigSpec)
    (hStNode : Γ.Has "brep_vkax_store_csg_node" vkaxStoreCsgNodeSpec)
    {inPtr outPtr bspPtr sPtr nPtr vp : BitVec 64}
    {verts : List VkPolyVertModel} {nn bidx sid base sCap nCap : Nat}
    {nd : Bsp3DNodeModel} {P : Mem 64 → Prop} {mR0 ml2 : Mem 64} {Jr : Cont []}
    (hNnLe : nn ≤ 50) (hBidxLt : bidx < nn) (hSidCap : sid < sCap) (hSid32 : sid < 2 ^ 32)
    (hB4Cap : base + 4 < nCap) (hNC57 : nCap < 2 ^ 57) (hNvLe : verts.length ≤ vkabMaxCount)
    (hVpNull : vp = 0#64 → verts = [])
    (hVpRo : vp ≠ 0#64 → ∀ (i : Nat) (hi : i < verts.length),
      VkaxPolyVertRoAt (vp + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) mR0)
    (hNdRo : VkaxBspNodeRoAt (bspPtr + BitVec.ofNat 64 (64 * bidx)) nd mR0)
    (hNodeWf : nd.solid = 0 ∧ bidx < nd.childNeg ∧ nd.childNeg < nn ∧
      bidx < nd.childPos ∧ nd.childPos < nn ∧ nd.plane.Bounded)
    (lBsp : loadVal mR0 i64 (inPtr + 16#64) = some bspPtr)
    (loS : loadVal mR0 i64 outPtr = some sPtr)
    (loN : loadVal mR0 i64 (outPtr + 16#64) = some nPtr)
    (hml2 : (VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * sid)) (sCap - sid) ⋆
             VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * base)) (nCap - base) ⋆
             P ⋆ Eq mR0) ml2)
    (hFailProm : ∀ (rc : BitVec 64) (mF : Mem 64), rc ≠ 1#64 →
      ¬ VkaxPlanePromotable verts nd.plane →
      (VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * sid)) (sCap - sid) ⋆
       VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * base)) (nCap - base) ⋆
       P ⋆ Eq mR0) mF → Q (rc, ()) mF)
    (hJr : ∀ mS, VkaxPlanePromotable verts nd.plane →
      (let pO := (vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d).getD (0, 0, 0)
       let rneg := 8 + 5 * ((nn - 1) - nd.childNeg)
       let rpos := 8 + 5 * ((nn - 1) - nd.childPos)
       VkaxSurfAt (sPtr + BitVec.ofNat 64 (128 * sid))
         (vkaxBuildPlaneFrame nd.a nd.b nd.c sid pO.1 pO.2.1 pO.2.2) ⋆
       VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (sid + 1))) (sCap - (sid + 1)) ⋆
       VkaxArrayAt 64 VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * base))
         [⟨vkabCsgLeaf, sid, 0, 0, 0, 0⟩, ⟨vkabCsgLeaf, sid, 1, 0, 0, 0⟩,
          ⟨vkabCsgInter, base, rneg, 0, 0, 0⟩, ⟨vkabCsgInter, base + 1, rpos, 0, 0, 0⟩,
          ⟨vkabCsgUnion, base + 2, base + 3, 0, 0, 0⟩] ⋆
       VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (base + 5))) (nCap - (base + 5)) ⋆
       P ⋆ Eq mR0) mS → Jr () mS) :
    let ldB (off : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 16, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var (BitVec.ofNat 64 bidx), Arg.imm 64, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) k
    let callN (iA opA lA rA : Arg Val i64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun np =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkax_store_csg_node"
        (Arg.var np, iA, opA, lA, rA, ()) fun _ => nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inPtr, Arg.imm 16, ()) } fun p0 =>
       Expr.load i64 (Arg.var p0.fst) fun ld0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var (BitVec.ofNat 64 bidx), Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ld0, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i64 (Arg.var p2.fst) fun pa =>
       ldB 8 fun pb => ldB 16 fun pc =>
       Expr.load i64 (Arg.var outPtr) fun ldS =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var (BitVec.ofNat 64 sid), Arg.imm 128, ()) } fun ps1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ldS, Arg.var ps1.fst, ()) } fun ps2 =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkax_build_plane_frame"
         (Arg.var pa, Arg.var pb, Arg.var pc, Arg.var (BitVec.ofNat 64 sid), Arg.var ps2.fst, ())
         fun rf =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var rf.fst, Arg.imm 1, ()) } fun cf =>
       Expr.jnz (Arg.var cf.fst) (Expr.ret (Arg.var rf.fst, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var inPtr, Arg.imm 16, ()) } fun q0 =>
          Expr.load i64 (Arg.var q0.fst) fun lq0 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var (BitVec.ofNat 64 bidx), Arg.imm 64, ()) } fun q1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var lq0, Arg.var q1.fst, ()) } fun q2 =>
          Expr.load i64 (Arg.var outPtr) fun lqS =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var (BitVec.ofNat 64 sid), Arg.imm 128, ()) } fun qs1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var lqS, Arg.var qs1.fst, ()) } fun qs2 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkax_find_plane_orig"
            (Arg.var vp, Arg.var (BitVec.ofNat 64 verts.length), Arg.var q2.fst, Arg.var qs2.fst,
             ()) fun ro =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                      args := (Arg.var ro.fst, Arg.imm 1, ()) } fun co =>
          Expr.jnz (Arg.var co.fst) (Expr.ret (Arg.var ro.fst, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var (BitVec.ofNat 64 nn), Arg.imm 1, ()) } fun sn0 =>
             ldB 48 fun cn =>
             Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var sn0.fst, Arg.var cn, ()) } fun sn1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 5, Arg.var sn1.fst, ()) } fun sn2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.imm 8, Arg.var sn2.fst, ()) } fun rn =>
             Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var (BitVec.ofNat 64 nn), Arg.imm 1, ()) } fun sp0 =>
             ldB 56 fun cp =>
             Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var sp0.fst, Arg.var cp, ()) } fun sp1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 5, Arg.var sp1.fst, ()) } fun sp2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.imm 8, Arg.var sp2.fst, ()) } fun rp =>
             callN (Arg.var (BitVec.ofNat 64 base)) (Arg.imm 0) (Arg.var (BitVec.ofNat 64 sid))
               (Arg.imm 0)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (BitVec.ofNat 64 base), Arg.imm 1, ()) } fun b1 =>
              callN (Arg.var b1.fst) (Arg.imm 0) (Arg.var (BitVec.ofNat 64 sid)) (Arg.imm 1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var (BitVec.ofNat 64 base), Arg.imm 2, ()) } fun b2 =>
               callN (Arg.var b2.fst) (Arg.imm 2) (Arg.var (BitVec.ofNat 64 base)) (Arg.var rn.fst)
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (BitVec.ofNat 64 base), Arg.imm 3, ()) } fun b3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (BitVec.ofNat 64 base), Arg.imm 1, ()) } fun b1b =>
                callN (Arg.var b3.fst) (Arg.imm 2) (Arg.var b1b.fst) (Arg.var rp.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var (BitVec.ofNat 64 base), Arg.imm 4, ()) } fun b4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var (BitVec.ofNat 64 base), Arg.imm 2, ()) } fun b2b =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var (BitVec.ofNat 64 base), Arg.imm 3, ()) } fun b3b =>
                 callN (Arg.var b4.fst) (Arg.imm 1) (Arg.var b2b.fst) (Arg.var b3b.fst)
                   (Expr.jump Jr ())))))))) ml2 := by
  dsimp only
  have hbMul : BitVec.ofNat 64 bidx * 64#64 = BitVec.ofNat 64 (64 * bidx) := by
    rw [vkax_bv64_mul_stride_var _ 64 (by decide), vkax_bv64_ofNat_toNat (by omega)]
  have hSidMul : BitVec.ofNat 64 sid * 128#64 = BitVec.ofNat 64 (128 * sid) := by
    rw [vkax_bv64_mul_stride_var _ 128 (by decide), vkax_bv64_ofNat_toNat (by omega)]
  have ⟨_, _, _, _, _, _, _, _, la0, lb0, lc0, _, _, _, lcn0, lcp0⟩ := hNdRo
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lBsp)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 bidx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * bidx) from hbMul]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) la0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lBsp)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 bidx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * bidx) from hbMul,
      show (bspPtr + BitVec.ofNat 64 (64 * bidx) + 8 : BitVec 64) =
        bspPtr + BitVec.ofNat 64 (64 * bidx) + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lb0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lBsp)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 bidx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * bidx) from hbMul,
      show (bspPtr + BitVec.ofNat 64 (64 * bidx) + 16 : BitVec 64) =
        bspPtr + BitVec.ofNat 64 (64 * bidx) + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lc0)
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) loS)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 sid * 128 : BitVec 64) = BitVec.ofNat 64 (128 * sid) from hSidMul]
  rw [vkax_surfSlots_cons_at sPtr hSidCap] at hml2
  apply wp_call_of_spec; apply hFrame; dsimp only [vals, Arg.val, vkaxBuildPlaneFrameSpec]
  refine ⟨_, by rw [vkax_bv64_ofNat_toNat (by omega)]; exact hSid32, by fperm hml2,
    fun rf mf1 hRfIff hRfOk hRfBad => ?_⟩
  have hBnd := hNodeWf.2.2.2.2.2
  have hABC : (BitVec.ofInt 64 nd.a).toInt = nd.a ∧ (BitVec.ofInt 64 nd.b).toInt = nd.b ∧
      (BitVec.ofInt 64 nd.c).toInt = nd.c := by
    unfold Plane3D.Bounded bsp3dCoordBound at hBnd
    dsimp only [Bsp3DNodeModel.plane] at hBnd
    exact ⟨vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega),
           vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega),
           vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)⟩
  rw [hABC.1, hABC.2.1, hABC.2.2] at hRfIff hRfOk
  rw [vkax_bv64_ofNat_toNat (by omega)] at hRfOk
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun hRfNe => ?_, fun hRfEq => ?_⟩
  · dsimp only [Arg.val] at hRfNe; rw [decide_eq_true_iff] at hRfNe
    have hBad := hRfBad hRfNe
    have hUn := vkax_surfSlots_uncons_at sPtr hSidCap (fperm% hBad)
    exact hFailProm rf mf1 hRfNe (fun hP => hRfNe (hRfIff.mpr
      ⟨hBnd.1, hBnd.2.1, hBnd.2.2.1, hBnd.2.2.2.1, hBnd.2.2.2.2.1, hBnd.2.2.2.2.2.1,
       hBnd.2.2.2.2.2.2.2.2, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩)) (by fperm hUn)
  · dsimp only [Arg.val] at hRfEq; rw [decide_eq_false_iff_not, Classical.not_not] at hRfEq
    have hFrOk := hRfIff.mp hRfEq; have hmf1 := hRfOk hRfEq
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmf1) lBsp)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (BitVec.ofNat 64 bidx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * bidx) from hbMul]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmf1) loS)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (BitVec.ofNat 64 sid * 128 : BitVec 64) = BitVec.ofNat 64 (128 * sid) from hSidMul]
    obtain ⟨mF, mR', huF, hdjF, ⟨hRngF, hCllsF⟩, hR'⟩ := sep_iff.mp hmf1
    let sf := vkaxBuildPlaneFrame nd.a nd.b nd.c sid 0 0 0
    have hmf1' : (VkaxWord64Slots (sPtr + BitVec.ofNat 64 (128 * sid) + 16#64) 3 ⋆
        (cell (t := i32) (sPtr + BitVec.ofNat 64 (128 * sid)) (BitVec.ofNat 32 sf.surfId) ⋆
         cell (t := i32) (sPtr + BitVec.ofNat 64 (128 * sid) + 4#64) (BitVec.ofNat 32 sf.kind) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 8#64) (BitVec.ofNat 64 sf.frameScale) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 40#64) (BitVec.ofInt 64 sf.ux) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 48#64) (BitVec.ofInt 64 sf.uy) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 56#64) (BitVec.ofInt 64 sf.uz) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 64#64) (BitVec.ofInt 64 sf.vx) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 72#64) (BitVec.ofInt 64 sf.vy) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 80#64) (BitVec.ofInt 64 sf.vz) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 88#64) (BitVec.ofInt 64 sf.wx) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 96#64) (BitVec.ofInt 64 sf.wy) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 104#64) (BitVec.ofInt 64 sf.wz) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 112#64) (BitVec.ofInt 64 sf.r1) ⋆
         cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 120#64) (BitVec.ofInt 64 sf.r2) ⋆
         VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (sid + 1))) (sCap - (sid + 1)) ⋆
         VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * base)) (nCap - base) ⋆ P ⋆ Eq mR0))
        mf1 := by
      have h := sep_iff.mpr ⟨mF, mR', huF, hdjF, hCllsF, hR'⟩; fperm h
    apply wp_call_of_spec; apply hOrig; dsimp only [vals, Arg.val, vkaxFindPlaneOrigSpec]
    refine ⟨verts, nd, _, by rw [vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hNvLe; omega)],
      hVpNull, by rw [vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hNvLe; omega)]; exact hNvLe,
      hBnd, hmf1', by intro mQ hmQ; exact
        ⟨vkax_frame_eq_bspNode (fperm% hmQ) hNdRo,
         fun hvp i hi => vkax_frame_eq_polyVert (fperm% hmQ) (hVpRo hvp i hi)⟩,
      fun ro mf2 hRoIff hRoOk hRoBad => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hRoNe => ?_, fun hRoEq => ?_⟩
    · dsimp only [Arg.val] at hRoNe; rw [decide_eq_true_iff] at hRoNe
      have hm2 := hRoBad hRoNe
      have hSlotS : (VkaxSurfSlot (sPtr + BitVec.ofNat 64 (128 * sid)) ⋆
          (VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (sid + 1))) (sCap - (sid + 1)) ⋆
           VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * base)) (nCap - base) ⋆ P ⋆ Eq mR0))
          mf2 := by
        have hP : ((cell (t := i32) (sPtr + BitVec.ofNat 64 (128 * sid))
            (BitVec.ofNat 32 sf.surfId) ⋆
            cell (t := i32) (sPtr + BitVec.ofNat 64 (128 * sid) + 4#64) (BitVec.ofNat 32 sf.kind) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 8#64) (BitVec.ofNat 64 sf.frameScale) ⋆
            VkaxWord64Slots (sPtr + BitVec.ofNat 64 (128 * sid) + 16#64) 3 ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 40#64) (BitVec.ofInt 64 sf.ux) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 48#64) (BitVec.ofInt 64 sf.uy) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 56#64) (BitVec.ofInt 64 sf.uz) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 64#64) (BitVec.ofInt 64 sf.vx) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 72#64) (BitVec.ofInt 64 sf.vy) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 80#64) (BitVec.ofInt 64 sf.vz) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 88#64) (BitVec.ofInt 64 sf.wx) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 96#64) (BitVec.ofInt 64 sf.wy) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 104#64) (BitVec.ofInt 64 sf.wz) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 112#64) (BitVec.ofInt 64 sf.r1) ⋆
            cell64 (sPtr + BitVec.ofNat 64 (128 * sid) + 120#64) (BitVec.ofInt 64 sf.r2)) ⋆
          (VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (sid + 1))) (sCap - (sid + 1)) ⋆
           VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * base)) (nCap - base) ⋆ P ⋆ Eq mR0)) mf2 :=
          by fperm hm2
        obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hP
        exact vkax_surfFrameOnly_to_slot (sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hRngF, h1⟩, h2⟩)
      have hUn := vkax_surfSlots_uncons_at sPtr hSidCap (fperm% hSlotS)
      exact hFailProm ro mf2 hRoNe (fun hP => hRoNe (hRoIff.mpr hP.2.2.2.2)) (by fperm hUn)
    · dsimp only [Arg.val] at hRoEq; rw [decide_eq_false_iff_not, Classical.not_not] at hRoEq
      have hOrigOk := hRoIff.mp hRoEq
      have hPromI : VkaxPlanePromotable verts nd.plane :=
        ⟨hBnd, hFrOk.2.2.2.2.2.2.2.1, hFrOk.2.2.2.2.2.2.2.2.1, hFrOk.2.2.2.2.2.2.2.2.2, hOrigOk⟩
      have hmf2 := hRoOk hRoEq
      let pO := (vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d).getD (0, 0, 0)
      have hSurfDone : (VkaxSurfAt (sPtr + BitVec.ofNat 64 (128 * sid))
          (vkaxBuildPlaneFrame nd.a nd.b nd.c sid pO.1 pO.2.1 pO.2.2) ⋆
          VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (sid + 1))) (sCap - (sid + 1)) ⋆
          VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * base)) (nCap - base) ⋆ P ⋆ Eq mR0)
          mf2 := by
        obtain ⟨mO, mRo, huO, hdjO, ⟨hox64, hoy64, hoz64, hOcl⟩, hRo⟩ := sep_iff.mp hmf2
        have hAll := sep_iff.mpr ⟨mO, mRo, huO, hdjO, hOcl, hRo⟩
        rw [show sPtr + BitVec.ofNat 64 (128 * sid) + 16#64 + 8#64 =
              sPtr + BitVec.ofNat 64 (128 * sid) + 24#64 by simp only [BitVec.add_assoc]; rfl,
            show sPtr + BitVec.ofNat 64 (128 * sid) + 16#64 + 16#64 =
              sPtr + BitVec.ofNat 64 (128 * sid) + 32#64 by simp only [BitVec.add_assoc]; rfl]
          at hAll
        have hEqF := vkax_buildPlaneFrame_with_orig nd.a nd.b nd.c sid pO.1 pO.2.1 pO.2.2
        have hRng2 : VkaxSurfInRange
            (vkaxBuildPlaneFrame nd.a nd.b nd.c sid pO.1 pO.2.1 pO.2.2) := by
          rw [← hEqF]; unfold VkaxSurfInRange at hRngF ⊢
          exact ⟨hRngF.1, hRngF.2.1, hRngF.2.2.1, hox64, hoy64, hoz64, hRngF.2.2.2.2.2.2⟩
        have hDone := vkax_surfAt_of_stores hRng2 (by rw [← hEqF]; fperm hAll)
        fperm hDone
      let rneg := 8 + 5 * ((nn - 1) - nd.childNeg); let rpos := 8 + 5 * ((nn - 1) - nd.childPos)
      apply vkax_wp_sub64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq (fperm% hSurfDone) lBsp)
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (BitVec.ofNat 64 bidx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * bidx) from hbMul,
          show (bspPtr + BitVec.ofNat 64 (64 * bidx) + 48 : BitVec 64) =
            bspPtr + BitVec.ofNat 64 (64 * bidx) + 48#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq (fperm% hSurfDone) lcn0)
      apply vkax_wp_sub64; apply vkax_wp_mul64; apply vkax_wp_add64
      apply vkax_wp_sub64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq (fperm% hSurfDone) lBsp)
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (BitVec.ofNat 64 bidx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * bidx) from hbMul,
          show (bspPtr + BitVec.ofNat 64 (64 * bidx) + 56 : BitVec 64) =
            bspPtr + BitVec.ofNat 64 (64 * bidx) + 56#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq (fperm% hSurfDone) lcp0)
      apply vkax_wp_sub64; apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
      have hRnEq : (8 : BitVec 64) + (5 : BitVec 64) *
          (BitVec.ofNat 64 nn - (1 : BitVec 64) - BitVec.ofNat 64 nd.childNeg) =
          BitVec.ofNat 64 rneg := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_sub,
            show (8 : BitVec 64).toNat = 8 from rfl, show (5 : BitVec 64).toNat = 5 from rfl,
            show (1 : BitVec 64).toNat = 1 from rfl,
            vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega),
            vkax_bv64_ofNat_toNat (by omega)]; omega
      have hRpEq : (8 : BitVec 64) + (5 : BitVec 64) *
          (BitVec.ofNat 64 nn - (1 : BitVec 64) - BitVec.ofNat 64 nd.childPos) =
          BitVec.ofNat 64 rpos := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_sub,
            show (8 : BitVec 64).toNat = 8 from rfl, show (5 : BitVec 64).toNat = 5 from rfl,
            show (1 : BitVec 64).toNat = 1 from rfl,
            vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega),
            vkax_bv64_ofNat_toNat (by omega)]; omega
      rw [hRnEq, hRpEq]
      rw [vkax_arraySlots_cons_at 8 nPtr (by omega), vkax_arraySlots_cons_at 8 nPtr (by omega),
          vkax_arraySlots_cons_at 8 nPtr (by omega), vkax_arraySlots_cons_at 8 nPtr (by omega),
          vkax_arraySlots_cons_at 8 nPtr (by omega)] at hSurfDone
      have hStN : ∀ {mi : Mem 64} {Q0 : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
          {iA opA lA rA : Arg Val i64}, iA.val.toNat < 2 ^ 57 →
          (VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * iA.val.toNat)) 8 ⋆ Q0 ⋆ Eq mR0) mi →
          (∀ m', (VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * iA.val.toNat))
            ⟨opA.val.toNat, lA.val.toNat, rA.val.toNat, 0, 0, 0⟩ ⋆ Q0 ⋆ Eq mR0) m' →
            wp Γ Q X (k (1#64, ())) m') →
          wp Γ Q X
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
             Expr.load i64 (Arg.var p.fst) fun np =>
             Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
               "brep_vkax_store_csg_node" (Arg.var np, iA, opA, lA, rA, ()) k) mi := by
        intro mi Q0 k iA opA lA rA h57 hmi hk
        apply vkax_wp_add64; dsimp only [Arg.val]
        rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
        apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmi) loN)
        apply wp_call_of_spec; apply hStNode; dsimp only [vals, Arg.val, vkaxStoreCsgNodeSpec]
        exact ⟨Q0 ⋆ Eq mR0, h57, by fperm hmi, fun m' hm' => hk m' (by fperm hm')⟩
      have hBAdd : ∀ j : Nat, j ≤ 4 →
          BitVec.ofNat 64 base + BitVec.ofNat 64 j = BitVec.ofNat 64 (base + j) := fun j hj => by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega),
            vkax_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      refine hStN (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; omega)
        (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; fperm hSurfDone)
        fun mn1 hmn1 => ?_
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (BitVec.ofNat 64 base + 1 : BitVec 64) = BitVec.ofNat 64 (base + 1) from
            hBAdd 1 (by omega)]
      refine hStN (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; omega)
        (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; fperm hmn1)
        fun mn2 hmn2 => ?_
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (BitVec.ofNat 64 base + 2 : BitVec 64) = BitVec.ofNat 64 (base + 2) from
            hBAdd 2 (by omega)]
      refine hStN (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; omega)
        (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; fperm hmn2)
        fun mn3 hmn3 => ?_
      apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (BitVec.ofNat 64 base + 3 : BitVec 64) = BitVec.ofNat 64 (base + 3) from
            hBAdd 3 (by omega),
          show (BitVec.ofNat 64 base + 1 : BitVec 64) = BitVec.ofNat 64 (base + 1) from
            hBAdd 1 (by omega)]
      refine hStN (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; omega)
        (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; fperm hmn3)
        fun mn4 hmn4 => ?_
      apply vkax_wp_add64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (BitVec.ofNat 64 base + 4 : BitVec 64) = BitVec.ofNat 64 (base + 4) from
            hBAdd 4 (by omega),
          show (BitVec.ofNat 64 base + 2 : BitVec 64) = BitVec.ofNat 64 (base + 2) from
            hBAdd 2 (by omega),
          show (BitVec.ofNat 64 base + 3 : BitVec 64) = BitVec.ofNat 64 (base + 3) from
            hBAdd 3 (by omega)]
      refine hStN (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; omega)
        (by dsimp only [Arg.val]; rw [vkax_bv64_ofNat_toNat (by omega)]; fperm hmn4)
        fun mn5 hmn5 => ?_
      dsimp only [Arg.val] at hmn5
      simp only [vkax_bv64_ofNat_toNat (by omega : sid < 2 ^ 64),
        vkax_bv64_ofNat_toNat (by omega : base < 2 ^ 64),
        vkax_bv64_ofNat_toNat (by omega : base + 1 < 2 ^ 64),
        vkax_bv64_ofNat_toNat (by omega : base + 2 < 2 ^ 64),
        vkax_bv64_ofNat_toNat (by omega : base + 3 < 2 ^ 64),
        vkax_bv64_ofNat_toNat (by omega : base + 4 < 2 ^ 64),
        vkax_bv64_ofNat_toNat (by omega : rneg < 2 ^ 64),
        vkax_bv64_ofNat_toNat (by omega : rpos < 2 ^ 64),
        show (0 : BitVec 64).toNat = 0 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
        show (2 : BitVec 64).toNat = 2 from rfl] at hmn5
      have h5Arr : (VkaxSurfAt (sPtr + BitVec.ofNat 64 (128 * sid))
          (vkaxBuildPlaneFrame nd.a nd.b nd.c sid pO.1 pO.2.1 pO.2.2) ⋆
          VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (sid + 1))) (sCap - (sid + 1)) ⋆
          VkaxArrayAt 64 VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * base))
            [⟨vkabCsgLeaf, sid, 0, 0, 0, 0⟩, ⟨vkabCsgLeaf, sid, 1, 0, 0, 0⟩,
             ⟨vkabCsgInter, base, rneg, 0, 0, 0⟩, ⟨vkabCsgInter, base + 1, rpos, 0, 0, 0⟩,
             ⟨vkabCsgUnion, base + 2, base + 3, 0, 0, 0⟩] ⋆
          VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (base + 5))) (nCap - (base + 5)) ⋆
          P ⋆ Eq mR0) mn5 := by
        unfold vkabCsgLeaf vkabCsgInter vkabCsgUnion; rw [vkax_arrayAt_5]
        simp only [BitVec.add_assoc]
        rw [show BitVec.ofNat 64 (64 * base) + BitVec.ofNat 64 64 =
              BitVec.ofNat 64 (64 * (base + 1)) by
              rw [← BitVec.ofNat_add]; exact congrArg _ (by omega),
            show BitVec.ofNat 64 (64 * base) + BitVec.ofNat 64 (2 * 64) =
              BitVec.ofNat 64 (64 * (base + 2)) by
              rw [← BitVec.ofNat_add]; exact congrArg _ (by omega),
            show BitVec.ofNat 64 (64 * base) + BitVec.ofNat 64 (3 * 64) =
              BitVec.ofNat 64 (64 * (base + 3)) by
              rw [← BitVec.ofNat_add]; exact congrArg _ (by omega),
            show BitVec.ofNat 64 (64 * base) + BitVec.ofNat 64 (4 * 64) =
              BitVec.ofNat 64 (64 * (base + 4)) by
              rw [← BitVec.ofNat_add]; exact congrArg _ (by omega)]
        fperm hmn5
      rw [wp_jump]; exact hJr mn5 hPromI h5Arr

/-- **[EXPORT 5]** `brep_vkax_promote_poly_to_csg` total-correctness FrameCalc V2.10 WP proof. -/
public theorem vkax_promote_poly_to_csg_wp (Γ : Env)
    (hChkBsp : Γ.Has "brep_vkax_promote_csg_check_bsp" vkaxPromoteCsgCheckBspSpec)
    (hInit : Γ.Has "brep_vkax_promote_csg_init" vkaxPromoteCsgInitSpec)
    (hLeaf5 : Γ.Has "brep_vkax_promote_csg_leaf5" vkaxPromoteCsgLeaf5Spec)
    (hFrame : Γ.Has "brep_vkax_build_plane_frame" vkaxBuildPlaneFrameSpec)
    (hOrig : Γ.Has "brep_vkax_find_plane_orig" vkaxFindPlaneOrigSpec)
    (hStNode : Γ.Has "brep_vkax_store_csg_node" vkaxStoreCsgNodeSpec) :
    ∀ xs m Q X, vkaxPromotePolyToCsgSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_poly_to_csg.body xs m Q X := by
  dsimp only [brep_vkax_promote_poly_to_csg]
  intro ⟨inPtr, outPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_vkax_promote_poly_to_csg_body
  dsimp only [vkaxPromotePolyToCsgSpec] at hPre
  rcases hPre with ⟨hNull, hQ3⟩ | ⟨verts, bspNodes, gridDen, sPtr, nPtr, outSolPtr, sCap, nCap, R,
      hInNe, hOutNe, hMem, hR, hPost⟩
  · have hHold : VkaxHoldPost (Q (3#64, ()) m) := ⟨hQ3⟩
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first | exact hHold.val | (rcases hNull with rfl | rfl <;> contradiction)
  · have hHold : VkaxHoldPost (∀ rc m',
        (rc = 1#64 ↔ VkaxPromoteCsgOk verts bspNodes gridDen sCap nCap) →
        (rc = 1#64 → (VkaxCsgOutWritten sPtr nPtr outSolPtr
          (vkaxPromotePolyToCsg verts bspNodes) sCap nCap ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ R) m') →
        Q (rc, ()) m') := ⟨hPost⟩
    obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
    have hMem0 : (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
    rcases (hR mR0 hR0).1 with ⟨shHdrPtr, shBufsPtr, vPtr0, bspPtr, hBspNe, hNn56, hGd64, hNv56,
      lShH, lShB, lBsp, lNn, lGd, hShNull, hShNonNull, hBspArr⟩
    rcases (hR mR0 hR0).2 with
      ⟨hSNe, hNNe, hOSNe, hSC56, hNC56, hSIdxNe, loS, loSC, loN, loNC, loOS⟩
    have hFail : ∀ (rc : BitVec 64), rc ≠ 1#64 →
        ¬ VkaxPromoteCsgOk verts bspNodes gridDen sCap nCap → Q (rc, ()) m :=
      fun rc hNe hNot => hHold.val rc m ⟨fun h => absurd h hNe, fun h => absurd h hNot⟩
        (fun h => absurd h hNe) (fun _ => hMem)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hInNe,
      fun _ => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hOutNe, fun _ => ?_⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBsp)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hBspNe, fun _ => ?_⟩
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 loS)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hSNe,
      fun _ => ?_⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 loN)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hNNe,
      fun _ => ?_⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 loOS)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hOSNe, fun _ => ?_⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 24 : BitVec 64) = inPtr + 24#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lNn)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hNn0 => ?_, fun hNnPos => ?_⟩
    · dsimp only [Arg.val] at hNn0; rw [decide_eq_true_iff] at hNn0
      have hNn0' : bspNodes.length = 0 := by
        have := congrArg BitVec.toNat hNn0
        rw [vkax_bv64_ofNat_toNat (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
        exact this
      exact hFail 3#64 (by decide) fun h => by have := h.1.1; omega
    · dsimp only [Arg.val] at hNnPos; rw [decide_eq_false_iff_not] at hNnPos
      have hNnPos' : bspNodes.length ≠ 0 := fun h => hNnPos (by rw [h]; rfl)
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
          show (50 : BitVec 64).toNat = 50 from rfl, wp_jnz]
      refine ⟨fun hNnGt => ?_, fun hNnLe => ?_⟩
      · dsimp only [Arg.val] at hNnGt; rw [decide_eq_true_iff] at hNnGt
        exact hFail 3#64 (by decide) fun h => by
          have := h.2.1; unfold vkaxMaxBspNodes at this; omega
      · dsimp only [Arg.val] at hNnLe; rw [decide_eq_false_iff_not] at hNnLe
        apply vkax_wp_add64; dsimp only [Arg.val]
        rw [show (inPtr + 32 : BitVec 64) = inPtr + 32#64 from rfl]
        apply vkax_wp_load64 (vkax_load_from_eq hMem0 lGd)
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hGd0 => ?_, fun hGdPos => ?_⟩
        · dsimp only [Arg.val] at hGd0; rw [decide_eq_true_iff] at hGd0
          have hGd0' : gridDen = 0 := by
            have := congrArg BitVec.toNat hGd0
            rw [vkax_bv64_ofNat_toNat hGd64, show (0 : BitVec 64).toNat = 0 from rfl] at this
            exact this
          exact hFail 3#64 (by decide) fun h => by have := h.2.2.1; omega
        · dsimp only [Arg.val] at hGdPos; rw [decide_eq_false_iff_not] at hGdPos
          have hGdPos' : gridDen ≠ 0 := fun h => hGdPos (by rw [h]; rfl)
          apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (inPtr + 32 : BitVec 64) = inPtr + 32#64 from rfl]
          apply vkax_wp_load64 (vkax_load_from_eq hMem0 lGd)
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hGd64,
              show (1000000 : BitVec 64).toNat = 1000000 from rfl, wp_jnz]
          refine ⟨fun hGdGt => ?_, fun hGdLe => ?_⟩
          · dsimp only [Arg.val] at hGdGt; rw [decide_eq_true_iff] at hGdGt
            exact hFail 3#64 (by decide) fun h => by
              have := h.2.2.2.1; unfold vkabMaxScaleMul at this; omega
          · dsimp only [Arg.val] at hGdLe; rw [decide_eq_false_iff_not] at hGdLe
            apply wp_join_group (ts := [i64, i64])
              (P := fun (vp, nv, ()) mV => m = mV ∧ nv = BitVec.ofNat 64 verts.length ∧
                verts.length ≤ vkabMaxCount ∧ (vp = 0#64 → verts = []) ∧
                (vp ≠ 0#64 → ∀ (i : Nat) (hi : i < verts.length),
                  VkaxPolyVertRoAt (vp + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) mR0))
            · rintro _Jv ⟨vp, nv, ⟨⟩⟩ _ ⟨rfl, rfl, hNvLe, hVpNull, hVpRo⟩
              apply vkax_wp_add64; apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
              have hNsEq : (1 : BitVec 64) + BitVec.ofNat 64 bspNodes.length =
                  BitVec.ofNat 64 (1 + bspNodes.length) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega),
                    Nat.mod_eq_of_lt (by omega)]
              have hNn5Eq : (4 : BitVec 64) + (5 : BitVec 64) * BitVec.ofNat 64 bspNodes.length =
                  BitVec.ofNat 64 (4 + 5 * bspNodes.length) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
                    show (5 : BitVec 64).toNat = 5 from rfl, vkax_bv64_ofNat_toNat (by omega),
                    vkax_bv64_ofNat_toNat (by omega),
                    Nat.mod_eq_of_lt (a := 5 * bspNodes.length) (by omega),
                    Nat.mod_eq_of_lt (by omega)]
              rw [hNsEq, hNn5Eq]
              apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (outPtr + 8 : BitVec 64) = outPtr + 8#64 from rfl]
              apply vkax_wp_load64 (vkax_load_from_eq hMem0 loSC)
              apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
                  vkax_bv64_ofNat_toNat (by omega), wp_jnz]
              refine ⟨fun hScBad => ?_, fun hScOk => ?_⟩
              · dsimp only [Arg.val] at hScBad; rw [decide_eq_true_iff] at hScBad
                exact hFail 5#64 (by decide) fun h => by have := h.2.2.2.2.2.1; omega
              · dsimp only [Arg.val] at hScOk; rw [decide_eq_false_iff_not] at hScOk
                apply vkax_wp_add64; dsimp only [Arg.val]
                rw [show (outPtr + 24 : BitVec 64) = outPtr + 24#64 from rfl]
                apply vkax_wp_load64 (vkax_load_from_eq hMem0 loNC)
                apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
                    vkax_bv64_ofNat_toNat (by omega), wp_jnz]
                refine ⟨fun hNcBad => ?_, fun hNcOk => ?_⟩
                · dsimp only [Arg.val] at hNcBad; rw [decide_eq_true_iff] at hNcBad
                  exact hFail 5#64 (by decide) fun h => by have := h.2.2.2.2.2.2.1; omega
                · dsimp only [Arg.val] at hNcOk; rw [decide_eq_false_iff_not] at hNcOk
                  have hInRoM : VkaxPromoteCsgInRoAt inPtr verts bspNodes gridDen m :=
                    vkax_frame_eq_promoteCsgIn hMem0 (hR mR0 hR0).1
                  apply wp_call_of_spec; apply hChkBsp
                  dsimp only [vals, Arg.val, vkaxPromoteCsgCheckBspSpec]
                  refine ⟨verts, bspNodes, gridDen, by omega,
                    by unfold vkaxMaxBspNodes; omega, hInRoM, fun brc hBrcIff => ?_⟩
                  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
                  refine ⟨fun hBNe => ?_, fun hBEq => ?_⟩
                  · dsimp only [Arg.val] at hBNe; rw [decide_eq_true_iff] at hBNe
                    exact hFail brc hBNe fun h => hBNe (hBrcIff.mpr h.1)
                  · dsimp only [Arg.val] at hBEq
                    rw [decide_eq_false_iff_not, Classical.not_not] at hBEq
                    have hWf := hBrcIff.mp hBEq
                    have hPreInit : ((VkaxSurfSlot sPtr ⋆ VkaxArraySlots 8 nPtr 4) ⋆
                        (VkaxSurfSlots (sPtr + BitVec.ofNat 64 128) (sCap - 1) ⋆
                         VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 256) (nCap - 4) ⋆
                         VkaxWord64Slots outSolPtr 4 ⋆ Eq mR0)) m := by
                      have h1 := hMem0; unfold VkaxCsgOutSlots at h1
                      rw [show VkaxSurfSlots sPtr sCap =
                            VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * 0)) (sCap - 0) by simp,
                          vkax_surfSlots_cons_at sPtr (by omega)] at h1
                      have hNSp := vkax_arraySlots_split_loc (a := 4) (b := nCap - 4) (w := 8)
                        (p := nPtr) (by rw [show 4 + (nCap - 4) = nCap by omega]; fperm h1)
                      simp only [show sPtr + BitVec.ofNat 64 (128 * 0) = sPtr by simp] at hNSp
                      fperm hNSp
                    apply wp_call_of_spec; apply hInit
                    dsimp only [vals, Arg.val, vkaxPromoteCsgInitSpec]
                    refine ⟨sPtr, nPtr, outSolPtr, sCap, nCap, _, by omega, by omega, hPreInit,
                      by intro mF hmF; exact vkax_frame_eq_csgOutHdr (fperm% hmF) (hR mR0 hR0).2,
                      fun mp4 hmp4 => ?_⟩
                    let fSurf := fun r =>
                      vkaxPromoteBspStepSurf verts r
                        (bspNodes.getD (bspNodes.length - 1 - r) default)
                    let fNodes := fun r =>
                      vkaxPromoteBspStepNodes bspNodes.length r
                        (bspNodes.getD (bspNodes.length - 1 - r) default)
                    floop_inv
                      (inv := fun (r, ()) ml =>
                        r.toNat ≤ bspNodes.length ∧
                        (∀ (j : Nat) (hj : j < bspNodes.length), bspNodes.length - r.toNat ≤ j →
                          (bspNodes[j]'hj).isLeaf = 0 →
                            VkaxPlanePromotable verts (bspNodes[j]'hj).plane) ∧
                        (VkaxArrayAt 128 VkaxSurfAt sPtr
                           (vkaxCanonPlaneSurf 0 :: (List.range r.toNat).map fSurf) ⋆
                         VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (1 + r.toNat)))
                           (sCap - (1 + r.toNat)) ⋆
                         VkaxArrayAt 64 VkaxCsgNodeAt nPtr
                           (vkaxConstCsgNodes ++ (List.range r.toNat).flatMap fNodes) ⋆
                         VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (4 + 5 * r.toNat)))
                           (nCap - (4 + 5 * r.toNat)) ⋆
                         VkaxWord64Slots outSolPtr 4 ⋆ Eq mR0) ml)
                      (μ := fun (r, ()) => bspNodes.length - r.toNat)
                    · fjump
                      have h0n : (0 : BitVec 64).toNat = 0 := rfl
                      refine ⟨by rw [h0n]; exact Nat.zero_le _,
                        fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
                      rw [h0n]; simp only [List.range_zero, List.map_nil, List.flatMap_nil,
                        List.append_nil, vkax_arrayAt_1]; fperm hmp4
                    rename_i ml2 hIH2 hrLe hPromPrev hml2
                    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega), wp_jnz]
                    refine ⟨fun hLt2 => ?_, fun hGe2 => ?_⟩
                    · dsimp only [Arg.val] at hLt2; rw [decide_eq_true_iff] at hLt2
                      let bidx := (bspNodes.length - 1) - r.toNat
                      have hbLt : bidx < bspNodes.length := by omega
                      have hGetD : bspNodes.getD bidx default = bspNodes[bidx]'hbLt := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbLt]; rfl
                      let nd := bspNodes[bidx]'hbLt
                      let sid := 1 + r.toNat; let base := 4 + 5 * r.toNat
                      have hbidxBv : BitVec.ofNat 64 bspNodes.length - (1 : BitVec 64) - r =
                          BitVec.ofNat 64 bidx := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_sub, BitVec.toNat_sub, vkax_bv64_ofNat_toNat (by omega),
                            show (1 : BitVec 64).toNat = 1 from rfl,
                            vkax_bv64_ofNat_toNat (by omega)]; omega
                      have hsidBv : (1 : BitVec 64) + r = BitVec.ofNat 64 sid := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            vkax_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
                      have hbaseBv : (4 : BitVec 64) + (5 : BitVec 64) * r =
                          BitVec.ofNat 64 base := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_add, BitVec.toNat_mul,
                            show (4 : BitVec 64).toNat = 4 from rfl,
                            show (5 : BitVec 64).toNat = 5 from rfl,
                            vkax_bv64_ofNat_toNat (by omega),
                            Nat.mod_eq_of_lt (a := 5 * r.toNat) (by omega),
                            Nat.mod_eq_of_lt (by omega)]
                      have hbMul : BitVec.ofNat 64 bidx * 64#64 = BitVec.ofNat 64 (64 * bidx) := by
                        rw [vkax_bv64_mul_stride_var _ 64 (by decide),
                            vkax_bv64_ofNat_toNat (by omega)]
                      rcases hBspArr bidx hbLt with ⟨_, _, _, _, hil64, hso64, _, _,
                        _, _, _, _, lil0, lso0, _, _⟩
                      have hSidCap : sid < sCap := by omega
                      have hB4Cap : base + 4 < nCap := by omega
                      apply vkax_wp_sub64; apply vkax_wp_sub64; apply vkax_wp_add64
                      apply vkax_wp_mul64; apply vkax_wp_add64
                      dsimp only [Arg.val]; rw [hbidxBv, hsidBv, hbaseBv]
                      apply wp_join_group (ts := [])
                        (P := fun () mStep =>
                          (nd.isLeaf = 0 → VkaxPlanePromotable verts nd.plane) ∧
                          (VkaxArrayAt 128 VkaxSurfAt sPtr
                             (vkaxCanonPlaneSurf 0 :: (List.range r.toNat).map fSurf) ⋆
                           VkaxSurfAt (sPtr + BitVec.ofNat 64 (128 * sid)) (fSurf r.toNat) ⋆
                           VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (sid + 1)))
                             (sCap - (sid + 1)) ⋆
                           VkaxArrayAt 64 VkaxCsgNodeAt nPtr
                             (vkaxConstCsgNodes ++ (List.range r.toNat).flatMap fNodes) ⋆
                           VkaxArrayAt 64 VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * base))
                             (fNodes r.toNat) ⋆
                           VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (base + 5)))
                             (nCap - (base + 5)) ⋆
                           VkaxWord64Slots outSolPtr 4 ⋆ Eq mR0) mStep)
                      · rintro _Jr ⟨⟩ mS ⟨hPromI, hmS⟩
                        apply vkax_wp_add64; dsimp only [Arg.val]
                        have hr1 : (r + 1 : BitVec 64).toNat = r.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                        rw [wp_jump]; apply hIH2 (r + 1, ()) mS (by rw [hr1]; omega)
                        refine ⟨by rw [hr1]; omega, fun j hj hjl hInt => ?_, ?_⟩
                        · rw [hr1] at hjl; by_cases hje : bspNodes.length - r.toNat ≤ j
                          · exact hPromPrev j hj hje hInt
                          · have hjEq : j = bidx := by omega
                            simp only [hjEq] at hInt ⊢; exact hPromI hInt
                        · rw [hr1, vkax_range_step_map, vkax_range_step_flatMap, ← List.cons_append,
                              vkax_arrayAt_append 128 VkaxSurfAt sPtr,
                              ← List.append_assoc, vkax_arrayAt_append_list 64 VkaxCsgNodeAt nPtr]
                          simp only [List.length_cons, List.length_map, List.length_range,
                            List.length_append, vkaxConstCsgNodes, List.length_nil]
                          have hS1 : 1 + (r.toNat + 1) = sid + 1 := by omega
                          have hN1 : 4 + 5 * (r.toNat + 1) = base + 5 := by omega
                          have hS0 : r.toNat + 1 = sid := by omega
                          rw [hS1, hN1, hS0, vkax_promoteBsp_flatMap_len]; fperm hmS
                      · intro _Jr _hJr
                        apply vkax_wp_add64; dsimp only [Arg.val]
                        rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
                        apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lBsp)
                        apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
                        dsimp only [Arg.val]
                        rw [show (BitVec.ofNat 64 bidx * 64 : BitVec 64) =
                              BitVec.ofNat 64 (64 * bidx) from hbMul,
                            show (bspPtr + BitVec.ofNat 64 (64 * bidx) + 32 : BitVec 64) =
                              bspPtr + BitVec.ofNat 64 (64 * bidx) + 32#64 from rfl]
                        apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lil0)
                        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                        rw [vkax_bv64_eq_1_iff hil64, wp_jnz]
                        refine ⟨fun hLeaf => ?_, fun hInt => ?_⟩
                        · dsimp only [Arg.val] at hLeaf; rw [decide_eq_true_iff] at hLeaf
                          apply vkax_wp_add64; dsimp only [Arg.val]
                          rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
                          apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lBsp)
                          apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
                          dsimp only [Arg.val]
                          rw [show (BitVec.ofNat 64 bidx * 64 : BitVec 64) =
                                BitVec.ofNat 64 (64 * bidx) from hbMul,
                              show (bspPtr + BitVec.ofNat 64 (64 * bidx) + 40 : BitVec 64) =
                                bspPtr + BitVec.ofNat 64 (64 * bidx) + 40#64 from rfl]
                          apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lso0)
                          have hSpL : ((VkaxSurfSlot (sPtr + BitVec.ofNat 64 (128 * sid)) ⋆
                              VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * base)) 5) ⋆
                              (VkaxArrayAt 128 VkaxSurfAt sPtr
                                 (vkaxCanonPlaneSurf 0 :: (List.range r.toNat).map fSurf) ⋆
                               VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (sid + 1)))
                                 (sCap - (sid + 1)) ⋆
                               VkaxArrayAt 64 VkaxCsgNodeAt nPtr
                                 (vkaxConstCsgNodes ++ (List.range r.toNat).flatMap fNodes) ⋆
                               VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (base + 5)))
                                 (nCap - (base + 5)) ⋆
                               VkaxWord64Slots outSolPtr 4 ⋆ Eq mR0)) ml2 := by
                            have h1 := hml2
                            rw [vkax_surfSlots_cons_at sPtr hSidCap] at h1
                            have h2 := vkax_arraySlots_split_loc (a := 5) (b := nCap - (base + 5))
                              (w := 8) (p := nPtr + BitVec.ofNat 64 (64 * base))
                              (by rw [show 5 + (nCap - (base + 5)) = nCap - base by omega]
                                  fperm h1)
                            rw [BitVec.add_assoc, ← BitVec.ofNat_add,
                                show 64 * base + 8 * 8 * 5 = 64 * (base + 5) by omega] at h2
                            fperm h2
                          apply wp_call_of_spec; apply hLeaf5
                          dsimp only [vals, Arg.val, vkaxPromoteCsgLeaf5Spec]
                          refine ⟨sPtr, nPtr, outSolPtr, sCap, nCap, _,
                            by rw [vkax_bv64_ofNat_toNat (by omega)]; omega,
                            by rw [vkax_bv64_ofNat_toNat (by omega)]; exact hSidCap,
                            by rw [vkax_bv64_ofNat_toNat (by omega)]; omega,
                            by rw [vkax_bv64_ofNat_toNat (by omega),
                                   vkax_bv64_ofNat_toNat (by omega)]; exact hSpL,
                            by intro mF hmF; exact
                              vkax_frame_eq_csgOutHdr (fperm% hmF) (hR mR0 hR0).2,
                            fun mk hmk => ?_⟩
                          rw [vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega),
                              vkax_bv64_ofNat_toNat hso64] at hmk
                          have hfS : fSurf r.toNat = vkaxCanonPlaneSurf sid := by
                            dsimp only [fSurf, vkaxPromoteBspStepSurf]; rw [hGetD, vkax_ite_t hLeaf]
                          have hfN : fNodes r.toNat = List.replicate 5
                              ⟨vkabCsgUnion, if nd.solid = 1 then 2 else 3,
                               if nd.solid = 1 then 2 else 3, 0, 0, 0⟩ := by
                            dsimp only [fNodes, vkaxPromoteBspStepNodes]
                            rw [hGetD, vkax_ite_t hLeaf]
                          rw [← hfS, ← hfN] at hmk
                          rw [wp_jump]; exact _hJr () mk ⟨fun h => absurd (hLeaf.symm.trans h)
                            (by decide), by fperm hmk⟩
                        · dsimp only [Arg.val] at hInt; rw [decide_eq_false_iff_not] at hInt
                          have hIl0 : nd.isLeaf = 0 := by
                            rcases hWf.2.2 bidx hbLt with hL | hI
                            · exact absurd hL.1 hInt
                            · exact hI.1
                          have hNodeWf : nd.solid = 0 ∧ bidx < nd.childNeg ∧
                              nd.childNeg < bspNodes.length ∧ bidx < nd.childPos ∧
                              nd.childPos < bspNodes.length ∧ nd.plane.Bounded := by
                            rcases hWf.2.2 bidx hbLt with hL | hI
                            · exact absurd hL.1 (by omega)
                            · exact hI.2
                          refine vkax_promote_csg_int_branch hFrame hOrig hStNode (by omega) hbLt
                            hSidCap (by omega) hB4Cap hNC56 hNvLe hVpNull hVpRo
                            (hBspArr bidx hbLt) hNodeWf lBsp loS loN (by fperm hml2)
                            (fun rc mF hNe hNotP hmF => by
                              have hRest := vkax_promote_csg_restore (sCap := sCap) (nCap := nCap)
                                (ks := sid) (kn := base)
                                (ss := vkaxCanonPlaneSurf 0 :: (List.range r.toNat).map fSurf)
                                (ns := vkaxConstCsgNodes ++ (List.range r.toNat).flatMap fNodes)
                                (by simp only [List.length_cons, List.length_map, List.length_range]
                                    dsimp only [sid]; omega) (by omega)
                                (by simp only [List.length_append, vkaxConstCsgNodes,
                                      List.length_cons, List.length_nil]
                                    dsimp only [fNodes, base]; rw [vkax_promoteBsp_flatMap_len])
                                (by omega) (by fperm hmF)
                              exact hHold.val rc mF
                                ⟨fun h => absurd h hNe,
                                 fun h => False.elim (hNotP (h.2.2.2.2.2.2.2 bidx hbLt hIl0))⟩
                                (fun h => absurd h hNe) (fun _ => vkax_eq_to_frame hR0 hRest))
                            fun mS hPromI hmS => ?_
                          have hfS : fSurf r.toNat =
                              let pO :=
                                (vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d).getD (0, 0, 0)
                              vkaxBuildPlaneFrame nd.a nd.b nd.c sid pO.1 pO.2.1 pO.2.2 := by
                            dsimp only [fSurf, vkaxPromoteBspStepSurf]; rw [hGetD, vkax_ite_f hInt]
                          have hfN : fNodes r.toNat =
                              let rneg := 8 + 5 * ((bspNodes.length - 1) - nd.childNeg)
                              let rpos := 8 + 5 * ((bspNodes.length - 1) - nd.childPos)
                              [⟨vkabCsgLeaf, sid, 0, 0, 0, 0⟩, ⟨vkabCsgLeaf, sid, 1, 0, 0, 0⟩,
                               ⟨vkabCsgInter, base, rneg, 0, 0, 0⟩,
                               ⟨vkabCsgInter, base + 1, rpos, 0, 0, 0⟩,
                               ⟨vkabCsgUnion, base + 2, base + 3, 0, 0, 0⟩] := by
                            dsimp only [fNodes, vkaxPromoteBspStepNodes]
                            rw [hGetD, vkax_ite_f hInt]
                          dsimp only at hmS hfS hfN; rw [← hfS, ← hfN] at hmS
                          exact _hJr () mS ⟨fun _ => hPromI, by fperm hmS⟩
                    · dsimp only [Arg.val] at hGe2; rw [decide_eq_false_iff_not] at hGe2
                      have hrEq : r.toNat = bspNodes.length := by omega
                      rw [hrEq] at hml2
                      have hAllProm : ∀ (i : Nat) (hi : i < bspNodes.length),
                          (bspNodes[i]'hi).isLeaf = 0 →
                          VkaxPlanePromotable verts (bspNodes[i]'hi).plane :=
                        fun i hi hInt => hPromPrev i hi (by omega) hInt
                      refine vkax_promote_csg_epilogue_wp loS loN loOS (by fperm hml2)
                        fun ms4 hms4 => ?_
                      have hOkAll : VkaxPromoteCsgOk verts bspNodes gridDen sCap nCap :=
                        ⟨hWf, by unfold vkaxMaxBspNodes; omega, by omega,
                         by unfold vkabMaxScaleMul; omega, hNvLe, by omega, by omega, hAllProm⟩
                      have hWr : (VkaxCsgOutWritten sPtr nPtr outSolPtr
                          (vkaxPromotePolyToCsg verts bspNodes) sCap nCap ⋆ Eq mR0) ms4 := by
                        unfold VkaxCsgOutWritten vkaxPromotePolyToCsg
                        simp only [List.length_cons, List.length_map, List.length_range,
                          List.length_append, vkaxConstCsgNodes, List.length_nil,
                          vkax_promoteBsp_flatMap_len]
                        have hL1 : bspNodes.length + 1 = 1 + bspNodes.length := by omega
                        rw [hL1]; fperm hms4
                      exact hHold.val 1#64 ms4 ⟨fun _ => hOkAll, fun _ => rfl⟩
                        (fun _ => vkax_eq_to_frame hR0 hWr) (fun h => absurd rfl h)
            · intro _Jv _hJv
              exact vkax_promote_csg_opt_verts_wp hMem0 hNv56 lShH lShB hShNull hShNonNull
                (fun hNot => hFail 3#64 (by decide) fun h => hNot h.2.2.2.2.1)
                (fun vp nv mV h => _hJv (vp, nv, ()) mV h)

/-! ## 3. Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_csg_check_bsp_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_store_csg_node_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_csg_init_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_csg_leaf5_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_poly_to_csg_wp

end LeanQbe.T.Examples.BRep.Proofs

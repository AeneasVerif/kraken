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
# Factored Store, Validation, & Step WP Helpers for Polyhedral-to-CSG Promotion
  (`BRep/Proofs/VKernelAnalyticXformPromoteCsgMainHelpers.lean`)

Factored `<= std3` helpers for `vkax_promote_poly_to_csg_wp`
(`BRep/Proofs/VKernelAnalyticXformPromoteCsgMainWp.lean`).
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

/-! ## 1. Reusable Store & Restore Helpers for `brep_vkax_promote_poly_to_csg` -/

public theorem vkax_canonPlane_inRange {sid : Nat} (hsid : sid < 2 ^ 32) :
    VkaxSurfInRange (vkaxCanonPlaneSurf sid) := by
  unfold VkaxSurfInRange vkaxCanonPlaneSurf vkabSurfPlane vkabInI64; dsimp only; omega

public theorem vkax_wp_store_canon_plane_at {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outPtr sPtr idx : BitVec 64} {sid : Nat} {P : Mem 64 → Prop} {mR0 m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hSid32 : sid < 2 ^ 32) (hIdx : idx = BitVec.ofNat 64 sid)
    (hMem : (VkaxSurfSlot (sPtr + BitVec.ofNat 64 (128 * sid)) ⋆ P ⋆ Eq mR0) m)
    (loS : loadVal mR0 i64 outPtr = some sPtr)
    (hk : ∀ m', (VkaxSurfAt (sPtr + BitVec.ofNat 64 (128 * sid)) (vkaxCanonPlaneSurf sid) ⋆ P ⋆
      Eq mR0) m' →
      wp Γ Q X k m') :
    let stepLoad (off : BitVec 64) (val : Arg Val i64) (nxt : Expr Val Cont [i64]) : Expr Val Cont
      [i64] :=
      Expr.load i64 (Arg.var outPtr) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var idx, Arg.imm 128, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p.fst, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p.fst, Arg.imm off, ()) } fun p =>
      Expr.store val (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.load i64 (Arg.var outPtr) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var idx, Arg.imm 128, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var idx, ()) } fun t =>
       Expr.store (t := i32) (Arg.var t.fst) (Arg.var p.fst)
       (Expr.load i64 (Arg.var outPtr) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var idx, Arg.imm 128, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ld, Arg.var p.fst, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.store (t := i32) (Arg.imm (0#32)) (Arg.var p.fst)
        (stepLoad 8 (Arg.imm 1)
          (stepLoad 16 (Arg.imm 0) (stepLoad 24 (Arg.imm 0) (stepLoad 32 (Arg.imm 0)
         (stepLoad 40 (Arg.imm 1) (stepLoad 48 (Arg.imm 0) (stepLoad 56 (Arg.imm 0)
         (stepLoad 64 (Arg.imm 0) (stepLoad 72 (Arg.imm 1) (stepLoad 80 (Arg.imm 0)
         (stepLoad 88 (Arg.imm 0) (stepLoad 96 (Arg.imm 0) (stepLoad 104 (Arg.imm 1)
         (stepLoad 112 (Arg.imm 0) (stepLoad 120 (Arg.imm 0) k))))))))))))))))) m := by
  subst hIdx
  have hMul : BitVec.ofNat 64 sid * 128#64 = BitVec.ofNat 64 (128 * sid) := by
    rw [vkax_bv64_mul_stride_var _ 128 (by decide), vkax_bv64_ofNat_toNat (by omega)]
  have hTrunc : BitVec.setWidth 32 (BitVec.ofNat 64 sid) = BitVec.ofNat 32 sid := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  obtain ⟨w0, w1, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, hmU⟩ :=
    vkax_surfSlot_unpack (fperm% hMem : (VkaxSurfSlot (sPtr + BitVec.ofNat 64 (128 * sid)) ⋆
      (P ⋆ Eq mR0)) m)
  let bp := sPtr + BitVec.ofNat 64 (128 * sid)
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmU) loS)
  apply vkax_wp_mul64; apply vkax_wp_add64
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, hMul]
  rw [show (BitVec.ofNat 64 sid * 128 : BitVec 64) = BitVec.ofNat 64 (128 * sid) from hMul, hTrunc]
  refine vkax_wp_store32_cell (fperm% hmU : (cell (t := i32) bp w0 ⋆ _) m) fun m1 hm1 => ?_
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm1) loS)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 sid * 128 : BitVec 64) = BitVec.ofNat 64 (128 * sid) from hMul,
    show (bp + 4 : BitVec 64) = bp + 4#64 from rfl]
  refine vkax_wp_store32_cell (fperm% hm1 : (cell (t := i32) (bp + 4#64) w1 ⋆ _) m1) fun m2 hm2 =>
    ?_
  have hStep64 : ∀ {off : BitVec 64} {oldV newV : BitVec 64} {Q1 : Mem 64 →
    Prop} {mc : Mem 64} {kc : Expr Val Cont [i64]},
      (cell64 (bp + off) oldV ⋆ Q1 ⋆ Eq mR0) mc →
      (∀ mc', (cell64 (bp + off) newV ⋆ Q1 ⋆ Eq mR0) mc' → wp Γ Q X kc mc') →
      wp Γ Q X (Expr.load i64 (Arg.var outPtr) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var (BitVec.ofNat 64 sid), Arg.imm 128, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ld, Arg.var p.fst, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var p.fst, Arg.imm off, ()) } fun p =>
        Expr.store (t := i64) (Arg.imm newV) (Arg.var p.fst) kc) mc := by
    intro off oldV newV Q1 mc kc hmc hkc
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmc) loS)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (BitVec.ofNat 64 sid * 128 : BitVec 64) = BitVec.ofNat 64 (128 * sid) from hMul]
    exact vkax_wp_store64_cell (fperm% hmc : (cell64 (bp + off) oldV ⋆ (Q1 ⋆ Eq mR0)) mc)
      fun mc' hmc' => hkc mc' (by fperm hmc')
  refine hStep64 (fperm% hm2) fun m3 hm3 => ?_
  refine hStep64 (fperm% hm3) fun m4 hm4 => ?_
  refine hStep64 (fperm% hm4) fun m5 hm5 => ?_
  refine hStep64 (fperm% hm5) fun m6 hm6 => ?_
  refine hStep64 (fperm% hm6) fun m7 hm7 => ?_
  refine hStep64 (fperm% hm7) fun m8 hm8 => ?_
  refine hStep64 (fperm% hm8) fun m9 hm9 => ?_
  refine hStep64 (fperm% hm9) fun m10 hm10 => ?_
  refine hStep64 (fperm% hm10) fun m11 hm11 => ?_
  refine hStep64 (fperm% hm11) fun m12 hm12 => ?_
  refine hStep64 (fperm% hm12) fun m13 hm13 => ?_
  refine hStep64 (fperm% hm13) fun m14 hm14 => ?_
  refine hStep64 (fperm% hm14) fun m15 hm15 => ?_
  refine hStep64 (fperm% hm15) fun m16 hm16 => ?_
  refine hStep64 (fperm% hm16) fun m17 hm17 => ?_
  have hSurf :=
    vkax_surfAt_of_stores (p := bp) (s :=
      vkaxCanonPlaneSurf sid) (vkax_canonPlane_inRange hSid32) (by fperm hm17)
  exact hk m17 (by fperm hSurf)

public theorem vkax_wp_store_csg_node0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outPtr nPtr idx : BitVec 64} {nIdx : Nat} {op lIdx rIdx : Nat}
    {opArg lArg rArg : Arg Val i64} {P : Mem 64 → Prop} {mR0 m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hIdx : idx = BitVec.ofNat 64 nIdx) (hnIdx : nIdx < 2 ^ 57)
    (hop : op < 2 ^ 64) (hl : lIdx < 2 ^ 64) (hr : rIdx < 2 ^ 64)
    (hopV : opArg.val = BitVec.ofNat 64 op) (hlV : lArg.val = BitVec.ofNat 64 lIdx)
    (hrV : rArg.val = BitVec.ofNat 64 rIdx)
    (hMem : (VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * nIdx)) 8 ⋆ P ⋆ Eq mR0) m)
    (loN : loadVal mR0 i64 (outPtr + 16#64) = some nPtr)
    (hk : ∀ m', (VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * nIdx))
      { op := op, leftIdx := lIdx, rightIdx := rIdx, hasSlab := 0, zLo := 0, zHi := 0 } ⋆ P ⋆
        Eq mR0) m' →
      wp Γ Q X k m') :
    let stepN (off : BitVec 64) (val : Arg Val i64) (nxt : Expr Val Cont [i64]) : Expr Val Cont
      [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var idx, Arg.imm 64, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p.fst, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p.fst, Arg.imm off, ()) } fun p =>
      Expr.store val (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var idx, Arg.imm 64, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.store opArg (Arg.var p.fst)
       (stepN 8 lArg (stepN 16 rArg (stepN 24 (Arg.imm 0) (stepN 32 (Arg.imm 0)
        (stepN 40 (Arg.imm 0) (stepN 48 (Arg.imm 0) (stepN 56 (Arg.imm 0) k)))))))) m := by
  subst hIdx
  have hMul : BitVec.ofNat 64 nIdx * 64#64 = BitVec.ofNat 64 (64 * nIdx) := by
    rw [vkax_bv64_mul_stride_var _ 64 (by decide), vkax_bv64_ofNat_toNat (by omega)]
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hmU⟩ :=
    vkax_word64Slots_8_unpack (fperm% hMem : (VkaxWord64Slots (nPtr +
      BitVec.ofNat 64 (64 * nIdx)) 8 ⋆ (P ⋆ Eq mR0)) m)
  let bp := nPtr + BitVec.ofNat 64 (64 * nIdx)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmU) loN)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (BitVec.ofNat 64 nIdx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * nIdx) from hMul]
  have hStep : ∀ {off : BitVec 64} {oldV : BitVec 64} {vArg : Arg Val i64} {Q1 : Mem 64 →
    Prop} {mc : Mem 64} {kc : Expr Val Cont [i64]},
      (cell64 (bp + off) oldV ⋆ Q1 ⋆ Eq mR0) mc →
      (∀ mc', (cell64 (bp + off) vArg.val ⋆ Q1 ⋆ Eq mR0) mc' → wp Γ Q X kc mc') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var (BitVec.ofNat 64 nIdx), Arg.imm 64, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ld, Arg.var p.fst, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var p.fst, Arg.imm off, ()) } fun p =>
        Expr.store vArg (Arg.var p.fst) kc) mc := by
    intro off oldV vArg Q1 mc kc hmc hkc
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmc) loN)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (BitVec.ofNat 64 nIdx * 64 : BitVec 64) = BitVec.ofNat 64 (64 * nIdx) from hMul]
    rw [wp_store]
    change storeOk mc i64 (bp + off) ∧ wp Γ Q X kc (storeMem mc i64 (bp + off) vArg.val)
    obtain ⟨st, hmc'⟩ :=
      store_cell64 vArg.val (fperm% hmc : (cell64 (bp + off) oldV ⋆ (Q1 ⋆ Eq mR0)) mc)
    exact ⟨st, hkc _ (by fperm hmc')⟩
  rw [wp_store]; change storeOk m i64 bp ∧ wp Γ Q X _ (storeMem m i64 bp opArg.val)
  obtain ⟨st0, hm1⟩ := store_cell64 opArg.val (fperm% hmU : (cell64 bp q0 ⋆ _) m)
  refine ⟨st0, ?_⟩
  refine hStep (fperm% hm1) fun m2 hm2 => ?_
  refine hStep (fperm% hm2) fun m3 hm3 => ?_
  refine hStep (fperm% hm3) fun m4 hm4 => ?_
  refine hStep (fperm% hm4) fun m5 hm5 => ?_
  refine hStep (fperm% hm5) fun m6 hm6 => ?_
  refine hStep (fperm% hm6) fun m7 hm7 => ?_
  refine hStep (fperm% hm7) fun m8 hm8 => ?_
  rw [hopV, hlV, hrV] at hm8; dsimp only [Arg.val] at hm8
  have hNd := vkax_csgNodeAt_of_stores (p := bp)
    (nd := { op := op, leftIdx := lIdx, rightIdx := rIdx, hasSlab := 0, zLo := 0, zHi := 0 })
    hop hl hr (by dsimp only; omega) (by dsimp only; unfold vkabInI64; omega)
      (by dsimp only; unfold vkabInI64; omega) (by fperm hm8)
  exact hk m8 (by fperm hNd)

public theorem vkax_arrayAt_4 {α : Type} (stride : Nat) (P : BitVec 64 → α → Mem 64 → Prop)
    (base : BitVec 64) (a b c d : α) :
    VkaxArrayAt stride P base [a, b, c, d] =
      (P base a ⋆ P (base + BitVec.ofNat 64 stride) b ⋆
       P (base + BitVec.ofNat 64 (2 * stride)) c ⋆
       P (base + BitVec.ofNat 64 (3 * stride)) d) := by
  simp only [VkaxArrayAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show stride + stride = 2 * stride by omega,
      show 2 * stride + stride = 3 * stride by omega]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkax_arrayAt_5 {α : Type} (stride : Nat) (P : BitVec 64 → α → Mem 64 → Prop)
    (base : BitVec 64) (a b c d e : α) :
    VkaxArrayAt stride P base [a, b, c, d, e] =
      (P base a ⋆ P (base + BitVec.ofNat 64 stride) b ⋆
       P (base + BitVec.ofNat 64 (2 * stride)) c ⋆
       P (base + BitVec.ofNat 64 (3 * stride)) d ⋆
       P (base + BitVec.ofNat 64 (4 * stride)) e) := by
  simp only [VkaxArrayAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show stride + stride = 2 * stride by omega,
      show 2 * stride + stride = 3 * stride by omega,
      show 3 * stride + stride = 4 * stride by omega]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkax_arrayAt_1 {α : Type} (stride : Nat) (P : BitVec 64 → α → Mem 64 → Prop)
    (base : BitVec 64) (a : α) :
    VkaxArrayAt stride P base [a] = P base a := by
  simp only [VkaxArrayAt]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkax_ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ite_true]

public theorem vkax_ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp only [h, ite_false]

public theorem vkax_arrayAt_append_list {α : Type} (stride : Nat) (P : BitVec 64 → α → Mem 64 →
  Prop)
    (base : BitVec 64) : ∀ (xs ys : List α),
    VkaxArrayAt stride P base (xs ++ ys) =
      (VkaxArrayAt stride P base xs ⋆
        VkaxArrayAt stride P (base + BitVec.ofNat 64 (stride * xs.length)) ys)
  | [], ys => by
      simp only [List.nil_append, VkaxArrayAt, List.length_nil, Nat.mul_zero,
        show base + BitVec.ofNat 64 0 = base by simp]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | x :: xs, ys => by
      simp only [List.cons_append, VkaxArrayAt, List.length_cons]
      rw [vkax_arrayAt_append_list stride P (base + BitVec.ofNat 64 stride) xs ys,
          BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm stride]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkax_promote_csg_restore {sPtr nPtr outSolPtr : BitVec 64}
    {sCap nCap ks kn : Nat} {ss : List VkabSurfModel} {ns : List VkabCsgNodeModel}
    {mR0 m : Mem 64}
    (hSLen : ss.length = ks) (hSCap : ks ≤ sCap)
    (hNLen : ns.length = kn) (hNCap : kn ≤ nCap)
    (h : (VkaxArrayAt 128 VkaxSurfAt sPtr ss ⋆
          VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * ks)) (sCap - ks) ⋆
          VkaxArrayAt 64 VkaxCsgNodeAt nPtr ns ⋆
          VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * kn)) (nCap - kn) ⋆
          VkaxWord64Slots outSolPtr 4 ⋆ Eq mR0) m) :
    (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ Eq mR0) m := by
  have h1 := vkax_array_restore_surf (cap := sCap) hSLen hSCap (by fperm h)
  have h2 := vkax_array_restore_words (cap := nCap) (fun _ _ _ hx => vkax_csgNodeAt_to_slots hx)
    hNLen hNCap (by fperm h1)
  unfold VkaxCsgOutSlots; fperm h2

public theorem vkax_range_step_map {α : Type} (f : Nat → α) (r : Nat) :
    (List.range (r + 1)).map f = (List.range r).map f ++ [f r] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

public theorem vkax_range_step_flatMap {α : Type} (f : Nat → List α) (r : Nat) :
    (List.range (r + 1)).flatMap f = (List.range r).flatMap f ++ f r := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

public theorem vkax_promoteBspStepNodes_len (n r : Nat) (nd : Bsp3DNodeModel) :
    (vkaxPromoteBspStepNodes n r nd).length = 5 := by
  unfold vkaxPromoteBspStepNodes; split <;> simp

public theorem vkax_promoteBsp_flatMap_len (n : Nat) (bspNodes : List Bsp3DNodeModel) (r : Nat) :
    ((List.range r).flatMap fun j =>
      vkaxPromoteBspStepNodes n j (bspNodes.getD (n - 1 - j) default)).length = 5 * r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [vkax_range_step_flatMap, List.length_append, ih, vkax_promoteBspStepNodes_len]; omega

public theorem vkax_frame_eq_bspNode {P : Mem 64 → Prop} {mR0 m : Mem 64} {p : BitVec 64}
    {nd : Bsp3DNodeModel} (h : (P ⋆ Eq mR0) m) (h0 : VkaxBspNodeRoAt p nd mR0) :
    VkaxBspNodeRoAt p nd m := by
  have hm := fun {t : Ty} {a : BitVec 64} {v : Val t} (hl : loadVal mR0 t a = some v) =>
    vkax_load_from_eq h hl
  rcases h0 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, hm l0, hm l1, hm l2, hm l3, hm l4, hm l5, hm l6, hm l7⟩

public theorem vkax_frame_eq_polyVert {P : Mem 64 → Prop} {mR0 m : Mem 64} {p : BitVec 64}
    {v : VkPolyVertModel} (h : (P ⋆ Eq mR0) m) (h0 : VkaxPolyVertRoAt p v mR0) :
    VkaxPolyVertRoAt p v m := by
  have hm := fun {t : Ty} {a : BitVec 64} {v : Val t} (hl : loadVal mR0 t a = some v) =>
    vkax_load_from_eq h hl
  rcases h0 with ⟨b0, b1, b2, b3, l0, l1, l2, l3⟩
  exact ⟨b0, b1, b2, b3, hm l0, hm l1, hm l2, hm l3⟩

public theorem vkax_bv64_eq_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro heq; have := congrArg BitVec.toNat heq
    rw [vkax_bv64_ofNat_toNat ha, vkax_bv64_ofNat_toNat hb] at this; exact h this

public theorem vkax_bv64_eq_1_iff {a : Nat} (ha : a < 2 ^ 64) :
    decide (BitVec.ofNat 64 a = (1 : BitVec 64)) = decide (a = 1) :=
  vkax_bv64_eq_iff_nat ha (by decide)

public theorem vkax_bv64_eq_0_iff {a : Nat} (ha : a < 2 ^ 64) :
    decide (BitVec.ofNat 64 a = (0 : BitVec 64)) = decide (a = 0) :=
  vkax_bv64_eq_iff_nat ha (by decide)

public theorem vkax_buildPlaneFrame_with_orig (a b c : Int) (sid : Nat) (ox oy oz : Int) :
    { vkaxBuildPlaneFrame a b c sid 0 0 0 with cx := ox, cy := oy, cz := oz } =
      vkaxBuildPlaneFrame a b c sid ox oy oz := by
  unfold vkaxBuildPlaneFrame
  cases hR : vkaxReduceNormal a b c with
  | mk na p =>
    cases p with
    | mk nb nc =>
      dsimp only
      let n2 := (na * na + nb * nb + nc * nc).toNat
      let sr := vkaxIsqrt n2
      by_cases h1 : sr * sr = n2 ∧ sr ≤ vkabFrameScaleMax
      · rw [vkax_ite_t h1, vkax_ite_t h1]
        let si : Int := (sr : Int)
        let pv : Int := if nc < 0 then si - nc else si + nc
        let sp : Int := si * pv
        let u0x := if nc < 0 then sp - na * na else na * na - sp
        let u0y := if nc < 0 then -(na * nb) else na * nb
        let u0z := na * pv
        let v0x := na * nb
        let v0y := nb * nb - sp
        let v0z := if nc < 0 then -(nb * pv) else nb * pv
        let w0x := pv * na; let w0y := pv * nb; let w0z := pv * nc
        let gf := Nat.gcd
          (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd sp.natAbs
          u0x.natAbs) u0y.natAbs) u0z.natAbs) v0x.natAbs) v0y.natAbs) v0z.natAbs) w0x.natAbs)
            w0y.natAbs) w0z.natAbs
        by_cases h2 : 1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax
        · rw [vkax_ite_t h2, vkax_ite_t h2]
        · rw [vkax_ite_f h2, vkax_ite_f h2]
      · rw [vkax_ite_f h1, vkax_ite_f h1]

/-! ## 2. Factored Sub-Stage WP Helpers for `brep_vkax_promote_poly_to_csg` -/

public theorem vkax_promote_csg_opt_verts_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {inPtr shHdrPtr shBufsPtr vPtr0 : BitVec 64} {verts : List VkPolyVertModel}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {Jv : Cont [i64, i64]}
    (hMem0 : (P ⋆ Eq mR0) m) (hNv56 : verts.length < 2 ^ 56)
    (lShH : loadVal mR0 i64 inPtr = some shHdrPtr)
    (lShB : loadVal mR0 i64 (inPtr + 8#64) = some shBufsPtr)
    (hShNull : shHdrPtr = 0#64 → verts = [])
    (hShNonNull : shHdrPtr ≠ 0#64 →
      shBufsPtr ≠ 0#64 ∧ (verts.length > 0 → vPtr0 ≠ 0#64) ∧
      ∃ vCap : Nat, verts.length ≤ vCap ∧ vCap < 2 ^ 56 ∧
        loadVal mR0 i64 shHdrPtr = some (BitVec.ofNat 64 verts.length) ∧
        loadVal mR0 i64 shBufsPtr = some vPtr0 ∧
        loadVal mR0 i64 (shBufsPtr + 8#64) = some (BitVec.ofNat 64 vCap) ∧
        ∀ (i : Nat) (hi : i < verts.length),
          VkaxPolyVertRoAt (vPtr0 + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) mR0)
    (hFailNv : ¬ verts.length ≤ vkabMaxCount → Q (3#64, ()) m)
    (hJv : ∀ (vp nv : BitVec 64) (mV : Mem 64),
      (m = mV ∧ nv = BitVec.ofNat 64 verts.length ∧ verts.length ≤ vkabMaxCount ∧
        (vp = 0#64 → verts = []) ∧
        (vp ≠ 0#64 → ∀ (i : Nat) (hi : i < verts.length),
          VkaxPolyVertRoAt (vp + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) mR0)) →
      Jv (vp, nv, ()) mV) :
    wp Γ Q X
      (Expr.load i64 (Arg.var inPtr) fun shH =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var shH, Arg.imm 0, ()) } fun c0 =>
       Expr.jnz (Arg.var c0.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var inPtr, Arg.imm 8, ()) } fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun shB =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var shB, Arg.imm 0, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 3, ()))
            (Expr.load i64 (Arg.var inPtr) fun shH2 =>
             Expr.load i64 (Arg.var shH2) fun nv =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                         args := (Arg.var nv, Arg.imm 16384, ()) } fun c2 =>
             Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var inPtr, Arg.imm 8, ()) } fun p2 =>
                Expr.load i64 (Arg.var p2.fst) fun shB2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var shB2, Arg.imm 8, ()) } fun p3 =>
                Expr.load i64 (Arg.var p3.fst) fun vcap =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                            args := (Arg.var nv, Arg.var vcap, ()) } fun c3 =>
                Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 5, ()))
                  (Expr.group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var inPtr, Arg.imm 8, ()) } fun p4 =>
                      Expr.load i64 (Arg.var p4.fst) fun shB3 =>
                      Expr.load i64 (Arg.var shB3) fun vp =>
                      Expr.jump Jv (Arg.var vp, Arg.var nv, ())) Blocks.nil)
                    (fun Js =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                  args := (Arg.var nv, Arg.imm 0, ()) } fun c4 =>
                      Expr.jnz (Arg.var c4.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var inPtr, Arg.imm 8, ()) } fun p5 =>
                         Expr.load i64 (Arg.var p5.fst) fun shB4 =>
                         Expr.load i64 (Arg.var shB4) fun vp2 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                     args := (Arg.var vp2, Arg.imm 0, ()) } fun c5 =>
                         Expr.jnz (Arg.var c5.fst) (Expr.ret (Arg.imm 3, ()))
                           (Expr.jump Js.fst ()))
                        (Expr.jump Js.fst ()))))))
         (Expr.jump Jv (Arg.imm 0, Arg.imm 0, ()))) m := by
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 lShH)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun hShNe => ?_, fun hSh0 => ?_⟩
  · dsimp only [Arg.val] at hShNe; rw [decide_eq_true_iff] at hShNe
    rcases hShNonNull hShNe with ⟨hShBNe, hVpNZ, vCap, hNvCap, hvC56, lNv, lVp, lVc, hVArr⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 8 : BitVec 64) = inPtr + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lShB)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hShBNe, fun _ => ?_⟩
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lShH)
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lNv)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
        show (16384 : BitVec 64).toNat = 16384 from rfl, wp_jnz]
    refine ⟨fun hNvGt => ?_, fun hNvLe => ?_⟩
    · dsimp only [Arg.val] at hNvGt; rw [decide_eq_true_iff] at hNvGt
      exact hFailNv (by unfold vkabMaxCount; omega)
    · dsimp only [Arg.val] at hNvLe; rw [decide_eq_false_iff_not] at hNvLe
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (inPtr + 8 : BitVec 64) = inPtr + 8#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 lShB)
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (shBufsPtr + 8 : BitVec 64) = shBufsPtr + 8#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 lVc)
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
          vkax_bv64_ofNat_toNat (by omega), wp_jnz]
      refine ⟨fun hCapB => by
        dsimp only [Arg.val] at hCapB; rw [decide_eq_true_iff] at hCapB; omega, fun _ => ?_⟩
      apply wp_join_group (ts := []) (P := fun () m1 => m = m1 ∧ (verts.length > 0 → vPtr0 ≠ 0#64))
      · rintro _Jvn ⟨⟩ _ ⟨rfl, hVpOk⟩
        apply vkax_wp_add64; dsimp only [Arg.val]
        rw [show (inPtr + 8 : BitVec 64) = inPtr + 8#64 from rfl]
        apply vkax_wp_load64 (vkax_load_from_eq hMem0 lShB)
        apply vkax_wp_load64 (vkax_load_from_eq hMem0 lVp)
        rw [wp_jump]; dsimp only [vals, Arg.val]; apply hJv
        exact ⟨rfl, rfl, by unfold vkabMaxCount; omega,
          fun h0 => List.eq_nil_of_length_eq_zero
            (Classical.byContradiction fun hPos => hVpOk (by omega) h0),
          fun _ => hVArr⟩
      · intro _Jvn _hJvn
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
            show (0 : BitVec 64).toNat = 0 from rfl, wp_jnz]
        refine ⟨fun hPos => ?_, fun hZero => ?_⟩
        · dsimp only [Arg.val] at hPos; rw [decide_eq_true_iff] at hPos
          apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (inPtr + 8 : BitVec 64) = inPtr + 8#64 from rfl]
          apply vkax_wp_load64 (vkax_load_from_eq hMem0 lShB)
          apply vkax_wp_load64 (vkax_load_from_eq hMem0 lVp)
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
          refine ⟨fun h => by
            dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h
            exact absurd h (hVpNZ hPos), fun _ => ?_⟩
          rw [wp_jump]; exact _hJvn () m ⟨rfl, fun _ => hVpNZ hPos⟩
        · dsimp only [Arg.val] at hZero; rw [decide_eq_false_iff_not] at hZero
          rw [wp_jump]; exact _hJvn () m ⟨rfl, fun h => by omega⟩
  · dsimp only [Arg.val] at hSh0; rw [decide_eq_false_iff_not, Classical.not_not] at hSh0
    have hVEmpty := hShNull hSh0
    rw [wp_jump]; dsimp only [vals, Arg.val]; apply hJv
    exact ⟨rfl, by rw [hVEmpty]; rfl,
      by rw [hVEmpty]; simp only [List.length_nil]; unfold vkabMaxCount; omega,
      fun _ => hVEmpty, fun h => absurd rfl h⟩

public theorem vkax_promote_csg_bsp_node_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {inPtr bspPtr i : BitVec 64} {bspNodes : List Bsp3DNodeModel}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {Jw : Cont []}
    (hLt1 : i.toNat < bspNodes.length) (hNnLe : bspNodes.length ≤ 50)
    (hMem0 : (P ⋆ Eq mR0) m)
    (lBsp : loadVal mR0 i64 (inPtr + 16#64) = some bspPtr)
    (hNdRo : VkaxBspNodeRoAt (bspPtr + BitVec.ofNat 64 (64 * i.toNat)) (bspNodes[i.toNat]'hLt1) mR0)
    (hFail : ¬ Bsp3DNodeWf bspNodes.length i.toNat (bspNodes[i.toNat]'hLt1) → Q (3#64, ()) m)
    (hJw : Bsp3DNodeWf bspNodes.length i.toNat (bspNodes[i.toNat]'hLt1) → Jw () m) :
    let nd := bspNodes[i.toNat]'hLt1
    let ldCoord (off : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 16, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 64, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) k
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 nd.isLeaf), Arg.imm 1, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var (BitVec.ofNat 64 nd.solid), Arg.imm 1, ()) } fun c2 =>
          Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                         args := (Arg.var (BitVec.ofNat 64 nd.childNeg), Arg.imm 0, ()) } fun c3 =>
             Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                            args := (Arg.var (BitVec.ofNat 64 nd.childPos), Arg.imm 0, ()) }
                  fun c4 =>
                Expr.jnz (Arg.var c4.fst) (Expr.ret (Arg.imm 3, ())) (Expr.jump Jw ()))))
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var (BitVec.ofNat 64 nd.isLeaf), Arg.imm 0, ()) } fun c2 =>
          Expr.jnz (Arg.var c2.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                         args := (Arg.var (BitVec.ofNat 64 nd.solid), Arg.imm 0, ()) } fun c3 =>
             Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                            args := (Arg.var (BitVec.ofNat 64 nd.childNeg), Arg.var i, ()) }
                  fun c4 =>
                Expr.jnz (Arg.var c4.fst) (Expr.ret (Arg.imm 3, ()))
                  (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                               args := (Arg.var (BitVec.ofNat 64 nd.childNeg),
                                        Arg.var (BitVec.ofNat 64 bspNodes.length), ()) } fun c5 =>
                   Expr.jnz (Arg.var c5.fst) (Expr.ret (Arg.imm 3, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                                  args := (Arg.var (BitVec.ofNat 64 nd.childPos), Arg.var i, ()) }
                        fun c6 =>
                      Expr.jnz (Arg.var c6.fst) (Expr.ret (Arg.imm 3, ()))
                        (Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                     args := (Arg.var (BitVec.ofNat 64 nd.childPos),
                                              Arg.var (BitVec.ofNat 64 bspNodes.length), ()) }
                           fun c7 =>
                         Expr.jnz (Arg.var c7.fst) (Expr.ret (Arg.imm 3, ()))
                           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var inPtr, Arg.imm 16, ()) } fun p0 =>
                            Expr.load i64 (Arg.var p0.fst) fun ld0 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var i, Arg.imm 64, ()) } fun p1 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var ld0, Arg.var p1.fst, ()) } fun p2 =>
                            Expr.load i64 (Arg.var p2.fst) fun pa =>
                            ldCoord 8 fun pb => ldCoord 16 fun pc => ldCoord 24 fun pd =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var pa, Arg.imm 262144, ()) } fun sa =>
                            Expr.let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                        args := (Arg.var sa.fst, Arg.imm 524288, ()) } fun ca =>
                            Expr.jnz (Arg.var ca.fst) (Expr.ret (Arg.imm 3, ()))
                              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var pb, Arg.imm 262144, ()) } fun sb =>
                               Expr.let_ { sig := [i64, i64],
                                           code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                           args := (Arg.var sb.fst, Arg.imm 524288, ()) } fun cb =>
                               Expr.jnz (Arg.var cb.fst) (Expr.ret (Arg.imm 3, ()))
                                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var pc, Arg.imm 262144, ()) } fun sc =>
                                  Expr.let_ { sig := [i64, i64],
                                              code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                              args := (Arg.var sc.fst, Arg.imm 524288, ()) }
                                    fun cc =>
                                  Expr.jnz (Arg.var cc.fst) (Expr.ret (Arg.imm 3, ()))
                                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                 args := (Arg.var pd, Arg.imm 274877906944, ()) }
                                       fun sd =>
                                     Expr.let_ { sig := [i64, i64],
                                                 code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                                 args := (Arg.var sd.fst, Arg.imm 549755813888,
                                                          ()) } fun cd =>
                                     Expr.jnz (Arg.var cd.fst) (Expr.ret (Arg.imm 3, ()))
                                       (Expr.let_ { sig := [i64, i64],
                                                    code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                    args := (Arg.var pa, Arg.imm 0, ()) } fun za =>
                                        Expr.jnz (Arg.var za.fst)
                                          (Expr.let_ { sig := [i64, i64],
                                                       code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                       args := (Arg.var pb, Arg.imm 0, ()) }
                                             fun zb =>
                                           Expr.jnz (Arg.var zb.fst)
                                             (Expr.let_ { sig := [i64, i64],
                                                          code := OpCode.cmp CmpOp.eq i64 Ty.bool
                                                            rfl,
                                                          args := (Arg.var pc, Arg.imm 0, ()) }
                                                fun zc =>
                                              Expr.jnz (Arg.var zc.fst) (Expr.ret (Arg.imm 3, ()))
                                                (Expr.jump Jw ()))
                                             (Expr.jump Jw ()))
                                          (Expr.jump Jw ())))))))))))
            (Expr.ret (Arg.imm 3, ())))) m := by
  let nd := bspNodes[i.toNat]'hLt1
  have hiM := vkax_bv64_mul_stride_var i 64 (by decide)
  rcases hNdRo with ⟨ha64, hb64, hc64, hd64, hil64, hso64, hcn64, hcp64,
    la0, lb0, lc0, ld0, _, _, _, _⟩
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [vkax_bv64_eq_1_iff hil64, wp_jnz]
  refine ⟨fun hLeaf => ?_, fun hNotLeaf => ?_⟩
  · dsimp only [Arg.val] at hLeaf; rw [decide_eq_true_iff] at hLeaf
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hso64,
        show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
    refine ⟨fun hSolBad => ?_, fun hSolOk => ?_⟩
    · dsimp only [Arg.val] at hSolBad; rw [decide_eq_true_iff] at hSolBad
      exact hFail fun h => by rcases h with hL | hI <;> omega
    · dsimp only [Arg.val] at hSolOk; rw [decide_eq_false_iff_not] at hSolOk
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hCnBad => ?_, fun hCn0 => ?_⟩
      · dsimp only [Arg.val] at hCnBad; rw [decide_eq_true_iff] at hCnBad
        exact hFail fun h => match h with
          | Or.inl hL => hCnBad (by rw [hL.2.2.1]; rfl)
          | Or.inr hI => by have := hI.1; omega
      · dsimp only [Arg.val] at hCn0; rw [decide_eq_false_iff_not, Classical.not_not] at hCn0
        have hCn0 : nd.childNeg = 0 := by
          have := congrArg BitVec.toNat hCn0; rw [vkax_bv64_ofNat_toNat hcn64] at this; exact this
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hCpBad => ?_, fun hCp0 => ?_⟩
        · dsimp only [Arg.val] at hCpBad; rw [decide_eq_true_iff] at hCpBad
          exact hFail fun h => match h with
            | Or.inl hL => hCpBad (by rw [hL.2.2.2]; rfl)
            | Or.inr hI => by have := hI.1; omega
        · dsimp only [Arg.val] at hCp0; rw [decide_eq_false_iff_not, Classical.not_not] at hCp0
          have hCp0 : nd.childPos = 0 := by
            have := congrArg BitVec.toNat hCp0; rw [vkax_bv64_ofNat_toNat hcp64] at this; exact this
          rw [wp_jump]; exact hJw (Or.inl ⟨hLeaf, by omega, hCn0, hCp0⟩)
  · dsimp only [Arg.val] at hNotLeaf; rw [decide_eq_false_iff_not] at hNotLeaf
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [vkax_bv64_eq_0_iff hil64, wp_jnz]
    refine ⟨fun hInt => ?_, fun hBadIl => ?_⟩
    · dsimp only [Arg.val] at hInt; rw [decide_eq_true_iff] at hInt
      have hFailInt : ¬ (nd.solid = 0 ∧ i.toNat < nd.childNeg ∧ nd.childNeg < bspNodes.length ∧
          i.toNat < nd.childPos ∧ nd.childPos < bspNodes.length ∧ nd.plane.Bounded) →
          Q (3#64, ()) m :=
        fun hN => hFail fun h => match h with
          | Or.inl hL => absurd hL.1 hNotLeaf
          | Or.inr hI => hN hI.2
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun h => by
        dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h
        exact hFailInt fun x => h (by rw [x.1]; rfl), fun hSol0 => ?_⟩
      dsimp only [Arg.val] at hSol0; rw [decide_eq_false_iff_not, Classical.not_not] at hSol0
      have hSol0 : nd.solid = 0 := by
        have := congrArg BitVec.toNat hSol0; rw [vkax_bv64_ofNat_toNat hso64] at this; exact this
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hcn64, wp_jnz]
      refine ⟨fun h => by
        dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h
        exact hFailInt fun x => by dsimp only [nd] at x; omega, fun hCnGt => ?_⟩
      dsimp only [Arg.val] at hCnGt; rw [decide_eq_false_iff_not] at hCnGt
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hcn64,
          vkax_bv64_ofNat_toNat (by omega), wp_jnz]
      refine ⟨fun h => by
        dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h
        exact hFailInt fun x => by dsimp only [nd] at x; omega, fun hCnLt => ?_⟩
      dsimp only [Arg.val] at hCnLt; rw [decide_eq_false_iff_not] at hCnLt
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hcp64, wp_jnz]
      refine ⟨fun h => by
        dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h
        exact hFailInt fun x => by dsimp only [nd] at x; omega, fun hCpGt => ?_⟩
      dsimp only [Arg.val] at hCpGt; rw [decide_eq_false_iff_not] at hCpGt
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hcp64,
          vkax_bv64_ofNat_toNat (by omega), wp_jnz]
      refine ⟨fun h => by
        dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h
        exact hFailInt fun x => by dsimp only [nd] at x; omega, fun hCpLt => ?_⟩
      dsimp only [Arg.val] at hCpLt; rw [decide_eq_false_iff_not] at hCpLt
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBsp)
      apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 la0)
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBsp)
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM,
          show (bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 8 : BitVec 64) =
            bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 8#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 lb0)
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBsp)
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM,
          show (bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 16 : BitVec 64) =
            bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 16#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 lc0)
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBsp)
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM,
          show (bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 24 : BitVec 64) =
            bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 24#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem0 ld0)
      apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hOa => ?_, fun hIa => ?_⟩
      · dsimp only [Arg.val] at hOa
        exact hFailInt fun x => by
          have h0 := (vkax_bv64_ugt_shift_iff ha64 (B := 262144) (by decide)).mpr
            ⟨x.2.2.2.2.2.1, x.2.2.2.2.2.2.1⟩
          change BitVec.ult (BitVec.ofNat 64 (2 * 262144))
            (BitVec.ofInt 64 nd.a + BitVec.ofNat 64 262144) = true at hOa
          rw [h0] at hOa; exact Bool.false_ne_true hOa
      · dsimp only [Arg.val] at hIa
        have haB : -bsp3dCoordBound ≤ nd.a ∧ nd.a ≤ bsp3dCoordBound :=
          (vkax_bv64_ugt_shift_iff ha64 (B := 262144) (by decide)).mp hIa
        apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hOb => ?_, fun hIb => ?_⟩
        · dsimp only [Arg.val] at hOb
          exact hFailInt fun x => by
            have h0 := (vkax_bv64_ugt_shift_iff hb64 (B := 262144) (by decide)).mpr
              ⟨x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1⟩
            change BitVec.ult (BitVec.ofNat 64 (2 * 262144))
              (BitVec.ofInt 64 nd.b + BitVec.ofNat 64 262144) = true at hOb
            rw [h0] at hOb; exact Bool.false_ne_true hOb
        · dsimp only [Arg.val] at hIb
          have hbB : -bsp3dCoordBound ≤ nd.b ∧ nd.b ≤ bsp3dCoordBound :=
            (vkax_bv64_ugt_shift_iff hb64 (B := 262144) (by decide)).mp hIb
          apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [wp_jnz]
          refine ⟨fun hOc => ?_, fun hIc => ?_⟩
          · dsimp only [Arg.val] at hOc
            exact hFailInt fun x => by
              have h0 := (vkax_bv64_ugt_shift_iff hc64 (B := 262144) (by decide)).mpr
                ⟨x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1⟩
              change BitVec.ult (BitVec.ofNat 64 (2 * 262144))
                (BitVec.ofInt 64 nd.c + BitVec.ofNat 64 262144) = true at hOc
              rw [h0] at hOc; exact Bool.false_ne_true hOc
          · dsimp only [Arg.val] at hIc
            have hcB : -bsp3dCoordBound ≤ nd.c ∧ nd.c ≤ bsp3dCoordBound :=
              (vkax_bv64_ugt_shift_iff hc64 (B := 262144) (by decide)).mp hIc
            apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            rw [wp_jnz]
            refine ⟨fun hOd => ?_, fun hId => ?_⟩
            · dsimp only [Arg.val] at hOd
              exact hFailInt fun x => by
                have h0 := (vkax_bv64_ugt_shift_iff hd64 (B := 274877906944) (by decide)).mpr
                  ⟨x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                change BitVec.ult (BitVec.ofNat 64 (2 * 274877906944))
                  (BitVec.ofInt 64 nd.d + BitVec.ofNat 64 274877906944) = true at hOd
                rw [h0] at hOd; exact Bool.false_ne_true hOd
            · dsimp only [Arg.val] at hId
              have hdB : -bsp3dPlaneDBound ≤ nd.d ∧ nd.d ≤ bsp3dPlaneDBound :=
                (vkax_bv64_ugt_shift_iff hd64 (B := 274877906944) (by decide)).mp hId
              have hFailNZ : (nd.a = 0 ∧ nd.b = 0 ∧ nd.c = 0) → Q (3#64, ()) m :=
                fun ⟨h1, h2, h3⟩ => hFailInt fun x => by
                  rcases x.2.2.2.2.2.2.2.2.2.2.2.2.2 with h | h | h
                  · exact h h1
                  · exact h h2
                  · exact h h3
              have hDoneInt : (nd.a ≠ 0 ∨ nd.b ≠ 0 ∨ nd.c ≠ 0) →
                  wp Γ Q X (Expr.jump Jw PUnit.unit) m := fun hNz => by
                rw [wp_jump]; exact hJw (Or.inr ⟨hInt, hSol0, by omega,
                  by omega, by omega, by omega,
                  ⟨haB.1, haB.2, hbB.1, hbB.2, hcB.1, hcB.2, hdB.1, hdB.2, hNz⟩⟩)
              apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
              refine ⟨fun hA0 => ?_, fun hANz => ?_⟩
              · dsimp only [Arg.val] at hA0; rw [decide_eq_true_iff] at hA0
                have ha0 : nd.a = 0 := by
                  have := congrArg BitVec.toInt hA0
                  rw [vkax_bv64_ofInt_toInt ha64] at this; exact this
                apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
                refine ⟨fun hB0 => ?_, fun hBNz => ?_⟩
                · dsimp only [Arg.val] at hB0; rw [decide_eq_true_iff] at hB0
                  have hb0 : nd.b = 0 := by
                    have := congrArg BitVec.toInt hB0
                    rw [vkax_bv64_ofInt_toInt hb64] at this; exact this
                  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
                  refine ⟨fun hC0 => ?_, fun hCNz => ?_⟩
                  · dsimp only [Arg.val] at hC0; rw [decide_eq_true_iff] at hC0
                    have hc0 : nd.c = 0 := by
                      have := congrArg BitVec.toInt hC0
                      rw [vkax_bv64_ofInt_toInt hc64] at this; exact this
                    exact hFailNZ ⟨ha0, hb0, hc0⟩
                  · dsimp only [Arg.val] at hCNz; rw [decide_eq_false_iff_not] at hCNz
                    exact hDoneInt (Or.inr (Or.inr fun h =>
                      hCNz (by change BitVec.ofInt 64 nd.c = 0; rw [h]; rfl)))
                · dsimp only [Arg.val] at hBNz; rw [decide_eq_false_iff_not] at hBNz
                  exact hDoneInt (Or.inr (Or.inl fun h =>
                    hBNz (by change BitVec.ofInt 64 nd.b = 0; rw [h]; rfl)))
              · dsimp only [Arg.val] at hANz; rw [decide_eq_false_iff_not] at hANz
                exact hDoneInt (Or.inl fun h =>
                  hANz (by change BitVec.ofInt 64 nd.a = 0; rw [h]; rfl))
    · dsimp only [Arg.val] at hBadIl; rw [decide_eq_false_iff_not] at hBadIl
      exact hFail fun h => by rcases h with hL | hI <;> omega

public theorem vkax_promote_csg_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outPtr sPtr nPtr outSolPtr outNs outNn : BitVec 64}
    {P : Mem 64 → Prop} {mR0 ml2 : Mem 64}
    (loS : loadVal mR0 i64 outPtr = some sPtr)
    (loN : loadVal mR0 i64 (outPtr + 16#64) = some nPtr)
    (loOS : loadVal mR0 i64 (outPtr + 32#64) = some outSolPtr)
    (hml2 : (VkaxWord64Slots outSolPtr 4 ⋆ P ⋆ Eq mR0) ml2)
    (hQ : ∀ ms4,
      (cell64 outSolPtr sPtr ⋆ cell64 (outSolPtr + 8#64) outNs ⋆
       cell64 (outSolPtr + 16#64) nPtr ⋆ cell64 (outSolPtr + 24#64) outNn ⋆
       P ⋆ Eq mR0) ms4 → Q (1#64, ()) ms4) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outPtr, Arg.imm 32, ()) } fun p0 =>
       Expr.load i64 (Arg.var p0.fst) fun os0 =>
       Expr.load i64 (Arg.var outPtr) fun sp =>
       Expr.store (t := i64) (Arg.var sp) (Arg.var os0)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 32, ()) } fun p1 =>
        Expr.load i64 (Arg.var p1.fst) fun os1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var os1, Arg.imm 8, ()) } fun q1 =>
        Expr.store (t := i64) (Arg.var outNs) (Arg.var q1.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 32, ()) } fun p2 =>
         Expr.load i64 (Arg.var p2.fst) fun os2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 16, ()) } fun pn =>
         Expr.load i64 (Arg.var pn.fst) fun np =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var os2, Arg.imm 16, ()) } fun q2 =>
         Expr.store (t := i64) (Arg.var np) (Arg.var q2.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var outPtr, Arg.imm 32, ()) } fun p3 =>
          Expr.load i64 (Arg.var p3.fst) fun os3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var os3, Arg.imm 24, ()) } fun q3 =>
          Expr.store (t := i64) (Arg.var outNn) (Arg.var q3.fst)
            (Expr.ret (Arg.imm 1, ())))))) ml2 := by
  obtain ⟨q0, q1, q2, q3, hmOS⟩ :=
    vkax_word64Slots_4_unpack (fperm% hml2 : (VkaxWord64Slots outSolPtr 4 ⋆ _) ml2)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmOS) loOS)
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmOS) loS)
  refine vkax_wp_store64_cell (fperm% hmOS : (cell64 outSolPtr q0 ⋆ _) ml2) fun ms1 hms1 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hms1) loOS)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outSolPtr + 8 : BitVec 64) = outSolPtr + 8#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hms1 : (cell64 (outSolPtr + 8#64) q1 ⋆ _) ms1)
    fun ms2 hms2 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hms2) loOS)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hms2) loN)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outSolPtr + 16 : BitVec 64) = outSolPtr + 16#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hms2 : (cell64 (outSolPtr + 16#64) q2 ⋆ _) ms2)
    fun ms3 hms3 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hms3) loOS)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outSolPtr + 24 : BitVec 64) = outSolPtr + 24#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hms3 : (cell64 (outSolPtr + 24#64) q3 ⋆ _) ms3)
    fun ms4 hms4 => ?_
  exact hQ ms4 (by fperm hms4)

/-! ## 3. Loop 1 Validation & Constant-Node Initialization Helpers -/

@[expose] public def vkaxCsgBspNodeCheckExpr (inPtr i nn il sol cn cp : BitVec 64)
    (Jw : Cont []) : Expr Val Cont [i64] :=
  let ldCoord (off : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var inPtr, Arg.imm 16, ()) } fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var i, Arg.imm 64, ()) } fun p1 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
    Expr.load i64 (Arg.var p3.fst) k
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
              args := (Arg.var il, Arg.imm 1, ()) } fun c1 =>
  Expr.jnz (Arg.var c1.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                 args := (Arg.var sol, Arg.imm 1, ()) } fun c2 =>
     Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var cn, Arg.imm 0, ()) } fun c3 =>
        Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                       args := (Arg.var cp, Arg.imm 0, ()) } fun c4 =>
           Expr.jnz (Arg.var c4.fst) (Expr.ret (Arg.imm 3, ())) (Expr.jump Jw ()))))
    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                 args := (Arg.var il, Arg.imm 0, ()) } fun c2 =>
     Expr.jnz (Arg.var c2.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var sol, Arg.imm 0, ()) } fun c3 =>
        Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                       args := (Arg.var cn, Arg.var i, ()) } fun c4 =>
           Expr.jnz (Arg.var c4.fst) (Expr.ret (Arg.imm 3, ()))
             (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                          args := (Arg.var cn, Arg.var nn, ()) } fun c5 =>
              Expr.jnz (Arg.var c5.fst) (Expr.ret (Arg.imm 3, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                             args := (Arg.var cp, Arg.var i, ()) } fun c6 =>
                 Expr.jnz (Arg.var c6.fst) (Expr.ret (Arg.imm 3, ()))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                args := (Arg.var cp, Arg.var nn, ()) } fun c7 =>
                    Expr.jnz (Arg.var c7.fst) (Expr.ret (Arg.imm 3, ()))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var inPtr, Arg.imm 16, ()) } fun p0 =>
                       Expr.load i64 (Arg.var p0.fst) fun ld0 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var i, Arg.imm 64, ()) } fun p1 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var ld0, Arg.var p1.fst, ()) } fun p2 =>
                       Expr.load i64 (Arg.var p2.fst) fun pa =>
                       ldCoord 8 fun pb => ldCoord 16 fun pc => ldCoord 24 fun pd =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var pa, Arg.imm 262144, ()) } fun sa =>
                       Expr.let_ { sig := [i64, i64],
                                   code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                   args := (Arg.var sa.fst, Arg.imm 524288, ()) } fun ca =>
                       Expr.jnz (Arg.var ca.fst) (Expr.ret (Arg.imm 3, ()))
                         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var pb, Arg.imm 262144, ()) } fun sb =>
                          Expr.let_ { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                      args := (Arg.var sb.fst, Arg.imm 524288, ()) } fun cb =>
                          Expr.jnz (Arg.var cb.fst) (Expr.ret (Arg.imm 3, ()))
                            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var pc, Arg.imm 262144, ()) } fun sc =>
                             Expr.let_ { sig := [i64, i64],
                                         code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                         args := (Arg.var sc.fst, Arg.imm 524288, ()) } fun cc =>
                             Expr.jnz (Arg.var cc.fst) (Expr.ret (Arg.imm 3, ()))
                               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var pd, Arg.imm 274877906944, ()) }
                                  fun sd =>
                                Expr.let_ { sig := [i64, i64],
                                            code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                            args := (Arg.var sd.fst, Arg.imm 549755813888, ()) }
                                  fun cd =>
                                Expr.jnz (Arg.var cd.fst) (Expr.ret (Arg.imm 3, ()))
                                  (Expr.let_ { sig := [i64, i64],
                                               code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                               args := (Arg.var pa, Arg.imm 0, ()) } fun za =>
                                   Expr.jnz (Arg.var za.fst)
                                     (Expr.let_ { sig := [i64, i64],
                                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                  args := (Arg.var pb, Arg.imm 0, ()) } fun zb =>
                                      Expr.jnz (Arg.var zb.fst)
                                        (Expr.let_ { sig := [i64, i64],
                                                     code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                     args := (Arg.var pc, Arg.imm 0, ()) }
                                           fun zc =>
                                         Expr.jnz (Arg.var zc.fst) (Expr.ret (Arg.imm 3, ()))
                                           (Expr.jump Jw ()))
                                        (Expr.jump Jw ()))
                                     (Expr.jump Jw ())))))))))))
       (Expr.ret (Arg.imm 3, ())))

public theorem vkax_promote_csg_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {inPtr bspPtr : BitVec 64} {bspNodes : List Bsp3DNodeModel}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hNnPos : bspNodes.length ≠ 0) (hNnLe : bspNodes.length ≤ 50)
    (hMem0 : (P ⋆ Eq mR0) m)
    (lBsp : loadVal mR0 i64 (inPtr + 16#64) = some bspPtr)
    (hBspArr : ∀ (i : Nat) (hi : i < bspNodes.length),
      VkaxBspNodeRoAt (bspPtr + BitVec.ofNat 64 (64 * i)) (bspNodes[i]'hi) mR0)
    (hFail : ∀ (i : Nat) (hi : i < bspNodes.length),
      ¬ Bsp3DNodeWf bspNodes.length i (bspNodes[i]'hi) → Q (3#64, ()) m)
    (hk : Bsp3DFlatWf bspNodes → wp Γ Q X k m) :
    let ldF (iv off : BitVec 64) (kf : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 16, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var iv, Arg.imm 64, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) kf
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun J1 => Blocks.cons (fun pi =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var pi.fst, Arg.var (BitVec.ofNat 64 bspNodes.length), ()) }
            fun cL =>
          Expr.jnz (Arg.var cL.fst)
            (ldF pi.fst 32 fun il => ldF pi.fst 40 fun sol =>
             ldF pi.fst 48 fun cn => ldF pi.fst 56 fun cp =>
             Expr.group (sig := [[]])
               (fun _ => Blocks.cons (fun _ =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var pi.fst, Arg.imm 1, ()) } fun pN =>
                 Expr.jump J1.fst (Arg.var pN.fst, ())) Blocks.nil)
               (fun Jw => vkaxCsgBspNodeCheckExpr inPtr pi.fst
                 (BitVec.ofNat 64 bspNodes.length) il sol cn cp Jw.fst))
            k) Blocks.nil)
        (fun J1 => Expr.jump J1.fst (Arg.imm 0, ()))) m := by
  dsimp only
  floop_inv
    (inv := fun (i, ()) ml => m = ml ∧ i.toNat ≤ bspNodes.length ∧
      ∀ (j : Nat) (hj : j < bspNodes.length), j < i.toNat →
        Bsp3DNodeWf bspNodes.length j (bspNodes[j]'hj))
    (μ := fun (i, ()) => bspNodes.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    exact ⟨rfl, by rw [h0n]; exact Nat.zero_le _, fun _ _ hj => by rw [h0n] at hj; omega⟩
  rename_i J1 hIH1 hi1Le hWfPrev
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega), wp_jnz]
  refine ⟨fun hLt1 => ?_, fun hGe1 => ?_⟩
  · dsimp only [Arg.val] at hLt1; rw [decide_eq_true_iff] at hLt1
    have hiM := vkax_bv64_mul_stride_var i 64 (by decide)
    let nd := bspNodes[i.toNat]'hLt1
    rcases hBspArr i.toNat hLt1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, lil0, lso0, lcn0, lcp0⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBsp)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM,
        show (bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 32 : BitVec 64) =
          bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 32#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lil0)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBsp)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM,
        show (bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 40 : BitVec 64) =
          bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 40#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lso0)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBsp)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM,
        show (bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 48 : BitVec 64) =
          bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 48#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lcn0)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBsp)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM,
        show (bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 56 : BitVec 64) =
          bspPtr + BitVec.ofNat 64 (64 * i.toNat) + 56#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lcp0)
    apply wp_join_group (ts := [])
      (P := fun () mW => m = mW ∧ Bsp3DNodeWf bspNodes.length i.toNat nd)
    · rintro _Jw ⟨⟩ _ ⟨rfl, hWfI⟩
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
      rw [wp_jump]; apply hIH1 (i + 1, ()) m (by rw [hi1]; omega)
      refine ⟨rfl, by rw [hi1]; omega, fun j hj hjl => ?_⟩
      rw [hi1] at hjl; by_cases hje : j < i.toNat
      · exact hWfPrev j hj hje
      · have hjEq : j = i.toNat := by omega
        simp only [hjEq]; exact hWfI
    · intro _Jw _hJw
      dsimp only [vkaxCsgBspNodeCheckExpr]
      exact vkax_promote_csg_bsp_node_check_wp hLt1 hNnLe hMem0 lBsp
        (hBspArr i.toNat hLt1) (hFail i.toNat hLt1) (fun hWfI => _hJw () m ⟨rfl, hWfI⟩)
  · dsimp only [Arg.val] at hGe1; rw [decide_eq_false_iff_not] at hGe1
    have hiEq : i.toNat = bspNodes.length := by omega
    exact hk ⟨by omega, by unfold bsp3dMaxCount; omega,
      fun j hj => hWfPrev j hj (hiEq ▸ hj)⟩

@[expose] public def vkaxCsgCanonPlaneExpr (outPtr idx : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let stepLoad (off : BitVec 64) (val : Arg Val i64) (nxt : Expr Val Cont [i64]) :
      Expr Val Cont [i64] :=
    Expr.load i64 (Arg.var outPtr) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var idx, Arg.imm 128, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.imm off, ()) } fun p =>
    Expr.store val (Arg.var p.fst) nxt
  Expr.load i64 (Arg.var outPtr) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var idx, Arg.imm 128, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var idx, ()) } fun t =>
  Expr.store (t := i32) (Arg.var t.fst) (Arg.var p.fst)
  (Expr.load i64 (Arg.var outPtr) fun ld =>
   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var idx, Arg.imm 128, ()) } fun p =>
   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
   Expr.store (t := i32) (Arg.imm (0#32)) (Arg.var p.fst)
   (stepLoad 8 (Arg.imm 1) (stepLoad 16 (Arg.imm 0) (stepLoad 24 (Arg.imm 0)
    (stepLoad 32 (Arg.imm 0) (stepLoad 40 (Arg.imm 1) (stepLoad 48 (Arg.imm 0)
    (stepLoad 56 (Arg.imm 0) (stepLoad 64 (Arg.imm 0) (stepLoad 72 (Arg.imm 1)
    (stepLoad 80 (Arg.imm 0) (stepLoad 88 (Arg.imm 0) (stepLoad 96 (Arg.imm 0)
    (stepLoad 104 (Arg.imm 1) (stepLoad 112 (Arg.imm 0) (stepLoad 120 (Arg.imm 0) k))))))))))))))))

@[expose] public def vkaxCsgNode0Expr (outPtr idx : BitVec 64) (opArg lArg rArg : Arg Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let stepN (off : BitVec 64) (val : Arg Val i64) (nxt : Expr Val Cont [i64]) :
      Expr Val Cont [i64] :=
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var idx, Arg.imm 64, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.imm off, ()) } fun p =>
    Expr.store val (Arg.var p.fst) nxt
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var idx, Arg.imm 64, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
  Expr.store opArg (Arg.var p.fst)
  (stepN 8 lArg (stepN 16 rArg (stepN 24 (Arg.imm 0) (stepN 32 (Arg.imm 0)
   (stepN 40 (Arg.imm 0) (stepN 48 (Arg.imm 0) (stepN 56 (Arg.imm 0) k)))))))

/-! ## 4. Axiom Guards (`#assert_std3`) -/

#assert_std3 vkax_canonPlane_inRange
#assert_std3 vkax_wp_store_canon_plane_at
#assert_std3 vkax_wp_store_csg_node0
#assert_std3 vkax_arrayAt_4
#assert_std3 vkax_arrayAt_5
#assert_std3 vkax_arrayAt_1
#assert_std3 vkax_ite_t
#assert_std3 vkax_ite_f
#assert_std3 vkax_arrayAt_append_list
#assert_std3 vkax_promote_csg_restore
#assert_std3 vkax_range_step_map
#assert_std3 vkax_range_step_flatMap
#assert_std3 vkax_promoteBspStepNodes_len
#assert_std3 vkax_promoteBsp_flatMap_len
#assert_std3 vkax_frame_eq_bspNode
#assert_std3 vkax_frame_eq_polyVert
#assert_std3 vkax_bv64_eq_iff_nat
#assert_std3 vkax_bv64_eq_1_iff
#assert_std3 vkax_bv64_eq_0_iff
#assert_std3 vkax_buildPlaneFrame_with_orig
#assert_std3 vkax_promote_csg_opt_verts_wp
#assert_std3 vkax_promote_csg_bsp_node_check_wp
#assert_std3 vkax_promote_csg_epilogue_wp
#assert_std3 vkax_promote_csg_loop1_wp

end LeanQbe.T.Examples.BRep.Proofs

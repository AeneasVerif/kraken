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
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcelBase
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

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

/-!
# Stage V3 Layer 4 Stage-1 DCEL Producer WP Proofs (`VKernelCurvedSsiDcelWp`, `2` Fns)

Proves 100% Tier-1 full functional `byteSem` WP specifications for Stage 1 of the 2D algebraic
DCEL arrangement producer:
- `brep_vkssi_dcel_init_twins_wp` (fn 20a: exact `VkSsiStage1TwinsOk` / `vkSsiInitHes`)
- `brep_vkssi_dcel_build_twins_stars_wp` (fn 20b: exact `VkSsiUnwiredTwinsOk`,
  `VkSsiPreStarsOk` bijection, dense `comp_map`, and `Dcel2DEulerModel`)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

private theorem dc_ne_f {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = false) :
    a = b := Classical.byContradiction (of_decide_eq_false h)

private theorem dc_ne_t {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = true) :
    a ≠ b := of_decide_eq_true h

private theorem dc_eq_f {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = false) :
    a ≠ b := of_decide_eq_false h

private theorem dc_eq_t {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = true) :
    a = b := of_decide_eq_true h

private theorem dc_uge_f {a b : BitVec 64} (h : (CmpOp.uge.evalBits a b, ()).fst = false) :
    a.toNat < b.toNat := by
  simp only [CmpOp.evalBits] at h
  have h1 : ¬ (b ≤ a) := fun hle => by
    have h2 : b.ule a = true := BitVec.ule_iff_le.mpr hle
    rw [h2] at h; cases h
  rw [BitVec.le_def] at h1; omega

private theorem dc_ugt_f {a b : BitVec 64} (h : (CmpOp.ugt.evalBits a b, ()).fst = false) :
    a.toNat ≤ b.toNat := vkSsi_ugt_false h

private theorem dc_ult_t {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = true) :
    a.toNat < b.toNat := vkSsi_ult_true h

private theorem dc_ult_f {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = false) :
    b.toNat ≤ a.toNat := vkSsi_ult_false h

private theorem vkSsi_wp_cmp_guard {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {op : CmpOp} {a b : Arg Val i64} {k : Expr Val Cont [i64]}
    (hFail : Q (3#64, ()) m)
    (hk : (op.evalBits a.val b.val, ()).fst = false → wp Γ Q X k m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool rfl,
                          args := (a, b, ()) }
      fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (rs := [i64]) (Arg.imm 3, ())) k) m := by
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _; apply vkSsi_wp_ret1; exact hFail
  · exact hk

private theorem dc_zero_lt_u32 : (0 : Nat) < 2 ^ 32 := by decide
private theorem dc_zero_lt_u64 : (0 : Nat) < 2 ^ 64 := by decide

private theorem dc_getD_set_self {α : Type} [Inhabited α] {ls : List α} {idx : Nat} {v : α}
    (h : idx < ls.length) : (ls.set idx v).getD idx default = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [h]), Option.getD_some,
    List.getElem_set_self]

private theorem dc_getD_set_ne {α : Type} [Inhabited α] {ls : List α} {idx k : Nat} {v : α}
    (hk : k < ls.length) (hne : k ≠ idx) : (ls.set idx v).getD k default = ls.getD k default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
    List.getElem_set_ne (Ne.symm hne), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.getD_some]

/-! ## 1. Pure Stage-1 Degree, Prefix-Sum, & Star-Scatter Combinatorial Helpers -/

private theorem vkSsi_vertDeg_append (l1 l2 : List VkSsiArcModel) (v : Nat) :
    vkSsiVertDegOfArcs (l1 ++ l2) v = vkSsiVertDegOfArcs l1 v + vkSsiVertDegOfArcs l2 v := by
  have hgen : ∀ (xs : List VkSsiArcModel) (init : Nat),
      xs.foldl (fun acc a =>
        acc + (if a.vLoId = v then 1 else 0) + (if a.vHiId = v then 1 else 0)) init =
      init + vkSsiVertDegOfArcs xs v := by
    intro xs; induction xs with
    | nil => intro init; simp [vkSsiVertDegOfArcs]
    | cons a t ih =>
      intro init; unfold vkSsiVertDegOfArcs
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih, ih]; omega
  unfold vkSsiVertDegOfArcs; rw [List.foldl_append]; exact hgen l2 _

private theorem vkSsi_vertDeg_take_succ (arcs : List VkSsiArcModel) {a : Nat}
    (ha : a < arcs.length) (v : Nat) :
    vkSsiVertDegOfArcs (arcs.take (a + 1)) v =
      vkSsiVertDegOfArcs (arcs.take a) v +
        (if (arcs[a]'ha).vLoId = v then 1 else 0) +
        (if (arcs[a]'ha).vHiId = v then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem ha, vkSsi_vertDeg_append]
  simp [vkSsiVertDegOfArcs]; omega

private theorem vkSsi_vertDeg_le_twice (arcs : List VkSsiArcModel) (v : Nat) :
    vkSsiVertDegOfArcs arcs v ≤ 2 * arcs.length := by
  induction arcs with
  | nil => simp [vkSsiVertDegOfArcs]
  | cons a t ih =>
    have h1 : a :: t = [a] ++ t := rfl
    rw [h1, vkSsi_vertDeg_append, List.length_append, List.length_singleton]
    have h2 : vkSsiVertDegOfArcs [a] v ≤ 2 := by
      unfold vkSsiVertDegOfArcs; simp only [List.foldl_cons, List.foldl_nil]
      split <;> split <;> omega
    omega

private theorem vkSsi_vertDeg_take_le (arcs : List VkSsiArcModel) (a v : Nat) :
    vkSsiVertDegOfArcs (arcs.take a) v ≤ vkSsiVertDegOfArcs arcs v := by
  have h : arcs = arcs.take a ++ arcs.drop a := (List.take_append_drop a arcs).symm
  conv => rhs; rw [h]
  rw [vkSsi_vertDeg_append]; omega

private theorem vkSsi_list_eq_initHes {arcs : List VkSsiArcModel} {hes : List Dcel2DHeModel}
    (hlen : hes.length = 2 * arcs.length)
    (hFor : ∀ (a : Nat) (ha : a < arcs.length),
      hes.getD (2 * a) default = vkSsiInitHeFwd (arcs[a]'ha) a ∧
      hes.getD (2 * a + 1) default = vkSsiInitHeBwd (arcs[a]'ha) a) :
    hes = vkSsiInitHes arcs := by
  apply List.ext_getElem (by rw [hlen, vkSsiInitHes_length])
  intro e he1 he2
  have ha : e / 2 < arcs.length := by omega
  have hGet : arcs.getD (e / 2) default = arcs[e / 2]'ha := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  rw [vkSsiInitHes_getElem arcs he2, hGet]
  have hE : hes[e]'he1 = hes.getD e default := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he1, Option.getD_some]
  rw [hE]
  by_cases h0 : e % 2 = 0
  · simp only [h0, ↓reduceIte]
    have hEq : e = 2 * (e / 2) := by omega
    conv => lhs; rw [hEq]
    exact (hFor (e / 2) ha).1
  · simp only [h0, ↓reduceIte]
    have hEq : e = 2 * (e / 2) + 1 := by omega
    conv => lhs; rw [hEq]
    exact (hFor (e / 2) ha).2

private theorem vkSsi_wp_write_he8 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} (hesPtr aPtr : BitVec 64) {idxBv aBv vFromBv vToBv twBv : BitVec 64}
    {hflBv : BitVec 32} {hes : List Dcel2DHeModel} {arcs : List VkSsiArcModel} {heCap : Nat}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hIdx : idxBv.toNat < hes.length) (ha : aBv.toNat < arcs.length)
    (hVf : vFromBv.toNat < 2 ^ 32) (hVt : vToBv.toNat < 2 ^ 32) (hTw : twBv.toNat < 2 ^ 32)
    (hRoA : VkSsiArcRoArrayAt aPtr arcs mR)
    (hm : (VkSsiDcelHeArrayAt hesPtr hes heCap ⋆ Eq mR ⋆ F) m)
    (hk : ∀ m',
      (VkSsiDcelHeArrayAt hesPtr (hes.set idxBv.toNat
        ⟨vFromBv.toNat, vToBv.toNat, twBv.toNat, 0, 0, 0,
         (arcs[aBv.toNat]'ha).curveId % 2 ^ 32, hflBv⟩) heCap ⋆ Eq mR ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var idxBv, Arg.imm 32, ()) } fun p0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hesPtr, Arg.var p0.fst, ()) } fun b0 =>
       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                   args := (Arg.var vFromBv, ()) } fun t0 =>
       Expr.store (Arg.var t0.fst) (Arg.var b0.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var idxBv, Arg.imm 32, ()) } fun p1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var hesPtr, Arg.var p1.fst, ()) } fun b1 =>
         Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                     args := (Arg.var vToBv, ()) } fun t1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var b1.fst, Arg.imm 4, ()) } fun o1 =>
         Expr.store (Arg.var t1.fst) (Arg.var o1.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var idxBv, Arg.imm 32, ()) } fun p2 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hesPtr, Arg.var p2.fst, ()) } fun b2 =>
           Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                       args := (Arg.var twBv, ()) } fun t2 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var b2.fst, Arg.imm 8, ()) } fun o2 =>
           Expr.store (Arg.var t2.fst) (Arg.var o2.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var idxBv, Arg.imm 32, ()) } fun p3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var hesPtr, Arg.var p3.fst, ()) } fun b3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var b3.fst, Arg.imm 12, ()) } fun o3 =>
             Expr.store (t := i32) (Arg.imm 0) (Arg.var o3.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var idxBv, Arg.imm 32, ()) } fun p4 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var hesPtr, Arg.var p4.fst, ()) } fun b4 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var b4.fst, Arg.imm 16, ()) } fun o4 =>
               Expr.store (t := i32) (Arg.imm 0) (Arg.var o4.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var idxBv, Arg.imm 32, ()) } fun p5 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var hesPtr, Arg.var p5.fst, ()) } fun b5 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var b5.fst, Arg.imm 20, ()) } fun o5 =>
                 Expr.store (t := i32) (Arg.imm 0) (Arg.var o5.fst)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var idxBv, Arg.imm 32, ()) } fun p6 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var hesPtr, Arg.var p6.fst, ()) } fun b6 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var aBv, Arg.imm 128, ()) } fun pa =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var aPtr, Arg.var pa.fst, ()) } fun ba =>
                   Expr.load i64 (Arg.var ba.fst) fun cid =>
                   Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                               args := (Arg.var cid, ()) } fun t6 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var b6.fst, Arg.imm 24, ()) } fun o6 =>
                   Expr.store (Arg.var t6.fst) (Arg.var o6.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var idxBv, Arg.imm 32, ()) } fun p7 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var hesPtr, Arg.var p7.fst, ()) } fun b7 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var b7.fst, Arg.imm 28, ()) } fun o7 =>
                     Expr.store (t := i32) (Arg.var hflBv) (Arg.var o7.fst) k)))))))) m := by
  have hm0 : (VkSsiDcelHeArrayAt hesPtr hes heCap ⋆ (Eq mR ⋆ F)) m := fperm% hm
  obtain ⟨_, _, _, _, ⟨hlen, hcap, hIn, _⟩, _⟩ := sep_iff.mp hm0
  have hOld := hIn _ (List.getElem_mem hIdx)
  have hTr0 : BitVec.setWidth 32 vFromBv = BitVec.ofNat 32 vFromBv.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hVf]
  have hTr1 : BitVec.setWidth 32 vToBv = BitVec.ofNat 32 vToBv.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hVt]
  have hTr2 : BitVec.setWidth 32 twBv = BitVec.ofNat 32 twBv.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hTw]
  have hCid64 := (hRoA.2 aBv.toNat ha).1
  have hTr6 : BitVec.setWidth 32 (BitVec.ofNat 64 (arcs[aBv.toNat]'ha).curveId) =
      BitVec.ofNat 32 ((arcs[aBv.toNat]'ha).curveId % 2 ^ 32) :=
    vkSsi_dcel_trunc_ofNat64 hCid64
  let o := hes[idxBv.toNat]'hIdx
  let cid := (arcs[aBv.toNat]'ha).curveId % 2 ^ 32
  have hCid32 : cid < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let h0 : Dcel2DHeModel :=
    ⟨vFromBv.toNat, o.vTo, o.twin, o.next, o.prev, o.faceId, o.curveId, o.flags⟩
  let h1 : Dcel2DHeModel :=
    ⟨vFromBv.toNat, vToBv.toNat, o.twin, o.next, o.prev, o.faceId, o.curveId, o.flags⟩
  let h2 : Dcel2DHeModel :=
    ⟨vFromBv.toNat, vToBv.toNat, twBv.toNat, o.next, o.prev, o.faceId, o.curveId, o.flags⟩
  let h3 : Dcel2DHeModel :=
    ⟨vFromBv.toNat, vToBv.toNat, twBv.toNat, 0, o.prev, o.faceId, o.curveId, o.flags⟩
  let h4 : Dcel2DHeModel :=
    ⟨vFromBv.toNat, vToBv.toNat, twBv.toNat, 0, 0, o.faceId, o.curveId, o.flags⟩
  let h5 : Dcel2DHeModel := ⟨vFromBv.toNat, vToBv.toNat, twBv.toNat, 0, 0, 0, o.curveId, o.flags⟩
  let h6 : Dcel2DHeModel := ⟨vFromBv.toNat, vToBv.toNat, twBv.toNat, 0, 0, 0, cid, o.flags⟩
  let h7 : Dcel2DHeModel := ⟨vFromBv.toNat, vToBv.toNat, twBv.toNat, 0, 0, 0, cid, hflBv⟩
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_he_fld0 hesPtr h0 hIdx ⟨hVf, hOld.2⟩
    (by dsimp [Arg.val, vkSsiDcelHeU32s, h0, o]; rw [hTr0]) hm0; intro m1 hm1
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_he_fld hesPtr (fld := 1) h1 rfl (by decide) (by simp [hIdx])
    ⟨hVf, hVt, hOld.2.2⟩
    (by rw [List.getElem_set_self]; dsimp [Arg.val, vkSsiDcelHeU32s, h1, h0]; rw [hTr1]) hm1
  intro m2 hm2; rw [List.set_set] at hm2
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_he_fld hesPtr (fld := 2) h2 rfl (by decide) (by simp [hIdx])
    ⟨hVf, hVt, hTw, hOld.2.2.2⟩
    (by rw [List.getElem_set_self]; dsimp [Arg.val, vkSsiDcelHeU32s, h2, h1]; rw [hTr2]) hm2
  intro m3 hm3; rw [List.set_set] at hm3
  apply vkSsi_wp_store_he_idx hesPtr (fld := 3) h3 rfl (by decide) (by simp [hIdx])
    ⟨hVf, hVt, hTw, dc_zero_lt_u32, hOld.2.2.2.2⟩
    (by rw [List.getElem_set_self]; rfl) hm3; intro m4 hm4
  rw [List.set_set] at hm4
  apply vkSsi_wp_store_he_idx hesPtr (fld := 4) h4 rfl (by decide) (by simp [hIdx])
    ⟨hVf, hVt, hTw, dc_zero_lt_u32, dc_zero_lt_u32, hOld.2.2.2.2.2⟩
    (by rw [List.getElem_set_self]; rfl) hm4; intro m5 hm5
  rw [List.set_set] at hm5
  apply vkSsi_wp_store_he_idx hesPtr (fld := 5) h5 rfl (by decide) (by simp [hIdx])
    ⟨hVf, hVt, hTw, dc_zero_lt_u32, dc_zero_lt_u32, dc_zero_lt_u32, hOld.2.2.2.2.2.2⟩
    (by rw [List.getElem_set_self]; rfl) hm5; intro m6 hm6
  rw [List.set_set] at hm6
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap
  apply vkSsi_wp_load_arc_0 ha hRoA (fperm% hm6)
  apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_he_fld hesPtr (fld := 6) h6 rfl (by decide) (by simp [hIdx])
    ⟨hVf, hVt, hTw, dc_zero_lt_u32, dc_zero_lt_u32, dc_zero_lt_u32, hCid32⟩
    (by rw [List.getElem_set_self]; dsimp [Arg.val, vkSsiDcelHeU32s, h6, h5, cid]; rw [hTr6]) hm6
  intro m7 hm7; rw [List.set_set] at hm7
  apply vkSsi_wp_store_he_idx hesPtr (fld := 7) h7 rfl (by decide) (by simp [hIdx])
    ⟨hVf, hVt, hTw, dc_zero_lt_u32, dc_zero_lt_u32, dc_zero_lt_u32, hCid32⟩
    (by rw [List.getElem_set_self]; rfl) hm7; intro m8 hm8
  rw [List.set_set] at hm8
  exact hk m8 (fperm% hm8)

private def VkSsiInitPack (outPtr euPtr hesPtr cycPtr starsPtr facPtr
    scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
    (heCap cycCap faceCap vCap hCap : Nat) (hes : List Dcel2DHeModel)
    (deg uf cm : List Nat) (mR : Mem 64) : Mem 64 → Prop :=
  VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
  VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
  VkSsiDcelHeArrayAt hesPtr hes heCap ⋆ VkSsiU64CapArrayAt degPtr deg vCap ⋆
  VkSsiU64CapArrayAt ufPtr uf vCap ⋆ VkSsiU64CapArrayAt cmPtr cm vCap ⋆ Eq mR

private def VkSsiBuildPack (outPtr euPtr hesPtr cycPtr starsPtr facPtr
    scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
    (heCap cycCap faceCap vCap hCap : Nat) (hes : List Dcel2DHeModel)
    (stars : List Dcel2DStarEntryModel) (deg off uf cm : List Nat) (mR : Mem 64) : Mem 64 → Prop :=
  VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
  VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
  VkSsiWordSlots euPtr 8 ⋆ VkSsiDcelHeArrayAt hesPtr hes heCap ⋆
  VkSsiDcelStarArrayAt starsPtr stars heCap ⋆ VkSsiU64CapArrayAt degPtr deg vCap ⋆
  VkSsiU64CapArrayAt offPtr off vCap ⋆ VkSsiU64CapArrayAt ufPtr uf vCap ⋆
  VkSsiU64CapArrayAt cmPtr cm vCap ⋆ Eq mR

private theorem vkSsi_init_twins_step_inv {verts : List VkSsiVert2Model}
    {arcs : List VkSsiArcModel} {hesA : List Dcel2DHeModel} {degA : List Nat}
    {aBv : BitVec 64} (ha : aBv.toNat < arcs.length)
    (hhesAL : hesA.length = 2 * arcs.length) (hdegAL : degA.length = verts.length)
    (hArcValid : VkSsiArcGeomValid verts (arcs[aBv.toNat]'ha))
    (hAInv : ∀ (k : Nat) (_hk : k < aBv.toNat) (hkl : k < arcs.length),
      VkSsiArcGeomValid verts (arcs[k]'hkl) ∧
      hesA.getD (2 * k) default = vkSsiInitHeFwd (arcs[k]'hkl) k ∧
      hesA.getD (2 * k + 1) default = vkSsiInitHeBwd (arcs[k]'hkl) k)
    (hDegInv : ∀ v, v < verts.length → degA.getD v 0 = vkSsiVertDegOfArcs (arcs.take aBv.toNat) v)
    (hvloTo : (BitVec.ofNat 64 (arcs[aBv.toNat]'ha).vLoId).toNat = (arcs[aBv.toNat]'ha).vLoId)
    (hvhiTo : (BitVec.ofNat 64 (arcs[aBv.toNat]'ha).vHiId).toNat = (arcs[aBv.toNat]'ha).vHiId)
    (hHf : (aBv * (2 : BitVec 64)).toNat = 2 * aBv.toNat)
    (hHb : (aBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat = 2 * aBv.toNat + 1)
    (hDegLoLt : degA.getD (arcs[aBv.toNat]'ha).vLoId 0 < 2 ^ 64 - 1)
    (hDegHiLt : degA.getD (arcs[aBv.toNat]'ha).vHiId 0 < 2 ^ 64 - 1) :
    let arc := arcs[aBv.toNat]'ha
    let hesNext := (hesA.set (aBv * (2 : BitVec 64)).toNat
      ⟨(BitVec.ofNat 64 arc.vLoId).toNat, (BitVec.ofNat 64 arc.vHiId).toNat,
       (aBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat, 0, 0, 0,
       arc.curveId % 2 ^ 32, vkSsiInitHeFlags arc⟩).set
      (aBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat
      ⟨(BitVec.ofNat 64 arc.vHiId).toNat, (BitVec.ofNat 64 arc.vLoId).toNat,
       (aBv * (2 : BitVec 64)).toNat, 0, 0, 0, arc.curveId % 2 ^ 32, vkSsiInitHeFlags arc⟩
    let degLo := degA.set (BitVec.ofNat 64 arc.vLoId).toNat
      (BitVec.ofNat 64 (degA.getD (BitVec.ofNat 64 arc.vLoId).toNat 0) + (1 : BitVec 64)).toNat
    let degNext := degLo.set (BitVec.ofNat 64 arc.vHiId).toNat
      (BitVec.ofNat 64 (degLo.getD (BitVec.ofNat 64 arc.vHiId).toNat 0) + (1 : BitVec 64)).toNat
    (∀ (k : Nat) (_hk : k < aBv.toNat + 1) (hkl : k < arcs.length),
      VkSsiArcGeomValid verts (arcs[k]'hkl) ∧
      hesNext.getD (2 * k) default = vkSsiInitHeFwd (arcs[k]'hkl) k ∧
      hesNext.getD (2 * k + 1) default = vkSsiInitHeBwd (arcs[k]'hkl) k) ∧
    (∀ v, v < verts.length →
      degNext.getD v 0 = vkSsiVertDegOfArcs (arcs.take (aBv.toNat + 1)) v) := by
  dsimp only; refine ⟨fun k _hk hkl => ?_, fun v hv => ?_⟩
  · by_cases hka : k = aBv.toNat
    · subst hka; refine ⟨hArcValid, ?_, ?_⟩
      · rw [hHf, hHb, hvloTo, hvhiTo,
          dc_getD_set_ne (by rw [List.length_set, hhesAL]; omega) (by omega),
          dc_getD_set_self (by omega)]; rfl
      · rw [hHf, hHb, hvloTo, hvhiTo,
          dc_getD_set_self (by rw [List.length_set, hhesAL]; omega)]; rfl
    · have hp := hAInv k (by omega) hkl; refine ⟨hp.1, ?_, ?_⟩
      · rw [hHf, hHb, dc_getD_set_ne (by rw [List.length_set, hhesAL]; omega) (by omega),
          dc_getD_set_ne (by omega) (by omega)]; exact hp.2.1
      · rw [hHf, hHb, dc_getD_set_ne (by rw [List.length_set, hhesAL]; omega) (by omega),
          dc_getD_set_ne (by omega) (by omega)]; exact hp.2.2
  · have hvloLt := hArcValid.1; have hvhiLt := hArcValid.2.1; have hVloNeVhi := hArcValid.2.2.1
    rw [vkSsi_vertDeg_take_succ arcs ha v, ← hDegInv v hv, hvloTo, hvhiTo]
    have hAddLo : (BitVec.ofNat 64 (degA.getD (arcs[aBv.toNat]'ha).vLoId 0) +
        (1 : BitVec 64)).toNat = degA.getD (arcs[aBv.toNat]'ha).vLoId 0 + 1 := by
      rw [show (1 : BitVec 64) = 1#64 from rfl,
        vkSsi_bv64_add1_toNat (by rw [vkSsi_bv64_ofNat_toNat (by omega)]; omega),
        vkSsi_bv64_ofNat_toNat (by omega)]
    have hHiOld : (degA.set (arcs[aBv.toNat]'ha).vLoId
        (degA.getD (arcs[aBv.toNat]'ha).vLoId 0 + 1)).getD (arcs[aBv.toNat]'ha).vHiId 0 =
        degA.getD (arcs[aBv.toNat]'ha).vHiId 0 :=
      vkSsi_list_getD_set_ne (by omega) (Ne.symm hVloNeVhi)
    have hAddHi : (BitVec.ofNat 64 (degA.getD (arcs[aBv.toNat]'ha).vHiId 0) +
        (1 : BitVec 64)).toNat = degA.getD (arcs[aBv.toNat]'ha).vHiId 0 + 1 := by
      rw [show (1 : BitVec 64) = 1#64 from rfl,
        vkSsi_bv64_add1_toNat (by rw [vkSsi_bv64_ofNat_toNat (by omega)]; omega),
        vkSsi_bv64_ofNat_toNat (by omega)]
    rw [hAddLo, hHiOld, hAddHi]
    by_cases h1 : (arcs[aBv.toNat]'ha).vHiId = v
    · subst h1
      rw [vkSsi_list_getD_set_self (by rw [List.length_set, hdegAL]; exact hvhiLt)]
      simp [hVloNeVhi]
    · rw [vkSsi_list_getD_set_ne (by rw [List.length_set, hdegAL]; exact hv) (Ne.symm h1)]
      by_cases h2 : (arcs[aBv.toNat]'ha).vLoId = v
      · subst h2; rw [vkSsi_list_getD_set_self (by omega)]; simp [h1]
      · rw [vkSsi_list_getD_set_ne (by omega) (Ne.symm h2)]; simp [h1, h2]

private theorem vkSsi_ufFindAux_fuel_irrel {parent : List Nat} {nv : Nat}
    (hf : VkSsiUfForest parent nv) :
    ∀ cur, cur < nv → ∀ f1 f2, cur < f1 → cur < f2 →
      vkSsiUfFindAux parent nv f1 cur = vkSsiUfFindAux parent nv f2 cur := by
  intro cur
  refine Nat.strongRecOn (motive := fun c => c < nv → ∀ f1 f2, c < f1 → c < f2 →
    vkSsiUfFindAux parent nv f1 c = vkSsiUfFindAux parent nv f2 c) cur fun cur ih => ?_
  intro hcur f1 f2 hf1 hf2
  cases f1 with
  | zero => omega
  | succ k1 =>
    cases f2 with
    | zero => omega
    | succ k2 =>
      unfold vkSsiUfFindAux; dsimp only
      have hle := hf.2 cur hcur
      by_cases hstop : parent.getD cur nv = cur ∨ nv ≤ parent.getD cur nv
      · simp only [hstop, ↓reduceIte]
      · simp only [hstop, ↓reduceIte]
        exact ih (parent.getD cur nv) (by omega) (by omega) k1 k2 (by omega) (by omega)

private theorem vkSsi_ufRoot_step {parent : List Nat} {nv x : Nat}
    (hf : VkSsiUfForest parent nv) (hx : x < nv) :
    vkSsiUfRoot parent nv x =
      if parent.getD x nv = x then x else vkSsiUfRoot parent nv (parent.getD x nv) := by
  have hle := hf.2 x hx
  unfold vkSsiUfRoot
  simp only [show ¬ nv ≤ x by omega, ↓reduceIte]
  cases hnv : nv with
  | zero => omega
  | succ k =>
    rw [hnv] at hle hx
    unfold vkSsiUfFindAux; dsimp only
    by_cases hEq : parent.getD x (k + 1) = x
    · simp only [hEq, true_or, ↓reduceIte]
    · have hLt : parent.getD x (k + 1) < x := by omega
      simp only [hEq, show ¬ k + 1 ≤ parent.getD x (k + 1) by omega, or_self, ↓reduceIte]
      have hfk : VkSsiUfForest parent (k + 1) := by rwa [← hnv]
      exact vkSsi_ufFindAux_fuel_irrel hfk (parent.getD x (k + 1)) (by omega) k (k + 1)
        (by omega) (by omega)

private theorem vkSsi_ufRoot_set_root' {uf : List Nat} {nv ru rv : Nat}
    (hf : VkSsiUfForest uf nv) (hL : uf.length = nv) (hru : ru < nv) (hrv : rv < nv)
    (hlt : ru < rv) (hfixU : uf.getD ru nv = ru) (hfixV : uf.getD rv nv = rv) :
    ∀ x, x < nv →
      vkSsiUfRoot (uf.set rv ru) nv x =
        if vkSsiUfRoot uf nv x = rv then ru else vkSsiUfRoot uf nv x := by
  have hf' : VkSsiUfForest (uf.set rv ru) nv := vkSsiUfForest_link hf hru hrv hlt
  have hGetSet : ∀ y, y < nv → (uf.set rv ru).getD y nv = if y = rv then ru else uf.getD y nv := by
    intro y hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hL]; exact hy),
      Option.getD_some]
    by_cases h : y = rv
    · subst h; simp [List.getElem_set_self]
    · simp only [h, ↓reduceIte, List.getElem_set_ne (Ne.symm h)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  intro x
  refine Nat.strongRecOn (motive := fun c => c < nv →
    vkSsiUfRoot (uf.set rv ru) nv c =
      if vkSsiUfRoot uf nv c = rv then ru else vkSsiUfRoot uf nv c) x fun x ih => ?_
  intro hx
  rw [vkSsi_ufRoot_step hf' hx, vkSsi_ufRoot_step hf hx, hGetSet x hx]
  by_cases hxr : x = rv
  · subst hxr
    have hNe : ¬ ru = x := by omega
    simp only [↓reduceIte, hfixV]
    rw [vkSsi_ufRoot_step hf' hru, hGetSet ru hru]
    simp only [hNe, ↓reduceIte, hfixU]
  · simp only [hxr, ↓reduceIte]
    by_cases hfixX : uf.getD x nv = x
    · simp only [hfixX, ↓reduceIte, hxr]
    · simp only [hfixX, ↓reduceIte]
      have hle := hf.2 x hx
      exact ih (uf.getD x nv) (by omega) (by omega)

private theorem vkSsi_ufUnion_props {uf : List Nat} {nv u v : Nat}
    (hf : VkSsiUfForest uf nv) (hL : uf.length = nv) (hu : u < nv) (hv : v < nv) :
    let uf' := vkSsiUfUnion uf nv u v
    uf'.length = nv ∧ VkSsiUfForest uf' nv ∧
    vkSsiUfRoot uf' nv u = vkSsiUfRoot uf' nv v ∧
    (∀ x y, x < nv → y < nv → vkSsiUfRoot uf nv x = vkSsiUfRoot uf nv y →
      vkSsiUfRoot uf' nv x = vkSsiUfRoot uf' nv y) := by
  obtain ⟨hruLt, hruFix, _⟩ := vkSsiUfRoot_fix_of_forest hf hu
  obtain ⟨hrvLt, hrvFix, _⟩ := vkSsiUfRoot_fix_of_forest hf hv
  dsimp only [vkSsiUfUnion]
  by_cases heq : vkSsiUfRoot uf nv u = vkSsiUfRoot uf nv v
  · simp only [heq, ↓reduceIte]; exact ⟨hL, hf, trivial, fun _ _ _ _ h => h⟩
  · simp only [heq, ↓reduceIte]
    by_cases hlt : vkSsiUfRoot uf nv u < vkSsiUfRoot uf nv v
    · simp only [hlt, ↓reduceIte]
      have hR := vkSsi_ufRoot_set_root' hf hL hruLt hrvLt hlt hruFix hrvFix
      refine ⟨by simp [hL], vkSsiUfForest_link hf hruLt hrvLt hlt, ?_, fun x y hx hy hxy => ?_⟩
      · rw [hR u hu, hR v hv]; simp [heq]
      · rw [hR x hx, hR y hy, hxy]
    · simp only [hlt, ↓reduceIte]
      have hgt : vkSsiUfRoot uf nv v < vkSsiUfRoot uf nv u := by omega
      have hR := vkSsi_ufRoot_set_root' hf hL hrvLt hruLt hgt hrvFix hruFix
      refine ⟨by simp [hL], vkSsiUfForest_link hf hrvLt hruLt hgt, ?_, fun x y hx hy hxy => ?_⟩
      · rw [hR u hu, hR v hv]; simp [Ne.symm heq]
      · rw [hR x hx, hR y hy, hxy]

private theorem vkSsi_ufOfArcs_take_succ (nv : Nat) (arcs : List VkSsiArcModel) {a : Nat}
    (ha : a < arcs.length) :
    vkSsiUfOfArcs nv (arcs.take (a + 1)) =
      vkSsiUfUnion (vkSsiUfOfArcs nv (arcs.take a)) nv (arcs[a]'ha).vLoId (arcs[a]'ha).vHiId := by
  unfold vkSsiUfOfArcs
  rw [List.take_succ_eq_append_getElem ha, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkSsi_ufOfArcs_eq_root {nv : Nat} {arcs : List VkSsiArcModel}
    (hBnd : ∀ (a : Nat) (ha : a < arcs.length),
      (arcs[a]'ha).vLoId < nv ∧ (arcs[a]'ha).vHiId < nv) :
    (vkSsiUfOfArcs nv arcs).length = nv ∧ VkSsiUfForest (vkSsiUfOfArcs nv arcs) nv ∧
    ∀ (a : Nat) (ha : a < arcs.length),
      vkSsiUfRoot (vkSsiUfOfArcs nv arcs) nv (arcs[a]'ha).vLoId =
        vkSsiUfRoot (vkSsiUfOfArcs nv arcs) nv (arcs[a]'ha).vHiId := by
  have haux : ∀ k, k ≤ arcs.length →
      let uf := vkSsiUfOfArcs nv (arcs.take k)
      uf.length = nv ∧ VkSsiUfForest uf nv ∧
      ∀ (a : Nat) (ha : a < k) (hal : a < arcs.length),
        vkSsiUfRoot uf nv (arcs[a]'hal).vLoId = vkSsiUfRoot uf nv (arcs[a]'hal).vHiId := by
    intro k; induction k with
    | zero =>
      intro _; dsimp only [vkSsiUfOfArcs, List.take_zero, List.foldl_nil]
      refine ⟨List.length_range, ⟨by simp, fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi),
          Option.getD_some, List.getElem_range]; exact Nat.le_refl _⟩, fun _ ha => by simp at ha⟩
    | succ m ih =>
      intro hle
      obtain ⟨hL, hF, hPrev⟩ := ih (by omega)
      have hm : m < arcs.length := by omega
      have hSt := vkSsi_ufUnion_props hF hL (hBnd m hm).1 (hBnd m hm).2
      dsimp only; rw [vkSsi_ufOfArcs_take_succ nv arcs hm]
      refine ⟨hSt.1, hSt.2.1, fun a ha hal => ?_⟩
      by_cases ham : a = m
      · subst ham; exact hSt.2.2.1
      · exact hSt.2.2.2 _ _ (hBnd a hal).1 (hBnd a hal).2 (hPrev a (by omega) hal)
  have h := haux arcs.length (Nat.le_refl _)
  rw [List.take_length] at h
  exact ⟨h.1, h.2.1, fun a ha => h.2.2 a ha ha⟩

private theorem vkSsi_compMapOfUf_props {uf : List Nat} {nv : Nat}
    (hf : VkSsiUfForest uf nv) :
    let res := vkSsiCompMapOfUf uf nv
    res.1.length = nv ∧
    (∀ u v, u < nv → v < nv →
      (res.1.getD u 0 = res.1.getD v 0 ↔ vkSsiUfRoot uf nv u = vkSsiUfRoot uf nv v)) ∧
    (∀ c, c < res.2 → ∃ v, v < nv ∧ res.1.getD v 0 = c) := by
  have haux : ∀ k, k ≤ nv →
      let st := (List.range k).foldl (vkSsiDenseCompStep uf nv) (List.replicate nv nv, 0)
      let cm := st.1; let nc := st.2
      cm.length = nv ∧ nc ≤ k ∧
      (∀ r, r < nv → uf.getD r nv = r → cm.getD r 0 = nv ∨ cm.getD r 0 < nc) ∧
      (∀ x, x < k →
        let rx := vkSsiUfRoot uf nv x
        cm.getD x 0 = cm.getD rx 0 ∧ cm.getD rx 0 < nc) ∧
      (∀ r1 r2, r1 < nv → r2 < nv → uf.getD r1 nv = r1 → uf.getD r2 nv = r2 →
        cm.getD r1 0 < nc → cm.getD r2 0 < nc → cm.getD r1 0 = cm.getD r2 0 → r1 = r2) ∧
      (∀ c, c < nc → ∃ r, r < nv ∧ uf.getD r nv = r ∧ cm.getD r 0 = c) := by
    intro k; induction k with
    | zero =>
      intro _; dsimp only [List.range_zero, List.foldl_nil]
      refine ⟨List.length_replicate, Nat.le_refl _, fun r hr _ => Or.inl (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hr),
          Option.getD_some, List.getElem_replicate]),
        fun _ h => by simp at h, fun _ _ _ _ _ _ h => by omega, fun _ h => by simp at h⟩
    | succ m ih =>
      intro hle
      obtain ⟨hcmL, hncLe, hRootB, hSeen, hInj, hSurj⟩ := ih (by omega)
      have hm : m < nv := by omega
      obtain ⟨hrLt, hrFix, _⟩ := vkSsiUfRoot_fix_of_forest hf hm
      have hStepEq : (List.range (m + 1)).foldl (vkSsiDenseCompStep uf nv)
          (List.replicate nv nv, 0) =
          vkSsiDenseCompStep uf nv
            ((List.range m).foldl (vkSsiDenseCompStep uf nv) (List.replicate nv nv, 0)) m := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only; rw [hStepEq]
      generalize (List.range m).foldl (vkSsiDenseCompStep uf nv) (List.replicate nv nv, 0) = prev
        at hcmL hncLe hRootB hSeen hInj hSurj ⊢
      rcases prev with ⟨cm, nc⟩
      dsimp only [vkSsiDenseCompStep] at hcmL hncLe hRootB hSeen hInj hSurj ⊢
      generalize hrDef : vkSsiUfRoot uf nv m = r at hrLt hrFix ⊢
      by_cases hNew : cm.getD r 0 = nv
      · simp only [hNew, ↓reduceIte]
        have hcm1L : (cm.set r nc).length = nv := by simp [hcmL]
        have hRval : (cm.set r nc).getD r 0 = nc := vkSsi_list_getD_set_self (by omega)
        rw [hRval]
        have hcm2L : ((cm.set r nc).set m nc).length = nv := by simp [hcm1L]
        have hRootEq : ∀ q, q < nv → uf.getD q nv = q →
            ((cm.set r nc).set m nc).getD q 0 = if q = r then nc else cm.getD q 0 := by
          intro q hq hqFix
          by_cases hqm : q = m
          · subst q
            have hrEqM : r = m := by
              rw [← hrDef, vkSsi_ufRoot_step hf hm, hqFix]; simp only [↓reduceIte]
            rw [vkSsi_list_getD_set_self (by omega), hrEqM]; simp
          · rw [vkSsi_list_getD_set_ne (by omega) hqm]
            by_cases hqr : q = r
            · subst q; simp only [↓reduceIte]; exact vkSsi_list_getD_set_self (by omega)
            · simp only [hqr, ↓reduceIte]; exact vkSsi_list_getD_set_ne (by omega) hqr
        refine ⟨hcm2L, by omega, fun q hq hqFix => ?_, fun x hx => ?_,
          fun r1 r2 h1 h2 hf1 hf2 hb1 hb2 heq => ?_, fun c hc => ?_⟩
        · rw [hRootEq q hq hqFix]; split
          · exact Or.inr (by omega)
          · rcases hRootB q hq hqFix with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
        · by_cases hxm : x = m
          · subst x
            rw [vkSsi_list_getD_set_self (by omega), hrDef, hRootEq r hrLt hrFix]; simp
          · have hlt : x < m := by omega
            obtain ⟨hEqX, hLtX⟩ := hSeen x hlt
            obtain ⟨hrxLt, hrxFix, _⟩ := vkSsiUfRoot_fix_of_forest hf (by omega : x < nv)
            have hrxNeR : vkSsiUfRoot uf nv x ≠ r := fun hc => by rw [hc, hNew] at hLtX; omega
            have hxm' : x ≠ r := fun hc => by subst x; rw [hNew] at hEqX; omega
            rw [vkSsi_list_getD_set_ne (by omega) hxm, vkSsi_list_getD_set_ne (by omega) hxm',
              hRootEq _ hrxLt hrxFix, ite_eq_right (fun h => absurd h hrxNeR)]
            exact ⟨hEqX, by omega⟩
        · rw [hRootEq r1 h1 hf1] at hb1 heq; rw [hRootEq r2 h2 hf2] at hb2 heq
          by_cases h1r : r1 = r <;> by_cases h2r : r2 = r
          · rw [h1r, h2r]
          · simp only [h1r, h2r, ↓reduceIte] at hb1 hb2 heq
            rcases hRootB r2 h2 hf2 with h | h <;> omega
          · simp only [h1r, h2r, ↓reduceIte] at hb1 hb2 heq
            rcases hRootB r1 h1 hf1 with h | h <;> omega
          · simp only [h1r, h2r, ↓reduceIte] at hb1 hb2 heq
            have h1Lt : cm.getD r1 0 < nc := by
              rcases hRootB r1 h1 hf1 with h | h <;> omega
            have h2Lt : cm.getD r2 0 < nc := by
              rcases hRootB r2 h2 hf2 with h | h <;> omega
            exact hInj r1 r2 h1 h2 hf1 hf2 h1Lt h2Lt heq
        · by_cases hcn : c = nc
          · subst c; exact ⟨r, hrLt, hrFix, by rw [hRootEq r hrLt hrFix]; simp⟩
          · obtain ⟨q, hq, hqFix, hqEq⟩ := hSurj c (by omega)
            have hqNeR : q ≠ r := fun hc => by subst q; omega
            exact ⟨q, hq, hqFix, by
              rw [hRootEq q hq hqFix, ite_eq_right (fun h => absurd h hqNeR)]; exact hqEq⟩
      · simp only [hNew, ↓reduceIte]
        have hRLtNc : cm.getD r 0 < nc := (hRootB r hrLt hrFix).resolve_left hNew
        have hRootEq : ∀ q, q < nv → uf.getD q nv = q →
            (cm.set m (cm.getD r 0)).getD q 0 = cm.getD q 0 := by
          intro q hq hqFix
          by_cases hqm : q = m
          · subst q
            have hrEqM : r = m := by
              rw [← hrDef, vkSsi_ufRoot_step hf hm, hqFix]; simp only [↓reduceIte]
            rw [vkSsi_list_getD_set_self (by omega), hrEqM]
          · rw [vkSsi_list_getD_set_ne (by omega) hqm]
        refine ⟨by simp [hcmL], by omega, fun q hq hqFix => ?_, fun x hx => ?_,
          fun r1 r2 h1 h2 hf1 hf2 hb1 hb2 heq => ?_, fun c hc => ?_⟩
        · rw [hRootEq q hq hqFix]; exact hRootB q hq hqFix
        · by_cases hxm : x = m
          · subst x
            rw [vkSsi_list_getD_set_self (by omega), hrDef, hRootEq r hrLt hrFix]
            exact ⟨rfl, hRLtNc⟩
          · obtain ⟨hrxLt, hrxFix, _⟩ := vkSsiUfRoot_fix_of_forest hf (by omega : x < nv)
            rw [vkSsi_list_getD_set_ne (by omega) hxm, hRootEq _ hrxLt hrxFix]
            exact hSeen x (by omega)
        · rw [hRootEq r1 h1 hf1] at hb1 heq; rw [hRootEq r2 h2 hf2] at hb2 heq
          exact hInj r1 r2 h1 h2 hf1 hf2 hb1 hb2 heq
        · obtain ⟨q, hq, hqFix, hqEq⟩ := hSurj c hc
          exact ⟨q, hq, hqFix, by rw [hRootEq q hq hqFix]; exact hqEq⟩
  obtain ⟨hL, _, _, hSeen, hInj, hSurj⟩ := haux nv (Nat.le_refl _)
  refine ⟨hL, fun u v hu hv => ?_, fun c hc => ?_⟩
  · obtain ⟨hEqU, hLtU⟩ := hSeen u hu; obtain ⟨hEqV, hLtV⟩ := hSeen v hv
    obtain ⟨hruLt, hruFix, _⟩ := vkSsiUfRoot_fix_of_forest hf hu
    obtain ⟨hrvLt, hrvFix, _⟩ := vkSsiUfRoot_fix_of_forest hf hv
    dsimp only [vkSsiCompMapOfUf]
    constructor
    · intro hEq; rw [hEqU, hEqV] at hEq
      exact hInj _ _ hruLt hrvLt hruFix hrvFix hLtU hLtV hEq
    · intro hEq; rw [hEqU, hEqV, hEq]
  · obtain ⟨r, hr, _, hrEq⟩ := hSurj c hc; exact ⟨r, hr, hrEq⟩

private theorem vkSsi_wp_init_uf_union {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64) {vCap hCap nv r1 r2 : Nat}
    {ufA : List Nat} {F : Mem 64 → Prop} {Ju : Cont []} {k : Expr Val Cont [i64]}
    (hufAL : ufA.length = nv) (hUfF : VkSsiUfForest ufA nv)
    (hr1Lt : r1 < nv) (hr2Lt : r2 < nv) (hnvHi : nv ≤ vkSsiMaxVerts)
    (hm : (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      VkSsiU64CapArrayAt ufPtr ufA vCap ⋆ F) m)
    (hJu : ∀ u m',
      let ufNext := if r1 = r2 then ufA else if r1 < r2 then ufA.set r2 r1 else ufA.set r1 r2
      (ufNext.length = nv ∧ VkSsiUfForest ufNext nv ∧
        (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
         VkSsiU64CapArrayAt ufPtr ufNext vCap ⋆ F) m') → wp Γ Q X (Expr.jump Ju u) m')
    (hk : k = Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (Arg.var (BitVec.ofNat 64 r1), Arg.var (BitVec.ofNat 64 r2), ()) }
      fun c => Expr.jnz (Arg.var c.fst)
        (Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ => Expr.jump Ju ()) Blocks.nil)
          (fun Ju2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                        args := (Arg.var (BitVec.ofNat 64 r1), Arg.var (BitVec.ofNat 64 r2), ()) }
            fun c2 => Expr.jnz (Arg.var c2.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var scrPtr, Arg.imm 24, ()) } fun p =>
               Expr.load i64 (Arg.var p.fst) fun u =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var (BitVec.ofNat 64 r2), Arg.imm 8, ()) } fun o =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var u, Arg.var o.fst, ()) } fun a =>
               Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 r1)) (Arg.var a.fst)
                 (Expr.jump Ju2.1 ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var scrPtr, Arg.imm 24, ()) } fun p =>
               Expr.load i64 (Arg.var p.fst) fun u =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var (BitVec.ofNat 64 r1), Arg.imm 8, ()) } fun o =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var u, Arg.var o.fst, ()) } fun a =>
               Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 r2)) (Arg.var a.fst)
                 (Expr.jump Ju2.1 ()))))
        (Expr.jump Ju ())) :
    wp Γ Q X k m := by
  subst hk
  have hr1To : (BitVec.ofNat 64 r1).toNat = r1 :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxVerts at *; omega)
  have hr2To : (BitVec.ofNat 64 r2).toNat = r2 :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxVerts at *; omega)
  have hLdS := vkSsi_dcel_scrHdr_loads (fperm% hm)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hrNe
    have hRNe : r1 ≠ r2 := fun heq => dc_ne_t hrNe (by dsimp only [Arg.val]; rw [heq])
    let ufNext := if r1 = r2 then ufA else if r1 < r2 then ufA.set r2 r1 else ufA.set r1 r2
    apply wp_join_group (ts := []) (P := fun () ml =>
      ufNext.length = nv ∧ VkSsiUfForest ufNext nv ∧
        (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
         VkSsiU64CapArrayAt ufPtr ufNext vCap ⋆ F) ml)
    · rintro _ ⟨⟩ m5 h5; apply vkSsi_wp_blk; exact hJu () m5 h5
    · intro Ju2 hJu2; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hrLt
        have hRLt : r1 < r2 := by
          have h := dc_ult_t hrLt; dsimp only [Arg.val] at h; rwa [hr1To, hr2To] at h
        have hEqUf : ufNext = ufA.set r2 r1 := by dsimp only [ufNext]; simp [hRNe, hRLt]
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS.2.2.2.2.2.1
        apply vkSsi_wp_store_u64cap_idx ufPtr (by rw [hr2To]; omega) (fperm% hm); intro m5 hm5
        apply vkSsi_wp_jump
        exact hJu2 () m5 (by rw [hEqUf]; exact ⟨by simp [hufAL],
          vkSsiUfForest_link hUfF hr1Lt hr2Lt hRLt, by
            dsimp only [Arg.val] at hm5; rw [hr1To, hr2To] at hm5; exact fperm% hm5⟩)
      · intro hrGe
        have hRGt : r2 < r1 := by
          have h := dc_ult_f hrGe; dsimp only [Arg.val] at h; rw [hr1To, hr2To] at h; omega
        have hEqUf : ufNext = ufA.set r1 r2 := by
          dsimp only [ufNext]; simp [hRNe, show ¬ r1 < r2 by omega]
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS.2.2.2.2.2.1
        apply vkSsi_wp_store_u64cap_idx ufPtr (by rw [hr1To]; omega) (fperm% hm); intro m5 hm5
        apply vkSsi_wp_jump
        exact hJu2 () m5 (by rw [hEqUf]; exact ⟨by simp [hufAL],
          vkSsiUfForest_link hUfF hr2Lt hr1Lt hRGt, by
            dsimp only [Arg.val] at hm5; rw [hr1To, hr2To] at hm5; exact fperm% hm5⟩)
  · intro hrEq
    have hREq : r1 = r2 := by
      have h := congrArg BitVec.toNat (dc_ne_f hrEq); dsimp only [Arg.val] at h
      rwa [hr1To, hr2To] at h
    exact hJu () m (by simp only [hREq, ↓reduceIte]; exact ⟨hufAL, hUfF, hm⟩)

private theorem vkSsi_init_vert_step {verts : List VkSsiVert2Model} {degV ufV cmV : List Nat}
    {v : Nat} (hv : v < verts.length)
    (hdegVL : degV.length = verts.length) (hufVL : ufV.length = verts.length)
    (hcmVL : cmV.length = verts.length) (hValid : VkSsiVert2Valid (verts[v]'hv) v)
    (hVInv : ∀ (k : Nat) (_hk : k < v) (hkl : k < verts.length),
      VkSsiVert2Valid (verts[k]'hkl) k ∧
      degV.getD k 0 = 0 ∧ ufV.getD k 0 = k ∧ cmV.getD k 0 = verts.length) :
    ∀ (k : Nat) (_hk : k < v + 1) (hkl : k < verts.length),
      VkSsiVert2Valid (verts[k]'hkl) k ∧
      (degV.set v 0).getD k 0 = 0 ∧ (ufV.set v v).getD k 0 = k ∧
      (cmV.set v verts.length).getD k 0 = verts.length := by
  intro k hk hkl
  by_cases hkv : k = v
  · subst hkv
    exact ⟨hValid, by rw [vkSsi_list_getD_set_self (by omega)],
      by rw [vkSsi_list_getD_set_self (by omega)], by rw [vkSsi_list_getD_set_self (by omega)]⟩
  · have hp := hVInv k (by omega) hkl
    exact ⟨hp.1, by rw [vkSsi_list_getD_set_ne (by omega) hkv]; exact hp.2.1,
      by rw [vkSsi_list_getD_set_ne (by omega) hkv]; exact hp.2.2.1,
      by rw [vkSsi_list_getD_set_ne (by omega) hkv]; exact hp.2.2.2⟩

private theorem vkSsi_init_arc_valid_mk {verts : List VkSsiVert2Model} {arc : VkSsiArcModel}
    (hvloLt : arc.vLoId < verts.length) (hvhiLt : arc.vHiId < verts.length)
    (hVloNeVhi : arc.vLoId ≠ arc.vHiId) (hULoLeHi : arc.uLoIdx ≤ arc.uHiIdx)
    (hEvLoEq : (verts[arc.vLoId]'hvloLt).uEventIdx = arc.uLoIdx)
    (hEvHiEq : (verts[arc.vHiId]'hvhiLt).uEventIdx = arc.uHiIdx)
    (hNonVert : arc.uLoIdx < arc.uHiIdx →
      vkSsiRatLt (verts[arc.vLoId]'hvloLt).uNum (verts[arc.vLoId]'hvloLt).uDen
        (verts[arc.vHiId]'hvhiLt).uNum (verts[arc.vHiId]'hvhiLt).uDen ∧
      (arc.orient ≠ 0 → arc.uHiIdx = arc.uLoIdx + 1) ∧
      1 ≤ arc.vMidDen ∧ arc.vMidDen ≤ vkSsiMaxCoordNat ∧ vkSsiCoordOk arc.vMidNum)
    (hVert : arc.uLoIdx = arc.uHiIdx →
      (verts[arc.vLoId]'hvloLt).uNum * ((verts[arc.vHiId]'hvhiLt).uDen : Int) =
        (verts[arc.vHiId]'hvhiLt).uNum * ((verts[arc.vLoId]'hvloLt).uDen : Int) ∧
      (verts[arc.vLoId]'hvloLt).vNum * ((verts[arc.vHiId]'hvhiLt).vDen : Int) ≠
        (verts[arc.vHiId]'hvhiLt).vNum * ((verts[arc.vLoId]'hvloLt).vDen : Int))
    (hTan1 : dcel2dTangentBounded arc.tanX arc.tanY arc.curvK)
    (hTan2 : dcel2dTangentBounded arc.tanHiX arc.tanHiY arc.curvHiK) :
    VkSsiArcGeomValid verts arc := by
  have hGdLo : verts.getD arc.vLoId default = verts[arc.vLoId]'hvloLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvloLt, Option.getD_some]
  have hGdHi : verts.getD arc.vHiId default = verts[arc.vHiId]'hvhiLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvhiLt, Option.getD_some]
  refine ⟨hvloLt, hvhiLt, hVloNeVhi, hULoLeHi, ?_, ?_, ?_, ?_, hTan1, hTan2⟩ <;>
    simp only [hGdLo, hGdHi]
  · exact hEvLoEq
  · exact hEvHiEq
  · exact hNonVert
  · exact hVert

private theorem vkSsi_init_pack_to_slots {outPtr euPtr hesPtr cycPtr starsPtr facPtr
    scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {heCap cycCap faceCap vCap hCap : Nat} {hes : List Dcel2DHeModel} {deg uf cm : List Nat}
    {mR ml : Mem 64}
    (hI : VkSsiInitPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
      ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap hes deg uf cm mR ml) :
    (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
     VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
     VkSsiU32Slots hesPtr (8 * heCap) ⋆ VkSsiWordSlots degPtr vCap ⋆
     VkSsiWordSlots ufPtr vCap ⋆ VkSsiWordSlots cmPtr vCap ⋆ Eq mR) ml := by
  have h1 := vkSsiDcelHeArray_to_slots (fperm% [VkSsiInitPack] hI)
  have h2 := vkSsiU64CapArray_to_slots (base := degPtr) (fperm% h1)
  have h3 := vkSsiU64CapArray_to_slots (base := ufPtr) (fperm% h2)
  exact fperm% (vkSsiU64CapArray_to_slots (base := cmPtr) (fperm% h3))

private theorem vkSsi_build_pack_to_slots {outPtr euPtr hesPtr cycPtr starsPtr facPtr
    scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {heCap cycCap faceCap vCap hCap : Nat} {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {deg off uf cm : List Nat} {mR ml : Mem 64}
    (hI : VkSsiBuildPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
      ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap hes stars deg off uf cm mR ml) :
    (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
     VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
     VkSsiWordSlots euPtr 8 ⋆ VkSsiU32Slots hesPtr (8 * heCap) ⋆
     VkSsiWordSlots starsPtr (8 * heCap) ⋆ VkSsiWordSlots degPtr vCap ⋆
     VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots ufPtr vCap ⋆
     VkSsiWordSlots cmPtr vCap ⋆ Eq mR) ml := by
  have h1 := vkSsiDcelHeArray_to_slots (fperm% [VkSsiBuildPack] hI)
  have h2 := vkSsiDcelStarArray_to_slots (fperm% h1)
  have h3 := vkSsiU64CapArray_to_slots (base := degPtr) (fperm% h2)
  have h4 := vkSsiU64CapArray_to_slots (base := offPtr) (fperm% h3)
  have h5 := vkSsiU64CapArray_to_slots (base := ufPtr) (fperm% h4)
  exact fperm% (vkSsiU64CapArray_to_slots (base := cmPtr) (fperm% h5))

private theorem vkSsi_dcel_mul2_eq {na : Nat} (hna : na ≤ vkSsiMaxArcs) :
    BitVec.ofNat 64 na * (2 : BitVec 64) = BitVec.ofNat 64 (2 * na) := by
  apply BitVec.eq_of_toNat_eq; unfold vkSsiMaxArcs at *
  rw [BitVec.toNat_mul, vkSsi_bv64_ofNat_toNat (by omega),
    show (2 : BitVec 64).toNat = 2 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem vkSsi_dcel_off_add_toNat {offBv : BitVec 64} {d nv na v : Nat}
    (hnv : nv ≤ vkSsiMaxVerts) (hna : na ≤ vkSsiMaxArcs) (hv : v ≤ nv)
    (hoff : offBv.toNat ≤ 2 * na * v) (hd : d ≤ 2 * na) :
    (offBv + BitVec.ofNat 64 d).toNat = offBv.toNat + d := by
  have h1 : 2 * na * v ≤ 2 * na * nv := Nat.mul_le_mul_left _ hv
  have h2 : 2 * na * nv ≤ (2 * 8192) * 4096 := by
    unfold vkSsiMaxArcs vkSsiMaxVerts at *; exact Nat.mul_le_mul (by omega) (by omega)
  rw [BitVec.toNat_add, vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega),
    Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]

/-! ## 2. `brep_vkssi_dcel_init_twins` Tier-1 WP Proof (fn 20a) -/

/-- 20a. [Tier 1] `brep_vkssi_dcel_init_twins` exact twin half-edge & UF init WP. -/
public theorem brep_vkssi_dcel_init_twins_wp (Γ : Env)
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (hUf : Γ.Has "brep_vkssi_uf_find" brepVkSsiUfFindSpec) :
    ∀ xs m Q X, brepVkSsiDcelInitTwinsSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_init_twins.body xs m Q X := by
  dsimp [brep_vkssi_dcel_init_twins]
  rintro ⟨vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
     heCap, cycCap, faceCap, vCap, hCap, verts, arcs, R,
     rfl, rfl, hnvLo, hnvHi, hnaLo, hnaHi, hHeLe, hVLe, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
        heCap cycCap faceCap ⋆
      VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      VkSsiU32Slots hesPtr (8 * heCap) ⋆ VkSsiWordSlots degPtr vCap ⋆
      VkSsiWordSlots ufPtr vCap ⋆ VkSsiWordSlots cmPtr vCap ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : (_ ⋆ Eq mR) m)
  obtain ⟨hHeCap, hCycCap, hFacCap, hLdOut⟩ := vkSsi_dcel_outHdr_loads (fperm% hmEq)
  obtain ⟨hVCap, hHCap, hLdScr⟩ := vkSsi_dcel_scrHdr_loads (fperm% hmEq)
  obtain ⟨hRoV, hRoA⟩ := hRoR mR hRm
  have hNvTo : (BitVec.ofNat 64 verts.length).toNat = verts.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxVerts at *; omega)
  have hNaTo : (BitVec.ofNat 64 arcs.length).toNat = arcs.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  obtain ⟨deg0, hdeg0L, hmD0⟩ := vkSsiU64CapArray_of_slots (base := degPtr) hVLe hVCap (fperm% hmEq)
  obtain ⟨uf0, huf0L, hmU0⟩ := vkSsiU64CapArray_of_slots (base := ufPtr) hVLe hVCap (fperm% hmD0)
  obtain ⟨cm0, hcm0L, hmC0⟩ := vkSsiU64CapArray_of_slots (base := cmPtr) hVLe hVCap (fperm% hmU0)
  obtain ⟨hes0, hhes0L, hmH0⟩ :=
    vkSsiDcelHeArray_of_slots (base := hesPtr) hHeLe hHeCap (fperm% hmC0)
  have hFail3 : ∀ hes deg uf cm ml,
      VkSsiInitPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
        cmPtr surfBv heCap cycCap faceCap vCap hCap hes deg uf cm mR ml → Q (3#64, ()) ml :=
    fun _ _ _ _ ml hI => hQ 3#64 ml (Or.inr rfl) (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (vkSsi_init_pack_to_slots hI))
  unfold Func.wp brep_vkssi_dcel_init_twins_body
  floop_inv
    (inv := fun (vBv, ()) ml => vBv.toNat ≤ verts.length ∧ ∃ (deg uf cm : List Nat),
      deg.length = verts.length ∧ uf.length = verts.length ∧ cm.length = verts.length ∧
      (∀ (k : Nat) (hk : k < vBv.toNat) (hkl : k < verts.length),
        VkSsiVert2Valid (verts[k]'hkl) k ∧
        deg.getD k 0 = 0 ∧ uf.getD k 0 = k ∧ cm.getD k 0 = verts.length) ∧
      VkSsiInitPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
        ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap hes0 deg uf cm mR ml)
    (μ := fun (vBv, ()) => verts.length - vBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, deg0, uf0, cm0, hdeg0L, huf0L, hcm0L, fun _ hk _ => by simp at hk,
      fperm% [VkSsiInitPack] hmH0⟩
  rename_i vBv mlV ihV hvLe degV ufV cmV hdegVL hufVL hcmVL hVInv hInvV
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hvLt
    have hv : vBv.toNat < verts.length := by
      have h := dc_ult_t hvLt; dsimp only [Arg.val] at h; rwa [hNvTo] at h
    have hV1 := vkSsi_bv64_add1_toNat (x := vBv) (by unfold vkSsiMaxVerts at *; omega)
    have hRoV_i := hRoV.2 vBv.toNat hv
    have hEqV : (Eq mR ⋆ _) mlV := fperm% [VkSsiInitPack] hInvV
    have hFV := hFail3 _ _ _ _ mlV hInvV
    apply vkSsi_wp_load_vert2_0 hv hRoV hEqV; apply vkSsi_wp_cmp_guard hFV; intro hIdOk
    have hIdEq : (verts[vBv.toNat]'hv).vertId = vBv.toNat := by
      have h := congrArg BitVec.toNat (dc_ne_f hIdOk); dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat hRoV_i.1] at h
    apply vkSsi_wp_load_vert2_fld (off := 24#64) hv hRoV hEqV hRoV_i.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp_guard hFV; intro hUd0
    have hUdPos : 1 ≤ (verts[vBv.toNat]'hv).uDen := Nat.pos_of_ne_zero fun h0 => by
      simp only [CmpOp.evalBits, Arg.val, h0] at hUd0; exact of_decide_eq_false hUd0 rfl
    apply vkSsi_wp_load_vert2_fld (off := 24#64) hv hRoV hEqV hRoV_i.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp_guard hFV; intro hUdHi
    have hUdLe : (verts[vBv.toNat]'hv).uDen ≤ vkSsiMaxCoordNat := by
      have h := dc_ugt_f hUdHi; dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat hRoV_i.2.2.2.1] at h
    apply vkSsi_wp_load_vert2_fld (off := 40#64) hv hRoV hEqV hRoV_i.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp_guard hFV; intro hVd0
    have hVdPos : 1 ≤ (verts[vBv.toNat]'hv).vDen := Nat.pos_of_ne_zero fun h0 => by
      simp only [CmpOp.evalBits, Arg.val, h0] at hVd0; exact of_decide_eq_false hVd0 rfl
    apply vkSsi_wp_load_vert2_fld (off := 40#64) hv hRoV hEqV hRoV_i.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp_guard hFV; intro hVdHi
    have hVdLe : (verts[vBv.toNat]'hv).vDen ≤ vkSsiMaxCoordNat := by
      have h := dc_ugt_f hVdHi; dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat hRoV_i.2.2.2.2.2.1] at h
    apply vkSsi_wp_load_vert2_fld (off := 16#64) hv hRoV hEqV hRoV_i.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp_guard hFV; intro hUnOk
    have hUnC := vkSsi_dcel_coord_ok hRoV_i.2.2.1 hUnOk
    apply vkSsi_wp_load_vert2_fld (off := 32#64) hv hRoV hEqV hRoV_i.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp_guard hFV; intro hVnOk
    have hVnC := vkSsi_dcel_coord_ok hRoV_i.2.2.2.2.1 hVnOk
    apply vkSsi_wp_load64 (vkSsi_dcel_scrHdr_loads (fperm% [VkSsiInitPack] hInvV)).2.2.1
    apply vkSsi_wp_store_u64cap_idx degPtr (by dsimp only [Arg.val]; omega)
      (fperm% [VkSsiInitPack] hInvV); intro m1 h1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_scrHdr_loads (fperm% h1)).2.2.2.2.2.1
    apply vkSsi_wp_store_u64cap_idx ufPtr (by dsimp only [Arg.val]; omega) (fperm% h1); intro m2 h2
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_scrHdr_loads (fperm% h2)).2.2.2.2.2.2.1
    apply vkSsi_wp_store_u64cap_idx cmPtr (by dsimp only [Arg.val]; omega) (fperm% h2); intro m3 h3
    apply vkSsi_wp_add64; apply vkSsi_wp_jump
    refine ihV (vBv + 1#64, ()) m3 (by dsimp only; omega)
      ⟨by dsimp only; omega, _, _, _, by simp [hdegVL], by simp [hufVL], by simp [hcmVL],
       by dsimp only [Arg.val]; rw [hV1, hNvTo]
          exact vkSsi_init_vert_step hv hdegVL hufVL hcmVL
            ⟨hIdEq, hUdPos, hUdLe, hVdPos, hVdLe, hUnC, hVnC⟩ hVInv,
       fperm% [VkSsiInitPack] h3⟩
  intro hvGe; have hvEq : vBv.toNat = verts.length := by
    have h := dc_ult_f hvGe; dsimp only [Arg.val] at h; rw [hNvTo] at h; omega
  have hAllVerts : ∀ (v : Nat) (hv : v < verts.length), VkSsiVert2Valid (verts[v]'hv) v :=
    fun v hv => (hVInv v (by omega) hv).1
  have hUfEq0 : ufV = List.range verts.length :=
    List.ext_getElem (by simp [hufVL]) fun i hi1 _ => by
      have h := (hVInv i (by omega) (by omega)).2.2.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at h
      simpa using h
  have hUfF0 : VkSsiUfForest ufV verts.length := ⟨by omega, fun i hi => by
    rw [hUfEq0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi),
      Option.getD_some, List.getElem_range]; exact Nat.le_refl _⟩
  have hCmAll : ∀ v, v < verts.length → cmV.getD v 0 = verts.length :=
    fun v hv => (hVInv v (by omega) hv).2.2.2
  have hLdO := vkSsi_dcel_outHdr_loads (fperm% [VkSsiInitPack] hInvV)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdO.2.2.2.2.1
  floop_inv
    (inv := fun (aBv, ()) ml => aBv.toNat ≤ arcs.length ∧ ∃ (hes : List Dcel2DHeModel)
      (deg uf : List Nat), hes.length = 2 * arcs.length ∧ deg.length = verts.length ∧
        uf.length = verts.length ∧
        (∀ (k : Nat) (hk : k < aBv.toNat) (hkl : k < arcs.length),
          VkSsiArcGeomValid verts (arcs[k]'hkl) ∧
          hes.getD (2 * k) default = vkSsiInitHeFwd (arcs[k]'hkl) k ∧
          hes.getD (2 * k + 1) default = vkSsiInitHeBwd (arcs[k]'hkl) k) ∧
        (∀ v, v < verts.length → deg.getD v 0 = vkSsiVertDegOfArcs (arcs.take aBv.toNat) v) ∧
        VkSsiUfForest uf verts.length ∧ uf = vkSsiUfOfArcs verts.length (arcs.take aBv.toNat) ∧
        VkSsiInitPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
          ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap hes deg uf cmV mR ml)
    (μ := fun (aBv, ()) => arcs.length - aBv.toNat)
  · fjump; refine ⟨Nat.zero_le _, hes0, degV, ufV, hhes0L, hdegVL, hufVL,
      fun _ hk _ => by simp at hk,
      fun v hv => by simp [vkSsiVertDegOfArcs]; exact (hVInv v (by omega) hv).2.1,
      hUfF0, by simpa [vkSsiUfOfArcs] using hUfEq0, hInvV⟩
  rename_i aBv mlA ihA haLe hesA degA ufA hhesAL hdegAL hufAL hAInv hDegInv hUfF hUfEqA hInvA
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro haLt
    have ha : aBv.toNat < arcs.length := by
      have h := dc_ult_t haLt; dsimp only [Arg.val] at h; rwa [hNaTo] at h
    have hA1 := vkSsi_bv64_add1_toNat (x := aBv) (by unfold vkSsiMaxArcs at *; omega)
    have hRoA_i := hRoA.2 aBv.toNat ha
    have hEqA : (Eq mR ⋆ _) mlA := fperm% [VkSsiInitPack] hInvA
    let arc := arcs[aBv.toNat]'ha
    have hFA := hFail3 _ _ _ _ mlA hInvA
    apply vkSsi_wp_load_arc_fld (off := 32#64) ha hRoA hEqA
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_load_arc_fld (off := 40#64) ha hRoA hEqA
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp_guard hFA; intro hvloGe
    have hvloLt : arc.vLoId < verts.length := by
      have h := dc_uge_f hvloGe; dsimp only [Arg.val] at h
      rwa [hNvTo, vkSsi_bv64_ofNat_toNat hRoA_i.2.2.2.2.1] at h
    apply vkSsi_wp_cmp_guard hFA; intro hvhiGe
    have hvhiLt : arc.vHiId < verts.length := by
      have h := dc_uge_f hvhiGe; dsimp only [Arg.val] at h
      rwa [hNvTo, vkSsi_bv64_ofNat_toNat hRoA_i.2.2.2.2.2.1] at h
    apply vkSsi_wp_cmp_guard hFA; intro hvNe
    have hVloNeVhi : arc.vLoId ≠ arc.vHiId := fun heq =>
      dc_eq_f hvNe (by dsimp only [Arg.val]; rw [heq])
    apply vkSsi_wp_load_arc_fld (off := 8#64) ha hRoA hEqA
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_load_arc_fld (off := 16#64) ha hRoA hEqA
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp_guard hFA; intro huLe
    have hULoLeHi : arc.uLoIdx ≤ arc.uHiIdx := by
      have h := dc_ugt_f huLe; dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat hRoA_i.2.1, vkSsi_bv64_ofNat_toNat hRoA_i.2.2.1] at h
    have hvloTo : (BitVec.ofNat 64 arc.vLoId).toNat = arc.vLoId :=
      vkSsi_bv64_ofNat_toNat hRoA_i.2.2.2.2.1
    have hvhiTo : (BitVec.ofNat 64 arc.vHiId).toNat = arc.vHiId :=
      vkSsi_bv64_ofNat_toNat hRoA_i.2.2.2.2.2.1
    have hRoLo := hRoV.2 arc.vLoId hvloLt; have hRoHi := hRoV.2 arc.vHiId hvhiLt
    have hVLoV := hAllVerts arc.vLoId hvloLt; have hVHiV := hAllVerts arc.vHiId hvhiLt
    apply vkSsi_wp_load_vert2_fld (off := 8#64) (by rwa [hvloTo]) hRoV hEqA
      (by rw [hvloTo]; exact hRoLo.2.2.2.2.2.2.2.2.2.1)
    apply vkSsi_wp_load_arc_fld (off := 8#64) ha hRoA hEqA
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp_guard hFA; intro hEvLoOk
    have hEvLoEq : (verts[arc.vLoId]'hvloLt).uEventIdx = arc.uLoIdx := by
      have h := congrArg BitVec.toNat (dc_ne_f hEvLoOk); dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat hRoLo.2.1, vkSsi_bv64_ofNat_toNat hRoA_i.2.1] at h
    apply vkSsi_wp_load_vert2_fld (off := 8#64) (by rwa [hvhiTo]) hRoV hEqA
      (by rw [hvhiTo]; exact hRoHi.2.2.2.2.2.2.2.2.2.1)
    apply vkSsi_wp_load_arc_fld (off := 16#64) ha hRoA hEqA
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp_guard hFA; intro hEvHiOk
    have hEvHiEq : (verts[arc.vHiId]'hvhiLt).uEventIdx = arc.uHiIdx := by
      have h := congrArg BitVec.toNat (dc_ne_f hEvHiOk); dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat hRoHi.2.1, vkSsi_bv64_ofNat_toNat hRoA_i.2.2.1] at h
    apply wp_join_group (ts := []) (P := fun () ml => ml = mlA ∧
      (arc.uLoIdx < arc.uHiIdx →
        vkSsiRatLt (verts[arc.vLoId]'hvloLt).uNum (verts[arc.vLoId]'hvloLt).uDen
          (verts[arc.vHiId]'hvhiLt).uNum (verts[arc.vHiId]'hvhiLt).uDen ∧
        (arc.orient ≠ 0 → arc.uHiIdx = arc.uLoIdx + 1) ∧
        1 ≤ arc.vMidDen ∧ arc.vMidDen ≤ vkSsiMaxCoordNat ∧ vkSsiCoordOk arc.vMidNum) ∧
      (arc.uLoIdx = arc.uHiIdx →
        (verts[arc.vLoId]'hvloLt).uNum * ((verts[arc.vHiId]'hvhiLt).uDen : Int) =
          (verts[arc.vHiId]'hvhiLt).uNum * ((verts[arc.vLoId]'hvloLt).uDen : Int) ∧
        (verts[arc.vLoId]'hvloLt).vNum * ((verts[arc.vHiId]'hvhiLt).vDen : Int) ≠
          (verts[arc.vHiId]'hvhiLt).vNum * ((verts[arc.vLoId]'hvloLt).vDen : Int)))
    · rintro _ ⟨⟩ mlA ⟨rfl, hNonVert, hVert⟩; apply vkSsi_wp_blk
      apply vkSsi_wp_load_arc_fld (off := 56#64) ha hRoA hEqA
        hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_load_arc_fld (off := 64#64) ha hRoA hEqA
        hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_load_arc_fld (off := 72#64) ha hRoA hEqA
        hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_load_arc_fld (off := 80#64) ha hRoA hEqA
        hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_load_arc_fld (off := 88#64) ha hRoA hEqA
        hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_load_arc_fld (off := 96#64) ha hRoA hEqA
        hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_add64; apply vkSsi_wp_cmp_guard hFA; intro hT1
      have ht1 := vkSsi_dcel_tan_ok hRoA_i.2.2.2.2.2.2.2.1 hT1; apply vkSsi_wp_add64
      apply vkSsi_wp_cmp_guard hFA; intro hT2
      have ht2 := vkSsi_dcel_tan_ok hRoA_i.2.2.2.2.2.2.2.2.1 hT2; apply vkSsi_wp_add64
      apply vkSsi_wp_cmp_guard hFA; intro hT3
      have ht3 := vkSsi_dcel_tan_ok hRoA_i.2.2.2.2.2.2.2.2.2.1 hT3; apply vkSsi_wp_or64
      apply vkSsi_wp_cmp_guard hFA; intro hT4
      have ht4 := vkSsi_dcel_or_ne0 hRoA_i.2.2.2.2.2.2.2.1 hRoA_i.2.2.2.2.2.2.2.2.1 hT4
      apply vkSsi_wp_add64; apply vkSsi_wp_cmp_guard hFA; intro hT5
      have ht5 := vkSsi_dcel_tan_ok hRoA_i.2.2.2.2.2.2.2.2.2.2.1 hT5; apply vkSsi_wp_add64
      apply vkSsi_wp_cmp_guard hFA; intro hT6
      have ht6 := vkSsi_dcel_tan_ok hRoA_i.2.2.2.2.2.2.2.2.2.2.2.1 hT6; apply vkSsi_wp_add64
      apply vkSsi_wp_cmp_guard hFA; intro hT7
      have ht7 := vkSsi_dcel_tan_ok hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.1 hT7; apply vkSsi_wp_or64
      apply vkSsi_wp_cmp_guard hFA; intro hT8
      have ht8 := vkSsi_dcel_or_ne0 hRoA_i.2.2.2.2.2.2.2.2.2.2.1
        hRoA_i.2.2.2.2.2.2.2.2.2.2.2.1 hT8
      have hArcValid := vkSsi_init_arc_valid_mk hvloLt hvhiLt hVloNeVhi hULoLeHi hEvLoEq hEvHiEq
        hNonVert hVert ⟨ht1.1, ht1.2, ht2.1, ht2.2, ht4, ht3.1, ht3.2⟩
        ⟨ht5.1, ht5.2, ht6.1, ht6.2, ht8, ht7.1, ht7.2⟩
      obtain ⟨hHf, hHb⟩ :=
        vkSsi_dcel_mul2_toNat (by unfold vkSsiMaxArcs at *; omega : aBv.toNat < vkSsiMaxArcs)
      apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      apply wp_join_group (ts := [i32]) (P := fun (hflBv, ()) ml =>
        ml = mlA ∧ hflBv = vkSsiInitHeFlags arc)
      · rintro _ ⟨hflBv, ⟨⟩⟩ mlA ⟨rfl, rfl⟩; apply vkSsi_wp_blk
        dsimp only [Arg.val]
        apply vkSsi_wp_write_he8 hesPtr aPtr (by rw [hHf]; omega) ha
          (by rw [hvloTo]; unfold vkSsiMaxVerts at *; omega)
          (by rw [hvhiTo]; unfold vkSsiMaxVerts at *; omega)
          (by rw [hHb]; unfold vkSsiMaxArcs at *; omega) hRoA (fperm% [VkSsiInitPack] hInvA)
        intro m1 hm1
        apply vkSsi_wp_write_he8 hesPtr aPtr (by rw [List.length_set, hHb]; omega) ha
          (by rw [hvhiTo]; unfold vkSsiMaxVerts at *; omega)
          (by rw [hvloTo]; unfold vkSsiMaxVerts at *; omega)
          (by rw [hHf]; unfold vkSsiMaxArcs at *; omega) hRoA hm1
        intro m2 hm2
        have hLdS2 := vkSsi_dcel_scrHdr_loads (fperm% hm2)
        have hDegLoLt : degA.getD arc.vLoId 0 < 2 ^ 64 - 1 := by
          have := hDegInv arc.vLoId hvloLt
          have := vkSsi_vertDeg_le_twice (arcs.take aBv.toNat) arc.vLoId
          rw [List.length_take] at this; unfold vkSsiMaxArcs at *; omega
        have hDegHiLt : degA.getD arc.vHiId 0 < 2 ^ 64 - 1 := by
          have := hDegInv arc.vHiId hvhiLt
          have := vkSsi_vertDeg_le_twice (arcs.take aBv.toNat) arc.vHiId
          rw [List.length_take] at this; unfold vkSsiMaxArcs at *; omega
        apply vkSsi_wp_load64 hLdS2.2.2.1; apply vkSsi_wp_addr_slot64 (by rw [hvloTo]; omega) hVCap
        apply vkSsi_wp_load64 hLdS2.2.2.1
        apply vkSsi_wp_load_u64cap_idx degPtr (by rw [hvloTo]; omega) (fperm% hm2)
        apply vkSsi_wp_add64
        apply vkSsi_wp_store_u64cap_at degPtr (by rw [hvloTo]; omega) (fperm% hm2); intro m3 hm3
        have hLdS3 := vkSsi_dcel_scrHdr_loads (fperm% hm3)
        apply vkSsi_wp_load64 hLdS3.2.2.1; apply vkSsi_wp_addr_slot64 (by rw [hvhiTo]; omega) hVCap
        apply vkSsi_wp_load64 hLdS3.2.2.1
        apply vkSsi_wp_load_u64cap_idx degPtr (by rw [List.length_set, hvhiTo]; omega) (fperm% hm3)
        apply vkSsi_wp_add64
        apply vkSsi_wp_store_u64cap_at degPtr (by rw [List.length_set, hvhiTo]; omega) (fperm% hm3)
        intro m4 hm4; have hLdS4 := vkSsi_dcel_scrHdr_loads (fperm% hm4)
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS4.2.2.2.2.2.1
        apply vkSsi_wp_call_uf_find_exact ufPtr hUf (by rw [hNvTo]; omega)
          (by rw [hNvTo]; exact hnvHi) (by rw [hNvTo]; omega) (fperm% hm4); intro r1 hr1Lt _
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS4.2.2.2.2.2.1
        apply vkSsi_wp_call_uf_find_exact ufPtr hUf (by rw [hNvTo]; omega)
          (by rw [hNvTo]; exact hnvHi) (by rw [hNvTo]; omega) (fperm% hm4); intro r2 hr2Lt _
        rw [hNvTo] at hr1Lt hr2Lt
        let hesNext := (hesA.set (aBv * (2 : BitVec 64)).toNat
          ⟨(BitVec.ofNat 64 arc.vLoId).toNat, (BitVec.ofNat 64 arc.vHiId).toNat,
           (aBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat, 0, 0, 0,
           arc.curveId % 2 ^ 32, vkSsiInitHeFlags arc⟩).set
          (aBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat
          ⟨(BitVec.ofNat 64 arc.vHiId).toNat, (BitVec.ofNat 64 arc.vLoId).toNat,
           (aBv * (2 : BitVec 64)).toNat, 0, 0, 0, arc.curveId % 2 ^ 32, vkSsiInitHeFlags arc⟩
        let degLo := degA.set (BitVec.ofNat 64 arc.vLoId).toNat
          (BitVec.ofNat 64 (degA.getD (BitVec.ofNat 64 arc.vLoId).toNat 0) +
            (1 : BitVec 64)).toNat
        let degNext := degLo.set (BitVec.ofNat 64 arc.vHiId).toNat
          (BitVec.ofNat 64 (degLo.getD (BitVec.ofNat 64 arc.vHiId).toNat 0) +
            (1 : BitVec 64)).toNat
        have hStepInv := vkSsi_init_twins_step_inv ha hhesAL hdegAL hArcValid hAInv hDegInv
          hvloTo hvhiTo hHf hHb hDegLoLt hDegHiLt
        let ufNext := vkSsiUfUnion ufA verts.length arc.vLoId arc.vHiId
        apply wp_join_group (ts := []) (P := fun () ml =>
          ufNext.length = verts.length ∧ VkSsiUfForest ufNext verts.length ∧
            VkSsiInitPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
              ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap hesNext degNext ufNext cmV mR ml)
        · rintro _ ⟨⟩ m5 ⟨hufNextL, hUfNextF, hInv5⟩
          apply vkSsi_wp_blk; apply vkSsi_wp_add64; apply vkSsi_wp_jump
          exact ihA (aBv + 1#64, ()) m5 (by dsimp only; omega)
            ⟨by dsimp only; omega, hesNext, degNext, ufNext, by simp [hesNext, hhesAL],
             by simp [degNext, degLo, hdegAL], hufNextL, by dsimp only; rw [hA1]; exact hStepInv.1,
             by dsimp only; rw [hA1]; exact hStepInv.2, hUfNextF,
             by dsimp only [ufNext]; rw [hA1, vkSsi_ufOfArcs_take_succ _ arcs ha, ← hUfEqA], hInv5⟩
        · intro Ju hJu
          exact vkSsi_wp_init_uf_union scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv
            hufAL hUfF hr1Lt hr2Lt hnvHi (fperm% hm4)
            (fun u m5 ⟨hL, hF, h5⟩ => by
              have hr1 : r1 = vkSsiUfRoot ufA verts.length arc.vLoId := by
                dsimp only [r1, Arg.val]; rw [hNvTo, hvloTo]
              have hr2 : r2 = vkSsiUfRoot ufA verts.length arc.vHiId := by
                dsimp only [r2, Arg.val]; rw [hNvTo, hvhiTo]
              have hEqN : (if r1 = r2 then ufA else if r1 < r2 then ufA.set r2 r1
                  else ufA.set r1 r2) = ufNext := by
                dsimp only [ufNext, vkSsiUfUnion]; simp only [hr1, hr2]
              rw [hEqN] at hL hF h5
              apply vkSsi_wp_jump; exact hJu u m5 ⟨hL, hF, fperm% [VkSsiInitPack] h5⟩) rfl
      · intro Jhfl hJhfl
        apply vkSsi_wp_load_arc_fld (off := 120#64) ha hRoA hEqA
          hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        apply vkSsi_wp_and64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hFlNe
          have hne : (BitVec.ofNat 64 arc.flags &&& 2#64) ≠ 0#64 := by
            have h := dc_ne_t hFlNe; dsimp only [Arg.val] at h; exact h
          apply vkSsi_wp_or32; apply vkSsi_wp_jump
          exact hJhfl _ mlA ⟨rfl, by
            dsimp only [Arg.val]; unfold vkSsiInitHeFlags; split
            · rfl
            · rename_i hc; exact absurd hne hc⟩
        · intro hFlEq
          have heq : (BitVec.ofNat 64 arc.flags &&& 2#64) = 0#64 := by
            have h := dc_ne_f hFlEq; dsimp only [Arg.val] at h; exact h
          apply vkSsi_wp_jump
          exact hJhfl _ mlA ⟨rfl, by
            dsimp [Arg.val, arc] at heq ⊢; unfold vkSsiInitHeFlags
            simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte]; rfl⟩
    · intro Jlo hJlo
      apply vkSsi_wp_load_arc_fld (off := 8#64) ha hRoA hEqA
        hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_load_arc_fld (off := 16#64) ha hRoA hEqA
        hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hULt
        have huLt : arc.uLoIdx < arc.uHiIdx := by
          have h := dc_ult_t hULt; dsimp only [Arg.val] at h
          rwa [vkSsi_bv64_ofNat_toNat hRoA_i.2.1, vkSsi_bv64_ofNat_toNat hRoA_i.2.2.1] at h
        apply vkSsi_wp_load_vert2_fld (off := 16#64) (by rwa [hvloTo]) hRoV hEqA
          (by rw [hvloTo]; exact hRoLo.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_load_vert2_fld (off := 24#64) (by rwa [hvloTo]) hRoV hEqA
          (by rw [hvloTo]; exact hRoLo.2.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_load_vert2_fld (off := 16#64) (by rwa [hvhiTo]) hRoV hEqA
          (by rw [hvhiTo]; exact hRoHi.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_load_vert2_fld (off := 24#64) (by rwa [hvhiTo]) hRoV hEqA
          (by rw [hvhiTo]; exact hRoHi.2.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_call_rat_lt_exact hRat hVLoV.2.2.2.2.2.1 hVLoV.2.2.1
          hVHiV.2.2.2.2.2.1 hVHiV.2.2.1
        intro ret _ hRatIff _
        apply vkSsi_wp_cmp_guard hFA; intro hRatOk
        have hRatTrue : vkSsiRatLt (verts[arc.vLoId]'hvloLt).uNum (verts[arc.vLoId]'hvloLt).uDen
            (verts[arc.vHiId]'hvhiLt).uNum (verts[arc.vHiId]'hvhiLt).uDen :=
          hRatIff.mp (by have h := dc_ne_f hRatOk; dsimp only [Arg.val] at h; exact h)
        apply wp_join_group (ts := []) (P := fun () ml =>
          ml = mlA ∧ (arc.orient ≠ 0 → arc.uHiIdx = arc.uLoIdx + 1))
        · rintro _ ⟨⟩ mlA ⟨rfl, hOriOk⟩; apply vkSsi_wp_blk
          apply vkSsi_wp_load_arc_fld (off := 112#64) ha hRoA hEqA
            hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          apply vkSsi_wp_cmp_guard hFA; intro hVm0
          have hVmPos : 1 ≤ arc.vMidDen := Nat.pos_of_ne_zero fun h0 =>
            dc_eq_f hVm0 (by dsimp only [Arg.val, arc] at h0 ⊢; rw [h0]; rfl)
          apply vkSsi_wp_load_arc_fld (off := 112#64) ha hRoA hEqA
            hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          apply vkSsi_wp_cmp_guard hFA; intro hVmHi
          have hVmLe : arc.vMidDen ≤ vkSsiMaxCoordNat := by
            have h := dc_ugt_f hVmHi; dsimp only [Arg.val] at h
            rwa [vkSsi_bv64_ofNat_toNat hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
          apply vkSsi_wp_load_arc_fld (off := 104#64) ha hRoA hEqA
            hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          apply vkSsi_wp_add64; apply vkSsi_wp_cmp_guard hFA; intro hVmNum
          have hVmC := vkSsi_dcel_coord_ok hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hVmNum
          apply vkSsi_wp_jump
          exact hJlo () mlA ⟨rfl, fun _ => ⟨hRatTrue, hOriOk, hVmPos, hVmLe, hVmC⟩,
            fun hEq => by omega⟩
        · intro JOr hJOr
          apply vkSsi_wp_load_arc_fld (off := 48#64) ha hRoA hEqA
            hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            apply vkSsi_wp_load_arc_fld (off := 16#64) ha hRoA hEqA
              hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            apply vkSsi_wp_load_arc_fld (off := 8#64) ha hRoA hEqA
              hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            apply vkSsi_wp_add64; apply vkSsi_wp_cmp_guard hFA; intro hStepOk
            have hStepEq : arc.uHiIdx = arc.uLoIdx + 1 := by
              have h := congrArg BitVec.toNat (dc_ne_f hStepOk); dsimp only [Arg.val] at h
              have hLoB := vkSsi_bv64_ofNat_toNat hRoA_i.2.1
              have hHiB := hRoA_i.2.2.1
              rw [vkSsi_bv64_ofNat_toNat hHiB, show (1 : BitVec 64) = 1#64 from rfl,
                vkSsi_bv64_add1_toNat (by rw [hLoB]; dsimp only [arc] at huLt; omega), hLoB] at h
              exact h
            apply vkSsi_wp_jump; exact hJOr () mlA ⟨rfl, fun _ => hStepEq⟩
          · intro hOr0
            have hOrZero : arc.orient = 0 := by
              have h := congrArg BitVec.toInt (dc_ne_f hOr0); dsimp only [Arg.val] at h
              rwa [vkSsi_dcel_ofInt_toInt hRoA_i.2.2.2.2.2.2.1,
                show (0 : BitVec 64).toInt = 0 by decide] at h
            apply vkSsi_wp_jump; exact hJOr () mlA ⟨rfl, fun hc => absurd hOrZero hc⟩
      · intro hUGe
        have huEq : arc.uLoIdx = arc.uHiIdx := by
          have h := dc_ult_f hUGe; dsimp only [Arg.val] at h
          rw [vkSsi_bv64_ofNat_toNat hRoA_i.2.1, vkSsi_bv64_ofNat_toNat hRoA_i.2.2.1] at h
          dsimp only [arc] at hULoLeHi ⊢; omega
        apply vkSsi_wp_load_vert2_fld (off := 16#64) (by rwa [hvloTo]) hRoV hEqA
          (by rw [hvloTo]; exact hRoLo.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_load_vert2_fld (off := 24#64) (by rwa [hvhiTo]) hRoV hEqA
          (by rw [hvhiTo]; exact hRoHi.2.2.2.2.2.2.2.2.2.2.2.1); apply vkSsi_wp_mul64
        apply vkSsi_wp_load_vert2_fld (off := 16#64) (by rwa [hvhiTo]) hRoV hEqA
          (by rw [hvhiTo]; exact hRoHi.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_load_vert2_fld (off := 24#64) (by rwa [hvloTo]) hRoV hEqA
          (by rw [hvloTo]; exact hRoLo.2.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_mul64; apply vkSsi_wp_cmp_guard hFA; intro hUEqOk
        have hUEqI := (vkSsi_dcel_prod_eq_iff hVLoV.2.2.2.2.2.1 hVHiV.2.2.2.2.2.1
          hVLoV.2.2.1 hVHiV.2.2.1).mp (by
            have h := dc_ne_f hUEqOk; dsimp only [Arg.val] at h; exact h)
        apply vkSsi_wp_load_vert2_fld (off := 32#64) (by rwa [hvloTo]) hRoV hEqA
          (by rw [hvloTo]; exact hRoLo.2.2.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_load_vert2_fld (off := 40#64) (by rwa [hvhiTo]) hRoV hEqA
          (by rw [hvhiTo]; exact hRoHi.2.2.2.2.2.2.2.2.2.2.2.2.2.1); apply vkSsi_wp_mul64
        apply vkSsi_wp_load_vert2_fld (off := 32#64) (by rwa [hvhiTo]) hRoV hEqA
          (by rw [hvhiTo]; exact hRoHi.2.2.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_load_vert2_fld (off := 40#64) (by rwa [hvloTo]) hRoV hEqA
          (by rw [hvloTo]; exact hRoLo.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        apply vkSsi_wp_mul64; apply vkSsi_wp_cmp_guard hFA; intro hVNeOk
        have hVNeI : (verts[arc.vLoId]'hvloLt).vNum * ((verts[arc.vHiId]'hvhiLt).vDen : Int) ≠
            (verts[arc.vHiId]'hvhiLt).vNum * ((verts[arc.vLoId]'hvloLt).vDen : Int) := fun heq =>
          dc_eq_f hVNeOk (by dsimp only [Arg.val]; exact (vkSsi_dcel_prod_eq_iff hVLoV.2.2.2.2.2.2
            hVHiV.2.2.2.2.2.2 hVLoV.2.2.2.2.1 hVHiV.2.2.2.2.1).mpr heq)
        apply vkSsi_wp_jump; exact hJlo () mlA ⟨rfl, fun hlt => by omega, fun _ => ⟨hUEqI, hVNeI⟩⟩
  intro haGe; have haEq : aBv.toNat = arcs.length := by
    have h := dc_ult_f haGe; dsimp only [Arg.val] at h; rw [hNaTo] at h; omega
  have hHesEq : hesA = vkSsiInitHes arcs := vkSsi_list_eq_initHes hhesAL fun a ha =>
    ⟨(hAInv a (by omega) ha).2.1, (hAInv a (by omega) ha).2.2⟩
  rw [hHesEq] at hInvA
  have hUfFull : ufA = vkSsiUfOfArcs verts.length arcs := by
    simpa [haEq, List.take_length] using hUfEqA
  have hUfArcEq := (vkSsi_ufOfArcs_eq_root (nv := verts.length) (arcs := arcs)
    fun a ha => let h := (hAInv a (by omega) ha).1; ⟨h.1, h.2.1⟩).2.2
  apply vkSsi_wp_ret1; exact hQ 1#64 mlA (Or.inl rfl)
    (fun _ => ⟨degA, ufA, cmV, ⟨hnvLo, hnvHi, hnaLo, hnaHi, hAllVerts,
      fun a ha => (hAInv a (by omega) ha).1, rfl, hdegAL,
      fun v hv => by simpa [haEq, List.take_length] using hDegInv v hv,
      hufAL, hUfF, hUfFull, by rw [hUfFull]; exact hUfArcEq, hcmVL, hCmAll⟩,
      vkSsi_sep_eq_to_pred hRm (fperm% [VkSsiInitPack] hInvA)⟩) (fun hc => by cases hc)

/-! ## 3. `brep_vkssi_dcel_build_twins_stars` Helpers & Tier-1 WP Proof (fn 20b) -/

private theorem vkSsi_wp_write_star_tail {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} (starsPtr scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv aPtr : BitVec 64)
    {pBv vBv aBv : BitVec 64} {vCap hCap heCap : Nat}
    {stars : List Dcel2DStarEntryModel} {off deg : List Nat} {arcs : List VkSsiArcModel}
    {tx ty kp : Int} {offTx offTy offKp : BitVec 64} {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hp : pBv.toNat < stars.length) (hv : vBv.toNat < off.length) (hvD : vBv.toNat < deg.length)
    (ha : aBv.toNat < arcs.length) (hTan : dcel2dTangentBounded tx ty kp)
    (hRoA : VkSsiArcRoArrayAt aPtr arcs mR)
    (hLdTx : loadVal mR i64 (aPtr + BitVec.ofNat 64 (128 * aBv.toNat) + offTx) =
      some (BitVec.ofInt 64 tx))
    (hLdTy : loadVal mR i64 (aPtr + BitVec.ofNat 64 (128 * aBv.toNat) + offTy) =
      some (BitVec.ofInt 64 ty))
    (hLdKp : loadVal mR i64 (aPtr + BitVec.ofNat 64 (128 * aBv.toNat) + offKp) =
      some (BitVec.ofInt 64 kp))
    (hm : (VkSsiDcelStarArrayAt starsPtr stars heCap ⋆
      VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      VkSsiU64CapArrayAt offPtr off vCap ⋆ VkSsiU64CapArrayAt degPtr deg vCap ⋆ Eq mR ⋆ F) m)
    (hk : ∀ m',
      (VkSsiDcelStarArrayAt starsPtr (stars.set pBv.toNat
        { stars[pBv.toNat]'hp with
          starFirst := off.getD vBv.toNat 0, starDeg := deg.getD vBv.toNat 0,
          tx := tx, ty := ty, kappa := kp, pad := 0 }) heCap ⋆
       VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
       VkSsiU64CapArrayAt offPtr off vCap ⋆ VkSsiU64CapArrayAt degPtr deg vCap ⋆ Eq mR ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var pBv, Arg.imm 64, ()) } fun q2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var starsPtr, Arg.var q2.fst, ()) } fun b2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var scrPtr, Arg.imm 8, ()) } fun so =>
       Expr.load i64 (Arg.var so.fst) fun op =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var vBv, Arg.imm 8, ()) } fun vo =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var op, Arg.var vo.fst, ()) } fun ao =>
       Expr.load i64 (Arg.var ao.fst) fun ov =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var b2.fst, Arg.imm 16, ()) } fun o2 =>
       Expr.store (Arg.var ov) (Arg.var o2.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var pBv, Arg.imm 64, ()) } fun q3 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var starsPtr, Arg.var q3.fst, ()) } fun b3 =>
         Expr.load i64 (Arg.var scrPtr) fun dp =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var vBv, Arg.imm 8, ()) } fun vd =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var dp, Arg.var vd.fst, ()) } fun ad =>
         Expr.load i64 (Arg.var ad.fst) fun dv =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var b3.fst, Arg.imm 24, ()) } fun o3 =>
         Expr.store (Arg.var dv) (Arg.var o3.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var pBv, Arg.imm 64, ()) } fun q4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var starsPtr, Arg.var q4.fst, ()) } fun b4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var aBv, Arg.imm 128, ()) } fun pa4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var aPtr, Arg.var pa4.fst, ()) } fun ba4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var ba4.fst, Arg.imm offTx, ()) } fun fa4 =>
           Expr.load i64 (Arg.var fa4.fst) fun txv =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var b4.fst, Arg.imm 32, ()) } fun o4 =>
           Expr.store (Arg.var txv) (Arg.var o4.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pBv, Arg.imm 64, ()) } fun q5 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var starsPtr, Arg.var q5.fst, ()) } fun b5 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var aBv, Arg.imm 128, ()) } fun pa5 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var pa5.fst, ()) } fun ba5 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var ba5.fst, Arg.imm offTy, ()) } fun fa5 =>
             Expr.load i64 (Arg.var fa5.fst) fun tyv =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var b5.fst, Arg.imm 40, ()) } fun o5 =>
             Expr.store (Arg.var tyv) (Arg.var o5.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var pBv, Arg.imm 64, ()) } fun q6 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var starsPtr, Arg.var q6.fst, ()) } fun b6 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var aBv, Arg.imm 128, ()) } fun pa6 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var aPtr, Arg.var pa6.fst, ()) } fun ba6 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ba6.fst, Arg.imm offKp, ()) } fun fa6 =>
               Expr.load i64 (Arg.var fa6.fst) fun kpv =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var b6.fst, Arg.imm 48, ()) } fun o6 =>
               Expr.store (Arg.var kpv) (Arg.var o6.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var pBv, Arg.imm 64, ()) } fun q7 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var starsPtr, Arg.var q7.fst, ()) } fun b7 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var b7.fst, Arg.imm 56, ()) } fun o7 =>
                 Expr.store (t := i64) (Arg.imm 0) (Arg.var o7.fst) k)))))) m := by
  have hm0 : (VkSsiDcelStarArrayAt starsPtr stars heCap ⋆
      (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
       VkSsiU64CapArrayAt offPtr off vCap ⋆ VkSsiU64CapArrayAt degPtr deg vCap ⋆ Eq mR ⋆ F)) m :=
    fperm% hm
  obtain ⟨_, _, _, _, ⟨hlen, hcap, hIn, _⟩, _⟩ := sep_iff.mp hm0
  have hOld := hIn _ (List.getElem_mem hp)
  have hOffB := (vkSsiU64CapArray_load hv (fperm% hm0)).1
  have hDegB := (vkSsiU64CapArray_load hvD (fperm% hm0)).1
  unfold dcel2dTangentBounded dcel2dTangentBound at hTan
  have hTxI : vkSsiInI64 tx := by unfold vkSsiInI64; omega
  have hTyI : vkSsiInI64 ty := by unfold vkSsiInI64; omega
  have hKpI : vkSsiInI64 kp := by unfold vkSsiInI64; omega
  let o := stars[pBv.toNat]'hp
  let oF := off.getD vBv.toNat 0; let oD := deg.getD vBv.toNat 0
  let s2 : Dcel2DStarEntryModel := ⟨o.vertId, o.heId, oF, o.starDeg, o.tx, o.ty, o.kappa, o.pad⟩
  let s3 : Dcel2DStarEntryModel := ⟨o.vertId, o.heId, oF, oD, o.tx, o.ty, o.kappa, o.pad⟩
  let s4 : Dcel2DStarEntryModel := ⟨o.vertId, o.heId, oF, oD, tx, o.ty, o.kappa, o.pad⟩
  let s5 : Dcel2DStarEntryModel := ⟨o.vertId, o.heId, oF, oD, tx, ty, o.kappa, o.pad⟩
  let s6 : Dcel2DStarEntryModel := ⟨o.vertId, o.heId, oF, oD, tx, ty, kp, o.pad⟩
  let s7 : Dcel2DStarEntryModel := ⟨o.vertId, o.heId, oF, oD, tx, ty, kp, 0⟩
  apply vkSsi_wp_addr_rec64_0 (by omega) hcap
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_scrHdr_loads (fperm% hm0)).2.2.2.1
  apply vkSsi_wp_load_u64cap_idx offPtr hv (fperm% hm0)
  apply vkSsi_wp_store_star_fld starsPtr (fld := 2) s2 rfl (by decide) hp
    ⟨hOld.1, hOld.2.1, hOffB, hOld.2.2.2.1, hOld.2.2.2.2⟩ (by rfl) hm0; intro m2 hm2
  apply vkSsi_wp_addr_rec64_0 (by omega) hcap
  apply vkSsi_wp_load64 (vkSsi_dcel_scrHdr_loads (fperm% hm2)).2.2.1
  apply vkSsi_wp_load_u64cap_idx degPtr hvD (fperm% hm2)
  apply vkSsi_wp_store_star_fld starsPtr (fld := 3) s3 rfl (by decide) (by simp [hp])
    ⟨hOld.1, hOld.2.1, hOffB, hDegB, hOld.2.2.2.2⟩
    (by rw [List.getElem_set_self]; rfl) hm2; intro m3 hm3
  rw [List.set_set] at hm3
  apply vkSsi_wp_addr_rec64_0 (by omega) hcap
  apply vkSsi_wp_load_arc_fld (off := offTx) ha hRoA (fperm% hm3) hLdTx
  apply vkSsi_wp_store_star_fld starsPtr (fld := 4) s4 rfl (by decide) (by simp [hp])
    ⟨hOld.1, hOld.2.1, hOffB, hDegB, hTxI, hOld.2.2.2.2.2⟩
    (by rw [List.getElem_set_self]; rfl) hm3; intro m4 hm4
  rw [List.set_set] at hm4
  apply vkSsi_wp_addr_rec64_0 (by omega) hcap
  apply vkSsi_wp_load_arc_fld (off := offTy) ha hRoA (fperm% hm4) hLdTy
  apply vkSsi_wp_store_star_fld starsPtr (fld := 5) s5 rfl (by decide) (by simp [hp])
    ⟨hOld.1, hOld.2.1, hOffB, hDegB, hTxI, hTyI, hOld.2.2.2.2.2.2⟩
    (by rw [List.getElem_set_self]; rfl) hm4; intro m5 hm5
  rw [List.set_set] at hm5
  apply vkSsi_wp_addr_rec64_0 (by omega) hcap
  apply vkSsi_wp_load_arc_fld (off := offKp) ha hRoA (fperm% hm5) hLdKp
  apply vkSsi_wp_store_star_fld starsPtr (fld := 6) s6 rfl (by decide) (by simp [hp])
    ⟨hOld.1, hOld.2.1, hOffB, hDegB, hTxI, hTyI, hKpI, hOld.2.2.2.2.2.2.2⟩
    (by rw [List.getElem_set_self]; rfl) hm5; intro m6 hm6
  rw [List.set_set] at hm6
  apply vkSsi_wp_store_star_idx starsPtr (fld := 7) s7 rfl (by decide) (by simp [hp])
    ⟨hOld.1, hOld.2.1, hOffB, hDegB, hTxI, hTyI, hKpI, dc_zero_lt_u64⟩
    (by rw [List.getElem_set_self]; rfl) hm6; intro m7 hm7
  rw [List.set_set] at hm7
  exact hk m7 (fperm% hm7)

private theorem vkSsi_dcel_off_disjoint {off deg : List Nat} {nv nHe : Nat} (hnv : 0 < nv)
    (hPref : ∀ v, v < nv →
      0 < deg.getD v 0 ∧ off.getD v 0 + deg.getD v 0 ≤ nHe ∧
      (v = 0 → off.getD v 0 = 0) ∧
      (v + 1 < nv → off.getD (v + 1) 0 = off.getD v 0 + deg.getD v 0) ∧
      (v + 1 = nv → off.getD v 0 + deg.getD v 0 = nHe)) :
    (∀ u v, u < v → v < nv → off.getD u 0 + deg.getD u 0 ≤ off.getD v 0) ∧
    (∀ idx, idx < nHe → ∃ v, v < nv ∧ off.getD v 0 ≤ idx ∧ idx < off.getD v 0 + deg.getD v 0) := by
  have hMono : ∀ u v, u < v → v < nv → off.getD u 0 + deg.getD u 0 ≤ off.getD v 0 := by
    intro u v huv hv
    induction v with
    | zero => omega
    | succ v' ih =>
      have hStep := (hPref v' (by omega)).2.2.2.1 hv
      by_cases hu : u = v'
      · subst hu; omega
      · have h1 := ih (by omega) (by omega)
        have h2 := (hPref v' (by omega)).1; omega
  refine ⟨hMono, fun idx hidx => ?_⟩
  have hCover : ∀ k, k ≤ nv → k > 0 → idx < off.getD (k - 1) 0 + deg.getD (k - 1) 0 →
      ∃ v, v < k ∧ off.getD v 0 ≤ idx ∧ idx < off.getD v 0 + deg.getD v 0 := by
    intro k; induction k with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hle _ hlt
      by_cases hm0 : m = 0
      · subst hm0
        have h0 := (hPref 0 (by omega)).2.2.1 rfl
        exact ⟨0, by omega, by omega, by simpa using hlt⟩
      · by_cases hge : off.getD m 0 ≤ idx
        · exact ⟨m, by omega, hge, by simpa using hlt⟩
        · have hprev := (hPref (m - 1) (by omega)).2.2.2.1 (by omega)
          rw [show m - 1 + 1 = m by omega] at hprev
          obtain ⟨v, hv, h1, h2⟩ := ih (by omega) (by omega) (by omega)
          exact ⟨v, by omega, h1, h2⟩
  cases nv with
  | zero => omega
  | succ m =>
    have hLast := (hPref m (by omega)).2.2.2.2 (by omega)
    exact hCover (m + 1) (Nat.le_refl _) (by omega) (by rw [Nat.add_sub_cancel, hLast]; exact hidx)


private theorem vkSsi_build_ro_lift {vPtr aPtr euPtr starsPtr offPtr : BitVec 64}
    {heCap vCap : Nat} {verts : List VkSsiVert2Model} {arcs : List VkSsiArcModel}
    {R : Mem 64 → Prop} {mR' : Mem 64}
    (hRoR : ∀ mR, R mR → VkSsiVert2RoArrayAt vPtr verts mR ∧ VkSsiArcRoArrayAt aPtr arcs mR)
    (hmR' : (VkSsiWordSlots euPtr 8 ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
      VkSsiWordSlots offPtr vCap ⋆ R) mR') :
    VkSsiVert2RoArrayAt vPtr verts mR' ∧ VkSsiArcRoArrayAt aPtr arcs mR' := by
  obtain ⟨mSub, mRSub, hu', hdj', hSub, hR'⟩ := sep_iff.mp (fperm% hmR' : (_ ⋆ R) mR')
  have hEqSub : (Eq mRSub ⋆
      (VkSsiWordSlots euPtr 8 ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
       VkSsiWordSlots offPtr vCap)) mR' :=
    fperm% (sep_iff.mpr ⟨mSub, mRSub, hu', hdj', hSub, rfl⟩ : (_ ⋆ Eq mRSub) mR')
  obtain ⟨hV, hA⟩ := hRoR _ hR'
  exact ⟨⟨hV.1, fun i hi =>
      let ⟨c1, c2, c3, c4, c5, c6, c7, c8, l0, l1, l2, l3, l4, l5, l6, l7⟩ := hV.2 i hi
      ⟨c1, c2, c3, c4, c5, c6, c7, c8,
       loadVal_frame hEqSub l0, loadVal_frame hEqSub l1,
       loadVal_frame hEqSub l2, loadVal_frame hEqSub l3,
       loadVal_frame hEqSub l4, loadVal_frame hEqSub l5,
       loadVal_frame hEqSub l6, loadVal_frame hEqSub l7⟩⟩,
   ⟨hA.1, fun i hi =>
      let ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
           l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := hA.2 i hi
      ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
       loadVal_frame hEqSub l0, loadVal_frame hEqSub l1,
       loadVal_frame hEqSub l2, loadVal_frame hEqSub l3,
       loadVal_frame hEqSub l4, loadVal_frame hEqSub l5,
       loadVal_frame hEqSub l6, loadVal_frame hEqSub l7,
       loadVal_frame hEqSub l8, loadVal_frame hEqSub l9,
       loadVal_frame hEqSub l10, loadVal_frame hEqSub l11,
       loadVal_frame hEqSub l12, loadVal_frame hEqSub l13,
       loadVal_frame hEqSub l14, loadVal_frame hEqSub l15⟩⟩⟩

private theorem vkSsi_build_pref_all {off1 deg : List Nat} {nv nHe : Nat} (hnv : 0 < nv)
    (hL1Inv : ∀ k, k < nv →
      0 < deg.getD k 0 ∧ (k = 0 → off1.getD k 0 = 0) ∧
      (k + 1 < nv → off1.getD (k + 1) 0 = off1.getD k 0 + deg.getD k 0) ∧
      (k + 1 = nv → off1.getD k 0 + deg.getD k 0 = nHe)) :
    ∀ v, v < nv →
      0 < deg.getD v 0 ∧ off1.getD v 0 + deg.getD v 0 ≤ nHe ∧
      (v = 0 → off1.getD v 0 = 0) ∧
      (v + 1 < nv → off1.getD (v + 1) 0 = off1.getD v 0 + deg.getD v 0) ∧
      (v + 1 = nv → off1.getD v 0 + deg.getD v 0 = nHe) := by
  have hUp : ∀ k, k ≤ nv → ∀ v, v < k →
      off1.getD v 0 + deg.getD v 0 ≤ off1.getD (k - 1) 0 + deg.getD (k - 1) 0 := by
    intro k; induction k with
    | zero => intro _ _ hv; cases hv
    | succ m ih =>
      intro hle v hv
      by_cases hvm : v = m
      · subst hvm; exact Nat.le_refl _
      · have h1 := ih (by omega) v (by omega)
        have h2 := (hL1Inv (m - 1) (by omega)).2.2.1 (by omega)
        rw [show m - 1 + 1 = m by omega] at h2
        have h3 := (hL1Inv m (by omega)).1; rw [Nat.add_sub_cancel]; omega
  intro v hv
  have hp := hL1Inv v hv
  have hLast := (hL1Inv (nv - 1) (by omega)).2.2.2 (by omega)
  have hLe := hUp nv (Nat.le_refl _) v hv
  exact ⟨hp.1, by omega, hp.2.1, hp.2.2.1, hp.2.2.2⟩

private theorem vkSsi_build_scatter_step_inv {verts : List VkSsiVert2Model}
    {arcs : List VkSsiArcModel} {off1 deg cur3 : List Nat}
    {stars3 : List Dcel2DStarEntryModel} {hePos3 : Nat → Nat} {a : Nat}
    (ha : a < arcs.length) (hst3L : stars3.length = 2 * arcs.length)
    (hcur3L : cur3.length = verts.length)
    (hAG : VkSsiArcGeomValid verts (arcs[a]'ha))
    (hdegVal : ∀ v, v < verts.length → deg.getD v 0 = vkSsiVertDegOfArcs arcs v)
    (hOffBnd : ∀ v, v < verts.length → off1.getD v 0 + deg.getD v 0 ≤ 2 * arcs.length)
    (hOffDisj : ∀ u v, u < v → v < verts.length → off1.getD u 0 + deg.getD u 0 ≤ off1.getD v 0)
    (hCur3Eq : ∀ v, v < verts.length →
      cur3.getD v 0 = off1.getD v 0 + vkSsiVertDegOfArcs (arcs.take a) v)
    (hSt3Ok : ∀ v, v < verts.length → ∀ k, k < vkSsiVertDegOfArcs (arcs.take a) v →
      let idx := off1.getD v 0 + k
      let st := stars3.getD idx default
      st.vertId = v ∧ st.starFirst = off1.getD v 0 ∧ st.starDeg = deg.getD v 0 ∧
      st.heId < 2 * a ∧ ((vkSsiInitHes arcs).getD st.heId default).vFrom = v ∧
      dcel2dTangentBounded st.tx st.ty st.kappa ∧
      (st.tx, st.ty, st.kappa) = vkSsiArcHeJet arcs st.heId ∧
      st.pad = 0 ∧ hePos3 st.heId = idx)
    (hHePos3 : ∀ e, e < 2 * a →
      let v := ((vkSsiInitHes arcs).getD e default).vFrom
      v < verts.length ∧ off1.getD v 0 ≤ hePos3 e ∧ hePos3 e < cur3.getD v 0 ∧
      (stars3.getD (hePos3 e) default).heId = e)
    (hPfLt : cur3.getD (arcs[a]'ha).vLoId 0 < 2 * arcs.length)
    (hPbLt : cur3.getD (arcs[a]'ha).vHiId 0 < 2 * arcs.length) :
    let arc := arcs[a]'ha
    let pf := cur3.getD arc.vLoId 0
    let pb := cur3.getD arc.vHiId 0
    let cur5 := (cur3.set arc.vLoId (pf + 1)).set arc.vHiId (pb + 1)
    let starsPb := (stars3.set pf ⟨arc.vLoId, 2 * a, off1.getD arc.vLoId 0, deg.getD arc.vLoId 0,
      arc.tanX, arc.tanY, arc.curvK, 0⟩).set pb ⟨arc.vHiId, 2 * a + 1, off1.getD arc.vHiId 0,
      deg.getD arc.vHiId 0, arc.tanHiX, arc.tanHiY, arc.curvHiK, 0⟩
    let hePosNext : Nat → Nat := fun e =>
      if e = 2 * a + 1 then pb else if e = 2 * a then pf else hePos3 e
    (∀ v, v < verts.length →
      cur5.getD v 0 = off1.getD v 0 + vkSsiVertDegOfArcs (arcs.take (a + 1)) v) ∧
    (∀ v, v < verts.length → ∀ k, k < vkSsiVertDegOfArcs (arcs.take (a + 1)) v →
      let idx := off1.getD v 0 + k
      let st := starsPb.getD idx default
      st.vertId = v ∧ st.starFirst = off1.getD v 0 ∧ st.starDeg = deg.getD v 0 ∧
      st.heId < 2 * (a + 1) ∧ ((vkSsiInitHes arcs).getD st.heId default).vFrom = v ∧
      dcel2dTangentBounded st.tx st.ty st.kappa ∧
      (st.tx, st.ty, st.kappa) = vkSsiArcHeJet arcs st.heId ∧
      st.pad = 0 ∧ hePosNext st.heId = idx) ∧
    (∀ e, e < 2 * (a + 1) →
      let v := ((vkSsiInitHes arcs).getD e default).vFrom
      v < verts.length ∧ off1.getD v 0 ≤ hePosNext e ∧ hePosNext e < cur5.getD v 0 ∧
      (starsPb.getD (hePosNext e) default).heId = e) := by
  let arc := arcs[a]'ha
  have hvloLt : arc.vLoId < verts.length := hAG.1
  have hvhiLt : arc.vHiId < verts.length := hAG.2.1
  have hVloNeVhi : arc.vLoId ≠ arc.vHiId := hAG.2.2.1
  have hPfEq := hCur3Eq arc.vLoId hvloLt
  have hPbEq := hCur3Eq arc.vHiId hvhiLt
  have hDegLoSucc := vkSsi_vertDeg_take_succ arcs ha arc.vLoId
  have hDegLoLe := vkSsi_vertDeg_take_le arcs (a + 1) arc.vLoId
  have hDegHiSucc := vkSsi_vertDeg_take_succ arcs ha arc.vHiId
  have hDegHiLe := vkSsi_vertDeg_take_le arcs (a + 1) arc.vHiId
  have hPfBnd : cur3.getD arc.vLoId 0 < off1.getD arc.vLoId 0 + deg.getD arc.vLoId 0 := by
    have h2 := hdegVal arc.vLoId hvloLt
    dsimp only [arc] at h2 hPfEq hDegLoSucc hDegLoLe ⊢
    simp only [↓reduceIte] at hDegLoSucc; omega
  have hPbBnd : cur3.getD arc.vHiId 0 < off1.getD arc.vHiId 0 + deg.getD arc.vHiId 0 := by
    have h2 := hdegVal arc.vHiId hvhiLt
    dsimp only [arc] at h2 hPbEq hDegHiSucc hDegHiLe ⊢
    simp only [↓reduceIte] at hDegHiSucc; omega
  have hPfNePb : cur3.getD arc.vLoId 0 ≠ cur3.getD arc.vHiId 0 := by
    rcases Nat.lt_or_gt_of_ne hVloNeVhi with hlt | hgt
    · have := hOffDisj _ _ hlt hvhiLt; omega
    · have := hOffDisj _ _ hgt hvloLt; omega
  have hHesL := vkSsiInitHes_length arcs
  have hHeVfFwd : ((vkSsiInitHes arcs).getD (2 * a) default).vFrom = arc.vLoId := by
    have hlt : 2 * a < (vkSsiInitHes arcs).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      vkSsiInitHes_getElem arcs hlt]
    simp only [show (2 * a) % 2 = 0 by omega, show (2 * a) / 2 = a by omega, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]; rfl
  have hHeVfBwd : ((vkSsiInitHes arcs).getD (2 * a + 1) default).vFrom = arc.vHiId := by
    have hlt : 2 * a + 1 < (vkSsiInitHes arcs).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      vkSsiInitHes_getElem arcs hlt]
    simp only [show (2 * a + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide,
      show (2 * a + 1) / 2 = a by omega, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]; rfl
  dsimp only [arc] at hvloLt hvhiLt hVloNeVhi hPfEq hPbEq hPfBnd hPbBnd hPfNePb hHeVfFwd hHeVfBwd ⊢
  refine ⟨fun v hv => ?_, fun v hv k hk => ?_, fun e he => ?_⟩
  · rw [vkSsi_vertDeg_take_succ arcs ha v]
    by_cases h1 : (arcs[a]'ha).vHiId = v
    · subst h1; rw [vkSsi_list_getD_set_self (by simp [hcur3L]; exact hvhiLt), hPbEq]
      simp [hVloNeVhi]; omega
    · rw [vkSsi_list_getD_set_ne (by simp [hcur3L]; exact hv) (Ne.symm h1)]
      by_cases h2 : (arcs[a]'ha).vLoId = v
      · subst h2; rw [vkSsi_list_getD_set_self (by omega), hPfEq]; simp [h1]; omega
      · rw [vkSsi_list_getD_set_ne (by omega) (Ne.symm h2), hCur3Eq v hv]; simp [h1, h2]
  · rw [vkSsi_vertDeg_take_succ arcs ha v] at hk
    by_cases h1 : off1.getD v 0 + k = cur3.getD (arcs[a]'ha).vHiId 0
    · have hvHi : v = (arcs[a]'ha).vHiId := Classical.byContradiction fun hne => by
        have hkLt : k < deg.getD v 0 := by
          have := vkSsi_vertDeg_take_le arcs (a + 1) v
          rw [vkSsi_vertDeg_take_succ arcs ha v] at this; rw [hdegVal v hv]; omega
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := hOffDisj _ _ hlt hvhiLt; omega
        · have := hOffDisj _ _ hgt hv; omega
      subst hvHi
      have hSt : ((stars3.set (cur3.getD (arcs[a]'ha).vLoId 0)
        ⟨(arcs[a]'ha).vLoId, 2 * a, off1.getD (arcs[a]'ha).vLoId 0, deg.getD (arcs[a]'ha).vLoId 0,
         (arcs[a]'ha).tanX, (arcs[a]'ha).tanY, (arcs[a]'ha).curvK, 0⟩).set
        (cur3.getD (arcs[a]'ha).vHiId 0)
        ⟨(arcs[a]'ha).vHiId, 2 * a + 1, off1.getD (arcs[a]'ha).vHiId 0,
          deg.getD (arcs[a]'ha).vHiId 0, (arcs[a]'ha).tanHiX, (arcs[a]'ha).tanHiY,
          (arcs[a]'ha).curvHiK, 0⟩).getD (off1.getD (arcs[a]'ha).vHiId 0 + k) default =
        ⟨(arcs[a]'ha).vHiId, 2 * a + 1, off1.getD (arcs[a]'ha).vHiId 0,
          deg.getD (arcs[a]'ha).vHiId 0, (arcs[a]'ha).tanHiX, (arcs[a]'ha).tanHiY,
          (arcs[a]'ha).curvHiK, 0⟩ := by
        rw [h1]; exact dc_getD_set_self (by simp [hst3L]; exact hPbLt)
      rw [hSt]; dsimp only
      have hJetB : ((arcs[a]'ha).tanHiX, (arcs[a]'ha).tanHiY, (arcs[a]'ha).curvHiK) =
          vkSsiArcHeJet arcs (2 * a + 1) := by
        unfold vkSsiArcHeJet
        simp only [show (2 * a + 1) / 2 = a by omega, show (2 * a + 1) % 2 ≠ 0 by omega,
          ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      exact ⟨rfl, rfl, rfl, by omega, hHeVfBwd, hAG.2.2.2.2.2.2.2.2.2, hJetB, rfl, by
        simp only [↓reduceIte]; exact h1.symm⟩
    · have hIdxLt : off1.getD v 0 + k < 2 * arcs.length := by
        have := hOffBnd v hv; have := hdegVal v hv
        have := vkSsi_vertDeg_take_le arcs (a + 1) v
        rw [vkSsi_vertDeg_take_succ arcs ha v] at this; omega
      rw [dc_getD_set_ne (by simp [hst3L]; exact hIdxLt) h1]
      by_cases h2 : off1.getD v 0 + k = cur3.getD (arcs[a]'ha).vLoId 0
      · have hvLo : v = (arcs[a]'ha).vLoId := Classical.byContradiction fun hne => by
          have hkLt : k < deg.getD v 0 := by
            have := vkSsi_vertDeg_take_le arcs (a + 1) v
            rw [vkSsi_vertDeg_take_succ arcs ha v] at this; rw [hdegVal v hv]; omega
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := hOffDisj _ _ hlt hvloLt; omega
          · have := hOffDisj _ _ hgt hv; omega
        subst hvLo
        have hSt : (stars3.set (cur3.getD (arcs[a]'ha).vLoId 0)
          ⟨(arcs[a]'ha).vLoId, 2 * a, off1.getD (arcs[a]'ha).vLoId 0,
            deg.getD (arcs[a]'ha).vLoId 0, (arcs[a]'ha).tanX, (arcs[a]'ha).tanY,
            (arcs[a]'ha).curvK, 0⟩).getD (off1.getD (arcs[a]'ha).vLoId 0 + k) default =
          ⟨(arcs[a]'ha).vLoId, 2 * a, off1.getD (arcs[a]'ha).vLoId 0,
            deg.getD (arcs[a]'ha).vLoId 0, (arcs[a]'ha).tanX, (arcs[a]'ha).tanY,
            (arcs[a]'ha).curvK, 0⟩ := by
          rw [h2]; exact dc_getD_set_self (by omega)
        rw [hSt]; dsimp only
        have hJetF : ((arcs[a]'ha).tanX, (arcs[a]'ha).tanY, (arcs[a]'ha).curvK) =
            vkSsiArcHeJet arcs (2 * a) := by
          unfold vkSsiArcHeJet
          simp only [show (2 * a) / 2 = a by omega, show (2 * a) % 2 = 0 by omega, ↓reduceIte,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
        exact ⟨rfl, rfl, rfl, by omega, hHeVfFwd, hAG.2.2.2.2.2.2.2.2.1, hJetF, rfl, by
          simp only [show 2 * a ≠ 2 * a + 1 by omega, ↓reduceIte]; exact h2.symm⟩
      · rw [dc_getD_set_ne (by omega) h2]
        have hkOld : k < vkSsiVertDegOfArcs (arcs.take a) v := by
          by_cases hA : (arcs[a]'ha).vLoId = v
          · subst hA; have : ¬ (arcs[a]'ha).vHiId = (arcs[a]'ha).vLoId := Ne.symm hVloNeVhi
            simp only [this, ↓reduceIte, Nat.add_zero] at hk; omega
          · by_cases hB : (arcs[a]'ha).vHiId = v
            · subst hB; simp only [hA, ↓reduceIte, Nat.add_zero] at hk; omega
            · simp only [hA, hB, ↓reduceIte, Nat.add_zero] at hk; exact hk
        have hOld := hSt3Ok v hv k hkOld
        refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, by omega, hOld.2.2.2.2.1, hOld.2.2.2.2.2.1,
          hOld.2.2.2.2.2.2.1, hOld.2.2.2.2.2.2.2.1, ?_⟩
        have hlt := hOld.2.2.2.1
        simp only [show (stars3.getD (off1.getD v 0 + k) default).heId ≠ 2 * a + 1 by omega,
          show (stars3.getD (off1.getD v 0 + k) default).heId ≠ 2 * a by omega, ↓reduceIte]
        exact hOld.2.2.2.2.2.2.2.2
  · by_cases heB : e = 2 * a + 1
    · subst heB; simp only [↓reduceIte, hHeVfBwd]
      refine ⟨hvhiLt, by omega,
        by rw [vkSsi_list_getD_set_self (by simp [hcur3L]; exact hvhiLt)]; omega,
        by rw [dc_getD_set_self (by simp [hst3L]; exact hPbLt)]⟩
    · by_cases heF : e = 2 * a
      · subst heF; simp only [heB, ↓reduceIte, hHeVfFwd]
        refine ⟨hvloLt, by omega,
          by rw [vkSsi_list_getD_set_ne (by simp [hcur3L]; exact hvloLt) hVloNeVhi,
                 vkSsi_list_getD_set_self (by omega)]; omega,
          by rw [dc_getD_set_ne (by simp [hst3L]; exact hPfLt) hPfNePb,
                 dc_getD_set_self (by omega)]⟩
      · have heOld : e < 2 * a := by omega
        have hp := hHePos3 e heOld
        simp only [heB, heF, ↓reduceIte]
        have hNePb : hePos3 e ≠ cur3.getD (arcs[a]'ha).vHiId 0 := by
          intro heq; rw [heq] at hp
          have hvHi : ((vkSsiInitHes arcs).getD e default).vFrom = (arcs[a]'ha).vHiId :=
            Classical.byContradiction fun hne => by
              have hcurB : cur3.getD ((vkSsiInitHes arcs).getD e default).vFrom 0 ≤
                  off1.getD ((vkSsiInitHes arcs).getD e default).vFrom 0 +
                  deg.getD ((vkSsiInitHes arcs).getD e default).vFrom 0 := by
                rw [hCur3Eq _ hp.1, hdegVal _ hp.1]
                have := vkSsi_vertDeg_take_le arcs a ((vkSsiInitHes arcs).getD e default).vFrom
                omega
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have := hOffDisj _ _ hlt hvhiLt; omega
              · have := hOffDisj _ _ hgt hp.1; omega
          rw [hvHi] at hp; omega
        have hNePf : hePos3 e ≠ cur3.getD (arcs[a]'ha).vLoId 0 := by
          intro heq; rw [heq] at hp
          have hvLo : ((vkSsiInitHes arcs).getD e default).vFrom = (arcs[a]'ha).vLoId :=
            Classical.byContradiction fun hne => by
              have hcurB : cur3.getD ((vkSsiInitHes arcs).getD e default).vFrom 0 ≤
                  off1.getD ((vkSsiInitHes arcs).getD e default).vFrom 0 +
                  deg.getD ((vkSsiInitHes arcs).getD e default).vFrom 0 := by
                rw [hCur3Eq _ hp.1, hdegVal _ hp.1]
                have := vkSsi_vertDeg_take_le arcs a ((vkSsiInitHes arcs).getD e default).vFrom
                omega
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have := hOffDisj _ _ hlt hvloLt; omega
              · have := hOffDisj _ _ hgt hp.1; omega
          rw [hvLo] at hp; omega
        refine ⟨hp.1, hp.2.1, ?_, ?_⟩
        · by_cases h1 : ((vkSsiInitHes arcs).getD e default).vFrom = (arcs[a]'ha).vHiId
          · rw [h1, vkSsi_list_getD_set_self (by simp [hcur3L]; exact hvhiLt)]; rw [h1] at hp; omega
          · rw [vkSsi_list_getD_set_ne (by simp [hcur3L]; exact hp.1) h1]
            by_cases h2 : ((vkSsiInitHes arcs).getD e default).vFrom = (arcs[a]'ha).vLoId
            · rw [h2, vkSsi_list_getD_set_self (by omega)]; rw [h2] at hp; omega
            · rw [vkSsi_list_getD_set_ne (by omega) h2]; exact hp.2.2.1
        · have hHpLt : hePos3 e < 2 * arcs.length := by
            have := hp.2.2.1; have := hCur3Eq _ hp.1; have := hdegVal _ hp.1
            have := hOffBnd _ hp.1
            have := vkSsi_vertDeg_take_le arcs a ((vkSsiInitHes arcs).getD e default).vFrom
            omega
          rw [dc_getD_set_ne (by simp [hst3L]; exact hHpLt) hNePb,
              dc_getD_set_ne (by omega) hNePf]
          exact hp.2.2.2

private theorem vkSsi_build_l1_step_inv {off1 deg cm' : List Nat} {nv nHe v r nc' off0 : Nat}
    (hv : v < nv) (hoff1L : off1.length = nv) (hcm'L : cm'.length = nv)
    (hoffBnd : off0 ≤ nHe * v) (hDegPos : 0 < deg.getD v 0)
    (hCmR : cm'.getD r 0 < nc')
    (hCmPrev : ∀ k, k < v → cm'.getD k 0 < nc')
    (hCmAll' : ∀ k, k < nv → cm'.getD k 0 = nv ∨ cm'.getD k 0 < nc')
    (hL1Inv : ∀ k, k < v →
      0 < deg.getD k 0 ∧ (k = 0 → off1.getD k 0 = 0) ∧
      (k + 1 < v → off1.getD (k + 1) 0 = off1.getD k 0 + deg.getD k 0) ∧
      (k + 1 = v → off1.getD k 0 + deg.getD k 0 = off0) ∧ cm'.getD k 0 < nc') :
    let off2 := off1.set v off0
    let cm2 := cm'.set v (cm'.getD r 0)
    (∀ k, k < v + 1 →
      0 < deg.getD k 0 ∧ (k = 0 → off2.getD k 0 = 0) ∧
      (k + 1 < v + 1 → off2.getD (k + 1) 0 = off2.getD k 0 + deg.getD k 0) ∧
      (k + 1 = v + 1 → off2.getD k 0 + deg.getD k 0 = off0 + deg.getD v 0) ∧
      cm2.getD k 0 < nc') ∧
    (∀ k, k < nv → cm2.getD k 0 = nv ∨ cm2.getD k 0 < nc') := by
  dsimp only; refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · by_cases hkv : k = v
    · subst hkv
      refine ⟨hDegPos, fun h0 => ?_, fun hlt => by omega, fun _ => ?_, ?_⟩
      · rw [vkSsi_list_getD_set_self (by omega)]; rw [h0, Nat.mul_zero] at hoffBnd; omega
      · rw [vkSsi_list_getD_set_self (by omega)]
      · rw [vkSsi_list_getD_set_self (by omega)]; exact hCmR
    · have hp := hL1Inv k (by omega)
      refine ⟨hp.1, fun h0 => by rw [vkSsi_list_getD_set_ne (by omega) hkv]; exact hp.2.1 h0,
        fun hlt => ?_, fun heq => by omega, ?_⟩
      · by_cases hk1 : k + 1 = v
        · rw [hk1, vkSsi_list_getD_set_self (by omega),
            vkSsi_list_getD_set_ne (by omega) hkv]; exact (hp.2.2.2.1 hk1).symm
        · rw [vkSsi_list_getD_set_ne (by omega) hk1,
            vkSsi_list_getD_set_ne (by omega) hkv]; exact hp.2.2.1 (by omega)
      · rw [vkSsi_list_getD_set_ne (by omega) hkv]; exact hCmPrev k (by omega)
  · by_cases hkv : k = v
    · subst hkv; right; rw [vkSsi_list_getD_set_self (by omega)]; exact hCmR
    · rw [vkSsi_list_getD_set_ne (by omega) hkv]; exact hCmAll' k hk

private theorem vkSsi_build_preStars_finish {verts : List VkSsiVert2Model}
    {arcs : List VkSsiArcModel} {hes : List Dcel2DHeModel} {stars3 : List Dcel2DStarEntryModel}
    {off1 deg cur3 : List Nat} {hePos3 : Nat → Nat}
    (hnvLo : 2 ≤ verts.length) (hnvHi : verts.length ≤ vkSsiMaxVerts)
    (hnaLo : 2 ≤ arcs.length) (hnaHi : arcs.length ≤ vkSsiMaxArcs)
    (hHesL : hes.length = 2 * arcs.length) (hst3L : stars3.length = 2 * arcs.length)
    (hoff1L : off1.length = verts.length) (hdegL : deg.length = verts.length)
    (hdegVal : ∀ v, v < verts.length → deg.getD v 0 = vkSsiVertDegOfArcs arcs v)
    (hPrefAll : ∀ v, v < verts.length →
      0 < deg.getD v 0 ∧ off1.getD v 0 + deg.getD v 0 ≤ 2 * arcs.length ∧
      (v = 0 → off1.getD v 0 = 0) ∧
      (v + 1 < verts.length → off1.getD (v + 1) 0 = off1.getD v 0 + deg.getD v 0) ∧
      (v + 1 = verts.length → off1.getD v 0 + deg.getD v 0 = 2 * arcs.length))
    (hOffCover : ∀ idx, idx < 2 * arcs.length →
      ∃ v, v < verts.length ∧ off1.getD v 0 ≤ idx ∧ idx < off1.getD v 0 + deg.getD v 0)
    (hCur3Eq : ∀ v, v < verts.length →
      cur3.getD v 0 = off1.getD v 0 + vkSsiVertDegOfArcs (arcs.take arcs.length) v)
    (hSt3Ok : ∀ v, v < verts.length → ∀ k, k < vkSsiVertDegOfArcs (arcs.take arcs.length) v →
      let idx := off1.getD v 0 + k
      let st := stars3.getD idx default
      st.vertId = v ∧ st.starFirst = off1.getD v 0 ∧ st.starDeg = deg.getD v 0 ∧
      st.heId < 2 * arcs.length ∧ (hes.getD st.heId default).vFrom = v ∧
      dcel2dTangentBounded st.tx st.ty st.kappa ∧
      (st.tx, st.ty, st.kappa) = vkSsiArcHeJet arcs st.heId ∧ st.pad = 0 ∧ hePos3 st.heId = idx)
    (hHePos3 : ∀ e, e < 2 * arcs.length →
      let v := (hes.getD e default).vFrom
      v < verts.length ∧ off1.getD v 0 ≤ hePos3 e ∧ hePos3 e < cur3.getD v 0 ∧
      (stars3.getD (hePos3 e) default).heId = e) :
    VkSsiPreStarsOk hes stars3 off1 deg verts.length ∧ VkSsiStarsMatchArcJets arcs stars3 := by
  refine ⟨⟨hnvLo, hnvHi, by omega, by omega, by omega, by omega, hoff1L, hdegL, fun v hv => ?_,
    hePos3, fun e he => ?_, fun idx hidx => ?_⟩, fun idx hidx => ?_⟩
  · have hp := hPrefAll v hv
    refine ⟨hp.1, by omega, hp.2.2.1, hp.2.2.2.1, by rw [hHesL]; exact hp.2.2.2.2, fun k hk => ?_⟩
    have hkTake : k < vkSsiVertDegOfArcs (arcs.take arcs.length) v := by
      rw [List.take_length, ← hdegVal v hv]; exact hk
    have hs := hSt3Ok v hv k hkTake
    exact ⟨hs.1, hs.2.1, hs.2.2.1, by omega, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩
  · have hp := hHePos3 e (by omega)
    have hcurB : cur3.getD (hes.getD e default).vFrom 0 ≤ 2 * arcs.length := by
      rw [hCur3Eq _ hp.1, List.take_length, ← hdegVal _ hp.1]; exact (hPrefAll _ hp.1).2.1
    exact ⟨by omega, hp.2.2.2⟩
  · obtain ⟨v, hv, hlo, hhi⟩ := hOffCover idx (by omega)
    have hkTake : idx - off1.getD v 0 < vkSsiVertDegOfArcs (arcs.take arcs.length) v := by
      rw [List.take_length, ← hdegVal v hv]; omega
    have hRes := (hSt3Ok v hv (idx - off1.getD v 0) hkTake).2.2.2.2.2.2.2.2
    rwa [Nat.add_sub_cancel' hlo] at hRes
  · obtain ⟨v, hv, hlo, hhi⟩ := hOffCover idx (by omega)
    have hkTake : idx - off1.getD v 0 < vkSsiVertDegOfArcs (arcs.take arcs.length) v := by
      rw [List.take_length, ← hdegVal v hv]; omega
    have hJet := (hSt3Ok v hv (idx - off1.getD v 0) hkTake).2.2.2.2.2.2.1
    rw [Nat.add_sub_cancel' hlo, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx, Option.getD_some] at hJet
    exact hJet

private theorem vkSsi_build_l1_cm_new {cm1 : List Nat} {nv v r nc : Nat}
    (hv : v ≤ nv) (hrLt : r < nv) (hcm1L : cm1.length = nv)
    (hPrev : ∀ k, k < v → cm1.getD k 0 < nc)
    (hAll : ∀ k, k < nv → cm1.getD k 0 = nv ∨ cm1.getD k 0 < nc) :
    (cm1.set r nc).getD r 0 < nc + 1 ∧
    (∀ k, k < v → (cm1.set r nc).getD k 0 < nc + 1) ∧
    (∀ k, k < nv → (cm1.set r nc).getD k 0 = nv ∨ (cm1.set r nc).getD k 0 < nc + 1) := by
  refine ⟨by rw [vkSsi_list_getD_set_self (by omega)]; omega, fun k hk => ?_, fun k hk => ?_⟩
  · by_cases hkr : k = r
    · subst hkr; rw [vkSsi_list_getD_set_self (by omega)]; omega
    · rw [vkSsi_list_getD_set_ne (by omega) hkr]; have := hPrev k hk; omega
  · by_cases hkr : k = r
    · subst hkr; right; rw [vkSsi_list_getD_set_self (by omega)]; omega
    · rw [vkSsi_list_getD_set_ne (by omega) hkr]
      rcases hAll k hk with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

private theorem vkSsi_wp_build_write_eu6 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (outPtr euPtr hesPtr cycPtr starsPtr facPtr : BitVec 64)
    {heCap cycCap faceCap nv na nc : Nat} {nheBv ncBv : BitVec 64}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hnvHi : nv ≤ vkSsiMaxVerts) (hnaHi : na ≤ vkSsiMaxArcs)
    (hNheEq : nheBv = BitVec.ofNat 64 (2 * na)) (hNcEq : ncBv.toNat = nc)
    (hm : (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
      VkSsiWordSlots euPtr 8 ⋆ F) m)
    (hk : ∀ (eu6 : Dcel2DEulerModel) m',
      eu6.nVerts = nv ∧ eu6.nHe = 2 * na ∧ eu6.nComponents = nc ∧
      eu6.pad0 = 0 ∧ eu6.pad1 = 0 ∧ eu6.pad2 = 0 →
      (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
       VkSsiDcelEulerAt euPtr eu6 ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var outPtr) fun e0 =>
       Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var e0)
        (Expr.load i64 (Arg.var outPtr) fun e1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var e1, Arg.imm 8, ()) } fun o1 =>
         Expr.store (t := i64) (Arg.var nheBv) (Arg.var o1.fst)
          (Expr.load i64 (Arg.var outPtr) fun e4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var e4, Arg.imm 32, ()) } fun o4 =>
           Expr.store (t := i64) (Arg.var ncBv) (Arg.var o4.fst)
            (Expr.load i64 (Arg.var outPtr) fun e5 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var e5, Arg.imm 40, ()) } fun o5 =>
             Expr.store (t := i64) (Arg.imm 0) (Arg.var o5.fst)
              (Expr.load i64 (Arg.var outPtr) fun e6 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var e6, Arg.imm 48, ()) } fun o6 =>
               Expr.store (t := i64) (Arg.imm 0) (Arg.var o6.fst)
                (Expr.load i64 (Arg.var outPtr) fun e7 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var e7, Arg.imm 56, ()) } fun o7 =>
                 Expr.store (t := i64) (Arg.imm 0) (Arg.var o7.fst) k)))))) m := by
  obtain ⟨eu0, hmEu0⟩ := vkSsiDcelEulerAt_of_slots (fperm% hm)
  obtain ⟨hEu0In, _⟩ := vkSsiDcelEulerAt_loads hmEu0
  have hNv64 : nv < 2 ^ 64 := by unfold vkSsiMaxVerts at *; omega
  have hNhe64 : 2 * na < 2 ^ 64 := by unfold vkSsiMaxArcs at *; omega
  have hNc64 : nc < 2 ^ 64 := by rw [← hNcEq]; exact ncBv.isLt
  let eF := eu0.nFaces; let eCy := eu0.nCycles; let eC := eu0.nComponents
  let eP0 := eu0.pad0; let eP1 := eu0.pad1; let eP2 := eu0.pad2
  let eu1 : Dcel2DEulerModel := ⟨nv, eu0.nHe, eF, eCy, eC, eP0, eP1, eP2⟩
  let eu2 : Dcel2DEulerModel := ⟨nv, 2 * na, eF, eCy, eC, eP0, eP1, eP2⟩
  let eu3 : Dcel2DEulerModel := ⟨nv, 2 * na, eF, eCy, nc, eP0, eP1, eP2⟩
  let eu4 : Dcel2DEulerModel := ⟨nv, 2 * na, eF, eCy, nc, 0, eP1, eP2⟩
  let eu5 : Dcel2DEulerModel := ⟨nv, 2 * na, eF, eCy, nc, 0, 0, eP2⟩
  let eu6 : Dcel2DEulerModel := ⟨nv, 2 * na, eF, eCy, nc, 0, 0, 0⟩
  apply vkSsi_wp_load64 (vkSsi_dcel_outHdr_loads (fperm% hmEu0)).2.2.2.1
  apply vkSsi_wp_store_euler_0 euPtr eu1 ⟨hNv64, hEu0In.2⟩ (by rfl) hmEu0; intro m1 hm1
  apply vkSsi_wp_load64 (vkSsi_dcel_outHdr_loads (fperm% hm1)).2.2.2.1; apply vkSsi_wp_add64
  apply vkSsi_wp_store_euler_fld euPtr (i := 1) eu2 (by decide) rfl ⟨hNv64, hNhe64, hEu0In.2.2⟩
    (by dsimp [Arg.val, vkSsiDcelEulerWords, eu2, eu1]; rw [hNheEq]) hm1; intro m2 hm2
  apply vkSsi_wp_load64 (vkSsi_dcel_outHdr_loads (fperm% hm2)).2.2.2.1; apply vkSsi_wp_add64
  apply vkSsi_wp_store_euler_fld euPtr (i := 4) eu3 (by decide) rfl
    ⟨hNv64, hNhe64, hEu0In.2.2.1, hEu0In.2.2.2.1, hNc64, hEu0In.2.2.2.2.2⟩
    (by dsimp [Arg.val, vkSsiDcelEulerWords, eu3, eu2]; simp [← hNcEq]) hm2
  intro m3 hm3
  apply vkSsi_wp_load64 (vkSsi_dcel_outHdr_loads (fperm% hm3)).2.2.2.1; apply vkSsi_wp_add64
  apply vkSsi_wp_store_euler_fld euPtr (i := 5) eu4 (by decide) rfl
    ⟨hNv64, hNhe64, hEu0In.2.2.1, hEu0In.2.2.2.1, hNc64, dc_zero_lt_u64, hEu0In.2.2.2.2.2.2⟩
    (by rfl) hm3; intro m4 hm4
  apply vkSsi_wp_load64 (vkSsi_dcel_outHdr_loads (fperm% hm4)).2.2.2.1; apply vkSsi_wp_add64
  apply vkSsi_wp_store_euler_fld euPtr (i := 6) eu5 (by decide) rfl
    ⟨hNv64, hNhe64, hEu0In.2.2.1, hEu0In.2.2.2.1, hNc64, dc_zero_lt_u64, dc_zero_lt_u64,
     hEu0In.2.2.2.2.2.2.2⟩ (by rfl) hm4; intro m5 hm5
  apply vkSsi_wp_load64 (vkSsi_dcel_outHdr_loads (fperm% hm5)).2.2.2.1; apply vkSsi_wp_add64
  apply vkSsi_wp_store_euler_fld euPtr (i := 7) eu6 (by decide) rfl
    ⟨hNv64, hNhe64, hEu0In.2.2.1, hEu0In.2.2.2.1, hNc64, dc_zero_lt_u64, dc_zero_lt_u64,
     dc_zero_lt_u64⟩ (by rfl) hm5; intro m6 hm6
  exact hk eu6 m6 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fperm% hm6)

private theorem vkSsi_build_finish_cm {verts : List VkSsiVert2Model} {arcs : List VkSsiArcModel}
    {uf0 cm1 : List Nat} {nc : Nat}
    (hUfF : VkSsiUfForest uf0 verts.length) (hUf0Eq : uf0 = vkSsiUfOfArcs verts.length arcs)
    (hAllArcs : ∀ (a : Nat) (ha : a < arcs.length), VkSsiArcGeomValid verts (arcs[a]'ha))
    (hUfArcEq : ∀ (a : Nat) (ha : a < arcs.length),
      vkSsiUfRoot uf0 verts.length (arcs[a]'ha).vLoId =
        vkSsiUfRoot uf0 verts.length (arcs[a]'ha).vHiId)
    (hCmFold : (cm1, nc) = (List.range verts.length).foldl (vkSsiDenseCompStep uf0 verts.length)
      (List.replicate verts.length verts.length, 0)) :
    cm1 = (vkSsiCompMapOfArcs verts.length arcs).1 ∧
    nc = (vkSsiCompMapOfArcs verts.length arcs).2 ∧
    (∀ u v, u < verts.length → v < verts.length →
      (cm1.getD u 0 = cm1.getD v 0 ↔
        vkSsiUfRoot (vkSsiUfOfArcs verts.length arcs) verts.length u =
          vkSsiUfRoot (vkSsiUfOfArcs verts.length arcs) verts.length v)) ∧
    (∀ (a : Nat) (ha : a < arcs.length),
      cm1.getD (arcs[a]'ha).vLoId 0 = cm1.getD (arcs[a]'ha).vHiId 0) ∧
    (∀ c, c < nc → ∃ v, v < verts.length ∧ cm1.getD v 0 = c) := by
  have hCmPair : (cm1, nc) = vkSsiCompMapOfUf uf0 verts.length := hCmFold
  have hCmProps := vkSsi_compMapOfUf_props hUfF
  have hCmEqU : cm1 = (vkSsiCompMapOfUf uf0 verts.length).1 := congrArg Prod.fst hCmPair
  have hNcEqU : nc = (vkSsiCompMapOfUf uf0 verts.length).2 := congrArg Prod.snd hCmPair
  have hCmIff : ∀ u v, u < verts.length → v < verts.length →
      (cm1.getD u 0 = cm1.getD v 0 ↔
        vkSsiUfRoot (vkSsiUfOfArcs verts.length arcs) verts.length u =
          vkSsiUfRoot (vkSsiUfOfArcs verts.length arcs) verts.length v) := by
    intro u v hu hv; rw [hCmEqU, ← hUf0Eq]; exact hCmProps.2.1 u v hu hv
  refine ⟨by unfold vkSsiCompMapOfArcs; rw [← hUf0Eq]; exact hCmEqU,
    by unfold vkSsiCompMapOfArcs; rw [← hUf0Eq]; exact hNcEqU, hCmIff,
    fun a ha => (hCmIff _ _ (hAllArcs a ha).1 (hAllArcs a ha).2.1).mpr (by
      rw [← hUf0Eq]; exact hUfArcEq a ha),
    fun c hc => by rw [hNcEqU] at hc; rw [hCmEqU]; exact hCmProps.2.2 c hc⟩

/-- 20b. [Tier 1] `brep_vkssi_dcel_build_twins_stars` exact twins, components & stars WP. -/
public theorem brep_vkssi_dcel_build_twins_stars_wp (Γ : Env)
    (hInit : Γ.Has "brep_vkssi_dcel_init_twins" brepVkSsiDcelInitTwinsSpec)
    (hUf : Γ.Has "brep_vkssi_uf_find" brepVkSsiUfFindSpec) :
    ∀ xs m Q X, brepVkSsiDcelBuildTwinsStarsSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_build_twins_stars.body xs m Q X := by
  dsimp [brep_vkssi_dcel_build_twins_stars]
  rintro ⟨vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
     heCap, cycCap, faceCap, vCap, hCap, verts, arcs, R,
     rfl, rfl, hnvLo, hnvHi, hnaLo, hnaHi, hHeLe, hVLe, hm0, hRoR, hQ⟩
  unfold Func.wp brep_vkssi_dcel_build_twins_stars_body; apply wp_call_of_spec; apply hInit
  dsimp only [vals, Arg.val, brepVkSsiDcelInitTwinsSpec]
  refine ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
    heCap, cycCap, faceCap, vCap, hCap, verts, arcs,
    VkSsiWordSlots euPtr 8 ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆ VkSsiWordSlots offPtr vCap ⋆ R,
    rfl, rfl, hnvLo, hnvHi, hnaLo, hnaHi, hHeLe, hVLe, fperm% hm0,
    fun _ hmR' => vkSsi_build_ro_lift hRoR hmR', fun rc0 m0 hrc0 hOk0 hFail0 => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne; rcases hrc0 with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · apply vkSsi_wp_ret1; exact hQ 3#64 m0 (Or.inr (Or.inl rfl)) (fun hc => by cases hc)
        (fun _ => fperm% (hFail0 rfl))
  intro hrc0Eq
  have hrc01 : rc0 = 1#64 := by have h := dc_ne_f hrc0Eq; dsimp only [Arg.val] at h; exact h
  obtain ⟨deg, uf0, cm0, ⟨_, _, _, _, hAllVerts, hAllArcs, _, hdegL, hdegVal, huf0L, hUfF, hUf0Eq,
    hUfArcEq, hcm0L, hcm0Val⟩, hm1⟩ := hOk0 hrc01
  have hcm0Eq : cm0 = List.replicate verts.length verts.length :=
    List.ext_getElem (by simp [hcm0L]) fun i hi1 _ => by
      have h := hcm0Val i (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at h
      simpa using h
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp (fperm% hm1 : (_ ⋆ R) m0)
  have hmEq : (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
        heCap cycCap faceCap ⋆
      VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      VkSsiWordSlots euPtr 8 ⋆ VkSsiDcelHeArrayAt hesPtr (vkSsiInitHes arcs) heCap ⋆
      VkSsiWordSlots starsPtr (8 * heCap) ⋆ VkSsiU64CapArrayAt degPtr deg vCap ⋆
      VkSsiWordSlots offPtr vCap ⋆ VkSsiU64CapArrayAt ufPtr uf0 vCap ⋆
      VkSsiU64CapArrayAt cmPtr cm0 vCap ⋆ Eq mR) m0 :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : (_ ⋆ Eq mR) m0)
  obtain ⟨hHeCap, hCycCap, hFacCap, _⟩ := vkSsi_dcel_outHdr_loads (fperm% hmEq)
  obtain ⟨hVCap, hHCap, _⟩ := vkSsi_dcel_scrHdr_loads (fperm% hmEq)
  obtain ⟨_, hRoA⟩ := hRoR mR hRm
  obtain ⟨off0, hoff0L, hmO0⟩ := vkSsiU64CapArray_of_slots (base := offPtr) hVLe hVCap (fperm% hmEq)
  obtain ⟨stars0, hstars0L, hmS0⟩ :=
    vkSsiDcelStarArray_of_slots (base := starsPtr) hHeLe hHeCap (fperm% hmO0)
  let hes := vkSsiInitHes arcs
  have hHesL : hes.length = 2 * arcs.length := vkSsiInitHes_length arcs
  have hUnwired := vkSsiInitHes_unwired hnvLo hnvHi hnaLo hnaHi hAllArcs
  have hNvTo : (BitVec.ofNat 64 verts.length).toNat = verts.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxVerts at *; omega)
  have hNaTo : (BitVec.ofNat 64 arcs.length).toNat = arcs.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  have hNheEq := vkSsi_dcel_mul2_eq hnaHi
  have hNheTo : (BitVec.ofNat 64 (2 * arcs.length)).toNat = 2 * arcs.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  have hFail3 : ∀ stars off uf cm ml,
      VkSsiBuildPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr ufPtr
        cmPtr surfBv heCap cycCap faceCap vCap hCap hes stars deg off uf cm mR ml →
      Q (3#64, ()) ml := fun _ _ _ _ ml hI =>
    hQ 3#64 ml (Or.inr (Or.inl rfl)) (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (vkSsi_build_pack_to_slots hI))
  apply vkSsi_wp_mul64
  floop_inv
    (inv := fun (offBv, ncBv, vBv, ()) ml => vBv.toNat ≤ verts.length ∧ ncBv.toNat ≤ vBv.toNat ∧
      offBv.toNat ≤ 2 * arcs.length * vBv.toNat ∧ ∃ (off cm : List Nat),
        off.length = verts.length ∧ cm.length = verts.length ∧
        (∀ k, k < vBv.toNat → 0 < deg.getD k 0 ∧ (k = 0 → off.getD k 0 = 0) ∧
          (k + 1 < vBv.toNat → off.getD (k + 1) 0 = off.getD k 0 + deg.getD k 0) ∧
          (k + 1 = vBv.toNat → off.getD k 0 + deg.getD k 0 = offBv.toNat) ∧
          cm.getD k 0 < ncBv.toNat) ∧
        (∀ k, k < verts.length → cm.getD k 0 = verts.length ∨ cm.getD k 0 < ncBv.toNat) ∧
        (cm, ncBv.toNat) = (List.range vBv.toNat).foldl (vkSsiDenseCompStep uf0 verts.length)
          (List.replicate verts.length verts.length, 0) ∧
        VkSsiBuildPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
          ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap hes stars0 deg off uf0 cm mR ml)
    (μ := fun (_, _, vBv, ()) => verts.length - vBv.toNat)
  · fjump; refine ⟨Nat.zero_le _, Nat.le_refl _, Nat.zero_le _, off0, cm0, hoff0L, hcm0L,
      fun _ hk => by simp at hk, fun k hk => Or.inl (hcm0Val k hk),
      by simp [hcm0Eq], fperm% [VkSsiBuildPack] hmS0⟩
  rename_i offBv ncBv vBv ml1 ih1 hvLe hncLe hoffBnd off1 cm1 hoff1L hcm1L hL1Inv hCmAll1
    hCmFold1 hInv1
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hvLt
    have hv : vBv.toNat < verts.length := by
      have h := dc_ult_t hvLt; dsimp only [Arg.val] at h; rwa [hNvTo] at h
    have hV1 := vkSsi_bv64_add1_toNat (x := vBv) (by unfold vkSsiMaxVerts at *; omega)
    have hDegVLe : deg.getD vBv.toNat 0 ≤ 2 * arcs.length := by
      rw [hdegVal vBv.toNat hv]; exact vkSsi_vertDeg_le_twice arcs vBv.toNat
    have hLdS1 := vkSsi_dcel_scrHdr_loads (fperm% [VkSsiBuildPack] hInv1)
    have hFB1 := hFail3 _ _ _ _ ml1 hInv1
    apply vkSsi_wp_load64 hLdS1.2.2.1
    apply vkSsi_wp_load_u64cap_idx degPtr (by dsimp only [Arg.val]; omega)
      (fperm% [VkSsiBuildPack] hInv1)
    apply vkSsi_wp_cmp_guard hFB1; intro hDeg0
    have hDegPos : 0 < deg.getD vBv.toNat 0 := Nat.pos_of_ne_zero fun h0 => by
      simp only [CmpOp.evalBits, Arg.val, h0] at hDeg0; exact of_decide_eq_false hDeg0 rfl
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS1.2.2.2.1
    apply vkSsi_wp_store_u64cap_idx offPtr (by dsimp only [Arg.val]; omega)
      (fperm% [VkSsiBuildPack] hInv1); intro m1 hm1
    have hLdS1' := vkSsi_dcel_scrHdr_loads (fperm% hm1)
    apply vkSsi_wp_load64 hLdS1'.2.2.1
    apply vkSsi_wp_load_u64cap_idx degPtr (by dsimp only [Arg.val]; omega) (fperm% hm1)
    apply vkSsi_wp_add64; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS1'.2.2.2.2.2.1
    apply vkSsi_wp_call_uf_find_exact ufPtr hUf (by rw [hNvTo]; omega)
      (by rw [hNvTo]; exact hnvHi) (by rw [hNvTo]; omega) (fperm% hm1); intro r hrLt _
    rw [hNvTo] at hrLt
    have hrTo : (BitVec.ofNat 64 r).toNat = r :=
      vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxVerts at *; omega)
    have hOffAdd := vkSsi_dcel_off_add_toNat hnvHi hnaHi hvLe hoffBnd hDegVLe
    apply wp_join_group (ts := [i64]) (P := fun (nc', ()) ml =>
      nc'.toNat ≤ vBv.toNat + 1 ∧
      ∃ cm' : List Nat, cm'.length = verts.length ∧
        cm'.getD r 0 < nc'.toNat ∧
        (∀ k, k < vBv.toNat → cm'.getD k 0 < nc'.toNat) ∧
        (∀ k, k < verts.length → cm'.getD k 0 = verts.length ∨ cm'.getD k 0 < nc'.toNat) ∧
        (cm', nc'.toNat) = (if cm1.getD r 0 = verts.length then
          (cm1.set r ncBv.toNat, ncBv.toNat + 1) else (cm1, ncBv.toNat)) ∧
        VkSsiBuildPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
          ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap hes stars0 deg
          (off1.set vBv.toNat offBv.toNat) uf0 cm' mR ml)
    · rintro _ ⟨nc', ⟨⟩⟩ m2 ⟨hnc'Le, cm', hcm'L, hCmR, hCmPrev, hCmAll', hCmStep', hInv2⟩
      apply vkSsi_wp_blk
      have hLdS2 := vkSsi_dcel_scrHdr_loads (fperm% [VkSsiBuildPack] hInv2)
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS2.2.2.2.2.2.2.1
      apply vkSsi_wp_addr_slot64 (by dsimp only [Arg.val]; omega) hVCap
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS2.2.2.2.2.2.2.1
      apply vkSsi_wp_load_u64cap_idx cmPtr (by rw [hrTo]; omega) (fperm% [VkSsiBuildPack] hInv2)
      apply vkSsi_wp_store_u64cap_at cmPtr (by dsimp only [Arg.val]; omega)
        (fperm% [VkSsiBuildPack] hInv2); intro m3 hm3
      have hOffNextLe : (offBv + BitVec.ofNat 64 (deg.getD vBv.toNat 0)).toNat ≤
          2 * arcs.length * (vBv.toNat + 1) := by rw [hOffAdd, Nat.mul_succ]; omega
      have hStep1 := vkSsi_build_l1_step_inv (nHe := 2 * arcs.length) hv hoff1L hcm'L hoffBnd
        hDegPos hCmR hCmPrev hCmAll' (fun k hk =>
          let hp := hL1Inv k hk
          ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hCmPrev k hk⟩)
      have hCmRTo : (BitVec.ofNat 64 (cm'.getD r 0)).toNat = cm'.getD r 0 :=
        vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxVerts at *; omega)
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      refine ih1 (_, nc', vBv + 1#64, ()) m3 (by dsimp only; omega)
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [hV1]; exact hOffNextLe,
         _, _, by simp [hoff1L], by simp [hcm'L], ?_, ?_, ?_, fperm% [VkSsiBuildPack] hm3⟩
      · dsimp only [Arg.val]; rw [hV1, hrTo, hCmRTo, hOffAdd]; exact hStep1.1
      · dsimp only [Arg.val]; rw [hrTo, hCmRTo]; exact hStep1.2
      · dsimp only [Arg.val]; rw [hV1, hrTo, hCmRTo, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil, ← hCmFold1]
        dsimp only [vkSsiDenseCompStep]; rw [show vkSsiUfRoot uf0 verts.length vBv.toNat = r by
          dsimp only [r, Arg.val]; rw [hNvTo]]
        have h1 := congrArg Prod.fst hCmStep'; have h2 := congrArg Prod.snd hCmStep'
        dsimp only at h1 h2; rw [← h1, ← h2]
    · intro Jcm hJcm
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS1'.2.2.2.2.2.2.1
      apply vkSsi_wp_load_u64cap_idx cmPtr (by rw [hrTo]; omega) (fperm% hm1)
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hCmEq
        have hCmRIsNv : cm1.getD r 0 = verts.length := by
          have h := congrArg BitVec.toNat (dc_eq_t hCmEq); dsimp only [Arg.val] at h
          have hlt64 : cm1.getD r 0 < 2 ^ 64 := by
            rcases hCmAll1 r hrLt with h1 | h1 <;> { unfold vkSsiMaxVerts at *; omega }
          rw [hrTo, vkSsi_bv64_ofNat_toNat hlt64, hNvTo] at h; exact h
        have hNc1 := vkSsi_bv64_add1_toNat (x := ncBv) (by unfold vkSsiMaxVerts at *; omega)
        have hCmNew :=
          vkSsi_build_l1_cm_new hvLe hrLt hcm1L (fun k hk => (hL1Inv k hk).2.2.2.2) hCmAll1
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS1'.2.2.2.2.2.2.1
        apply vkSsi_wp_store_u64cap_idx cmPtr (by rw [hrTo]; omega) (fperm% hm1); intro m2 hm2
        apply vkSsi_wp_add64; apply vkSsi_wp_jump
        refine hJcm (ncBv + 1#64, ()) m2 ⟨by rw [hNc1]; omega, _, by simp [hcm1L],
          by dsimp only [Arg.val]; rw [hrTo, hNc1]; exact hCmNew.1,
          by dsimp only [Arg.val]; rw [hrTo, hNc1]; exact hCmNew.2.1,
          by dsimp only [Arg.val]; rw [hrTo, hNc1]; exact hCmNew.2.2,
          by dsimp only [Arg.val]; rw [hrTo, hNc1, hCmRIsNv]; simp,
          fperm% [VkSsiBuildPack] hm2⟩
      · intro hCmNe
        have hne : cm1.getD r 0 ≠ verts.length := fun heq =>
          dc_eq_f hCmNe (by dsimp only [Arg.val]; rw [hrTo, heq])
        have hCmRLt : cm1.getD r 0 < ncBv.toNat := (hCmAll1 r hrLt).resolve_left hne
        apply vkSsi_wp_jump
        exact hJcm (ncBv, ()) m1 ⟨by omega, cm1, hcm1L, hCmRLt, fun k hk => (hL1Inv k hk).2.2.2.2,
          hCmAll1, by rw [ite_eq_right (fun h => absurd h hne)], fperm% [VkSsiBuildPack] hm1⟩
  -- Exit Loop 1: check off == n_he and n_comp != 0
  intro hvGe; have hvEq : vBv.toNat = verts.length := by
    have h := dc_ult_f hvGe; dsimp only [Arg.val] at h; rw [hNvTo] at h; omega
  have hFB1x := hFail3 _ _ _ _ ml1 hInv1
  apply vkSsi_wp_cmp_guard hFB1x; intro hOffEq
  have hoffNhe : offBv.toNat = 2 * arcs.length := by
    have h := congrArg BitVec.toNat (dc_ne_f hOffEq); dsimp only [Arg.val] at h
    rwa [hNheEq, hNheTo] at h
  apply vkSsi_wp_cmp_guard hFB1x; intro hNc0
  have hNcPos : 1 ≤ ncBv.toNat := Nat.pos_of_ne_zero fun h0 => by
    simp only [CmpOp.evalBits, Arg.val] at hNc0
    exact of_decide_eq_false hNc0 (BitVec.eq_of_toNat_eq h0)
  have hPrefAll := vkSsi_build_pref_all (nv := verts.length) (nHe := 2 * arcs.length) (by omega)
    (fun k hk => let hp := hL1Inv k (by omega)
      ⟨hp.1, hp.2.1, fun h => hp.2.2.1 (by omega), fun h => by rw [hp.2.2.2.1 (by omega), hoffNhe]⟩)
  obtain ⟨hOffDisj, hOffCover⟩ := vkSsi_dcel_off_disjoint (by omega) hPrefAll
  -- Loop 2: uf_parent[v] = vert_off[v] (cursors!)
  floop_inv
    (inv := fun (vBv2, ()) ml => vBv2.toNat ≤ verts.length ∧ ∃ cur : List Nat,
      cur.length = verts.length ∧ (∀ k, k < vBv2.toNat → cur.getD k 0 = off1.getD k 0) ∧
      VkSsiBuildPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
        ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap hes stars0 deg off1 cur cm1 mR ml)
    (μ := fun (vBv2, ()) => verts.length - vBv2.toNat)
  · fjump; exact ⟨Nat.zero_le _, uf0, huf0L, fun _ hk => by simp at hk, hInv1⟩
  rename_i vBv2 ml2 ih2 hvLe2 cur2 hcur2L hCur2Inv hInv2
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hvLt; have hv : vBv2.toNat < verts.length := by
      have h := dc_ult_t hvLt; dsimp only [Arg.val] at h; rwa [hNvTo] at h
    have hV1 := vkSsi_bv64_add1_toNat (x := vBv2) (by unfold vkSsiMaxVerts at *; omega)
    have hLdS2 := vkSsi_dcel_scrHdr_loads (fperm% [VkSsiBuildPack] hInv2)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS2.2.2.2.2.2.1
    apply vkSsi_wp_addr_slot64 (by dsimp only [Arg.val]; omega) hVCap
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS2.2.2.2.1
    apply vkSsi_wp_load_u64cap_idx offPtr (by dsimp only [Arg.val]; omega)
      (fperm% [VkSsiBuildPack] hInv2)
    apply vkSsi_wp_store_u64cap_at ufPtr (by dsimp only [Arg.val]; omega)
      (fperm% [VkSsiBuildPack] hInv2); intro m1 hm1; apply vkSsi_wp_add64; apply vkSsi_wp_jump
    refine ih2 (vBv2 + 1#64, ()) m1 (by dsimp only; omega)
      ⟨by dsimp only; omega, _, by simp [hcur2L], fun k hk => ?_, fperm% [VkSsiBuildPack] hm1⟩
    dsimp only [Arg.val] at hk ⊢; rw [hV1] at hk
    by_cases hkv : k = vBv2.toNat
    · subst hkv; have hOffB := (hPrefAll vBv2.toNat hv).2.1
      rw [vkSsi_list_getD_set_self (by omega),
        vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)]
    · rw [vkSsi_list_getD_set_ne (by omega) hkv]; exact hCur2Inv k (by omega)
  -- Exit Loop 2 -> Loop 3: scatter forward & backward star entries into stars[]
  intro hv2Ge; have hv2Eq : vBv2.toNat = verts.length := by
    have h := dc_ult_f hv2Ge; dsimp only [Arg.val] at h; rw [hNvTo] at h; omega
  have hLdO2 := vkSsi_dcel_outHdr_loads (fperm% [VkSsiBuildPack] hInv2)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdO2.2.2.2.2.2.2.1
  floop_inv
    (inv := fun (aBv, ()) ml =>
      aBv.toNat ≤ arcs.length ∧
      ∃ (stars : List Dcel2DStarEntryModel) (cur : List Nat) (hePos : Nat → Nat),
        stars.length = 2 * arcs.length ∧ cur.length = verts.length ∧
        (∀ v, v < verts.length →
          cur.getD v 0 = off1.getD v 0 + vkSsiVertDegOfArcs (arcs.take aBv.toNat) v) ∧
        (∀ v, v < verts.length → ∀ k, k < vkSsiVertDegOfArcs (arcs.take aBv.toNat) v →
          let idx := off1.getD v 0 + k
          let st := stars.getD idx default
          st.vertId = v ∧ st.starFirst = off1.getD v 0 ∧ st.starDeg = deg.getD v 0 ∧
          st.heId < 2 * aBv.toNat ∧ (hes.getD st.heId default).vFrom = v ∧
          dcel2dTangentBounded st.tx st.ty st.kappa ∧
          (st.tx, st.ty, st.kappa) = vkSsiArcHeJet arcs st.heId ∧ st.pad = 0 ∧
          hePos st.heId = idx) ∧
        (∀ e, e < 2 * aBv.toNat →
          let v := (hes.getD e default).vFrom
          v < verts.length ∧
          off1.getD v 0 ≤ hePos e ∧ hePos e < cur.getD v 0 ∧
          (stars.getD (hePos e) default).heId = e) ∧
        VkSsiBuildPack outPtr euPtr hesPtr cycPtr starsPtr facPtr scrPtr degPtr offPtr hcPtr
          ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap hes stars deg off1 cur cm1 mR ml)
    (μ := fun (aBv, ()) => arcs.length - aBv.toNat)
  · fjump
    refine ⟨Nat.zero_le _, stars0, cur2, fun _ => 0, hstars0L, hcur2L,
      fun v hv => by
        rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, vkSsiVertDegOfArcs]
        dsimp only [List.foldl]; rw [Nat.add_zero]; exact hCur2Inv v (by omega),
      fun _ _ _ hk => by
        rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero] at hk
        simp [vkSsiVertDegOfArcs] at hk,
      fun _ he => by simp at he, hInv2⟩
  rename_i aBv ml3 ih3 haLe stars3 cur3 hePos3 hst3L hcur3L hCur3Eq hSt3Ok hHePos3 hInv3
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro haLt
    have ha : aBv.toNat < arcs.length := by
      have h := dc_ult_t haLt; dsimp only [Arg.val] at h; rwa [hNaTo] at h
    have hA1 := vkSsi_bv64_add1_toNat (x := aBv) (by unfold vkSsiMaxArcs at *; omega)
    have hRoA_i := hRoA.2 aBv.toNat ha; have hEq3 : (Eq mR ⋆ _) ml3 := fperm% [VkSsiBuildPack] hInv3
    have hLdS3 := vkSsi_dcel_scrHdr_loads (fperm% [VkSsiBuildPack] hInv3)
    let arc := arcs[aBv.toNat]'ha; have hAG := hAllArcs aBv.toNat ha
    have hvloLt : arc.vLoId < verts.length := hAG.1
    have hvhiLt : arc.vHiId < verts.length := hAG.2.1
    have hVloNeVhi : arc.vLoId ≠ arc.vHiId := hAG.2.2.1
    have hvloTo : (BitVec.ofNat 64 arc.vLoId).toNat = arc.vLoId :=
      vkSsi_bv64_ofNat_toNat hRoA_i.2.2.2.2.1
    have hvhiTo : (BitVec.ofNat 64 arc.vHiId).toNat = arc.vHiId :=
      vkSsi_bv64_ofNat_toNat hRoA_i.2.2.2.2.2.1
    have hFB3 := hFail3 _ _ _ _ ml3 hInv3
    apply vkSsi_wp_load_arc_fld (off := 32#64) ha hRoA hEq3
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_load_arc_fld (off := 40#64) ha hRoA hEq3
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp_guard hFB3; intro _; apply vkSsi_wp_cmp_guard hFB3; intro _
    -- Forward entry at pf = cur3[vlo]
    have hDegLoSucc := vkSsi_vertDeg_take_succ arcs ha arc.vLoId
    have hDegLoLe := vkSsi_vertDeg_take_le arcs (aBv.toNat + 1) arc.vLoId
    have hDegHiSucc := vkSsi_vertDeg_take_succ arcs ha arc.vHiId
    have hDegHiLe := vkSsi_vertDeg_take_le arcs (aBv.toNat + 1) arc.vHiId
    have hPfEq := hCur3Eq arc.vLoId hvloLt
    have hPfLt : cur3.getD arc.vLoId 0 < 2 * arcs.length := by
      have h1 := (hPrefAll arc.vLoId hvloLt).2.1; have h2 := hdegVal arc.vLoId hvloLt
      have h3 := hPfEq; dsimp only [arc] at h1 h2 h3 hDegLoSucc hDegLoLe ⊢
      simp only [↓reduceIte] at hDegLoSucc; omega
    have hPfTo : (BitVec.ofNat 64 (cur3.getD arc.vLoId 0)).toNat = cur3.getD arc.vLoId 0 :=
      vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
    have hPf1To : (BitVec.ofNat 64 (cur3.getD arc.vLoId 0) + (1 : BitVec 64)).toNat =
        cur3.getD arc.vLoId 0 + 1 := by
      rw [show (1 : BitVec 64) = 1#64 from rfl,
        vkSsi_bv64_add1_toNat (by rw [hPfTo]; unfold vkSsiMaxArcs at *; omega), hPfTo]
    obtain ⟨hHf, hHb⟩ :=
      vkSsi_dcel_mul2_toNat (by unfold vkSsiMaxArcs at *; omega : aBv.toNat < vkSsiMaxArcs)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS3.2.2.2.2.2.1
    apply vkSsi_wp_load_u64cap_idx ufPtr (by rw [hvloTo]; omega) (fperm% [VkSsiBuildPack] hInv3)
    apply vkSsi_wp_cmp_guard hFB3; intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS3.2.2.2.2.2.1
    apply vkSsi_wp_addr_slot64 (by rw [hvloTo]; omega) hVCap; apply vkSsi_wp_add64
    apply vkSsi_wp_store_u64cap_at ufPtr (by rw [hvloTo]; omega) (fperm% [VkSsiBuildPack] hInv3)
    intro m1 hm1
    have hVlo64 : arc.vLoId < 2 ^ 64 := by unfold vkSsiMaxVerts at *; omega
    have hVhi64 : arc.vHiId < 2 ^ 64 := by unfold vkSsiMaxVerts at *; omega
    have hOldPf := (vkSsiDcelStarArray_load_fld (fld := 0) (i := cur3.getD arc.vLoId 0) (by omega)
      (by decide) (fperm% hm1)).1
    let sPf0 := { stars3[cur3.getD arc.vLoId 0]'(by omega) with vertId := arc.vLoId }
    let sPf1 := { sPf0 with heId := 2 * aBv.toNat }
    have hPfIdx : (BitVec.ofNat 64 (cur3.getD (BitVec.ofNat 64 arc.vLoId).toNat 0)).toNat =
        cur3.getD arc.vLoId 0 := by rw [hvloTo, hPfTo]
    have hStPfEq : stars3[(BitVec.ofNat 64 (cur3.getD (BitVec.ofNat 64 arc.vLoId).toNat 0)).toNat]'
        (by rw [hPfIdx]; omega) = stars3[cur3.getD arc.vLoId 0]'(by omega) := by simp only [hPfIdx]
    apply vkSsi_wp_store_star_0 starsPtr sPf0 (by rw [hPfIdx]; omega) ⟨hVlo64, hOldPf.2⟩
      (by rw [hStPfEq]; rfl) (fperm% hm1); intro m2 hm2
    apply vkSsi_wp_addr_rec64_0 (by rw [hPfIdx]; omega) hHeCap; apply vkSsi_wp_mul64
    have hHeF64 : 2 * aBv.toNat < 2 ^ 64 := by unfold vkSsiMaxArcs at *; omega
    have hHeB64 : 2 * aBv.toNat + 1 < 2 ^ 64 := by omega
    apply vkSsi_wp_store_star_fld starsPtr (fld := 1) sPf1 rfl (by decide)
      (by rw [List.length_set, hPfIdx]; omega) ⟨hVlo64, hHeF64, hOldPf.2.2⟩
      (by rw [List.getElem_set_self]; dsimp only [Arg.val, vkSsiDcelStarWords, sPf1, sPf0]
          simp only [List.set_cons_succ, List.set_cons_zero]; congr 2; apply BitVec.eq_of_toNat_eq
          rw [hHf, vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)]) hm2
    intro m3 hm3; rw [List.set_set] at hm3
    apply vkSsi_wp_write_star_tail starsPtr scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv aPtr
      (by rw [List.length_set, hPfIdx]; omega) (by rw [hvloTo]; omega)
      (by rw [hvloTo]; omega) ha hAG.2.2.2.2.2.2.2.2.1 hRoA
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fperm% hm3)
    intro m4 hm4; rw [List.set_set] at hm4
    let pf := cur3.getD arc.vLoId 0; let pb := cur3.getD arc.vHiId 0
    let cur4 := cur3.set arc.vLoId (pf + 1)
    let starsPf := stars3.set pf ⟨arc.vLoId, 2 * aBv.toNat, off1.getD arc.vLoId 0,
      deg.getD arc.vLoId 0, arc.tanX, arc.tanY, arc.curvK, 0⟩
    simp only [Arg.val, List.getElem_set_self] at hm4
    have hPfEqSt : stars3.set (BitVec.ofNat 64
          (cur3.getD (BitVec.ofNat 64 arc.vLoId).toNat 0)).toNat
        { sPf1 with starFirst := off1.getD (BitVec.ofNat 64 arc.vLoId).toNat 0,
                    starDeg := deg.getD (BitVec.ofNat 64 arc.vLoId).toNat 0,
                    tx := arc.tanX, ty := arc.tanY, kappa := arc.curvK, pad := 0 } = starsPf := by
      dsimp only [starsPf, sPf1, sPf0, pf]; rw [hvloTo, hPfTo]
    have hCur4Eq : cur3.set (BitVec.ofNat 64 arc.vLoId).toNat
        (BitVec.ofNat 64 (cur3.getD (BitVec.ofNat 64 arc.vLoId).toNat 0) + (1 : BitVec 64)).toNat =
        cur4 := by dsimp only [cur4, pf]; rw [hvloTo, hPf1To]
    rw [hPfEqSt, hCur4Eq] at hm4
    -- Backward entry at pb = cur4[vhi] = cur3[vhi] (since vhi ≠ vlo!)
    have hPbEq := hCur3Eq arc.vHiId hvhiLt
    have hPbLt : pb < 2 * arcs.length := by
      have h1 := (hPrefAll arc.vHiId hvhiLt).2.1; have h2 := hdegVal arc.vHiId hvhiLt
      have h3 := hPbEq; dsimp only [pb, arc] at h1 h2 h3 hDegHiSucc hDegHiLe ⊢
      simp only [↓reduceIte] at hDegHiSucc; omega
    have hCur4Hi : cur4.getD arc.vHiId 0 = pb :=
      vkSsi_list_getD_set_ne (by omega) (Ne.symm hVloNeVhi)
    have hPbTo : (BitVec.ofNat 64 pb).toNat = pb :=
      vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
    have hPb1To : (BitVec.ofNat 64 pb + (1 : BitVec 64)).toNat = pb + 1 := by
      rw [show (1 : BitVec 64) = 1#64 from rfl,
        vkSsi_bv64_add1_toNat (by rw [hPbTo]; unfold vkSsiMaxArcs at *; omega), hPbTo]
    have hLdS4 := vkSsi_dcel_scrHdr_loads (fperm% hm4)
    have hVhiCur4 : (BitVec.ofNat 64 arc.vHiId).toNat < cur4.length := by
      dsimp only [cur4]; rw [List.length_set, hcur3L, hvhiTo]; exact hvhiLt
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS4.2.2.2.2.2.1
    apply vkSsi_wp_load_u64cap_idx ufPtr hVhiCur4 (fperm% hm4)
    apply vkSsi_wp_cmp_guard (hFail3 _ _ _ _ m4 (fperm% [VkSsiBuildPack] hm4)); intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS4.2.2.2.2.2.1
    apply vkSsi_wp_addr_slot64 (by rw [hvhiTo]; omega) hVCap; apply vkSsi_wp_add64
    apply vkSsi_wp_store_u64cap_at ufPtr hVhiCur4 (fperm% hm4); intro m5 hm5
    have hPbSt : pb < starsPf.length := by
      dsimp only [starsPf]; rw [List.length_set, hst3L]; exact hPbLt
    have hOldPb := (vkSsiDcelStarArray_load_fld (fld := 0) (i := pb) hPbSt (by decide)
      (fperm% hm5)).1
    let sPb0 := { starsPf[pb]'hPbSt with vertId := arc.vHiId }
    let sPb1 := { sPb0 with heId := 2 * aBv.toNat + 1 }
    have hPbIdx : (BitVec.ofNat 64 (cur4.getD (BitVec.ofNat 64 arc.vHiId).toNat 0)).toNat = pb := by
      rw [hvhiTo, hCur4Hi, hPbTo]
    have hPbIdxSt : (BitVec.ofNat 64 (cur4.getD (BitVec.ofNat 64 arc.vHiId).toNat 0)).toNat <
        starsPf.length := by rw [hPbIdx]; exact hPbSt
    have hStPbEq : starsPf[(BitVec.ofNat 64 (cur4.getD (BitVec.ofNat 64 arc.vHiId).toNat 0)).toNat]'
        hPbIdxSt = starsPf[pb]'hPbSt := by simp only [hPbIdx]
    apply vkSsi_wp_store_star_0 starsPtr sPb0 hPbIdxSt ⟨hVhi64, hOldPb.2⟩
      (by rw [hStPbEq]; rfl) (fperm% hm5); intro m6 hm6
    apply vkSsi_wp_addr_rec64_0 (by rw [hPbIdx]; omega) hHeCap; apply vkSsi_wp_mul64
    apply vkSsi_wp_add64; apply vkSsi_wp_store_star_fld starsPtr (fld := 1) sPb1 rfl (by decide)
      (by rw [List.length_set]; exact hPbIdxSt) ⟨hVhi64, hHeB64, hOldPb.2.2⟩
      (by rw [List.getElem_set_self]; dsimp only [Arg.val, vkSsiDcelStarWords, sPb1, sPb0]
          simp only [List.set_cons_succ, List.set_cons_zero]; congr 2; apply BitVec.eq_of_toNat_eq
          rw [hHb, vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)]) hm6
    intro m7 hm7; rw [List.set_set] at hm7
    apply vkSsi_wp_write_star_tail starsPtr scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv aPtr
      (by rw [List.length_set]; exact hPbIdxSt) (by rw [hvhiTo]; omega)
      (by rw [hvhiTo]; omega) ha hAG.2.2.2.2.2.2.2.2.2 hRoA
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hRoA_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fperm% hm7)
    intro m8 hm8; rw [List.set_set] at hm8
    let cur5 := cur4.set arc.vHiId (pb + 1)
    let starsPb := starsPf.set pb ⟨arc.vHiId, 2 * aBv.toNat + 1, off1.getD arc.vHiId 0,
      deg.getD arc.vHiId 0, arc.tanHiX, arc.tanHiY, arc.curvHiK, 0⟩
    simp only [Arg.val, List.getElem_set_self] at hm8
    have hPbEqSt : starsPf.set
        (BitVec.ofNat 64 (cur4.getD (BitVec.ofNat 64 arc.vHiId).toNat 0)).toNat
        { sPb1 with starFirst := off1.getD (BitVec.ofNat 64 arc.vHiId).toNat 0,
                    starDeg := deg.getD (BitVec.ofNat 64 arc.vHiId).toNat 0,
                    tx := arc.tanHiX, ty := arc.tanHiY, kappa := arc.curvHiK, pad := 0 } =
        starsPb := by dsimp only [starsPb, sPb1, sPb0]; rw [hvhiTo, hCur4Hi, hPbTo]
    have hCur5Eq : cur4.set (BitVec.ofNat 64 arc.vHiId).toNat
        (BitVec.ofNat 64 (cur4.getD (BitVec.ofNat 64 arc.vHiId).toNat 0) + (1 : BitVec 64)).toNat =
        cur5 := by dsimp only [cur5]; rw [hvhiTo, hCur4Hi, hPb1To]
    rw [hPbEqSt, hCur5Eq] at hm8
    obtain ⟨hCNext, hSNext, hHNext⟩ := vkSsi_build_scatter_step_inv ha hst3L hcur3L hAG hdegVal
      (fun v hv => (hPrefAll v hv).2.1) hOffDisj hCur3Eq hSt3Ok hHePos3 hPfLt hPbLt
    apply vkSsi_wp_add64; apply vkSsi_wp_jump
    refine ih3 (aBv + 1#64, ()) m8 (by dsimp only; omega)
      ⟨by dsimp only; omega, starsPb, cur5,
       fun e => if e = 2 * aBv.toNat + 1 then pb else if e = 2 * aBv.toNat then pf else hePos3 e,
       by simp [starsPb, starsPf, hst3L], by simp [cur5, cur4, hcur3L],
       by dsimp only [cur5, cur4, pf, pb, arc]; rw [hA1]; exact hCNext,
       by dsimp only [starsPb, starsPf, pf, pb, arc]; rw [hA1]; exact hSNext,
       by dsimp only [starsPb, starsPf, cur5, cur4, pf, pb, arc]; rw [hA1]; exact hHNext,
       fperm% [VkSsiBuildPack] hm8⟩
  -- Exit Loop 3: write out->eu->{n_verts, n_he, n_components, pad0, pad1, pad2}
  intro ha3Ge; have ha3Eq : aBv.toNat = arcs.length := by
    have h := dc_ult_f ha3Ge; dsimp only [Arg.val] at h; rw [hNaTo] at h; omega
  apply vkSsi_wp_build_write_eu6 outPtr euPtr hesPtr cycPtr starsPtr facPtr hnvHi hnaHi
    (by dsimp only [Arg.val]; exact hNheEq) rfl (fperm% [VkSsiBuildPack] hInv3)
  intro eu6 m6 ⟨hEuV, hEuHe, hEuC, hEuP0, hEuP1, hEuP2⟩ hm6
  obtain ⟨hPreStars, hJets⟩ := vkSsi_build_preStars_finish hnvLo hnvHi hnaLo hnaHi hHesL hst3L
    hoff1L hdegL hdegVal hPrefAll hOffCover (by rw [← ha3Eq]; exact hCur3Eq)
    (by rw [← ha3Eq]; exact hSt3Ok) (by rw [← ha3Eq]; exact hHePos3)
  obtain ⟨hCmEq, hNcEq, hCmIff, hCmArc, hCmSurj⟩ :=
    vkSsi_build_finish_cm (cm1 := cm1) (nc := ncBv.toNat) hUfF hUf0Eq hAllArcs hUfArcEq
      (by rw [hvEq] at hCmFold1; exact hCmFold1)
  have hm6Slot := vkSsiU64CapArray_to_slots (base := ufPtr) (fperm% hm6); apply vkSsi_wp_ret1
  exact hQ 1#64 m6 (Or.inl rfl) (fun _ => ⟨eu6, stars3, deg, off1, cm1, hAllVerts, hAllArcs, hEuV,
    hEuHe, by rw [hEuC]; exact hNcPos, by rw [hEuC, ← hvEq]; exact hncLe, hEuP0, hEuP1, hEuP2,
    hUnwired, hPreStars, hJets, hcm1L,
    fun v hv => by rw [hEuC]; exact (hL1Inv v (by omega)).2.2.2.2,
    hCmEq, by rw [hEuC]; exact hNcEq, hCmIff, hCmArc, fun c hc => hCmSurj c (by rwa [hEuC] at hc),
    vkSsi_sep_eq_to_pred hRm (fperm% hm6Slot)⟩) (fun hc => absurd rfl hc)

#assert_std3 brep_vkssi_dcel_init_twins_wp
#assert_std3 brep_vkssi_dcel_build_twins_stars_wp

end LeanQbe.T.Examples.BRep.Proofs

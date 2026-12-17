/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art2
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art1

/-!
# Shared `StepOp.subArt` (`0x0088`) WP Proofs Part 3 (`Cpc.CheckCore.Proofs.Sub.Art3`)

FrameCalc WP soundness proofs (`set_option framecalc.check true`, `<= std3`) for C0 functions
`18..22` in `Cpc.CheckCore.Src.SubArt`:
- `cpc_bvp_check_int_slt` (`18`)
- `cpc_bvp_check_int_cmp` (`19`)
- `cpc_bvp_check_bool_core` (`20`)
- `cpc_bvp_check_bv_slt_node` (`21`)
- `cpc_bvp_check_bv_pred` (`22`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers, Branch Combinators, Context & BVP Wrappers (`<= std3`) -/

section WpComb
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem wp_let_tail1 {α : Type} {f : α → Expr Val Cont [i64]} {a : α}
    (h : ∀ k1, a = k1 → wp Γ Q X (f k1) m) : wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail2 {α β : Type} {f : α → β → Expr Val Cont [i64]} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) : wp Γ Q X (f a b) m := h a b rfl rfl
private theorem wp_let_tail10 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Type}
    {f : a1 → a2 → a3 → a4 → a5 → a6 → a7 → a8 → a9 → a10 → Expr Val Cont [i64]}
    {v1 : a1} {v2 : a2} {v3 : a3} {v4 : a4} {v5 : a5}
    {v6 : a6} {v7 : a7} {v8 : a8} {v9 : a9} {v10 : a10}
    (h : ∀ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10, v1 = k1 → v2 = k2 → v3 = k3 → v4 = k4 → v5 = k5 →
      v6 = k6 → v7 = k7 → v8 = k8 → v9 = k9 → v10 = k10 →
      wp Γ Q X (f k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) m) :
    wp Γ Q X (f v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) m :=
  h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem wp_let_tail11 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Type}
    {f : a1 → a2 → a3 → a4 → a5 → a6 → a7 → a8 → a9 → a10 → a11 → Expr Val Cont [i64]}
    {v1 : a1} {v2 : a2} {v3 : a3} {v4 : a4} {v5 : a5}
    {v6 : a6} {v7 : a7} {v8 : a8} {v9 : a9} {v10 : a10} {v11 : a11}
    (h : ∀ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11, v1 = k1 → v2 = k2 → v3 = k3 → v4 = k4 → v5 = k5 →
      v6 = k6 → v7 = k7 → v8 = k8 → v9 = k9 → v10 = k10 → v11 = k11 →
      wp Γ Q X (f k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11) m) :
    wp Γ Q X (f v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) m :=
  h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem wp_jnz_ret {c : Arg Val Ty.bool} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : c.val = false → wp Γ Q X k m) :
    wp Γ Q X (.jnz c (.ret (v, ())) k) m := wp_jnz_split' (fun _ => hret) hk
private theorem wp_jnz_ne_ret {n : Nat} {a b : BitVec n} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : a ≠ b → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a == b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_ne h)
private theorem wp_jnz_eq_ret {n : Nat} {a b : BitVec n} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : a = b → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a != b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_eq h)
private theorem wp_jnz_ge_ret {n : Nat} {a b : BitVec n} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : b.toNat ≤ a.toNat → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a.ult b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_ge_of_ult_f h)
private theorem wp_jnz_lt_ret {n : Nat} {a b : BitVec n} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : a.toNat < b.toNat → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((b.ule a : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_lt_of_ule_f h)
private theorem wp_jnz_rc1_ret {r : BitVec 64} {P : Prop} {v : Arg Val i64}
    {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hr : r = 0#64 ∨ r = 1#64) (hok : r = 1#64 → P)
    (hk : P → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((r == 0#64 : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ne_ret hret fun hne => hk (hok (hr.resolve_left hne))
end WpComb

private theorem bv64_ne_none_toNat {b : Val i64} (h : b ≠ 0xFFFFFFFF#64) :
    b.toNat ≠ 0xFFFFFFFF := fun hn => h (BitVec.eq_of_toNat_eq hn)
private theorem u32_add_u64_toNat {a : UInt32} {b : Val i64} (hb : b.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 a.toBitVec + b).toNat = a.toNat + b.toNat := by
  have ha : (BitVec.setWidth 64 a.toBitVec).toNat = a.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  rw [bv64_add_toNat (by rw [ha]; exact Nat.lt_trans (Nat.add_lt_add a.toNat_lt hb) (by decide)),
    ha]
private theorem artTmap_mono {d : DagView} {bval : (w : Nat) → Nat → BitVec w}
    {holds : Nat → Prop} {assign : BVExpr.Assignment} {nodes : BinTree ProgNode}
    {tmapBs : List UInt8} {u1 u2 : Nat} (hle : u1 ≤ u2)
    (ht : ArtDagTmapValid d bval holds assign nodes tmapBs u2) :
    ArtDagTmapValid d bval holds assign nodes tmapBs u1 :=
  ⟨Nat.le_trans hle ht.1, Nat.le_trans (Nat.mul_le_mul_left 4 hle) ht.2.1,
   fun k hk => ht.2.2 k (Nat.lt_of_lt_of_le hk hle)⟩
private theorem bv_ule_iff_not_ult {w : Nat} (x y : BitVec w) : Bv.bvule x y ↔ ¬ Bv.bvult y x := by
  unfold Bv.bvule Bv.bvult BitVec.ule BitVec.ult; simp
private theorem bv_sle_iff_not_slt {w : Nat} (x y : BitVec w) : Bv.bvsle x y ↔ ¬ Bv.bvslt y x := by
  unfold Bv.bvsle Bv.bvslt; rw [BitVec.sle_iff_toInt_le, BitVec.slt_iff_toInt_lt]
  exact Int.not_lt.symm
private theorem smtXor_iff_not_iff (P Q : Prop) : Core.smtXor P Q ↔ ¬ (P ↔ Q) := by
  unfold Core.smtXor
  refine ⟨fun h heq => h.elim (fun ⟨h0, hn1⟩ => hn1 (heq.mp h0))
      (fun ⟨hn0, h1⟩ => hn0 (heq.mpr h1)),
    fun hne => (Classical.em P).elim
      (fun h0 => (Classical.em Q).elim (fun h1 => absurd ⟨fun _ => h1, fun _ => h0⟩ hne)
        (fun hn1 => Or.inl ⟨h0, hn1⟩))
      (fun hn0 => (Classical.em Q).elim (fun h1 => Or.inr ⟨hn0, h1⟩)
        (fun hn1 => absurd ⟨fun h => absurd h hn0, fun h => absurd h hn1⟩ hne))⟩
private theorem int_proj_cast_w {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {bN w' w : Nat} {v : Int} (hw : w' = w)
    (hev : BvpEvalBv nodes assign bN w' (BitVec.ofInt w' v))
    (hsafe : (BitVec.ofInt w' v).toInt = v) :
    BvpEvalBv nodes assign bN w (BitVec.ofInt w v) ∧ (BitVec.ofInt w v).toInt = v := by
  subst hw; exact ⟨hev, hsafe⟩

private def BvpGetOk (bs : List UInt8) (n op w f r : Nat) : Prop :=
  n < u32At bs 3 ∧ bvpNodeField bs n 0 = op ∧ bvpNodeField bs n 1 = w ∧
  r = bvpNodeField bs n (2 + f)
private def BvpGetRes (bs : List UInt8) (n op w f : Nat) (r : Val i64) : Prop :=
  (r = 0xFFFFFFFF#64 ∧ ¬ (n < u32At bs 3 ∧ bvpNodeField bs n 0 = op ∧ bvpNodeField bs n 1 = w)) ∨
  BvpGetOk bs n op w f r.toNat
private def BvpBinOk (bs : List UInt8) (n op w a b : Nat) : Prop :=
  n < u32At bs 3 ∧ bvpNodeField bs n 0 = op ∧ bvpNodeField bs n 1 = w ∧
  bvpNodeField bs n 2 = a ∧ bvpNodeField bs n 3 = b
private def BvpMatchLRes (bs : List UInt8) (n op w a : Nat) (r : Val i64) : Prop :=
  r = 0xFFFFFFFF#64 ∨ (n < u32At bs 3 ∧ bvpNodeField bs n 0 = op ∧ bvpNodeField bs n 1 = w ∧
    bvpNodeField bs n 2 = a ∧ r.toNat = bvpNodeField bs n 3)
private def BvpMatchRRes (bs : List UInt8) (n op w b : Nat) (r : Val i64) : Prop :=
  r = 0xFFFFFFFF#64 ∨ (n < u32At bs 3 ∧ bvpNodeField bs n 0 = op ∧ bvpNodeField bs n 1 = w ∧
    bvpNodeField bs n 3 = b ∧ r.toNat = bvpNodeField bs n 2)
private def BvpUnOk (bs : List UInt8) (n op w a : Nat) : Prop :=
  n < u32At bs 3 ∧ bvpNodeField bs n 0 = op ∧ bvpNodeField bs n 1 = w ∧ bvpNodeField bs n 2 = a

private theorem bvpGet_lt {bs : List UInt8} {n op w f : Nat} {r : Val i64}
    (h : BvpGetRes bs n op w f r) (hlt : r.toNat < u32At bs 3) : BvpGetOk bs n op w f r.toNat :=
  h.resolve_left fun ⟨hr, _⟩ => bvp_none_lt_absurd (hr ▸ hlt)
private theorem bvpGet_ne {bs : List UInt8} {n op w f : Nat} {r : Val i64}
    (h : BvpGetRes bs n op w f r) (hne : r ≠ 0xFFFFFFFF#64) : BvpGetOk bs n op w f r.toNat :=
  h.resolve_left fun ⟨hr, _⟩ => hne hr
private theorem bvpGet_pair_r {bs : List UInt8} {n op w : Nat} {a b : Val i64}
    (h0 : BvpGetRes bs n op w 0 a) (h1 : BvpGetRes bs n op w 1 b) (hb : b.toNat < u32At bs 3) :
    BvpBinOk bs n op w a.toNat b.toNat := by
  obtain ⟨hL, hO, hW, hB⟩ := bvpGet_lt h1 hb
  obtain ⟨_, _, _, hA⟩ := h0.resolve_left fun ⟨_, hNot⟩ => hNot ⟨hL, hO, hW⟩
  exact ⟨hL, hO, hW, hA.symm, hB.symm⟩
private theorem bvpGet_pair_l {bs : List UInt8} {n op w : Nat} {a b : Val i64}
    (h0 : BvpGetRes bs n op w 0 a) (h1 : BvpGetRes bs n op w 1 b) (ha : a.toNat < u32At bs 3) :
    BvpBinOk bs n op w a.toNat b.toNat := by
  obtain ⟨hL, hO, hW, hA⟩ := bvpGet_lt h0 ha
  obtain ⟨_, _, _, hB⟩ := h1.resolve_left fun ⟨_, hNot⟩ => hNot ⟨hL, hO, hW⟩
  exact ⟨hL, hO, hW, hA.symm, hB.symm⟩
private theorem bvpGet_pair_ne {bs : List UInt8} {n op w : Nat} {a b : Val i64}
    (h0 : BvpGetRes bs n op w 0 a) (h1 : BvpGetRes bs n op w 1 b)
    (ha : a ≠ 0xFFFFFFFF#64) (hb : b ≠ 0xFFFFFFFF#64) : BvpBinOk bs n op w a.toNat b.toNat := by
  obtain ⟨hL, hO, hW, hA⟩ := bvpGet_ne h0 ha; obtain ⟨_, _, _, hB⟩ := bvpGet_ne h1 hb
  exact ⟨hL, hO, hW, hA.symm, hB.symm⟩
private theorem bvpML_lt {bs : List UInt8} {n op w a : Nat} {r : Val i64}
    (h : BvpMatchLRes bs n op w a r) (hlt : r.toNat < u32At bs 3) :
    BvpBinOk bs n op w a r.toNat := by
  obtain ⟨hL, hO, hW, hA, hB⟩ := h.resolve_left fun hr => bvp_none_lt_absurd (hr ▸ hlt)
  exact ⟨hL, hO, hW, hA, hB.symm⟩
private theorem bvpMR_lt {bs : List UInt8} {n op w b : Nat} {r : Val i64}
    (h : BvpMatchRRes bs n op w b r) (hlt : r.toNat < u32At bs 3) :
    BvpBinOk bs n op w r.toNat b := by
  obtain ⟨hL, hO, hW, hB, hA⟩ := h.resolve_left fun hr => bvp_none_lt_absurd (hr ▸ hlt)
  exact ⟨hL, hO, hW, hA.symm, hB⟩
private theorem bvpBin_w_rw {bs : List UInt8} {n op w1 w2 a b : Nat}
    (h : BvpBinOk bs n op w1 a b) (hw : w1 = w2) : BvpBinOk bs n op w2 a b := hw ▸ h
section BvpEvalOk
variable {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
  {nodes : BinTree ProgNode} {prog : BVLogicalExpr} (hp : ParsedBVP1 bs vars cwords nodes prog)
include hp
private theorem bvpEvalBool_bnot_get {n : Nat} {c : Val i64} {assign : BVExpr.Assignment} {P : Prop}
    (hg : BvpGetRes bs n opBNot 1 0 c) (hcL : c.toNat < u32At bs 3)
    (hev : BvpEvalBool nodes assign c.toNat P) : BvpEvalBool nodes assign n (¬ P) := by
  obtain ⟨hL, hO, hW, hA⟩ := bvpGet_lt hg hcL; exact bvpEvalBool_bnot hp hL hO hW hA.symm hev
private theorem bvpEvalBool_pred_ok {n op a b w : Nat} {assign : BVExpr.Assignment} {x y : BitVec w}
    (h : BvpBinOk bs n op 1 a b) (hx : BvpEvalBv nodes assign a w x)
    (hy : BvpEvalBv nodes assign b w y) :
    (op = opEq → BvpEvalBool nodes assign n (x = y)) ∧
    (op = opUlt → BvpEvalBool nodes assign n (Bv.bvult x y)) :=
  bvpEvalBool_pred hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hx hy
private theorem bvpEvalBool_gate_ok {n op a b : Nat} {assign : BVExpr.Assignment} {P Q : Prop}
    (h : BvpBinOk bs n op 1 a b) (hP : BvpEvalBool nodes assign a P)
    (hQ : BvpEvalBool nodes assign b Q) :
    (op = opGateAnd → BvpEvalBool nodes assign n (P ∧ Q)) ∧
    (op = opGateOr → BvpEvalBool nodes assign n (P ∨ Q)) ∧
    (op = opGateXor → BvpEvalBool nodes assign n (Core.smtXor P Q)) ∧
    (op = opGateBeq → BvpEvalBool nodes assign n (P ↔ Q)) :=
  bvpEvalBool_gate hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hP hQ
private theorem bvpEvalBv_bin_ok {n op w a b : Nat} {assign : BVExpr.Assignment} {x y : BitVec w}
    (h : BvpBinOk bs n op w a b) (hx : BvpEvalBv nodes assign a w x)
    (hy : BvpEvalBv nodes assign b w y) :
    (op = opXor → BvpEvalBv nodes assign n w (x ^^^ y)) ∧
    (op = opAdd → BvpEvalBv nodes assign n w (x + y)) ∧
    (op = opMul → BvpEvalBv nodes assign n w (x * y)) := by
  have hb := bvpEvalBv_bin hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hx hy
  exact ⟨hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩
end BvpEvalOk
private theorem child3_ne_none_of_bin {bs : List UInt8} (hv : ValidBVP1 bs) {nid op w a b1 : Nat}
    (h : BvpBinOk bs nid op w a b1)
    (hop : op = opEq ∨ op = opGateBeq ∨ op = opGateXor ∨ op = opGateAnd ∨ op = opGateOr) :
    b1 ≠ 0xFFFFFFFF := by
  obtain ⟨hL, hO, _, _, hB⟩ := h
  have hlt := (bvp_child_lt_nid hv hL).2.2.2.2.2.1 (by
    rcases hop with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl hO)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl hO)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hO))))))))))))))))
  exact child_ne_none_of_lt hL (hB ▸ hlt.2)

private theorem artNodeCtx_elim {P : Prop} {workPtr progPtr tmapPtr : BitVec 64} {d : DagView}
    {progBytes tmapBs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {nTmap : Nat} {m : Mem 64}
    {tid : Val i32} {nr : NodeRec}
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    (htidD : tid.toNat < d.nNodes) (hnr : d.nodeRec? tid.toNat = some nr)
    (hk : ∀ {wfMode in0Ptr certPtr rom allSorts allSyms allNodes} {ws : CpcWork}
      {Rst Rdag bval₀ ival₀ holds₀} (in0 cert : List UInt8),
      RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes →
      RawDagFramed true in0Ptr in0 certPtr cert → rawNodeBound true in0 cert = d.nNodes →
      ws.state.in0_ptr = in0Ptr → ws.state.cert_ptr = certPtr →
      (bytes workPtr ws.state.toBytes ⋆ Rst) m →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m →
      (∀ nid < d.nNodes, (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
        SortPackMatches (d.nodeSortExt nid) (rawNodeSpack in0 cert nid)) →
      (rawNodeRec in0 cert tid.toNat).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert tid.toNat).a1 = nr.a1.toBitVec →
      ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat →
      ((rawNodeRec in0 cert tid.toNat).op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat →
      (nr.ar = .inline1 → nr.a0.toNat < tid.toNat) →
      (nr.ar = .pooled → nr.op = NodeOp.ite.toUInt16 → nr.a1 = 3 →
        ∀ j < 3, ∀ hj : nr.a0.toNat + j < (d.poolForNode tid.toNat).size,
          ((d.poolForNode tid.toNat)[nr.a0.toNat + j]'hj).toNat < tid.toNat) →
      ArtDagHom d bval₀ ival₀ holds₀ → P) : P := by
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  obtain ⟨bval₀, ival₀, holds₀, hHom₀⟩ := artDagHom_exists_of_rawDagCtx hctx
  obtain ⟨hdag, hnbEq, _, hstIn0, hstCert, _, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup hctx hstEq hmFull
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, hIn1B, _, hPoolB, _, _, _⟩
  exact hk in0 cert hctx hdag hnbEq hstIn0 hstCert hmSt hmDag hspAll ha0Eq ha1Eq hopEq harEq
    (fun h => (hIn1B h).1)
    (fun harP hopIte ha13 j hj hlt => by
      rcases (hPoolB harP).2 with ⟨hdt, _⟩ | ⟨_, _, hch⟩
      · rw [hopIte] at hdt; cases hdt
      · exact hch j (by rw [ha13]; exact hj) hlt) hHom₀

section ArtHomProj
variable {d : DagView} {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int}
  {holds : Nat → Prop} {i : Nat} {nr : NodeRec}
  (h : ArtDagHom d bval ival holds) (hi : i < d.nNodes) (hnr : d.nodeRec? i = some nr)
include h hi hnr
private theorem artHom_in2_and (har : nr.ar = .inline2) (hop : nr.op = NodeOp.and.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = .bool ∧
    d.nodeSortExt nr.a1.toNat = .bool ∧ (holds i ↔ holds nr.a0.toNat ∧ holds nr.a1.toNat) :=
  (h.in2BoolCmp i hi nr hnr har).1 hop
private theorem artHom_in2_or (har : nr.ar = .inline2) (hop : nr.op = NodeOp.or.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = .bool ∧
    d.nodeSortExt nr.a1.toNat = .bool ∧ (holds i ↔ holds nr.a0.toNat ∨ holds nr.a1.toNat) :=
  (h.in2BoolCmp i hi nr hnr har).2.1 hop
private theorem artHom_in2_xor (har : nr.ar = .inline2) (hop : nr.op = NodeOp.xor.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = .bool ∧
    d.nodeSortExt nr.a1.toNat = .bool ∧
    (holds i ↔ Core.smtXor (holds nr.a0.toNat) (holds nr.a1.toNat)) :=
  (h.in2BoolCmp i hi nr hnr har).2.2.1 hop
private theorem artHom_in2_imp (har : nr.ar = .inline2) (hop : nr.op = NodeOp.implies.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = .bool ∧
    d.nodeSortExt nr.a1.toNat = .bool ∧ (holds i ↔ (holds nr.a0.toNat → holds nr.a1.toNat)) :=
  (h.in2BoolCmp i hi nr hnr har).2.2.2.1 hop
private theorem artHom_in2_eq_info (har : nr.ar = .inline2) (hop : nr.op = NodeOp.eq.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat :=
  let r := (h.in2BoolCmp i hi nr hnr har).2.2.2.2.1 hop; ⟨r.1, r.2.1, r.2.2.1⟩
private theorem artHom_in2_eq_int (har : nr.ar = .inline2) (hop : nr.op = NodeOp.eq.toUInt16)
    (hs0 : d.nodeSortExt nr.a0.toNat = .int) : holds i ↔ ival nr.a0.toNat = ival nr.a1.toNat :=
  ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.1 hop).2.2.2.1 hs0
private theorem artHom_in2_eq_bool (har : nr.ar = .inline2) (hop : nr.op = NodeOp.eq.toUInt16)
    (hs0 : d.nodeSortExt nr.a0.toNat = .bool) :
    holds i ↔ (holds nr.a0.toNat ↔ holds nr.a1.toNat) :=
  ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.1 hop).2.2.2.2.1 hs0
private theorem artHom_in2_eq_bv (har : nr.ar = .inline2) (hop : nr.op = NodeOp.eq.toUInt16)
    {w : Nat} (hs0 : d.nodeSortExt nr.a0.toNat = .bv w) :
    holds i ↔ bval w nr.a0.toNat = bval w nr.a1.toNat :=
  ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.1 hop).2.2.2.2.2 w hs0
private theorem artHom_in2_dist_info (har : nr.ar = .inline2)
    (hop : nr.op = NodeOp.distinct.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat :=
  let r := (h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.1 hop; ⟨r.1, r.2.1, r.2.2.1⟩
private theorem artHom_in2_dist_bool (har : nr.ar = .inline2)
    (hop : nr.op = NodeOp.distinct.toUInt16) (hs0 : d.nodeSortExt nr.a0.toNat = .bool) :
    holds i ↔ ¬ (holds nr.a0.toNat ↔ holds nr.a1.toNat) :=
  ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.1 hop).2.2.2.1 hs0
private theorem artHom_in2_dist_bv (har : nr.ar = .inline2)
    (hop : nr.op = NodeOp.distinct.toUInt16) {w : Nat} (hs0 : d.nodeSortExt nr.a0.toNat = .bv w) :
    holds i ↔ bval w nr.a0.toNat ≠ bval w nr.a1.toNat :=
  ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.1 hop).2.2.2.2 w hs0
private theorem artHom_intCmp_info (har : nr.ar = .inline2)
    (his : IsIntCmpOp nr.op) (hne : nr.op ≠ NodeOp.eq.toUInt16) :
    nr.a0.toBitVec.toNat < i ∧ nr.a1.toBitVec.toNat < i ∧
    d.nodeSortExt nr.a0.toBitVec.toNat = .int ∧ d.nodeSortExt nr.a1.toBitVec.toNat = .int := by
  obtain ⟨h0, h1, hs0, hs1, _⟩ := (h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.2.1 his hne
  rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec]; exact ⟨h0, h1, hs0, hs1⟩
private theorem artHom_intLt (har : nr.ar = .inline2) (hop : nr.op = NodeOp.intLt.toUInt16) :
    holds i ↔ ival nr.a0.toNat < ival nr.a1.toNat :=
  ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.2.1
    (by unfold IsIntCmpOp; rw [hop]; decide) (by rw [hop]; decide)).2.2.2.2.2.1 hop
private theorem artHom_intGt (har : nr.ar = .inline2) (hop : nr.op = NodeOp.intGt.toUInt16) :
    holds i ↔ ival nr.a1.toNat < ival nr.a0.toNat :=
  ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.2.1
    (by unfold IsIntCmpOp; rw [hop]; decide) (by rw [hop]; decide)).2.2.2.2.2.2.2 hop
private theorem artHom_intLe (har : nr.ar = .inline2) (hop : nr.op = NodeOp.intLe.toUInt16) :
    holds i ↔ ival nr.a0.toNat ≤ ival nr.a1.toNat :=
  ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.2.1
    (by unfold IsIntCmpOp; rw [hop]; decide) (by rw [hop]; decide)).2.2.2.2.1 hop
private theorem artHom_intGe (har : nr.ar = .inline2) (hop : nr.op = NodeOp.intGe.toUInt16) :
    holds i ↔ ival nr.a1.toNat ≤ ival nr.a0.toNat :=
  ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.2.1
    (by unfold IsIntCmpOp; rw [hop]; decide) (by rw [hop]; decide)).2.2.2.2.2.2.1 hop
private theorem artHom_bvPred_bounds (har : nr.ar = .inline2)
    (hlo : 0x005C ≤ nr.op.toNat) (hhi : nr.op.toNat ≤ 0x006A) :
    ∃ w > 0, nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w :=
  (h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.2.2.2 ⟨hlo, hhi⟩
private theorem artHom_bvPred_iff (har : nr.ar = .inline2) {w : Nat} (hwPos : 0 < w)
    (hs0 : d.nodeSortExt nr.a0.toNat = .bv w) {P : Prop}
    (hev : evalArtBvPredOp? nr.op (bval w nr.a0.toNat) (bval w nr.a1.toNat) = some P) :
    holds i ↔ P := ((h.in2BoolCmp i hi nr hnr har).2.2.2.2.2.2.2.1 P ⟨w, hwPos, hs0, hev⟩).2.2.2
private theorem artHom_in1_bvnego (har : nr.ar = .inline1) (hop : nr.op = NodeOp.bvnego.toUInt16) :
    ∃ w > 0, d.nodeSortExt nr.a0.toNat = .bv w ∧ (holds i ↔ Bv.bvnego (bval w nr.a0.toNat)) :=
  (h.in1 i hi nr hnr har).2.2.2.2.2.1 hop
end ArtHomProj

section Art3CallWrappers
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  {workPtr progPtr tmapPtr : BitVec 64} {d : DagView} {progBytes tmapBs : List UInt8}
  {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
  {prog : BVLogicalExpr} {nTmap : Nat} {k : Tup Val [i64] → Expr Val Cont [i64]}

private theorem wp_bvp_get (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aO aW aF : Arg Val i64} (haP : aP.val = progPtr) (hfld : aF.val.toNat < 3)
    (hk : ∀ r, BvpGetRes progBytes aN.val.toNat aO.val.toNat aW.val.toNat aF.val.toNat r →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_get_arg"
      (aP, aN, aO, aW, aF, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hGet _ m _ X ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hfld, hmProg, hk⟩
private theorem wp_bvp_ml (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aO aW aA : Arg Val i64} (haP : aP.val = progPtr)
    (hk : ∀ r, BvpMatchLRes progBytes aN.val.toNat aO.val.toNat aW.val.toNat aA.val.toNat r →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_match_l"
      (aP, aN, aO, aW, aA, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hML _ m _ X ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_mr (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aO aW aB : Arg Val i64} (haP : aP.val = progPtr)
    (hk : ∀ r, BvpMatchRRes progBytes aN.val.toNat aO.val.toNat aW.val.toNat aB.val.toNat r →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_match_r"
      (aP, aN, aO, aW, aB, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hMR _ m _ X ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_mu (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aO aW aA : Arg Val i64} (haP : aP.val = progPtr)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → BvpUnOk progBytes aN.val.toNat aO.val.toNat aW.val.toNat aA.val.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_match_un"
      (aP, aN, aO, aW, aA, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hMU _ m _ X ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_mb (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aO aW aA aB : Arg Val i64} (haP : aP.val = progPtr)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        BvpBinOk progBytes aN.val.toNat aO.val.toNat aW.val.toNat aA.val.toNat aB.val.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) "cpc_bvp_match_bin"
      (aP, aN, aO, aW, aA, aB, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hMB _ m _ X ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_cs (hCS : Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aW aI : Arg Val i64} (haP : aP.val = progPtr)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → aN.val.toNat < u32At progBytes 3 ∧
        0 < aW.val.toNat ∧ ∀ assign, BvpEvalBv nodes assign aN.val.toNat aW.val.toNat
          (if aI.val = 0#64 then BitVec.allOnes aW.val.toNat else BitVec.intMin aW.val.toNat)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) "cpc_bvp_check_const_special"
      (aP, aN, aW, aI, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hCS _ m _ X ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed,
    hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_ext (hExt : Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aXw aX aKS : Arg Val i64} (haP : aP.val = progPtr) (hxwPos : 0 < aXw.val.toNat)
    (hsum60 : aXw.val.toNat + (aKS.val >>> 1).toNat < 2 ^ 60)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → ∀ assign (vx : BitVec aXw.val.toNat),
        BvpEvalBv nodes assign aX.val.toNat aXw.val.toNat vx → let kN := (aKS.val >>> 1).toNat
        BvpEvalBv nodes assign aN.val.toNat (aXw.val.toNat + kN)
          (if (aKS.val &&& 1#64) != 0#64 then BitVec.signExtend (aXw.val.toNat + kN) vx
           else BitVec.zeroExtend (aXw.val.toNat + kN) vx)) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_check_ext"
      (aP, aN, aXw, aX, aKS, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hExt _ m _ X ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed,
    hP.progFit.1, hP.progFit.2, hxwPos, hsum60, hmProg, hk⟩
private theorem wp_bvp_hdr32 (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aOff : Arg Val i64} {idx : Nat} (haP : aP.val = progPtr) (haOff : aOff.val.toNat = 4 * idx)
    (hidx : 4 * idx + 4 ≤ 32) (hk : wp Γ Q X (k (auxRd32 progBytes (4 * idx), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aP, aOff, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]
  refine hAux32 _ m _ X ⟨progPtr, progBytes, 0, Rp, by simp [haP], hP.progFit.2,
    by rw [Nat.zero_add, haOff]; exact Nat.le_trans hidx (bvp_valid_bounds hP.parsed.valid).1,
    hmProg, ?_⟩; rwa [Nat.zero_add, haOff]
private theorem wp_bvp_node_f1 (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP : Arg Val i64} {nid : Nat} {noff : Val i64} (haP : aP.val = progPtr)
    (hLt : nid < u32At progBytes 3) (hnoff : noff.toNat = bvpNodeByteOff progBytes nid)
    (hk : wp Γ Q X (k (auxRd32 progBytes (bvpNodeByteOff progBytes nid + 4), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aP, Arg.var (noff + (4 : Val i64)), ()) k)
      m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  have hb1 := bvp_node_in_bounds hP.parsed.valid hLt (f := 1) (by decide)
  have hlt64 : noff.toNat + (4 : Val i64).toNat < 2 ^ 64 := by
    rw [hnoff, show (4 : Val i64).toNat = 4 from rfl]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hb1)
      (Nat.lt_trans hP.progFit.1 (by decide))
  have hnoff4 : (noff + (4 : Val i64)).toNat = bvpNodeByteOff progBytes nid + 4 := by
    rw [bv64_add_toNat hlt64, hnoff]; rfl
  apply wp_call_of_spec; dsimp only [vals]; rw [haP]; dsimp only [Arg.val]
  refine hAux32 _ m _ X ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2,
    by rw [Nat.zero_add, hnoff4]; exact hb1, hmProg, ?_⟩; rwa [Nat.zero_add, hnoff4]
private theorem wp_bvp_int_proj (hIntProj : Γ.Has "cpc_bvp_check_int_proj" cpcBvpCheckIntProjSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aW aP aT aB aWS : Arg Val i64} {aTid : Arg Val i32} (haW : aW.val = workPtr)
    (haP : aP.val = progPtr) (haT : aT.val = tmapPtr) (htidT : aTid.val.toNat < nTmap)
    (hsInt : d.nodeSortExt aTid.val.toNat = .int) (hw32 : (aWS.val >>> 1).toNat < 2 ^ 32)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → 0 < (aWS.val >>> 1).toNat ∧
        ∀ bval ival holds assign, ArtDagHom d bval ival holds →
          ArtDagTmapValid d bval holds assign nodes tmapBs aTid.val.toNat →
          BvpEvalBv nodes assign aB.val.toNat (aWS.val >>> 1).toNat
            (BitVec.ofInt (aWS.val >>> 1).toNat (ival aTid.val.toNat)) ∧
          (((aWS.val &&& 1#64) != 0#64) = true →
            (BitVec.ofInt (aWS.val >>> 1).toNat (ival aTid.val.toNat)).toInt =
              ival aTid.val.toNat)) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i32, i64, i64]) "cpc_bvp_check_int_proj"
      (aW, aP, aT, aTid, aB, aWS, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haP, haT]
  exact hIntProj _ m _ X ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap,
    hP, htidT, hsInt, hw32, hk⟩
private theorem wp_bvp_int_slt (hIntSlt : Γ.Has "cpc_bvp_check_int_slt" cpcBvpCheckIntSltSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aW aP aT aC : Arg Val i64} {aT0 aT1 : Arg Val i32} {bound : Nat} (haW : aW.val = workPtr)
    (haP : aP.val = progPtr) (haT : aT.val = tmapPtr) (hbndLe : bound ≤ nTmap)
    (ht0B : aT0.val.toNat < bound) (ht1B : aT1.val.toNat < bound)
    (hs0Int : d.nodeSortExt aT0.val.toNat = .int) (hs1Int : d.nodeSortExt aT1.val.toNat = .int)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → aC.val.toNat < u32At progBytes 3 ∧
        ∀ bval ival holds assign, ArtDagHom d bval ival holds →
          ArtDagTmapValid d bval holds assign nodes tmapBs bound →
          BvpEvalBool nodes assign aC.val.toNat (ival aT0.val.toNat < ival aT1.val.toNat)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i32, i32]) "cpc_bvp_check_int_slt"
      (aW, aP, aT, aC, aT0, aT1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haP, haT]
  exact hIntSlt _ m _ X ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, bound,
    hP, hbndLe, ht0B, ht1B, hs0Int, hs1Int, hk⟩
private theorem wp_bvp_slt_node (hSltN : Γ.Has "cpc_bvp_check_bv_slt_node" cpcBvpCheckBvSltNodeSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aC aW aL aR : Arg Val i64} (haP : aP.val = progPtr) (hwPos : 0 < aW.val.toNat)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → aC.val.toNat < u32At progBytes 3 ∧
        ∀ assign (vl vr : BitVec aW.val.toNat),
          BvpEvalBv nodes assign aL.val.toNat aW.val.toNat vl →
          BvpEvalBv nodes assign aR.val.toNat aW.val.toNat vr →
          BvpEvalBool nodes assign aC.val.toNat (Bv.bvslt vl vr)) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_check_bv_slt_node"
      (aP, aC, aW, aL, aR, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hSltN _ m _ X ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed,
    hP.progFit.1, hP.progFit.2, hwPos, hmProg, hk⟩
end Art3CallWrappers

/-! ## 2. WP Proofs for `cpc_bvp_check_int_slt` (`18`) & `cpc_bvp_check_int_cmp` (`19`) -/

private c0_subexpr_slice! intSltSlice from cpc_bvp_check_int_slt_body at []
  cut [kSltMid at [to_jnz, jnzF, to_jnz, jnzF, after_call "cpc_bvp_node_off",
                   after_call "cpc_aux_rd32"]]

public theorem cpc_bvp_check_int_slt_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hNoff : Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hCS : Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec)
    (hIntProj : Γ.Has "cpc_bvp_check_int_proj" cpcBvpCheckIntProjSpec) :
    ∀ xs m Q X, cpcBvpCheckIntSltSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_int_slt_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, cmpNid, t0, t1, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, bound,
     hP, hbndLe, ht0B, ht1B, hs0Int, hs1Int, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  fsplit_wp intSltSlice_eq
  refine wp_let_tail1 fun kSltMid hkMid => ?_
  unfold intSltSlice; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun fx hfx => ?_; c0s
  refine wp_bvp_hdr32 (idx := 3) hAux32 hP rfl rfl (by decide) ?_; c0s
  refine wp_jnz_lt_ret hret0 fun hfxLt => ?_; rw [bvp_aux_hdr] at hfxLt
  c0s; refine wp_bvp_get hGet hP rfl (by decide) fun fy hfy => ?_; c0s
  refine wp_bvp_hdr32 (idx := 3) hAux32 hP rfl rfl (by decide) ?_; c0s
  refine wp_jnz_lt_ret hret0 fun hfyLt => ?_; rw [bvp_aux_hdr] at hfyLt
  have hC := bvpGet_pair_l hfx hfy hfxLt
  c0call hNoff; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hfxLt,
    hmProg, fun noff hnoff => ?_⟩; c0s
  refine wp_bvp_node_f1 hAux32 hP rfl hfxLt hnoff ?_
  let wBv := auxRd32 progBytes (bvpNodeByteOff progBytes fx.toNat + 4)
  have hw32 : wBv.toNat < 2 ^ 32 := auxRd32_lt _ _
  have hshW := bv_shl1_props (d := wBv) (Nat.lt_trans hw32 (by decide))
  rw [← hkMid]; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun b0 hb0 => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun im0 him0 => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun b1 hb1 => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun im1 him1 => ?_; c0s
  refine wp_bvp_cs hCS hP rfl fun rc0 hrc0 hok0 => ?_; c0s
  refine wp_jnz_rc1_ret hret0 hrc0 hok0 fun ⟨him0Lt, hwPos, him0Ev⟩ => ?_; c0s
  refine wp_bvp_cs hCS hP rfl fun rc1 hrc1 hok1 => ?_; c0s
  refine wp_jnz_rc1_ret hret0 hrc1 hok1 fun ⟨him1Lt, _, him1Ev⟩ => ?_; c0s
  have hX := bvpGet_pair_r hb0 him0 him0Lt
  have hY := bvpGet_pair_r hb1 him1 him1Lt
  have hwSh32 : (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat < 2 ^ 32 := by
    rw [hshW.2.2.1]; exact hw32
  refine wp_bvp_int_proj hIntProj hP rfl rfl rfl (Nat.lt_of_lt_of_le ht0B hbndLe) hs0Int hwSh32
    fun rc2 hrc2 hok2 => ?_; c0s
  refine wp_jnz_rc1_ret hret0 hrc2 hok2 fun ⟨_, hp0⟩ => ?_; c0s
  refine wp_bvp_int_proj hIntProj hP rfl rfl rfl (Nat.lt_of_lt_of_le ht1B hbndLe) hs1Int hwSh32
    fun rc3 hrc3 hok3 => ?_; c0s
  refine hQ rc3 hrc3 fun h3 => ⟨hC.1, fun bval ival holds assign hHom htmap => ?_⟩
  obtain ⟨hev0, hsafe0⟩ := hp0 bval ival holds assign hHom (artTmap_mono (Nat.le_of_lt ht0B) htmap)
  obtain ⟨hev1, hsafe1⟩ := (hok3 h3).2 bval ival holds assign hHom
    (artTmap_mono (Nat.le_of_lt ht1B) htmap)
  have h0' := int_proj_cast_w hshW.2.2.1 hev0 (hsafe0 hshW.2.2.2)
  have h1' := int_proj_cast_w hshW.2.2.1 hev1 (hsafe1 hshW.2.2.2)
  have him0' : BvpEvalBv nodes assign im0.toNat wBv.toNat (BitVec.intMin wBv.toNat) := by
    simpa using him0Ev assign
  have him1' : BvpEvalBv nodes assign im1.toNat wBv.toNat (BitVec.intMin wBv.toNat) := by
    simpa using him1Ev assign
  have hfxEv := (bvpEvalBv_bin_ok hP.parsed hX h0'.1 him0').1 rfl
  have hfyEv := (bvpEvalBv_bin_ok hP.parsed hY h1'.1 him1').1 rfl
  exact bvpEval_int_slt_of_bv (bvpEval_bv_slt hwPos
    ((bvpEvalBool_pred_ok hP.parsed hC hfxEv hfyEv).2 rfl)) h0'.2 h1'.2

private c0_subexpr_slice! intCmpSlice from cpc_bvp_check_int_cmp_body at []
  cut [kCmpEq at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzT],
       kCmpIne at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF]]

public theorem cpc_bvp_check_int_cmp_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hNoff : Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hIntProj : Γ.Has "cpc_bvp_check_int_proj" cpcBvpCheckIntProjSpec)
    (hIntSlt : Γ.Has "cpc_bvp_check_int_slt" cpcBvpCheckIntSltSpec) :
    ∀ xs m Q X, cpcBvpCheckIntCmpSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_int_cmp_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr,
     hP, htidT, hsTid, hnr, hEqInt, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  refine artNodeCtx_elim hP htidD hnr fun _ _ _ hdag hnbEq hstIn0 hstCert hmSt hmDag _ ha0Eq ha1Eq
      hopEq harEq _ _ hHom₀ => ?_
  fsplit_wp intCmpSlice_eq
  refine wp_let_tail2 fun kCmpEq kCmpIne hkEq hkIne => ?_
  unfold intCmpSlice; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s; refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s; refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_jnz_eq_ret hret0 fun har2B => ?_
  have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq har2B rfl
  c0s; refine wp_jnz_split' (fun hopEqB => ?_) (fun _ => ?_)
  · rw [← hkEq]
    have hopEqOp : nr.op = NodeOp.eq.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopEqB) rfl
    have hs0Int : d.nodeSortExt nr.a0.toNat = .int := hEqInt har2 hopEqOp
    obtain ⟨ha0Lt, ha1Lt, hsEq⟩ := artHom_in2_eq_info hHom₀ htidD hnr har2 hopEqOp
    have hs1Int : d.nodeSortExt nr.a1.toNat = .int := hsEq.symm.trans hs0Int
    c0s; refine wp_bvp_get hGet hP rfl (by decide) fun lhs hlhs => ?_; c0s
    refine wp_bvp_hdr32 (idx := 3) hAux32 hP rfl rfl (by decide) ?_; c0s
    refine wp_jnz_lt_ret hret0 fun hlhsLt => ?_; rw [bvp_aux_hdr] at hlhsLt
    c0s; refine wp_bvp_get hGet hP rfl (by decide) fun rhs hrhs => ?_; c0s
    refine wp_jnz_ne_ret hret0 fun hrhsNe => ?_
    have hE := bvpGet_pair_l hlhs hrhs hlhsLt
    c0call hNoff; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hlhsLt,
      hmProg, fun noff hnoff => ?_⟩; c0s
    refine wp_bvp_node_f1 hAux32 hP rfl hlhsLt hnoff ?_
    let wBv := auxRd32 progBytes (bvpNodeByteOff progBytes lhs.toNat + 4)
    have hw32 : wBv.toNat < 2 ^ 32 := auxRd32_lt _ _
    have hshW := bv_shl1_props (d := wBv) (Nat.lt_trans hw32 (by decide))
    have hwSh32 : (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat < 2 ^ 32 := by
      rw [hshW.2.2.1]; exact hw32
    c0s; refine wp_bvp_int_proj hIntProj hP rfl rfl rfl
      (by rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidT)
      (by rw [UInt32.toNat_toBitVec]; exact hs0Int) hwSh32 fun rc1 hrc1 hok1 => ?_; c0s
    refine wp_jnz_rc1_ret hret0 hrc1 hok1 fun ⟨_, hp0⟩ => ?_; c0s
    refine wp_bvp_int_proj hIntProj hP rfl rfl rfl
      (by rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha1Lt htidT)
      (by rw [UInt32.toNat_toBitVec]; exact hs1Int) hwSh32 fun rc2 hrc2 hok2 => ?_; c0s
    refine hQ rc2 hrc2 fun h2 bval ival holds assign hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    have ha0Lt' : nr.a0.toBitVec.toNat < tid.toNat := by rw [UInt32.toNat_toBitVec]; exact ha0Lt
    have ha1Lt' : nr.a1.toBitVec.toNat < tid.toNat := by rw [UInt32.toNat_toBitVec]; exact ha1Lt
    obtain ⟨hev0, hsafe0⟩ := hp0 bval ival holds assign hHom
      (artTmap_mono (Nat.le_of_lt ha0Lt') htmap)
    obtain ⟨hev1, hsafe1⟩ := (hok2 h2).2 bval ival holds assign hHom
      (artTmap_mono (Nat.le_of_lt ha1Lt') htmap)
    rw [UInt32.toNat_toBitVec] at hev0 hsafe0 hev1 hsafe1
    have h0' := int_proj_cast_w hshW.2.2.1 hev0 (hsafe0 hshW.2.2.2)
    have h1' := int_proj_cast_w hshW.2.2.1 hev1 (hsafe1 hshW.2.2.2)
    exact bvpEvalBool_iff_congr
      (bvpEval_int_eq_of_bv ((bvpEvalBool_pred_ok hP.parsed hE h0'.1 h1'.1).1 rfl) h0'.2 h1'.2)
      (artHom_in2_eq_int hHom htidD hnr har2 hopEqOp hs0Int).symm
  · rw [← hkIne]
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · have hop : nr.op = NodeOp.intLt.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
      obtain ⟨ha0, ha1, hs0, hs1⟩ := artHom_intCmp_info hHom₀ htidD hnr har2
        (by unfold IsIntCmpOp; rw [hop]; decide) (by rw [hop]; decide)
      c0s; refine wp_bvp_int_slt hIntSlt hP rfl rfl rfl (Nat.le_of_lt htidT) ha0 ha1 hs0 hs1
        fun rc hrc hok => ?_; c0s
      refine hQ rc hrc fun h1 bval ival holds assign hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      have hslt := (hok h1).2 bval ival holds assign hHom htmap
      rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at hslt
      exact bvpEvalBool_iff_congr hslt (artHom_intLt hHom htidD hnr har2 hop).symm
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · have hop : nr.op = NodeOp.intGt.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
      obtain ⟨ha0, ha1, hs0, hs1⟩ := artHom_intCmp_info hHom₀ htidD hnr har2
        (by unfold IsIntCmpOp; rw [hop]; decide) (by rw [hop]; decide)
      c0s; refine wp_bvp_int_slt hIntSlt hP rfl rfl rfl (Nat.le_of_lt htidT) ha1 ha0 hs1 hs0
        fun rc hrc hok => ?_; c0s
      refine hQ rc hrc fun h1 bval ival holds assign hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      have hslt := (hok h1).2 bval ival holds assign hHom htmap
      rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at hslt
      exact bvpEvalBool_iff_congr hslt (artHom_intGt hHom htidD hnr har2 hop).symm
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · have hop : nr.op = NodeOp.intLe.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
      obtain ⟨ha0, ha1, hs0, hs1⟩ := artHom_intCmp_info hHom₀ htidD hnr har2
        (by unfold IsIntCmpOp; rw [hop]; decide) (by rw [hop]; decide)
      c0s; refine wp_bvp_get hGet hP rfl (by decide) fun cmp hcmp => ?_; c0s
      refine wp_bvp_int_slt hIntSlt hP rfl rfl rfl (Nat.le_of_lt htidT) ha1 ha0 hs1 hs0
        fun rc hrc hok => ?_; c0s
      refine hQ rc hrc fun h1 bval ival holds assign hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      have hslt := (hok h1).2 bval ival holds assign hHom htmap
      rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at hslt
      exact bvpEvalBool_iff_congr (bvpEvalBool_bnot_get hP.parsed hcmp (hok h1).1 hslt)
        (Iff.trans Int.not_lt (artHom_intLe hHom htidD hnr har2 hop).symm)
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0s; exact hret0)
    have hop : nr.op = NodeOp.intGe.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0, ha1, hs0, hs1⟩ := artHom_intCmp_info hHom₀ htidD hnr har2
      (by unfold IsIntCmpOp; rw [hop]; decide) (by rw [hop]; decide)
    c0s; refine wp_bvp_get hGet hP rfl (by decide) fun cmp hcmp => ?_; c0s
    refine wp_bvp_int_slt hIntSlt hP rfl rfl rfl (Nat.le_of_lt htidT) ha0 ha1 hs0 hs1
      fun rc hrc hok => ?_; c0s
    refine hQ rc hrc fun h1 bval ival holds assign hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    have hslt := (hok h1).2 bval ival holds assign hHom htmap
    rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at hslt
    exact bvpEvalBool_iff_congr (bvpEvalBool_bnot_get hP.parsed hcmp (hok h1).1 hslt)
      (Iff.trans Int.not_lt (artHom_intGe hHom htidD hnr har2 hop).symm)

/-! ## 3. WP Proof for `cpc_bvp_check_bool_core` (`20`) -/

private c0_subexpr_slice! boolCoreSlice from cpc_bvp_check_bool_core_body at []
  cut [kVar at [after_call "cpc_bvp_get_arg", to_group, entry],
       kIn0 at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzT],
       kIn1 at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzT],
       kPool at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
                 to_jnz, jnzT],
       kAnd at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
                to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kOr at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
               to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kXor at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
                to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kImp at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
                to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kEq at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
               to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
               to_jnz, jnzT],
       kDist at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
                 to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
                 to_jnz, jnzF]]

private theorem bvp_bool_ite_eval_ok {d : DagView} {progBytes tmapBs : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid : Nat} {nr : NodeRec}
    {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
    {assign : BVExpr.Assignment}
    (htidD : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr)
    (harP : nr.ar = .pooled) (hopIte : nr.op = NodeOp.ite.toUInt16) (ha13 : nr.a1 = 3)
    (hsTid : d.nodeSortExt tid = .bool)
    {h0Lt : nr.a0.toNat < (d.poolForNode tid).size}
    {h1Lt : nr.a0.toNat + 1 < (d.poolForNode tid).size}
    {h2Lt : nr.a0.toNat + 2 < (d.poolForNode tid).size}
    (hc0Lt : ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat < tid)
    (hc1Lt : ((d.poolForNode tid)[nr.a0.toNat + 1]'h1Lt).toNat < tid)
    (hc2Lt : ((d.poolForNode tid)[nr.a0.toNat + 2]'h2Lt).toNat < tid)
    (hb0Ne : (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat ≠
      0xFFFFFFFF)
    (hb2Ne : (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat + 2]'h2Lt).toNat)).toNat ≠
      0xFFFFFFFF)
    (hBin : BvpBinOk progBytes bvpNid opIte 1
      (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat
      (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat + 1]'h1Lt).toNat)).toNat)
    {r2 : Val i64} (hr2 : BvpGetRes progBytes bvpNid opIte 1 2 r2)
    (hr2Eq : r2 = auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat + 2]'h2Lt).toNat))
    (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid) :
    BvpEvalBool nodes assign bvpNid (holds tid) := by
  obtain ⟨hIL, hIO, hIW, hIA, hIB⟩ := hBin
  obtain ⟨_, _, _, hIC⟩ := hr2.resolve_left fun ⟨_, hNot⟩ => hNot ⟨hIL, hIO, hIW⟩
  rw [hr2Eq] at hIC
  obtain ⟨_, c0', c1', c2', hp0', hp1', hp2', _, _, _, hs0, hs1, hs2, hiffB, _⟩ :=
    (hHom.pooled tid htidD nr hnr harP).2.1 hopIte ha13
  have hc0Eq : c0' = (d.poolForNode tid)[nr.a0.toNat]'h0Lt :=
    Option.some.inj (hp0'.symm.trans (Array.getElem?_eq_getElem h0Lt))
  have hc1Eq : c1' = (d.poolForNode tid)[nr.a0.toNat + 1]'h1Lt :=
    Option.some.inj (hp1'.symm.trans (Array.getElem?_eq_getElem h1Lt))
  have hc2Eq : c2' = (d.poolForNode tid)[nr.a0.toNat + 2]'h2Lt :=
    Option.some.inj (hp2'.symm.trans (Array.getElem?_eq_getElem h2Lt))
  subst hc0Eq hc1Eq hc2Eq
  have hb1Ne : (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat + 1]'h1Lt).toNat)).toNat ≠
      0xFFFFFFFF :=
    child_ne_none_of_lt hIL (hIB ▸ ((bvp_child_lt_nid hp.valid hIL).2.2.2.2.2.2 hIO).2.1)
  have hite := bvpEvalBool_ite hp hIL hIO hIW hIA hIB hIC.symm
    (artTmap_get_bool htmap hc0Lt rfl hb0Ne hs0)
    (artTmap_get_bool htmap hc1Lt rfl hb1Ne (hs1.trans hsTid))
    (artTmap_get_bool htmap hc2Lt rfl hb2Ne (hs2.trans hsTid))
  refine bvpEvalBool_iff_congr hite (Iff.trans ?_ (hiffB hsTid).symm)
  unfold Core.smtIte
  by_cases hc : holds ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat <;> simp [hc]

local fc_recipe! stepBoolIn2GateR (ha0 ha1) := "
  c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
    (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans $ha0 htidT) ?_; c0s
  refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_; c0s
  refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
    (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans $ha1 htidT) ?_; c0s
  refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
  refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩"

public theorem cpc_bvp_check_bool_core_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hFold : Γ.Has "cpc_bvp_check_fold" cpcBvpCheckFoldSpec)
    (hIntCmp : Γ.Has "cpc_bvp_check_int_cmp" cpcBvpCheckIntCmpSpec) :
    ∀ xs m Q X, cpcBvpCheckBoolCoreSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_bool_core_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog, nVmap, nTmap,
     hP, htidT, hsTid, hvmap, hvLen, hvFit, ⟨Rv, hmVmap⟩, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  refine artNodeCtx_elim hP htidD hnr fun in0 cert hctx hdag hnbEq hstIn0 hstCert hmSt hmDag hspAll
      ha0Eq ha1Eq hopEq harEq hIn1B hIteCh hHom₀ => ?_
  fsplit_wp boolCoreSlice_eq
  refine wp_let_tail10 fun kVar kIn0 kIn1 kPool kAnd kOr kXor kImp kEq kDist
    hkVar hkIn0 hkIn1 hkPool hkAnd hkOr hkXor hkImp hkEq hkDist => ?_
  unfold boolCoreSlice; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s; refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s; refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_bvp_mr hMR hP rfl fun vn hvn => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun slot hslot => ?_
  refine art_wp_join_grp_mem (ts := []) (fun () => True) (fun ⟨⟩ _ => ?_) fun _ hJvar => by
    rw [← hkVar]; c0s
    refine wp_bvp_hdr32 (idx := 2) hAux32 hP rfl rfl (by decide) ?_; c0s
    refine wp_jnz_split' (fun hslotLtB => ?_) (fun _ => by c0s; exact hJvar () trivial)
    have hslotLt : slot.toNat < u32At progBytes 2 :=
      bvp_aux_hdr progBytes 2 ▸ jnz_lt_of_ult_t hslotLtB
    c0s; refine wp_vmap_rd32 hAux32 hvLen hvFit hmVmap rfl rfl (hvmap.1 ▸ hslotLt) ?_; c0s
    refine wp_jnz_split' (fun hvtidEqB => ?_) (fun _ => by c0s; exact hJvar () trivial)
    c0s; refine hQ 1#64 (Or.inr rfl) fun _ bval _ holds _ _ => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨hvnL, hvnO, _, hvnA⟩ := hslot.resolve_left fun ⟨hr, _⟩ => by
      rw [hr] at hslotLt; exact Nat.not_lt_of_ge (Nat.succ_le_of_lt hslotLt) (u32At_lt progBytes 2)
    obtain ⟨hbL, hbO, hbW, hbA, hbB⟩ := bvpMR_lt hvn hvnL
    have hvtid : (auxRd32 vmapBs (4 * slot.toNat)).toNat = tid.toNat := by
      have := congrArg BitVec.toNat (jnz_eq_t hvtidEqB); rwa [bv32_setWidth64_toNat] at this
    exact artVmap_eval_bool hP.parsed hvmap hbL hbO hbW hbA hbB hvnL hvnO hvnA.symm
      hvtid hsTid bval holds
  c0s; refine wp_jnz_split' (fun har0B => ?_) (fun _ => ?_)
  · rw [← hkIn0]; have har0 : nr.ar = .inline0 := arity_eq_of_bv32 harEq (jnz_eq_t har0B) rfl
    c0s; refine wp_jnz_split' (fun hopTB => ?_) (fun _ => ?_)
    · have hopT : nr.op = NodeOp.boolTrue.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopTB) rfl
      c0s; refine wp_bvp_mu hMU hP rfl fun rc hrc hok => ?_; c0s
      refine hQ rc hrc fun h1 bval _ holds hHom _ => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA⟩ := hok h1
      exact bvpEvalBool_iff_congr ((bvpEvalBool_bconst hP.parsed hL hO hW hA _).1 rfl)
        ⟨fun _ => (hHom.boolConst tid.toNat htidD nr hnr har0).1 hopT, fun _ => trivial⟩
    · c0s; refine wp_jnz_split' (fun hopFB => ?_) (fun _ => by c0s; exact hret0)
      have hopF : nr.op = NodeOp.boolFalse.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopFB) rfl
      c0s; refine wp_bvp_mu hMU hP rfl fun rc hrc hok => ?_; c0s
      refine hQ rc hrc fun h1 bval _ holds hHom _ => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA⟩ := hok h1
      exact bvpEvalBool_iff_congr ((bvpEvalBool_bconst hP.parsed hL hO hW hA _).2 rfl)
        ⟨False.elim, fun h => (hHom.boolConst tid.toNat htidD nr hnr har0).2 hopF h⟩
  c0s; refine wp_jnz_split' (fun har1B => ?_) (fun _ => ?_)
  · rw [← hkIn1]; have har1 : nr.ar = .inline1 := arity_eq_of_bv32 harEq (jnz_eq_t har1B) rfl
    have ha0Lt : nr.a0.toNat < tid.toNat := hIn1B har1
    c0s; refine wp_jnz_split' (fun hopPurB => ?_) (fun _ => ?_)
    · have hopPur : nr.op = NodeOp.purify.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopPurB) rfl
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_; c0s
      refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_; c0s
      refine wp_jnz_eq_ret hret0 fun hnidB0 => ?_; c0s
      refine hQ 1#64 (Or.inr rfl) fun _ _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hs0, hiff⟩ := ((hHom.in1 tid.toNat htidD nr hnr har1).2.1 hopPur).2 hsTid
      have hb0Ev := artTmap_get_bool htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0
      rw [← congrArg BitVec.toNat hnidB0] at hb0Ev
      exact bvpEvalBool_iff_congr hb0Ev hiff.symm
    · c0s; refine wp_jnz_split' (fun hopNotB => ?_) (fun _ => by c0s; exact hret0)
      have hopNot : nr.op = NodeOp.not.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopNotB) rfl
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_; c0s
      refine wp_bvp_mu hMU hP rfl fun rc hrc hok => ?_; c0s
      refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA⟩ := hok h1
      obtain ⟨hs0, hiff⟩ := (hHom.in1 tid.toNat htidD nr hnr har1).2.2.1 hopNot
      have hb0Ne := child_ne_none_of_lt hL (hA ▸ (bvp_child_lt_nid hP.parsed.valid hL).2.2.1 hO)
      exact bvpEvalBool_iff_congr
        (bvpEvalBool_bnot hP.parsed hL hO hW hA (artTmap_get_bool htmap ha0Lt rfl hb0Ne hs0))
        hiff.symm
  c0s; refine wp_jnz_split' (fun harPB => ?_) (fun _ => ?_)
  · rw [← hkPool]; have harP : nr.ar = .pooled := arity_eq_of_bv32 harEq (jnz_eq_t harPB) rfl
    c0s; refine wp_jnz_split' (fun hopIteB => ?_) (fun _ => ?_)
    · have hopIte : nr.op = NodeOp.ite.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopIteB) rfl
      c0s; refine wp_jnz_eq_ret hret0 fun ha13B => ?_
      have ha13 : nr.a1 = 3 := UInt32.eq_of_toBitVec_eq ha13B
      have hpoolLe := ((hHom₀.pooled tid.toNat htidD nr hnr harP).2.1 hopIte ha13).1
      c0call hPool; refine ⟨_, _, _, hdag, hmDag, ?_⟩
      have ha00 : (BitVec.setWidth 64 nr.a0.toBitVec).toNat = nr.a0.toNat := by
        rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
      have ha01 := u32_add_u64_toNat (a := nr.a0) (b := 1#64) (by decide)
      have ha02 := u32_add_u64_toNat (a := nr.a0) (b := 2#64) (by decide)
      have h0LtP := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hpoolLe
      have h1LtP := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show 1 < 3 by decide) _) hpoolLe
      have h2LtP := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show 2 < 3 by decide) _) hpoolLe
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha00 h0LtP ?_
      let c0 := (d.poolForNode tid.toNat)[nr.a0.toNat]'h0LtP
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha01 h1LtP ?_
      let c1 := (d.poolForNode tid.toNat)[nr.a0.toNat + 1]'h1LtP
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl ha02 h2LtP ?_
      let c2 := (d.poolForNode tid.toNat)[nr.a0.toNat + 2]'h2LtP
      have hc0Lt : c0.toNat < tid.toNat := by
        simpa [c0, Nat.add_zero] using hIteCh harP hopIte ha13 0 (by decide) h0LtP
      have hc1Lt : c1.toNat < tid.toNat := hIteCh harP hopIte ha13 1 (by decide) h1LtP
      have hc2Lt : c2.toNat < tid.toNat := hIteCh harP hopIte ha13 2 (by decide) h2LtP
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec c0) (Nat.lt_trans hc0Lt htidT) ?_; c0s
      refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec c1) (Nat.lt_trans hc1Lt htidT) ?_; c0s
      refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec c2) (Nat.lt_trans hc2Lt htidT) ?_; c0s
      refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_; c0s
      refine wp_jnz_ne_ret hret0 fun hb2Ne => ?_; c0s
      refine wp_bvp_mb hMB hP rfl fun rcM hrcM hokM => ?_; c0s
      refine wp_jnz_rc1_ret hret0 hrcM hokM fun hBin => ?_; c0s
      refine wp_bvp_get hGet hP rfl (by decide) fun r2 hr2 => ?_; c0s
      refine wp_jnz_eq_ret hret0 fun hr2Eq => ?_; c0s
      exact hQ 1#64 (Or.inr rfl) fun _ _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid,
        bvp_bool_ite_eval_ok hP.parsed htidD hnr harP hopIte ha13 hsTid hc0Lt hc1Lt hc2Lt
          (bv64_ne_none_toNat hb0Ne) (bv64_ne_none_toNat hb2Ne) hBin hr2 hr2Eq hHom htmap⟩⟩
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · c0call hFold; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr, hP, htidT,
        hnr, harP, Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl, hsTid⟩,
        fun rc hrc hok => by c0s; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · c0call hFold; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr, hP, htidT,
        hnr, harP, Or.inr (Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl, hsTid⟩),
        fun rc hrc hok => by c0s; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩
    c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0s; exact hret0)
    c0call hFold; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr, hP, htidT,
      hnr, harP, Or.inr (Or.inr (Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl, hsTid⟩)),
      fun rc hrc hok => by c0s; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩
  c0s; refine wp_jnz_eq_ret hret0 fun har2B => ?_
  have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq har2B rfl
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkAnd]; have hop : nr.op = NodeOp.and.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := artHom_in2_and hHom₀ htidD hnr har2 hop
    frecipe stepBoolIn2GateR ha0Lt ha1Lt
    have hBin := hok h1
    obtain ⟨_, _, hs0, hs1, hiff⟩ := artHom_in2_and hHom htidD hnr har2 hop
    have hb1Ne := child3_ne_none_of_bin hP.parsed.valid hBin (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    exact bvpEvalBool_iff_congr ((bvpEvalBool_gate_ok hP.parsed hBin
      (artTmap_get_bool htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0)
      (artTmap_get_bool htmap ha1Lt rfl hb1Ne hs1)).1 rfl) hiff.symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkOr]; have hop : nr.op = NodeOp.or.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := artHom_in2_or hHom₀ htidD hnr har2 hop
    frecipe stepBoolIn2GateR ha0Lt ha1Lt
    have hBin := hok h1
    obtain ⟨_, _, hs0, hs1, hiff⟩ := artHom_in2_or hHom htidD hnr har2 hop
    have hb1Ne := child3_ne_none_of_bin hP.parsed.valid hBin (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    exact bvpEvalBool_iff_congr ((bvpEvalBool_gate_ok hP.parsed hBin
      (artTmap_get_bool htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0)
      (artTmap_get_bool htmap ha1Lt rfl hb1Ne hs1)).2.1 rfl) hiff.symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkXor]; have hop : nr.op = NodeOp.xor.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := artHom_in2_xor hHom₀ htidD hnr har2 hop
    frecipe stepBoolIn2GateR ha0Lt ha1Lt
    have hBin := hok h1
    obtain ⟨_, _, hs0, hs1, hiff⟩ := artHom_in2_xor hHom htidD hnr har2 hop
    have hb1Ne := child3_ne_none_of_bin hP.parsed.valid hBin (Or.inr (Or.inr (Or.inl rfl)))
    exact bvpEvalBool_iff_congr ((bvpEvalBool_gate_ok hP.parsed hBin
      (artTmap_get_bool htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0)
      (artTmap_get_bool htmap ha1Lt rfl hb1Ne hs1)).2.2.1 rfl) hiff.symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkImp]
    have hopImp : nr.op = NodeOp.implies.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := artHom_in2_imp hHom₀ htidD hnr har2 hopImp
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_; c0s
    refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_; c0s
    refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_; c0s
    refine wp_jnz_ne_ret hret0 fun hb1Ne => ?_; c0s
    refine wp_bvp_mr hMR hP rfl fun nb0 hnb0 => ?_; c0s
    refine wp_bvp_mu hMU hP rfl fun rc hrc hok => ?_; c0s
    refine hQ rc hrc fun h1 _ _ holds hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨hNL, hNO, hNW, hNA⟩ := hok h1
    obtain ⟨_, _, hs0, hs1, hiff⟩ := artHom_in2_imp hHom htidD hnr har2 hopImp
    have hnbEv := bvpEvalBool_bnot hP.parsed hNL hNO hNW hNA
      (artTmap_get_bool htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0)
    have horEv := (bvpEvalBool_gate_ok hP.parsed (bvpMR_lt hnb0 hNL) hnbEv
      (artTmap_get_bool htmap ha1Lt rfl (bv64_ne_none_toNat hb1Ne) hs1)).2.1 rfl
    refine bvpEvalBool_iff_congr horEv (Iff.trans ?_ hiff.symm)
    exact ⟨fun h ha => h.elim (fun hna => absurd ha hna) id,
      fun h => (Classical.em (holds nr.a0.toNat)).elim (fun ha => Or.inr (h ha)) Or.inl⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkEq]
    have hopEqOp : nr.op = NodeOp.eq.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, hsEq0⟩ := artHom_in2_eq_info hHom₀ htidD hnr har2 hopEqOp
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
      fun hsp0 => ?_
    dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
    c0s; refine wp_jnz_split' (fun hspIntB => ?_) (fun _ => ?_)
    · have hs0Int : d.nodeSortExt nr.a0.toNat = .int := by
        have h := jnz_eq_t hspIntB; rw [UInt32.toNat_toBitVec] at h; exact hsp0.2.1.mp h
      c0call hIntCmp; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr, hP, htidT,
        hsTid, hnr, fun _ _ => hs0Int,
        fun rc hrc hok => by c0s; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_; c0s
    refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_; c0s
    refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_; c0s
    refine wp_jnz_split' (fun hspBoolB => ?_) (fun _ => ?_)
    · have hs0Bool : d.nodeSortExt nr.a0.toNat = .bool := by
        have h := jnz_eq_t hspBoolB; rw [UInt32.toNat_toBitVec] at h; exact hsp0.1.mp h
      c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
      refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      have hBin := hok h1
      have hb1Ne := child3_ne_none_of_bin hP.parsed.valid hBin (Or.inr (Or.inl rfl))
      exact bvpEvalBool_iff_congr ((bvpEvalBool_gate_ok hP.parsed hBin
        (artTmap_get_bool htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0Bool)
        (artTmap_get_bool htmap ha1Lt rfl hb1Ne (hsEq0.symm.trans hs0Bool))).2.2.2 rfl)
        (artHom_in2_eq_bool hHom htidD hnr har2 hopEqOp hs0Bool).symm
    c0s; refine wp_jnz_split' (fun hspBvB => ?_) (fun _ => by c0s; exact hret0)
    have htag3 := jnz_eq_t hspBvB; rw [UInt32.toNat_toBitVec] at htag3
    obtain ⟨w0, _, _, hs0Bv, _⟩ := spack_bv_tag_inv hsp0 htag3
    c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
    refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    have hBin := hok h1
    have hb1Ne := child3_ne_none_of_bin hP.parsed.valid hBin (Or.inl rfl)
    exact bvpEvalBool_iff_congr ((bvpEvalBool_pred_ok hP.parsed hBin
      (artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0Bv)
      (artTmap_get_bv htmap ha1Lt rfl hb1Ne (hsEq0.symm.trans hs0Bv))).1 rfl)
      (artHom_in2_eq_bv hHom htidD hnr har2 hopEqOp hs0Bv).symm
  · rw [← hkDist]; c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
    · have hopDist : nr.op = NodeOp.distinct.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
      obtain ⟨ha0Lt, ha1Lt, hsEq0⟩ := artHom_in2_dist_info hHom₀ htidD hnr har2 hopDist
      c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
        (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
        fun hsp0 => ?_
      dsimp only [Arg.val] at hsp0; rw [UInt32.toNat_toBitVec] at hsp0
      c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_; c0s
      refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_; c0s
      refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
        (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_; c0s
      refine wp_jnz_split' (fun hspBoolB => ?_) (fun _ => ?_)
      · have hs0Bool : d.nodeSortExt nr.a0.toNat = .bool := by
          have h := jnz_eq_t hspBoolB; rw [UInt32.toNat_toBitVec] at h; exact hsp0.1.mp h
        c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
        refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
        have hBin := hok h1
        have hb1Ne := child3_ne_none_of_bin hP.parsed.valid hBin (Or.inr (Or.inr (Or.inl rfl)))
        exact bvpEvalBool_iff_congr ((bvpEvalBool_gate_ok hP.parsed hBin
          (artTmap_get_bool htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0Bool)
          (artTmap_get_bool htmap ha1Lt rfl hb1Ne (hsEq0.symm.trans hs0Bool))).2.2.1 rfl)
          (Iff.trans (smtXor_iff_not_iff _ _)
            (artHom_in2_dist_bool hHom htidD hnr har2 hopDist hs0Bool).symm)
      c0s; refine wp_jnz_split' (fun hspBvB => ?_) (fun _ => by c0s; exact hret0)
      have htag3 := jnz_eq_t hspBvB; rw [UInt32.toNat_toBitVec] at htag3
      obtain ⟨w0, _, _, hs0Bv, _⟩ := spack_bv_tag_inv hsp0 htag3
      c0s; refine wp_bvp_get hGet hP rfl (by decide) fun eqN heqN => ?_; c0s
      refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
      refine hQ rc hrc fun h1 _ _ _ hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
      have hBin := hok h1
      have hb1Ne := child3_ne_none_of_bin hP.parsed.valid hBin (Or.inl rfl)
      have heqEv := (bvpEvalBool_pred_ok hP.parsed hBin
        (artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0Bv)
        (artTmap_get_bv htmap ha1Lt rfl hb1Ne (hsEq0.symm.trans hs0Bv))).1 rfl
      exact bvpEvalBool_iff_congr (bvpEvalBool_bnot_get hP.parsed heqN hBin.1 heqEv)
        (artHom_in2_dist_bv hHom htidD hnr har2 hopDist hs0Bv).symm
    refine art_wp_join_grp_mem (ts := []) (fun () => True) (fun ⟨⟩ _ => by c0s; exact hret0)
      fun _ hJret => ?_
    c0s; refine wp_jnz_split' (fun hopGeLeB => ?_) (fun _ => by c0s; exact hJret () trivial)
    c0s; refine wp_jnz_split' (fun hopLeGtB => ?_) (fun _ => by c0s; exact hJret () trivial)
    have hopLo : 0x0029 ≤ nr.op.toNat := by
      have := jnz_ge_of_ule_t hopGeLeB
      change 0x0029 ≤ ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat at this
      rwa [op_u16_toNat_eq hopEq] at this
    have hneEq : nr.op ≠ NodeOp.eq.toUInt16 := fun h => by
      rw [h] at hopLo; exact absurd hopLo (by decide)
    c0call hIntCmp; exact ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr, hP, htidT,
      hsTid, hnr, fun _ h => absurd h hneEq,
      fun rc hrc hok => by c0s; exact hQ rc hrc fun h1 b i ho => hok h1 b i ho _⟩

/-! ## 4. WP Proofs for `cpc_bvp_check_bv_slt_node` (`21`) & `cpc_bvp_check_bv_pred` (`22`) -/

public theorem cpc_bvp_check_bv_slt_node_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hCS : Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec) :
    ∀ xs m Q X, cpcBvpCheckBvSltNodeSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_bv_slt_node_body xs m Q X := by
  rintro ⟨progPtr, cmpNid, w, lhs, rhs, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hwPos, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_bvp_check_bv_slt_node_body]
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun fx hfx => ?_⟩
  c0call hGet; refine ⟨progBytes, R, hp.valid, h60, hfit, by decide, hm, fun fy hfy => ?_⟩
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun im0 him0 => ?_⟩
  c0call hML; refine ⟨progBytes, R, hp.valid, h60, hfit, hm, fun im1 him1 => ?_⟩
  c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
    fun rc0 hrc0 hok0 => ?_⟩
  c0s; refine wp_jnz_rc1_ret hret0 hrc0 hok0 fun ⟨him0Lt, _, him0Ev⟩ => ?_
  c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
    fun rc1 hrc1 hok1 => ?_⟩
  c0s; refine hQ rc1 hrc1 fun h1 => ?_
  obtain ⟨him1Lt, _, him1Ev⟩ := hok1 h1
  rcases him0 with rfl | ⟨hXL, hXO, hXW, hXA, hXB⟩; · exact absurd him0Lt bvp_none_lt_absurd
  rcases him1 with rfl | ⟨hYL, hYO, hYW, hYA, hYB⟩; · exact absurd him1Lt bvp_none_lt_absurd
  rcases hfx with ⟨rfl, _⟩ | ⟨hCL, hCO, hCW, hCA⟩; · exact absurd hXL bvp_none_lt_absurd
  rcases hfy with ⟨rfl, _⟩ | ⟨_, _, _, hCB⟩; · exact absurd hYL bvp_none_lt_absurd
  refine ⟨hCL, fun assign vl vr hvl hvr => ?_⟩
  have hi0 : BvpEvalBv nodes assign im0.toNat w.toNat (BitVec.intMin w.toNat) := by
    simpa using him0Ev assign
  have hi1 : BvpEvalBv nodes assign im1.toNat w.toNat (BitVec.intMin w.toNat) := by
    simpa using him1Ev assign
  have hfxEv := (bvpEvalBv_bin hp hXL hXO hXW hXA hXB.symm hvl hi0).2.2.1 rfl
  have hfyEv := (bvpEvalBv_bin hp hYL hYO hYW hYA hYB.symm hvr hi1).2.2.1 rfl
  have hult := (bvpEvalBool_pred hp hCL hCO hCW hCA.symm hCB.symm hfxEv hfyEv).2 rfl
  exact bvpEval_bv_slt hwPos hult

private theorem bvp_bv_w_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment} {n wn w : Nat}
    {f : (k : Nat) → BitVec k} (hw : wn = w) (h : BvpEvalBv nodes assign n wn (f wn)) :
    BvpEvalBv nodes assign n w (f w) := by subst hw; exact h

private theorem bvp_neg_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {b1 ny w wn : Nat} {y : BitVec w} (hw : wn = w) (hy : BvpEvalBv nodes assign b1 w y)
    (hf : ∀ u : BitVec wn, BvpEvalBv nodes assign b1 wn u → BvpEvalBv nodes assign ny wn (-u)) :
    BvpEvalBv nodes assign ny w (-y) := by subst hw; exact hf y hy

private theorem bvp_ext_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {bN eN w w1 k1 : Nat} {v : BitVec w} {sgn : Bool} (hw1 : w1 = w) (hk1 : k1 = w)
    (hv : BvpEvalBv nodes assign bN w v)
    (hf : ∀ u : BitVec w1, BvpEvalBv nodes assign bN w1 u →
      BvpEvalBv nodes assign eN (w1 + k1)
        (if sgn then BitVec.signExtend (w1 + k1) u else BitVec.zeroExtend (w1 + k1) u)) :
    BvpEvalBv nodes assign eN (w + w)
      (if sgn then BitVec.signExtend (w + w) v else BitVec.zeroExtend (w + w) v) := by
  subst hw1 hk1; exact hf v hv

section BvPredEval
variable {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
  {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
  (hp : ParsedBVP1 progBytes vars cwords nodes prog)
include hp

private theorem bvp_addsub_ovf_eval (isSub : Bool) {w : Nat} (hwPos : 0 < w)
    {bvpNid g0 g1 sx sy sx2 srN res : Val i64} {b0 b1 : Nat}
    {assign : BVExpr.Assignment} {x y : BitVec w}
    (h0 : BvpEvalBv nodes assign b0 w x) (h1' : BvpEvalBv nodes assign b1 w y)
    (hg0 : BvpGetRes progBytes bvpNid.toNat opGateAnd 1 0 g0)
    (hg1 : BvpGetRes progBytes bvpNid.toNat opGateAnd 1 1 g1)
    (hsx : BvpGetRes progBytes g0.toNat (if isSub then opGateXor else opGateBeq) 1 0 sx)
    (hsy : BvpGetRes progBytes g0.toNat (if isSub then opGateXor else opGateBeq) 1 1 sy)
    (hsx2 : BvpGetRes progBytes g1.toNat opGateXor 1 0 sx2)
    (hsrN : BvpGetRes progBytes g1.toNat opGateXor 1 1 srN)
    (hSx : BvpBinOk progBytes sx.toNat opGetLsbD 1 b0 (w - 1))
    (hSy : BvpBinOk progBytes sy.toNat opGetLsbD 1 b1 (w - 1))
    (hSx2 : BvpBinOk progBytes sx2.toNat opGetLsbD 1 b0 (w - 1))
    (hres : BvpMatchRRes progBytes srN.toNat opGetLsbD 1 (w - 1) res)
    (hRL : res.toNat < u32At progBytes 3)
    (hresEv : BvpEvalBv nodes assign res.toNat w (if isSub then x - y else x + y)) :
    BvpEvalBool nodes assign bvpNid.toNat (if isSub then Bv.bvssubo x y else Bv.bvsaddo x y) := by
  have hsr := bvpMR_lt hres hRL; have hG0 := bvpGet_pair_r hsx hsy hSy.1
  have hG1 := bvpGet_pair_r hsx2 hsrN hsr.1; have hN := bvpGet_pair_r hg0 hg1 hG1.1
  have hxL := bvpEvalBool_getLsbD hp hSx.1 hSx.2.1 hSx.2.2.1 hSx.2.2.2.1 hSx.2.2.2.2 h0
  have hyL := bvpEvalBool_getLsbD hp hSy.1 hSy.2.1 hSy.2.2.1 hSy.2.2.2.1 hSy.2.2.2.2 h1'
  have hx2L := bvpEvalBool_getLsbD hp hSx2.1 hSx2.2.1 hSx2.2.2.1 hSx2.2.2.2.1 hSx2.2.2.2.2 h0
  have hrL := bvpEvalBool_getLsbD hp hsr.1 hsr.2.1 hsr.2.2.1 hsr.2.2.2.1 hsr.2.2.2.2 hresEv
  have hg1Ev := (bvpEvalBool_gate_ok hp hG1 hx2L hrL).2.2.1 rfl
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hG0 hrL hg1Ev ⊢
    refine bvpEvalBool_iff_congr ((bvpEvalBool_gate_ok hp hN
      ((bvpEvalBool_gate_ok hp hG0 hxL hyL).2.2.2 rfl) hg1Ev).1 rfl) ?_
    unfold Bv.bvsaddo Core.smtXor; rw [bv_saddOverflow_eq_msb hwPos]
    cases x.getLsbD (w - 1) <;> cases y.getLsbD (w - 1) <;> cases (x + y).getLsbD (w - 1) <;> simp
  · simp only [↓reduceIte] at hG0 hrL hg1Ev ⊢
    refine bvpEvalBool_iff_congr ((bvpEvalBool_gate_ok hp hN
      ((bvpEvalBool_gate_ok hp hG0 hxL hyL).2.2.1 rfl) hg1Ev).1 rfl) ?_
    unfold Bv.bvssubo Core.smtXor; rw [bv_ssubOverflow_eq_msb hwPos]
    cases x.getLsbD (w - 1) <;> cases y.getLsbD (w - 1) <;> cases (x - y).getLsbD (w - 1) <;> simp

private theorem bvp_mulo_eval_ok (isSgn : Bool) {w : Nat} (hwPos : 0 < w) {wBv ks : Val i64}
    (hwEq : wBv.toNat = w) (hwwEq : (wBv + wBv).toNat = w + w)
    (hks : (ks >>> 1).toNat = wBv.toNat ∧ ((ks &&& 1#64) != 0#64) = isSgn)
    {bvpNid eqN hi rhs prod ex ey : Val i64} {b0 b1 : Nat}
    {assign : BVExpr.Assignment} {x y : BitVec w}
    (h0 : BvpEvalBv nodes assign b0 w x) (h1' : BvpEvalBv nodes assign b1 w y)
    (heqN : BvpGetRes progBytes bvpNid.toNat opBNot 1 0 eqN)
    (hhi : BvpGetRes progBytes eqN.toNat opEq 1 0 hi)
    (hrhs : BvpGetRes progBytes eqN.toNat opEq 1 1 rhs)
    (hprod : BvpMatchLRes progBytes hi.toNat opExtract wBv.toNat wBv.toNat prod)
    (hP : BvpBinOk progBytes prod.toNat opMul (wBv + wBv).toNat ex.toNat ey.toNat)
    (hrhsLt : rhs.toNat < u32At progBytes 3)
    (hexOk : ∀ u : BitVec wBv.toNat, BvpEvalBv nodes assign b0 wBv.toNat u →
      BvpEvalBv nodes assign ex.toNat (wBv.toNat + (ks >>> 1).toNat)
        (if (ks &&& 1#64) != 0#64 then BitVec.signExtend _ u else BitVec.zeroExtend _ u))
    (heyOk : ∀ u : BitVec wBv.toNat, BvpEvalBv nodes assign b1 wBv.toNat u →
      BvpEvalBv nodes assign ey.toNat (wBv.toNat + (ks >>> 1).toNat)
        (if (ks &&& 1#64) != 0#64 then BitVec.signExtend _ u else BitVec.zeroExtend _ u))
    (hrhsMk : ∀ p : BitVec (w + w), BvpEvalBv nodes assign prod.toNat (w + w) p →
      BvpEvalBv nodes assign rhs.toNat w
        (if isSgn then (Nat.one_mul w).symm ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p)
         else 0#w)) :
    BvpEvalBool nodes assign bvpNid.toNat (if isSgn then Bv.bvsmulo x y else Bv.bvumulo x y) := by
  have hH := bvpML_lt hprod hP.1; have hE := bvpGet_pair_r hhi hrhs hrhsLt
  have hpEv := (bvpEvalBv_bin_ok hp (bvpBin_w_rw hP hwwEq)
    (bvp_ext_cast hwEq (hks.1.trans hwEq) h0 (hks.2 ▸ hexOk))
    (bvp_ext_cast hwEq (hks.1.trans hwEq) h1' (hks.2 ▸ heyOk))).2.2 rfl
  have hhiEv := bvpEvalBv_extract hp hH.1 hH.2.1 (hH.2.2.1.trans hwEq) (hH.2.2.2.1.trans hwEq)
    hH.2.2.2.2 hpEv
  have heqEv := (bvpEvalBool_pred_ok hp hE hhiEv (hrhsMk _ hpEv)).1 rfl
  refine bvpEvalBool_iff_congr (bvpEvalBool_bnot_get hp heqN hE.1 heqEv) ?_
  cases isSgn
  · unfold Bv.bvumulo; rw [bv_umulOverflow_eq_hi]; simp [ne_eq]
  · unfold Bv.bvsmulo; rw [bv_smulOverflow_eq_hi hwPos]; simp

private theorem bvp_sdivo_eval_ok {w : Nat} (hwPos : 0 < w) {wBv : Val i64} (hwEq : wBv.toNat = w)
    {bvpNid e1 e2 im ao : Val i64} {b0 b1 : Nat} {assign : BVExpr.Assignment} {x y : BitVec w}
    (h0 : BvpEvalBv nodes assign b0 w x) (h1' : BvpEvalBv nodes assign b1 w y)
    (he1 : BvpGetRes progBytes bvpNid.toNat opGateAnd 1 0 e1)
    (he2 : BvpGetRes progBytes bvpNid.toNat opGateAnd 1 1 e2)
    (him : BvpMatchLRes progBytes e1.toNat opEq 1 b0 im)
    (hao : BvpMatchLRes progBytes e2.toNat opEq 1 b1 ao)
    (himLt : im.toNat < u32At progBytes 3) (haoLt : ao.toNat < u32At progBytes 3)
    (himEv : BvpEvalBv nodes assign im.toNat wBv.toNat
      (if (1 : Val i64) = 0#64 then BitVec.allOnes wBv.toNat else BitVec.intMin wBv.toNat))
    (haoEv : BvpEvalBv nodes assign ao.toNat wBv.toNat
      (if (0 : Val i64) = 0#64 then BitVec.allOnes wBv.toNat else BitVec.intMin wBv.toNat)) :
    BvpEvalBool nodes assign bvpNid.toNat (Bv.bvsdivo x y) := by
  have h1 := bvpML_lt him himLt; have h2 := bvpML_lt hao haoLt
  have hA := bvpGet_pair_r he1 he2 h2.1
  have him' := bvp_bv_w_cast (f := BitVec.intMin) hwEq (by simpa using himEv)
  have hao' := bvp_bv_w_cast (f := BitVec.allOnes) hwEq (by simpa using haoEv)
  refine bvpEvalBool_iff_congr ((bvpEvalBool_gate_ok hp hA
    ((bvpEvalBool_pred_ok hp h1 h0 him').1 rfl)
    ((bvpEvalBool_pred_ok hp h2 h1' hao').1 rfl)).1 rfl) ?_
  unfold Bv.bvsdivo; rw [bv_sdivOverflow_eq hwPos, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

private theorem bvp_nego_eval_ok {w : Nat} (hwPos : 0 < w) {wBv : Val i64} (hwEq : wBv.toNat = w)
    {bvpNid im : Val i64} {b0 : Nat} {assign : BVExpr.Assignment} {x : BitVec w} {P : Prop}
    (hx : BvpEvalBv nodes assign b0 w x) (hiff : P ↔ Bv.bvnego x)
    (him : BvpMatchLRes progBytes bvpNid.toNat opEq 1 b0 im) (himLt : im.toNat < u32At progBytes 3)
    (himEv : BvpEvalBv nodes assign im.toNat wBv.toNat
      (if (1 : Val i64) = 0#64 then BitVec.allOnes wBv.toNat else BitVec.intMin wBv.toNat)) :
    BvpEvalBool nodes assign bvpNid.toNat P := by
  have him' := bvp_bv_w_cast (f := BitVec.intMin) hwEq (by simpa using himEv)
  refine bvpEvalBool_iff_congr
    ((bvpEvalBool_pred_ok hp (bvpML_lt him himLt) hx him').1 rfl) (Iff.trans ?_ hiff.symm)
  unfold Bv.bvnego; rw [bv_negOverflow_eq_intMin hwPos, beq_iff_eq]
end BvPredEval

private theorem bv1_rep1 (z : BitVec 1) : (Nat.one_mul 1).symm ▸ BitVec.replicate 1 z = z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have h0 := Nat.lt_one_iff.mp hi; subst h0; simp

private c0_subexpr_slice! bvPredSlice from cpc_bvp_check_bv_pred_body at []
  cut [kNego at [after_call "cpc_node_addr", to_jnz, jnzT],
       kUle at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kUge at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzT],
       kSle at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kSge at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kUaddo at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzT],
       kSaddo at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzT],
       kSsubo at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kUmulo at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kSmulo at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kSdivo at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, after_call "cpc_node_spack", after_call "cpc_aux_rd32", to_jnz, jnzF,
        after_call "cpc_aux_rd32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]]

local fc_recipe! stepBvAddSubPreR := "
  c0s; refine wp_bvp_get hGet hP rfl (by decide) fun g0 hg0 => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun g1 hg1 => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun sx hsx => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun sy hsy => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun sx2 hsx2 => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun srN hsrN => ?_; c0s
  refine wp_bvp_mb hMB hP rfl fun rc1 hrc1 hok1 => ?_; c0s
  refine wp_jnz_rc1_ret hret0 hrc1 hok1 fun hSx => ?_; c0s
  refine wp_bvp_mb hMB hP rfl fun rc2 hrc2 hok2 => ?_; c0s
  refine wp_jnz_rc1_ret hret0 hrc2 hok2 fun hSy => ?_; c0s
  refine wp_bvp_mb hMB hP rfl fun rc3 hrc3 hok3 => ?_; c0s
  refine wp_jnz_rc1_ret hret0 hrc3 hok3 fun hSx2 => ?_; c0s
  refine wp_bvp_mr hMR hP rfl fun res hres => ?_"

local fc_recipe! stepBvMuloPreR (hbnd) := "
  c0s; refine wp_bvp_get hGet hP rfl (by decide) fun eqN heqN => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun hi hhi => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun rhs hrhs => ?_; c0s
  refine wp_bvp_ml hML hP rfl fun prod hprod => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun ex hex => ?_; c0s
  refine wp_jnz_ne_ret hret0 fun hexNe => ?_; c0s
  refine wp_bvp_get hGet hP rfl (by decide) fun ey hey => ?_; c0s
  refine wp_jnz_ne_ret hret0 fun heyNe => ?_; c0s
  refine wp_bvp_ext hExt hP rfl (hwEq.symm ▸ hwPos) $hbnd fun rc1 hrc1 hok1 => ?_; c0s
  refine wp_jnz_rc1_ret hret0 hrc1 hok1 fun hexOk => ?_; c0s
  refine wp_bvp_ext hExt hP rfl (hwEq.symm ▸ hwPos) $hbnd fun rc2 hrc2 hok2 => ?_; c0s
  refine wp_jnz_rc1_ret hret0 hrc2 hok2 fun heyOk => ?_"

public theorem cpc_bvp_check_bv_pred_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec)
    (hCS : Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec)
    (hExt : Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec)
    (hSltN : Γ.Has "cpc_bvp_check_bv_slt_node" cpcBvpCheckBvSltNodeSpec) :
    ∀ xs m Q X, cpcBvpCheckBvPredSpec xs m Q X → Func.wp Γ cpc_bvp_check_bv_pred_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, hP, htidT, hsTid, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨Rp, hmProg⟩ := hP.progMem; obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  refine artNodeCtx_elim hP htidD hnr fun in0 cert _ hdag hnbEq hstIn0 hstCert hmSt hmDag hspAll
      ha0Eq ha1Eq hopEq harEq hIn1B _ hHom₀ => ?_
  fsplit_wp bvPredSlice_eq
  refine wp_let_tail11 fun kNego kUle kUge kSle kSge kUaddo kSaddo kSsubo kUmulo kSmulo kSdivo
    hkNego hkUle hkUge hkSle hkSge hkUaddo hkSaddo hkSsubo hkUmulo hkSmulo hkSdivo => ?_
  unfold bvPredSlice; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun ⟨Rn, hmNode⟩ => ?_
  dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s; refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s; refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_jnz_split' (fun har1B => ?_) (fun _ => ?_)
  · rw [← hkNego]; have har1 : nr.ar = .inline1 := arity_eq_of_bv32 harEq (jnz_eq_t har1B) rfl
    c0s; refine wp_jnz_eq_ret hret0 fun hopNegoB => ?_
    have hopNego : nr.op = NodeOp.bvnego.toUInt16 := u16_eq_of_bv32 hopEq hopNegoB rfl
    have ha0Lt : nr.a0.toNat < tid.toNat := hIn1B har1
    obtain ⟨w, hwPos, hs0₀, _⟩ := artHom_in1_bvnego hHom₀ htidD hnr har1 hopNego
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
      fun hsp0 => ?_
    dsimp only [Arg.val] at hsp0 ⊢; rw [UInt32.toNat_toBitVec] at hsp0
    let wBv := rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)
    have hwEq : wBv.toNat = w := by
      simpa only [wBv, UInt32.toNat_toBitVec] using (spack_of_bv hs0₀ hsp0).2.2.2
    c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
      (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_; c0s
    refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_; c0s
    refine wp_bvp_ml hML hP rfl fun im him => ?_; c0s
    refine wp_bvp_cs hCS hP rfl fun rc hrc hok => ?_; c0s
    refine hQ rc hrc fun h1 _ _ _ assign hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    obtain ⟨himLt, _, himEv⟩ := hok h1
    obtain ⟨w', _, hs0, hiff⟩ := artHom_in1_bvnego hHom htidD hnr har1 hopNego
    cases SmtSort.bv.inj (hs0₀.symm.trans hs0)
    exact bvp_nego_eval_ok hP.parsed hwPos hwEq
      (artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0) hiff him himLt (himEv assign)
  c0s; refine wp_jnz_eq_ret hret0 fun har2B => ?_
  have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq har2B rfl
  c0s; refine wp_jnz_ge_ret hret0 fun hopGeUltB => ?_
  c0s; refine wp_jnz_ge_ret hret0 fun hopLeSdivoB => ?_
  have hopLo : 0x005C ≤ nr.op.toNat := by
    change 0x005C ≤ ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat at hopGeUltB
    rwa [op_u16_toNat_eq hopEq] at hopGeUltB
  have hopHi : nr.op.toNat ≤ 0x006A := by
    change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x006A at hopLeSdivoB
    rwa [op_u16_toNat_eq hopEq] at hopLeSdivoB
  obtain ⟨w, hwPos, ha0Lt, ha1Lt, hs0₀, hs1₀⟩ :=
    artHom_bvPred_bounds hHom₀ htidD hnr har2 hopLo hopHi
  c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
    (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha0Lt htidD)
    fun hsp0 => ?_
  dsimp only [Arg.val] at hsp0 ⊢; rw [UInt32.toNat_toBitVec] at hsp0
  let wBv := rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)
  have hw28 : w < 2 ^ 28 := (spack_of_bv hs0₀ hsp0).2.1
  have hwEq : wBv.toNat = w := by
    simpa only [wBv, UInt32.toNat_toBitVec] using (spack_of_bv hs0₀ hsp0).2.2.2
  have hwSub1 : (wBv - (1 : Val i64)).toNat = w - 1 := by
    rw [bv64_sub_toNat (hwEq.symm ▸ hwPos), hwEq]; rfl
  c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
    (UInt32.toNat_toBitVec nr.a0) (Nat.lt_trans ha0Lt htidT) ?_
  let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
  c0s; refine wp_jnz_ne_ret hret0 fun hb0Ne' => ?_; have hb0Ne := bv64_ne_none_toNat hb0Ne'
  c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
    (UInt32.toNat_toBitVec nr.a1) (Nat.lt_trans ha1Lt htidT) ?_
  let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
  c0s; refine wp_jnz_ne_ret hret0 fun hb1Ne' => ?_; have hb1Ne := bv64_ne_none_toNat hb1Ne'
  have closePred (hopC : NodeOp) (hEqOp : nr.op = hopC.toUInt16)
      (P : BitVec w → BitVec w → Prop)
      (hEvP : ∀ x y : BitVec w, evalArtBvPredOp? hopC.toUInt16 x y = some (P x y))
      {rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
      (hmk : rc = 1#64 → ∀ assign (x y : BitVec w),
        BvpEvalBv nodes assign b0.toNat w x → BvpEvalBv nodes assign b1.toNat w y →
        BvpEvalBool nodes assign bvpNid.toNat (P x y)) : Q (rc, ()) m := by
    refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inr ⟨hsTid, ?_⟩⟩
    exact bvpEvalBool_iff_congr (hmk h1 assign _ _
      (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0₀) (artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1₀))
      (artHom_bvPred_iff hHom htidD hnr har2 hwPos hs0₀ (hEqOp ▸ hEvP _ _)).symm
  have sltCast {cmpN : Nat} {assign : BVExpr.Assignment} {lN rN : Nat} {vl vr : BitVec w}
      (hl : BvpEvalBv nodes assign lN w vl) (hr : BvpEvalBv nodes assign rN w vr)
      (hf : ∀ (ul ur : BitVec wBv.toNat),
        BvpEvalBv nodes assign lN wBv.toNat ul → BvpEvalBv nodes assign rN wBv.toNat ur →
        BvpEvalBool nodes assign cmpN (Bv.bvslt ul ur)) :
      BvpEvalBool nodes assign cmpN (Bv.bvslt vl vr) := by
    have hc : ∀ (wn : Nat) (_ : wn = w),
        (∀ ul ur : BitVec wn, BvpEvalBv nodes assign lN wn ul → BvpEvalBv nodes assign rN wn ur →
          BvpEvalBool nodes assign cmpN (Bv.bvslt ul ur)) →
        BvpEvalBool nodes assign cmpN (Bv.bvslt vl vr) := by rintro _ rfl hg; exact hg vl vr hl hr
    exact hc wBv.toNat hwEq hf
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
    exact closePred .bvult (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvult (fun _ _ => rfl) hrc
      fun h1 _ _ _ h0 h1' => (bvpEvalBool_pred_ok hP.parsed (hok h1) h0 h1').2 rfl
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
    exact closePred .bvugt (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvugt (fun _ _ => rfl) hrc
      fun h1 _ _ _ h0 h1' => (bvpEvalBool_pred_ok hP.parsed (hok h1) h1' h0).2 rfl
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkUle]; c0s; refine wp_bvp_get hGet hP rfl (by decide) fun cmp hcmp => ?_; c0s
    refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
    exact closePred .bvule (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvule (fun _ _ => rfl) hrc
      fun h1 _ x y h0 h1' => bvpEvalBool_iff_congr (bvpEvalBool_bnot_get hP.parsed hcmp (hok h1).1
        ((bvpEvalBool_pred_ok hP.parsed (hok h1) h1' h0).2 rfl)) (bv_ule_iff_not_ult x y).symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkUge]; c0s; refine wp_bvp_get hGet hP rfl (by decide) fun cmp hcmp => ?_; c0s
    refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
    exact closePred .bvuge (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvuge (fun _ _ => rfl) hrc
      fun h1 _ x y h0 h1' => bvpEvalBool_iff_congr (bvpEvalBool_bnot_get hP.parsed hcmp (hok h1).1
        ((bvpEvalBool_pred_ok hP.parsed (hok h1) h0 h1').2 rfl)) (bv_ule_iff_not_ult y x).symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0s; refine wp_bvp_slt_node hSltN hP rfl (hwEq.symm ▸ hwPos) fun rc hrc hok => by
      c0s; exact closePred .bvslt (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvslt
        (fun _ _ => rfl) hrc fun h1 _ _ _ h0 h1' => sltCast h0 h1' ((hok h1).2 _)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0s; refine wp_bvp_slt_node hSltN hP rfl (hwEq.symm ▸ hwPos) fun rc hrc hok => by
      c0s; exact closePred .bvsgt (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsgt
        (fun _ _ => rfl) hrc fun h1 _ _ _ h0 h1' => sltCast h1' h0 ((hok h1).2 _)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkSle]; c0s; refine wp_bvp_get hGet hP rfl (by decide) fun cmp hcmp => ?_; c0s
    refine wp_bvp_slt_node hSltN hP rfl (hwEq.symm ▸ hwPos) fun rc hrc hok => by
      c0s; exact closePred .bvsle (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsle
        (fun _ _ => rfl) hrc fun h1 _ x y h0 h1' => bvpEvalBool_iff_congr
          (bvpEvalBool_bnot_get hP.parsed hcmp (hok h1).1 (sltCast h1' h0 ((hok h1).2 _)))
          (bv_sle_iff_not_slt x y).symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkSge]; c0s; refine wp_bvp_get hGet hP rfl (by decide) fun cmp hcmp => ?_; c0s
    refine wp_bvp_slt_node hSltN hP rfl (hwEq.symm ▸ hwPos) fun rc hrc hok => by
      c0s; exact closePred .bvsge (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsge
        (fun _ _ => rfl) hrc fun h1 _ x y h0 h1' => bvpEvalBool_iff_congr
          (bvpEvalBool_bnot_get hP.parsed hcmp (hok h1).1 (sltCast h0 h1' ((hok h1).2 _)))
          (bv_sle_iff_not_slt y x).symm
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => by
      c0s; exact closePred .bvusubo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvusubo
        (fun _ _ => rfl) hrc fun h1 _ _ _ h0 h1' =>
          bvpEvalBool_iff_congr ((bvpEvalBool_pred_ok hP.parsed (hok h1) h0 h1').2 rfl)
            (by unfold Bv.bvusubo Bv.bvult; rw [bv_usubOverflow_eq_ult])
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkUaddo]; c0s; refine wp_bvp_mr hMR hP rfl fun s hs => ?_; c0s
    refine wp_bvp_mb hMB hP rfl fun rc hrc hok => by
      c0s; refine closePred .bvuaddo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvuaddo
        (fun _ _ => rfl) hrc fun h1 _ _ _ h0 h1' => ?_
      have hS := hok h1; dsimp only [Arg.val] at hS
      exact bvpEvalBool_iff_congr ((bvpEvalBool_pred_ok hP.parsed (bvpMR_lt hs hS.1)
        ((bvpEvalBv_bin_ok hP.parsed (bvpBin_w_rw hS hwEq) h0 h1').2.1 rfl) h0).2 rfl)
        (by unfold Bv.bvuaddo Bv.bvult; rw [bv_uaddOverflow_eq_ult])
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkSaddo]; frecipe stepBvAddSubPreR; c0s
    refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
    refine closePred .bvsaddo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsaddo
      (fun _ _ => rfl) hrc fun h1 _ _ _ h0 h1' => ?_
    have hR := hok h1; dsimp only [Arg.val] at hR hSx hSy hSx2 hres
    rw [hwSub1] at hSx hSy hSx2 hres
    exact bvp_addsub_ovf_eval hP.parsed false hwPos h0 h1' hg0 hg1 hsx hsy hsx2 hsrN
      hSx hSy hSx2 hres hR.1 ((bvpEvalBv_bin_ok hP.parsed (bvpBin_w_rw hR hwEq) h0 h1').2.1 rfl)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkSsubo]; frecipe stepBvAddSubPreR; c0s
    refine wp_bvp_ml hML hP rfl fun ny hny => ?_
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, hmProg, fun rc hrc hok => ?_⟩; c0s
    refine closePred .bvssubo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvssubo
      (fun _ _ => rfl) hrc fun h1 assign x y h0 h1' => ?_
    dsimp only [Arg.val] at hSx hSy hSx2 hres hny; rw [hwSub1] at hSx hSy hSx2 hres
    have hR := bvpML_lt hny (hok h1).1
    have hresEv : BvpEvalBv nodes assign res.toNat w (x - y) := by
      rw [BitVec.sub_eq_add_neg]
      exact (bvpEvalBv_bin_ok hP.parsed (bvpBin_w_rw hR hwEq) h0
        (bvp_neg_cast hwEq h1' ((hok h1).2.2 assign))).2.1 rfl
    exact bvp_addsub_ovf_eval hP.parsed true hwPos h0 h1' hg0 hg1 hsx hsy hsx2 hsrN
      hSx hSy hSx2 hres hR.1 hresEv
  have h2wLt60 : w + w < 2 ^ 60 := Nat.lt_trans (Nat.add_lt_add hw28 hw28) (by decide)
  have hwwEq : (wBv + wBv).toNat = w + w := by
    rw [bv64_add_toNat (by rw [hwEq]; exact Nat.lt_trans h2wLt60 (by decide)), hwEq]
  have hshW := bv_shl1_props (d := wBv) (by rw [hwEq]; exact Nat.lt_trans hw28 (by decide))
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkUmulo]
    have humulB : wBv.toNat + ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat < 2 ^ 60 := by
      rw [hshW.1, hwEq]; exact h2wLt60
    frecipe stepBvMuloPreR humulB
    c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2, by decide, hmProg, fun rc hrc hok => ?_⟩; c0s
    refine closePred .bvumulo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvumulo
      (fun _ _ => rfl) hrc fun h1 assign _ _ h0 h1' => ?_
    obtain ⟨hrhsLt, _, hrhsEv⟩ := hok h1
    exact bvp_mulo_eval_ok hP.parsed false hwPos hwEq hwwEq ⟨hshW.1, hshW.2.1⟩ h0 h1'
      heqN hhi hrhs hprod (bvpGet_pair_ne hex hey hexNe heyNe) hrhsLt
      (hexOk assign) (heyOk assign) fun _ _ =>
        bvp_bv_w_cast (f := fun k => BitVec.ofNat k 0) hwEq (hrhsEv assign)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkSmulo]
    have hsmulB :
        wBv.toNat + (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat < 2 ^ 60 := by
      rw [hshW.2.2.1, hwEq]; exact h2wLt60
    frecipe stepBvMuloPreR hsmulB
    have finishSmulo {rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
        (hRhs : rc = 1#64 → rhs.toNat < u32At progBytes 3 ∧
          ∀ assign (p : BitVec (w + w)), BvpEvalBv nodes assign prod.toNat (w + w) p →
            BvpEvalBv nodes assign rhs.toNat w
              ((Nat.one_mul w).symm ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p))) :
        Q (rc, ()) m :=
      closePred .bvsmulo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsmulo (fun _ _ => rfl) hrc
        fun h1 assign _ _ h0 h1' =>
          bvp_mulo_eval_ok hP.parsed true hwPos hwEq hwwEq ⟨hshW.2.2.1, hshW.2.2.2⟩ h0 h1'
            heqN hhi hrhs hprod (bvpGet_pair_ne hex hey hexNe heyNe) (hRhs h1).1
            (hexOk assign) (heyOk assign) ((hRhs h1).2 assign)
    c0s; refine wp_jnz_split' (fun hw1B => ?_) (fun _ => ?_)
    · have hw1 : w = 1 := hwEq.symm.trans (congrArg BitVec.toNat (jnz_eq_t hw1B))
      c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
      refine finishSmulo hrc fun h1 => ?_
      obtain ⟨hRL, hRO, hRW, hRA, hRB⟩ := hok h1
      refine ⟨hRL, fun assign p hpEv => ?_⟩
      have hex := bvpEvalBv_extract hP.parsed hRL hRO hRW hRA hRB hpEv
      revert p hpEv hex; generalize w = wn at hw1 ⊢; subst hw1; intro p _ hex
      rw [Nat.sub_self, bv1_rep1]; exact hex
    · c0s; refine wp_bvp_mr hMR hP rfl fun lmsb hlmsb => ?_; c0s
      refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_; c0s
      refine finishSmulo hrc fun h1 => ?_
      obtain ⟨hLL, hLO, hLW, hLA, hLB⟩ := hok h1; dsimp only [Arg.val] at hLA; rw [hwSub1] at hLA
      obtain ⟨hRL, hRO, hRW, hRA, hRB⟩ := bvpMR_lt hlmsb hLL
      dsimp only [Arg.val] at hRW hRB; rw [hwEq] at hRW hRB
      exact ⟨hRL, fun assign p hpEv => bvpEvalBv_replicate hP.parsed hRL hRO hRW hRA hRB
        (Nat.one_mul w).symm (bvpEvalBv_extract hP.parsed hLL hLO hLW hLA hLB hpEv)⟩
  · rw [← hkSdivo]; c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0s; exact hret0)
    c0s; refine wp_bvp_get hGet hP rfl (by decide) fun e1 he1 => ?_; c0s
    refine wp_bvp_get hGet hP rfl (by decide) fun e2 he2 => ?_; c0s
    refine wp_bvp_ml hML hP rfl fun im him => ?_; c0s
    refine wp_bvp_ml hML hP rfl fun ao hao => ?_; c0s
    refine wp_bvp_cs hCS hP rfl fun rc1 hrc1 hok1 => ?_; c0s
    refine wp_jnz_rc1_ret hret0 hrc1 hok1 fun ⟨himLt, _, himEv⟩ => ?_; c0s
    refine wp_bvp_cs hCS hP rfl fun rc hrc hok2 => ?_; c0s
    exact closePred .bvsdivo (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) Bv.bvsdivo
      (fun _ _ => rfl) hrc fun h2 assign _ _ h0 h1' =>
        bvp_sdivo_eval_ok hP.parsed hwPos hwEq h0 h1' he1 he2 him hao himLt (hok2 h2).1
          (himEv assign) ((hok2 h2).2.2 assign)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

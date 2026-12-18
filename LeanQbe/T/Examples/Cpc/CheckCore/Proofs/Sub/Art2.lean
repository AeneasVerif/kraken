/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art1
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art1

/-!
# Shared `StepOp.subArt` (`0x0088`) WP Proofs Part 2 (`Cpc.CheckCore.Proofs.Sub.Art2`)

FrameCalc WP soundness proofs (`set_option framecalc.check true`, `<= std3`) for C0 functions
`14..17` in `Cpc.CheckCore.Src.SubArt`:
- `cpc_bvp_check_fold` (`14`)
- `cpc_bvp_check_int_proj` (`15`)
- `cpc_bvp_check_bv_simple` (`16`)
- `cpc_bvp_check_bv_ext` (`17`)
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

/-! ## 1. `ValidBVP1` Child Non-`NONE`, Canonical `ArtDagHom` Witness & Wrappers (`<= std3`) -/

section WpMicro
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {v : Arg Val i64}
  {k : Expr Val Cont [i64]}

private theorem wp_let_tail3 {α β γ : Type} {f : α → β → γ → Expr Val Cont [i64]} {a : α} {b : β}
    {c : γ} (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 → wp Γ Q X (f k1 k2 k3) m) :
    wp Γ Q X (f a b c) m := h a b c rfl rfl rfl
private theorem wp_let_tail4 {α β γ δ : Type} {f : α → β → γ → δ → Expr Val Cont [i64]}
    {a : α} {b : β} {c : γ} {d : δ}
    (h : ∀ k1 k2 k3 k4, a = k1 → b = k2 → c = k3 → d = k4 → wp Γ Q X (f k1 k2 k3 k4) m) :
    wp Γ Q X (f a b c d) m := h a b c d rfl rfl rfl rfl
private theorem wp_let_tail5 {α β γ δ ε : Type} {f : α → β → γ → δ → ε → Expr Val Cont [i64]}
    {a : α} {b : β} {c : γ} {d : δ} {e : ε} (h : ∀ k1 k2 k3 k4 k5,
      a = k1 → b = k2 → c = k3 → d = k4 → e = k5 → wp Γ Q X (f k1 k2 k3 k4 k5) m) :
    wp Γ Q X (f a b c d e) m := h a b c d e rfl rfl rfl rfl rfl
private theorem wp_let_tail6 {α β γ δ ε ζ : Type}
    {f : α → β → γ → δ → ε → ζ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ} {d : δ} {e : ε}
    {z : ζ} (h : ∀ k1 k2 k3 k4 k5 k6,
      a = k1 → b = k2 → c = k3 → d = k4 → e = k5 → z = k6 → wp Γ Q X (f k1 k2 k3 k4 k5 k6) m) :
    wp Γ Q X (f a b c d e z) m := h a b c d e z rfl rfl rfl rfl rfl rfl
private theorem wp_jnz_ret {c : Arg Val Ty.bool} (hret : Q (v.val, ()) m)
    (hk : c.val = false → wp Γ Q X k m) : wp Γ Q X (.jnz c (.ret (v, ())) k) m :=
  wp_jnz_split' (fun _ => hret) hk
private theorem wp_jnz_ne_ret {n : Nat} {a b : BitVec n} (hret : Q (v.val, ()) m)
    (hk : a ≠ b → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a == b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_ne h)
private theorem wp_jnz_eq_ret {n : Nat} {a b : BitVec n} (hret : Q (v.val, ()) m)
    (hk : a = b → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a != b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_eq h)
private theorem wp_jnz_ge_ret {n : Nat} {a b : BitVec n} (hret : Q (v.val, ()) m)
    (hk : b.toNat ≤ a.toNat → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a.ult b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_ge_of_ult_f h)
private theorem wp_jnz_lt_ret {n : Nat} {a b : BitVec n} (hret : Q (v.val, ()) m)
    (hk : a.toNat < b.toNat → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((b.ule a : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ret hret fun h => hk (jnz_lt_of_ule_f h)
private theorem wp_jnz_or_ok' {r : BitVec 64} {P : Prop} (hret : Q (v.val, ()) m)
    (h : r = 0xFFFFFFFF#64 ∨ P) (hk : P → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((r == 0xFFFFFFFF#64 : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ne_ret hret fun hne => hk (h.resolve_left hne)
private theorem wp_jnz_rc1_ret {r : BitVec 64} {P : Prop} (hret : Q (v.val, ()) m)
    (hr : r = 0#64 ∨ r = 1#64) (hok : r = 1#64 → P) (hk : P → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((r == 0#64 : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ne_ret hret fun hne => hk (hok (hr.resolve_left hne))
private theorem wp_nr_a0_eq {addr : BitVec 64} {raw : CpcNodeRec} {Rn : Mem 64 → Prop} {v : Val i32}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont [i64]} (hm : (bytes addr raw.toBytes ⋆ Rn) m)
    (ha : a.val = addr) (heq : raw.a0 = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := wp_nr_a0 hm ha (heq.symm ▸ hk)
private theorem wp_nr_a1_eq {addr : BitVec 64} {raw : CpcNodeRec} {Rn : Mem 64 → Prop} {v : Val i32}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont [i64]} (hm : (bytes addr raw.toBytes ⋆ Rn) m)
    (ha : a.val = addr + (4 : Val i64)) (heq : raw.a1 = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := wp_nr_a1 hm ha (heq.symm ▸ hk)
end WpMicro

private theorem bv64_ne_none_toNat {b : Val i64} (h : b ≠ 0xFFFFFFFF#64) :
    b.toNat ≠ 0xFFFFFFFF := fun hn => h (BitVec.eq_of_toNat_eq hn)
private theorem bool_ite_false_lt {c : Bool} {p : Prop} [Decidable p]
    (h : (if p then false else c) = true) : ¬ p :=
  fun hp => by rw [ite_eq_left hp] at h; exact Bool.noConfusion h
private theorem bool_or_ite_false_lt {a b i : Nat} {c : Bool}
    (h : (if (decide (a ≥ i) || decide (b ≥ i)) = true then false else c) = true) :
    a < i ∧ b < i :=
  have h1 := bool_ite_false_lt h
  ⟨Nat.lt_of_not_le fun ha => h1 (by simp [ha]), Nat.lt_of_not_le fun hb => h1 (by simp [hb])⟩
private theorem bool_or3_ite_false_lt {a b c i : Nat} {d : Bool}
    (h : (if ((decide (a ≥ i) || decide (b ≥ i)) || decide (c ≥ i)) = true then false else d) =
      true) : a < i ∧ b < i ∧ c < i :=
  have h1 := bool_ite_false_lt h
  ⟨Nat.lt_of_not_le fun ha => h1 (by simp [ha]), Nat.lt_of_not_le fun hb => h1 (by simp [hb]),
   Nat.lt_of_not_le fun hc => h1 (by simp [hc])⟩
private theorem u32_add_u64_toNat {a : UInt32} {b : Val i64} (hb : b.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 a.toBitVec + b).toNat = a.toNat + b.toNat := by
  have ha : (BitVec.setWidth 64 a.toBitVec).toNat = a.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  rw [bv64_add_toNat (by rw [ha]; exact Nat.lt_trans (Nat.add_lt_add a.toNat_lt hb) (by decide)),
    ha]

section BvpCallWrappers
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  {workPtr progPtr tmapPtr : BitVec 64} {d : DagView} {progBytes tmapBs : List UInt8}
  {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
  {prog : BVLogicalExpr} {nTmap : Nat}

private theorem wp_tmap_u32 (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {tid : Val i32} {aPtr aOff : Arg Val i64} {c : UInt32} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (haPtr : aPtr.val = tmapPtr) (haOff : aOff.val = BitVec.setWidth 64 c.toBitVec * (4 : Val i64))
    (hcLt : c.toNat < tid.toNat) (htidT : tid.toNat < nTmap)
    (hk : wp Γ Q X (k (auxRd32 tmapBs (4 * c.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aPtr, aOff, ()) k) m := by
  obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  exact wp_tmap_rd32 hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap haPtr haOff
    (by rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans hcLt htidT)
    (by rw [UInt32.toNat_toBitVec]; exact hk)
private theorem wp_dag_spack_u32 (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop}
    {aIn0 aCert : Arg Val i64} {c : UInt32} {tid : Val i32}
    {k : Tup Val [i64] → Expr Val Cont [i64]} (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hnb : rawNodeBound true in0 cert = d.nNodes)
    (hspAll : ∀ nid < d.nNodes,
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      SortPackMatches (d.nodeSortExt nid) (rawNodeSpack in0 cert nid))
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (hcLt : c.toNat < tid.toNat)
    (htidD : tid.toNat < d.nNodes)
    (hk : SortPackMatches (d.nodeSortExt c.toNat) (rawNodeSpack in0 cert c.toNat) →
      wp Γ Q X (k (rawNodeSpack in0 cert c.toBitVec.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_spack" (aIn0, aCert, Arg.var c.toBitVec, ())
      k) m :=
  wp_dag_spack hSpack hdag hm hnb hspAll haIn0 haCert
    (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans hcLt htidD)
    fun hsp => hk (by dsimp only [Arg.val] at hsp; rwa [UInt32.toNat_toBitVec] at hsp)
private theorem wp_dag_nat_lit_u32 (hNat : Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert rom : List UInt8}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {aIn0 aCert : Arg Val i64} {c : UInt32}
    {tid : Val i32} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hnb : rawNodeBound true in0 cert = d.nNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (hcLt : c.toNat < tid.toNat)
    (htidD : tid.toNat < d.nNodes)
    (hk : ((rawNodeNatLitCode in0 cert c.toNat).toNat < 0xFFFFFFFFFFFFFFFE →
        d.natLitAt? c.toNat = some (rawNodeNatLitCode in0 cert c.toNat).toNat) →
      wp Γ Q X (k (rawNodeNatLitCode in0 cert c.toBitVec.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_nat_lit"
      (aIn0, aCert, Arg.var c.toBitVec, ()) k) m :=
  wp_dag_nat_lit hNat hctx hm (by cases d; exact hnb) haIn0 haCert
    (by dsimp only [Arg.val]; rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans hcLt htidD)
    fun hnat => hk (by dsimp only [Arg.val] at hnat; rw [UInt32.toNat_toBitVec] at hnat
                       cases d; exact hnat)
private theorem with_art_dag_node {tid : Val i32} {nr : NodeRec} {P : Prop}
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    (htidD : tid.toNat < d.nNodes) (hnr : d.nodeRec? tid.toNat = some nr)
    (k : ∀ (wfMode : WfMode) (in0Ptr certPtr : BitVec 64) (in0 cert rom : List UInt8)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState) (Rst Rdag : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes →
      RawDagFramed true in0Ptr in0 certPtr cert → rawNodeBound true in0 cert = d.nNodes →
      (bytes workPtr st.toBytes ⋆ Rst) m → st.in0_ptr = in0Ptr → st.cert_ptr = certPtr →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m →
      (∀ nid < d.nNodes, (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
        SortPackMatches (d.nodeSortExt nid) (rawNodeSpack in0 cert nid)) →
      (rawNodeRec in0 cert tid.toNat).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert tid.toNat).a1 = nr.a1.toBitVec →
      ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat →
      ((rawNodeRec in0 cert tid.toNat).op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat →
      (nr.ar = .inline1 → nr.a0.toNat < tid.toNat ∧ nr.a1 = 0) →
      (nr.ar = .inline2 → nr.op ≠ NodeOp.dtTester.toUInt16 →
        nr.a0.toNat < tid.toNat ∧ nr.a1.toNat < tid.toNat) →
      (nr.ar = .pooled → nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid.toNat).size ∧
        (nr.op ≠ NodeOp.dtUpdater.toUInt16 →
          ∀ j (_ : j < nr.a1.toNat) (h : nr.a0.toNat + j < (d.poolForNode tid.toNat).size),
            ((d.poolForNode tid.toNat)[nr.a0.toNat + j]'h).toNat < tid.toNat)) →
      (nr.ar = .literal → nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode tid.toNat).size) → P) : P := by
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  have hs := artDag_setup hctx hstEq hmFull
  obtain ⟨Rst, hmSt⟩ := hs.2.2.2.2.2.2.1; obtain ⟨Rdag, hmDag⟩ := hs.2.2.2.2.2.2.2.1
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr
  exact k wfMode in0Ptr certPtr in0 cert rom allSorts allSyms allNodes ws.state Rst Rdag
    hctx hs.1 hs.2.1 hmSt hs.2.2.2.1 hs.2.2.2.2.1 hmDag hs.2.2.2.2.2.2.2.2
    hnb.2.2.2.2.1 hnb.2.2.2.2.2.1 hnb.2.2.2.2.2.2.2.1 hnb.2.2.2.2.2.2.2.2.1
    hnb.2.2.2.2.2.2.2.2.2.2.2.1
    (fun har hne => (hnb.2.2.2.2.2.2.2.2.2.2.2.2.1 har).resolve_left (fun h => hne h.1) |>.2)
    (fun har => ⟨(hnb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 har).1,
      fun hne => ((hnb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 har).2.resolve_left fun h => hne h.1).2.2⟩)
    hnb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem wp_bvp_get (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aO aW aF : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (haP : aP.val = progPtr) (hfld : aF.val.toNat < 3)
    (hk : ∀ r, ((r = 0xFFFFFFFF#64 ∧ ¬ (aN.val.toNat < u32At progBytes 3 ∧
        bvpNodeField progBytes aN.val.toNat 0 = aO.val.toNat ∧
        bvpNodeField progBytes aN.val.toNat 1 = aW.val.toNat)) ∨
      (aN.val.toNat < u32At progBytes 3 ∧ bvpNodeField progBytes aN.val.toNat 0 = aO.val.toNat ∧
        bvpNodeField progBytes aN.val.toNat 1 = aW.val.toNat ∧
        r.toNat = bvpNodeField progBytes aN.val.toNat (2 + aF.val.toNat))) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_get_arg"
      (aP, aN, aO, aW, aF, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hGet _ m _ X ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hfld, hmProg, hk⟩
private theorem wp_bvp_ml (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aO aW aA : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (haP : aP.val = progPtr)
    (hk : ∀ r, (r = 0xFFFFFFFF#64 ∨ (aN.val.toNat < u32At progBytes 3 ∧
        bvpNodeField progBytes aN.val.toNat 0 = aO.val.toNat ∧
        bvpNodeField progBytes aN.val.toNat 1 = aW.val.toNat ∧
        bvpNodeField progBytes aN.val.toNat 2 = aA.val.toNat ∧
        r.toNat = bvpNodeField progBytes aN.val.toNat 3)) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_match_l"
      (aP, aN, aO, aW, aA, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hML _ m _ X ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_mr (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aO aW aB : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (haP : aP.val = progPtr)
    (hk : ∀ r, (r = 0xFFFFFFFF#64 ∨ (aN.val.toNat < u32At progBytes 3 ∧
        bvpNodeField progBytes aN.val.toNat 0 = aO.val.toNat ∧
        bvpNodeField progBytes aN.val.toNat 1 = aW.val.toNat ∧
        bvpNodeField progBytes aN.val.toNat 3 = aB.val.toNat ∧
        r.toNat = bvpNodeField progBytes aN.val.toNat 2)) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_match_r"
      (aP, aN, aO, aW, aB, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hMR _ m _ X ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_mb (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aO aW aA aB : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (haP : aP.val = progPtr)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → aN.val.toNat < u32At progBytes 3 ∧
        bvpNodeField progBytes aN.val.toNat 0 = aO.val.toNat ∧
        bvpNodeField progBytes aN.val.toNat 1 = aW.val.toNat ∧
        bvpNodeField progBytes aN.val.toNat 2 = aA.val.toNat ∧
        bvpNodeField progBytes aN.val.toNat 3 = aB.val.toNat) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) "cpc_bvp_match_bin"
      (aP, aN, aO, aW, aA, aB, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hMB _ m _ X ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_neg (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aW aX : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]} (haP : aP.val = progPtr)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → aN.val.toNat < u32At progBytes 3 ∧
        0 < aW.val.toNat ∧ ∀ assign (vx : BitVec aW.val.toNat),
          BvpEvalBv nodes assign aX.val.toNat aW.val.toNat vx →
          BvpEvalBv nodes assign aN.val.toNat aW.val.toNat (-vx)) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) "cpc_bvp_check_neg" (aP, aN, aW, aX, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hNeg _ m _ X ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed,
    hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_iz (hIZ : Γ.Has "cpc_bvp_check_is_zero" cpcBvpCheckIsZeroSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aW aX : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]} (haP : aP.val = progPtr)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → aN.val.toNat < u32At progBytes 3 ∧
        0 < aW.val.toNat ∧ ∀ assign (vx : BitVec aW.val.toNat),
          BvpEvalBv nodes assign aX.val.toNat aW.val.toNat vx →
          BvpEvalBv nodes assign aN.val.toNat 1 (if vx == 0#aW.val.toNat then 1#1 else 0#1)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) "cpc_bvp_check_is_zero"
      (aP, aN, aW, aX, ()) k) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem; apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hIZ _ m _ X ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed,
    hP.progFit.1, hP.progFit.2, hmProg, hk⟩
private theorem wp_bvp_ext (hExt : Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    {aP aN aXw aX aKS : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (haP : aP.val = progPtr) (hxwPos : 0 < aXw.val.toNat)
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
end BvpCallWrappers

public theorem art_dagView_nodeRec?_of_lt {d : DagView} {nid : Nat} (h : nid < d.nNodes) :
    ∃ nr : NodeRec, d.nodeRec? nid = some nr := by
  cases d with
  | mk p c =>
    dsimp only [DagView.nNodes] at h; unfold DagView.nodeRec?; dsimp only
    by_cases hlt : nid < p.nodes.size
    · exact ⟨p.nodes[nid], by simp [hlt]⟩
    · have hltX : nid - p.nodes.size < c.nodesX.size :=
        Nat.lt_of_add_lt_add_left (show p.nodes.size + (nid - p.nodes.size) <
          p.nodes.size + c.nodesX.size by rwa [Nat.add_sub_of_le (Nat.le_of_not_lt hlt)])
      exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

public theorem art_wp_join_grp_mem {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hbody : ∀ xs, P xs → wp Γ Q X (body xs) m)
    (hentry : ∀ J : Cont ts, (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m := by
  dsimp only [wp]; intro ⟨J, ⟨⟩⟩ hc
  exact hentry J fun xs hp => hc.1 xs m (hbody xs hp)

public theorem artDagHom_exists_of_rawDagCtx {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {d : DagView} {rom : List UInt8}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes) :
    ∃ (bval : (w : Nat) → Nat → BitVec w) (ival : Nat → Int) (holds : Nat → Prop),
      ArtDagHom d bval ival holds := by
  rcases hctx with ⟨_, _, _, hvt, hsb, _⟩
  cases d with
  | mk p c =>
    cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with
        ⟨hcWf, pSorts, pSyms, pNodes, hvp, hsC, hsyC, hnC, _⟩
      have hpWf := (validateProbTables?_inv hvp).1
      exact ⟨_, _, _, artDagHom_of_subEvalBundle
        (subEvalBundle_qfBasic ⟨hpWf, hcWf, pSorts, pSyms, pNodes, hvp, hsC, hsyC, hnC⟩
          (Model.ratDefault (⟨p, c⟩ : DagView).sig))⟩
    | fullDtQuant =>
      exact ⟨_, _, _, artDagHom_of_subEvalBundle
        (subEvalBundle_fullDtQuant hvt hsb (Model.ratDefault (⟨p, c⟩ : DagView).sigExt))⟩

private theorem validNodeAt_child_bounds {op w a b c i : Nat}
    {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Bool}
    (hok :
      (if op ≥ 32 then false
       else if op == opVar then p0
       else if op == opConst then p1
       else if op == opExtract then (if b ≥ i then false else p2)
       else if op ≤ opUmod then (if a ≥ i || b ≥ i then false else p3)
       else if op ≤ opCpop then (if a ≥ i then false else p4)
       else if op == opAppend then (if a ≥ i || b ≥ i then false else p5)
       else if op == opReplicate then (if a ≥ i then false else p6)
       else if op ≤ opAshr then (if a ≥ i || b ≥ i then false else p7)
       else if w ≠ 1 then false
       else if op ≤ opUlt then (if a ≥ i || b ≥ i then false else p8)
       else if op == opGetLsbD then (if a ≥ i then false else p9)
       else if op == opBConst then p10
       else if op == opBNot then (if a ≥ i then false else p11)
       else if op ≤ opGateOr then (if a ≥ i || b ≥ i then false else p12)
       else if a ≥ i || b ≥ i || c ≥ i then false else p13) = true) :
    (op = opExtract → b < i) ∧ (op = opNot → a < i) ∧ (op = opBNot → a < i) ∧
    (op = opGetLsbD → a < i) ∧ (op = opReplicate → a < i) ∧
    ((op = opAnd ∨ op = opOr ∨ op = opXor ∨ op = opAdd ∨ op = opMul ∨ op = opUdiv ∨
      op = opUmod ∨ op = opAppend ∨ op = opShl ∨ op = opUshr ∨ op = opAshr ∨
      op = opEq ∨ op = opUlt ∨ op = opGateBeq ∨ op = opGateXor ∨ op = opGateAnd ∨
      op = opGateOr) → a < i ∧ b < i) ∧
    (op = opIte → a < i ∧ b < i ∧ c < i) := by
  have h1w : ∀ {e : Bool}, (if w ≠ 1 then false else e) = true → e = true := fun h => by
    rwa [ite_eq_right (bool_ite_false_lt h)] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact Nat.lt_of_not_le (bool_ite_false_lt hok)
  · rintro rfl; exact Nat.lt_of_not_le (bool_ite_false_lt hok)
  · rintro rfl; exact Nat.lt_of_not_le (bool_ite_false_lt (h1w hok))
  · rintro rfl; exact Nat.lt_of_not_le (bool_ite_false_lt (h1w hok))
  · rintro rfl; exact Nat.lt_of_not_le (bool_ite_false_lt hok)
  · intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact bool_or_ite_false_lt hok | exact bool_or_ite_false_lt (h1w hok)
  · rintro rfl; exact bool_or3_ite_false_lt (h1w hok)

public theorem bvp_child_lt_nid {bs : List UInt8} (hv : ValidBVP1 bs) {nid : Nat}
    (hnid : nid < u32At bs 3) :
    let op := bvpNodeField bs nid 0
    (op = opExtract → bvpNodeField bs nid 3 < nid) ∧
    (op = opNot → bvpNodeField bs nid 2 < nid) ∧
    (op = opBNot → bvpNodeField bs nid 2 < nid) ∧
    (op = opGetLsbD → bvpNodeField bs nid 2 < nid) ∧
    (op = opReplicate → bvpNodeField bs nid 2 < nid) ∧
    ((op = opAnd ∨ op = opOr ∨ op = opXor ∨ op = opAdd ∨ op = opMul ∨ op = opUdiv ∨
      op = opUmod ∨ op = opAppend ∨ op = opShl ∨ op = opUshr ∨ op = opAshr ∨
      op = opEq ∨ op = opUlt ∨ op = opGateBeq ∨ op = opGateXor ∨ op = opGateAnd ∨
      op = opGateOr) →
      bvpNodeField bs nid 2 < nid ∧ bvpNodeField bs nid 3 < nid) ∧
    (op = opIte →
      bvpNodeField bs nid 2 < nid ∧ bvpNodeField bs nid 3 < nid ∧ bvpNodeField bs nid 4 < nid) :=
  validNodeAt_child_bounds (hv.nodes_ok nid hnid)

public theorem child_ne_none_of_lt {bs : List UInt8} {nid c : Nat}
    (hnid : nid < u32At bs 3) (hc : c < nid) : c ≠ 0xFFFFFFFF :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hc hnid) (Nat.le_sub_one_of_lt (u32At_lt bs 3)))

public theorem bvp_none_lt_absurd {bs : List UInt8}
    (h : (0xFFFFFFFF#64).toNat < u32At bs 3) : False :=
  Nat.not_lt_of_ge (Nat.succ_le_of_lt h) (u32At_lt bs 3)

private theorem u16_of_toNat_eq {u want : UInt16} (h : u.toNat = want.toNat) : u = want :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

public theorem op_u16_toNat_eq {u : UInt16} {raw : BitVec 32}
    (hop : raw = BitVec.ofNat 32 u.toNat) : raw.toNat = u.toNat := by
  rw [hop, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans u.toNat_lt (by decide))

public theorem wp_dag_pool_elem {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {d : DagView} {rom : List UInt8}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {nid idx : Nat}
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haBase : aBase.val =
      rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)) in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = idx)
    (hidx : idx < (d.poolForNode nid).size)
    (hk : wp Γ Q X (k (((d.poolForNode nid)[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  refine wp_dag_pool_rd32 hRd32 hctx hm haBase (by rw [haIdx]; exact hidx) ?_
  have heq : (((⟨d.prob, d.cert⟩ : DagView).poolForNode nid)[aIdx.val.toNat]'(by
      rw [haIdx]; exact hidx)) = (d.poolForNode nid)[idx]'hidx := by
    cases d; subst haIdx; rfl
  rwa [heq]

public theorem wp_tmap_elem {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {tmapPtr : BitVec 64} {tmapBs : List UInt8} {nTmap idx : Nat} {Rt : Mem 64 → Prop}
    {aPtr aOff : Arg Val i64} {c : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hlen : tmapBs.length = 4 * nTmap) (hfit : tmapPtr.toNat + tmapBs.length < 2 ^ 64)
    (hm : (bytes tmapPtr tmapBs ⋆ Rt) m)
    (haPtr : aPtr.val = tmapPtr) (haOff : aOff.val = BitVec.setWidth 64 c * (4 : Val i64))
    (hcEq : c.toNat = idx) (hcLt : idx < nTmap)
    (hk : wp Γ Q X (k (auxRd32 tmapBs (4 * idx), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aPtr, aOff, ()) k) m := by
  subst hcEq; exact wp_tmap_rd32 hAux32 hlen hfit hm haPtr haOff hcLt hk

public theorem wp_vmap_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {vmapPtr : BitVec 64} {vmapBs : List UInt8} {nVmap : Nat} {Rv : Mem 64 → Prop}
    {aPtr aOff : Arg Val i64} {slot : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hlen : vmapBs.length = 4 * nVmap) (hfit : vmapPtr.toNat + vmapBs.length < 2 ^ 64)
    (hm : (bytes vmapPtr vmapBs ⋆ Rv) m)
    (haPtr : aPtr.val = vmapPtr) (haOff : aOff.val = slot * (4 : Val i64))
    (hsLt : slot.toNat < nVmap)
    (hk : wp Γ Q X (k (auxRd32 vmapBs (4 * slot.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aPtr, aOff, ()) k) m := by
  have hbnd : 4 * slot.toNat + 4 ≤ vmapBs.length := by
    rw [hlen, ← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hsLt
  have hlt64 : slot.toNat * 4 < 2 ^ 64 := by
    rw [Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hbnd)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hmul : (slot * (4 : Val i64)).toNat = 4 * slot.toNat := by
    rw [BitVec.toNat_mul, show (4 : Val i64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt64,
      Nat.mul_comm]
  apply wp_call_of_spec; dsimp only [vals]
  refine hAux32 _ m _ X ⟨vmapPtr, vmapBs, 0, Rv, by simp [haPtr], hfit,
    by rw [Nat.zero_add, haOff, hmul]; exact hbnd, hm, ?_⟩
  rwa [Nat.zero_add, haOff, hmul]

private theorem bv_ofInt_neg_nat (w n : Nat) :
    BitVec.ofInt w (-(n : Int)) = -(BitVec.ofNat w n) := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]

private theorem bv_extract_zero_eq_ofInt_ubv {w xw : Nat} (hle : w ≤ xw) (x : BitVec xw) :
    BitVec.extractLsb' 0 w x = BitVec.ofInt w (x.toNat : Int) := by
  rw [bv_ofInt_ubvToInt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, hi, Nat.lt_of_lt_of_le hi hle]

private theorem bv_extract_zero_eq_ofInt_sbv {w xw : Nat} (hle : w ≤ xw) (x : BitVec xw) :
    BitVec.extractLsb' 0 w x = BitVec.ofInt w x.toInt := by
  rw [bv_ofInt_sbvToInt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_signExtend]
  simp [hi, Nat.lt_of_lt_of_le hi hle]

public theorem bv_shl1_props {d : Val i64} (hd : d.toNat < 2 ^ 60) :
    ((d <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat = d.toNat ∧
    (((d <<< (OfNat.ofNat 1 : Nat)) &&& 1#64) != 0#64) = false ∧
    (((d <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat = d.toNat ∧
    ((((d <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) &&& 1#64) != 0#64) = true := by
  change ((d <<< (1 : Nat)) >>> 1).toNat = d.toNat ∧
    (((d <<< (1 : Nat)) &&& 1#64) != 0#64) = false ∧
    (((d <<< (1 : Nat)) ||| 1#64) >>> 1).toNat = d.toNat ∧
    ((((d <<< (1 : Nat)) ||| 1#64) &&& 1#64) != 0#64) = true
  have h2d : 2 * d.toNat < 2 ^ 61 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hd (by decide)) (by decide)
  have hsh : (d <<< (1 : Nat)).toNat = 2 * d.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans h2d (by decide))]
  have hand0 : ((d <<< (1 : Nat)) &&& 1#64) = 0#64 :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and, hsh, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mul_mod_right 2 d.toNat)
  have horNat : ((d <<< (1 : Nat)) ||| 1#64).toNat = 2 * d.toNat + 1 := by
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand0, BitVec.toNat_add, hsh,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right h2d 1) (by decide))]
  have hand1 : (((d <<< (1 : Nat)) ||| 1#64) &&& 1#64) = 1#64 :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and, horNat, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one, Nat.add_mod, Nat.mul_mod_right])
  refine ⟨?_, by simp [hand0], ?_, by simp [hand1]⟩
  · rw [BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    exact Nat.mul_div_right d.toNat (by decide)
  · rw [BitVec.toNat_ushiftRight, horNat, Nat.shiftRight_eq_div_pow, Nat.pow_one,
      Nat.mul_add_div (by decide)]; rfl

/-! ## 2. WP Proof for `cpc_bvp_check_fold` (`14`) -/

private theorem poolChild_eq_of_extract {pool : Array TermId} {tid po len : Nat} (idx : Nat)
    {cs : List Nat} (hex : extractPoolChildren? pool tid po len = some cs)
    (hi : idx < len) (hidxLt : po + idx < pool.size) :
    ∃ hlt : idx < cs.length, cs[idx]'hlt = (pool[po + idx]'hidxLt).toNat := by
  obtain ⟨hcsL, hcsG⟩ := extractPoolChildren?_spec _ _ _ _ _ hex
  have hlt : idx < cs.length := hcsL.symm ▸ hi
  have hg := hcsG idx hi hidxLt
  have hg' : cs[idx]? = some (cs[idx]'hlt) := List.getElem?_eq_getElem hlt
  exact ⟨hlt, Option.some.inj (hg'.symm.trans hg)⟩

private theorem fold_step_arith {a0 a1 : UInt32} {psz : Nat} {k : Val i64}
    (hfit : a0.toNat + a1.toNat ≤ psz) (hkLe : k.toNat ≤ a1.toNat) (hgt1 : 1 < k.toNat) :
    let k' := k - (1 : Val i64)
    k'.toNat = k.toNat - 1 ∧ 1 ≤ k'.toNat ∧ k'.toNat < k.toNat ∧ k'.toNat < a1.toNat ∧
    k.toNat = k'.toNat + 1 ∧ (BitVec.setWidth 64 a0.toBitVec + k').toNat = a0.toNat + k'.toNat ∧
    a0.toNat + k'.toNat < psz := by
  intro k'
  have hk'N : k'.toNat = k.toNat - 1 := bv64_sub_toNat (Nat.le_of_lt hgt1)
  have hk'Ge1 : 1 ≤ k'.toNat := hk'N ▸ Nat.le_sub_of_add_le (Nat.succ_le_of_lt hgt1)
  have hk'LtK : k'.toNat < k.toNat := hk'N ▸ Nat.sub_lt (Nat.lt_trans (by decide) hgt1) (by decide)
  have hk'LtLen : k'.toNat < a1.toNat := Nat.lt_of_lt_of_le hk'LtK hkLe
  have hkSucc : k.toNat = k'.toNat + 1 :=
    (Nat.sub_add_cancel (Nat.le_of_lt hgt1)).symm.trans (congrArg (· + 1) hk'N.symm)
  exact ⟨hk'N, hk'Ge1, hk'LtK, hk'LtLen, hkSucc,
    u32_add_u64_toNat (Nat.lt_trans hk'LtLen a1.toNat_lt),
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk'LtLen _) hfit⟩

section FoldHelpers
variable {d : DagView} {progBytes tmapBs : List UInt8} {vars : BinTree VarEntry}
  {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
  {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
  {assign : BVExpr.Assignment} {tid bvpNid : Nat} {nr : NodeRec}

private theorem bvp_bool_fold_base {curB : Nat} {wantOp : Val i64}
    (htidD : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har : nr.ar = .pooled)
    (hlenGe3 : 3 ≤ nr.a1.toNat) (h0Lt : nr.a0.toNat < (d.poolForNode tid).size)
    (hc0Lt : ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat < tid)
    (hb0Ne : (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat ≠
      0xFFFFFFFF)
    (hcurEq : curB = (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat)
    (hkind : (nr.op = NodeOp.and.toUInt16 ∧ wantOp.toNat = opGateAnd) ∨
      (nr.op = NodeOp.or.toUInt16 ∧ wantOp.toNat = opGateOr) ∨
      (nr.op = NodeOp.xor.toUInt16 ∧ wantOp.toNat = opGateXor))
    (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid)
    (hcont : ∀ (f : Prop → Prop → Prop) (u : Prop) (cs : List Nat),
      extractPoolChildren? (d.poolForNode tid) tid nr.a0.toNat nr.a1.toNat = some cs →
      (∀ c ∈ cs, c < tid ∧ d.nodeSortExt c = .bool) →
      ((wantOp.toNat = opGateAnd ∧ f = Core.smtAnd ∧ u = True) ∨
       (wantOp.toNat = opGateOr ∧ f = Core.smtOr ∧ u = False) ∨
       (wantOp.toNat = opGateXor ∧ f = Core.smtXor ∧ u = False)) →
      BvpEvalBool nodes assign curB (foldLeft1 f u ((cs.map holds).take 1)) →
      BvpEvalBool nodes assign bvpNid (foldLeft1 f u (cs.map holds))) :
    BvpEvalBool nodes assign bvpNid (holds tid) := by
  have hopOr : nr.op = NodeOp.and.toUInt16 ∨ nr.op = NodeOp.or.toUInt16 ∨
      nr.op = NodeOp.xor.toUInt16 := by
    rcases hkind with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨_, _, cs, hex, hcsS, hAnd, hOr, hXor⟩ := (hHom.pooled tid htidD nr hnr har).2.2.1 hopOr
  obtain ⟨h0Cs, hc0Eq⟩ := poolChild_eq_of_extract 0 hex
    (Nat.lt_of_lt_of_le (by decide) hlenGe3) (by simpa using h0Lt)
  have hc0Eq' : cs[0]'h0Cs = ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat := by
    simpa [Nat.add_zero] using hc0Eq
  have hb0Ev := artTmap_get_bool htmap hc0Lt rfl hb0Ne (hc0Eq' ▸ (hcsS _ (List.getElem_mem h0Cs)).2)
  rw [← hcurEq] at hb0Ev
  have h1 (f : Prop → Prop → Prop) (u : Prop) :
      BvpEvalBool nodes assign curB (foldLeft1 f u ((cs.map holds).take 1)) := by
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']
  rcases hkind with ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩
  · exact bvpEvalBool_iff_congr (hcont _ _ cs hex hcsS (Or.inl ⟨hwo1, rfl, rfl⟩) (h1 _ _))
      (hAnd hop1).symm
  · exact bvpEvalBool_iff_congr (hcont _ _ cs hex hcsS (Or.inr (Or.inl ⟨hwo1, rfl, rfl⟩)) (h1 _ _))
      (hOr hop1).symm
  · exact bvpEvalBool_iff_congr (hcont _ _ cs hex hcsS (Or.inr (Or.inr ⟨hwo1, rfl, rfl⟩)) (h1 _ _))
      (hXor hop1).symm

private theorem bvp_bv5_fold_base {cur w : Nat} {wantOp : Val i64}
    (htidD : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har : nr.ar = .pooled)
    (hsTidBv : d.nodeSortExt tid = .bv w) (hlenGe3 : 3 ≤ nr.a1.toNat)
    (h0Lt : nr.a0.toNat < (d.poolForNode tid).size)
    (hc0Lt : ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat < tid)
    (hb0Ne : (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat ≠
      0xFFFFFFFF)
    (hcurEq : cur = (auxRd32 tmapBs (4 * ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat)).toNat)
    (hbv5 : (nr.op = NodeOp.bvand.toUInt16 ∧ wantOp.toNat = opAnd) ∨
      (nr.op = NodeOp.bvor.toUInt16 ∧ wantOp.toNat = opOr) ∨
      (nr.op = NodeOp.bvxor.toUInt16 ∧ wantOp.toNat = opXor) ∨
      (nr.op = NodeOp.bvadd.toUInt16 ∧ wantOp.toNat = opAdd) ∨
      (nr.op = NodeOp.bvmul.toUInt16 ∧ wantOp.toNat = opMul))
    (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid)
    (hcont : ∀ (f : BitVec w → BitVec w → BitVec w) (u : BitVec w) (cs : List Nat),
      extractPoolChildren? (d.poolForNode tid) tid nr.a0.toNat nr.a1.toNat = some cs →
      (∀ c ∈ cs, c < tid ∧ d.nodeSortExt c = .bv w) →
      ((wantOp.toNat = opAnd ∧ f = (· &&& ·)) ∨ (wantOp.toNat = opOr ∧ f = (· ||| ·)) ∨
       (wantOp.toNat = opXor ∧ f = (· ^^^ ·)) ∨ (wantOp.toNat = opAdd ∧ f = (· + ·)) ∨
       (wantOp.toNat = opMul ∧ f = (· * ·))) →
      BvpEvalBv nodes assign cur w (foldLeft1 f u ((cs.map (bval w)).take 1)) →
      BvpEvalBv nodes assign bvpNid w (foldLeft1 f u (cs.map (bval w)))) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  have hopOr5 : nr.op = NodeOp.bvand.toUInt16 ∨ nr.op = NodeOp.bvor.toUInt16 ∨
      nr.op = NodeOp.bvxor.toUInt16 ∨ nr.op = NodeOp.bvadd.toUInt16 ∨
      nr.op = NodeOp.bvmul.toUInt16 := by
    rcases hbv5 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨_, _, cs, hex, hcsS, hAnd, hOr, hXor, hAdd, hMul⟩ :=
    (hHom.pooled tid htidD nr hnr har).2.2.2.1 hopOr5 w hsTidBv
  obtain ⟨h0Cs, hc0Eq⟩ := poolChild_eq_of_extract 0 hex
    (Nat.lt_of_lt_of_le (by decide) hlenGe3) (by simpa using h0Lt)
  have hc0Eq' : cs[0]'h0Cs = ((d.poolForNode tid)[nr.a0.toNat]'h0Lt).toNat := by
    simpa [Nat.add_zero] using hc0Eq
  have hb0Ev := artTmap_get_bv htmap hc0Lt rfl hb0Ne (hc0Eq' ▸ (hcsS _ (List.getElem_mem h0Cs)).2)
  rw [← hcurEq] at hb0Ev
  have h1 (f : BitVec w → BitVec w → BitVec w) (u : BitVec w) :
      BvpEvalBv nodes assign cur w (foldLeft1 f u ((cs.map (bval w)).take 1)) := by
    rwa [foldLeft1_take_one _ _ _ (by simp [h0Cs]), List.getElem_map, hc0Eq']
  rcases hbv5 with ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩ | ⟨hop1, hwo1⟩
  · rw [hAnd hop1]; exact hcont _ _ cs hex hcsS (Or.inl ⟨hwo1, rfl⟩) (h1 _ _)
  · rw [hOr hop1]; exact hcont _ _ cs hex hcsS (Or.inr (Or.inl ⟨hwo1, rfl⟩)) (h1 _ _)
  · rw [hXor hop1]; exact hcont _ _ cs hex hcsS (Or.inr (Or.inr (Or.inl ⟨hwo1, rfl⟩))) (h1 _ _)
  · rw [hAdd hop1]; exact hcont _ _ cs hex hcsS
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hwo1, rfl⟩)))) (h1 _ _)
  · rw [hMul hop1]; exact hcont _ _ cs hex hcsS
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨hwo1, rfl⟩)))) (h1 _ _)

private def FoldBoolCont (d : DagView) (nodes : BinTree ProgNode) (tmapBs : List UInt8)
    (tid bvpNid wantOp : Nat) (nr : NodeRec) (curB kb : Nat) : Prop :=
  ∀ bval ival holds assign (f : Prop → Prop → Prop) (u : Prop) (cs : List Nat),
    ArtDagHom d bval ival holds → ArtDagTmapValid d bval holds assign nodes tmapBs tid →
    extractPoolChildren? (d.poolForNode tid) tid nr.a0.toNat nr.a1.toNat = some cs →
    (∀ c ∈ cs, c < tid ∧ d.nodeSortExt c = .bool) →
    ((wantOp = opGateAnd ∧ f = Core.smtAnd ∧ u = True) ∨
     (wantOp = opGateOr ∧ f = Core.smtOr ∧ u = False) ∨
     (wantOp = opGateXor ∧ f = Core.smtXor ∧ u = False)) →
    BvpEvalBool nodes assign curB (foldLeft1 f u ((cs.map holds).take kb)) →
    BvpEvalBool nodes assign bvpNid (foldLeft1 f u (cs.map holds))

private def FoldAppCont (d : DagView) (nodes : BinTree ProgNode) (tmapBs : List UInt8)
    (tid bvpNid w : Nat) (nr : NodeRec) (curW cur k : Nat) : Prop :=
  ∀ bval ival holds (cs : List Nat), ArtDagHom d bval ival holds →
    extractPoolChildren? (d.poolForNode tid) tid nr.a0.toNat nr.a1.toNat = some cs →
    (∀ c ∈ cs, c < tid ∧ ∃ cw > 0, d.nodeSortExt c = .bv cw) →
    evalDagBvConcatList d bval cs = ⟨w, bval w tid⟩ →
    let p := evalDagBvConcatList d bval (cs.take k)
    curW = p.1 ∧ ∀ assign, ArtDagTmapValid d bval holds assign nodes tmapBs tid →
      BvpEvalBv nodes assign cur p.1 p.2 → BvpEvalBv nodes assign bvpNid w (bval w tid)

private def FoldBv5Cont (d : DagView) (nodes : BinTree ProgNode) (tmapBs : List UInt8)
    (tid bvpNid wantOp w : Nat) (nr : NodeRec) (cur k : Nat) : Prop :=
  ∀ bval ival holds assign (f : BitVec w → BitVec w → BitVec w) (u : BitVec w) (cs : List Nat),
    ArtDagHom d bval ival holds → ArtDagTmapValid d bval holds assign nodes tmapBs tid →
    extractPoolChildren? (d.poolForNode tid) tid nr.a0.toNat nr.a1.toNat = some cs →
    (∀ c ∈ cs, c < tid ∧ d.nodeSortExt c = .bv w) →
    ((wantOp = opAnd ∧ f = (· &&& ·)) ∨ (wantOp = opOr ∧ f = (· ||| ·)) ∨
     (wantOp = opXor ∧ f = (· ^^^ ·)) ∨ (wantOp = opAdd ∧ f = (· + ·)) ∨
     (wantOp = opMul ∧ f = (· * ·))) →
    BvpEvalBv nodes assign cur w (foldLeft1 f u ((cs.map (bval w)).take k)) →
    BvpEvalBv nodes assign bvpNid w (foldLeft1 f u (cs.map (bval w)))
end FoldHelpers

private c0_subexpr_slice! foldSlice from cpc_bvp_check_fold_body at []
  cut [kBool at [after_call "cpc_node_pool_base", to_jnz, jnzT],
       kApp at [after_call "cpc_node_pool_base", to_jnz, jnzF, to_jnz, jnzT],
       kBv5 at [after_call "cpc_node_pool_base", to_jnz, jnzF, to_jnz, jnzF]]

public theorem cpc_bvp_check_fold_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec) :
    ∀ xs m Q X, cpcBvpCheckFoldSpec xs m Q X → Func.wp Γ cpc_bvp_check_fold_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, tid, bvpNid, wantOp, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr, hP, htidT, hnr, har, hkind, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  refine with_art_dag_node hP htidD hnr fun wfMode in0Ptr certPtr in0 cert rom allSorts allSyms
      allNodes st Rst Rdag hctx hdag hnbEq hmSt hstIn0 hstCert hmDag hspAll ha0Eq ha1Eq
      _ _ _ _ hPoolB _ => ?_
  have hnotDtU : nr.op ≠ NodeOp.dtUpdater.toUInt16 := by
    rcases hkind with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> (rw [h]; decide)
  have hpoolFit : nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid.toNat).size := (hPoolB har).1
  have hpoolCh := (hPoolB har).2 hnotDtU
  fsplit_wp foldSlice_eq
  refine wp_let_tail3 fun kBool kApp kBv5 hkBool hkApp hkBv5 => ?_
  unfold foldSlice; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun hn => ?_
  obtain ⟨Rn, hmNode⟩ := hn; dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0_eq hmNode rfl ha0Eq ?_; c0s; refine wp_nr_a1_eq hmNode rfl ha1Eq ?_; c0s
  have hpoN : (BitVec.setWidth 64 nr.a0.toBitVec).toNat = nr.a0.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  have hlenN : (BitVec.setWidth 64 nr.a1.toBitVec).toNat = nr.a1.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  refine wp_jnz_ge_ret hret0 fun hlenGe3B => ?_
  have hlenGe3 : 3 ≤ nr.a1.toNat := hlenN ▸ hlenGe3B
  have hlenGe1 : 1 ≤ nr.a1.toNat := Nat.le_trans (by decide) hlenGe3
  have hlenPos : 0 < nr.a1.toNat := Nat.lt_of_lt_of_le (by decide) hlenGe3
  have h0Lt : nr.a0.toNat < (d.poolForNode tid.toNat).size :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hlenPos) hpoolFit
  have hc0Lt : ((d.poolForNode tid.toNat)[nr.a0.toNat]'h0Lt).toNat < tid.toNat := by
    simpa [Nat.add_zero] using hpoolCh 0 hlenPos (by simpa using h0Lt)
  c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl htidD fun hspTid => ?_
  dsimp only [Arg.val] at hspTid
  c0call hPool; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩
  let sp := rawNodeSpack in0 cert tid.toNat
  c0s; refine wp_jnz_split' (fun hnonBvB => ?_) (fun hbvTagB => ?_)
  · rw [← hkBool]
    have hboolKind : d.nodeSortExt tid.toNat = .bool ∧
        ((nr.op = NodeOp.and.toUInt16 ∧ wantOp.toNat = opGateAnd) ∨
         (nr.op = NodeOp.or.toUInt16 ∧ wantOp.toNat = opGateOr) ∨
         (nr.op = NodeOp.xor.toUInt16 ∧ wantOp.toNat = opGateXor)) := by
      rcases hkind with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨w, hbw, _⟩
      · exact ⟨h3, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨h3, Or.inr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨h3, Or.inr (Or.inr ⟨h1, h2⟩)⟩
      · exact absurd (spack_of_bv hbw hspTid).2.2.1 (jnz_ne_t hnonBvB)
    c0s; apply wp_loop_inv (ts := [i64, i64])
      (fun s ml => ml = m ∧ 1 ≤ s.2.1.toNat ∧ s.2.1.toNat ≤ nr.a1.toNat ∧
        FoldBoolCont d nodes tmapBs tid.toNat bvpNid.toNat wantOp.toNat nr s.1.toNat s.2.1.toNat)
      (fun s _ => s.2.1.toNat)
    · intro Jl hJl; c0s
      refine hJl (bvpNid, BitVec.setWidth 64 nr.a1.toBitVec, ()) m
        ⟨rfl, hlenN.symm ▸ hlenGe1, hlenN.symm ▸ Nat.le_refl _,
          fun _ _ holds _ _ _ cs _ _ hex _ _ hev => ?_⟩
      rwa [hlenN, ← (extractPoolChildren?_spec _ _ _ _ _ hex).1,
        ← List.length_map holds, List.take_length] at hev
    · rintro Jl ⟨curB, kb, ⟨⟩⟩ ml ⟨hml, hkb1, hkbLe, hcont⟩ ih
      subst ml; c0s; refine wp_jnz_split' (fun hgt1B => ?_) (fun hle1B => ?_)
      · obtain ⟨_, hkb'Ge1, hkb'Lt, hkb'Len, hkSucc, hidxN, hidxLt⟩ :=
          fold_step_arith hpoolFit hkbLe (jnz_lt_of_ult_t hgt1B)
        let kb' := kb - (1 : Val i64)
        c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hidxN hidxLt ?_
        let ck := (d.poolForNode tid.toNat)[nr.a0.toNat + kb'.toNat]'hidxLt
        have hckLt := hpoolCh kb'.toNat hkb'Len hidxLt
        c0s; refine wp_tmap_u32 hAux32 hP rfl rfl hckLt htidT ?_
        c0s; refine wp_jnz_ne_ret hret0 fun hbkNe => ?_
        c0s; refine wp_bvp_mr hMR hP rfl fun cur' hcur' => ?_
        c0s; refine wp_jnz_or_ok' hret0 hcur' fun hc => ?_
        c0s; refine ih (cur', kb', ()) m hkb'Lt ⟨rfl, hkb'Ge1, Nat.le_of_lt hkb'Len,
          fun bval ival holds assign f u cs hHom htmap hex hcsS hf hev' => ?_⟩
        obtain ⟨hkLtCs, hckEq⟩ := poolChild_eq_of_extract kb'.toNat hex hkb'Len hidxLt
        have hg := bvpEvalBool_gate hP.parsed hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.2.symm hc.2.2.2.1 hev'
          (artTmap_get_bool htmap hckLt rfl (bv64_ne_none_toNat hbkNe)
            (hckEq ▸ (hcsS _ (List.getElem_mem hkLtCs)).2))
        have hstepEv : BvpEvalBool nodes assign curB.toNat
            (f (foldLeft1 f u ((cs.map holds).take kb'.toNat)) (holds ck.toNat)) := by
          rcases hf with ⟨hop1, rfl, rfl⟩ | ⟨hop1, rfl, rfl⟩ | ⟨hop1, rfl, rfl⟩
          · exact hg.1 hop1
          · exact hg.2.1 hop1
          · exact hg.2.2.1 hop1
        have hsucc : foldLeft1 f u ((cs.map holds).take kb.toNat) =
            f (foldLeft1 f u ((cs.map holds).take kb'.toNat)) (holds ck.toNat) := by
          rw [hkSucc, foldLeft1_take_succ f u (cs.map holds) hkb'Ge1
            (by rw [List.length_map]; exact hkLtCs), List.getElem_map, hckEq]
        rw [← hsucc] at hstepEv
        exact hcont bval ival holds assign f u cs hHom htmap hex hcsS hf hstepEv
      · have hkbEq1 : kb.toNat = 1 := Nat.le_antisymm (jnz_ge_of_ult_f hle1B) hkb1
        c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hpoN h0Lt ?_
        c0s; refine wp_tmap_u32 hAux32 hP rfl rfl hc0Lt htidT ?_
        c0s; refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_
        c0s; refine wp_jnz_eq_ret hret0 fun hcurEq => ?_
        c0s; exact hQ 1#64 (Or.inr rfl) fun _ bval ival holds assign hHom htmap =>
          ⟨htidD, Or.inr ⟨hboolKind.1, bvp_bool_fold_base htidD hnr har hlenGe3 h0Lt hc0Lt
            (bv64_ne_none_toNat hb0Ne) (congrArg BitVec.toNat hcurEq) hboolKind.2 hHom htmap
            fun f u cs hex hcsS hf hb =>
              hcont bval ival holds assign f u cs hHom htmap hex hcsS hf (hkbEq1.symm ▸ hb)⟩⟩
  · obtain ⟨w, _, _, hsTidBv, hspLoW⟩ := spack_bv_tag_inv hspTid (jnz_eq hbvTagB)
    have hbvKind : (nr.op = NodeOp.bvand.toUInt16 ∧ wantOp.toNat = opAnd) ∨
        (nr.op = NodeOp.bvor.toUInt16 ∧ wantOp.toNat = opOr) ∨
        (nr.op = NodeOp.bvxor.toUInt16 ∧ wantOp.toNat = opXor) ∨
        (nr.op = NodeOp.bvadd.toUInt16 ∧ wantOp.toNat = opAdd) ∨
        (nr.op = NodeOp.bvmul.toUInt16 ∧ wantOp.toNat = opMul) ∨
        (nr.op = NodeOp.bvconcat.toUInt16 ∧ wantOp.toNat = opAppend) := by
      rcases hkind with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hbv⟩
      · rw [hsTidBv] at hs; cases hs
      · rw [hsTidBv] at hs; cases hs
      · rw [hsTidBv] at hs; cases hs
      · exact hbv
    c0s; refine wp_jnz_split' (fun happB => ?_) (fun hnotAppB => ?_)
    · rw [← hkApp]
      have hwoApp : wantOp.toNat = opAppend := congrArg BitVec.toNat (jnz_eq_t happB)
      have hopConcat : nr.op = NodeOp.bvconcat.toUInt16 := by
        rcases hbvKind with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hop, _⟩
        all_goals try (rw [hwoApp] at h; cases h)
        exact hop
      c0s; apply wp_loop_inv (ts := [i64, i64, i64])
        (fun s ml => ml = m ∧ 1 ≤ s.2.2.1.toNat ∧ s.2.2.1.toNat ≤ nr.a1.toNat ∧
          FoldAppCont d nodes tmapBs tid.toNat bvpNid.toNat w nr s.1.toNat s.2.1.toNat
            s.2.2.1.toNat)
        (fun s _ => s.2.2.1.toNat)
      · intro Jl hJl; c0s
        refine hJl (sp &&& (0xFFFFFFFF : Val i64), bvpNid, BitVec.setWidth 64 nr.a1.toBitVec, ()) m
          ⟨rfl, hlenN.symm ▸ hlenGe1, hlenN.symm ▸ Nat.le_refl _,
            fun bval _ _ cs _ hex _ htot => ?_⟩
        dsimp only
        rw [hlenN, ← (extractPoolChildren?_spec _ _ _ _ _ hex).1, List.take_length, htot]
        exact ⟨hspLoW, fun _ _ h => h⟩
      · rintro Jl ⟨curW, cur, k, ⟨⟩⟩ ml ⟨hml, hk1, hkLe, hcont⟩ ih
        subst ml; c0s; refine wp_jnz_split' (fun hgt1B => ?_) (fun hle1B => ?_)
        · obtain ⟨_, hk'Ge1, hk'Lt, hk'Len, hkSucc, hidxN, hidxLt⟩ :=
            fold_step_arith hpoolFit hkLe (jnz_lt_of_ult_t hgt1B)
          let k' := k - (1 : Val i64)
          c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hidxN hidxLt ?_
          let ck := (d.poolForNode tid.toNat)[nr.a0.toNat + k'.toNat]'hidxLt
          have hckLt := hpoolCh k'.toNat hk'Len hidxLt
          c0s; refine wp_tmap_u32 hAux32 hP rfl rfl hckLt htidT ?_
          c0s; refine wp_jnz_ne_ret hret0 fun hbkNe => ?_
          c0s; refine wp_bvp_mr hMR hP rfl fun cur' hcur' => ?_
          c0s; refine wp_jnz_or_ok' hret0 hcur' fun hc => ?_
          c0s; refine wp_dag_spack_u32 hSpack hdag hmDag hnbEq hspAll rfl rfl hckLt htidD
            fun hspCk => ?_
          let cw := rawNodeSpack in0 cert ck.toNat &&& (0xFFFFFFFF : Val i64)
          c0s; refine wp_jnz_lt_ret hret0 fun hcwLtB => ?_
          have hcwLt : cw.toNat < curW.toNat := by
            dsimp only [Arg.val] at hcwLtB; simpa only [cw, UInt32.toNat_toBitVec] using hcwLtB
          have hsubW : (curW - (rawNodeSpack in0 cert ck.toBitVec.toNat &&&
              (0xFFFFFFFF : Val i64))).toNat = curW.toNat - cw.toNat := by
            rw [UInt32.toNat_toBitVec]; exact bv64_sub_toNat (Nat.le_of_lt hcwLt)
          c0s; refine ih (_, cur', k', ()) m hk'Lt
            ⟨rfl, hk'Ge1, Nat.le_of_lt hk'Len, fun bval ival holds cs hHom hex hcsS htot => ?_⟩
          obtain ⟨hkLtCs, hckEq⟩ := poolChild_eq_of_extract k'.toNat hex hk'Len hidxLt
          obtain ⟨wk, _, hckSort⟩ := hckEq ▸ (hcsS _ (List.getElem_mem hkLtCs)).2
          have hcwEq : cw.toNat = wk := (spack_of_bv hckSort hspCk).2.2.2
          have hstepC := evalDagBvConcatList_take_succ d bval (k := k'.toNat) hk'Ge1 hkLtCs
            (by rwa [hckEq])
          obtain ⟨hcurWEq, hback⟩ := hcont bval ival holds cs hHom hex hcsS htot
          dsimp only [Arg.val] at hstepC ⊢; rw [hkSucc, hstepC] at hcurWEq hback
          dsimp only [Arg.val] at hcurWEq hback ⊢
          refine ⟨by rw [hsubW, hcurWEq, hcwEq]; exact Nat.add_sub_cancel _ _,
            fun assign htmap hev' => hback assign htmap (bvpEvalBv_append hP.parsed hc.1
              (hc.2.1.trans hwoApp) (hc.2.2.1.trans hcurWEq) hc.2.2.2.2.symm hc.2.2.2.1 rfl hev'
              (hckEq.symm ▸ artTmap_get_bv htmap hckLt rfl (bv64_ne_none_toNat hbkNe) hckSort))⟩
        · have hkEq1 : k.toNat = 1 := Nat.le_antisymm (jnz_ge_of_ult_f hle1B) hk1
          c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hpoN h0Lt ?_
          let c0 := (d.poolForNode tid.toNat)[nr.a0.toNat]'h0Lt
          c0s; refine wp_tmap_u32 hAux32 hP rfl rfl hc0Lt htidT ?_
          c0s; refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_
          c0s; refine wp_jnz_eq_ret hret0 fun hcurEq => ?_
          c0s; refine hQ 1#64 (Or.inr rfl) fun _ bval ival holds assign hHom htmap =>
            ⟨htidD, Or.inl ⟨w, hsTidBv, ?_⟩⟩
          obtain ⟨_, _, cs, hex, hcsS, htot⟩ :=
            (hHom.pooled tid.toNat htidD nr hnr har).2.2.2.2 hopConcat w hsTidBv
          obtain ⟨h0Cs, hc0Eq0⟩ := poolChild_eq_of_extract 0 hex hlenPos (by simpa using h0Lt)
          have hc0Eq : cs[0]'h0Cs = c0.toNat := by simpa [c0, Nat.add_zero] using hc0Eq0
          obtain ⟨_, _, hc0Sort⟩ := hc0Eq ▸ (hcsS _ (List.getElem_mem h0Cs)).2
          have hb0Ev := artTmap_get_bv htmap hc0Lt rfl (bv64_ne_none_toNat hb0Ne) hc0Sort
          rw [← congrArg BitVec.toNat hcurEq] at hb0Ev
          obtain ⟨_, hback⟩ := hcont bval ival holds cs hHom hex hcsS htot
          apply hback assign htmap
          rw [hkEq1, evalDagBvConcatList_take_one d bval h0Cs (by rwa [hc0Eq])]
          simpa [hc0Eq] using hb0Ev
    · rw [← hkBv5]
      have hwoNeApp : wantOp.toNat ≠ opAppend := fun h => jnz_ne hnotAppB (BitVec.eq_of_toNat_eq h)
      have hbv5 : (nr.op = NodeOp.bvand.toUInt16 ∧ wantOp.toNat = opAnd) ∨
          (nr.op = NodeOp.bvor.toUInt16 ∧ wantOp.toNat = opOr) ∨
          (nr.op = NodeOp.bvxor.toUInt16 ∧ wantOp.toNat = opXor) ∨
          (nr.op = NodeOp.bvadd.toUInt16 ∧ wantOp.toNat = opAdd) ∨
          (nr.op = NodeOp.bvmul.toUInt16 ∧ wantOp.toNat = opMul) := by
        rcases hbvKind with h | h | h | h | h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact absurd h hwoNeApp
      c0s; apply wp_loop_inv (ts := [i64, i64])
        (fun s ml => ml = m ∧ 1 ≤ s.2.1.toNat ∧ s.2.1.toNat ≤ nr.a1.toNat ∧
          FoldBv5Cont d nodes tmapBs tid.toNat bvpNid.toNat wantOp.toNat w nr s.1.toNat s.2.1.toNat)
        (fun s _ => s.2.1.toNat)
      · intro Jl hJl; c0s
        refine hJl (bvpNid, BitVec.setWidth 64 nr.a1.toBitVec, ()) m
          ⟨rfl, hlenN.symm ▸ hlenGe1, hlenN.symm ▸ Nat.le_refl _,
            fun bval _ _ _ _ _ cs _ _ hex _ _ hev => ?_⟩
        rwa [hlenN, ← (extractPoolChildren?_spec _ _ _ _ _ hex).1,
          ← List.length_map (bval w), List.take_length] at hev
      · rintro Jl ⟨cur, k, ⟨⟩⟩ ml ⟨hml, hk1, hkLe, hcont⟩ ih
        subst ml; c0s; refine wp_jnz_split' (fun hgt1B => ?_) (fun hle1B => ?_)
        · obtain ⟨_, hk'Ge1, hk'Lt, hk'Len, hkSucc, hidxN, hidxLt⟩ :=
            fold_step_arith hpoolFit hkLe (jnz_lt_of_ult_t hgt1B)
          let k' := k - (1 : Val i64)
          c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hidxN hidxLt ?_
          let ck := (d.poolForNode tid.toNat)[nr.a0.toNat + k'.toNat]'hidxLt
          have hckLt := hpoolCh k'.toNat hk'Len hidxLt
          c0s; refine wp_tmap_u32 hAux32 hP rfl rfl hckLt htidT ?_
          c0s; refine wp_jnz_ne_ret hret0 fun hbkNe => ?_
          c0s; refine wp_bvp_mr hMR hP rfl fun cur' hcur' => ?_
          c0s; refine wp_jnz_or_ok' hret0 hcur' fun hc => ?_
          c0s; refine ih (cur', k', ()) m hk'Lt ⟨rfl, hk'Ge1, Nat.le_of_lt hk'Len,
            fun bval ival holds assign f u cs hHom htmap hex hcsS hf hev' => ?_⟩
          obtain ⟨hkLtCs, hckEq⟩ := poolChild_eq_of_extract k'.toNat hex hk'Len hidxLt
          have hb := bvpEvalBv_bin hP.parsed hc.1 hc.2.1 (hc.2.2.1.trans hspLoW) hc.2.2.2.2.symm
            hc.2.2.2.1 hev' (artTmap_get_bv htmap hckLt rfl (bv64_ne_none_toNat hbkNe)
              (hckEq ▸ (hcsS _ (List.getElem_mem hkLtCs)).2))
          have hstepEv : BvpEvalBv nodes assign cur.toNat w
              (f (foldLeft1 f u ((cs.map (bval w)).take k'.toNat)) (bval w ck.toNat)) := by
            rcases hf with ⟨hop1, rfl⟩ | ⟨hop1, rfl⟩ | ⟨hop1, rfl⟩ | ⟨hop1, rfl⟩ | ⟨hop1, rfl⟩
            · exact hb.1 hop1
            · exact hb.2.1 hop1
            · exact hb.2.2.1 hop1
            · exact hb.2.2.2.1 hop1
            · exact hb.2.2.2.2.1 hop1
          have hsucc : foldLeft1 f u ((cs.map (bval w)).take k.toNat) =
              f (foldLeft1 f u ((cs.map (bval w)).take k'.toNat)) (bval w ck.toNat) := by
            rw [hkSucc, foldLeft1_take_succ f u (cs.map (bval w)) hk'Ge1
              (by rw [List.length_map]; exact hkLtCs), List.getElem_map, hckEq]
          rw [← hsucc] at hstepEv
          exact hcont bval ival holds assign f u cs hHom htmap hex hcsS hf hstepEv
        · have hkEq1 : k.toNat = 1 := Nat.le_antisymm (jnz_ge_of_ult_f hle1B) hk1
          c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl hpoN h0Lt ?_
          c0s; refine wp_tmap_u32 hAux32 hP rfl rfl hc0Lt htidT ?_
          c0s; refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_
          c0s; refine wp_jnz_eq_ret hret0 fun hcurEq => ?_
          c0s; exact hQ 1#64 (Or.inr rfl) fun _ bval ival holds assign hHom htmap =>
            ⟨htidD, Or.inl ⟨w, hsTidBv, bvp_bv5_fold_base htidD hnr har hsTidBv hlenGe3 h0Lt hc0Lt
              (bv64_ne_none_toNat hb0Ne) (congrArg BitVec.toNat hcurEq) hbv5 hHom htmap
              fun f u cs hex hcsS hf hb =>
                hcont bval ival holds assign f u cs hHom htmap hex hcsS hf (hkEq1.symm ▸ hb)⟩⟩

/-! ## 3. Shared Literal-Limbs Helper & `cpc_bvp_check_int_proj` (`15`) -/

private theorem wp_bvp_limbs_const {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hLimbs : Γ.Has "cpc_bvp_check_limbs_const" cpcBvpCheckLimbsConstSpec)
    {wfMode : WfMode} {workPtr in0Ptr certPtr progPtr tmapPtr : BitVec 64}
    {in0 cert progBytes tmapBs rom : List UInt8} {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {Rdag : Mem 64 → Prop}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {nTmap : Nat} {tid : Val i32} {a0 a1 : UInt32}
    {aLbase aCnt aProg aNid aW : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert d.prob rom d.cert allSorts allSyms allNodes)
    (hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m)
    (hle : a0.toNat + a1.toNat ≤ (d.litsForNode tid.toNat).size)
    (hLbase : aLbase.val = (if tid.toNat < (probHdrAt in0).toWire.nNodes.toNat then
        in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff
      else certPtr + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff) +
      BitVec.setWidth 64 a0.toBitVec * (8 : Val i64))
    (hCnt : aCnt.val = BitVec.setWidth 64 a1.toBitVec) (hProg : aProg.val = progPtr)
    (hk : ∀ (limbs : List UInt64) (r : BitVec 64),
      extractLitLimbs? (d.litsForNode tid.toNat) a0.toNat a1.toNat = some limbs →
      limbs.length = a1.toNat → (r = 0#64 ∨ r = 1#64) → (r = 1#64 → 0 < aW.val.toNat ∧
        ∀ assign, BvpEvalBv nodes assign aNid.val.toNat aW.val.toNat
          (BitVec.ofNat aW.val.toNat (limbsToNat limbs))) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "cpc_bvp_check_limbs_const" (aLbase, aCnt, aProg, aNid, aW, ()) k) m := by
  obtain ⟨base, bs, byteOff, limbs, hex, hlbEq, hlen, hbsFit, hbnd, hget, hbsOr⟩ :=
    litsForNode_limbs_props hctx (by cases d; exact hle)
  have hex' : extractLitLimbs? (d.litsForNode tid.toNat) a0.toNat a1.toNat = some limbs := by
    cases d; exact hex
  have hmBs : ∃ R₁, (bytes base bs ⋆ R₁) m := by
    rcases hbsOr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨bytes certPtr cert ⋆ Rdag, (by fperm hmDag)⟩
    · exact ⟨bytes in0Ptr in0 ⋆ Rdag, (by fperm hmDag)⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [hLbase, hCnt, hProg]
  exact hLimbs _ m _ X ⟨base, bs, byteOff, limbs, progBytes, vars, cwords, nodes, prog, hlbEq,
    hlen.trans (by rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]), hbsFit, hbnd, hget, hmBs,
    hP.parsed, hP.progFit.1, hP.progFit.2, hP.progMem, fun r hr hok => hk limbs r hex' hlen hr hok⟩

private theorem bv64_and1_eq_one {x : Val i64} (h : ((x &&& 1#64) != 0#64) = true) :
    (x &&& 1#64) = 1#64 := by
  have hlt2 : (x &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : Val i64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  exact BitVec.eq_of_toNat_eq (Nat.le_antisymm (Nat.le_sub_one_of_lt hlt2)
    (Nat.pos_of_ne_zero fun hz => bne_iff_ne.mp h (BitVec.eq_of_toNat_eq hz)))
private theorem bv_ofInt_nat_toInt_eq {w n : Nat} (hwPos : 0 < w) (hlt : n < 2 ^ (w - 1)) :
    (BitVec.ofInt w (n : Int)).toInt = (n : Int) :=
  bv_ofInt_toInt_eq hwPos
    (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
    (Int.ofNat_lt.mpr hlt)
private theorem bv_ofInt_neg_nat_toInt_eq {w n : Nat} (hwPos : 0 < w) (hlt : n < 2 ^ (w - 1)) :
    (BitVec.ofInt w (-(n : Int))).toInt = -(n : Int) :=
  bv_ofInt_toInt_eq hwPos (Int.neg_le_neg (Int.ofNat_le.mpr (Nat.le_of_lt hlt)))
    (Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
      (Int.ofNat_lt.mpr (Nat.two_pow_pos _)))
private theorem int_proj_safe_mul64 {a1 : UInt32} (ha1Lt : a1.toNat < 0x400000) :
    (BitVec.setWidth 64 a1.toBitVec * (64 : Val i64) + (1 : Val i64)).toNat =
      a1.toNat * 64 + 1 := by
  have ha1N : (BitVec.setWidth 64 a1.toBitVec).toNat = a1.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  have hmLt : a1.toNat * 64 < 0x10000000 := Nat.mul_lt_mul_of_pos_right ha1Lt (by decide)
  have hm : (BitVec.setWidth 64 a1.toBitVec * (64 : Val i64)).toNat = a1.toNat * 64 := by
    rw [BitVec.toNat_mul, ha1N, show (64 : Val i64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hmLt (by decide))]
  rw [bv64_add_toNat (by rw [hm]; exact Nat.lt_trans (Nat.add_lt_add_right hmLt 1) (by decide)), hm]
  rfl
private theorem int_proj_bv_sub_arith {wBv xwBv : Val i64} {xw : Nat}
    (hw32 : wBv.toNat < 2 ^ 32) (hxwEq : xwBv.toNat = xw) (hle : xwBv.toNat ≤ wBv.toNat) :
    let d := wBv - xwBv
    d.toNat = wBv.toNat - xw ∧ d.toNat < 2 ^ 60 ∧ xw + d.toNat = wBv.toNat ∧
    xw + d.toNat < 2 ^ 60 := by
  intro d
  have hsub : d.toNat = wBv.toNat - xw := by rw [bv64_sub_toNat hle, hxwEq]
  have hsum : xw + d.toNat = wBv.toNat := by rw [hsub]; exact Nat.add_sub_of_le (hxwEq ▸ hle)
  exact ⟨hsub, hsub ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hw32 (by decide)),
    hsum, hsum ▸ Nat.lt_trans hw32 (by decide)⟩
private theorem int_proj_bv_eq_ok {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {bvpNid bx w xw : Nat} {v : BitVec xw} (isSigned : Bool)
    (hwEq : w = xw) (hbxEv : BvpEvalBv nodes assign bx xw v) (hnidBx : bvpNid = bx) :
    BvpEvalBv nodes assign bvpNid w
      (BitVec.ofInt w (if isSigned then v.toInt else (v.toNat : Int))) := by
  rw [hnidBx]; subst hwEq
  cases isSigned
  · simpa [bv_ofInt_ubvToInt, BitVec.zeroExtend, BitVec.setWidth_eq] using hbxEv
  · simpa [bv_ofInt_sbvToInt, BitVec.signExtend_eq] using hbxEv
private theorem int_proj_bv_ext_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {bvpNid xw xw0 k0 w : Nat} {v : BitVec xw} {sgnB isSigned : Bool}
    (hxw : xw0 = xw) (hsum : xw0 + k0 = w) (hsgn : sgnB = isSigned)
    (hex : BvpEvalBv nodes assign bvpNid (xw0 + k0)
      (if sgnB then BitVec.signExtend (xw0 + k0) (hxw.symm ▸ v)
       else BitVec.zeroExtend (xw0 + k0) (hxw.symm ▸ v))) :
    BvpEvalBv nodes assign bvpNid w
      (BitVec.ofInt w (if isSigned then v.toInt else (v.toNat : Int))) := by
  subst hxw hsum hsgn
  cases sgnB
  · simpa [bv_ofInt_ubvToInt] using hex
  · simpa [bv_ofInt_sbvToInt] using hex

private c0_subexpr_slice! intProjSlice from cpc_bvp_check_int_proj_body at []
  cut [kIntPos at [after_call "cpc_node_addr", to_jnz, jnzT, to_jnz, jnzT],
       kIntNeg at [after_call "cpc_node_addr", to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzT],
       kBvSize at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kUbv at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kSbv at [after_call "cpc_node_addr", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
                to_jnz, jnzF, to_jnz, jnzT]]

public theorem cpc_bvp_check_int_proj_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hLitB : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec)
    (hLimbs : Γ.Has "cpc_bvp_check_limbs_const" cpcBvpCheckLimbsConstSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec)
    (hExt : Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec) :
    ∀ xs m Q X, cpcBvpCheckIntProjSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_int_proj_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, intTid, bvpNid, wAndSafe, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap,
     hP, htidT, _hsortInt, hw32, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have htidD : intTid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  refine with_art_dag_node hP htidD hnr fun wfMode in0Ptr certPtr in0 cert rom allSorts allSyms
      allNodes st Rst Rdag hctx hdag hnbEq hmSt hstIn0 hstCert hmDag hspAll ha0Eq ha1Eq
      hopEq harEq hIn1B _ _ hLitB0 => ?_
  obtain ⟨bval₀, ival₀, holds₀, hHom₀⟩ := artDagHom_exists_of_rawDagCtx hctx
  let wBv := wAndSafe >>> (OfNat.ofNat 1 : Nat)
  let nsBv := wAndSafe &&& (1 : Val i64)
  fsplit_wp intProjSlice_eq
  refine wp_let_tail5 fun kIntPos kIntNeg kBvSize kUbv kSbv
    hkIntPos hkIntNeg hkBvSize hkUbv hkSbv => ?_
  unfold intProjSlice; c0s
  refine wp_jnz_ne_ret hret0 fun hwNe => ?_; have hwPos : 0 < wBv.toNat := bv64_ne0_pos hwNe
  c0s; refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun hn => ?_
  obtain ⟨Rn, hmNode⟩ := hn; dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0_eq hmNode rfl ha0Eq ?_; c0s; refine wp_nr_a1_eq hmNode rfl ha1Eq ?_; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s; refine wp_nr_opar hmNode rfl ?_; c0s
  have ha1N : (BitVec.setWidth 64 nr.a1.toBitVec).toNat = nr.a1.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  refine wp_jnz_split' (fun harLitB => ?_) (fun _ => ?_)
  · have harLit : nr.ar = .literal := arity_eq_of_bv32 harEq (jnz_eq_t harLitB) rfl
    have hlitFit : nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode intTid.toNat).size := hLitB0 harLit
    have stepSafe {body : Tup Val [] → Expr Val Cont [i64]}
        {entry : Tup Cont [[]] → Expr Val Cont [i64]}
        (he : ∀ J : Cont [],
          entry (J, ()) =
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var nsBv, Arg.imm 1, ())) fun c =>
              .jnz (Arg.var c.fst)
                (.let_ (Op.mk (.cmp .uge i64 .bool (by decide))
                    (Arg.var (BitVec.setWidth 64 nr.a1.toBitVec), Arg.imm 0x400000, ())) fun c1 =>
                  .jnz (Arg.var c1.fst) (.ret (Arg.imm 0, ()))
                    (.let_ (Op.mk (.mul i64)
                        (Arg.var (BitVec.setWidth 64 nr.a1.toBitVec), Arg.imm 64, ())) fun m1 =>
                      .let_ (Op.mk (.add i64) (Arg.var m1.fst, Arg.imm 1, ())) fun m2 =>
                      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
                          (Arg.var m2.fst, Arg.var wBv, ())) fun c2 =>
                      .jnz (Arg.var c2.fst) (.ret (Arg.imm 0, ())) (.jump J ())))
                (.jump J ())))
        (hk : (nsBv = 1#64 → nr.a1.toNat * 64 + 1 ≤ wBv.toNat) → wp Γ Q X (body ()) m) :
        wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) entry) m := by
      refine art_wp_join_grp_mem (ts := [])
        (fun _ => nsBv = 1#64 → nr.a1.toNat * 64 + 1 ≤ wBv.toNat) (fun _ h => hk h) fun J hJ => ?_
      rw [he J]; c0s; refine wp_jnz_split' (fun _ => ?_)
        (fun hnsNe1B => by c0s; exact hJ () fun h => absurd h (jnz_ne hnsNe1B))
      c0s; refine wp_jnz_lt_ret hret0 fun ha1LtB => ?_
      c0s; refine wp_jnz_ge_ret hret0 fun hleWB => ?_
      c0s; exact hJ () fun _ => int_proj_safe_mul64 (ha1N ▸ ha1LtB) ▸ hleWB
    c0s; refine wp_jnz_split' (fun hopPosB => ?_) (fun _ => ?_)
    · rw [← hkIntPos]
      have hopPos : nr.op = NodeOp.intPos.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopPosB) rfl
      c0s; refine stepSafe (fun _ => rfl) fun hsafe => ?_
      c0call hLitB; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩; dsimp only; c0s
      refine wp_bvp_limbs_const (tid := intTid) (a0 := nr.a0) (a1 := nr.a1)
        hLimbs hP hctx hmDag hlitFit rfl rfl rfl fun limbs rc hex hlen hrc hok => ?_
      c0s; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom _ => ?_⟩
      rw [(hHom.intLit intTid.toNat htidD nr limbs hnr harLit hex).1 hopPos, BitVec.ofInt_natCast]
      refine ⟨(hok h1).2 assign, fun hns => ?_⟩
      rw [← BitVec.ofInt_natCast]
      exact bv_ofInt_nat_toInt_eq hwPos (Nat.lt_of_lt_of_le (limbsToNat_lt_pow64 limbs)
        (Nat.pow_le_pow_right (by decide)
          (Nat.mul_comm _ 64 ▸ hlen ▸ Nat.le_sub_of_add_le (hsafe (bv64_and1_eq_one hns)))))
    · c0s; refine wp_jnz_split' (fun hopNegB => ?_) (fun _ => by c0s; exact hret0)
      rw [← hkIntNeg]
      have hopNeg : nr.op = NodeOp.intNeg.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopNegB) rfl
      c0s; refine stepSafe (fun _ => rfl) fun hsafe => ?_
      c0s; refine wp_bvp_get hGet hP rfl (by decide) fun nx _ => ?_
      c0s; refine wp_bvp_get hGet hP rfl (by decide) fun cnode _ => ?_
      c0s; refine wp_jnz_ret hret0 fun _ => ?_
      c0s; refine wp_bvp_neg hNeg hP rfl fun rcN hrcN hokN => ?_
      c0s; refine wp_jnz_rc1_ret hret0 hrcN hokN fun hokN' => ?_
      c0call hLitB; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩; dsimp only; c0s
      refine wp_bvp_limbs_const (tid := intTid) (a0 := nr.a0) (a1 := nr.a1)
        hLimbs hP hctx hmDag hlitFit rfl rfl rfl fun limbs rc hex hlen hrc hok => ?_
      c0s; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom _ => ?_⟩
      rw [(hHom.intLit intTid.toNat htidD nr limbs hnr harLit hex).2 hopNeg]
      have hnegEv := hokN'.2.2 assign _ ((hok h1).2 assign); dsimp only [Arg.val] at hnegEv
      refine ⟨by rw [bv_ofInt_neg_nat]; exact hnegEv, fun hns => bv_ofInt_neg_nat_toInt_eq hwPos
        (Nat.lt_of_lt_of_le (limbsToNat_lt_pow64 limbs)
          (Nat.pow_le_pow_right (by decide)
            (Nat.mul_comm _ 64 ▸ hlen ▸ Nat.le_sub_of_add_le (hsafe (bv64_and1_eq_one hns)))))⟩
  · c0s; refine wp_jnz_eq_ret hret0 fun har1B => ?_
    have har1 : nr.ar = .inline1 := arity_eq_of_bv32 harEq har1B rfl
    have ha0Lt : nr.a0.toNat < intTid.toNat := (hIn1B har1).1
    c0s; refine wp_jnz_split' (fun hopSzB => ?_) (fun _ => ?_)
    · rw [← hkBvSize]
      have hopSz : nr.op = NodeOp.bvSize.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopSzB) rfl
      refine art_wp_join_grp_mem (ts := []) (fun _ => nsBv = 1#64 → 33 ≤ wBv.toNat)
        (fun _ hsafe => ?_)
        (fun _ hJsz => by
          c0s; refine wp_jnz_split' (fun _ => ?_)
            (fun hne => by c0s; exact hJsz () fun h => absurd h (jnz_ne hne))
          c0s; refine wp_jnz_ge_ret hret0 fun hge33 => by c0s; exact hJsz () fun _ => hge33)
      c0s; refine wp_dag_spack_u32 hSpack hdag hmDag hnbEq hspAll rfl rfl ha0Lt htidD fun hsp0 => ?_
      let xwBv := rawNodeSpack in0 cert nr.a0.toNat &&& (0xFFFFFFFF : Val i64)
      have hxw32 : xwBv.toNat < 2 ^ 32 := by
        dsimp only [xwBv]; rw [spack_low32_eq]; exact (BitVec.setWidth 32 _).isLt
      c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
        hP.progFit.2, by simpa only [xwBv, UInt32.toNat_toBitVec] using hxw32, hmProg,
        fun rc hrc hok => ?_⟩
      c0s; refine hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom _ => ?_⟩
      obtain ⟨xw, _, hxw28, hs0, hival⟩ :=
        (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.1 hopSz
      rw [hival, BitVec.ofInt_natCast]
      have hev := (hok h1).2.2 assign
      rw [UInt32.toNat_toBitVec] at hev; change BvpEvalBv _ _ _ _ (BitVec.ofNat _ xwBv.toNat) at hev
      rw [(spack_of_bv hs0 hsp0).2.2.2] at hev
      refine ⟨hev, fun hns => ?_⟩
      rw [← BitVec.ofInt_natCast]
      exact bv_ofInt_nat_toInt_eq hwPos (Nat.lt_of_lt_of_le (Nat.lt_trans hxw28 (by decide))
        (Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le (hsafe (bv64_and1_eq_one hns)))))
    · c0s; refine wp_jnz_split' (fun hopUbvB => ?_) (fun _ => ?_)
      · rw [← hkUbv]
        have hopUbv : nr.op = NodeOp.ubvToInt.toUInt16 :=
          u16_eq_of_bv32 hopEq (jnz_eq_t hopUbvB) rfl
        obtain ⟨xw, hxwPos, hs0⟩ :=
          (hHom₀.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.1 hopUbv
        c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha0Lt htidT ?_
        c0s; refine wp_jnz_ne_ret hret0 fun hbxNe => ?_
        c0s; refine wp_dag_spack_u32 hSpack hdag hmDag hnbEq hspAll rfl rfl ha0Lt htidD
          fun hsp0 => ?_
        let xwBv := rawNodeSpack in0 cert nr.a0.toNat &&& (0xFFFFFFFF : Val i64)
        have hxwEq : xwBv.toNat = xw := (spack_of_bv hs0.1 hsp0).2.2.2
        have hxw28 : xw < 2 ^ 28 := (spack_of_bv hs0.1 hsp0).2.1
        refine art_wp_join_grp_mem (ts := []) (fun _ => nsBv = 1#64 → xw + 1 ≤ wBv.toNat)
          (fun _ hsafe => ?_)
          (fun _ hJubv => by
            c0s; refine wp_jnz_split' (fun _ => ?_)
              (fun hne => by c0s; exact hJubv () fun h => absurd h (jnz_ne hne))
            c0s; refine wp_jnz_ge_ret hret0 fun hge => ?_
            rw [UInt32.toNat_toBitVec] at hge
            change (xwBv + (1 : Val i64)).toNat ≤ wBv.toNat at hge
            rw [bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add_right (hxwEq.symm ▸ hxw28) 1)
              (by decide)), hxwEq] at hge; c0s; exact hJubv () fun _ => hge)
        have mkQ (rc : Val i64) (hrc : rc = 0#64 ∨ rc = 1#64)
            (hev : rc = 1#64 → ∀ (bval : (w : Nat) → Nat → BitVec w) holds assign,
              ArtDagTmapValid d bval holds assign nodes tmapBs intTid.toNat →
              BvpEvalBv nodes assign bvpNid.toNat wBv.toNat
                (BitVec.ofInt wBv.toNat ((bval xw nr.a0.toNat).toNat : Int))) : Q (rc, ()) m :=
          hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom htmap => by
            obtain ⟨xw', _, hs0', hival⟩ :=
              (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.1 hopUbv
            cases SmtSort.bv.inj (hs0.1.symm.trans hs0'); rw [hival]
            exact ⟨hev h1 bval holds assign htmap, fun hns => bv_ofInt_nat_toInt_eq hwPos
              (Nat.lt_of_lt_of_le (bval xw nr.a0.toNat).isLt (Nat.pow_le_pow_right (by decide)
                (Nat.le_sub_of_add_le (hsafe (bv64_and1_eq_one hns)))))⟩⟩
        c0s; refine wp_jnz_split' (fun hwEqB => ?_) (fun _ => ?_)
        · have hwEqXw : wBv.toNat = xw := by
            have h := congrArg BitVec.toNat (jnz_eq_t hwEqB)
            rw [UInt32.toNat_toBitVec] at h; exact h.trans hxwEq
          c0s; refine wp_jnz_eq_ret hret0 fun hnidBx => ?_
          c0s; exact mkQ 1#64 (Or.inr rfl) fun _ _ _ _ htmap => int_proj_bv_eq_ok false hwEqXw
            (artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hbxNe) hs0.1)
            (congrArg BitVec.toNat hnidBx)
        · c0s; refine wp_jnz_split' (fun hwLtB => ?_) (fun hwGeB => ?_)
          · have hwLtXw : wBv.toNat < xw := by
              have h := jnz_lt_of_ult_t hwLtB; rw [UInt32.toNat_toBitVec] at h; exact hxwEq ▸ h
            c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_
            c0s; refine mkQ rc hrc fun h1 _ _ _ htmap => ?_
            obtain ⟨hbL, hbO, hbW, hbLo, hbA⟩ := hok h1
            exact bv_extract_zero_eq_ofInt_ubv (Nat.le_of_lt hwLtXw) _ ▸ bvpEvalBv_extract hP.parsed
              hbL hbO hbW hbLo hbA (artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hbxNe) hs0.1)
          · have hspXw : (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                (0xFFFFFFFF : Val i64)).toNat = xw := by
              simpa only [xwBv, UInt32.toNat_toBitVec] using hxwEq
            obtain ⟨_, hd60, hsumW, hsum60⟩ :=
              int_proj_bv_sub_arith hw32 hspXw (jnz_ge_of_ult_f hwGeB)
            have hshP := bv_shl1_props (d := wBv - _) hd60
            c0s; refine wp_bvp_ext hExt hP rfl (hspXw.symm ▸ hxwPos)
              (by dsimp only [Arg.val, lift2]; change _ + _ < 2 ^ 60; rw [hspXw, hshP.1]
                  exact hsum60) fun rc hrc hok => ?_
            c0s; exact mkQ rc hrc fun h1 _ _ assign htmap =>
              int_proj_bv_ext_cast (isSigned := false) hspXw
                (by dsimp only [Arg.val, lift2]; change _ + _ = wBv.toNat; rw [hspXw, hshP.1]
                    exact hsumW) hshP.2.1 (hok h1 assign _ (hspXw.symm ▸
                artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hbxNe) hs0.1))
      · c0s; refine wp_jnz_split' (fun hopSbvB => ?_) (fun _ => by c0s; exact hret0)
        rw [← hkSbv]
        have hopSbv : nr.op = NodeOp.sbvToInt.toUInt16 :=
          u16_eq_of_bv32 hopEq (jnz_eq_t hopSbvB) rfl
        obtain ⟨xw, hxwPos, hs0⟩ :=
          (hHom₀.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.2 hopSbv
        c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha0Lt htidT ?_
        c0s; refine wp_jnz_ne_ret hret0 fun hbxNe => ?_
        c0s; refine wp_dag_spack_u32 hSpack hdag hmDag hnbEq hspAll rfl rfl ha0Lt htidD
          fun hsp0 => ?_
        let xwBv := rawNodeSpack in0 cert nr.a0.toNat &&& (0xFFFFFFFF : Val i64)
        have hxwEq : xwBv.toNat = xw := (spack_of_bv hs0.1 hsp0).2.2.2
        refine art_wp_join_grp_mem (ts := []) (fun _ => nsBv = 1#64 → xw ≤ wBv.toNat)
          (fun _ hsafe => ?_)
          (fun _ hJsbv => by
            c0s; refine wp_jnz_split' (fun _ => ?_)
              (fun hne => by c0s; exact hJsbv () fun h => absurd h (jnz_ne hne))
            c0s; refine wp_jnz_ge_ret hret0 fun hge => ?_
            rw [UInt32.toNat_toBitVec] at hge; c0s; exact hJsbv () fun _ => hxwEq ▸ hge)
        have mkQ (rc : Val i64) (hrc : rc = 0#64 ∨ rc = 1#64)
            (hev : rc = 1#64 → ∀ (bval : (w : Nat) → Nat → BitVec w) holds assign,
              ArtDagTmapValid d bval holds assign nodes tmapBs intTid.toNat →
              BvpEvalBv nodes assign bvpNid.toNat wBv.toNat
                (BitVec.ofInt wBv.toNat (bval xw nr.a0.toNat).toInt)) : Q (rc, ()) m :=
          hQ rc hrc fun h1 => ⟨hwPos, fun bval ival holds assign hHom htmap => by
            obtain ⟨xw', _, hs0', hival⟩ :=
              (hHom.in1 intTid.toNat htidD nr hnr har1).2.2.2.2.2.2.2.2 hopSbv
            cases SmtSort.bv.inj (hs0.1.symm.trans hs0'); rw [hival]
            exact ⟨hev h1 bval holds assign htmap, fun hns => by
              rw [bv_ofInt_sbvToInt, BitVec.toInt_signExtend_of_le (hsafe (bv64_and1_eq_one hns))]⟩⟩
        c0s; refine wp_jnz_split' (fun hwEqB => ?_) (fun _ => ?_)
        · have hwEqXw : wBv.toNat = xw := by
            have h := congrArg BitVec.toNat (jnz_eq_t hwEqB)
            rw [UInt32.toNat_toBitVec] at h; exact h.trans hxwEq
          c0s; refine wp_jnz_eq_ret hret0 fun hnidBx => ?_
          c0s; exact mkQ 1#64 (Or.inr rfl) fun _ _ _ _ htmap => int_proj_bv_eq_ok true hwEqXw
            (artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hbxNe) hs0.1)
            (congrArg BitVec.toNat hnidBx)
        · c0s; refine wp_jnz_split' (fun hwLtB => ?_) (fun hwGeB => ?_)
          · have hwLtXw : wBv.toNat < xw := by
              have h := jnz_lt_of_ult_t hwLtB; rw [UInt32.toNat_toBitVec] at h; exact hxwEq ▸ h
            c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_
            c0s; refine mkQ rc hrc fun h1 _ _ _ htmap => ?_
            obtain ⟨hbL, hbO, hbW, hbLo, hbA⟩ := hok h1
            exact bv_extract_zero_eq_ofInt_sbv (Nat.le_of_lt hwLtXw) _ ▸ bvpEvalBv_extract hP.parsed
              hbL hbO hbW hbLo hbA (artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hbxNe) hs0.1)
          · have hspXw : (rawNodeSpack in0 cert nr.a0.toBitVec.toNat &&&
                (0xFFFFFFFF : Val i64)).toNat = xw := by
              simpa only [xwBv, UInt32.toNat_toBitVec] using hxwEq
            obtain ⟨_, hd60, hsumW, hsum60⟩ :=
              int_proj_bv_sub_arith hw32 hspXw (jnz_ge_of_ult_f hwGeB)
            have hshP := bv_shl1_props (d := wBv - _) hd60
            c0s; refine wp_bvp_ext hExt hP rfl (hspXw.symm ▸ hxwPos)
              (by dsimp only [Arg.val, lift2]; change _ + _ < 2 ^ 60; rw [hspXw, hshP.2.2.1]
                  exact hsum60) fun rc hrc hok => ?_
            c0s; exact mkQ rc hrc fun h1 _ _ assign htmap =>
              int_proj_bv_ext_cast (isSigned := true) hspXw
                (by dsimp only [Arg.val, lift2]; change _ + _ = wBv.toNat; rw [hspXw, hshP.2.2.1]
                    exact hsumW) hshP.2.2.2 (hok h1 assign _ (hspXw.symm ▸
                artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hbxNe) hs0.1))

/-! ## 4. WP Proof for `cpc_bvp_check_bv_simple` (`16`) -/

private c0_subexpr_slice! bvSimpleSlice from cpc_bvp_check_bv_simple_body at []
  cut [kVar at [after_call "cpc_bvp_get_arg", to_group, entry],
       kLit at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzT],
       kIn1 at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzT],
       kMid at [after_call "cpc_bvp_get_arg", to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
                after_call "cpc_aux_rd32" 2, to_jnz, jnzF,
                to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
                to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]]

public theorem cpc_bvp_check_bv_simple_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hLitB : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hLimbs : Γ.Has "cpc_bvp_check_limbs_const" cpcBvpCheckLimbsConstSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec) :
    ∀ xs m Q X, cpcBvpCheckBvSimpleSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_bv_simple_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog, nVmap, nTmap, w,
     hP, htidT, hsTid, hvmap, hvLen, hvFit, ⟨Rv, hmVmap⟩, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  obtain ⟨h32, _, _, _, _⟩ := bvp_valid_bounds hP.parsed.valid
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  refine with_art_dag_node hP htidD hnr fun wfMode in0Ptr certPtr in0 cert rom allSorts allSyms
      allNodes st Rst Rdag hctx hdag hnbEq hmSt hstIn0 hstCert hmDag hspAll ha0Eq ha1Eq
      hopEq harEq hIn1B hIn2B _ hLitB0 => ?_
  fsplit_wp bvSimpleSlice_eq
  refine wp_let_tail4 fun kVar kLit kIn1 kMid hkVar hkLit hkIn1 hkMid => ?_
  unfold bvSimpleSlice; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun hn => ?_
  obtain ⟨Rn, hmNode⟩ := hn; dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0_eq hmNode rfl ha0Eq ?_; c0s; refine wp_nr_a1_eq hmNode rfl ha1Eq ?_; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s; refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl htidD fun hspTid => ?_
  dsimp only [Arg.val] at hspTid
  let wBv := rawNodeSpack in0 cert tid.toNat &&& (0xFFFFFFFF : Val i64)
  have hwEq : wBv.toNat = w := (spack_of_bv hsTid hspTid).2.2.2
  c0s; refine wp_bvp_get hGet hP rfl (by decide) fun slot hslot => ?_
  refine art_wp_join_grp_mem (ts := []) (fun _ => True) (fun _ _ => ?_) fun _ hJvar => by
    rw [← hkVar]
    c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2,
      Nat.le_trans (by decide) h32, hmProg, ?_⟩
    have hnvHdr : (auxRd32 progBytes (0 + (8 : Val i64).toNat)).toNat = u32At progBytes 2 :=
      bvp_aux_hdr progBytes 2
    c0s; refine wp_jnz_split' (fun hslotLtB => ?_) (fun _ => by c0s; exact hJvar () trivial)
    have hslotLt : slot.toNat < u32At progBytes 2 := hnvHdr ▸ jnz_lt_of_ult_t hslotLtB
    c0s; refine wp_vmap_rd32 hAux32 hvLen hvFit hmVmap rfl rfl (hvmap.1 ▸ hslotLt) ?_
    c0s; refine wp_jnz_split' (fun hvtidEqB => ?_) (fun _ => by c0s; exact hJvar () trivial)
    c0s; refine hQ 1#64 (Or.inr rfl) fun _ bval _ holds _ _ => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
    rcases hslot with ⟨rfl, _⟩ | ⟨hbL, hbO, _, hbA⟩
    · exact absurd (u32At_lt progBytes 2) (Nat.not_lt_of_ge (Nat.succ_le_of_lt hslotLt))
    · have hvtid : (auxRd32 vmapBs (4 * slot.toNat)).toNat = tid.toNat := by
        have := congrArg BitVec.toNat (jnz_eq_t hvtidEqB); rwa [bv32_setWidth64_toNat] at this
      exact artVmap_eval_var_bv hP.parsed hvmap hbL hbO hbA.symm hvtid hsTid bval holds
  c0s; refine wp_jnz_split' (fun harLitB => ?_) (fun _ => ?_)
  · rw [← hkLit]
    have harLit : nr.ar = .literal := arity_eq_of_bv32 harEq (jnz_eq_t harLitB) rfl
    c0s; refine wp_jnz_eq_ret hret0 fun hopLitB => ?_
    have hopLit : nr.op = NodeOp.bvLit.toUInt16 := u16_eq_of_bv32 hopEq hopLitB rfl
    c0call hLitB; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩; dsimp only; c0s
    refine wp_bvp_limbs_const (tid := tid) (a0 := nr.a0) (a1 := nr.a1)
      hLimbs hP hctx hmDag (by cases d; exact hLitB0 harLit) rfl rfl rfl
      fun limbs rc hex _ hrc hok => ?_
    c0s; refine hQ rc hrc fun h1 bval _ holds hHom _ => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
    rw [hHom.bvLit tid.toNat htidD nr limbs w hnr hsTid harLit hopLit hex]
    have hev := (hok h1).2 (mkArtDagAssign d bval holds vmapBs nVmap); dsimp only [Arg.val] at hev
    exact (show ∀ w' (_ : w' = w),
      BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap) bvpNid.toNat w'
        (BitVec.ofNat w' (limbsToNat limbs)) →
      BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap) bvpNid.toNat w
        (BitVec.ofNat w (limbsToNat limbs)) from by rintro _ rfl h; exact h) wBv.toNat hwEq hev
  · c0s; refine wp_jnz_split' (fun har1B => ?_) (fun _ => ?_)
    · rw [← hkIn1]
      have har1 : nr.ar = .inline1 := arity_eq_of_bv32 harEq (jnz_eq_t har1B) rfl
      have ha0Lt : nr.a0.toNat < tid.toNat := (hIn1B har1).1
      c0s; refine wp_jnz_split' (fun hopPurB => ?_) (fun _ => ?_)
      · have hopPur : nr.op = NodeOp.purify.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopPurB) rfl
        c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha0Lt htidT ?_
        c0s; refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_
        c0s; refine wp_jnz_eq_ret hret0 fun hnidB0 => ?_
        c0s; refine hQ 1#64 (Or.inr rfl) fun _ bval _ _ hHom htmap =>
          ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hs0, hev⟩ := ((hHom.in1 tid.toNat htidD nr hnr har1).2.1 hopPur).1 w hsTid
        have hb0Ev := artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0
        rw [← congrArg BitVec.toNat hnidB0] at hb0Ev; rwa [hev]
      · c0s; refine wp_jnz_split' (fun hopNotB => ?_) (fun _ => ?_)
        · have hopNot : nr.op = NodeOp.bvnot.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopNotB) rfl
          c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha0Lt htidT ?_
          let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
          c0call hMU; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
            fun rc hrc hok => ?_⟩
          c0s; refine hQ rc hrc fun h1 bval _ _ hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
          obtain ⟨hbL, hbO, hbW, hbA⟩ := hok h1; rw [hwEq] at hbW
          obtain ⟨hs0, hev⟩ := (hHom.in1 tid.toNat htidD nr hnr har1).2.2.2.1 hopNot w hsTid
          have hb0Ne : b0.toNat ≠ 0xFFFFFFFF :=
            child_ne_none_of_lt hbL (hbA ▸ (bvp_child_lt_nid hP.parsed.valid hbL).2.1 hbO)
          rw [hev]
          exact (bvpEvalBv_un hP.parsed hbL hbO hbW hbA rfl
            (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0)).1 rfl
        · c0s; refine wp_jnz_split' (fun hopNegB => ?_) (fun _ => by c0s; exact hret0)
          have hopNeg : nr.op = NodeOp.bvneg.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopNegB) rfl
          c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha0Lt htidT ?_
          let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
          c0s; refine wp_jnz_ne_ret hret0 fun hb0Ne => ?_
          c0s; refine wp_bvp_neg hNeg hP rfl fun rc hrc hok => ?_
          c0s; refine hQ rc hrc fun h1 bval _ holds hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
          obtain ⟨hs0, hev⟩ := (hHom.in1 tid.toNat htidD nr hnr har1).2.2.2.2.1 hopNeg w hsTid
          have hb0Ev := artTmap_get_bv htmap ha0Lt rfl (bv64_ne_none_toNat hb0Ne) hs0
          rw [hev]
          exact (show ∀ w' (_ : w' = w),
            (∀ vx : BitVec w', BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
              b0.toNat w' vx → BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
              bvpNid.toNat w' (-vx)) →
            BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap) bvpNid.toNat w
              (-(bval w nr.a0.toNat)) from by rintro _ rfl hf; exact hf _ hb0Ev)
            wBv.toNat hwEq ((hok h1).2.2 _)
    · c0s; refine wp_jnz_eq_ret hret0 fun har2B => ?_
      have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq har2B rfl
      c0s; refine wp_jnz_ge_ret hret0 fun _ => ?_
      c0s; refine wp_jnz_ge_ret hret0 fun hopLeCatB => ?_
      have hopHi : nr.op.toNat ≤ 0x0055 := by
        change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x0055 at hopLeCatB
        rwa [op_u16_toNat_eq hopEq] at hopLeCatB
      have hch := hIn2B har2 fun hdt => by rw [hdt] at hopHi; exact absurd hopHi (by decide)
      have ha0Lt := hch.1; have ha1Lt := hch.2
      c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha0Lt htidT ?_
      let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
      c0s; refine wp_jnz_ne_ret hret0 fun hb0Ne' => ?_; have hb0Ne := bv64_ne_none_toNat hb0Ne'
      c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha1Lt htidT ?_
      let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
      c0s; refine wp_jnz_ne_ret hret0 fun hb1Ne' => ?_; have hb1Ne := bv64_ne_none_toNat hb1Ne'
      have stepBin {aP aN aO aW aA aB : Arg Val i64} (hopC : NodeOp)
          (hEqOp : nr.op = hopC.toUInt16)
          (haP : aP.val = progPtr) (haN : aN.val = bvpNid) (haW : aW.val = wBv)
          (haA : aA.val = b0) (haB : aB.val = b1)
          (hEvOp : ∀ x y : BitVec w, ∃ res, evalArtBvBinOp? hopC.toUInt16 x y = some res ∧
            ∀ assign, BvpEvalBv nodes assign b0.toNat w x → BvpEvalBv nodes assign b1.toNat w y →
              bvpNid.toNat < u32At progBytes 3 →
              bvpNodeField progBytes bvpNid.toNat 0 = aO.val.toNat →
              bvpNodeField progBytes bvpNid.toNat 1 = w →
              bvpNodeField progBytes bvpNid.toNat 2 = b0.toNat →
              bvpNodeField progBytes bvpNid.toNat 3 = b1.toNat →
              BvpEvalBv nodes assign bvpNid.toNat w res) :
          wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_bvp_match_bin"
            (aP, aN, aO, aW, aA, aB, ()) fun r => .ret (Arg.var r.fst, ())) m := by
        refine wp_bvp_mb hMB hP haP fun rc hrc hok => ?_
        c0s; refine hQ rc hrc fun h1 bval _ _ hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
        rw [haN] at hL hO hW hA hB'; rw [haW, hwEq] at hW; rw [haA] at hA; rw [haB] at hB'
        obtain ⟨res, heval, hmk⟩ := hEvOp (bval w nr.a0.toNat) (bval w nr.a1.toNat)
        obtain ⟨_, _, hs0, hs1, hresEq⟩ :=
          hHom.in2Bv tid.toNat htidD nr w res hnr har2 hsTid (hEqOp ▸ heval)
        rw [hresEq]
        exact hmk _ (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0)
          (artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1) hL hO hW hA hB'
      c0s; refine wp_jnz_split' (fun hB => by
          c0s; exact stepBin .bvand (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) rfl rfl rfl rfl rfl
            fun x y => ⟨x &&& y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
              (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
          c0s; exact stepBin .bvor (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) rfl rfl rfl rfl rfl
            fun x y => ⟨x ||| y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
              (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
          c0s; exact stepBin .bvxor (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) rfl rfl rfl rfl rfl
            fun x y => ⟨x ^^^ y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
              (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
          c0s; exact stepBin .bvadd (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) rfl rfl rfl rfl rfl
            fun x y => ⟨x + y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
              (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
          c0s; exact stepBin .bvmul (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) rfl rfl rfl rfl rfl
            fun x y => ⟨x * y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
              (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
          c0s; exact stepBin .bvurem (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) rfl rfl rfl rfl rfl
            fun x y => ⟨x % y, rfl, fun _ h0 h1 hL hO hW hA hB' =>
              (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.2.2.1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
          c0s; exact stepBin .bvshl (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) rfl rfl rfl rfl rfl
            fun x y => ⟨Bv.bvshl x y, rfl, fun _ h0 h1 hL hO hW hA hB' => by
              simpa only [Bv.bvshl, BitVec.shiftLeft_eq'] using
                (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.2.2.2.1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
          c0s; exact stepBin .bvlshr (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) rfl rfl rfl rfl rfl
            fun x y => ⟨Bv.bvlshr x y, rfl, fun _ h0 h1 hL hO hW hA hB' => by
              simpa only [Bv.bvlshr, BitVec.ushiftRight_eq'] using
                (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.2.2.2.2.1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
          c0s; exact stepBin .bvashr (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) rfl rfl rfl rfl rfl
            fun x y => ⟨Bv.bvashr x y, rfl, fun _ h0 h1 hL hO hW hA hB' => by
              simpa only [Bv.bvashr, BitVec.sshiftRight'] using
                (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.2.2.2.2.2.2.2 rfl⟩) fun _ => ?_
      rw [← hkMid]
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
      · have hopCat : nr.op = NodeOp.bvconcat.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
        c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_
        c0s; refine hQ rc hrc fun h1 bval _ _ hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
        obtain ⟨w0, w1, _, _, _, _, hs0, hs1, hsSum, hev⟩ :=
          (hHom.in2ConcatComp tid.toNat htidD nr hnr har2).1 hopCat
        have hwSum : w = w0 + w1 := SmtSort.bv.inj (hsTid.symm.trans hsSum)
        subst hwSum; rw [hev]
        exact bvpEvalBv_append hP.parsed hL hO (hW.trans hwEq) hA hB' rfl
          (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0) (artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1)
      have finishNegBin {bvpOp : Nat} (hopC : NodeOp) (hEqOp : nr.op = hopC.toUInt16)
          {inner rc : Val i64}
          (hinner : (inner = 0xFFFFFFFF#64 ∧ ¬ (bvpNid.toNat < u32At progBytes 3 ∧
              bvpNodeField progBytes bvpNid.toNat 0 = opNot ∧
              bvpNodeField progBytes bvpNid.toNat 1 = wBv.toNat)) ∨
            (bvpNid.toNat < u32At progBytes 3 ∧ bvpNodeField progBytes bvpNid.toNat 0 = opNot ∧
              bvpNodeField progBytes bvpNid.toNat 1 = wBv.toNat ∧
              inner.toNat = bvpNodeField progBytes bvpNid.toNat 2))
          (hrc : rc = 0#64 ∨ rc = 1#64)
          (hok : rc = 1#64 → inner.toNat < u32At progBytes 3 ∧
            bvpNodeField progBytes inner.toNat 0 = bvpOp ∧
            bvpNodeField progBytes inner.toNat 1 = wBv.toNat ∧
            bvpNodeField progBytes inner.toNat 2 = b0.toNat ∧
            bvpNodeField progBytes inner.toNat 3 = b1.toNat)
          (hEvOp : ∀ x y : BitVec w, ∃ innerRes,
            evalArtBvBinOp? hopC.toUInt16 x y = some (~~~innerRes) ∧
            ∀ assign (inner : Nat), BvpEvalBv nodes assign b0.toNat w x →
              BvpEvalBv nodes assign b1.toNat w y → inner < u32At progBytes 3 →
              bvpNodeField progBytes inner 0 = bvpOp → bvpNodeField progBytes inner 1 = w →
              bvpNodeField progBytes inner 2 = b0.toNat →
              bvpNodeField progBytes inner 3 = b1.toNat → BvpEvalBv nodes assign inner w innerRes) :
          Q (rc, ()) m := by
        refine hQ rc hrc fun h1 bval _ _ hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hIL, hIO, hIW, hIA, hIB⟩ := hok h1
        rcases hinner with ⟨rfl, _⟩ | ⟨hNL, hNO, hNW, hNA⟩; · exact absurd hIL bvp_none_lt_absurd
        obtain ⟨innerRes, heval, hmk⟩ := hEvOp (bval w nr.a0.toNat) (bval w nr.a1.toNat)
        obtain ⟨_, _, hs0, hs1, hresEq⟩ :=
          hHom.in2Bv tid.toNat htidD nr w (~~~innerRes) hnr har2 hsTid (hEqOp ▸ heval)
        rw [hresEq]
        exact (bvpEvalBv_un hP.parsed hNL hNO (hNW.trans hwEq) hNA.symm rfl
          (hmk _ inner.toNat (artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0)
            (artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1) hIL hIO (hIW.trans hwEq) hIA hIB)).1 rfl
      c0s; refine wp_jnz_split' (fun hB => by
        c0s; refine wp_bvp_get hGet hP rfl (by decide) fun inner hinner => ?_
        c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_
        c0s; exact finishNegBin .bvnand (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hinner hrc hok
          fun x y => ⟨x &&& y, rfl, fun _ _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
        c0s; refine wp_bvp_get hGet hP rfl (by decide) fun inner hinner => ?_
        c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_
        c0s; exact finishNegBin .bvnor (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hinner hrc hok
          fun x y => ⟨x ||| y, rfl, fun _ _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => by
        c0s; refine wp_bvp_get hGet hP rfl (by decide) fun inner hinner => ?_
        c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_
        c0s; exact finishNegBin .bvxnor (u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl) hinner hrc hok
          fun x y => ⟨x ^^^ y, rfl, fun _ _ h0 h1 hL hO hW hA hB' =>
            (bvpEvalBv_bin hP.parsed hL hO hW hA hB' h0 h1).2.2.1 rfl⟩) fun _ => ?_
      c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0s; exact hret0)
      have hopSub : nr.op = NodeOp.bvsub.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
      c0s; refine wp_bvp_ml hML hP rfl fun ny hny => ?_
      c0s; refine wp_bvp_neg hNeg hP rfl fun rc hrc hok => ?_
      c0s; refine hQ rc hrc fun h1 bval _ holds hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
      rcases hny with rfl | ⟨hL, hO, hW, hA, hB'⟩
      · exact absurd (hok h1).1 bvp_none_lt_absurd
      · obtain ⟨_, _, hs0, hs1, hresEq⟩ :=
          hHom.in2Bv tid.toNat htidD nr w (bval w nr.a0.toNat - bval w nr.a1.toNat)
            hnr har2 hsTid (by rw [hopSub]; rfl)
        rw [hresEq, BitVec.sub_eq_add_neg]
        have hb0Ev := artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0
        have hb1Ev := artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1
        exact (bvpEvalBv_bin hP.parsed hL hO (hW.trans hwEq) hA hB'.symm hb0Ev
          ((show ∀ w' (_ : w' = w),
            (∀ vx : BitVec w', BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
              b1.toNat w' vx → BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap)
              ny.toNat w' (-vx)) →
            BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVmap) ny.toNat w
              (-(bval w nr.a1.toNat)) from by rintro _ rfl hf; exact hf _ hb1Ev)
            _ hwEq ((hok h1).2.2 _))).2.2.2.1 rfl

/-! ## 5. WP Proof for `cpc_bvp_check_bv_ext` (`17`) -/

private theorem bv_rotl_zero_eq {w : Nat} (x : BitVec w) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
private theorem bv_rotr_zero_eq {w : Nat} (x : BitVec w) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
private theorem bvp_rep_one_eq {xw : Nat} (v : BitVec xw) :
    BitVec.replicate 1 v = (Nat.mul_one xw).symm ▸ v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : ∀ (m n : Nat) (h : m = n) (u : BitVec m) (j : Nat),
      (h ▸ u).getLsbD j = u.getLsbD j := by rintro _ _ rfl _ _; rfl
  rw [BitVec.getLsbD_replicate, hc _ _ (Nat.mul_one xw).symm _ i]
  have hi1 : i < xw := Nat.mul_one xw ▸ hi; simp [hi1, Nat.mod_eq_of_lt hi1]

section BvExtHelpers
variable {progBytes tmapBs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
  {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {d : DagView}
  {bval : (w : Nat) → Nat → BitVec w} {ival : Nat → Int} {holds : Nat → Prop}
  {assign : BVExpr.Assignment} {tid bvpNid : Nat} {nr : NodeRec}

private theorem bvp_udiv_eval_ok (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {w : Nat} (hwPos : 0 < w) {q msk b0 b1 : Nat} {x y : BitVec w}
    (hb0Ev : BvpEvalBv nodes assign b0 w x) (hb1Ev : BvpEvalBv nodes assign b1 w y)
    (hOL : bvpNid < u32At progBytes 3) (hOO : bvpNodeField progBytes bvpNid 0 = opOr)
    (hOW : bvpNodeField progBytes bvpNid 1 = w) (hOA : q = bvpNodeField progBytes bvpNid 2)
    (hOB : msk = bvpNodeField progBytes bvpNid 3) (hQL : q < u32At progBytes 3)
    (hQO : bvpNodeField progBytes q 0 = opUdiv) (hQW : bvpNodeField progBytes q 1 = w)
    (hQA : bvpNodeField progBytes q 2 = b0) (hQB : bvpNodeField progBytes q 3 = b1)
    (hmskEv : BvpEvalBv nodes assign msk w
      ((Nat.one_mul w).symm ▸ BitVec.replicate w (BitVec.ofBool (y == 0#w)))) :
    BvpEvalBv nodes assign bvpNid w (BitVec.smtUDiv x y) := by
  have hqEv := (bvpEvalBv_bin hp hQL hQO hQW hQA hQB hb0Ev hb1Ev).2.2.2.2.2.1 rfl
  have hor := (bvpEvalBv_bin hp hOL hOO hOW hOA.symm hOB.symm hqEv hmskEv).2.1 rfl
  rwa [← bv_smtUDiv_eq_or_mask hwPos]

private theorem nat_range5 {n a : Nat} (hlo : a ≤ n) (hhi : n ≤ a + 4) :
    n = a ∨ n = a + 1 ∨ n = a + 2 ∨ n = a + 3 ∨ n = a + 4 := by
  rcases Nat.eq_or_lt_of_le hlo with rfl | h1; · exact Or.inl rfl
  rcases Nat.eq_or_lt_of_le h1 with rfl | h2; · exact Or.inr (Or.inl rfl)
  rcases Nat.eq_or_lt_of_le h2 with rfl | h3; · exact Or.inr (Or.inr (Or.inl rfl))
  rcases Nat.eq_or_lt_of_le h3 with rfl | h4; · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_antisymm hhi h4))))

private theorem bvp_in2Idx_hop5 (hHom : ArtDagHom d bval ival holds) (htidD : tid < d.nNodes)
    (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hopLo : 0x0057 ≤ nr.op.toNat) (hopHi : nr.op.toNat ≤ 0x005B) :
    (nr.op = NodeOp.bvZeroExtend.toUInt16 ∨ nr.op = NodeOp.bvSignExtend.toUInt16 ∨
     nr.op = NodeOp.bvRepeat.toUInt16 ∨ nr.op = NodeOp.bvRotateLeft.toUInt16 ∨
     nr.op = NodeOp.bvRotateRight.toUInt16) ∧
    nr.a0.toNat < tid ∧ nr.a1.toNat < tid ∧ ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw := by
  have hop5 : nr.op = NodeOp.bvZeroExtend.toUInt16 ∨ nr.op = NodeOp.bvSignExtend.toUInt16 ∨
      nr.op = NodeOp.bvRepeat.toUInt16 ∨ nr.op = NodeOp.bvRotateLeft.toUInt16 ∨
      nr.op = NodeOp.bvRotateRight.toUInt16 := by
    rcases nat_range5 hopLo hopHi with h | h | h | h | h
    · exact Or.inl (u16_of_toNat_eq h)
    · exact Or.inr (Or.inl (u16_of_toNat_eq h))
    · exact Or.inr (Or.inr (Or.inl (u16_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (u16_of_toNat_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (u16_of_toNat_eq h))))
  refine ⟨hop5, ?_⟩
  have hi := hHom.in2Idx tid htidD nr hnr har2
  rcases hop5 with h | h | h | h | h
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.1 h; exact ⟨h0, h1, xw, hx, hs⟩
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.2.1 h; exact ⟨h0, h1, xw, hx, hs⟩
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.2.2.1 h; exact ⟨h0, h1, xw, hx, hs⟩
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.2.2.2.1 h; exact ⟨h0, h1, xw, hx, hs⟩
  · obtain ⟨h0, h1, xw, hx, hs, _⟩ := hi.2.2.2.2.2 h; exact ⟨h0, h1, xw, hx, hs⟩

private theorem bvp_ext_idx_cast {a1 xw xw0 k k0 : Nat} {sgn sgnB : Bool}
    (hxw : xw0 = xw) (hk : k0 = k) (hsgn : sgnB = sgn)
    (hex : BvpEvalBv nodes assign bvpNid (xw0 + k0)
      (if sgnB then BitVec.signExtend (xw0 + k0) (bval xw0 a1)
       else BitVec.zeroExtend (xw0 + k0) (bval xw0 a1))) :
    BvpEvalBv nodes assign bvpNid (xw + k)
      (if sgn then BitVec.signExtend (xw + k) (bval xw a1)
       else BitVec.zeroExtend (xw + k) (bval xw a1)) := by subst hxw hk hsgn; exact hex

private theorem bvp_rot0_eval_ok {w xw k : Nat} (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid) (htidD : tid < d.nNodes)
    (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2) (hsTid : d.nodeSortExt tid = .bv w)
    (hs1₀ : d.nodeSortExt nr.a1.toNat = .bv xw) (ha1Lt : nr.a1.toNat < tid)
    (hkNat : d.natLitAt? nr.a0.toNat = some k) (hrem0 : k % w = 0)
    (hbxNe : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat ≠ 0xFFFFFFFF)
    (hnidBx : bvpNid = (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat)
    (hopRot : nr.op = NodeOp.bvRotateLeft.toUInt16 ∨ nr.op = NodeOp.bvRotateRight.toUInt16) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  rcases hopRot with hL | hR
  · obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid htidD nr hnr har2).2.2.2.2.1 hL
    cases SmtSort.bv.inj (hs1₀.symm.trans hs1); obtain ⟨hsEq, hev⟩ := hkH _ hkNat
    cases SmtSort.bv.inj (hsTid.symm.trans hsEq)
    have hbxEv := artTmap_get_bv htmap ha1Lt rfl hbxNe hs1
    rw [← hnidBx] at hbxEv; rw [hev, ← bv_rotateLeft_mod, hrem0, bv_rotl_zero_eq]; exact hbxEv
  · obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid htidD nr hnr har2).2.2.2.2.2 hR
    cases SmtSort.bv.inj (hs1₀.symm.trans hs1); obtain ⟨hsEq, hev⟩ := hkH _ hkNat
    cases SmtSort.bv.inj (hsTid.symm.trans hsEq)
    have hbxEv := artTmap_get_bv htmap ha1Lt rfl hbxNe hs1
    rw [← hnidBx] at hbxEv; rw [hev, ← bv_rotateRight_mod, hrem0, bv_rotr_zero_eq]; exact hbxEv

private theorem bvp_rot_node_eval_ok (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {w xw k : Nat} {dArg : Val i64} (isLeft : Bool) (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid) (htidD : tid < d.nNodes)
    (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2) (hsTid : d.nodeSortExt tid = .bv w)
    (hs1₀ : d.nodeSortExt nr.a1.toNat = .bv xw) (ha1Lt : nr.a1.toNat < tid)
    (hkNat : d.natLitAt? nr.a0.toNat = some k)
    (hbxNe : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat ≠ 0xFFFFFFFF)
    (hd : dArg.toNat = k % w ∨ dArg.toNat = k)
    (hop : nr.op = if isLeft then NodeOp.bvRotateLeft.toUInt16 else NodeOp.bvRotateRight.toUInt16)
    (hL : bvpNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes bvpNid 0 = if isLeft then opRotL else opRotR)
    (hW : bvpNodeField progBytes bvpNid 1 = w)
    (hA : bvpNodeField progBytes bvpNid 2 = (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat)
    (hB' : bvpNodeField progBytes bvpNid 3 = dArg.toNat) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hop hO
    obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid htidD nr hnr har2).2.2.2.2.2 hop
    cases SmtSort.bv.inj (hs1₀.symm.trans hs1); obtain ⟨hsEq, hev⟩ := hkH _ hkNat
    cases SmtSort.bv.inj (hsTid.symm.trans hsEq)
    have hr := (bvpEvalBv_un hp hL hO hW hA hB' (artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)).2.2 rfl
    rw [hev]; rcases hd with hmod | hfull
    · rwa [hmod, bv_rotateRight_mod] at hr
    · rwa [hfull] at hr
  · simp only [↓reduceIte] at hop hO
    obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid htidD nr hnr har2).2.2.2.2.1 hop
    cases SmtSort.bv.inj (hs1₀.symm.trans hs1); obtain ⟨hsEq, hev⟩ := hkH _ hkNat
    cases SmtSort.bv.inj (hsTid.symm.trans hsEq)
    have hr := (bvpEvalBv_un hp hL hO hW hA hB' (artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)).2.1 rfl
    rw [hev]; rcases hd with hmod | hfull
    · rwa [hmod, bv_rotateLeft_mod] at hr
    · rwa [hfull] at hr

private theorem bvp_udiv1_mask_ok {msk b1 : Nat} {y : BitVec 1}
    (hb1Ev : BvpEvalBv nodes assign b1 1 y)
    (hok : ∀ vx : BitVec (1 : Val i64).toNat, BvpEvalBv nodes assign b1 (1 : Val i64).toNat vx →
      BvpEvalBv nodes assign msk 1 (if vx == 0#(1 : Val i64).toNat then 1#1 else 0#1)) :
    BvpEvalBv nodes assign msk 1
      ((Nat.one_mul 1).symm ▸ BitVec.replicate 1 (BitVec.ofBool (y == 0#1))) := by
  have h : BvpEvalBv nodes assign msk 1 (if y == 0#1 then 1#1 else 0#1) := hok y hb1Ev
  have hite : (if y == 0#1 then 1#1 else 0#1) = BitVec.ofBool (y == 0#1) := by
    cases (y == 0#1) <;> rfl
  rw [hite] at h
  have hrep1 (z : BitVec 1) : (Nat.one_mul 1).symm ▸ BitVec.replicate 1 z = z := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; have h0 := Nat.lt_one_iff.mp hi; subst h0; simp
  rwa [hrep1]

private theorem bvp_comp_eval_ok (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {dNid b0 b1 w cw : Nat} (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid) (htidD : tid < d.nNodes)
    (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hopComp : nr.op = NodeOp.bvcomp.toUInt16) (hw1 : w = 1)
    (hs0₀ : d.nodeSortExt nr.a0.toNat = .bv cw) (ha0Lt : nr.a0.toNat < tid)
    (ha1Lt : nr.a1.toNat < tid) (hb0 : (auxRd32 tmapBs (4 * nr.a0.toNat)).toNat = b0)
    (hb0Ne : b0 ≠ 0xFFFFFFFF) (hb1 : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat = b1)
    (hb1Ne : b1 ≠ 0xFFFFFFFF)
    (hxor : dNid < u32At progBytes 3 ∧ bvpNodeField progBytes dNid 0 = opXor ∧
      bvpNodeField progBytes dNid 1 = cw ∧ bvpNodeField progBytes dNid 2 = b0 ∧
      bvpNodeField progBytes dNid 3 = b1)
    (hok : ∀ vx : BitVec cw, BvpEvalBv nodes assign dNid cw vx →
      BvpEvalBv nodes assign bvpNid 1 (if vx == 0#cw then 1#1 else 0#1)) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  obtain ⟨cw', _, _, _, hs0, hs1, _, hev⟩ := (hHom.in2ConcatComp tid htidD nr hnr har2).2 hopComp
  cases SmtSort.bv.inj (hs0₀.symm.trans hs0)
  subst hw1; rw [hev]; change BvpEvalBv _ _ _ 1 (BitVec.ofBool (_ == _))
  have hizEv := hok _ ((bvpEvalBv_bin hp hxor.1 hxor.2.1 hxor.2.2.1 hxor.2.2.2.1 hxor.2.2.2.2
    (artTmap_get_bv htmap ha0Lt hb0 hb0Ne hs0)
    (artTmap_get_bv htmap ha1Lt hb1 hb1Ne hs1)).2.2.1 rfl)
  have hite : (if (bval cw nr.a0.toNat ^^^ bval cw nr.a1.toNat) == 0#cw then 1#1 else 0#1) =
      BitVec.ofBool (bval cw nr.a0.toNat == bval cw nr.a1.toNat) := by
    rw [← bv_comp_eq_is_zero_xor]
    cases ((bval cw nr.a0.toNat ^^^ bval cw nr.a1.toNat) == 0#cw) <;> rfl
  rwa [hite] at hizEv

private theorem bvp_intToBv_eval_ok {w w' : Nat} (hHom : ArtDagHom d bval ival holds)
    (htmap : ArtDagTmapValid d bval holds assign nodes tmapBs tid) (htidD : tid < d.nNodes)
    (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hopI2B : nr.op = NodeOp.intToBv.toUInt16) (ha1Lt : nr.a1.toNat < tid)
    (hkNat : d.natLitAt? nr.a0.toNat = some w) (hw' : w' = w)
    (hpr : ArtDagTmapValid d bval holds assign nodes tmapBs nr.a1.toBitVec.toNat →
      BvpEvalBv nodes assign bvpNid w' (BitVec.ofInt w' (ival nr.a1.toBitVec.toNat))) :
    BvpEvalBv nodes assign bvpNid w (bval w tid) := by
  have hbev := ((hHom.in2Idx tid htidD nr hnr har2).1 hopI2B).2.2.2 w hkNat
  rw [hbev.2.2]
  have htmap1 : ArtDagTmapValid d bval holds assign nodes tmapBs nr.a1.toBitVec.toNat :=
    ⟨Nat.le_trans (Nat.le_of_lt (by rw [UInt32.toNat_toBitVec]; exact ha1Lt)) htmap.1,
     Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt
       (by rw [UInt32.toNat_toBitVec]; exact ha1Lt))) htmap.2.1,
     fun k hk => htmap.2.2 k (Nat.lt_trans hk (by rw [UInt32.toNat_toBitVec]; exact ha1Lt))⟩
  have h := hpr htmap1; rw [UInt32.toNat_toBitVec] at h; subst hw'; exact h
end BvExtHelpers

private c0_subexpr_slice! bvExtSlice from cpc_bvp_check_bv_ext_body at []
  cut [kUdiv at [after_call "cpc_node_spack", to_jnz, jnzT, to_jnz, jnzT],
       kComp at [after_call "cpc_node_spack", to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzT],
       kI2b at [after_call "cpc_node_spack", to_jnz, jnzT, to_jnz, jnzF,
                to_jnz, jnzF, to_jnz, jnzT],
       kIdx5 at [after_call "cpc_node_spack", to_jnz, jnzT, to_jnz, jnzF,
                 to_jnz, jnzF, to_jnz, jnzF],
       kExtract at [after_call "cpc_node_spack", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kFold6 at [after_call "cpc_node_spack", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]]

public theorem cpc_bvp_check_bv_ext_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hNat : Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec)
    (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hExt : Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec)
    (hIZ : Γ.Has "cpc_bvp_check_is_zero" cpcBvpCheckIsZeroSpec)
    (hFold : Γ.Has "cpc_bvp_check_fold" cpcBvpCheckFoldSpec)
    (hIntProj : Γ.Has "cpc_bvp_check_int_proj" cpcBvpCheckIntProjSpec) :
    ∀ xs m Q X, cpcBvpCheckBvExtSpec xs m Q X → Func.wp Γ cpc_bvp_check_bv_ext_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, w, hP, htidT, hsTid, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have htidD : tid.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  refine with_art_dag_node hP htidD hnr fun wfMode in0Ptr certPtr in0 cert rom allSorts allSyms
      allNodes st Rst Rdag hctx hdag hnbEq hmSt hstIn0 hstCert hmDag hspAll ha0Eq ha1Eq
      hopEq harEq _ hIn2B hPoolB _ => ?_
  obtain ⟨bval₀, ival₀, holds₀, hHom₀⟩ := artDagHom_exists_of_rawDagCtx hctx
  fsplit_wp bvExtSlice_eq
  refine wp_let_tail6 fun kUdiv kComp kI2b kIdx5 kExtract kFold6
    hkUdiv hkComp hkI2b hkIdx5 hkExtract hkFold6 => ?_
  unfold bvExtSlice; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  refine wp_dag_naddr hAddr hdag hmDag rfl rfl (hnbEq.symm ▸ htidD) fun hn => ?_
  obtain ⟨Rn, hmNode⟩ := hn; dsimp only [Arg.val] at hmNode ⊢; c0s
  refine wp_nr_a0_eq hmNode rfl ha0Eq ?_; c0s; refine wp_nr_a1_eq hmNode rfl ha1Eq ?_; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s; refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl htidD fun hspTid => ?_
  dsimp only [Arg.val] at hspTid
  let wBv := rawNodeSpack in0 cert tid.toNat &&& (0xFFFFFFFF : Val i64)
  obtain ⟨hwPos, hw28, _, hwEq⟩ := spack_of_bv hsTid hspTid
  c0s; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
  · have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq (jnz_eq_t har2B) rfl
    c0s; refine wp_jnz_split' (fun hopUdivB => ?_) (fun _ => ?_)
    · rw [← hkUdiv]
      have hopUdiv : nr.op = NodeOp.bvudiv.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopUdivB) rfl
      have hch := hIn2B har2 fun hdt => by rw [hopUdiv] at hdt; cases hdt
      have ha0Lt := hch.1; have ha1Lt := hch.2
      c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha0Lt htidT ?_
      c0s; refine wp_jnz_ne_ret hret0 fun hb0Ne' => ?_; have hb0Ne := bv64_ne_none_toNat hb0Ne'
      c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha1Lt htidT ?_
      let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
      c0s; refine wp_jnz_ne_ret hret0 fun hb1Ne' => ?_; have hb1Ne := bv64_ne_none_toNat hb1Ne'
      c0s; refine wp_bvp_get hGet hP rfl (by decide) fun q hq => ?_
      c0s; refine wp_bvp_get hGet hP rfl (by decide) fun msk hmsk => ?_
      c0s; refine wp_bvp_mb hMB hP rfl fun rcQ hrcQ hokQ => ?_
      c0s; refine wp_jnz_rc1_ret hret0 hrcQ hokQ fun hQok => ?_
      rcases hq with ⟨rfl, _⟩ | ⟨hOL, hOO, hOW, hOA⟩; · exact absurd hQok.1 bvp_none_lt_absurd
      rcases hmsk with ⟨_, hNot⟩ | ⟨_, _, _, hOB⟩; · exact absurd ⟨hOL, hOO, hOW⟩ hNot
      have hQW' := hQok.2.2.1.trans hwEq; have hOW' := hOW.trans hwEq
      have ofBool_ite {n : Nat} (v : BitVec n) :
          (if v == 0#n then 1#1 else 0#1) = BitVec.ofBool (v == 0#n) := by cases (v == 0#n) <;> rfl
      have mkUdivQ {rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
          (hmskOk : rc = 1#64 → ∀ (bval : (w : Nat) → Nat → BitVec w) assign,
            BvpEvalBv nodes assign b1.toNat w (bval w nr.a1.toNat) →
            BvpEvalBv nodes assign msk.toNat w ((Nat.one_mul w).symm ▸
              BitVec.replicate w (BitVec.ofBool (bval w nr.a1.toNat == 0#w)))) : Q (rc, ()) m :=
        hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, by
          obtain ⟨_, _, hs0, hs1, hresEq⟩ := hHom.in2Bv tid.toNat htidD nr w
            (Bv.bvudiv (bval w nr.a0.toNat) (bval w nr.a1.toNat)) hnr har2 hsTid
            (by rw [hopUdiv]; rfl)
          rw [hresEq]; change BvpEvalBv _ _ _ _ (BitVec.smtUDiv _ _)
          have hb0Ev := artTmap_get_bv htmap ha0Lt rfl hb0Ne hs0
          have hb1Ev := artTmap_get_bv htmap ha1Lt rfl hb1Ne hs1
          exact bvp_udiv_eval_ok hP.parsed hwPos hb0Ev hb1Ev hOL hOO hOW' hOA hOB hQok.1 hQok.2.1
            hQW' hQok.2.2.2.1 hQok.2.2.2.2 (hmskOk h1 bval assign hb1Ev)⟩⟩
      c0s; refine wp_jnz_split' (fun hw1B => ?_) (fun _ => ?_)
      · have hw1 : w = 1 := hwEq.symm.trans (congrArg BitVec.toNat (jnz_eq_t hw1B))
        c0s; refine wp_bvp_iz hIZ hP rfl fun rc hrc hok => ?_
        c0s; exact mkUdivQ hrc fun h1 _ assign hb1Ev => by
          subst hw1; exact bvp_udiv1_mask_ok hb1Ev ((hok h1).2.2 assign)
      · c0s; refine wp_bvp_mr hMR hP rfl fun yz hyz => ?_
        c0s; refine wp_bvp_iz hIZ hP rfl fun rc hrc hok => ?_
        c0s; refine mkUdivQ hrc fun h1 bval assign hb1Ev => ?_
        rcases hyz with rfl | ⟨hML, hMO, hMW, hMB', hMA⟩
        · exact absurd (hok h1).1 bvp_none_lt_absurd
        have hyzEv : BvpEvalBv nodes assign yz.toNat 1
            (BitVec.ofBool (bval w nr.a1.toNat == 0#w)) :=
          (show ∀ w' (_ : w' = w), (∀ vx : BitVec w', BvpEvalBv nodes assign b1.toNat w' vx →
              BvpEvalBv nodes assign yz.toNat 1 (if vx == 0#w' then 1#1 else 0#1)) →
            BvpEvalBv nodes assign yz.toNat 1 (BitVec.ofBool (bval w nr.a1.toNat == 0#w)) from by
            rintro _ rfl hf; have h := hf _ hb1Ev; rwa [ofBool_ite] at h) wBv.toNat hwEq
            ((hok h1).2.2 assign)
        exact bvpEvalBv_replicate hP.parsed hML hMO (hMW.trans hwEq) hMA.symm (hMB'.trans hwEq)
          (Nat.one_mul w).symm hyzEv
    c0s; refine wp_jnz_split' (fun hopCompB => ?_) (fun _ => ?_)
    · rw [← hkComp]
      have hopComp : nr.op = NodeOp.bvcomp.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopCompB) rfl
      c0s; refine wp_jnz_eq_ret hret0 fun hw1B => ?_
      have hw1 : w = 1 := hwEq.symm.trans (congrArg BitVec.toNat hw1B)
      obtain ⟨cw, hcwPos, ha0Lt, ha1Lt, hs0₀, hs1₀, _, _⟩ :=
        (hHom₀.in2ConcatComp tid.toNat htidD nr hnr har2).2 hopComp
      c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha0Lt htidT ?_
      let b0 := auxRd32 tmapBs (4 * nr.a0.toNat)
      c0s; refine wp_jnz_ne_ret hret0 fun hb0Ne' => ?_; have hb0Ne := bv64_ne_none_toNat hb0Ne'
      c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha1Lt htidT ?_
      let b1 := auxRd32 tmapBs (4 * nr.a1.toNat)
      c0s; refine wp_jnz_ne_ret hret0 fun hb1Ne' => ?_; have hb1Ne := bv64_ne_none_toNat hb1Ne'
      c0s; refine wp_dag_spack_u32 hSpack hdag hmDag hnbEq hspAll rfl rfl ha0Lt htidD fun hsp0 => ?_
      let cwBv := rawNodeSpack in0 cert nr.a0.toNat &&& (0xFFFFFFFF : Val i64)
      have hcwEq : cwBv.toNat = cw := (spack_of_bv hs0₀ hsp0).2.2.2
      c0s; refine wp_bvp_get hGet hP rfl (by decide) fun nz _ => ?_
      have finishComp {dNid rc : Val i64} (hrc : rc = 0#64 ∨ rc = 1#64)
          (hxor : dNid.toNat < u32At progBytes 3 ∧ bvpNodeField progBytes dNid.toNat 0 = opXor ∧
            bvpNodeField progBytes dNid.toNat 1 = cw ∧
            bvpNodeField progBytes dNid.toNat 2 = b0.toNat ∧
            bvpNodeField progBytes dNid.toNat 3 = b1.toNat)
          (hok : rc = 1#64 → ∀ assign (vx : BitVec cw), BvpEvalBv nodes assign dNid.toNat cw vx →
            BvpEvalBv nodes assign bvpNid.toNat 1 (if vx == 0#cw then 1#1 else 0#1)) :
          Q (rc, ()) m :=
        hQ rc hrc fun h1 bval _ _ assign hHom htmap =>
          ⟨htidD, Or.inl ⟨w, hsTid, bvp_comp_eval_ok hP.parsed hHom htmap htidD hnr har2
            hopComp hw1 hs0₀ ha0Lt ha1Lt rfl hb0Ne rfl hb1Ne hxor (hok h1 assign)⟩⟩
      c0s; refine wp_jnz_split' (fun hcw1B => ?_) (fun _ => ?_)
      · have hcw1 : cw = 1 := by
          have h := congrArg BitVec.toNat (jnz_eq_t hcw1B)
          rw [UInt32.toNat_toBitVec] at h; exact hcwEq.symm.trans h
        c0s; refine wp_bvp_get hGet hP rfl (by decide) fun d1 _ => ?_
        c0s; refine wp_bvp_mb hMB hP rfl fun rcM hrcM hokM => ?_
        c0s; refine wp_jnz_rc1_ret hret0 hrcM hokM fun hd1Ok => ?_
        c0s; refine wp_bvp_iz hIZ hP rfl fun rc hrc hok => ?_
        c0s; revert hd1Ok; generalize cw = cwn at hcw1 hs0₀ hs1₀ hcwPos hcwEq finishComp ⊢
        subst hcw1; intro hd1Ok; exact finishComp hrc hd1Ok fun h1 => (hok h1).2.2
      · c0s; refine wp_bvp_ml hML hP rfl fun od _ => ?_
        c0s; refine wp_bvp_get hGet hP rfl (by decide) fun dNid _ => ?_
        c0s; refine wp_bvp_mb hMB hP rfl fun rcM hrcM hokM => ?_
        c0s; refine wp_jnz_rc1_ret hret0 hrcM hokM fun hDok => ?_
        have hDW' : bvpNodeField progBytes dNid.toNat 1 = cw :=
          hDok.2.2.1.trans (by dsimp only [Arg.val, lift2]; rw [UInt32.toNat_toBitVec]; exact hcwEq)
        c0s; refine wp_bvp_iz hIZ hP rfl fun rc hrc hok => ?_
        c0s; refine finishComp hrc ⟨hDok.1, hDok.2.1, hDW', hDok.2.2.2.1, hDok.2.2.2.2⟩
          fun h1 assign vx hvx => ?_
        exact (show ∀ c' (_ : c' = cw), (∀ u : BitVec c', BvpEvalBv nodes assign dNid.toNat c' u →
            BvpEvalBv nodes assign bvpNid.toNat 1 (if u == 0#c' then 1#1 else 0#1)) →
          BvpEvalBv nodes assign bvpNid.toNat 1 (if vx == 0#cw then 1#1 else 0#1) from by
          rintro _ rfl hf; exact hf vx hvx) _
          (by dsimp only [Arg.val, lift2]; rw [UInt32.toNat_toBitVec]; exact hcwEq)
          ((hok h1).2.2 assign)
    c0s; refine wp_jnz_split' (fun hopI2BB => ?_) (fun _ => ?_)
    · rw [← hkI2b]
      have hopI2B : nr.op = NodeOp.intToBv.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hopI2BB) rfl
      obtain ⟨ha0Lt, ha1Lt, hs1Int, _⟩ := (hHom₀.in2Idx tid.toNat htidD nr hnr har2).1 hopI2B
      c0s; refine wp_dag_nat_lit_u32 hNat hctx hmDag hnbEq rfl rfl ha0Lt htidD fun hnat => ?_
      c0s; refine wp_jnz_lt_ret hret0 fun hkLtBigB => ?_; have hkNat := hnat hkLtBigB
      c0s; refine wp_jnz_eq_ret hret0 fun hkwEqB => ?_
      have hkwEq : (rawNodeNatLitCode in0 cert nr.a0.toBitVec.toNat).toNat = w :=
        (congrArg BitVec.toNat hkwEqB).trans hwEq
      rw [UInt32.toNat_toBitVec] at hkwEq; rw [hkwEq] at hkNat
      have hshW := bv_shl1_props (d := wBv) (hwEq.symm ▸ Nat.lt_trans hw28 (by decide))
      c0call hIntProj; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, hP,
        by rw [UInt32.toNat_toBitVec]; exact Nat.lt_trans ha1Lt htidT,
        by rw [UInt32.toNat_toBitVec]; exact hs1Int,
        by change ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat < 2 ^ 32
           rw [hshW.1, hwEq]; exact Nat.lt_trans hw28 (by decide), fun rc hrc hok => ?_⟩
      c0s; refine hQ rc hrc fun h1 bval ival holds assign hHom htmap =>
        ⟨htidD, Or.inl ⟨w, hsTid, bvp_intToBv_eval_ok hHom htmap htidD hnr har2 hopI2B
          ha1Lt hkNat (hshW.1.trans hwEq) fun ht1 =>
            ((hok h1).2 bval ival holds assign hHom ht1).1⟩⟩
    rw [← hkIdx5]
    c0s; refine wp_jnz_ge_ret hret0 fun hopGeZextB => ?_
    c0s; refine wp_jnz_ge_ret hret0 fun hopLeRotrB => ?_
    have hopLo : 0x0057 ≤ nr.op.toNat := by
      change 0x0057 ≤ ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat at hopGeZextB
      rwa [op_u16_toNat_eq hopEq] at hopGeZextB
    have hopHi : nr.op.toNat ≤ 0x005B := by
      change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x005B at hopLeRotrB
      rwa [op_u16_toNat_eq hopEq] at hopLeRotrB
    obtain ⟨hop5, ha0Lt, ha1Lt, xw, hxwPos, hs1₀⟩ :=
      bvp_in2Idx_hop5 hHom₀ htidD hnr har2 hopLo hopHi
    c0s; refine wp_dag_nat_lit_u32 hNat hctx hmDag hnbEq rfl rfl ha0Lt htidD fun hnat => ?_
    c0s; refine wp_jnz_lt_ret hret0 fun hkLtBigB => ?_
    let kBv := rawNodeNatLitCode in0 cert nr.a0.toBitVec.toNat
    have hkNat : d.natLitAt? nr.a0.toNat = some kBv.toNat := by
      simpa only [kBv, UInt32.toNat_toBitVec] using hnat hkLtBigB
    c0s; refine wp_tmap_u32 hAux32 hP rfl rfl ha1Lt htidT ?_
    let bx := auxRd32 tmapBs (4 * nr.a1.toNat)
    c0s; refine wp_jnz_ne_ret hret0 fun hbxNe' => ?_; have hbxNe := bv64_ne_none_toNat hbxNe'
    c0s; refine wp_dag_spack_u32 hSpack hdag hmDag hnbEq hspAll rfl rfl ha1Lt htidD fun hsp1 => ?_
    let xwBv := rawNodeSpack in0 cert nr.a1.toBitVec.toNat &&& (0xFFFFFFFF : Val i64)
    have hxwEq : xwBv.toNat = xw := by
      simpa only [xwBv, UInt32.toNat_toBitVec] using (spack_of_bv hs1₀ hsp1).2.2.2
    c0s; refine wp_jnz_split' (fun hopZextB => ?_) (fun hopNeZextB => ?_)
    · have hopZext : nr.op = NodeOp.bvZeroExtend.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopZextB) rfl
      obtain ⟨_, _, xw', _, hs1', hkP⟩ := (hHom₀.in2Idx tid.toNat htidD nr hnr har2).2.1 hopZext
      cases SmtSort.bv.inj (hs1₀.symm.trans hs1')
      have hwSum : w = xw + kBv.toNat := SmtSort.bv.inj (hsTid.symm.trans (hkP _ hkNat).1)
      have hshK := bv_shl1_props (d := kBv)
        (Nat.lt_of_le_of_lt (Nat.le_add_left _ xw) (hwSum ▸ Nat.lt_trans hw28 (by decide)))
      c0s; refine wp_bvp_ext hExt hP rfl (hxwEq.symm ▸ hxwPos)
        (by dsimp only [Arg.val, lift2]; change xwBv.toNat + _ < 2 ^ 60
            rw [hxwEq, hshK.1, ← hwSum]; exact Nat.lt_trans hw28 (by decide)) fun rc hrc hok => ?_
      c0s; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
      obtain ⟨_, _, xw'', _, hs1, hkH⟩ := (hHom.in2Idx tid.toNat htidD nr hnr har2).2.1 hopZext
      cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
      have hex := hok h1 assign _ (hxwEq.symm ▸ artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)
      subst hwSum; rw [(hkH _ hkNat).2]
      simpa using bvp_ext_idx_cast (sgn := false) hxwEq hshK.1 hshK.2.1 hex
    c0s; refine wp_jnz_split' (fun hopSextB => ?_) (fun hopNeSextB => ?_)
    · have hopSext : nr.op = NodeOp.bvSignExtend.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopSextB) rfl
      obtain ⟨_, _, xw', _, hs1', hkP⟩ := (hHom₀.in2Idx tid.toNat htidD nr hnr har2).2.2.1 hopSext
      cases SmtSort.bv.inj (hs1₀.symm.trans hs1')
      have hwSum : w = xw + kBv.toNat := SmtSort.bv.inj (hsTid.symm.trans (hkP _ hkNat).1)
      have hshK := bv_shl1_props (d := kBv)
        (Nat.lt_of_le_of_lt (Nat.le_add_left _ xw) (hwSum ▸ Nat.lt_trans hw28 (by decide)))
      c0s; refine wp_bvp_ext hExt hP rfl (hxwEq.symm ▸ hxwPos)
        (by dsimp only [Arg.val, lift2]; change xwBv.toNat + _ < 2 ^ 60
            rw [hxwEq, hshK.2.2.1, ← hwSum]; exact Nat.lt_trans hw28 (by decide))
        fun rc hrc hok => ?_
      c0s; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
      obtain ⟨_, _, xw'', _, hs1, hkH⟩ := (hHom.in2Idx tid.toNat htidD nr hnr har2).2.2.1 hopSext
      cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
      have hex := hok h1 assign _ (hxwEq.symm ▸ artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)
      subst hwSum; rw [(hkH _ hkNat).2]
      simpa using bvp_ext_idx_cast (sgn := true) hxwEq hshK.2.2.1 hshK.2.2.2 hex
    c0s; refine wp_jnz_split' (fun hopRepB => ?_) (fun hopNeRepB => ?_)
    · have hopRep : nr.op = NodeOp.bvRepeat.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopRepB) rfl
      c0s; refine wp_jnz_split' (fun hk1B => ?_) (fun _ => ?_)
      · have hk1 : kBv.toNat = 1 := congrArg BitVec.toNat (jnz_eq_t hk1B)
        c0s; refine wp_jnz_eq_ret hret0 fun hnidBx => ?_
        c0s; refine hQ 1#64 (Or.inr rfl) fun _ bval _ _ assign hHom htmap =>
          ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid.toNat htidD nr hnr har2).2.2.2.1 hopRep
        cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
        obtain ⟨_, hsProd, hev⟩ := hkH _ hkNat
        have hwProd : w = xw * kBv.toNat := SmtSort.bv.inj (hsTid.symm.trans hsProd)
        have hbxEv := artTmap_get_bv htmap ha1Lt rfl hbxNe hs1
        rw [← congrArg BitVec.toNat hnidBx] at hbxEv
        subst hwProd; rw [hev, hk1, bvp_rep_one_eq]; exact bvpEvalBv_cast (Nat.mul_one xw) hbxEv
      · c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_
        c0s; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
        obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
        obtain ⟨_, _, xw', _, hs1, hkH⟩ := (hHom.in2Idx tid.toNat htidD nr hnr har2).2.2.2.1 hopRep
        cases SmtSort.bv.inj (hs1₀.symm.trans hs1)
        obtain ⟨_, hsProd, hev⟩ := hkH _ hkNat
        have hwProd : w = xw * kBv.toNat := SmtSort.bv.inj (hsTid.symm.trans hsProd)
        subst hwProd; rw [hev]
        exact bvpEvalBv_replicate hP.parsed hL hO (hW.trans hwEq) hA hB' rfl
          (artTmap_get_bv htmap ha1Lt rfl hbxNe hs1)
    have hopRot : nr.op = NodeOp.bvRotateLeft.toUInt16 ∨ nr.op = NodeOp.bvRotateRight.toUInt16 := by
      rcases hop5 with h | h | h | h | h
      · exact absurd (hopEq.trans (by rw [h]; rfl)) (jnz_ne hopNeZextB)
      · exact absurd (hopEq.trans (by rw [h]; rfl)) (jnz_ne hopNeSextB)
      · exact absurd (hopEq.trans (by rw [h]; rfl)) (jnz_ne hopNeRepB)
      · exact Or.inl h
      · exact Or.inr h
    c0s; refine wp_jnz_ret hret0 fun _ => ?_
    let remBv := kBv % wBv
    have hremNat : remBv.toNat = kBv.toNat % w := by
      dsimp only [remBv]; rw [BitVec.toNat_umod, hwEq]
    c0s
    · intro h0
      exact absurd (hwEq.symm.trans (by dsimp only [wBv, Arg.val] at h0 ⊢; rw [h0]; rfl))
        (Nat.ne_of_gt hwPos)
    refine art_wp_join_grp_mem (ts := []) (fun _ => True) (fun _ _ => ?_) fun _ hJrem => by
      c0s; refine wp_jnz_split' (fun hrem0B => ?_) (fun _ => by c0s; exact hJrem () trivial)
      have hrem0 : kBv.toNat % w = 0 :=
        hremNat.symm.trans (congrArg BitVec.toNat (jnz_eq_t hrem0B))
      c0s; refine wp_jnz_split' (fun hnidBxB => ?_) (fun _ => by c0s; exact hJrem () trivial)
      c0s; refine hQ 1#64 (Or.inr rfl) fun _ bval _ _ assign hHom htmap =>
        ⟨htidD, Or.inl ⟨w, hsTid, bvp_rot0_eval_ok hHom htmap htidD hnr har2 hsTid hs1₀
          ha1Lt hkNat hrem0 hbxNe (congrArg BitVec.toNat (jnz_eq_t hnidBxB)) hopRot⟩⟩
    have finishRot (isLeft : Bool)
        (hop : nr.op = if isLeft then NodeOp.bvRotateLeft.toUInt16
          else NodeOp.bvRotateRight.toUInt16)
        {dArg rc : Val i64} (hd : dArg.toNat = kBv.toNat % w ∨ dArg.toNat = kBv.toNat)
        (hrc : rc = 0#64 ∨ rc = 1#64)
        (hok : rc = 1#64 → bvpNid.toNat < u32At progBytes 3 ∧
          bvpNodeField progBytes bvpNid.toNat 0 = (if isLeft then opRotL else opRotR) ∧
          bvpNodeField progBytes bvpNid.toNat 1 = wBv.toNat ∧
          bvpNodeField progBytes bvpNid.toNat 2 = bx.toNat ∧
          bvpNodeField progBytes bvpNid.toNat 3 = dArg.toNat) : Q (rc, ()) m :=
      hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, by
        obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
        exact bvp_rot_node_eval_ok hP.parsed isLeft hHom htmap htidD hnr har2 hsTid hs1₀ ha1Lt
          hkNat hbxNe hd hop hL hO (hW.trans hwEq) hA hB'⟩⟩
    c0s; refine wp_jnz_split' (fun hopRotLB => ?_) (fun hopNeRotLB => ?_)
    · have hopL : nr.op = NodeOp.bvRotateLeft.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopRotLB) rfl
      c0s; refine wp_bvp_mb hMB hP rfl fun rc1 _ hok1 => ?_
      c0s; refine wp_jnz_split' (fun h1B => by
          c0s; exact finishRot true hopL (Or.inl hremNat) (Or.inr rfl) fun _ => hok1 (jnz_eq_t h1B))
        fun _ => by
          c0s; refine wp_bvp_mb hMB hP rfl fun rc2 hrc2 hok2 => by
            c0s; exact finishRot true hopL (Or.inr rfl) hrc2 hok2
    · have hopR : nr.op = NodeOp.bvRotateRight.toUInt16 :=
        hopRot.resolve_left fun h => jnz_ne hopNeRotLB (hopEq.trans (by rw [h]; rfl))
      c0s; refine wp_bvp_mb hMB hP rfl fun rc1 _ hok1 => ?_
      c0s; refine wp_jnz_split' (fun h1B => by
          c0s; exact finishRot false hopR (Or.inl hremNat) (Or.inr rfl)
            fun _ => hok1 (jnz_eq_t h1B))
        fun _ => by
          c0s; refine wp_bvp_mb hMB hP rfl fun rc2 hrc2 hok2 => by
            c0s; exact finishRot false hopR (Or.inr rfl) hrc2 hok2
  · c0s; refine wp_jnz_eq_ret hret0 fun harPB => ?_
    have harP : nr.ar = .pooled := arity_eq_of_bv32 harEq harPB rfl
    c0s; refine wp_jnz_split' (fun hopExtB => ?_) (fun _ => ?_)
    · rw [← hkExtract]
      have hopExt : nr.op = NodeOp.bvextract.toUInt16 :=
        u16_eq_of_bv32 hopEq (jnz_eq_t hopExtB) rfl
      c0s; refine wp_jnz_eq_ret hret0 fun ha13B => ?_
      have ha13 : nr.a1 = 3 := UInt32.eq_of_toBitVec_eq ha13B
      have hpoolLe : nr.a0.toNat + 3 ≤ (d.poolForNode tid.toNat).size :=
        ((hHom₀.pooled tid.toNat htidD nr hnr harP).1 hopExt ha13).1
      c0call hPool; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩
      have h1LtP : nr.a0.toNat + 1 < (d.poolForNode tid.toNat).size :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hpoolLe
      have h2LtP : nr.a0.toNat + 2 < (d.poolForNode tid.toNat).size :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hpoolLe
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl (idx := nr.a0.toNat + 1)
        (u32_add_u64_toNat (by decide)) h1LtP ?_
      let cLo := (d.poolForNode tid.toNat)[nr.a0.toNat + 1]'h1LtP
      c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl (idx := nr.a0.toNat + 2)
        (u32_add_u64_toNat (by decide)) h2LtP ?_
      let cX := (d.poolForNode tid.toNat)[nr.a0.toNat + 2]'h2LtP
      have hch := (hPoolB harP).2 fun hdt => by rw [hopExt] at hdt; cases hdt
      have hcLoLt : cLo.toNat < tid.toNat := hch 1 (by rw [ha13]; decide) h1LtP
      have hcXLt : cX.toNat < tid.toNat := hch 2 (by rw [ha13]; decide) h2LtP
      c0s; refine wp_dag_nat_lit_u32 hNat hctx hmDag hnbEq rfl rfl hcLoLt htidD fun hnat => ?_
      c0s; refine wp_jnz_lt_ret hret0 fun hloLtBigB => ?_
      let loBv := rawNodeNatLitCode in0 cert cLo.toBitVec.toNat
      have hloNat : d.natLitAt? cLo.toNat = some loBv.toNat := by
        simpa only [loBv, UInt32.toNat_toBitVec] using hnat hloLtBigB
      c0s; refine wp_tmap_u32 hAux32 hP rfl rfl hcXLt htidT ?_
      let bx := auxRd32 tmapBs (4 * cX.toNat)
      c0s; refine wp_bvp_mb hMB hP rfl fun rc hrc hok => ?_
      c0s; refine hQ rc hrc fun h1 bval _ _ assign hHom htmap => ⟨htidD, Or.inl ⟨w, hsTid, ?_⟩⟩
      obtain ⟨hL, hO, hW, hA, hB'⟩ := hok h1
      obtain ⟨_, cHi', cLo', cX', xw, _, hp1', hp2', _, _, _, _, hsX, hloH⟩ :=
        (hHom.pooled tid.toNat htidD nr hnr harP).1 hopExt ha13
      have hcLoEq : cLo' = cLo :=
        Option.some.inj (hp1'.symm.trans (Array.getElem?_eq_getElem h1LtP))
      have hcXEq : cX' = cX := Option.some.inj (hp2'.symm.trans (Array.getElem?_eq_getElem h2LtP))
      subst hcLoEq hcXEq
      have hbxNe : bx.toNat ≠ 0xFFFFFFFF :=
        child_ne_none_of_lt hL (hB' ▸ (bvp_child_lt_nid hP.parsed.valid hL).1 hO)
      rw [(hloH _ w hloNat hsTid).2.2]
      exact bvpEvalBv_extract hP.parsed hL hO (hW.trans hwEq) hA hB'
        (artTmap_get_bv htmap hcXLt rfl hbxNe hsX)
    rw [← hkFold6]
    have mkFold {wo : Val i64}
        (hk : (nr.op = NodeOp.bvand.toUInt16 ∧ wo.toNat = opAnd) ∨
          (nr.op = NodeOp.bvor.toUInt16 ∧ wo.toNat = opOr) ∨
          (nr.op = NodeOp.bvxor.toUInt16 ∧ wo.toNat = opXor) ∨
          (nr.op = NodeOp.bvadd.toUInt16 ∧ wo.toNat = opAdd) ∨
          (nr.op = NodeOp.bvmul.toUInt16 ∧ wo.toNat = opMul) ∨
          (nr.op = NodeOp.bvconcat.toUInt16 ∧ wo.toNat = opAppend)) :
        cpcBvpCheckFoldSpec (workPtr, progPtr, tmapPtr, tid, bvpNid, wo, ()) m
          (fun r m' => wp Γ Q X (.ret (Arg.var r.fst, ())) m') X :=
      ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, nr, hP, htidT, hnr, harP,
       Or.inr (Or.inr (Or.inr ⟨w, hsTid, hk⟩)), fun rc hrc hok => by c0s; exact hQ rc hrc hok⟩
    c0s; refine wp_jnz_split' (fun hB => by
      c0call hFold; exact mkFold (Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)) fun _ => ?_
    c0s; refine wp_jnz_split' (fun hB => by
      c0call hFold; exact mkFold (Or.inr (Or.inl ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)))
      fun _ => ?_
    c0s; refine wp_jnz_split' (fun hB => by
      c0call hFold; exact mkFold (Or.inr <| Or.inr <| Or.inl
        ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)) fun _ => ?_
    c0s; refine wp_jnz_split' (fun hB => by
      c0call hFold; exact mkFold (Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)) fun _ => ?_
    c0s; refine wp_jnz_split' (fun hB => by
      c0call hFold; exact mkFold (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)) fun _ => ?_
    c0s; refine wp_jnz_split' (fun hB => by
      c0call hFold; exact mkFold (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl, rfl⟩)) fun _ => by c0s; exact hret0

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

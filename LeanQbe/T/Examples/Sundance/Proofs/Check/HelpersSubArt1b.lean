/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubArt1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Init.Omega

/-!
# Sundance `StepOp.subArt` Node-Checker WP Proofs (`HelpersSubArt1b`)

Zero-`grind` FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry,
`0` warnings, `0` `maxHeartbeats` bumps) for C0 functions `14..19` in `Sundance/Check/SubArt.lean`:
- `sc_bvp_check_int_proj`
- `sc_bvp_check_bv_simple`
- `sc_bvp_check_bv_ext`
- `sc_bvp_check_int_cmp`
- `sc_bvp_check_bool_core`
- `sc_bvp_check_bv_pred`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubArt
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs

private structure HideQ1b (P : Prop) : Prop where
  val : P

public section

/-! ## 1. Additional Zero-`grind` Combinators & Call Wrappers (`15..19`) -/

theorem wp_let_urem_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hb : b ≠ 0#64) (hk : wp Γ Q X (k (a % b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.urem 64) (Arg.var a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_cmp_ule_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a.toNat ≤ b.toNat → wp Γ Q X eT m) (hF : b.toNat < a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

theorem wp_let_cmp_ule_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hgt : b.toNat < a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hgt (by bv_omega)

theorem wp_let_cmp_ult_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hge : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hge (by bv_omega)

theorem wp_let_cmp_ult_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hge : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hge (by bv_omega)

theorem wp_let_cmp_uge_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hlt : a.toNat < b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hlt (by bv_omega)

theorem wp_read_nat_lit {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_read_nat_lit" scReadNatLitSpec)
    {probPtr sortOff nodeOff litOff nLit tid : BitVec 64}
    {aTid : Arg Val i64} {prob : SundanceProb} {probBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hT : aTid.val = tid) (hm : (bytes probPtr probBytes ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hSO : sortOff.toNat = prob.hdr.layout.sortOff)
    (hNO : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hLO : litOff.toNat = prob.hdr.layout.litOff)
    (hNL : nLit.toNat = prob.lits.size) (htid : tid.toNat < prob.nodes.size)
    (hk : ∀ r : BitVec 64,
      ((r &&& 1#64) = 1#64 →
        (r >>> (1 : Nat)).toNat < 2 ^ 32 ∧
        dagNatLitAt? (probToDag prob) tid.toNat = some (r >>> (1 : Nat)).toNat) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_read_nat_lit"
      (Arg.var probPtr, Arg.var sortOff, Arg.var nodeOff, Arg.var litOff, Arg.var nLit, aTid, ())
      k) m := by
  simp only [wp, vals]; rw [hT]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, sortOff, nodeOff, litOff, nLit, tid, ()) m _ X
      ⟨prob, probBytes, R, hm, hprob, hwf, hSO, hNO, hLO, hNL, htid, fun r hr => hk r (by
        intro h1; have h := hr h1
        have hsh : (r >>> (1 : BitVec 64)).toNat = (r >>> (1 : Nat)).toNat := by
          rw [BitVec.ushiftRight_eq']; rfl
        rwa [hsh] at h)⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_bv_simple {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_bv_simple" scBvpCheckBvSimpleSpec)
    {probPtr progPtr tmapPtr vmapPtr tid bvpNid : BitVec 64}
    {aTid aNid : Arg Val i64}
    {prob : SundanceProb} {probBytes progBytes tmapBytes vmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {nVars : Nat}
    {n : NodeRec} {sr : SortRec} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hT : aTid.val = tid) (hN : aNid.val = bvpNid)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hv : ArtVmapValid prob progBytes vmapBytes nVars)
    (htid : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hkind : sr.kind = .bv)
    (htmap : 4 * tid.toNat ≤ tmapBytes.length) (htmap60 : tmapBytes.length < 2 ^ 60)
    (hvmap60 : vmapBytes.length < 2 ^ 60)
    (hm : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        let assign := mkArtAssign prob M ρ vmapBytes nVars
        ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
        BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_bv_simple"
      (Arg.var probPtr, Arg.var progPtr, Arg.var tmapPtr, Arg.var vmapPtr, aTid, aNid, ()) k)
      m := by
  simp only [wp, vals]; rw [hT, hN]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ()) m _ X
      ⟨prob, probBytes, progBytes, tmapBytes, vmapBytes, vars, cwords, nodes, prog, nVars, n, sr, R,
       hprob, hwf, htyp, hp, h60, hv, htid, hn, hsr, hkind, htmap, htmap60, hvmap60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_bv_ext {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_bv_ext" scBvpCheckBvExtSpec)
    {probPtr progPtr tmapPtr tid bvpNid : BitVec 64} {aTid aNid : Arg Val i64}
    {prob : SundanceProb} {probBytes progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {n : NodeRec} {sr : SortRec} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hT : aTid.val = tid) (hN : aNid.val = bvpNid)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (htid : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hkind : sr.kind = .bv)
    (htmap : 4 * tid.toNat ≤ tmapBytes.length) (htmap60 : tmapBytes.length < 2 ^ 60)
    (hm : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
        ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
        BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_bv_ext"
      (Arg.var probPtr, Arg.var progPtr, Arg.var tmapPtr, aTid, aNid, ()) k) m := by
  simp only [wp, vals]; rw [hT, hN]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, progPtr, tmapPtr, tid, bvpNid, ()) m _ X
      ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, n, sr, R,
       hprob, hwf, htyp, hp, h60, htid, hn, hsr, hkind, htmap, htmap60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_int_cmp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_int_cmp" scBvpCheckIntCmpSpec)
    {probPtr progPtr tmapPtr tid bvpNid : BitVec 64} {aTid aNid : Arg Val i64}
    {prob : SundanceProb} {probBytes progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {n : NodeRec} {sr : SortRec} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hT : aTid.val = tid) (hN : aNid.val = bvpNid)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (htid : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hkind : sr.kind = .bool)
    (htmap : 4 * tid.toNat ≤ tmapBytes.length) (htmap60 : tmapBytes.length < 2 ^ 60)
    (hm : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
        ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
        BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_int_cmp"
      (Arg.var probPtr, Arg.var progPtr, Arg.var tmapPtr, aTid, aNid, ()) k) m := by
  simp only [wp, vals]; rw [hT, hN]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, progPtr, tmapPtr, tid, bvpNid, ()) m _ X
      ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, n, sr, R,
       hprob, hwf, htyp, hp, h60, htid, hn, hsr, hkind, htmap, htmap60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_bool_core {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_bool_core" scBvpCheckBoolCoreSpec)
    {probPtr progPtr tmapPtr vmapPtr tid bvpNid : BitVec 64}
    {aTid aNid : Arg Val i64}
    {prob : SundanceProb} {probBytes progBytes tmapBytes vmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {nVars : Nat}
    {n : NodeRec} {sr : SortRec} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hT : aTid.val = tid) (hN : aNid.val = bvpNid)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hv : ArtVmapValid prob progBytes vmapBytes nVars)
    (htid : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hkind : sr.kind = .bool)
    (htmap : 4 * tid.toNat ≤ tmapBytes.length) (htmap60 : tmapBytes.length < 2 ^ 60)
    (hvmap60 : vmapBytes.length < 2 ^ 60)
    (hm : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        let assign := mkArtAssign prob M ρ vmapBytes nVars
        ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
        BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_bool_core"
      (Arg.var probPtr, Arg.var progPtr, Arg.var tmapPtr, Arg.var vmapPtr, aTid, aNid, ()) k)
      m := by
  simp only [wp, vals]; rw [hT, hN]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ()) m _ X
      ⟨prob, probBytes, progBytes, tmapBytes, vmapBytes, vars, cwords, nodes, prog, nVars, n, sr, R,
       hprob, hwf, htyp, hp, h60, hv, htid, hn, hsr, hkind, htmap, htmap60, hvmap60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_bv_pred {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_bv_pred" scBvpCheckBvPredSpec)
    {probPtr progPtr tmapPtr tid bvpNid : BitVec 64} {aTid aNid : Arg Val i64}
    {prob : SundanceProb} {probBytes progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {n : NodeRec} {sr : SortRec} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hT : aTid.val = tid) (hN : aNid.val = bvpNid)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (htid : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hkind : sr.kind = .bool)
    (htmap : 4 * tid.toNat ≤ tmapBytes.length) (htmap60 : tmapBytes.length < 2 ^ 60)
    (hm : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
        ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
        BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_bv_pred"
      (Arg.var probPtr, Arg.var progPtr, Arg.var tmapPtr, aTid, aNid, ()) k) m := by
  simp only [wp, vals]; rw [hT, hN]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, progPtr, tmapPtr, tid, bvpNid, ()) m _ X
      ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, n, sr, R,
       hprob, hwf, htyp, hp, h60, htid, hn, hsr, hkind, htmap, htmap60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. `sc_bvp_check_int_proj_wp` (`14`) -/

theorem bvp_none_lt_absurd {progBytes : List UInt8}
    (h : (0xFFFFFFFF#64).toNat < u32At progBytes 3) : False := by
  have hu : u32At progBytes 3 < 2 ^ 32 := by
    rw [u32At_eq_rd32Bs]; exact UInt32.toNat_lt _
  rw [show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl] at h; omega

private theorem bv64_pos_of_ne_zero1b {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

theorem bv64_nodeField_off {probBytes : List UInt8} {prob : SundanceProb}
    (pv : ProbWireView probBytes prob) {nodeOff idBv offBv : BitVec 64} {id off : Nat}
    (hNO : nodeOff.toNat = prob.hdr.layout.nodeOff) (hId : idBv.toNat = id)
    (hOff : offBv.toNat = off) (hlt : id < prob.nodes.size) (hoff : off ≤ 12) :
    (nodeOff + idBv * (16 : BitVec 64) + offBv).toNat =
      prob.hdr.layout.nodeOff + 16 * id + off := by
  have hid32 : id < 2 ^ 32 := Nat.lt_trans hlt pv.nNodes_lt
  have hrec := bv64_add_mul_lt (c := 16) (by have := pv.len_lt; have := pv.node_bound; omega)
    hid32 (by omega) (by have := pv.node_bound; omega) pv.len_lt nodeOff idBv (16 : BitVec 64)
    hNO hId rfl
  exact bv64_add_imm_lt (by have := pv.node_bound; omega) pv.len_lt _ offBv hrec hOff

theorem bv64_sortField_off {probBytes : List UInt8} {prob : SundanceProb}
    (pv : ProbWireView probBytes prob) {sortOff sidBv offBv : BitVec 64} {sid off : Nat}
    (hSO : sortOff.toNat = prob.hdr.layout.sortOff) (hSid : sidBv.toNat = sid)
    (hOff : offBv.toNat = off) (hlt : sid < prob.sorts.size) (hoff : off ≤ 12) :
    (sortOff + sidBv * (16 : BitVec 64) + offBv).toNat =
      prob.hdr.layout.sortOff + 16 * sid + off := by
  have hsid32 : sid < 2 ^ 32 := by
    rw [← pv.nSorts_eq] at hlt; exact Nat.lt_trans hlt (UInt32.toNat_lt _)
  have hrec := bv64_add_mul_lt (c := 16) (by have := pv.len_lt; have := pv.sort_bound; omega)
    hsid32 (by omega) (by have := pv.sort_bound; omega) pv.len_lt sortOff sidBv (16 : BitVec 64)
    hSO hSid rfl
  exact bv64_add_imm_lt (by have := pv.sort_bound; omega) pv.len_lt _ offBv hrec hOff

theorem bv64_tmap_off4 {idBv : BitVec 64} {id upto len : Nat}
    (hId : idBv.toNat = id) (hlt : id < upto) (htmap : 4 * upto ≤ len) (h60 : len < 2 ^ 60) :
    (idBv * (4 : BitVec 64)).toNat = 4 * id := by
  rw [BitVec.toNat_mul, hId, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_pool_off {probBytes : List UInt8} {prob : SundanceProb}
    (pv : ProbWireView probBytes prob) {poolOff idxBv : BitVec 64} {idx : Nat}
    (hPO : poolOff.toNat = prob.hdr.layout.poolOff) (hIdx : idxBv.toNat = idx)
    (hlt : idx < prob.pool.size) :
    (poolOff + idxBv * (4 : BitVec 64)).toNat = prob.hdr.layout.poolOff + 4 * idx := by
  have hidx32 : idx < 2 ^ 32 := by
    rw [← pv.nPool_eq] at hlt; exact Nat.lt_trans hlt (UInt32.toNat_lt _)
  exact bv64_add_mul_lt (by have := pv.len_lt; have := pv.pool_bound; omega) hidx32 (by omega)
    (by have := pv.pool_bound; omega) pv.len_lt poolOff idxBv (4 : BitVec 64) hPO hIdx rfl

theorem int_proj_u16_eq {opBv : BitVec 64} {op : UInt16} {want : NodeOp}
    (hopE : opBv.toNat = op.toNat) (heq : opBv = BitVec.ofNat 64 want.toUInt16.toNat) :
    op = want.toUInt16 := by
  apply u16_eq_of_toNat
  have h := congrArg BitVec.toNat heq
  rw [hopE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := UInt16.toNat_lt want.toUInt16; omega)]
    at h
  exact h

theorem bvp_w2_op_eq {probBytes : List UInt8} {off : Nat} {w2 : BitVec 64} {op : UInt16}
    (hw2 : w2.toNat = (rd32Bs probBytes off).toNat)
    (hop : op = (rd32Bs probBytes off).toUInt16) :
    (w2 &&& (65535 : BitVec 64)).toNat = op.toNat := by
  have h1 : w2 = rd32Bv64 probBytes off := BitVec.eq_of_toNat_eq (by rw [hw2, rd32Bv64_toNat])
  rw [h1]; have h := rd32Bv64_and_65535_toNat probBytes off; rw [← hop] at h; exact h

theorem bvp_w2_ar_eq {probBytes : List UInt8} {off : Nat} {w2 : BitVec 64} {ar : ArityCode}
    (hw2 : w2.toNat = (rd32Bs probBytes off).toNat)
    (har : ar.toUInt16 = (rd32Bs probBytes off >>> 16).toUInt16) :
    (w2 >>> ((16 : BitVec 64).toNat % 64)).toNat = ar.toUInt16.toNat := by
  have h1 : w2 = rd32Bv64 probBytes off := BitVec.eq_of_toNat_eq (by rw [hw2, rd32Bv64_toNat])
  rw [h1, show (16 : BitVec 64).toNat % 64 = 16 from rfl]
  have h := rd32Bv64_shr16_toNat probBytes off; rw [← har] at h; exact h

theorem bvp_ar_eq {arBv : BitVec 64} {ar want : ArityCode}
    (harE : arBv.toNat = ar.toUInt16.toNat)
    (heq : arBv = BitVec.ofNat 64 want.toUInt16.toNat) : ar = want := by
  have h1 := congrArg BitVec.toNat heq; rw [harE] at h1
  cases ar <;> cases want <;> simp [ArityCode.toUInt16] at h1 <;> rfl

theorem bvp_tmap_ne_none {tmapBytes : List UInt8} {off : Nat} {b : BitVec 64}
    (hb : b.toNat = (rd32Bs tmapBytes off).toNat) (hne : b ≠ 0xFFFFFFFF#64) :
    rd32Bs tmapBytes off ≠ 0xFFFFFFFF := fun h =>
  hne (BitVec.eq_of_toNat_eq (by rw [hb, h]; rfl))

theorem bv64_shl1_or_bit {d isSgn : BitVec 64} {dn bit : Nat}
    (hd : d.toNat = dn) (hb : isSgn.toNat = bit) (hbit : bit < 2) (hdLt : dn < 2 ^ 62) :
    ((d <<< ((1 : BitVec 64).toNat % 64)) ||| isSgn).toNat = 2 * dn + bit := by
  have hsh : (d <<< ((1 : BitVec 64).toNat % 64)).toNat = 2 * dn := by
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat % 64 = 1 from rfl,
      hd, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hand : (d <<< ((1 : BitVec 64).toNat % 64) &&& isSgn) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
      show (1 : BitVec 64).toNat % 64 = 1 from rfl]
    cases i with
    | zero => simp
    | succ j =>
      have hbit0 : isSgn.getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by omega)
            (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j + 1)))
      simp [hbit0]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, hb,
    Nat.mod_eq_of_lt (by omega)]

private theorem int_proj_bv2int_safe_range {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {tid w needSafe : Nat} {n c0 : NodeRec} {sk0 : SortRec}
    (htid : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .inline1)
    (hop : n.op = NodeOp.ubvToInt.toUInt16 ∨ n.op = NodeOp.sbvToInt.toUInt16)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsafe : needSafe = 1 →
      (n.op = NodeOp.sbvToInt.toUInt16 → sk0.a.toNat ≤ w) ∧
      (n.op ≠ NodeOp.sbvToInt.toUInt16 → sk0.a.toNat + 1 ≤ w))
    (M : Model (probToSig prob)) (ρ : VarEnv M) (hns : needSafe = 1) :
    -(2 ^ (w - 1) : Int) ≤ evalIntNodeArt prob M ρ tid ∧
    evalIntNodeArt prob M ρ tid < 2 ^ (w - 1) := by
  obtain ⟨_, c0', hc0', sk0', hsk0', _, hxwPos, hev⟩ :=
    evalIntNodeArt_bvToInt hwf htyp M ρ htid hn har hop
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  rw [hev]
  by_cases hs : n.op = NodeOp.sbvToInt.toUInt16
  · simp only [hs, ↓reduceIte]
    have hle := (hsafe hns).1 hs
    have hpow : (2 ^ (sk0.a.toNat - 1) : Int) ≤ 2 ^ (w - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    have hr := bv_toInt_range hxwPos (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat)
    omega
  · simp only [hs, ↓reduceIte]
    have hle := (hsafe hns).2 hs
    have hltv : (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).toNat < 2 ^ (w - 1) :=
      Nat.lt_of_lt_of_le (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).isLt
        (Nat.pow_le_pow_right (by omega) (by omega))
    exact ⟨by have hcast : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
              rw [← hcast]; omega,
           by exact_mod_cast hltv⟩

private theorem int_proj_bv2int_ext_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {tmapBytes : List UInt8} {nodes : BinTree ProgNode}
    {tid upto bvpNid bx xw w ks : Nat} {n c0 : NodeRec} {sk0 : SortRec}
    (htid : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n) (har : n.ar = .inline1)
    (hop : n.op = NodeOp.ubvToInt.toUInt16 ∨ n.op = NodeOp.sbvToInt.toUInt16)
    (hch : n.a0.toNat < upto) (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hxw : xw = sk0.a.toNat)
    (hbx : bx = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hbxNe : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hge : sk0.a.toNat ≤ w)
    (hks : ks = 2 * (w - sk0.a.toNat) + if n.op = NodeOp.sbvToInt.toUInt16 then 1 else 0)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes upto)
    (hok : ∀ v : BitVec xw, BvpEvalBv nodes assign bx xw v →
      BvpEvalBv nodes assign bvpNid (xw + ks / 2)
        (if ks % 2 = 1 then BitVec.signExtend (xw + ks / 2) v
         else BitVec.zeroExtend (xw + ks / 2) v)) :
    BvpEvalBv nodes assign bvpNid w (BitVec.ofInt w (evalIntNodeArt prob M ρ tid)) := by
  obtain ⟨_, c0', hc0', sk0', hsk0', hk0, _, hev⟩ :=
    evalIntNodeArt_bvToInt hwf htyp M ρ htid hn har hop
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hbv0 := artTmapValid_bv ht hch hbxNe hc0 hsk0 hk0
  rw [← hbx] at hbv0
  subst hxw
  have hextV := hok _ hbv0
  have hsum : sk0.a.toNat + ks / 2 = w := by rw [hks]; split <;> omega
  have hmod : ks % 2 = if n.op = NodeOp.sbvToInt.toUInt16 then 1 else 0 := by
    rw [hks]; split <;> omega
  have hcast : ∀ (d m wt : Nat) (hm : m = if n.op = NodeOp.sbvToInt.toUInt16 then 1 else 0)
      (hs : sk0.a.toNat + d = wt) (v : BitVec sk0.a.toNat),
      BvpEvalBv nodes assign bvpNid (sk0.a.toNat + d)
        (if m = 1 then BitVec.signExtend (sk0.a.toNat + d) v
         else BitVec.zeroExtend (sk0.a.toNat + d) v) →
      BvpEvalBv nodes assign bvpNid wt
        (if n.op = NodeOp.sbvToInt.toUInt16 then BitVec.signExtend wt v
         else BitVec.zeroExtend wt v) := by
    rintro d _ _ rfl rfl v hv
    by_cases hs : n.op = NodeOp.sbvToInt.toUInt16
    · simp only [hs, ↓reduceIte] at hv ⊢; exact hv
    · simp only [hs, ↓reduceIte, show (0 = 1) = False by decide] at hv ⊢; exact hv
  have hfin := hcast _ _ w hmod hsum _ hextV
  rw [hev]
  by_cases hs : n.op = NodeOp.sbvToInt.toUInt16
  · simp only [hs, ↓reduceIte, bv_ofInt_sbvToInt] at hfin ⊢; exact hfin
  · simp only [hs, ↓reduceIte, bv_ofInt_ubvToInt] at hfin ⊢; exact hfin

private theorem int_proj_intneg_finish {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {nodes : BinTree ProgNode}
    {tid bvpNid cnode w w' needSafe : Nat} {n : NodeRec}
    (htid : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .literal) (hop : n.op = NodeOp.intNeg.toUInt16)
    (hwE : w' = w)
    (hmagSafe : needSafe = 1 → decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat < 2 ^ (w - 1))
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (hbv : BvpEvalBv nodes assign cnode w'
      (BitVec.ofNat w' (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat)))
    (hneg : ∀ v : BitVec w', BvpEvalBv nodes assign cnode w' v →
      BvpEvalBv nodes assign bvpNid w' (-v)) :
    BvpEvalBv nodes assign bvpNid w (BitVec.ofInt w (evalIntNodeArt prob M ρ tid)) ∧
    (needSafe = 1 →
      -(2 ^ (w - 1) : Int) ≤ evalIntNodeArt prob M ρ tid ∧
      evalIntNodeArt prob M ρ tid < 2 ^ (w - 1)) := by
  subst w'
  have hnegV := hneg _ hbv
  have hev := (evalIntNodeArt_intNeg hwf htyp M ρ htid hn har hop).2
  refine ⟨by simpa [hev, bv_ofInt_neg_nat] using hnegV, fun hns => ?_⟩
  have hm0 : (0 : Int) ≤ (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat : Int) :=
    Int.natCast_nonneg _
  have hm : (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat : Int) < 2 ^ (w - 1) := by
    exact_mod_cast hmagSafe hns
  have hcast : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
  have hpos : (0 : Int) < 2 ^ (w - 1) := by
    rw [← hcast]; exact_mod_cast Nat.two_pow_pos (w - 1)
  rw [hev]; omega

private theorem int_proj_bv2int_eq_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {tmapBytes : List UInt8} {nodes : BinTree ProgNode}
    {tid upto bvpNid w : Nat} {n c0 : NodeRec} {sk0 : SortRec}
    (htid : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n) (har : n.ar = .inline1)
    (hop : n.op = NodeOp.ubvToInt.toUInt16 ∨ n.op = NodeOp.sbvToInt.toUInt16)
    (hch : n.a0.toNat < upto) (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hwEq : w = sk0.a.toNat)
    (hbx : bvpNid = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hbxNe : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes upto) :
    BvpEvalBv nodes assign bvpNid w (BitVec.ofInt w (evalIntNodeArt prob M ρ tid)) := by
  obtain ⟨_, c0', hc0', sk0', hsk0', hk0, _, hev⟩ :=
    evalIntNodeArt_bvToInt hwf htyp M ρ htid hn har hop
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hbv0 := artTmapValid_bv ht hch hbxNe hc0 hsk0 hk0
  rw [← hbx] at hbv0; rw [hev]; subst hwEq
  by_cases hs : n.op = NodeOp.sbvToInt.toUInt16
  · simp only [hs, ↓reduceIte, bv_ofInt_sbvToInt, BitVec.signExtend_eq]; exact hbv0
  · simp only [hs, ↓reduceIte, bv_ofInt_ubvToInt, BitVec.zeroExtend, BitVec.setWidth_eq]
    exact hbv0

private theorem int_proj_bv2int_lt_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid upto bvpNid bx w : Nat} {n c0 : NodeRec} {sk0 : SortRec}
    (htid : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n) (har : n.ar = .inline1)
    (hop : n.op = NodeOp.ubvToInt.toUInt16 ∨ n.op = NodeOp.sbvToInt.toUInt16)
    (hch : n.a0.toNat < upto) (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hwLt : w < sk0.a.toNat)
    (hbx : bx = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hbxNe : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hbLt : bvpNid < u32At progBytes 3)
    (hbOp : bvpNodeField progBytes bvpNid 0 = opExtract)
    (hbW : bvpNodeField progBytes bvpNid 1 = w)
    (hbA : bvpNodeField progBytes bvpNid 2 = 0)
    (hbB : bvpNodeField progBytes bvpNid 3 = bx)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes upto) :
    BvpEvalBv nodes assign bvpNid w (BitVec.ofInt w (evalIntNodeArt prob M ρ tid)) := by
  obtain ⟨_, c0', hc0', sk0', hsk0', hk0, _, hev⟩ :=
    evalIntNodeArt_bvToInt hwf htyp M ρ htid hn har hop
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hbv0 := artTmapValid_bv ht hch hbxNe hc0 hsk0 hk0
  rw [← hbx] at hbv0
  have hex := bvpEvalBv_extract hp hbLt hbOp hbW hbA hbB hbv0
  rw [hev]
  by_cases hs : n.op = NodeOp.sbvToInt.toUInt16
  · simp only [hs, ↓reduceIte]; rw [bv_ofInt_eq_extract_sbv (Nat.le_of_lt hwLt)]; exact hex
  · simp only [hs, ↓reduceIte]; rw [bv_ofInt_eq_extract_ubv (Nat.le_of_lt hwLt)]; exact hex

private theorem int_proj_bvsize_finish {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid cwOff w needSafe : Nat} {n c0 : NodeRec} {sk0 : SortRec}
    (htid : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .inline1) (hop : n.op = NodeOp.bvSize.toUInt16)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hwPos : 0 < w) (hnid : bvpNid < u32At progBytes 3)
    (hbOp : bvpNodeField progBytes bvpNid 0 = opConst)
    (hbW : bvpNodeField progBytes bvpNid 1 = w)
    (hbCw : bvpNodeField progBytes bvpNid 2 = cwOff)
    (hcwOk : ∀ j < (w + 31) / 32,
      let got := u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff + j))
      let exp := (sk0.a.toNat / 2 ^ (32 * j)) % 2 ^ 32
      if j + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0 then
        got % 2 ^ (w % 32) = exp % 2 ^ (w % 32)
      else got = exp)
    (hsafe : needSafe = 1 → 33 ≤ w)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment) :
    BvpEvalBv nodes assign bvpNid w (BitVec.ofInt w (evalIntNodeArt prob M ρ tid)) ∧
    (needSafe = 1 →
      -(2 ^ (w - 1) : Int) ≤ evalIntNodeArt prob M ρ tid ∧
      evalIntNodeArt prob M ρ tid < 2 ^ (w - 1)) := by
  obtain ⟨_, c0', hc0', sk0', hsk0', _, hev⟩ :=
    evalIntNodeArt_bvSize hwf htyp M ρ htid hn har hop
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hbv := bvp_bitVec_of_cwords hp hnid hbOp hbW hbCw hwPos (target := sk0.a.toNat) hcwOk assign
  refine ⟨by simpa [hev, BitVec.ofInt_natCast] using hbv, fun h1 => ?_⟩
  have hw33 := hsafe h1
  have hltPow : sk0.a.toNat < 2 ^ (w - 1) :=
    Nat.lt_of_lt_of_le (UInt32.toNat_lt sk0.a) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [hev]
  exact ⟨by have hcast : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
            rw [← hcast]; omega,
         by exact_mod_cast hltPow⟩

private theorem bv_cwords_mask_step {gotBv expBv : BitVec 64} {got exp w nw j : Nat}
    (hg : gotBv.toNat = got) (he : expBv.toNat = exp)
    (hremLt : w % 32 < 32) (hremPos : 0 < w % 32) (htop : j + 1 = nw ∧ w % 32 ≠ 0)
    {remBv : BitVec 64} (hremBv : remBv.toNat = w % 32) :
    (gotBv &&& ((1 : BitVec 64) <<< (remBv.toNat % 64) - (1 : BitVec 64))).toNat =
      (if j + 1 = nw ∧ w % 32 ≠ 0 then got % 2 ^ (w % 32) else got) ∧
    (expBv &&& ((1 : BitVec 64) <<< (remBv.toNat % 64) - (1 : BitVec 64))).toNat =
      (if j + 1 = nw ∧ w % 32 ≠ 0 then exp % 2 ^ (w % 32) else exp) := by
  have hm1 := bv64_mask_mod gotBv remBv (by rw [hremBv]; omega) (by rw [hremBv]; omega)
  have hm2 := bv64_mask_mod expBv remBv (by rw [hremBv]; omega) (by rw [hremBv]; omega)
  exact ⟨by rw [ite_eq_left_iff.mpr (fun h => absurd htop h), hm1, hg, hremBv],
         by rw [ite_eq_left_iff.mpr (fun h => absurd htop h), hm2, he, hremBv]⟩

private theorem bv_u32_limb_eq (x : UInt32) (j : Nat) :
    (x.toNat / 2 ^ (32 * j)) % 2 ^ 32 = if j = 0 then x.toNat else 0 := by
  cases j with
  | zero => simp [Nat.mod_eq_of_lt (UInt32.toNat_lt x)]
  | succ m =>
    have hlt32 : x.toNat < 2 ^ (32 * (m + 1)) :=
      Nat.lt_of_lt_of_le (UInt32.toNat_lt x) (Nat.pow_le_pow_right (by omega) (by omega))
    simp [Nat.div_eq_of_lt hlt32]

private theorem bv_cwords_step_eq {P : Prop} [Decidable P] {got2 exp2 : BitVec 64} {g e m : Nat}
    (hg : got2.toNat = if P then g % m else g) (he : exp2.toNat = if P then e % m else e)
    (heq : got2 = exp2) : if P then g % m = e % m else g = e := by
  have h := congrArg BitVec.toNat heq; rw [hg, he] at h
  by_cases hp : P
  · rw [ite_eq_left_iff.mpr (fun h => absurd hp h),
        ite_eq_left_iff.mpr (fun h => absurd hp h)] at h
    rw [ite_eq_left_iff.mpr (fun h => absurd hp h)]; exact h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hp),
        ite_eq_right_iff.mpr (fun h => absurd h hp)] at h
    rw [ite_eq_right_iff.mpr (fun h => absurd h hp)]; exact h

private theorem bv_cwords_off_eq {nvBv cwOff jBv : BitVec 64} {nv : Nat}
    (hnv : nvBv.toNat = nv) (hbound : 32 + nv * 8 + (cwOff.toNat + jBv.toNat) * 4 < 2 ^ 60) :
    (((32 : BitVec 64) + nvBv * (8 : BitVec 64)) + (cwOff + jBv) * (4 : BitVec 64)).toNat =
      4 * (cwordsOff nv + (cwOff.toNat + jBv.toNat)) := by
  unfold cwordsOff
  have h1 : (nvBv * (8 : BitVec 64)).toNat = nv * 8 := by
    rw [BitVec.toNat_mul, hnv, show (8 : BitVec 64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hbase : ((32 : BitVec 64) + nvBv * (8 : BitVec 64)).toNat = 32 + nv * 8 := by
    rw [BitVec.toNat_add, show (32 : BitVec 64).toNat = 32 from rfl, h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hcj : (cwOff + jBv).toNat = cwOff.toNat + jBv.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have h4 : ((cwOff + jBv) * (4 : BitVec 64)).toNat = (cwOff.toNat + jBv.toNat) * 4 := by
    rw [BitVec.toNat_mul, hcj, show (4 : BitVec 64).toNat = 4 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hbase, h4, Nat.mod_eq_of_lt (by omega)]; omega

theorem sc_bvp_check_int_proj_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hLimbs : Γ.Has "sc_bvp_check_limbs_const" scBvpCheckLimbsConstSpec)
    (hNeg : Γ.Has "sc_bvp_check_neg" scBvpCheckNegSpec)
    (hExt : Γ.Has "sc_bvp_check_ext" scBvpCheckExtSpec) :
    ∀ xs m Q X, scBvpCheckIntProjSpec xs m Q X → Func.wp Γ sc_bvp_check_int_proj_body xs m Q X := by
  rintro ⟨probPtr, progPtr, tmapPtr, intTid, bvpNid, wAndSafe, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, upto, R,
     hprob, hwf, htyp, hp, h60, hw32, hlt, hupto, htmap, htmap60, hm, hQ_raw⟩
  have hQ := HideQ1b.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_int_proj_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  have hmProb : (bytes probPtr probBytes ⋆ (bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (bytes probPtr probBytes ⋆
      bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have hmTmap : (bytes tmapPtr tmapBytes ⋆ (bytes probPtr probBytes ⋆
      bytes progPtr progBytes ⋆ R)) mem := by framecalc using hm
  have hmPP : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆
      (bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  let w := wAndSafe.toNat / 2
  let needSafe := wAndSafe.toNat % 2
  have hwBv : (wAndSafe >>> ((1 : BitVec 64).toNat % 64)).toNat = w := by
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 64).toNat % 64 = 1 from rfl,
      Nat.shiftRight_eq_div_pow]
  have hnsBv : (wAndSafe &&& (1 : BitVec 64)).toNat = needSafe := by
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have htidSz : intTid.toNat < prob.nodes.size := by omega
  have htid32 : intTid.toNat < 2 ^ 32 := Nat.lt_trans htidSz pv.nNodes_lt
  obtain ⟨n, hn, ha0E, ha1E, hopE, harE, _⟩ := pv.node_get intTid.toNat htidSz
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 intTid.toNat htidSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  refine wp_let_shr_vi (wp_let_and_vi ?_); dsimp only
  refine wp_let_cmp_eq_imm_ret0 hret0 fun hwNe => ?_
  have hwPos : 0 < w := by have := bv64_pos_of_ne_zero1b hwNe; rwa [hwBv] at this
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.sortOff) rfl
    (by have := pv.sort_bound; omega) fun sortOff hSortOff => ?_
  dsimp only
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.nodeOff) rfl
    (by have := pv.node_bound; omega) fun nodeOff hNodeOff => ?_
  dsimp only
  have hrecOff : (nodeOff + intTid * (16 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * intTid.toNat :=
    bv64_add_mul_lt (by have := pv.len_lt; have := pv.node_bound; omega) htid32 (by omega)
      (by have := pv.node_bound; omega) pv.len_lt _ _ _ hNodeOff rfl rfl
  refine wp_let_mul_vi (wp_let_add_vv ?_); dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hrecOff
    (by have := pv.node_bound; omega) fun a0 ha0Eq => ?_
  rw [← ha0E] at ha0Eq; dsimp only
  refine wp_let_add_vi ?_; dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_nodeField_off pv hNodeOff rfl (show (4 : BitVec 64).toNat = 4 from rfl) htidSz (by omega))
    (by have := pv.node_bound; omega) fun a1 ha1Eq => ?_
  rw [← ha1E] at ha1Eq; dsimp only
  refine wp_let_add_vi ?_; dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_nodeField_off pv hNodeOff rfl (show (8 : BitVec 64).toNat = 8 from rfl) htidSz (by omega))
    (by have := pv.node_bound; omega) fun w2 hw2Eq => ?_
  dsimp only
  refine wp_let_and_vi (wp_let_shr_vi ?_); dsimp only
  have hopEq := bvp_w2_op_eq hw2Eq hopE
  have harEq := bvp_w2_ar_eq hw2Eq harE
  have hArLit := bvp_ar_eq (want := .literal) harEq
  have hArIn1 := bvp_ar_eq (want := .inline1) harEq
  -- Outer group = fall-through (`ar == INLINE1` branches: BV_SIZE, UBV_TO_INT, SBV_TO_INT)
  refine wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => ?_) (fun JafterLit hJafterLit => ?_)
  · -- Fall-through: `if (ar == SC_AR_INLINE1 && op == SC_OP_BV_SIZE) { ... } rest`
    refine wp_join_grp_mem (ts := []) (fun () => True)
      (fun ⟨⟩ _ => ?_) (fun JafterSz hJafterSz => ?_)
    · -- Branch 3: `if (ar == SC_AR_INLINE1 && (op == UBV_TO_INT || op == SBV_TO_INT))`
      refine wp_let_cmp_eq_imm_split (fun harIn1C => ?_)
        (fun _ => by simp only [wp]; exact hret0)
      have harIn1 := hArIn1 harIn1C
      have hch := prob_child_lt_inline1 hwf htidSz hn harIn1
      have ha0Sz : n.a0.toNat < prob.nodes.size := by omega
      obtain ⟨c0, hc0, _, _, _, _, hxsidE⟩ := pv.node_get n.a0.toNat ha0Sz
      have hxsidLt : c0.sortId.toNat < prob.sorts.size := (hwf.1.2 _ ha0Sz c0 hc0).2.1
      obtain ⟨sk0, hsk0, _, hxwE⟩ := pv.sort_get c0.sortId.toNat hxsidLt
      have hc012 := bv64_nodeField_off pv hNodeOff ha0Eq
        (show (12 : BitVec 64).toNat = 12 from rfl) ha0Sz (by omega)
      refine wp_join_grp_mem (ts := [])
        (fun () => n.op = NodeOp.ubvToInt.toUInt16 ∨ n.op = NodeOp.sbvToInt.toUInt16)
        (fun ⟨⟩ hopBvI => ?_) (fun Jb hJb => ?_)
      · have hsrInt : sr.kind = .int := by
          rw [harIn1] at hbody; obtain ⟨_, _, _, _, hm⟩ := hbody
          rcases hopBvI with h | h <;> rw [h, NodeOp.ofUInt16?_toUInt16] at hm <;> exact hm.2
        have ha0Off4 := bv64_tmap_off4 ha0Eq (by omega) htmap htmap60
        refine wp_let_mul_vi ?_; dsimp only
        refine wp_rd32_var hRd32 rfl hmTmap htmap60 ha0Off4 (by omega) fun bx hbxEq => ?_
        dsimp only
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hbxNeBv => ?_
        have hbxNe : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF := by
          intro h; apply hbxNeBv; apply BitVec.eq_of_toNat_eq; rw [hbxEq, h]; rfl
        refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi ?_)); dsimp only
        refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hc012
          (by have := pv.node_bound; omega) fun xsid hxsidEq => ?_
        rw [← hxsidE] at hxsidEq; dsimp only
        have hxs8 := bv64_sortField_off pv hSortOff hxsidEq
          (show (8 : BitVec 64).toNat = 8 from rfl) hxsidLt (by omega)
        refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi ?_)); dsimp only
        refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hxs8
          (by have := pv.sort_bound; omega) fun xw hxwEq => ?_
        rw [← hxwE] at hxwEq; dsimp only
        refine wp_join_grp_mem (ts := [i64])
          (fun (isSgn, ()) => isSgn.toNat = if n.op = NodeOp.sbvToInt.toUInt16 then 1 else 0)
          (fun ⟨isSgn, ⟨⟩⟩ hisSgn => ?_) (fun Jsgn hJsgn => ?_)
        · refine wp_join_grp_mem (ts := [])
            (fun () => needSafe = 1 →
              (n.op = NodeOp.sbvToInt.toUInt16 → sk0.a.toNat ≤ w) ∧
              (n.op ≠ NodeOp.sbvToInt.toUInt16 → sk0.a.toNat + 1 ≤ w))
            (fun ⟨⟩ hsafe => ?_) (fun Jsf hJsf => ?_)
          · have hsafeRange := int_proj_bv2int_safe_range hwf htyp htidSz hn harIn1 hopBvI hc0
              hsk0 hsafe
            refine wp_let_cmp_eq_split (fun hwEqXw => ?_) (fun _ => ?_)
            · have hwEqN : wAndSafe.toNat / 2 = sk0.a.toNat := by
                have := congrArg BitVec.toNat hwEqXw; rw [hwBv, hxwEq] at this; exact this
              refine wp_let_ret_bool_eq (fun hnidBx => ?_) (fun _ => hret0)
              refine hQ.val 1#64 (Or.inr rfl) fun _ =>
                ⟨hwPos, ⟨n, hn, sr, hsr, hsrInt⟩, fun M ρ assign ht =>
                  ⟨int_proj_bv2int_eq_match hwf htyp htidSz hn harIn1 hopBvI (by omega) hc0 hsk0
                    hwEqN (by rw [hnidBx, hbxEq]) hbxNe ht, hsafeRange M ρ⟩⟩
            · refine wp_let_cmp_ult_split (fun hwLtXw => ?_) (fun hwGeXw => ?_)
              · rw [hwBv, hxwEq] at hwLtXw
                refine wp_let_zext32_imm ?_; dsimp only
                refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                  fun rc hrc hok => ?_
                simp only [wp]
                refine hQ.val rc hrc fun h1 =>
                  ⟨hwPos, ⟨n, hn, sr, hsr, hsrInt⟩, fun M ρ assign ht => ?_⟩
                obtain ⟨hbLt, hbOp, hbW, hbA, hbB⟩ := hok h1
                dsimp only [Arg.val] at hbLt hbOp hbW hbA hbB; rw [hwBv] at hbW
                rw [show (0 : BitVec 64).toNat = 0 from rfl] at hbA
                exact ⟨int_proj_bv2int_lt_match hwf htyp hp htidSz hn harIn1 hopBvI (by omega) hc0
                  hsk0 hwLtXw hbxEq hbxNe hbLt hbOp hbW hbA hbB ht, hsafeRange M ρ⟩
              · rw [hwBv, hxwEq] at hwGeXw
                let wBv := wAndSafe >>> ((1 : BitVec 64).toNat % 64)
                have hdiff : (wBv - xw).toNat = w - sk0.a.toNat := by
                  rw [BitVec.toNat_sub_of_le
                    (BitVec.le_def.mpr (by rw [hwBv, hxwEq]; exact hwGeXw)), hwBv, hxwEq]
                have hks := bv64_shl1_or_bit hdiff hisSgn (by split <;> omega) (by omega)
                refine wp_let_sub_vv (wp_let_shl_vi (wp_let_or_vv ?_)); dsimp only
                refine wp_bvp_check_ext hExt rfl rfl rfl rfl hp h60
                  (by dsimp only [Arg.val]; rw [hxwEq, hks]; split <;> omega) hmProg
                  fun rc hrc hok => ?_
                simp only [wp]
                refine hQ.val rc hrc fun h1 =>
                  ⟨hwPos, ⟨n, hn, sr, hsr, hsrInt⟩, fun M ρ assign ht =>
                    ⟨int_proj_bv2int_ext_match hwf htyp htidSz hn harIn1 hopBvI (by omega) hc0 hsk0
                      hxwEq hbxEq hbxNe hwGeXw hks ht (hok h1 assign), hsafeRange M ρ⟩⟩
          · refine wp_let_cmp_eq_imm_split (fun _ => ?_) (fun hnsNe => by
              simp only [wp]
              exact hJsf () fun h1 =>
                absurd (BitVec.eq_of_toNat_eq (by rw [hnsBv]; exact h1)) hnsNe)
            refine wp_join_grp_mem (ts := [])
              (fun () => isSgn = 0#64 → sk0.a.toNat + 1 ≤ w)
              (fun ⟨⟩ h0Ok => ?_) (fun J2 hJ2 => ?_)
            · refine wp_let_cmp_eq_imm_split (fun his1 => ?_) (fun hisNe1 => ?_)
              · have hS : n.op = NodeOp.sbvToInt.toUInt16 := by
                  cases Classical.em (n.op = NodeOp.sbvToInt.toUInt16) with
                  | inl h => exact h
                  | inr h =>
                    exfalso; have h1 := congrArg BitVec.toNat his1
                    rw [hisSgn, ite_eq_right_iff.mpr (fun hh => absurd hh h)] at h1; cases h1
                refine wp_let_cmp_ult_ret0 hret0 fun hge => ?_
                rw [hwBv, hxwEq] at hge
                simp only [wp]
                exact hJsf () (fun _ => ⟨fun _ => hge, fun hne => absurd hS hne⟩)
              · have h0 : isSgn = 0#64 := by
                  apply BitVec.eq_of_toNat_eq; rw [hisSgn]
                  split
                  · exfalso; apply hisNe1; apply BitVec.eq_of_toNat_eq
                    rw [hisSgn, ite_eq_left_iff.mpr (fun hh => absurd ‹_› hh)]; rfl
                  · rfl
                have hnotS : n.op ≠ NodeOp.sbvToInt.toUInt16 := by
                  intro h; apply hisNe1; apply BitVec.eq_of_toNat_eq
                  rw [hisSgn, ite_eq_left_iff.mpr (fun hh => absurd h hh)]; rfl
                simp only [wp]
                exact hJsf () (fun _ => ⟨fun hs => absurd hs hnotS, fun _ => h0Ok h0⟩)
            · refine wp_let_cmp_eq_imm_split (fun his0 => ?_)
                (fun hisNe => by simp only [wp]; exact hJ2 () (fun h => absurd h hisNe))
              refine wp_let_add_vi (wp_let_cmp_ult_ret0 hret0 fun hge => ?_)
              have hxw1 : (xw + (1 : BitVec 64)).toNat = sk0.a.toNat + 1 := by
                rw [BitVec.toNat_add, hxwEq, show (1 : BitVec 64).toNat = 1 from rfl]
                exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt sk0.a; omega)
              rw [hwBv, hxw1] at hge
              simp only [wp]; exact hJ2 () (fun _ => hge)
        · refine wp_let_cmp_eq_imm_split (fun hS => ?_) (fun hNS => ?_)
          · have hs : n.op = NodeOp.sbvToInt.toUInt16 := int_proj_u16_eq hopEq hS
            simp only [wp]; exact hJsgn (1#64, ()) (by simp [hs])
          · have hns : n.op ≠ NodeOp.sbvToInt.toUInt16 := fun h =>
              hNS (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
            simp only [wp]; exact hJsgn (0#64, ()) (by simp [hns])
      · refine wp_let_cmp_eq_imm_split (fun hU => ?_) (fun _ => ?_)
        · simp only [wp]; exact hJb () (Or.inl (int_proj_u16_eq hopEq hU))
        · refine wp_let_cmp_eq_imm_split (fun hS => ?_)
            (fun _ => by simp only [wp]; exact hret0)
          simp only [wp]; exact hJb () (Or.inr (int_proj_u16_eq hopEq hS))
    · -- Branch 2 check (`ar == SC_AR_INLINE1 && op == SC_OP_BV_SIZE`)
      refine wp_let_cmp_eq_imm_split (fun harIn1C => ?_)
        (fun _ => by simp only [wp]; exact hJafterSz () trivial)
      refine wp_let_cmp_eq_imm_split (fun hopSzC => ?_)
        (fun _ => by simp only [wp]; exact hJafterSz () trivial)
      have harIn1 := hArIn1 harIn1C
      have hopSz : n.op = NodeOp.bvSize.toUInt16 := int_proj_u16_eq hopEq hopSzC
      have hsrInt : sr.kind = .int := by
        rw [harIn1] at hbody; obtain ⟨_, _, _, _, hm⟩ := hbody
        rw [hopSz, NodeOp.ofUInt16?_toUInt16] at hm; exact hm.2
      have hch := prob_child_lt_inline1 hwf htidSz hn harIn1
      have ha0Sz : n.a0.toNat < prob.nodes.size := by omega
      obtain ⟨c0, hc0, _, _, _, _, hxsidE⟩ := pv.node_get n.a0.toNat ha0Sz
      have hxsidLt : c0.sortId.toNat < prob.sorts.size := (hwf.1.2 _ ha0Sz c0 hc0).2.1
      obtain ⟨sk0, hsk0, _, hxwE⟩ := pv.sort_get c0.sortId.toNat hxsidLt
      have hc012 := bv64_nodeField_off pv hNodeOff ha0Eq
        (show (12 : BitVec 64).toNat = 12 from rfl) ha0Sz (by omega)
      refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi ?_)); dsimp only
      refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hc012
        (by have := pv.node_bound; omega) fun xsid hxsidEq => ?_
      rw [← hxsidE] at hxsidEq; dsimp only
      have hxs8 := bv64_sortField_off pv hSortOff hxsidEq
        (show (8 : BitVec 64).toNat = 8 from rfl) hxsidLt (by omega)
      refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi ?_)); dsimp only
      refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hxs8
        (by have := pv.sort_bound; omega) fun xw hxwEq => ?_
      rw [← hxwE] at hxwEq; dsimp only
      refine wp_join_grp_mem (ts := []) (fun () => needSafe = 1 → 33 ≤ w)
        (fun ⟨⟩ hsafe => ?_) (fun Jsz hJsz => ?_)
      · refine wp_let_zext32_imm ?_; dsimp only
        refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun cwOff hcw => ?_
        dsimp only
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hcwNe => ?_
        rcases hcw with rfl | ⟨hnid, hop, hwEq, hcwEq⟩
        · exact absurd rfl hcwNe
        · dsimp only [Arg.val] at hnid hop hwEq hcwEq; rw [hwBv] at hwEq
          obtain ⟨h32, htot, hnv, hnn, hnc⟩ := bvp_valid_bounds hp.valid
          have hfit := bvp_const_cwords_fit hp.valid hnid hop hwEq hcwEq.symm hwPos
          refine wp_rd32_var hRd32 rfl hmProg h60 (show (8 : BitVec 64).toNat = 8 from rfl)
            (by omega) fun nvBv hnvBv => ?_
          have hnvEq : nvBv.toNat = u32At progBytes 2 := by
            rw [hnvBv, ← u32At_eq_rd32Bs progBytes 2]
          dsimp only
          let nw := (w + 31) / 32
          let wBv := wAndSafe >>> ((1 : BitVec 64).toNat % 64)
          have hnwBv : ((wBv + (31 : BitVec 64)) >>> ((5 : BitVec 64).toNat % 64)).toNat = nw := by
            rw [BitVec.toNat_ushiftRight, show (5 : BitVec 64).toNat % 64 = 5 from rfl,
              BitVec.toNat_add, hwBv, show (31 : BitVec 64).toNat = 31 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
          have hremBv : (wBv &&& (31 : BitVec 64)).toNat = w % 32 := by
            rw [BitVec.toNat_and, hwBv, show (31 : BitVec 64).toNat = 31 from rfl]
            exact Nat.and_two_pow_sub_one_eq_mod w 5
          refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi (wp_let_shr_vi (wp_let_and_vi ?_))))
          dsimp only
          refine wp_loop_inv (ts := [i64])
            (fun (jBv, ()) ml => ml = mem ∧ jBv.toNat ≤ nw ∧
              ∀ j < jBv.toNat,
                let got := u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + j))
                let exp := (sk0.a.toNat / 2 ^ (32 * j)) % 2 ^ 32
                if j + 1 = nw ∧ w % 32 ≠ 0 then
                  got % 2 ^ (w % 32) = exp % 2 ^ (w % 32)
                else got = exp)
            (fun (jBv, ()) _ => nw - jBv.toNat)
            (by rintro Ji hJi; simp only [wp]; exact hJi (0#64, ()) mem
                  ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
          rintro Ji ⟨jBv, ⟨⟩⟩ ml ⟨rfl, hjLe, hjOk⟩ ih
          refine wp_let_cmp_ult_split (fun hjLt => ?_) (fun hjGe => ?_)
          · dsimp only at hjLt; rw [hnwBv] at hjLt
            have hoffEq := bv_cwords_off_eq hnvEq (cwOff := cwOff) (jBv := jBv) (by omega)
            refine wp_let_add_vv (wp_let_mul_vi (wp_let_add_vv ?_)); dsimp only
            refine wp_rd32_var hRd32 rfl hmProg h60 hoffEq
              (by unfold cwordsOff; omega) fun gotBv hgotEq => ?_
            rw [← u32At_eq_rd32Bs] at hgotEq; dsimp only
            have hexpW := bv_u32_limb_eq sk0.a jBv.toNat
            refine wp_join_grp_mem (ts := [i64])
              (fun (expBv, ()) => expBv.toNat =
                (sk0.a.toNat / 2 ^ (32 * jBv.toNat)) % 2 ^ 32)
              (fun ⟨expBv, ⟨⟩⟩ hexpN => ?_) (fun Je hJe => ?_)
            · have hj1Bv : (jBv + (1 : BitVec 64)).toNat = jBv.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
                exact Nat.mod_eq_of_lt (by omega)
              refine wp_join_grp_mem (ts := [i64, i64])
                (fun (got2, exp2, ()) =>
                  got2.toNat =
                    (if jBv.toNat + 1 = nw ∧ w % 32 ≠ 0 then
                      u32At progBytes (cwordsOff (u32At progBytes 2) +
                        (cwOff.toNat + jBv.toNat)) % 2 ^ (w % 32)
                     else u32At progBytes (cwordsOff (u32At progBytes 2) +
                       (cwOff.toNat + jBv.toNat))) ∧
                  exp2.toNat =
                    (if jBv.toNat + 1 = nw ∧ w % 32 ≠ 0 then
                      ((sk0.a.toNat / 2 ^ (32 * jBv.toNat)) % 2 ^ 32) % 2 ^ (w % 32)
                     else (sk0.a.toNat / 2 ^ (32 * jBv.toNat)) % 2 ^ 32))
                (fun ⟨got2, exp2, ⟨⟩⟩ ⟨hg2, he2⟩ => ?_) (fun Jm hJm => ?_)
              · refine wp_let_cmp_ne_ret0 hret0 fun hgeEq => ?_
                refine wp_let_add_vi ?_; simp only [wp]
                refine ih (jBv + (1 : BitVec 64), ()) ml (by dsimp only; rw [hj1Bv]; omega)
                  ⟨rfl, by rw [hj1Bv]; omega, fun j hj => ?_⟩
                rw [hj1Bv] at hj
                by_cases hje : j < jBv.toNat
                · exact hjOk j hje
                · have hEq : j = jBv.toNat := by omega
                  subst hEq; exact bv_cwords_step_eq hg2 he2 hgeEq
              · refine wp_let_add_vi (wp_let_cmp_eq_split (fun heqNw => ?_) (fun hneNw => ?_))
                · have heqNwN : jBv.toNat + 1 = nw := by
                    have := congrArg BitVec.toNat heqNw; rw [hj1Bv, hnwBv] at this; exact this
                  refine wp_let_cmp_ne_imm_split (fun hremNeC => ?_) (fun hrem0C => ?_)
                  · have hremNe : w % 32 ≠ 0 := by
                      intro h; apply hremNeC; apply BitVec.eq_of_toNat_eq; rw [hremBv]; exact h
                    have htop : jBv.toNat + 1 = nw ∧ w % 32 ≠ 0 := ⟨heqNwN, hremNe⟩
                    refine wp_let_shl_vi (wp_let_sub_vi (wp_let_and_vi (wp_let_and_vi ?_)))
                    simp only [wp]
                    exact hJm _ (bv_cwords_mask_step hgotEq hexpN (by omega) (by omega) htop hremBv)
                  · have hrem0 : w % 32 = 0 := by
                      have := congrArg BitVec.toNat hrem0C; rw [hremBv] at this; exact this
                    simp only [wp]
                    exact hJm (gotBv, expBv, ())
                      ⟨by simp only [hrem0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                          exact hgotEq,
                       by simp only [hrem0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                          exact hexpN⟩
                · have hneNwN : jBv.toNat + 1 ≠ nw := by
                    intro h; apply hneNw; apply BitVec.eq_of_toNat_eq; rw [hj1Bv, hnwBv]; exact h
                  simp only [wp]
                  exact hJm (gotBv, expBv, ())
                    ⟨by simp only [hneNwN, false_and, ↓reduceIte]; exact hgotEq,
                     by simp only [hneNwN, false_and, ↓reduceIte]; exact hexpN⟩
            · refine wp_let_cmp_eq_imm_split (fun hj0C => ?_) (fun hjNeC => ?_)
              · have hj0 : jBv.toNat = 0 := congrArg BitVec.toNat hj0C
                simp only [wp]
                exact hJe (xw, ()) (by dsimp only; rw [hexpW, hxwEq]; simp [hj0])
              · have hjNe : jBv.toNat ≠ 0 := fun h => hjNeC (BitVec.eq_of_toNat_eq h)
                simp only [wp]
                exact hJe (0#64, ()) (by dsimp only; rw [hexpW]; simp [hjNe])
          · dsimp only at hjGe; rw [hnwBv] at hjGe
            simp only [wp]
            refine hQ.val 1#64 (Or.inr rfl) fun _ =>
              ⟨hwPos, ⟨n, hn, sr, hsr, hsrInt⟩, fun M ρ assign _ =>
                int_proj_bvsize_finish hwf htyp hp htidSz hn harIn1 hopSz hc0 hsk0 hwPos hnid hop
                  hwEq hcwEq.symm (fun j hj => hjOk j (by omega)) hsafe M ρ assign⟩
      · refine wp_let_cmp_eq_imm_split (fun _ => ?_) (fun hnsNe => by
          simp only [wp]
          exact hJsz () fun h1 =>
            absurd (BitVec.eq_of_toNat_eq (by rw [hnsBv]; exact h1)) hnsNe)
        refine wp_let_cmp_ult_imm_ret0 hret0 fun hge => ?_
        rw [hwBv, show (33 : BitVec 64).toNat = 33 from rfl] at hge
        simp only [wp]; exact hJsz () (fun _ => hge)
  · -- Branch 1 check (`ar == SC_AR_LITERAL && (op == SC_OP_INT_POS || op == SC_OP_INT_NEG)`)
    refine wp_let_cmp_eq_imm_split (fun harLitC => ?_)
      (fun _ => by simp only [wp]; exact hJafterLit () trivial)
    refine wp_join_grp_mem (ts := [])
      (fun () => n.ar = .literal ∧
        (n.op = NodeOp.intPos.toUInt16 ∨ n.op = NodeOp.intNeg.toUInt16))
      (fun ⟨⟩ ⟨harLit, hopPN⟩ => ?_) (fun Jl hJl => ?_)
    · rw [harLit] at hbody
      obtain ⟨hlitLe, hlitCases⟩ := hbody
      have hsrInt : sr.kind = .int := by
        rcases hlitCases with ⟨_, hk⟩ | ⟨_, hk, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hk
        · exact hk
        all_goals rcases hopPN with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
      refine wp_join_grp_mem (ts := [])
        (fun () => needSafe = 1 → n.a1.toNat * 64 + 1 ≤ w)
        (fun ⟨⟩ hsafe => ?_) (fun Js hJs => ?_)
      · have hmagSafe : needSafe = 1 →
            decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat < 2 ^ (w - 1) := fun h1 =>
          Nat.lt_of_lt_of_le (decodeLimbsNat_lt_two_pow prob.lits n.a0.toNat n.a1.toNat)
            (Nat.pow_le_pow_right (by omega) (by have := hsafe h1; omega))
        refine wp_let_cmp_eq_imm_split (fun hopPosC => ?_) (fun hopNotPos => ?_)
        · have hopPos : n.op = NodeOp.intPos.toUInt16 := int_proj_u16_eq hopEq hopPosC
          refine wp_bvp_check_limbs_const hLimbs rfl rfl rfl rfl hprob hwf
            (by dsimp only [Arg.val]; rw [ha0Eq, ha1Eq]; exact hlitLe) hp h60 hmPP
            fun rc hrc hok => ?_
          simp only [wp]
          refine hQ.val rc hrc fun h1 => ⟨hwPos, ⟨n, hn, sr, hsr, hsrInt⟩, fun M ρ assign _ => ?_⟩
          obtain ⟨_, _, hbv⟩ := hok h1
          have hev := (evalIntNodeArt_intPos hwf htyp M ρ htidSz hn harLit hopPos).2
          have h0 := hbv assign; dsimp only [Arg.val] at h0; rw [ha0Eq, ha1Eq, hwBv] at h0
          refine ⟨by simpa [hev, BitVec.ofInt_natCast] using h0, fun hns => ?_⟩
          have hm := hmagSafe hns
          rw [hev]
          exact ⟨by have hcast : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
                    rw [← hcast]; omega,
                 by exact_mod_cast hm⟩
        · have hopNeg : n.op = NodeOp.intNeg.toUInt16 := hopPN.resolve_left fun h =>
            hopNotPos (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
          refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun nx _ => ?_
          dsimp only
          refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun cnode _ => ?_
          dsimp only
          refine wp_let_cmp_eq_imm_ret0 hret0 fun _ => ?_
          refine wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hmProg fun rc1 hrc1 hok1 => ?_
          dsimp only
          refine wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne => ?_
          have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hrc1Ne
          refine wp_bvp_check_limbs_const hLimbs rfl rfl rfl rfl hprob hwf
            (by dsimp only [Arg.val]; rw [ha0Eq, ha1Eq]; exact hlitLe) hp h60 hmPP
            fun rc2 hrc2 hok2 => ?_
          simp only [wp]
          refine hQ.val rc2 hrc2 fun h2 => ⟨hwPos, ⟨n, hn, sr, hsr, hsrInt⟩, fun M ρ assign _ => ?_⟩
          obtain ⟨_, _, hbv⟩ := hok2 h2
          exact int_proj_intneg_finish hwf htyp htidSz hn harLit hopNeg hwBv hmagSafe
            (by have h0 := hbv assign; dsimp only [Arg.val] at h0; rw [ha0Eq, ha1Eq] at h0
                exact h0)
            (fun v hv => by
              have h := (hok1 hrc1_1).2 assign v hv; dsimp only [Arg.val] at h; exact h)
      · refine wp_let_cmp_eq_imm_split (fun _ => ?_) (fun hnsNe => by
          simp only [wp]
          exact hJs () fun h1 =>
            absurd (BitVec.eq_of_toNat_eq (by rw [hnsBv]; exact h1)) hnsNe)
        refine wp_let_cmp_uge_imm_ret0 hret0 fun ha1Lt => ?_
        rw [ha1Eq, show (0x400000 : BitVec 64).toNat = 0x400000 from rfl] at ha1Lt
        refine wp_let_mul_vi (wp_let_add_vi ?_); dsimp only
        refine wp_let_cmp_ugt_ret0 hret0 fun hle => ?_
        have hprod : (a1 * (64 : BitVec 64) + (1 : BitVec 64)).toNat = n.a1.toNat * 64 + 1 := by
          have h1 : (a1 * (64 : BitVec 64)).toNat = n.a1.toNat * 64 := by
            rw [BitVec.toNat_mul, ha1Eq, show (64 : BitVec 64).toNat = 64 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          rw [BitVec.toNat_add, h1, show (1 : BitVec 64).toNat = 1 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hprod, hwBv] at hle
        simp only [wp]; exact hJs () (fun _ => hle)
    · refine wp_let_cmp_eq_imm_split (fun hPos => ?_) (fun _ => ?_)
      · simp only [wp]; exact hJl () ⟨hArLit harLitC, Or.inl (int_proj_u16_eq hopEq hPos)⟩
      · refine wp_let_cmp_eq_imm_split (fun hNegC => ?_)
          (fun _ => by simp only [wp]; exact hJafterLit () trivial)
        simp only [wp]; exact hJl () ⟨hArLit harLitC, Or.inr (int_proj_u16_eq hopEq hNegC)⟩

/-! ## 3. `sc_bvp_check_bv_simple_wp` (`15`) -/

private theorem bv_simple_bin_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid b0 b1 bvpOp : Nat} {n : NodeRec} {sr : SortRec} {op : NodeOp}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = op.toUInt16)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hLt : bvpNid < u32At progBytes 3)
    (hOp : bvpNodeField progBytes bvpNid 0 = bvpOp)
    (hW : bvpNodeField progBytes bvpNid 1 = sr.a.toNat)
    (hA : bvpNodeField progBytes bvpNid 2 = b0)
    (hB : bvpNodeField progBytes bvpNid 3 = b1)
    (hPair :
      (op = .bvand ∧ bvpOp = opAnd) ∨ (op = .bvor ∧ bvpOp = opOr) ∨
      (op = .bvxor ∧ bvpOp = opXor) ∨ (op = .bvadd ∧ bvpOp = opAdd) ∨
      (op = .bvmul ∧ bvpOp = opMul) ∨ (op = .bvurem ∧ bvpOp = opUmod) ∨
      (op = .bvshl ∧ bvpOp = opShl) ∨ (op = .bvlshr ∧ bvpOp = opUshr) ∨
      (op = .bvashr ∧ bvpOp = opAshr))
    (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment)
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hmatch⟩ := hbody
  have hsame : c0.sortId = n.sortId ∧ c1.sortId = n.sortId ∧ isIndexedInline2Op op = false := by
    rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
      exact ⟨hmatch.2.2, hmatch.2.1.symm.trans hmatch.2.2, rfl⟩
  obtain ⟨h0Lt, h1Lt, hev⟩ := evalBvNode_bin_same hwf htyp M ρ hlt hn hsr hk har hop hsame.2.2
    ⟨c0, c1, hc0, hc1, hsame.1, hsame.2.1⟩
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 (by rw [hsame.1]; exact hsr) hk
  have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1 (by rw [hsame.2.1]; exact hsr) hk
  rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
  have hbin := bvpEvalBv_bin hp hLt hOp hW hA hB hbv0 hbv1
  refine bvpNodeMatches_bv hn hsr hk ?_
  rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        evalBvNode prob M ρ sr.a.toNat n.a0.toNat &&&
          evalBvNode prob M ρ sr.a.toNat n.a1.toNat := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hbin.1 rfl
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        evalBvNode prob M ρ sr.a.toNat n.a0.toNat |||
          evalBvNode prob M ρ sr.a.toNat n.a1.toNat := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hbin.2.1 rfl
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        evalBvNode prob M ρ sr.a.toNat n.a0.toNat ^^^
          evalBvNode prob M ρ sr.a.toNat n.a1.toNat := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hbin.2.2.1 rfl
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        evalBvNode prob M ρ sr.a.toNat n.a0.toNat + evalBvNode prob M ρ sr.a.toNat n.a1.toNat := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hbin.2.2.2.1 rfl
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        evalBvNode prob M ρ sr.a.toNat n.a0.toNat * evalBvNode prob M ρ sr.a.toNat n.a1.toNat := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hbin.2.2.2.2.1 rfl
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        evalBvNode prob M ρ sr.a.toNat n.a0.toNat % evalBvNode prob M ρ sr.a.toNat n.a1.toNat := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hbin.2.2.2.2.2.2.1 rfl
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        evalBvNode prob M ρ sr.a.toNat n.a0.toNat <<<
          (evalBvNode prob M ρ sr.a.toNat n.a1.toNat).toNat := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hbin.2.2.2.2.2.2.2.1 rfl
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        evalBvNode prob M ρ sr.a.toNat n.a0.toNat >>>
          (evalBvNode prob M ρ sr.a.toNat n.a1.toNat).toNat := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hbin.2.2.2.2.2.2.2.2.1 rfl
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        (evalBvNode prob M ρ sr.a.toNat n.a0.toNat).sshiftRight
          (evalBvNode prob M ρ sr.a.toNat n.a1.toNat).toNat := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hbin.2.2.2.2.2.2.2.2.2 rfl

private theorem bv_simple_negbin_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid inner b0 b1 bvpOp : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv) (har : n.ar = .inline2)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hNLt : bvpNid < u32At progBytes 3)
    (hNOp : bvpNodeField progBytes bvpNid 0 = opNot)
    (hNW : bvpNodeField progBytes bvpNid 1 = sr.a.toNat)
    (hNA : bvpNodeField progBytes bvpNid 2 = inner)
    (hILt : inner < u32At progBytes 3)
    (hIOp : bvpNodeField progBytes inner 0 = bvpOp)
    (hIW : bvpNodeField progBytes inner 1 = sr.a.toNat)
    (hIA : bvpNodeField progBytes inner 2 = b0)
    (hIB : bvpNodeField progBytes inner 3 = b1)
    (hPair :
      (n.op = NodeOp.bvnand.toUInt16 ∧ bvpOp = opAnd) ∨
      (n.op = NodeOp.bvnor.toUInt16 ∧ bvpOp = opOr) ∨
      (n.op = NodeOp.bvxnor.toUInt16 ∧ bvpOp = opXor))
    (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment)
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, _, _, _, _, hmatch⟩ := hbody
  rcases hPair with ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩
  · rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
    obtain ⟨h0Lt, h1Lt, hev⟩ := evalBvNode_bin_same hwf htyp M ρ hlt hn hsr hk har hop rfl
      ⟨c0, c1, hc0, hc1, hmatch.2.2, hmatch.2.1.symm.trans hmatch.2.2⟩
    have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 (by rw [hmatch.2.2]; exact hsr) hk
    have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1
      (by rw [← hmatch.2.1, hmatch.2.2]; exact hsr) hk
    rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
    have hin := (bvpEvalBv_bin hp hILt hIOp hIW hIA hIB hbv0 hbv1).1 rfl
    have hout := (bvpEvalBv_un hp hNLt hNOp hNW hNA rfl hin).1 rfl
    refine bvpNodeMatches_bv hn hsr hk ?_
    have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        ~~~(evalBvNode prob M ρ sr.a.toNat n.a0.toNat &&&
            evalBvNode prob M ρ sr.a.toNat n.a1.toNat) := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hout
  · rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
    obtain ⟨h0Lt, h1Lt, hev⟩ := evalBvNode_bin_same hwf htyp M ρ hlt hn hsr hk har hop rfl
      ⟨c0, c1, hc0, hc1, hmatch.2.2, hmatch.2.1.symm.trans hmatch.2.2⟩
    have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 (by rw [hmatch.2.2]; exact hsr) hk
    have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1
      (by rw [← hmatch.2.1, hmatch.2.2]; exact hsr) hk
    rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
    have hin := (bvpEvalBv_bin hp hILt hIOp hIW hIA hIB hbv0 hbv1).2.1 rfl
    have hout := (bvpEvalBv_un hp hNLt hNOp hNW hNA rfl hin).1 rfl
    refine bvpNodeMatches_bv hn hsr hk ?_
    have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        ~~~(evalBvNode prob M ρ sr.a.toNat n.a0.toNat |||
            evalBvNode prob M ρ sr.a.toNat n.a1.toNat) := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hout
  · rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
    obtain ⟨h0Lt, h1Lt, hev⟩ := evalBvNode_bin_same hwf htyp M ρ hlt hn hsr hk har hop rfl
      ⟨c0, c1, hc0, hc1, hmatch.2.2, hmatch.2.1.symm.trans hmatch.2.2⟩
    have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 (by rw [hmatch.2.2]; exact hsr) hk
    have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1
      (by rw [← hmatch.2.1, hmatch.2.2]; exact hsr) hk
    rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
    have hin := (bvpEvalBv_bin hp hILt hIOp hIW hIA hIB hbv0 hbv1).2.2.1 rfl
    have hout := (bvpEvalBv_un hp hNLt hNOp hNW hNA rfl hin).1 rfl
    refine bvpNodeMatches_bv hn hsr hk ?_
    have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        ~~~(evalBvNode prob M ρ sr.a.toNat n.a0.toNat ^^^
            evalBvNode prob M ρ sr.a.toNat n.a1.toNat) := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    rw [h1]; exact hout

private theorem bv_simple_sub_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid ny b0 b1 w : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.bvsub.toUInt16)
    (hwEq : w = sr.a.toNat) (h0Lt : n.a0.toNat < tid) (h1Lt : n.a1.toNat < tid)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hL : bvpNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes bvpNid 0 = opAdd)
    (hW : bvpNodeField progBytes bvpNid 1 = sr.a.toNat)
    (hA : bvpNodeField progBytes bvpNid 2 = b0)
    (hB : bvpNodeField progBytes bvpNid 3 = ny)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment)
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (hneg : ∀ v : BitVec w, BvpEvalBv nodes assign b1 w v → BvpEvalBv nodes assign ny w (-v)) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, _, _, _, _, hmatch⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
  obtain ⟨_, _, hev⟩ := evalBvNode_bin_same hwf htyp M ρ hlt hn hsr hk har hop rfl
    ⟨c0, c1, hc0, hc1, hmatch.2.2, hmatch.2.1.symm.trans hmatch.2.2⟩
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 (by rw [hmatch.2.2]; exact hsr) hk
  have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1
    (by rw [← hmatch.2.1, hmatch.2.2]; exact hsr) hk
  rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
  subst hwEq
  have hneg1 := hneg _ hbv1
  have hadd := (bvpEvalBv_bin hp hL hO hW hA hB hbv0 hneg1).2.2.2.1 rfl
  refine bvpNodeMatches_bv hn hsr hk ?_
  have h1 : evalBvNode prob M ρ sr.a.toNat tid =
      evalBvNode prob M ρ sr.a.toNat n.a0.toNat +
        -(evalBvNode prob M ρ sr.a.toNat n.a1.toNat) := by
    rw [← BitVec.sub_eq_add_neg]
    conv => lhs; unfold evalBvNode; rw [hev]
    dsimp only [evalBinaryOp]; simp only [↓reduceDIte]; rfl
  rw [h1]; exact hadd

theorem sc_bvp_check_bv_simple_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hML : Γ.Has "sc_bvp_match_l" scBvpMatchLSpec)
    (hUn : Γ.Has "sc_bvp_match_un" scBvpMatchUnSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hLimbs : Γ.Has "sc_bvp_check_limbs_const" scBvpCheckLimbsConstSpec)
    (hNeg : Γ.Has "sc_bvp_check_neg" scBvpCheckNegSpec) :
    ∀ xs m Q X, scBvpCheckBvSimpleSpec xs m Q X →
      Func.wp Γ sc_bvp_check_bv_simple_body xs m Q X := by
  rintro ⟨probPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, progBytes, tmapBytes, vmapBytes, vars, cwords, nodes, prog, nVars, n, sr, R,
     hprob, hwf, htyp, hp, h60, hv, htid, hn, hsr, hkind, htmap, htmap60, hvmap60, hm, hQ_raw⟩
  have hQ := HideQ1b.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_bv_simple_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  have hmProb : (bytes probPtr probBytes ⋆ (bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (bytes probPtr probBytes ⋆
      bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hmTmap : (bytes tmapPtr tmapBytes ⋆ (bytes probPtr probBytes ⋆
      bytes progPtr progBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hmVmap : (bytes vmapPtr vmapBytes ⋆ (bytes probPtr probBytes ⋆
      bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have hmPP : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆
      (bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 tid.toNat htid n hn).2.1
  have htid32 : tid.toNat < 2 ^ 32 := Nat.lt_trans htid pv.nNodes_lt
  obtain ⟨nd', hnd', ha0E, ha1E, hopE, harE, hsidE⟩ := pv.node_get tid.toNat htid
  rw [hn, Option.some.injEq] at hnd'; subst hnd'
  obtain ⟨sr', hsr', _, hraE⟩ := pv.sort_get n.sortId.toNat hsidLt
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  obtain ⟨h32, htot, _, _, _⟩ := bvp_valid_bounds hp.valid
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.sortOff) rfl
    (by have := pv.sort_bound; omega) fun sortOff hSortOff => ?_
  dsimp only
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.nodeOff) rfl
    (by have := pv.node_bound; omega) fun nodeOff hNodeOff => ?_
  dsimp only
  have hrec0 : (nodeOff + tid * (16 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * tid.toNat :=
    bv64_add_mul_lt (by have := pv.len_lt; have := pv.node_bound; omega) htid32 (by omega)
      (by have := pv.node_bound; omega) pv.len_lt _ _ _ hNodeOff rfl rfl
  refine wp_let_mul_vi (wp_let_add_vv ?_); dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hrec0 (by have := pv.node_bound; omega)
    fun a0 ha0Eq => ?_
  rw [← ha0E] at ha0Eq; dsimp only
  refine wp_let_add_vi ?_; dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_nodeField_off pv hNodeOff rfl (show (4 : BitVec 64).toNat = 4 from rfl) htid (by omega))
    (by have := pv.node_bound; omega) fun a1 ha1Eq => ?_
  rw [← ha1E] at ha1Eq; dsimp only
  refine wp_let_add_vi ?_; dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_nodeField_off pv hNodeOff rfl (show (8 : BitVec 64).toNat = 8 from rfl) htid (by omega))
    (by have := pv.node_bound; omega) fun w2 hw2Eq => ?_
  dsimp only
  refine wp_let_add_vi ?_; dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_nodeField_off pv hNodeOff rfl (show (12 : BitVec 64).toNat = 12 from rfl) htid (by omega))
    (by have := pv.node_bound; omega) fun sid hsidEq => ?_
  rw [← hsidE] at hsidEq; dsimp only
  refine wp_let_and_vi (wp_let_shr_vi (wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi ?_))))
  dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_sortField_off pv hSortOff hsidEq (show (8 : BitVec 64).toNat = 8 from rfl)
      hsidLt (by omega))
    (by have := pv.sort_bound; omega) fun w hwEq => ?_
  rw [← hraE] at hwEq; dsimp only
  have hopEq := bvp_w2_op_eq hw2Eq hopE
  have harEq := bvp_w2_ar_eq hw2Eq harE
  have hArLit := bvp_ar_eq (want := .literal) harEq
  have hArIn1 := bvp_ar_eq (want := .inline1) harEq
  have hArIn2 := bvp_ar_eq (want := .inline2) harEq
  -- Check `BV_OP_VAR` slot via `vmap`
  refine wp_let_zext32_imm ?_; dsimp only
  refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun slot hslot => ?_
  dsimp only
  refine wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => ?_) (fun JafterVar hJafterVar => ?_)
  · -- After var check: `if (ar == LITERAL && op == BV_LIT)`
    refine wp_join_grp_mem (ts := []) (fun () => True)
      (fun ⟨⟩ _ => ?_) (fun JafterLit hJafterLit => ?_)
    · -- `if (ar == INLINE1)`
      refine wp_let_cmp_eq_imm_split (fun har1C => ?_) (fun _ => ?_)
      · have har1 := hArIn1 har1C
        have hch := prob_child_lt_inline1 hwf htid hn har1
        have ha0Off4 := bv64_tmap_off4 ha0Eq hch htmap htmap60
        refine wp_let_mul_vi ?_; dsimp only
        refine wp_rd32_var hRd32 rfl hmTmap htmap60 ha0Off4 (by omega) fun b0 hb0Eq => ?_
        dsimp only
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv => ?_
        have hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF := by
          intro h; apply hb0NeBv; apply BitVec.eq_of_toNat_eq; rw [hb0Eq, h]; rfl
        refine wp_let_cmp_eq_imm_split (fun hPur => ?_) (fun _ => ?_)
        · have hopPur : n.op = NodeOp.purify.toUInt16 := int_proj_u16_eq hopEq hPur
          refine wp_let_ret_bool_eq (fun hnidB0 => ?_) (fun _ => hret0)
          refine hQ.val 1#64 (Or.inr rfl) fun _ M ρ ht => ?_
          obtain ⟨_, c0, hc0, hP, _, _⟩ := evalBvNode_inline1 hwf htyp M ρ htid hn hsr hkind har1
          obtain ⟨hcs, heq⟩ := hP hopPur
          have hbv0 := artTmapValid_bv ht hch hb0Ne hc0 (by rw [hcs]; exact hsr) hkind
          rw [← hb0Eq, ← hnidB0] at hbv0
          exact bvpNodeMatches_bv hn hsr hkind (by rw [heq]; exact hbv0)
        · refine wp_let_cmp_eq_imm_split (fun hNot => ?_) (fun _ => ?_)
          · have hopNot : n.op = NodeOp.bvnot.toUInt16 := int_proj_u16_eq hopEq hNot
            refine wp_let_zext32_imm ?_; dsimp only
            refine wp_bvp_match_un hUn rfl rfl rfl rfl hp.valid h60 hmProg fun rc hrc hok => ?_
            simp only [wp]
            refine hQ.val rc hrc fun h1 M ρ ht => ?_
            obtain ⟨hbLt, hbOp, hbW, hbA⟩ := hok h1
            dsimp only [Arg.val] at hbLt hbOp hbW hbA; rw [hwEq] at hbW
            obtain ⟨_, c0, hc0, _, hN, _⟩ := evalBvNode_inline1 hwf htyp M ρ htid hn hsr hkind har1
            obtain ⟨hcs, heq⟩ := hN hopNot
            have hbv0 := artTmapValid_bv ht hch hb0Ne hc0 (by rw [hcs]; exact hsr) hkind
            rw [← hb0Eq] at hbv0
            have hnv := (bvpEvalBv_un hp hbLt hbOp hbW hbA rfl hbv0).1 rfl
            exact bvpNodeMatches_bv hn hsr hkind (by rw [heq]; exact hnv)
          · refine wp_let_cmp_eq_imm_split (fun hNegC => ?_)
              (fun _ => by simp only [wp]; exact hret0)
            have hopNeg : n.op = NodeOp.bvneg.toUInt16 := int_proj_u16_eq hopEq hNegC
            refine wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hmProg fun rc hrc hok => ?_
            simp only [wp]
            refine hQ.val rc hrc fun h1 M ρ ht => ?_
            obtain ⟨_, c0, hc0, _, _, hNg⟩ := evalBvNode_inline1 hwf htyp M ρ htid hn hsr hkind har1
            obtain ⟨hcs, heq⟩ := hNg hopNeg
            have hbv0 := artTmapValid_bv ht hch hb0Ne hc0 (by rw [hcs]; exact hsr) hkind
            rw [← hb0Eq] at hbv0
            have hbv0' : BvpEvalBv nodes (mkArtAssign prob M ρ vmapBytes nVars) b0.toNat w.toNat
                (hwEq.symm ▸ evalBvNode prob M ρ sr.a.toNat n.a0.toNat) := by
              generalize w.toNat = ww at hwEq ⊢; subst hwEq; exact hbv0
            have hnv := (hok h1).2 _ _ hbv0'
            dsimp only [Arg.val] at hnv
            have hnv' : BvpEvalBv nodes (mkArtAssign prob M ρ vmapBytes nVars) bvpNid.toNat
                sr.a.toNat (-(evalBvNode prob M ρ sr.a.toNat n.a0.toNat)) := by
              have hcast : ∀ (a : Nat) (ha : a = sr.a.toNat) (v : BitVec sr.a.toNat),
                  BvpEvalBv nodes (mkArtAssign prob M ρ vmapBytes nVars) bvpNid.toNat a
                    (-(ha.symm ▸ v)) →
                  BvpEvalBv nodes (mkArtAssign prob M ρ vmapBytes nVars) bvpNid.toNat sr.a.toNat
                    (-v) := by rintro _ rfl _ h; exact h
              exact hcast w.toNat hwEq _ hnv
            exact bvpNodeMatches_bv hn hsr hkind (by rw [heq]; exact hnv')
      · -- `if (ar != INLINE2) return 0;`
        refine wp_let_cmp_ne_imm_ret0 hret0 fun har2C => ?_
        have har2 := hArIn2 har2C
        obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf htid hn har2
        have ha0Off4 := bv64_tmap_off4 ha0Eq h0Lt htmap htmap60
        have ha1Off4 := bv64_tmap_off4 ha1Eq h1Lt htmap htmap60
        refine wp_let_mul_vi ?_; dsimp only
        refine wp_rd32_var hRd32 rfl hmTmap htmap60 ha0Off4 (by omega) fun b0 hb0Eq => ?_
        dsimp only
        refine wp_let_mul_vi ?_; dsimp only
        refine wp_rd32_var hRd32 rfl hmTmap htmap60 ha1Off4 (by omega) fun b1 hb1Eq => ?_
        dsimp only
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv => ?_
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hb1NeBv => ?_
        have hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF := by
          intro h; apply hb0NeBv; apply BitVec.eq_of_toNat_eq; rw [hb0Eq, h]; rfl
        have hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF := by
          intro h; apply hb1NeBv; apply BitVec.eq_of_toNat_eq; rw [hb1Eq, h]; rfl
        -- Direct binary ops cascade (`BV_AND` .. `BV_CONCAT`)
        refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
        · refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg fun rc hrc hok => ?_
          simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
          obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
          rw [hwEq] at hW
          exact bv_simple_bin_match hwf htyp hp htid hn hsr hkind har2
            (int_proj_u16_eq (want := .bvand) hopEq hOpC) hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW hA hB
            (Or.inl ⟨rfl, rfl⟩) M ρ _ ht
        · refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
          · refine wp_let_zext32_imm ?_; dsimp only
            refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
              fun rc hrc hok => ?_
            simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
            obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
            rw [hwEq] at hW
            exact bv_simple_bin_match hwf htyp hp htid hn hsr hkind har2
              (int_proj_u16_eq (want := .bvor) hopEq hOpC) hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW hA hB
              (Or.inr (Or.inl ⟨rfl, rfl⟩)) M ρ _ ht
          · refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
            · refine wp_let_zext32_imm ?_; dsimp only
              refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                fun rc hrc hok => ?_
              simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
              obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
              rw [hwEq] at hW
              exact bv_simple_bin_match hwf htyp hp htid hn hsr hkind har2
                (int_proj_u16_eq (want := .bvxor) hopEq hOpC) hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW hA hB
                (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) M ρ _ ht
            · refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
              · refine wp_let_zext32_imm ?_; dsimp only
                refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                  fun rc hrc hok => ?_
                simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
                rw [hwEq] at hW
                exact bv_simple_bin_match hwf htyp hp htid hn hsr hkind har2
                  (int_proj_u16_eq (want := .bvadd) hopEq hOpC) hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW hA
                  hB (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) M ρ _ ht
              · refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
                · refine wp_let_zext32_imm ?_; dsimp only
                  refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                    fun rc hrc hok => ?_
                  simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                  obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
                  rw [hwEq] at hW
                  exact bv_simple_bin_match hwf htyp hp htid hn hsr hkind har2
                    (int_proj_u16_eq (want := .bvmul) hopEq hOpC) hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW
                    hA hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) M ρ _ ht
                · refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
                  · refine wp_let_zext32_imm ?_; dsimp only
                    refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                      fun rc hrc hok => ?_
                    simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                    obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
                    rw [hwEq] at hW
                    exact bv_simple_bin_match hwf htyp hp htid hn hsr hkind har2
                      (int_proj_u16_eq (want := .bvurem) hopEq hOpC) hb0Eq hb1Eq hb0Ne hb1Ne hL hO
                      hW hA hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
                      M ρ _ ht
                  · refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
                    · refine wp_let_zext32_imm ?_; dsimp only
                      refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                        fun rc hrc hok => ?_
                      simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                      obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
                      rw [hwEq] at hW
                      exact bv_simple_bin_match hwf htyp hp htid hn hsr hkind har2
                        (int_proj_u16_eq (want := .bvshl) hopEq hOpC) hb0Eq hb1Eq hb0Ne hb1Ne hL hO
                        hW hA hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                          (Or.inl ⟨rfl, rfl⟩))))))) M ρ _ ht
                    · refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
                      · refine wp_let_zext32_imm ?_; dsimp only
                        refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                          fun rc hrc hok => ?_
                        simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                        obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1
                        dsimp only [Arg.val] at hL hO hW hA hB; rw [hwEq] at hW
                        exact bv_simple_bin_match hwf htyp hp htid hn hsr hkind har2
                          (int_proj_u16_eq (want := .bvlshr) hopEq hOpC) hb0Eq hb1Eq hb0Ne hb1Ne hL
                          hO hW hA hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                            (Or.inl ⟨rfl, rfl⟩)))))))) M ρ _ ht
                      · refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
                        · refine wp_let_zext32_imm ?_; dsimp only
                          refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                            fun rc hrc hok => ?_
                          simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                          obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1
                          dsimp only [Arg.val] at hL hO hW hA hB; rw [hwEq] at hW
                          exact bv_simple_bin_match hwf htyp hp htid hn hsr hkind har2
                            (int_proj_u16_eq (want := .bvashr) hopEq hOpC) hb0Eq hb1Eq hb0Ne hb1Ne
                            hL hO hW hA hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                              (Or.inr ⟨rfl, rfl⟩)))))))) M ρ _ ht
                        · refine wp_let_cmp_eq_imm_split (fun hOpC => ?_) (fun _ => ?_)
                          · -- BV_CONCAT
                            have hopCat := int_proj_u16_eq (want := .bvconcat) hopEq hOpC
                            refine wp_let_zext32_imm ?_; dsimp only
                            refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                              fun rc hrc hok => ?_
                            simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                            obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1
                            dsimp only [Arg.val] at hL hO hW hA hB; rw [hwEq] at hW
                            obtain ⟨_, _, c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hk0, hk1, hsum,
                              heq⟩ := evalBvNode_bvconcat2 hwf htyp M ρ htid hn hsr hkind har2
                              hopCat
                            have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 hsk0 hk0
                            have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1 hsk1 hk1
                            rw [← hb0Eq] at hbv0; rw [← hb1Eq] at hbv1
                            have happ := bvpEvalBv_append hp hL hO hW hA hB hsum hbv0 hbv1
                            exact bvpNodeMatches_bv hn hsr hkind (by rw [heq]; exact happ)
                          · -- NAND || NOR || XNOR, else SUB
                            refine wp_join_grp_mem (ts := [])
                              (fun () => n.op = NodeOp.bvnand.toUInt16 ∨
                                n.op = NodeOp.bvnor.toUInt16 ∨ n.op = NodeOp.bvxnor.toUInt16)
                              (fun ⟨⟩ hopN => ?_) (fun Jneg hJneg => ?_)
                            · refine wp_let_zext32_imm ?_; dsimp only
                              refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
                                fun inner hinner => ?_
                              dsimp only
                              refine wp_join_grp_mem (ts := [i64])
                                (fun (bop, ()) =>
                                  (n.op = NodeOp.bvnand.toUInt16 ∧ bop.toNat = opAnd) ∨
                                  (n.op = NodeOp.bvnor.toUInt16 ∧ bop.toNat = opOr) ∨
                                  (n.op = NodeOp.bvxnor.toUInt16 ∧ bop.toNat = opXor))
                                (fun ⟨bop, ⟨⟩⟩ hbop => ?_) (fun Jbop hJbop => ?_)
                              · refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60
                                  hmProg fun rc hrc hok => ?_
                                simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                                obtain ⟨hIL, hIO, hIW, hIA, hIB⟩ := hok h1
                                dsimp only [Arg.val] at hIL hIO hIW hIA hIB; rw [hwEq] at hIW
                                rcases hinner with rfl | ⟨hNL, hNO, hNW, hNA⟩
                                · exact absurd hIL bvp_none_lt_absurd
                                · dsimp only [Arg.val] at hNL hNO hNW hNA; rw [hwEq] at hNW
                                  exact bv_simple_negbin_match hwf htyp hp htid hn hsr hkind har2
                                    hb0Eq hb1Eq hb0Ne hb1Ne hNL hNO hNW hNA.symm hIL hIO hIW
                                    hIA hIB hbop M ρ _ ht
                              · refine wp_let_cmp_eq_imm_split (fun hNa => ?_) (fun hNotNa => ?_)
                                · refine wp_let_zext32_imm ?_; simp only [wp]
                                  exact hJbop _ (Or.inl ⟨int_proj_u16_eq hopEq hNa, rfl⟩)
                                · refine wp_join_grp_mem (ts := [i64])
                                    (fun (bop, ()) =>
                                      (n.op = NodeOp.bvnor.toUInt16 ∧ bop.toNat = opOr) ∨
                                      (n.op = NodeOp.bvxnor.toUInt16 ∧ bop.toNat = opXor))
                                    (fun ⟨bop, ⟨⟩⟩ h => by
                                      simp only [wp]; exact hJbop (bop, ()) (Or.inr h))
                                    (fun Jnx hJnx => ?_)
                                  refine wp_let_cmp_eq_imm_split (fun hNo => ?_) (fun hNotNo => ?_)
                                  · refine wp_let_zext32_imm ?_; simp only [wp]
                                    exact hJnx _ (Or.inl ⟨int_proj_u16_eq hopEq hNo, rfl⟩)
                                  · refine wp_let_zext32_imm ?_; simp only [wp]
                                    have hXn : n.op = NodeOp.bvxnor.toUInt16 := by
                                      rcases hopN with h | h | h
                                      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
                                          hNotNa
                                      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
                                          hNotNo
                                      · exact h
                                    exact hJnx _ (Or.inr ⟨hXn, rfl⟩)
                            · refine wp_let_cmp_eq_imm_split (fun hNa => ?_) (fun _ => ?_)
                              · simp only [wp]
                                exact hJneg () (Or.inl (int_proj_u16_eq hopEq hNa))
                              · refine wp_let_cmp_eq_imm_split (fun hNo => ?_) (fun _ => ?_)
                                · simp only [wp]
                                  exact hJneg () (Or.inr (Or.inl (int_proj_u16_eq hopEq hNo)))
                                · refine wp_let_cmp_eq_imm_split (fun hXn => ?_) (fun _ => ?_)
                                  · simp only [wp]
                                    exact hJneg () (Or.inr (Or.inr (int_proj_u16_eq hopEq hXn)))
                                  · -- BV_SUB
                                    refine wp_let_cmp_eq_imm_split (fun hSub => ?_)
                                      (fun _ => by simp only [wp]; exact hret0)
                                    have hopSub := int_proj_u16_eq (want := .bvsub) hopEq hSub
                                    refine wp_let_zext32_imm ?_; dsimp only
                                    refine wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hmProg
                                      fun ny hny => ?_
                                    dsimp only
                                    refine wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hmProg
                                      fun rc hrc hok => ?_
                                    simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                                    rcases hny with rfl | ⟨hL, hO, hW, hA, hB⟩
                                    · exact absurd (hok h1).1 bvp_none_lt_absurd
                                    · dsimp only [Arg.val] at hL hO hW hA hB; rw [hwEq] at hW
                                      exact bv_simple_sub_match hwf htyp hp htid hn hsr hkind har2
                                        hopSub hwEq h0Lt h1Lt hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW hA
                                        hB.symm M ρ _ ht ((hok h1).2 _)
    · -- `if (ar == LITERAL && op == BV_LIT)` check
      refine wp_let_cmp_eq_imm_split (fun harLitC => ?_)
        (fun _ => by simp only [wp]; exact hJafterLit () trivial)
      refine wp_let_cmp_eq_imm_split (fun hopLitC => ?_)
        (fun _ => by simp only [wp]; exact hJafterLit () trivial)
      have harLit := hArLit harLitC
      have hopLit := int_proj_u16_eq (want := .bvLit) hopEq hopLitC
      have hlitLe : n.a0.toNat + n.a1.toNat ≤ prob.lits.size := by
        obtain ⟨_, hn', _, _, hbody⟩ := htyp.2 tid.toNat htid
        rw [hn, Option.some.injEq] at hn'; subst hn'; rw [harLit] at hbody; exact hbody.1
      refine wp_bvp_check_limbs_const hLimbs rfl rfl rfl rfl hprob hwf
        (by dsimp only [Arg.val]; rw [ha0Eq, ha1Eq]; exact hlitLe) hp h60 hmPP
        fun rc hrc hok => ?_
      simp only [wp]; refine hQ.val rc hrc fun h1 M ρ _ => ?_
      obtain ⟨_, _, hbv⟩ := hok h1
      have h0 := hbv (mkArtAssign prob M ρ vmapBytes nVars)
      dsimp only [Arg.val] at h0; rw [ha0Eq, ha1Eq] at h0
      have h0' : BvpEvalBv nodes (mkArtAssign prob M ρ vmapBytes nVars) bvpNid.toNat sr.a.toNat
          (BitVec.ofNat sr.a.toNat (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat)) := by
        have hc : ∀ (a : Nat) (ha : a = sr.a.toNat),
            BvpEvalBv nodes (mkArtAssign prob M ρ vmapBytes nVars) bvpNid.toNat a
              (BitVec.ofNat a (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat)) →
            BvpEvalBv nodes (mkArtAssign prob M ρ vmapBytes nVars) bvpNid.toNat sr.a.toNat
              (BitVec.ofNat sr.a.toNat (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat)) := by
          rintro _ rfl h; exact h
        exact hc w.toNat hwEq h0
      have hev := (evalBvNode_bvLit hwf htyp M ρ htid hn hsr hkind harLit hopLit).2
      exact bvpNodeMatches_bv hn hsr hkind (by rw [hev]; exact h0')
  · -- `if (slot < sc_rd32(prog_ptr, 8) && sc_rd32(vmap_ptr, slot * 4) == tid) return 1;`
    refine wp_rd32_var hRd32 (aOff := Arg.imm 8#64) rfl hmProg h60
      (show (8#64).toNat = 8 from rfl) (by omega) fun nvBv hnvBv => ?_
    have hnvEq : nvBv.toNat = u32At progBytes 2 := by rw [hnvBv, ← u32At_eq_rd32Bs progBytes 2]
    dsimp only
    refine wp_let_cmp_ult_split (fun hslotLt => ?_)
      (fun _ => by simp only [wp]; exact hJafterVar () trivial)
    rw [hnvEq] at hslotLt
    have hslotNv : slot.toNat < nVars := by rw [hv.1]; exact hslotLt
    have hslotOff4 := bv64_tmap_off4 (id := slot.toNat) rfl hslotNv hv.2.1 hvmap60
    refine wp_let_mul_vi ?_; dsimp only
    refine wp_rd32_var hRd32 rfl hmVmap hvmap60 hslotOff4 (by have := hv.2.1; omega)
      fun vtid hvtidEq => ?_
    dsimp only
    refine wp_let_cmp_eq_split (fun hvtidTid => ?_)
      (fun _ => by simp only [wp]; exact hJafterVar () trivial)
    simp only [wp]
    refine hQ.val 1#64 (Or.inr rfl) fun _ M ρ _ => ?_
    rcases hslot with rfl | ⟨hbL, hbO, hbW, hbA⟩
    · exfalso
      have : u32At progBytes 2 < 2 ^ 32 := by rw [u32At_eq_rd32Bs]; exact UInt32.toNat_lt _
      rw [show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl] at hslotLt; omega
    · dsimp only [Arg.val] at hbL hbO hbW hbA; rw [hwEq] at hbW
      have hvmapEq : (rd32Bs vmapBytes (4 * slot.toNat)).toNat = tid.toNat := by
        rw [← hvtidEq]; exact congrArg BitVec.toNat hvtidTid
      exact bvpNodeMatches_of_vmap_bv hwf htyp hp hv htid hn hsr hkind hslotNv hvmapEq
        hbL hbO hbW hbA.symm M ρ

end

end LeanQbe.T.Examples.Sundance.Proofs.Check

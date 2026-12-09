/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# FrameCalc WP Proofs: 3-Lit, N-ary, & Top-Level Tseitin (`Cpc.CheckCore.Proofs.Rules.Helpers1b`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) FrameCalc WP soundness for functions 8–10 of
`Cpc.CheckCore.Src.Rules`:
8. `cpc_check_tseitin_3lit_wp` (`cpcCheckTseitin3LitSpec`)
9. `cpc_check_tseitin_nary_wp` (`cpcCheckTseitinNarySpec`)
10. `cpc_check_tseitin_wp` (`cpcCheckTseitinSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure `RawDagCtx` & `BitVec` Helpers -/

private instance : LawfulBEq ArityCode where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq SmtSort where
  eq_of_beq {_ _} h := eq_of_beq h
  rfl {a} := beq_self_eq_true a

private theorem arg_ule32_true {a b : BitVec 32}
    (h : (Arg.var (t := .bool) (BitVec.ule a b, ()).fst).val = true) : a.toNat ≤ b.toNat := by
  dsimp only [Arg.val] at h; simpa [BitVec.ule] using h

private theorem arg_ule32_false {a b : BitVec 32}
    (h : (Arg.var (t := .bool) (BitVec.ule a b, ()).fst).val = false) : b.toNat < a.toNat := by
  dsimp only [Arg.val] at h; simpa [BitVec.ule] using h

private theorem c0_ceq {n : Nat} {a b : BitVec n} {v : Bool}
    (h : (Arg.var (t := .bool) (a == b, ()).fst).val = v) : (a == b) = v := h

private theorem c0_eq {n : Nat} {a b : BitVec n}
    (h : (Arg.var (t := .bool) (a == b, ()).fst).val = true) : a = b := eq_of_beq h

private theorem c0_ne {n : Nat} {a b : BitVec n}
    (h : (Arg.var (t := .bool) (a == b, ()).fst).val = false) : a ≠ b :=
  fun he => by subst he; simp [Arg.val] at h

private theorem c0_bne_eq {n : Nat} {a b : BitVec n}
    (h : (Arg.var (t := .bool) (a != b, ()).fst).val = false) : a = b := bne_eq_false_iff_eq.mp h

private theorem sw64_add_u32_eq {rawA k : BitVec 32} {a : UInt32} (ha : rawA = a.toBitVec) :
    (BitVec.setWidth 64 rawA + BitVec.setWidth 64 k).toNat = a.toNat + k.toNat := by
  have h1 : a.toBitVec.toNat < 4294967296 := a.toBitVec.isLt
  have h2 : k.toNat < 4294967296 := k.isLt
  rw [ha, BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt (show a.toBitVec.toNat + k.toNat < 2 ^ 64 by
      show _ < 18446744073709551616; omega)]; rfl

private theorem sw64_add_imm_eq {rawA : BitVec 32} {a : UInt32} (c : Nat)
    (ha : rawA = a.toBitVec) (hc : c < 4294967296) :
    (BitVec.setWidth 64 rawA + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have h1 : a.toBitVec.toNat < 4294967296 := a.toBitVec.isLt
  rw [ha, BitVec.toNat_add, bv32_setWidth64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show c < 2 ^ 64 by show _ < 18446744073709551616; omega),
    Nat.mod_eq_of_lt (show a.toBitVec.toNat + c < 2 ^ 64 by
      show _ < 18446744073709551616; omega)]; rfl

private theorem sw64_add1_add_u32_eq {rawA k : BitVec 32} {a : UInt32} (ha : rawA = a.toBitVec) :
    ((BitVec.setWidth 64 rawA + 1#64) + BitVec.setWidth 64 k).toNat = a.toNat + 1 + k.toNat := by
  have h1 : a.toNat < 4294967296 := a.toBitVec.isLt
  have h2 : k.toNat < 4294967296 := k.isLt
  rw [BitVec.toNat_add, sw64_add_imm_eq 1 ha (by decide), bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt (show a.toNat + 1 + k.toNat < 2 ^ 64 by
      show _ < 18446744073709551616; omega)]

private theorem pack_u32_pair_props (c0 c1 : BitVec 32) :
    let pq : BitVec 64 := BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))
    BitVec.setWidth 32 pq = c0 ∧
    BitVec.setWidth 32 (pq >>> (32 : Nat)) = c1 ∧
    (c1 ≠ 0xFFFFFFFF#32 → pq ≠ 0xFFFFFFFFFFFFFFFF#64) := by
  dsimp only
  have hlo : BitVec.setWidth 32
      (BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))) = c0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft]
    simp [hi, show i < 64 by omega]
  have hhi : BitVec.setWidth 32
      ((BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))) >>> (32 : Nat)) =
      c1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi64 : 32 + i < 64 := by omega
    have h0 : (BitVec.setWidth 64 c0).getLsbD (32 + i) = false := by
      rw [BitVec.getLsbD_setWidth]; simp [hi64]
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, h0,
      Bool.false_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp [hi, hi64, show ¬ (32 + i < 32) by omega, show i < 64 by omega]
  refine ⟨hlo, hhi, fun hc1 hpq => hc1 ?_⟩
  rw [← hhi, hpq]; rfl

private theorem rawDagCtx_node_lookup {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} (hnid : nid < p.nodes.size + c.nodesX.size) :
    nid < rawNodeBound true in0 cert ∧
    nid < (⟨p, c⟩ : DagView).nNodes ∧
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, _, _, _⟩
  have hnb : nid < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte]
    rw [← hpHdr, ← hcHdr, ← hnP, ← hnC]; exact hnid
  refine ⟨hnb, hnid, ?_⟩
  unfold DagView.nodeRec?
  by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

private theorem raw_op_ar_iff {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) :
    (∀ (opC : UInt16) (arC : ArityCode),
      raw.op_ar = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536) ↔
        (nr.ar = arC ∧ nr.op = opC)) ∧
    (∀ (wantOp : BitVec 32), wantOp.toNat < 2 ^ 16 →
      ((raw.op_ar &&& 0xFFFF#32) = wantOp ↔ nr.op = UInt16.ofNat wantOp.toNat)) ∧
    (((raw.op_ar >>> 16) = 2#32 ↔ nr.ar = .inline2) ∧
     ((raw.op_ar >>> 16) = 3#32 ↔ nr.ar = .pooled)) := by
  have hloNat : raw.op_ar.toNat % 65536 = nr.op.toNat := by
    have h1 := congrArg BitVec.toNat hop
    have hopLt : nr.op.toNat < 65536 := nr.op.toBitVec.isLt
    have h2 : (raw.op_ar &&& 0xFFFF#32).toNat = raw.op_ar.toNat % 65536 := by
      rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [h2] at h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hopLt (by decide))] at h1
    exact h1
  have hhiNat : raw.op_ar.toNat / 65536 = nr.ar.toUInt16.toNat := by
    have h1 := congrArg BitVec.toNat har
    have harLt : nr.ar.toUInt16.toNat < 65536 := nr.ar.toUInt16.toBitVec.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans harLt (by decide))] at h1
    exact h1
  have harInj : ∀ a b : ArityCode, a.toUInt16.toNat = b.toUInt16.toNat → a = b := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro opC arC
    have hopCLt : opC.toNat < 65536 := opC.toBitVec.isLt
    have harCLt : arC.toUInt16.toNat < 65536 := arC.toUInt16.toBitVec.isLt
    constructor
    · intro hEq
      have htn := congrArg BitVec.toNat hEq
      have hb32 : opC.toNat + arC.toUInt16.toNat * 65536 < 2 ^ 32 := by
        show opC.toNat + arC.toUInt16.toNat * 65536 < 4294967296; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32] at htn
      exact ⟨harInj _ _ (by omega), UInt16.toNat_inj.mp (by omega)⟩
    · rintro ⟨hA, hO⟩
      have h1 : raw.op_ar.toNat % 65536 = opC.toNat := by rw [hloNat, hO]
      have h2 : raw.op_ar.toNat / 65536 = arC.toUInt16.toNat := by rw [hhiNat, hA]
      have hb32 : opC.toNat + arC.toUInt16.toNat * 65536 < 2 ^ 32 := by
        show opC.toNat + arC.toUInt16.toNat * 65536 < 4294967296; omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32]; omega
  · intro wantOp hwLt
    have hopLt : nr.op.toNat < 65536 := nr.op.toBitVec.isLt
    constructor
    · intro hEq
      rw [hop] at hEq
      have htn := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hopLt (by decide))] at htn
      exact UInt16.toNat_inj.mp (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hwLt, htn])
    · intro hEq
      rw [hop]; apply BitVec.eq_of_toNat_eq
      have htn := congrArg UInt16.toNat hEq
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hwLt] at htn
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hopLt (by decide)), htn]
  · rw [har]
    refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    have htn := congrArg BitVec.toNat h
    have harLt : nr.ar.toUInt16.toNat < 65536 := nr.ar.toUInt16.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans harLt (by decide))] at htn
    exact harInj _ .inline2 htn
  · rw [har]
    refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    have htn := congrArg BitVec.toNat h
    have harLt : nr.ar.toUInt16.toNat < 65536 := nr.ar.toUInt16.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans harLt (by decide))] at htn
    exact harInj _ .pooled htn

private theorem poolForNode_u32_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid idx : Nat} (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size) :
    let isC := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    let pbase := rawLocalPoolBase isC in0Ptr certPtr in0 cert
    let base := if isC then certPtr else in0Ptr
    let bs := if isC then cert else in0
    let poolOff := if isC then c.header.layout.poolXOff else p.header.layout.poolOff
    pbase = base + BitVec.ofNat 64 (4 * (poolOff / 4)) ∧
    base.toNat + bs.length < 2 ^ 64 ∧
    4 * (poolOff / 4 + idx) + 4 ≤ bs.length ∧
    BitVec.ofNat 32 (u32AtBytes bs (poolOff / 4 + idx)) =
      (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [← hpHdr, hnP]
  by_cases hlt : nid < p.nodes.size
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = false :=
      decide_eq_false (by omega)
    have hidxP : idx < p.pool.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases prob_pool_eq_u32AtBytes hsp hidxP with ⟨hmod4, hbnd, helem⟩
    dsimp only; rw [hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, rawLocalPoolBase, ← hpHdr]
    refine ⟨by congr 1; congr 1; omega, hdag.2.1, by omega, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = p.pool[idx]'hidxP := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true :=
      decide_eq_true (by omega)
    have hidxC : idx < c.poolX.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases cert_poolX_eq_u32AtBytes hdc hidxC with ⟨hmod4, hbnd, helem⟩
    dsimp only; rw [hdec]
    simp only [↓reduceIte, rawLocalPoolBase, ← hcHdr]
    refine ⟨by congr 1; congr 1; omega, hcertB.2.1, by omega, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = c.poolX[idx]'hidxC := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']

/-! ## 2. `O(1)` C0 Load, Ternary, & Call Steppers -/

private theorem wp_ld_nr_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr)
    (hk : wp Γ Q X (k nr.a0) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a0 hk

private theorem wp_ld_nr_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr + 4#64)
    (hk : wp Γ Q X (k nr.a1) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 4 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a1 hk

private theorem wp_ld_nr_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr + 8#64)
    (hk : wp Γ Q X (k nr.op_ar) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 8 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_op_ar hk

private theorem wp_ret_ternary {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hentry : ∀ JT : Cont [i64], (∀ r : BitVec 64, Q (r, ()) m → JT (r, ()) m) →
      wp Γ Q X (entry (JT, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
        entry) m :=
  wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
    (fun r m' => m' = m ∧ Q (r, ()) m)
    (fun _ r m' ⟨hm', hq⟩ => by subst m'; c0_hfast_nogrp_nobound; exact hq)
    (fun JT hJT => hentry JT fun r hq => hJT r m ⟨rfl, hq⟩)

private theorem wp_call_node_addr_focus {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} (nid : Nat) {R : Mem 64 → Prop}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haNid : aNid.val.toNat = nid)
    (hnid : nid < rawNodeBound true in0 cert)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hk : ∀ Rnode,
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid)
        (rawNodeRec in0 cert nid).toBytes ⋆ Rnode) m →
      wp Γ Q X (k (rawNodeAddr in0Ptr certPtr in0 cert nid, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_addr" (aIn0, aCert, aNid, ()) k) m := by
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hnid hmBufs
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  refine hAddr _ m _ X ⟨true, in0, cert, R, hdag, by rw [haNid]; exact hnid, hmBufs, ?_⟩
  rw [haNid]; exact hk Rnode hmNode

private theorem wp_call_node_pool_base {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} (nid : Nat) {R : Mem 64 → Prop}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haNid : aNid.val.toNat = nid)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X
      (k (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
            in0Ptr certPtr in0 cert, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) "cpc_node_pool_base" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  refine hPoolBase _ m _ X ⟨in0, cert, R, hdag, hm, ?_⟩
  rwa [haNid]

private theorem wp_call_pool_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (nid idx : Nat)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hsub : aBase.val =
      rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
        in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = idx)
    (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  rcases poolForNode_u32_props hctx hidx with ⟨hpbase, hfit, hbnd, helem⟩
  apply wp_call_of_spec; dsimp only [vals]
  let isC := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
  have hmSub : (bytes (if isC then certPtr else in0Ptr) (if isC then cert else in0) ⋆
      (bytes (if isC then in0Ptr else certPtr) (if isC then in0 else cert) ⋆ R)) m := by
    by_cases hisC : isC = true
    · simp only [hisC, ↓reduceIte]; framecalc using hm
    · simp only [hisC, Bool.false_eq_true, ↓reduceIte]; framecalc using hm
  refine hRd32 _ m _ X ⟨if isC then certPtr else in0Ptr, if isC then cert else in0,
    (if isC then c.header.layout.poolXOff else p.header.layout.poolOff) / 4, _,
    hsub.trans hpbase, hfit, by rw [haIdx]; exact hbnd, hmSub, ?_⟩
  change wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes (if isC then cert else in0)
    ((if isC then c.header.layout.poolXOff else p.header.layout.poolOff) / 4 +
      aIdx.val.toNat)), ())) m
  have hValEq : BitVec.ofNat 32 (u32AtBytes (if isC then cert else in0)
      ((if isC then c.header.layout.poolXOff else p.header.layout.poolOff) / 4 +
        aIdx.val.toNat)) =
      (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
    rw [haIdx]; exact helem
  rwa [hValEq]

private theorem dagUnwrapNot?_bounds {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} (htid : tid < p.nodes.size + c.nodesX.size) :
    let val : BitVec 32 :=
      match dagUnwrapNot? ⟨p, c⟩ tid with
      | some a => a.toBitVec
      | none => 0xFFFFFFFF#32
    val ≠ 0xFFFFFFFF#32 →
      dagUnwrapNot? ⟨p, c⟩ tid = some (UInt32.ofBitVec val) ∧
      val.toNat < tid ∧
      val.toNat < p.nodes.size + c.nodesX.size ∧
      (UInt32.ofBitVec val != noneId) = true := by
  dsimp only
  intro hne
  cases hu : dagUnwrapNot? ⟨p, c⟩ tid with
  | none => exact False.elim (hne (by simp [hu]))
  | some a =>
    have ha := hu
    unfold dagUnwrapNot? at ha
    cases hnr : (⟨p, c⟩ : DagView).nodeRec? tid with
    | none => simp [hnr] at ha
    | some nr =>
      simp only [hnr] at ha
      split at ha
      · rename_i hcond
        cases Option.some.inj ha
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hnb := nodeRec_bounds_of_rawDagCtx hctx htid hnr; dsimp only at hnb
        have haLtTid : nr.a0.toNat < tid := (hnb.2.2.2.2.2.2.2.2.2.2.2.1 hcond.1).1
        have haLtNodes : nr.a0.toNat < p.nodes.size + c.nodesX.size := Nat.lt_trans haLtTid htid
        have hnLtNone : p.nodes.size + c.nodesX.size < noneId.toNat := hnb.2.2.1
        have haNeId : (nr.a0 != noneId) = true := bne_iff_ne.mpr fun he => by
          have : nr.a0.toNat = noneId.toNat := congrArg UInt32.toNat he; omega
        exact ⟨rfl, haLtTid, haLtNodes, haNeId⟩
      · cases ha

private theorem wp_call_unwrap_not {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {aIn0 aCert : Arg Val i64} {aTid : Arg Val i32}
    {k : Tup Val [i32] → Expr Val Cont rs}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} (tid : Nat) {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haTid : aTid.val.toNat = tid)
    (htid : tid < p.nodes.size + c.nodesX.size)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hk : ∀ res : BitVec 32,
      (res ≠ 0xFFFFFFFF#32 →
        dagUnwrapNot? ⟨p, c⟩ tid = some (UInt32.ofBitVec res) ∧
        res.toNat < tid ∧
        res.toNat < p.nodes.size + c.nodesX.size ∧
        (UInt32.ofBitVec res != noneId) = true) →
      wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_unwrap_not" (aIn0, aCert, aTid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  refine hUnwrap _ m _ X ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rw [haTid]; exact htid, hm, ?_⟩
  rw [haTid]
  exact hk _ (dagUnwrapNot?_bounds hctx htid)

private theorem wp_call_match_not {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {aIn0 aCert : Arg Val i64} {aTid aInner : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} (tid : Nat) {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haTid : aTid.val.toNat = tid)
    (htid : tid < p.nodes.size + c.nodesX.size)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X
      (k (if dagMatchNotB ⟨p, c⟩ tid (UInt32.ofBitVec aInner.val) then 1#64 else 0#64, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32, i32]) "cpc_match_not"
        (aIn0, aCert, aTid, aInner, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  refine hMatch _ m _ X ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rw [haTid]; exact htid, hm, ?_⟩
  rwa [haTid]

private theorem dagBinChildren?_bounds {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} {wantU : UInt16}
    (htid : tid < p.nodes.size + c.nodesX.size)
    (hnoDtT : wantU ≠ NodeOp.dtTester.toUInt16)
    (hnoDtU : wantU ≠ NodeOp.dtUpdater.toUInt16) :
    let pq : BitVec 64 :=
      match dagBinChildren? ⟨p, c⟩ tid wantU with
      | some (c0, c1) => BitVec.setWidth 64 c0.toBitVec ||| (BitVec.setWidth 64 c1.toBitVec <<< 32)
      | none => 0xFFFFFFFFFFFFFFFF#64
    pq ≠ 0xFFFFFFFFFFFFFFFF#64 →
      let c0 := UInt32.ofBitVec (BitVec.setWidth 32 pq)
      let c1 := UInt32.ofBitVec (BitVec.setWidth 32 (pq >>> (32 : Nat)))
      dagBinChildren? ⟨p, c⟩ tid wantU = some (c0, c1) ∧
      c0.toNat < p.nodes.size + c.nodesX.size ∧
      c1.toNat < p.nodes.size + c.nodesX.size := by
  dsimp only
  intro hne
  cases hb : dagBinChildren? ⟨p, c⟩ tid wantU with
  | none => exact False.elim (hne (by simp [hb]))
  | some pair =>
    rcases pair with ⟨c0, c1⟩
    rcases pack_u32_pair_props c0.toBitVec c1.toBitVec with ⟨hlo, hhi, _⟩
    change (BitVec.setWidth 32
        (BitVec.setWidth 64 c0.toBitVec ||| (BitVec.setWidth 64 c1.toBitVec <<< 32)) = c0.toBitVec)
      at hlo
    change (BitVec.setWidth 32
        ((BitVec.setWidth 64 c0.toBitVec ||| (BitVec.setWidth 64 c1.toBitVec <<< 32)) >>>
          (32 : Nat)) = c1.toBitVec) at hhi
    rw [hlo, hhi]
    unfold dagBinChildren? at hb
    cases hnr : (⟨p, c⟩ : DagView).nodeRec? tid with
    | none => simp [hnr] at hb
    | some nr =>
      rw [hnr] at hb; dsimp only at hb
      have hnb := nodeRec_bounds_of_rawDagCtx hctx htid hnr; dsimp only at hnb
      by_cases hop : nr.op != wantU
      · simp [hop] at hb
      · have hopEq : nr.op = wantU := Classical.byContradiction fun h => hop (bne_iff_ne.mpr h)
        simp only [hop, Bool.false_eq_true, ↓reduceIte] at hb
        by_cases har2 : nr.ar == .inline2
        · simp only [har2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          rcases hnb.2.2.2.2.2.2.2.2.2.2.2.2.1 (eq_of_beq har2) with hdt | ⟨_, h0, h1⟩
          · exact False.elim (hnoDtT (hopEq ▸ hdt.1))
          · exact ⟨rfl, Nat.lt_trans h0 htid, Nat.lt_trans h1 htid⟩
        · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hb
          by_cases har3 : (nr.ar == .pooled && nr.a1 == 2) = true
          · simp only [har3, ↓reduceIte] at hb
            simp only [Bool.and_eq_true, beq_iff_eq] at har3
            have ha1_2 : nr.a1.toNat = 2 := by rw [har3.2]; rfl
            rcases hnb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 har3.1 with ⟨hpLe, hdt | ⟨_, _, hch⟩⟩
            · exact False.elim (hnoDtU (hopEq ▸ hdt.1))
            · rw [ha1_2] at hpLe hch
              have h0L : nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode tid).size := by omega
              have h1L : nr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode tid).size := by omega
              rw [Array.getElem?_eq_getElem h0L, Array.getElem?_eq_getElem h1L] at hb
              dsimp only at hb
              rcases Prod.mk.inj (Option.some.inj hb) with ⟨rfl, rfl⟩
              have hc0Lt := hch 0 (by decide) (by simpa [Nat.add_zero] using h0L)
              have hc1Lt := hch 1 (by decide) h1L
              have hEq0 : ((⟨p, c⟩ : DagView).poolForNode tid)[nr.a0.toNat + 0]'(by
                  simpa [Nat.add_zero] using h0L) =
                  ((⟨p, c⟩ : DagView).poolForNode tid)[nr.a0.toNat]'h0L := by congr 1
              rw [hEq0] at hc0Lt
              exact ⟨rfl, Nat.lt_trans hc0Lt htid, Nat.lt_trans hc1Lt htid⟩
          · simp [har3] at hb

private theorem wp_call_bin_children {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {aIn0 aCert : Arg Val i64} {aTid aWant : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} (tid : Nat) (wantU : UInt16) {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haTid : aTid.val.toNat = tid)
    (htid : tid < p.nodes.size + c.nodesX.size)
    (hwantLt : aWant.val.toNat < 2 ^ 16)
    (hwantU : UInt16.ofNat aWant.val.toNat = wantU)
    (hnoDtT : wantU ≠ NodeOp.dtTester.toUInt16)
    (hnoDtU : wantU ≠ NodeOp.dtUpdater.toUInt16)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hk : ∀ pq : BitVec 64,
      (pq ≠ 0xFFFFFFFFFFFFFFFF#64 →
        dagBinChildren? ⟨p, c⟩ tid wantU =
          some (UInt32.ofBitVec (BitVec.setWidth 32 pq),
                UInt32.ofBitVec (BitVec.setWidth 32 (pq >>> (32 : Nat)))) ∧
        (BitVec.setWidth 32 pq).toNat < p.nodes.size + c.nodesX.size ∧
        (BitVec.setWidth 32 (pq >>> (32 : Nat))).toNat < p.nodes.size + c.nodesX.size) →
      wp Γ Q X (k (pq, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32, i32]) "cpc_bin_children"
        (aIn0, aCert, aTid, aWant, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  refine hBin _ m _ X ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rw [haTid]; exact htid, hwantLt, hm, ?_⟩
  rw [haTid, hwantU]
  exact hk _ (dagBinChildren?_bounds hctx htid hnoDtT hnoDtU)

private theorem wp_call_node_spack_bool {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} (nid : Nat) {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haNid : aNid.val.toNat = nid)
    (hnid : nid < p.nodes.size + c.nodesX.size)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hk : ∀ sp : BitVec 64,
      (sp = 0#64 → ((⟨p, c⟩ : DagView).nodeSortExt nid == .bool) = true) →
      wp Γ Q X (k (sp, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) "cpc_node_spack" (aIn0, aCert, aNid, ()) k) m := by
  rcases rawDagCtx_node_lookup hctx hnid with ⟨hnidBnd, _, _⟩
  have hinv := rawDagCtx_inv hctx
  have hnidAll : nid < allNodes.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hnid
  rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 nid hnidAll with ⟨hsidLt, _, hspm⟩
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  refine hSpack _ m _ X ⟨true, in0, cert, R, hctx.1, by rw [haNid]; exact hnidBnd,
    by rw [haNid]; exact hsidLt, hmBufs, ?_⟩
  rw [haNid]
  exact hk _ fun h0 => beq_iff_eq.mpr (hspm.1.mp h0)

private theorem bool_ret_sound {b : Bool} {P : Prop} {Q : Post [i64]} {m : Mem 64}
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → P) → Q (r, ()) m)
    (himp : b = true → P) :
    Q (if b then 1#64 else 0#64, ()) m := by
  cases hb : b
  · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  · exact hQ 1#64 (Or.inr rfl) (fun _ => himp hb)

private theorem if_bool_eq_zero64_false {b : Bool}
    (h : ((if b then 1#64 else 0#64) == 0#64) = false) : b = true := by
  cases b
  · simp at h
  · rfl

private theorem stepOp_of_opc_eq {opc : BitVec 32} {code : Nat} {op : StepOp}
    (heq : opc = BitVec.ofNat 32 code)
    (hdec : StepOp.ofUInt16? (UInt16.ofNat code) = some op)
    (hlt : code < 2 ^ 32) :
    StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op := by
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hdec

/-! ## 3. `cpc_check_tseitin_3lit_wp` -/

private theorem dagTseitin3LitB_eqv (d : DagView) {opc : BitVec 32} (l0 l1 l2 : UInt32)
    (hopc16 : opc.toNat < 2 ^ 16) (hlo : 0x0047 ≤ opc.toNat) (hhi : opc.toNat ≤ 0x004A) :
    let u := UInt16.ofNat opc.toNat
    dagTseitin3LitB d u l0 l1 l2 =
      let f? := if u ≤ StepOp.cnfEquivPos2.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
      match f? with
      | some f =>
        f != noneId &&
        match d.nodeRec? f.toNat with
        | some nr =>
          nr.ar == .inline2 && nr.op == NodeOp.eq.toUInt16 &&
          d.nodeSortExt nr.a0.toNat == .bool &&
          if u == StepOp.cnfEquivPos1.toUInt16 then
            l2 == nr.a1 && dagMatchNotB d l1.toNat nr.a0
          else if u == StepOp.cnfEquivPos2.toUInt16 then
            l1 == nr.a0 && dagMatchNotB d l2.toNat nr.a1
          else if u == StepOp.cnfEquivNeg1.toUInt16 then
            l1 == nr.a0 && l2 == nr.a1
          else
            dagMatchNotB d l1.toNat nr.a0 && dagMatchNotB d l2.toNat nr.a1
        | none => false
      | none => false := by
  have _ := hopc16
  rcases (show opc.toNat = 0x0047 ∨ opc.toNat = 0x0048 ∨
      opc.toNat = 0x0049 ∨ opc.toNat = 0x004A by omega) with h | h | h | h <;>
    (dsimp only; rw [h]; unfold dagTseitin3LitB; rfl)

private theorem dagTseitin3LitB_xor (d : DagView) {opc : BitVec 32} (l0 l1 l2 : UInt32)
    (hopc16 : opc.toNat < 2 ^ 16) (hlo : 0x004B ≤ opc.toNat) (hhi : opc.toNat ≤ 0x004E) :
    let u := UInt16.ofNat opc.toNat
    dagTseitin3LitB d u l0 l1 l2 =
      let f? := if u ≤ StepOp.cnfXorPos2.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
      match f? with
      | some f =>
        f != noneId &&
        match dagBinChildren? d f.toNat NodeOp.xor.toUInt16 with
        | some (p, q) =>
          if u == StepOp.cnfXorPos1.toUInt16 then l1 == p && l2 == q
          else if u == StepOp.cnfXorPos2.toUInt16 then
            dagMatchNotB d l1.toNat p && dagMatchNotB d l2.toNat q
          else if u == StepOp.cnfXorNeg1.toUInt16 then
            l2 == q && dagMatchNotB d l1.toNat p
          else
            l1 == p && dagMatchNotB d l2.toNat q
        | none => false
      | none => false := by
  have _ := hopc16
  rcases (show opc.toNat = 0x004B ∨ opc.toNat = 0x004C ∨
      opc.toNat = 0x004D ∨ opc.toNat = 0x004E by omega) with h | h | h | h <;>
    (dsimp only; rw [h]; unfold dagTseitin3LitB; rfl)

private theorem dagTseitin3LitB_ite (d : DagView) {opc : BitVec 32} (l0 l1 l2 : UInt32)
    (hopc16 : opc.toNat < 2 ^ 16) (hlo : 0x004F ≤ opc.toNat) (hhi : opc.toNat ≤ 0x0054) :
    let u := UInt16.ofNat opc.toNat
    dagTseitin3LitB d u l0 l1 l2 =
      let f? := if u ≤ StepOp.cnfItePos3.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
      match f? with
      | some f =>
        f != noneId &&
        match d.nodeRec? f.toNat with
        | some nr =>
          if nr.ar == .pooled && nr.op == NodeOp.ite.toUInt16 && nr.a1 == 3 then
            let pool := d.poolForNode f.toNat
            match pool[nr.a0.toNat]?, pool[nr.a0.toNat + 1]?, pool[nr.a0.toNat + 2]? with
            | some c, some t, some e =>
              if u == StepOp.cnfItePos1.toUInt16 then l2 == t && dagMatchNotB d l1.toNat c
              else if u == StepOp.cnfItePos2.toUInt16 then l1 == c && l2 == e
              else if u == StepOp.cnfItePos3.toUInt16 then l1 == t && l2 == e
              else if u == StepOp.cnfIteNeg1.toUInt16 then
                dagMatchNotB d l1.toNat c && dagMatchNotB d l2.toNat t
              else if u == StepOp.cnfIteNeg2.toUInt16 then l1 == c && dagMatchNotB d l2.toNat e
              else dagMatchNotB d l1.toNat t && dagMatchNotB d l2.toNat e
            | _, _, _ => false
          else false
        | none => false
      | none => false := by
  have _ := hopc16
  rcases (show opc.toNat = 0x004F ∨ opc.toNat = 0x0050 ∨ opc.toNat = 0x0051 ∨
      opc.toNat = 0x0052 ∨ opc.toNat = 0x0053 ∨ opc.toNat = 0x0054 by omega) with
    h | h | h | h | h | h <;>
    (dsimp only; rw [h]; unfold dagTseitin3LitB; rfl)

private theorem u16_opc_beq_iff {opc : BitVec 32} {code : UInt16}
    (hopc16 : opc.toNat < 2 ^ 16) :
    (UInt16.ofNat opc.toNat == code) = (opc == BitVec.ofNat 32 code.toNat) := by
  have hcLt : code.toNat < 2 ^ 32 := Nat.lt_trans code.toBitVec.isLt (by decide)
  by_cases h : opc.toNat = code.toNat
  · have h1 : UInt16.ofNat opc.toNat = code :=
      UInt16.toNat_inj.mp (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16, h])
    have h2 : opc = BitVec.ofNat 32 code.toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt, h])
    rw [h1, h2]; simp
  · have h1 : UInt16.ofNat opc.toNat ≠ code := fun he =>
      h (by have := congrArg UInt16.toNat he
            rwa [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16] at this)
    have h2 : opc ≠ BitVec.ofNat 32 code.toNat := fun he =>
      h (by have := congrArg BitVec.toNat he
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt] at this)
    rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]

private def FUnwrapInv (p : Prob) (c : Cert) (opc l0 : BitVec 32) (posMax : UInt16)
    (f : BitVec 32) : Prop :=
  f ≠ 0xFFFFFFFF#32 →
    (if UInt16.ofNat opc.toNat ≤ posMax then
       dagUnwrapNot? ⟨p, c⟩ (UInt32.ofBitVec l0).toNat
     else some (UInt32.ofBitVec l0)) = some (UInt32.ofBitVec f) ∧
    f.toNat < p.nodes.size + c.nodesX.size ∧
    (UInt32.ofBitVec f != noneId) = true

private theorem fUnwrapInv_of_le {p : Prob} {c : Cert} {opc l0 f : BitVec 32}
    {posMax : UInt16} {maxN : Nat} (hmax : posMax.toNat = maxN)
    (hopc16 : opc.toNat < 2 ^ 16) (hle : opc.toNat ≤ maxN)
    (hOk : f ≠ 0xFFFFFFFF#32 →
      dagUnwrapNot? ⟨p, c⟩ l0.toNat = some (UInt32.ofBitVec f) ∧
      f.toNat < l0.toNat ∧
      f.toNat < p.nodes.size + c.nodesX.size ∧
      (UInt32.ofBitVec f != noneId) = true) :
    FUnwrapInv p c opc l0 posMax f := by
  intro hne
  rcases hOk hne with ⟨hu, _, hfLt, hneId⟩
  have hleU : UInt16.ofNat opc.toNat ≤ posMax := by
    change (UInt16.ofNat opc.toNat).toNat ≤ posMax.toNat
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16, hmax]; exact hle
  exact ⟨by simp only [hleU, ↓reduceIte]; exact hu, hfLt, hneId⟩

private theorem fUnwrapInv_of_gt {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {opc l0 : BitVec 32} {posMax : UInt16} {maxN : Nat}
    (hmax : posMax.toNat = maxN)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16)
    (hgt : maxN < opc.toNat) :
    FUnwrapInv p c opc l0 posMax l0 := by
  intro _
  have hgtU : ¬ (UInt16.ofNat opc.toNat ≤ posMax) := by
    change ¬ ((UInt16.ofNat opc.toNat).toNat ≤ posMax.toNat)
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16, hmax]; omega
  rcases rawDagCtx_node_lookup hctx hl0 with ⟨_, hl0D, nr, hnr⟩
  have hnLt : p.nodes.size + c.nodesX.size < noneId.toNat :=
    (nodeRec_bounds_of_rawDagCtx hctx hl0D hnr).2.2.1
  have hl0NeId : (UInt32.ofBitVec l0 != noneId) = true := bne_iff_ne.mpr fun he => by
    have : l0.toNat = noneId.toNat := congrArg UInt32.toNat he; omega
  exact ⟨by simp only [hgtU, ↓reduceIte], hl0, hl0NeId⟩

private theorem wp_pair_eq_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]} {P : Prop}
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → P) → Q (r, ()) m)
    (herr0 : Q (0#64, ()) m)
    (hentry : ∀ JT : Cont [i64],
      (P → JT (1#64, ()) m) → JT (0#64, ()) m → wp Γ Q X (entry (JT, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
        entry) m :=
  wp_ret_ternary fun JT hJT =>
    hentry JT (fun hp => hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => hp)) (hJT 0#64 herr0)

private theorem tseitin_3lit_le4e_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {wfMode : WfMode} {in0Ptr certPtr : Val i64} {opc l0 : Val i32} {l12 : Val i64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16)
    (hRange : opc.toNat ≤ 0x004E)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    Func.wp Γ cpc_check_tseitin_3lit_body (in0Ptr, certPtr, opc, l0, l12, ()) m Q X := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_check_tseitin_3lit_body
  c0_hstraight
  -- 1. `CPC_STEP_CNF_AND_NEG = 0x0041`
  refine wp_jnz_split' (fun hopcB => ?_) (fun _ => ?_)
  · have hopc : opc = 0x0041#32 := c0_eq hopcB
    have hso := stepOp_of_opc_eq hopc (op := .cnfAndNeg) rfl (by decide)
    (try c0_hstraight)
    refine wp_call_bin_children hBin l0.toNat NodeOp.and.toUInt16 hctx rfl rfl rfl hl0
      (by decide) rfl (by decide) (by decide) hm fun pq hpqOk => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpqNeB => ?_)
    rcases hpqOk (c0_ne hpqNeB) with ⟨hbin, _, _⟩
    (try c0_hstraight)
    refine wp_call_match_not hMatch (BitVec.setWidth 32 l12).toNat hctx rfl rfl rfl hl1 hm ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
    have hm1 := if_bool_eq_zero64_false (c0_ceq hm1B)
    (try c0_hstraight)
    refine wp_call_match_not hMatch (BitVec.setWidth 32 (l12 >>> 32)).toNat hctx rfl rfl rfl
      hl2 hm ?_
    c0_hfast_nogrp_nobound
    refine bool_ret_sound hQ fun hm2 => ?_
    dsimp only [Arg.val] at hm2
    unfold dagTseitin3LitB
    rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hbin]
    exact Bool.and_eq_true_iff.mpr ⟨hm1, hm2⟩
  -- 2. `CPC_STEP_CNF_OR_POS = 0x0042`
  c0_hstraight
  refine wp_jnz_split' (fun hopcB => ?_) (fun _ => ?_)
  · have hopc : opc = 0x0042#32 := c0_eq hopcB
    have hso := stepOp_of_opc_eq hopc (op := .cnfOrPos) rfl (by decide)
    (try c0_hstraight)
    refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun oBv hoOk => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hoNeB => ?_)
    rcases hoOk (c0_ne hoNeB) with ⟨hu0, _, hoLt, hoNeId⟩
    (try c0_hstraight)
    refine wp_call_bin_children hBin oBv.toNat NodeOp.or.toUInt16 hctx rfl rfl rfl hoLt
      (by decide) rfl (by decide) (by decide) hm fun pq hpqOk => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpqNeB => ?_)
    rcases hpqOk (c0_ne hpqNeB) with ⟨hbin, _, _⟩
    refine wp_pair_eq_ret hQ herr0 fun _ h1ok h0err => ?_
    c0_hstraight
    refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
    c0_hstraight
    refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
    have he1 : BitVec.setWidth 32 pq = BitVec.setWidth 32 l12 := c0_eq he1B
    have he2 : BitVec.setWidth 32 (pq >>> 32) = BitVec.setWidth 32 (l12 >>> 32) := c0_eq he2B
    c0_hstraight
    refine h1ok ?_
    unfold dagTseitin3LitB
    rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hu0]
    dsimp only; rw [show (UInt32.ofBitVec oBv).toNat = oBv.toNat from rfl, hbin]
    dsimp only; rw [he1, he2]; simp [hoNeId]
  -- 3. `CPC_STEP_CNF_IMP_POS = 0x0044`
  c0_hstraight
  refine wp_jnz_split' (fun hopcB => ?_) (fun _ => ?_)
  · have hopc : opc = 0x0044#32 := c0_eq hopcB
    have hso := stepOp_of_opc_eq hopc (op := .cnfImpliesPos) rfl (by decide)
    (try c0_hstraight)
    refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun fBv hfOk => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfNeB => ?_)
    rcases hfOk (c0_ne hfNeB) with ⟨hu0, _, hfLt, hfNeId⟩
    rcases rawDagCtx_node_lookup hctx hfLt with ⟨hfBnd, hfD, nr, hnr⟩
    have hnb := nodeRec_bounds_of_rawDagCtx hctx hfD hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _⟩
    rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
    (try c0_hstraight)
    refine wp_call_node_addr_focus hAddr fBv.toNat hctx.1 rfl rfl rfl hfBnd hm
      fun _ hmNode => ?_
    (try c0_hstraight); refine wp_ld_nr_opar hmNode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopIB => ?_)
    rcases (hopArIff NodeOp.implies.toUInt16 .inline2).mp (c0_bne_eq hopIB) with ⟨har2, hopI⟩
    (try c0_hstraight); refine wp_ld_nr_a1 hmNode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl2EqB => ?_)
    have hl2Eq : UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32)) = nr.a1 :=
      UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact c0_bne_eq hl2EqB)
    (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_; (try c0_hstraight)
    refine wp_call_match_not hMatch (BitVec.setWidth 32 l12).toNat hctx rfl rfl rfl hl1 hm ?_
    c0_hfast_nogrp_nobound
    refine bool_ret_sound hQ fun hmn => ?_
    dsimp only [Arg.val] at hmn; rw [ha0Eq] at hmn
    unfold dagTseitin3LitB
    rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hu0]
    dsimp only; rw [show (UInt32.ofBitVec fBv).toNat = fBv.toNat from rfl, hnr]; dsimp only
    have hl1Nat : (UInt32.ofBitVec (BitVec.setWidth 32 l12)).toNat =
        (BitVec.setWidth 32 l12).toNat := rfl
    rw [hl1Nat]
    simp [hfNeId, har2, hopI, hl2Eq]; exact hmn
  -- 4–6. `EQV`, `XOR`, and impossible `ITE` (`opc ≤ 0x004E`)
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
    (fun _ _ m' hm' => ?_)
    (fun JafterEqv hJafterEqv => ?_)
  · subst m'
    refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
      (fun _ _ m' hm' => by
        subst m'
        c0_hstraight
        refine wp_jnz_split'
          (fun hloB => by
            have h := arg_ule32_true hloB; change 0x004F ≤ opc.toNat at h; omega)
          (fun _ => by c0_hfast_nogrp_nobound; exact herr0))
      (fun JafterXor hJafterXor => ?_)
    -- XOR (`0x004B .. 0x004E`)
    c0_hstraight
    refine wp_jnz_split' (fun hloB => ?_) (fun _ => by c0_hstraight; exact hJafterXor () m rfl)
    c0_hstraight
    refine wp_jnz_split' (fun hhiB => ?_) (fun _ => by c0_hstraight; exact hJafterXor () m rfl)
    have hloX : 0x004B ≤ opc.toNat := arg_ule32_true hloB
    have hhiX : opc.toNat ≤ 0x004E := arg_ule32_true hhiB
    refine wp_join_state (ts := [i32]) (fun f : BitVec 32 => (f, ()))
      (fun f mF => mF = m ∧ FUnwrapInv p c opc l0 StepOp.cnfXorPos2.toUInt16 f)
      (fun _ f mF ⟨hmF, hfInv⟩ => ?_)
      (fun JF hJF => by
        c0_hstraight
        refine wp_jnz_split'
          (fun hleB => by
            have hle : opc.toNat ≤ 0x004C := arg_ule32_true hleB
            (try c0_hstraight)
            refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun fv hfOk => ?_
            c0_hstraight
            exact hJF fv m ⟨rfl, fUnwrapInv_of_le rfl hopc16 hle hfOk⟩)
          (fun hgtB => by
            have hgt : 0x004C < opc.toNat := arg_ule32_false hgtB
            c0_hstraight
            exact hJF l0 m ⟨rfl, fUnwrapInv_of_gt rfl hctx hl0 hopc16 hgt⟩))
    subst mF
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfNeB => ?_)
    rcases hfInv (c0_ne hfNeB) with ⟨hfOpt, hfLt, hfNeId⟩
    (try c0_hstraight)
    refine wp_call_bin_children hBin f.toNat NodeOp.xor.toUInt16 hctx rfl rfl rfl hfLt
      (by decide) rfl (by decide) (by decide) hm fun pq hpqOk => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpqNeB => ?_)
    rcases hpqOk (c0_ne hpqNeB) with ⟨hbin, _, _⟩
    let l1U := UInt32.ofBitVec (BitVec.setWidth 32 l12)
    let l2U := UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))
    let pU := UInt32.ofBitVec (BitVec.setWidth 32 pq)
    let qU := UInt32.ofBitVec (BitVec.setWidth 32 (pq >>> 32))
    have hXorBase : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          (if opc == 0x004B#32 then l1U == pU && l2U == qU
           else if opc == 0x004C#32 then
             dagMatchNotB ⟨p, c⟩ l1U.toNat pU && dagMatchNotB ⟨p, c⟩ l2U.toNat qU
           else if opc == 0x004D#32 then l2U == qU && dagMatchNotB ⟨p, c⟩ l1U.toNat pU
           else l1U == pU && dagMatchNotB ⟨p, c⟩ l2U.toNat qU) = true) →
        Q (r, ()) m := by
      intro r hr01 hok
      refine hQ r hr01 fun hr1 => ?_
      rw [dagTseitin3LitB_xor ⟨p, c⟩ _ _ _ hopc16 hloX hhiX]
      dsimp only at hfOpt ⊢; rw [hfOpt]; dsimp only
      rw [show (UInt32.ofBitVec f).toNat = f.toNat from rfl, hbin]; dsimp only
      rw [Bool.and_eq_true_iff]; refine ⟨hfNeId, ?_⟩
      simp only [u16_opc_beq_iff hopc16]; exact hok hr1
    c0_hstraight
    refine wp_jnz_split' (fun h1B => ?_) (fun hnot1B => ?_)
    · have h1 : (opc == 0x004B#32) = true := c0_ceq h1B
      refine wp_pair_eq_ret hXorBase herr0 fun _ h1ok h0err => ?_
      c0_hstraight
      refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
      c0_hstraight
      refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
      have hu1 : (l1U == pU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he1B))
      have hu2 : (l2U == qU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he2B))
      c0_hstraight; refine h1ok ?_; simp [h1, hu1, hu2]
    · have hnot1 : (opc == 0x004B#32) = false := c0_ceq hnot1B
      c0_hstraight
      refine wp_jnz_split' (fun h2B => ?_) (fun hnot2B => ?_)
      · have h2 : (opc == 0x004C#32) = true := c0_ceq h2B
        (try c0_hstraight)
        refine wp_call_match_not hMatch l1U.toNat hctx rfl rfl rfl hl1 hm ?_
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
        have hm1 : dagMatchNotB ⟨p, c⟩ l1U.toNat pU = true := if_bool_eq_zero64_false (c0_ceq hm1B)
        (try c0_hstraight)
        refine wp_call_match_not hMatch l2U.toNat hctx rfl rfl rfl hl2 hm ?_
        c0_hfast_nogrp_nobound
        refine bool_ret_sound hXorBase fun hm2 => ?_
        dsimp only [Arg.val] at hm2; simp [hnot1, h2, hm1]; exact hm2
      · have hnot2 : (opc == 0x004C#32) = false := c0_ceq hnot2B
        c0_hstraight
        refine wp_jnz_split' (fun h3B => ?_) (fun hnot3B => ?_)
        · have h3 : (opc == 0x004D#32) = true := c0_ceq h3B
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl2qB => ?_)
          have hl2q : (l2U == qU) = true :=
            beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_bne_eq hl2qB))
          (try c0_hstraight)
          refine wp_call_match_not hMatch l1U.toNat hctx rfl rfl rfl hl1 hm ?_
          c0_hfast_nogrp_nobound
          refine bool_ret_sound hXorBase fun hm1 => ?_
          dsimp only [Arg.val] at hm1; simp [hnot1, hnot2, h3, hl2q]; exact hm1
        · have hnot3 : (opc == 0x004D#32) = false := c0_ceq hnot3B
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl1pB => ?_)
          have hl1p : (l1U == pU) = true :=
            beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_bne_eq hl1pB))
          (try c0_hstraight)
          refine wp_call_match_not hMatch l2U.toNat hctx rfl rfl rfl hl2 hm ?_
          c0_hfast_nogrp_nobound
          refine bool_ret_sound hXorBase fun hm2 => ?_
          dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3, hl1p]; exact hm2
  -- EQV (`0x0047 .. 0x004A`)
  · c0_hstraight
    refine wp_jnz_split' (fun hloB => ?_) (fun _ => by c0_hstraight; exact hJafterEqv () m rfl)
    c0_hstraight
    refine wp_jnz_split' (fun hhiB => ?_) (fun _ => by c0_hstraight; exact hJafterEqv () m rfl)
    have hloE : 0x0047 ≤ opc.toNat := arg_ule32_true hloB
    have hhiE : opc.toNat ≤ 0x004A := arg_ule32_true hhiB
    refine wp_join_state (ts := [i32]) (fun f : BitVec 32 => (f, ()))
      (fun f mF => mF = m ∧ FUnwrapInv p c opc l0 StepOp.cnfEquivPos2.toUInt16 f)
      (fun _ f mF ⟨hmF, hfInv⟩ => ?_)
      (fun JF hJF => by
        c0_hstraight
        refine wp_jnz_split'
          (fun hleB => by
            have hle : opc.toNat ≤ 0x0048 := arg_ule32_true hleB
            (try c0_hstraight)
            refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun fv hfOk => ?_
            c0_hstraight
            exact hJF fv m ⟨rfl, fUnwrapInv_of_le rfl hopc16 hle hfOk⟩)
          (fun hgtB => by
            have hgt : 0x0048 < opc.toNat := arg_ule32_false hgtB
            c0_hstraight
            exact hJF l0 m ⟨rfl, fUnwrapInv_of_gt rfl hctx hl0 hopc16 hgt⟩))
    subst mF
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfNeB => ?_)
    rcases hfInv (c0_ne hfNeB) with ⟨hfOpt, hfLt, hfNeId⟩
    rcases rawDagCtx_node_lookup hctx hfLt with ⟨hfBnd, hfD, nr, hnr⟩
    have hnb := nodeRec_bounds_of_rawDagCtx hctx hfD hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hinline2B, _, _, _, _⟩
    rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
    (try c0_hstraight)
    refine wp_call_node_addr_focus hAddr f.toNat hctx.1 rfl rfl rfl hfBnd hm
      fun _ hmNode => ?_
    (try c0_hstraight); refine wp_ld_nr_opar hmNode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopEqvB => ?_)
    rcases (hopArIff NodeOp.eq.toUInt16 .inline2).mp (c0_bne_eq hopEqvB) with ⟨har2, hopEqOp⟩
    have hpLt : nr.a0.toNat < p.nodes.size + c.nodesX.size := by
      rcases hinline2B har2 with hdt | ⟨_, h0, _⟩
      · exfalso; have h := hdt.1; rw [hopEqOp] at h; cases h
      · exact Nat.lt_trans h0 hfLt
    (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_
    (try c0_hstraight); refine wp_ld_nr_a1 hmNode rfl ?_; (try c0_hstraight)
    have hpArgN : (rawNodeRec in0 cert f.toNat).a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
    refine wp_call_node_spack_bool hSpack nr.a0.toNat hctx rfl rfl hpArgN hpLt hm
      fun _ hspBool => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hsp0B => ?_)
    have hboolP := hspBool (c0_bne_eq hsp0B)
    let l1U := UInt32.ofBitVec (BitVec.setWidth 32 l12)
    let l2U := UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))
    have hEqvBase : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          (if opc == 0x0047#32 then l2U == nr.a1 && dagMatchNotB ⟨p, c⟩ l1U.toNat nr.a0
           else if opc == 0x0048#32 then l1U == nr.a0 && dagMatchNotB ⟨p, c⟩ l2U.toNat nr.a1
           else if opc == 0x0049#32 then l1U == nr.a0 && l2U == nr.a1
           else dagMatchNotB ⟨p, c⟩ l1U.toNat nr.a0 && dagMatchNotB ⟨p, c⟩ l2U.toNat nr.a1) =
            true) →
        Q (r, ()) m := by
      intro r hr01 hok
      refine hQ r hr01 fun hr1 => ?_
      rw [dagTseitin3LitB_eqv ⟨p, c⟩ _ _ _ hopc16 hloE hhiE]
      dsimp only at hfOpt ⊢; rw [hfOpt]; dsimp only
      rw [show (UInt32.ofBitVec f).toNat = f.toNat from rfl, hnr]; dsimp only
      simp only [hfNeId, har2, hopEqOp, hboolP, beq_self_eq_true, Bool.true_and,
        u16_opc_beq_iff hopc16]
      exact hok hr1
    c0_hstraight
    refine wp_jnz_split' (fun h1B => ?_) (fun hnot1B => ?_)
    · have h1 : (opc == 0x0047#32) = true := c0_ceq h1B
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl2qB => ?_)
      have hl2q : (l2U == nr.a1) = true :=
        beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact c0_bne_eq hl2qB))
      (try c0_hstraight)
      refine wp_call_match_not hMatch l1U.toNat hctx rfl rfl rfl hl1 hm ?_
      c0_hfast_nogrp_nobound
      refine bool_ret_sound hEqvBase fun hm1 => ?_
      dsimp only [Arg.val] at hm1; rw [ha0Eq] at hm1; simp [h1, hl2q]; exact hm1
    · have hnot1 : (opc == 0x0047#32) = false := c0_ceq hnot1B
      c0_hstraight
      refine wp_jnz_split' (fun h2B => ?_) (fun hnot2B => ?_)
      · have h2 : (opc == 0x0048#32) = true := c0_ceq h2B
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl1pB => ?_)
        have hl1p : (l1U == nr.a0) = true :=
          beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (by rw [← ha0Eq]; exact c0_bne_eq hl1pB))
        (try c0_hstraight)
        refine wp_call_match_not hMatch l2U.toNat hctx rfl rfl rfl hl2 hm ?_
        c0_hfast_nogrp_nobound
        refine bool_ret_sound hEqvBase fun hm2 => ?_
        dsimp only [Arg.val] at hm2; rw [ha1Eq] at hm2; simp [hnot1, h2, hl1p]; exact hm2
      · have hnot2 : (opc == 0x0048#32) = false := c0_ceq hnot2B
        c0_hstraight
        refine wp_jnz_split' (fun h3B => ?_) (fun hnot3B => ?_)
        · have h3 : (opc == 0x0049#32) = true := c0_ceq h3B
          refine wp_pair_eq_ret hEqvBase herr0 fun _ h1ok h0err => ?_
          c0_hstraight
          refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
          c0_hstraight
          refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
          have hu1 : (l1U == nr.a0) = true :=
            beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (by rw [← ha0Eq]; exact c0_eq he1B))
          have hu2 : (l2U == nr.a1) = true :=
            beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact c0_eq he2B))
          c0_hstraight; refine h1ok ?_; simp [hnot1, hnot2, h3, hu1, hu2]
        · have hnot3 : (opc == 0x0049#32) = false := c0_ceq hnot3B
          (try c0_hstraight)
          refine wp_call_match_not hMatch l1U.toNat hctx rfl rfl rfl hl1 hm ?_
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
          have hm1 : dagMatchNotB ⟨p, c⟩ l1U.toNat nr.a0 = true := by
            have h := if_bool_eq_zero64_false (c0_ceq hm1B); rwa [ha0Eq] at h
          (try c0_hstraight)
          refine wp_call_match_not hMatch l2U.toNat hctx rfl rfl rfl hl2 hm ?_
          c0_hfast_nogrp_nobound
          refine bool_ret_sound hEqvBase fun hm2 => ?_
          dsimp only [Arg.val] at hm2; rw [ha1Eq] at hm2; simp [hnot1, hnot2, hnot3, hm1]; exact hm2

private theorem tseitin_3lit_ge4f_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {wfMode : WfMode} {in0Ptr certPtr : Val i64} {opc l0 : Val i32} {l12 : Val i64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16)
    (hRange : 0x004F ≤ opc.toNat)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    Func.wp Γ cpc_check_tseitin_3lit_body (in0Ptr, certPtr, opc, l0, l12, ()) m Q X := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_check_tseitin_3lit_body
  c0_hstraight
  refine wp_jnz_split'
    (fun hB => by rw [c0_eq hB] at hRange; exact absurd hRange (by decide)) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split'
    (fun hB => by rw [c0_eq hB] at hRange; exact absurd hRange (by decide)) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split'
    (fun hB => by rw [c0_eq hB] at hRange; exact absurd hRange (by decide)) (fun _ => ?_)
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
    (fun _ _ m' hm' => ?_)
    (fun JafterEqv hJafterEqv => by
      c0_hstraight
      refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hstraight; exact hJafterEqv () m rfl)
      c0_hstraight
      refine wp_jnz_split'
        (fun hhiB => by
          have h := arg_ule32_true hhiB; change opc.toNat ≤ 0x004A at h; omega)
        (fun _ => by c0_hstraight; exact hJafterEqv () m rfl))
  subst m'
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
    (fun _ _ m' hm' => ?_)
    (fun JafterXor hJafterXor => by
      c0_hstraight
      refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hstraight; exact hJafterXor () m rfl)
      c0_hstraight
      refine wp_jnz_split'
        (fun hhiB => by
          have h := arg_ule32_true hhiB; change opc.toNat ≤ 0x004E at h; omega)
        (fun _ => by c0_hstraight; exact hJafterXor () m rfl))
  subst m'
  -- ITE (`0x004F .. 0x0054`)
  c0_hstraight
  refine wp_jnz_split' (fun hloB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
  c0_hstraight
  refine wp_jnz_split' (fun hhiB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
  have hloI : 0x004F ≤ opc.toNat := arg_ule32_true hloB
  have hhiI : opc.toNat ≤ 0x0054 := arg_ule32_true hhiB
  refine wp_join_state (ts := [i32]) (fun f : BitVec 32 => (f, ()))
    (fun f mF => mF = m ∧ FUnwrapInv p c opc l0 StepOp.cnfItePos3.toUInt16 f)
    (fun _ f mF ⟨hmF, hfInv⟩ => ?_)
    (fun JF hJF => by
      c0_hstraight
      refine wp_jnz_split'
        (fun hleB => by
          have hle : opc.toNat ≤ 0x0051 := arg_ule32_true hleB
          (try c0_hstraight)
          refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun fv hfOk => ?_
          c0_hstraight
          exact hJF fv m ⟨rfl, fUnwrapInv_of_le rfl hopc16 hle hfOk⟩)
        (fun hgtB => by
          have hgt : 0x0051 < opc.toNat := arg_ule32_false hgtB
          c0_hstraight
          exact hJF l0 m ⟨rfl, fUnwrapInv_of_gt rfl hctx hl0 hopc16 hgt⟩))
  subst mF
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfNeB => ?_)
  rcases hfInv (of_decide_eq_false
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hfNeB; exact hfNeB)) with
    ⟨hfOpt, hfLt, hfNeId⟩
  rcases rawDagCtx_node_lookup hctx hfLt with ⟨hfBnd, hfD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hfD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hpoolB, _, _, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
  let fraw := rawNodeRec in0 cert f.toNat
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr f.toNat hctx.1 rfl rfl rfl hfBnd hm fun _ hmNode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmNode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopIteB => ?_)
  rcases (hopArIff NodeOp.ite.toUInt16 .pooled).mp
    (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopIteB; exact hopIteB)) with ⟨harP, hopIte⟩
  (try c0_hstraight); refine wp_ld_nr_a1 hmNode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun ha13B => ?_)
  have ha1_3 : nr.a1 = 3 := UInt32.toBitVec_inj.mp (by
    rw [← ha1Eq]; exact bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at ha13B; exact ha13B))
  have hpoolLe : nr.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode f.toNat).size := by
    have := (hpoolB harP).1; rw [show nr.a1.toNat = 3 by rw [ha1_3]; rfl] at this; exact this
  let fpool := (⟨p, c⟩ : DagView).poolForNode f.toNat
  have hi0N : (BitVec.setWidth 64 fraw.a0).toNat = nr.a0.toNat := by
    rw [ha0Eq, bv32_setWidth64_toNat]; rfl
  have hi1N := sw64_add_imm_eq 1 ha0Eq (by decide)
  have hi2N := sw64_add_imm_eq 2 ha0Eq (by decide)
  have h0L : nr.a0.toNat < fpool.size := by
    show nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode f.toNat).size; omega
  have h1L : nr.a0.toNat + 1 < fpool.size := by
    show nr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode f.toNat).size; omega
  have h2L : nr.a0.toNat + 2 < fpool.size := by
    show nr.a0.toNat + 2 < ((⟨p, c⟩ : DagView).poolForNode f.toNat).size; omega
  (try c0_hstraight)
  refine wp_call_node_pool_base hPoolBase f.toNat hctx.1 rfl rfl rfl hm ?_
  (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_; (try c0_hstraight)
  refine wp_call_pool_rd_u32 hRd32 hctx f.toNat nr.a0.toNat hm rfl hi0N h0L ?_
  (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_; (try c0_hstraight)
  refine wp_call_pool_rd_u32 hRd32 hctx f.toNat (nr.a0.toNat + 1) hm rfl hi1N h1L ?_
  (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_; (try c0_hstraight)
  refine wp_call_pool_rd_u32 hRd32 hctx f.toNat (nr.a0.toNat + 2) hm rfl hi2N h2L ?_
  let l1U := UInt32.ofBitVec (BitVec.setWidth 32 l12)
  let l2U := UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))
  let cU := fpool[nr.a0.toNat]'h0L
  let tU := fpool[nr.a0.toNat + 1]'h1L
  let eU := fpool[nr.a0.toNat + 2]'h2L
  have hIteBase : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        (if opc == 0x004F#32 then l2U == tU && dagMatchNotB ⟨p, c⟩ l1U.toNat cU
         else if opc == 0x0050#32 then l1U == cU && l2U == eU
         else if opc == 0x0051#32 then l1U == tU && l2U == eU
         else if opc == 0x0052#32 then
           dagMatchNotB ⟨p, c⟩ l1U.toNat cU && dagMatchNotB ⟨p, c⟩ l2U.toNat tU
         else if opc == 0x0053#32 then l1U == cU && dagMatchNotB ⟨p, c⟩ l2U.toNat eU
         else dagMatchNotB ⟨p, c⟩ l1U.toNat tU && dagMatchNotB ⟨p, c⟩ l2U.toNat eU) = true) →
      Q (r, ()) m := by
    intro r hr01 hok
    refine hQ r hr01 fun hr1 => ?_
    rw [dagTseitin3LitB_ite ⟨p, c⟩ _ _ _ hopc16 hloI hhiI]
    dsimp only at hfOpt ⊢; rw [hfOpt]; dsimp only
    rw [show (UInt32.ofBitVec f).toNat = f.toNat from rfl, hnr]; dsimp only
    have hc? : ((⟨p, c⟩ : DagView).poolForNode f.toNat)[nr.a0.toNat]? = some cU :=
      Array.getElem?_eq_getElem h0L
    have ht? : ((⟨p, c⟩ : DagView).poolForNode f.toNat)[nr.a0.toNat + 1]? = some tU :=
      Array.getElem?_eq_getElem h1L
    have he? : ((⟨p, c⟩ : DagView).poolForNode f.toNat)[nr.a0.toNat + 2]? = some eU :=
      Array.getElem?_eq_getElem h2L
    simp only [hfNeId, harP, hopIte, ha1_3, beq_self_eq_true, Bool.true_and, ↓reduceIte,
      hc?, ht?, he?, u16_opc_beq_iff hopc16]
    exact hok hr1
  c0_hstraight
  refine wp_jnz_split' (fun h1B => ?_) (fun hnot1B => ?_)
  · have h1 : (opc == 0x004F#32) = true := c0_ceq h1B
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl2tB => ?_)
    have hl2t : (l2U == tU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_bne_eq hl2tB))
    (try c0_hstraight)
    refine wp_call_match_not hMatch l1U.toNat hctx rfl rfl rfl hl1 hm ?_
    c0_hfast_nogrp_nobound
    refine bool_ret_sound hIteBase fun hmn => ?_
    dsimp only [Arg.val] at hmn; simp [h1, hl2t]; exact hmn
  · have hnot1 : (opc == 0x004F#32) = false := c0_ceq hnot1B
    c0_hstraight
    refine wp_jnz_split' (fun h2B => ?_) (fun hnot2B => ?_)
    · have h2 : (opc == 0x0050#32) = true := c0_ceq h2B
      refine wp_pair_eq_ret hIteBase herr0 fun _ h1ok h0err => ?_
      c0_hstraight
      refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
      c0_hstraight
      refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
      have hu1 : (l1U == cU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he1B))
      have hu2 : (l2U == eU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he2B))
      c0_hstraight; refine h1ok ?_; simp [hnot1, h2, hu1, hu2]
    · have hnot2 : (opc == 0x0050#32) = false := c0_ceq hnot2B
      c0_hstraight
      refine wp_jnz_split' (fun h3B => ?_) (fun hnot3B => ?_)
      · have h3 : (opc == 0x0051#32) = true := c0_ceq h3B
        refine wp_pair_eq_ret hIteBase herr0 fun _ h1ok h0err => ?_
        c0_hstraight
        refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
        c0_hstraight
        refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
        have hu1 : (l1U == tU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he1B))
        have hu2 : (l2U == eU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he2B))
        c0_hstraight; refine h1ok ?_; simp [hnot1, hnot2, h3, hu1, hu2]
      · have hnot3 : (opc == 0x0051#32) = false := c0_ceq hnot3B
        c0_hstraight
        refine wp_jnz_split' (fun h4B => ?_) (fun hnot4B => ?_)
        · have h4 : (opc == 0x0052#32) = true := c0_ceq h4B
          (try c0_hstraight)
          refine wp_call_match_not hMatch l1U.toNat hctx rfl rfl rfl hl1 hm ?_
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
          have hm1 : dagMatchNotB ⟨p, c⟩ l1U.toNat cU = true :=
            if_bool_eq_zero64_false (c0_ceq hm1B)
          (try c0_hstraight)
          refine wp_call_match_not hMatch l2U.toNat hctx rfl rfl rfl hl2 hm ?_
          c0_hfast_nogrp_nobound
          refine bool_ret_sound hIteBase fun hm2 => ?_
          dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3, h4, hm1]; exact hm2
        · have hnot4 : (opc == 0x0052#32) = false := c0_ceq hnot4B
          c0_hstraight
          refine wp_jnz_split' (fun h5B => ?_) (fun hnot5B => ?_)
          · have h5 : (opc == 0x0053#32) = true := c0_ceq h5B
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl1cB => ?_)
            have hl1c : (l1U == cU) = true :=
              beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_bne_eq hl1cB))
            (try c0_hstraight)
            refine wp_call_match_not hMatch l2U.toNat hctx rfl rfl rfl hl2 hm ?_
            c0_hfast_nogrp_nobound
            refine bool_ret_sound hIteBase fun hm2 => ?_
            dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3, hnot4, h5, hl1c]; exact hm2
          · have hnot5 : (opc == 0x0053#32) = false := c0_ceq hnot5B
            (try c0_hstraight)
            refine wp_call_match_not hMatch l1U.toNat hctx rfl rfl rfl hl1 hm ?_
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
            have hm1 : dagMatchNotB ⟨p, c⟩ l1U.toNat tU = true :=
              if_bool_eq_zero64_false (c0_ceq hm1B)
            (try c0_hstraight)
            refine wp_call_match_not hMatch l2U.toNat hctx rfl rfl rfl hl2 hm ?_
            c0_hfast_nogrp_nobound
            refine bool_ret_sound hIteBase fun hm2 => ?_
            dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3, hnot4, hnot5, hm1]; exact hm2

public theorem cpc_check_tseitin_3lit_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) :
    ∀ xs m Q X, cpcCheckTseitin3LitSpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_3lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, l0, l12, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hl0, hl1, hl2, hopc16, hm, hQ⟩
  by_cases hle : opc.toNat ≤ 0x004E
  · exact tseitin_3lit_le4e_wp Γ hAddr hSpack hUnwrap hMatch hBin
      hctx hl0 hl1 hl2 hopc16 hle hm hQ
  · exact tseitin_3lit_ge4f_wp Γ hAddr hPoolBase hRd32 hUnwrap hMatch
      hctx hl0 hl1 hl2 hopc16 (by omega) hm hQ

/-! ## 4. `cpc_check_tseitin_nary_wp` -/

public theorem cpc_check_tseitin_nary_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec) :
    ∀ xs m Q X, cpcCheckTseitinNarySpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_nary_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hconcl, _, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawDagCtx_node_lookup hctx hconcl with ⟨hcBnd, hcD, cnr, hcnr⟩
  have hcnb := nodeRec_bounds_of_rawDagCtx hctx hcD hcnr; dsimp only at hcnb
  rcases hcnb with ⟨_, _, _, _, hca0, hca1, _, hcop, hcar, _, _, _, _, hcpoolB, _, _, _⟩
  rcases raw_op_ar_iff hcop hcar with ⟨hcopArIff, _, _⟩
  let craw := rawNodeRec in0 cert concl.toNat
  unfold Func.wp cpc_check_tseitin_nary_body
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr concl.toNat hctx.1 rfl rfl rfl hcBnd hm
    fun _ hmCnode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmCnode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcopOkB => ?_)
  rcases (hcopArIff NodeOp.or.toUInt16 .pooled).mp
    (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hcopOkB; exact hcopOkB)) with ⟨hcarP, hcopOr⟩
  (try c0_hstraight); refine wp_ld_nr_a1 hmCnode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hclenGe2B => ?_)
  have hclenGe2 : 2 ≤ cnr.a1.toNat := by
    have := bv32_ult_false (by dsimp [Arg.val] at hclenGe2B; exact hclenGe2B)
    rwa [hca1] at this
  rcases hcpoolB hcarP with ⟨hcpoolLe, hdtU | ⟨_, _, hcChildLt⟩⟩
  · exfalso; have h := hdtU.1; rw [hcopOr] at h; cases h
  let cpool := (⟨p, c⟩ : DagView).poolForNode concl.toNat
  (try c0_hstraight)
  refine wp_call_node_pool_base hPoolBase concl.toNat hctx.1 rfl rfl rfl hm ?_
  (try c0_hstraight); refine wp_ld_nr_a0 hmCnode rfl ?_
  (try c0_hstraight); refine wp_ld_nr_a1 hmCnode rfl ?_; (try c0_hstraight)
  have hcpo0N : (BitVec.setWidth 64 craw.a0).toNat = cnr.a0.toNat := by
    rw [hca0, bv32_setWidth64_toNat]; rfl
  have h0LtCpool : cnr.a0.toNat < cpool.size := by
    show cnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size; omega
  refine wp_call_pool_rd_u32 hRd32 hctx concl.toNat cnr.a0.toNat hm rfl hcpo0N h0LtCpool ?_
  let l0U := cpool[cnr.a0.toNat]'h0LtCpool
  have hl0LtNodes : l0U.toNat < p.nodes.size + c.nodesX.size := by
    have h0' : cnr.a0.toNat + 0 < cpool.size := by omega
    have h1 := hcChildLt 0 (by omega) h0'
    have hEq : cpool[cnr.a0.toNat + 0]'h0' = l0U := by congr 1
    rw [hEq] at h1; exact Nat.lt_trans h1 hconcl
  have hl0At : cpool[cnr.a0.toNat]? = some l0U := Array.getElem?_eq_getElem h0LtCpool
  c0_hstraight
  refine wp_jnz_split' (fun hopcAndB => ?_) (fun _ => ?_)
  · have hopcAnd : opc = 0x0041#32 :=
      of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hopcAndB; exact hopcAndB)
    have hopcU16 : UInt16.ofNat opc.toNat = StepOp.cnfAndNeg.toUInt16 := by rw [hopcAnd]; rfl
    rcases rawDagCtx_node_lookup hctx hl0LtNodes with ⟨hl0Bnd, hl0D, anr, hanr⟩
    have hanb := nodeRec_bounds_of_rawDagCtx hctx hl0D hanr; dsimp only at hanb
    rcases hanb with ⟨_, _, _, _, haa0, haa1, _, haop, haar, _, _, _, _, hapoolB, _, _, _⟩
    rcases raw_op_ar_iff haop haar with ⟨haopArIff, _, _⟩
    let araw := rawNodeRec in0 cert l0U.toNat
    (try c0_hstraight)
    refine wp_call_node_addr_focus hAddr l0U.toNat hctx.1 rfl rfl rfl hl0Bnd hm
      fun _ hmAnode => ?_
    (try c0_hstraight); refine wp_ld_nr_opar hmAnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun haopOkB => ?_)
    rcases (haopArIff NodeOp.and.toUInt16 .pooled).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at haopOkB; exact haopOkB)) with ⟨haarP, haopAnd⟩
    have hapoolLe : anr.a0.toNat + anr.a1.toNat ≤
        ((⟨p, c⟩ : DagView).poolForNode l0U.toNat).size := (hapoolB haarP).1
    (try c0_hstraight); refine wp_ld_nr_a1 hmAnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hlenEqB => ?_)
    have hclenEq : cnr.a1.toNat = anr.a1.toNat + 1 := by
      have h1 : BitVec.setWidth 64 craw.a1 = BitVec.setWidth 64 araw.a1 + 1#64 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hlenEqB; exact hlenEqB)
      have htn := congrArg BitVec.toNat h1
      have haLt32 : anr.a1.toBitVec.toNat < 4294967296 := anr.a1.toBitVec.isLt
      rw [hca1, haa1, bv32_setWidth64_toNat, BitVec.toNat_add, bv32_setWidth64_toNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show anr.a1.toBitVec.toNat + 1 < 2 ^ 64 by
          show _ < 18446744073709551616; omega)] at htn
      exact htn
    (try c0_hstraight)
    refine wp_call_node_pool_base hPoolBase l0U.toNat hctx.1 rfl rfl rfl hm ?_
    let apool := (⟨p, c⟩ : DagView).poolForNode l0U.toNat
    refine wp_loop_inv (ts := [i32])
      (fun (k, ()) mL => mL = m ∧ k.toNat ≤ anr.a1.toNat ∧
        ∀ j < k.toNat,
          (match apool[anr.a0.toNat + j]?, cpool[cnr.a0.toNat + 1 + j]? with
           | some pk, some lk => dagMatchNotB ⟨p, c⟩ lk.toNat pk
           | _, _ => false) = true)
      (fun (k, ()) _ => anr.a1.toNat - k.toNat)
      (fun JL hJL => by
        c0_hfast_nogrp_nobound
        exact hJL (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
      (fun _ (k, ()) mL ⟨hmL, hkLe, hprev⟩ ih => ?_)
    subst mL
    (try c0_hstraight); refine wp_ld_nr_a1 hmAnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => by
      have hkGe : anr.a1.toNat ≤ k.toNat := by
        have := bv32_ult_false (by dsimp [Arg.val] at hkGeB; exact hkGeB)
        rwa [haa1] at this
      have hkEq : k.toNat = anr.a1.toNat := by omega
      c0_hfast_nogrp_nobound
      refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold dagTseitinNaryB; rw [hcnr, hopcU16]
      dsimp only [apool, cpool] at hprev hl0At
      simp [hcarP, hcopOr, hl0At, hanr, haarP, haopAnd, hclenEq]
      exact ⟨by omega, hkEq ▸ hprev⟩)
    have hkLt : k.toNat < anr.a1.toNat := by
      have := bv32_ult_true (by dsimp [Arg.val] at hkLtB; exact hkLtB); rwa [haa1] at this
    (try c0_hstraight); refine wp_ld_nr_a0 hmAnode rfl ?_; (try c0_hstraight)
    have haIdxLt : anr.a0.toNat + k.toNat < apool.size := by
      show anr.a0.toNat + k.toNat < ((⟨p, c⟩ : DagView).poolForNode l0U.toNat).size; omega
    refine wp_call_pool_rd_u32 hRd32 hctx l0U.toNat (anr.a0.toNat + k.toNat) hm rfl
      (sw64_add_u32_eq haa0) haIdxLt ?_
    (try c0_hstraight)
    have hcIdxLt : cnr.a0.toNat + 1 + k.toNat < cpool.size := by
      show cnr.a0.toNat + 1 + k.toNat < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size; omega
    refine wp_call_pool_rd_u32 hRd32 hctx concl.toNat (cnr.a0.toNat + 1 + k.toNat) hm rfl
      (sw64_add1_add_u32_eq hca0) hcIdxLt ?_
    let pk := apool[anr.a0.toNat + k.toNat]'haIdxLt
    let lk := cpool[cnr.a0.toNat + 1 + k.toNat]'hcIdxLt
    have hlkLtNodes : lk.toNat < p.nodes.size + c.nodesX.size := by
      have hidxEq : cnr.a0.toNat + (1 + k.toNat) = cnr.a0.toNat + 1 + k.toNat := by omega
      have hlt' : cnr.a0.toNat + (1 + k.toNat) < cpool.size := by rw [hidxEq]; exact hcIdxLt
      have hltC := hcChildLt (1 + k.toNat) (by omega) hlt'
      have hEqElem : cpool[cnr.a0.toNat + (1 + k.toNat)]'hlt' = lk := by congr 1
      rw [hEqElem] at hltC; exact Nat.lt_trans hltC hconcl
    (try c0_hstraight)
    refine wp_call_match_not hMatch lk.toNat hctx rfl rfl rfl hlkLtNodes hm ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hmnOkB => ?_)
    have hmnOk : dagMatchNotB ⟨p, c⟩ lk.toNat pk = true :=
      if_bool_eq_zero64_false (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hmnOkB; exact hmnOkB)
    have ha1Lt32 : anr.a1.toNat < 4294967296 := anr.a1.toBitVec.isLt
    have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
      change (k + 1#32).toNat = k.toNat + 1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k.toNat + 1 < 2 ^ 32 by show _ < 4294967296; omega)]
    c0_hstraight
    refine ih (k + (1 : Val i32), ()) m (by dsimp only; rw [hk1]; omega)
      ⟨rfl, by rw [hk1]; omega, fun j hj => ?_⟩
    rw [hk1] at hj
    by_cases hjk : j = k.toNat
    · subst hjk
      rw [Array.getElem?_eq_getElem haIdxLt, Array.getElem?_eq_getElem hcIdxLt]
      exact hmnOk
    · exact hprev j (by omega)
  · c0_hstraight
    refine wp_jnz_split' (fun hopcOrB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    have hopcOr : opc = 0x0042#32 :=
      of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hopcOrB; exact hopcOrB)
    have hopcU16 : UInt16.ofNat opc.toNat = StepOp.cnfOrPos.toUInt16 := by rw [hopcOr]; rfl
    (try c0_hstraight)
    refine wp_call_unwrap_not hUnwrap l0U.toNat hctx rfl rfl rfl hl0LtNodes hm fun oBv hoOk => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hoNeB => ?_)
    rcases hoOk (of_decide_eq_false
      (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hoNeB; exact hoNeB)) with
      ⟨huL0, _, hoLtNodes, hoNeId⟩
    rcases rawDagCtx_node_lookup hctx hoLtNodes with ⟨hoBnd, hoD, onr, honr⟩
    have honb := nodeRec_bounds_of_rawDagCtx hctx hoD honr; dsimp only at honb
    rcases honb with ⟨_, _, _, _, hoa0, hoa1, _, hoop, hoar, _, _, _, _, hopoolB, _, _, _⟩
    rcases raw_op_ar_iff hoop hoar with ⟨hoopArIff, _, _⟩
    let oraw := rawNodeRec in0 cert oBv.toNat
    (try c0_hstraight)
    refine wp_call_node_addr_focus hAddr oBv.toNat hctx.1 rfl rfl rfl hoBnd hm
      fun _ hmOnode => ?_
    (try c0_hstraight); refine wp_ld_nr_opar hmOnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hoopOkB => ?_)
    rcases (hoopArIff NodeOp.or.toUInt16 .pooled).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hoopOkB; exact hoopOkB)) with ⟨hoarP, hoopOr⟩
    have hopoolLe : onr.a0.toNat + onr.a1.toNat ≤
        ((⟨p, c⟩ : DagView).poolForNode oBv.toNat).size := (hopoolB hoarP).1
    (try c0_hstraight); refine wp_ld_nr_a1 hmOnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hlenEqB => ?_)
    have hclenEq : cnr.a1.toNat = onr.a1.toNat + 1 := by
      have h1 : BitVec.setWidth 64 craw.a1 = BitVec.setWidth 64 oraw.a1 + 1#64 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hlenEqB; exact hlenEqB)
      have htn := congrArg BitVec.toNat h1
      have hoLt32 : onr.a1.toBitVec.toNat < 4294967296 := onr.a1.toBitVec.isLt
      rw [hca1, hoa1, bv32_setWidth64_toNat, BitVec.toNat_add, bv32_setWidth64_toNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show onr.a1.toBitVec.toNat + 1 < 2 ^ 64 by
          show _ < 18446744073709551616; omega)] at htn
      exact htn
    (try c0_hstraight)
    refine wp_call_node_pool_base hPoolBase oBv.toNat hctx.1 rfl rfl rfl hm ?_
    let opool := (⟨p, c⟩ : DagView).poolForNode oBv.toNat
    refine wp_loop_inv (ts := [i32])
      (fun (k, ()) mL => mL = m ∧ k.toNat ≤ onr.a1.toNat ∧
        ∀ j < k.toNat,
          (match opool[onr.a0.toNat + j]?, cpool[cnr.a0.toNat + 1 + j]? with
           | some pk, some lk => lk == pk
           | _, _ => false) = true)
      (fun (k, ()) _ => onr.a1.toNat - k.toNat)
      (fun JL hJL => by
        c0_hfast_nogrp_nobound
        exact hJL (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
      (fun _ (k, ()) mL ⟨hmL, hkLe, hprev⟩ ih => ?_)
    subst mL
    (try c0_hstraight); refine wp_ld_nr_a1 hmOnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => by
      have hkGe : onr.a1.toNat ≤ k.toNat := by
        have := bv32_ult_false (by dsimp [Arg.val] at hkGeB; exact hkGeB); rwa [hoa1] at this
      have hkEq : k.toNat = onr.a1.toNat := by omega
      c0_hfast_nogrp_nobound
      refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold dagTseitinNaryB; rw [hcnr, hopcU16]
      dsimp only [opool, cpool] at hprev hl0At
      have hneAnd : (StepOp.cnfOrPos.toUInt16 == StepOp.cnfAndNeg.toUInt16) = false := rfl
      have hoNat : (UInt32.ofBitVec oBv).toNat = oBv.toNat := rfl
      simp [hcarP, hcopOr, hl0At, hneAnd, huL0, hoNeId, hoNat, honr, hoarP, hoopOr, hclenEq]
      exact ⟨by omega, hkEq ▸ hprev⟩)
    have hkLt : k.toNat < onr.a1.toNat := by
      have := bv32_ult_true (by dsimp [Arg.val] at hkLtB; exact hkLtB); rwa [hoa1] at this
    (try c0_hstraight); refine wp_ld_nr_a0 hmOnode rfl ?_; (try c0_hstraight)
    have hoIdxLt : onr.a0.toNat + k.toNat < opool.size := by
      show onr.a0.toNat + k.toNat < ((⟨p, c⟩ : DagView).poolForNode oBv.toNat).size; omega
    refine wp_call_pool_rd_u32 hRd32 hctx oBv.toNat (onr.a0.toNat + k.toNat) hm rfl
      (sw64_add_u32_eq hoa0) hoIdxLt ?_
    (try c0_hstraight)
    have hcIdxLt : cnr.a0.toNat + 1 + k.toNat < cpool.size := by
      show cnr.a0.toNat + 1 + k.toNat < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size; omega
    refine wp_call_pool_rd_u32 hRd32 hctx concl.toNat (cnr.a0.toNat + 1 + k.toNat) hm rfl
      (sw64_add1_add_u32_eq hca0) hcIdxLt ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun heqPkB => ?_)
    have heqPkU : ((cpool[cnr.a0.toNat + 1 + k.toNat]'hcIdxLt) ==
        (opool[onr.a0.toNat + k.toNat]'hoIdxLt)) = true :=
      beq_iff_eq.mpr (UInt32.toBitVec_inj.mp
        (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heqPkB; exact heqPkB)))
    have ho1Lt32 : onr.a1.toNat < 4294967296 := onr.a1.toBitVec.isLt
    have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
      change (k + 1#32).toNat = k.toNat + 1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k.toNat + 1 < 2 ^ 32 by show _ < 4294967296; omega)]
    c0_hstraight
    refine ih (k + (1 : Val i32), ()) m (by dsimp only; rw [hk1]; omega)
      ⟨rfl, by rw [hk1]; omega, fun j hj => ?_⟩
    rw [hk1] at hj
    by_cases hjk : j = k.toNat
    · subst hjk
      rw [Array.getElem?_eq_getElem hoIdxLt, Array.getElem?_eq_getElem hcIdxLt]
      exact heqPkU
    · exact hprev j (by omega)

/-! ## 5. `cpc_check_tseitin_wp` -/

private theorem wp_call_step_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} (stepOff idx : Nat) {R : Mem 64 → Prop}
    (hm : (bytes certPtr cert ⋆ R) m)
    (hstep4 : stepOff % 4 = 0)
    (hsub : aBase.val = certPtr + BitVec.ofNat 64 stepOff)
    (haIdx : aIdx.val.toNat = idx)
    (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hbnd : stepOff + 4 * (idx + 1) ≤ cert.length)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + idx)), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  refine hRd32 _ m _ X ⟨certPtr, cert, stepOff / 4, R,
    by rw [hsub]; congr 1; congr 1; omega, hfit, by rw [haIdx]; omega, hm, ?_⟩
  change wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + aIdx.val.toNat)), ())) m
  rwa [haIdx]

private theorem wp_load_fact_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (factBase : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) factBase xs ⋆ R) m)
    (ha : a.val = factBase + BitVec.ofNat 64 (4 * i))
    (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi) ?_ hk
  rw [ha]
  exact loadVal_array (t := i32) (by decide) hi hm

private theorem array_toList_len1 {α : Type} {a : Array α} (h1 : a.size = 1) :
    a.toList = [a[0]'(by omega)] := by
  cases h : a.toList with
  | nil => have := congrArg List.length h; simp [h1] at this
  | cons x xs =>
    have hlen := congrArg List.length h
    simp only [Array.length_toList, h1, List.length_cons] at hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs
    have h0 : a.toList[0]? = some x := by rw [h]; rfl
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)] at h0
    rw [Option.some.inj h0]

private theorem resolvePrems_one_inv {stepIdx : Nat} {factWs : List (BitVec 32)}
    {s : StepRec} {premTerms : List TermId} {totNodes : Nat}
    (hprems1 : s.prems.size = 1)
    (hres : rawResolvePrems? stepIdx (decodeRawFacts factWs stepIdx) s.prems.toList =
      some premTerms)
    (hfactCap : stepIdx ≤ factWs.length)
    (hfactBnd : ∀ j < stepIdx, factWs.getD j 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (factWs.getD j 0xFFFFFFFF#32).toNat < totNodes) :
    let pf := s.prems[0]'(by omega)
    ∃ hpfLt : pf.toNat < factWs.length,
      let aBv := factWs[pf.toNat]'hpfLt
      premTerms = [UInt32.ofBitVec aBv] ∧
      aBv.toNat < totNodes := by
  have h0Lt : 0 < s.prems.size := by omega
  rw [array_toList_len1 hprems1] at hres
  unfold rawResolvePrems? at hres
  by_cases hltS : (s.prems[0]'h0Lt).toNat < stepIdx
  · simp only [hltS, ↓reduceIte,
      decodeRawFacts_getElem? factWs stepIdx (s.prems[0]'h0Lt).toNat hltS] at hres
    by_cases hnone : factWs.getD (s.prems[0]'h0Lt).toNat 0xFFFFFFFF#32 = 0xFFFFFFFF#32
    · rw [hnone] at hres; simp at hres
    · simp only [hnone, ↓reduceIte, rawResolvePrems?, Option.some.injEq] at hres
      have hpfLt : (s.prems[0]'h0Lt).toNat < factWs.length := by omega
      have hgd : factWs.getD (s.prems[0]'h0Lt).toNat 0xFFFFFFFF#32 =
          factWs[(s.prems[0]'h0Lt).toNat]'hpfLt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpfLt, Option.getD_some]
      have hbnd := hfactBnd (s.prems[0]'h0Lt).toNat hltS hnone
      rw [hgd] at hres hbnd
      exact ⟨hpfLt, hres.symm, hbnd⟩
  · simp only [hltS, ↓reduceIte] at hres; cases hres

private theorem args_toList_len2 {s : StepRec} (h2 : s.args.size = 2) :
    s.args.toList = [s.args[0]'(by omega), s.args[1]'(by omega)] := by
  rcases h : s.args.toList with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · have := congrArg List.length h; simp [h2] at this
  · have := congrArg List.length h; simp [h2] at this
  · have hlen := congrArg List.length h
    simp only [Array.length_toList, h2, List.length_cons] at hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs
    have h0 : s.args.toList[0]? = some x := by rw [h]; rfl
    have h1 : s.args.toList[1]? = some y := by rw [h]; rfl
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)] at h0
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)] at h1
    rw [Option.some.inj h0, Option.some.inj h1]

private theorem unpack_tseitin_step {wfMode : WfMode}
    {in0Ptr in0Len certPtr certLen workPtr workLen stepBase pos : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff)
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms) :
    let stepOff := c.header.layout.stepOff
    let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
    p.nodes.size = p.header.nNodes.toNat ∧
    c.nodesX.size = c.header.nNodesX.toNat ∧
    p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 ∧
    s.prems.size = s.header.nPrem.toNat ∧
    s.args.size = s.header.nArg.toNat ∧
    stepOff % 4 = 0 ∧
    stepOff + 4 * c.header.stepWords.toNat ≤ cert.length ∧
    pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ c.header.stepWords.toNat ∧
    s.header.opc = UInt16.ofNat (sh.opc_flags &&& 0xFFFF#32).toNat ∧
    s.header.opc.toNat = (sh.opc_flags &&& 0xFFFF#32).toNat ∧
    s.header.concl = UInt32.ofBitVec sh.concl ∧
    s.header.nPrem = UInt32.ofBitVec sh.n_prem ∧
    s.header.nArg = UInt32.ofBitVec sh.n_arg ∧
    certPtr.toNat + cert.length < 2 ^ 64 ∧
    c.header.stepWords.toNat < 4294967296 ∧
    stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) ∧
    (∀ j (hj : j < s.prems.size),
      s.prems[j] = UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + j))) ∧
    (∀ j (hj : j < s.args.size),
      s.args[j] = UInt32.ofNat
        (u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j))) := by
  rcases hact with ⟨hctx, _, _, _, _, _, _, _, hstepLt, hsAt, hposEnc, _, _, _⟩
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, _, _, _, _, hnP, _, _, _, _, _, hnC, _, _, hcStepsSz,
    _, _, _, _, _, _, _⟩
  have hcertB := hctx.1.2.2; simp only [↓reduceIte] at hcertB
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have hb := hcertB.2.2.2.2
    rw [← (probHeader_of_splitIn0 hctx.2.1).1, ← (certHeader_of_decodeCert hctx.2.2.1).1] at hb
    exact Nat.lt_trans hb (by decide)
  have hltL : stepIdx < c.steps.toList.length := by simpa [hcStepsSz] using hstepLt
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have h1 : c.steps.toList[stepIdx]? = some s := by simpa [Array.getElem?_toList] using hsAt
    rw [List.getElem?_eq_getElem hltL] at h1
    simpa [Option.some.inj h1] using List.drop_eq_getElem_cons hltL
  rw [hdrop] at hposEnc
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEnc with
    ⟨_, _, hsPremSz, hsArgSz, hstep4, hstepBnd, hnextLe, hhdrMatch, hpremAt, hargAt, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with
    ⟨hopcU16, hopcNat, _, hconclW, hnPremW, hnArgW⟩
  have hswLt : c.header.stepWords.toNat < 4294967296 := c.header.stepWords.toBitVec.isLt
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by show 4 * pos.toNat < 18446744073709551616; omega), ptr_add_ofNat_assoc]
  exact ⟨hnP, hnC, htotN32, hsPremSz, hsArgSz, hstep4, hstepBnd, hnextLe, hopcU16, hopcNat,
    hconclW, hnPremW, hnArgW, hcertB.2.1, hswLt, hshAddr, hpremAt, hargAt⟩

private theorem tseitin_fast_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    {workPtr stepBase pos : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff)
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms)
    (hfast : s.header.opc = StepOp.cnfAndPos.toUInt16 ∧ s.header.nPrem = 1 ∧
      (s.header.nArg = 1 ∨ s.header.nArg = 2))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawTseitinStepOk p c s premTerms) → Q (r, ()) m) :
    Func.wp Γ cpc_check_tseitin_body (workPtr, stepBase, pos, ()) m Q X := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases unpack_tseitin_step hstepBase hact with
    ⟨hnP, hnC, htotN32, hsPremSz, hsArgSz, hstep4, hstepBnd, hnextLe, _, hopcNat,
     hconclW, hnPremW, hnArgW, hcertFit, hswLt, hshAddr, hpremAt, hargAt⟩
  rcases hact with ⟨hctx, _, _, hstEq, hfactLen, _, _, hfactBnd, hstepLt, _, _, _, _, hprems⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCertOnly
  have hmWsFocus := hm; focus_slice [.state, .fact] at hmWsFocus
  dsimp only [Ws.Store.get] at hmWsFocus
  let factBase := workPtr + BitVec.ofNat 64 wl.factOff
  let restMem := Ws.Rest
    (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
    ws [.state, .fact]
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) factBase ws.fact ⋆ restMem ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    dsimp only [factBase, restMem]; framecalc using hmWsFocus
  have hmFact : (array (t := i32) factBase ws.fact ⋆
      (bytes workPtr ws.state.toBytes ⋆ restMem ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    dsimp only [factBase, restMem]; framecalc using hmWsFocus
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  unfold Func.wp cpc_check_tseitin_body
  (try c0_hstraight); refine wp_load_state_0 hmSt rfl ?_; (try c0_hstraight)
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  (try c0_hstraight)
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  rw [hstIn0, hstCert]
  c0_hstraight; refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun _ => ?_)
  have hopcLo : 0x0040 ≤ s.header.opc.toNat := by rw [hfast.1]; decide
  have hopcHi : s.header.opc.toNat ≤ 0x0054 := by rw [hfast.1]; decide
  have hshOpc40 : (sh.opc_flags &&& 0xFFFF#32) = 0x0040#32 :=
    BitVec.eq_of_toNat_eq (by rw [← hopcNat, hfast.1]; rfl)
  have hshNp1 : sh.n_prem = 1#32 := by
    have := hfast.2.1; rw [hnPremW] at this; exact congrArg UInt32.toBitVec this
  have hshNa12 : sh.n_arg = 1#32 ∨ sh.n_arg = 2#32 := by
    rcases hfast.2.2 with h1 | h2
    · rw [hnArgW] at h1; exact Or.inl (congrArg UInt32.toBitVec h1)
    · rw [hnArgW] at h2; exact Or.inr (congrArg UInt32.toBitVec h2)
  refine wp_join_state (fun _ : Unit => ()) (fun _ _ => False)
    (fun _ _ _ hf => False.elim hf) (fun _ _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => ?_) (fun hneB => False.elim ((c0_ne hneB) hshOpc40))
  c0_hstraight
  refine wp_jnz_split' (fun _ => ?_) (fun hneB => False.elim ((c0_ne hneB) hshNp1))
  refine wp_join_state (fun _ : Unit => ()) (fun _ mF => mF = m)
    (fun _ _ mF hmF => ?_)
    (fun Jfast hJfast => by
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hstraight; exact hJfast () m rfl)
        (fun hne1B => by
          have hne1 : sh.n_arg ≠ 1#32 := c0_ne hne1B
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hstraight; exact hJfast () m rfl)
            (fun hne2B => False.elim ((c0_ne hne2B) (hshNa12.resolve_left hne1)))))
  subst mF
  have hpremsSz1 : s.prems.size = 1 := by rw [hsPremSz, hfast.2.1]; rfl
  have hnPrem1 : s.header.nPrem.toNat = 1 := by rw [hfast.2.1]; rfl
  have hfactCapGe : stepIdx ≤ ws.fact.length := by have := hwp.2.2.2.2.1; omega
  rcases resolvePrems_one_inv hpremsSz1 hprems hfactCapGe hfactBnd with
    ⟨hpfLtF, hptEq, haTidLtHdr⟩
  have h0Prem : 0 < s.prems.size := by omega
  have haTidLtNodes : (ws.fact[(s.prems[0]'h0Prem).toNat]'hpfLtF).toNat <
      p.nodes.size + c.nodesX.size := by rw [hnP, hnC]; exact haTidLtHdr
  (try c0_hstraight)
  refine wp_load_state_u64 48 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  rw [hstFactOff]
  (try c0_hstraight)
  refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 4) hmCertOnly hstep4 hstepBase
    (by dsimp [Arg.val]; show (pos.toNat + 4) % 18446744073709551616 = pos.toNat + 4; omega)
    hcertFit (by omega) ?_
  let prem0W := u32AtBytes cert (stepOff / 4 + (pos.toNat + 4))
  have hprem0Eq : prem0W = (s.prems[0]'h0Prem).toNat := by
    rw [hpremAt 0 h0Prem, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    dsimp [prem0W]; congr 1
  have hprem0BvN : (BitVec.ofNat 32 prem0W).toNat = prem0W := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hprem0LtF : prem0W < ws.fact.length := by rw [hprem0Eq]; exact hpfLtF
  have hfactAddr :
      (workPtr + BitVec.ofNat 64 wl.factOff) +
        (BitVec.setWidth 64 (BitVec.ofNat 32 prem0W)) * (4 : Val i64) =
      factBase + BitVec.ofNat 64 (4 * prem0W) := by
    dsimp only [factBase]; congr 1
    have hpLt32 : prem0W < 4294967296 := u32AtBytes_lt _ _
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.ofNat 32 prem0W) * 4#64).toNat = _
    rw [BitVec.toNat_mul, bv32_setWidth64_toNat, hprem0BvN, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    show prem0W * 4 % 18446744073709551616 = 4 * prem0W % 18446744073709551616; omega
  (try c0_hstraight)
  refine wp_load_fact_u32 factBase prem0W hprem0LtF hmFact hfactAddr ?_
  let aBv := ws.fact[prem0W]'hprem0LtF
  let aTid := UInt32.ofBitVec aBv
  have haBvEq : aBv = ws.fact[(s.prems[0]'h0Prem).toNat]'hpfLtF := by dsimp [aBv]; congr 1
  have hptA : premTerms = [aTid] := by rw [hptEq, ← haBvEq]
  have haBvLtNodes : aBv.toNat < p.nodes.size + c.nodesX.size := by rw [haBvEq]; exact haTidLtNodes
  refine wp_join_state (ts := [i32]) (fun cIdx : BitVec 32 => (cIdx, ()))
    (fun cIdx mC => mC = m ∧
      (s.args.toList = [UInt32.ofNat cIdx.toNat] ∨
       s.args.toList = [aTid, UInt32.ofNat cIdx.toNat]))
    (fun _ cIdx mC ⟨hmC, hargsOk⟩ => ?_)
    (fun JC hJC => by
      c0_hstraight
      refine wp_jnz_split'
        (fun hna1B => by
          have hna1 : sh.n_arg = 1#32 := c0_eq hna1B
          have hargs1 : s.args.size = 1 := by rw [hsArgSz, hnArgW, hna1]; rfl
          (try c0_hstraight)
          refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 5) hmCertOnly hstep4 hstepBase
            (by dsimp [Arg.val]; show (pos.toNat + 5) % 18446744073709551616 = pos.toNat + 5; omega)
            hcertFit (by omega) ?_
          let w5 := u32AtBytes cert (stepOff / 4 + (pos.toNat + 5))
          have hw5N : (BitVec.ofNat 32 w5).toNat = w5 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
          have ha0W : s.args[0]'(by omega) = UInt32.ofNat (BitVec.ofNat 32 w5).toNat := by
            rw [hw5N, hargAt 0 (by omega)]; dsimp only [w5, stepOff]; congr 2; omega
          c0_hstraight
          exact hJC _ m ⟨rfl, Or.inl (by rw [array_toList_len1 hargs1, ha0W])⟩)
        (fun hnaNe1B => by
          have hna2 : sh.n_arg = 2#32 := hshNa12.resolve_left (c0_ne hnaNe1B)
          have hargs2 : s.args.size = 2 := by rw [hsArgSz, hnArgW, hna2]; rfl
          (try c0_hstraight)
          refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 5) hmCertOnly hstep4 hstepBase
            (by dsimp [Arg.val]; show (pos.toNat + 5) % 18446744073709551616 = pos.toNat + 5; omega)
            hcertFit (by omega) ?_
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
            (fun hargEqB => ?_)
          let w5 := u32AtBytes cert (stepOff / 4 + (pos.toNat + 5))
          have hw5Eq : BitVec.ofNat 32 w5 = aBv := c0_bne_eq hargEqB
          have ha0W : s.args[0]'(by omega) = aTid := by
            rw [hargAt 0 (by omega)]
            have hidx : stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + 0 =
                stepOff / 4 + (pos.toNat + 5) := by omega
            rw [hidx]; dsimp [aTid]; rw [← hw5Eq]
            apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
            change (UInt32.ofNat w5).toNat = (BitVec.ofNat 32 w5).toNat
            rw [UInt32.toNat_ofNat', BitVec.toNat_ofNat]
          (try c0_hstraight)
          refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 6) hmCertOnly hstep4 hstepBase
            (by dsimp [Arg.val]; show (pos.toNat + 6) % 18446744073709551616 = pos.toNat + 6; omega)
            hcertFit (by omega) ?_
          let w6 := u32AtBytes cert (stepOff / 4 + (pos.toNat + 6))
          have hw6N : (BitVec.ofNat 32 w6).toNat = w6 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
          have ha1W : s.args[1]'(by omega) = UInt32.ofNat (BitVec.ofNat 32 w6).toNat := by
            rw [hw6N, hargAt 1 (by omega)]; dsimp only [w6, stepOff]; congr 2; omega
          c0_hstraight
          exact hJC _ m ⟨rfl, Or.inr (by rw [args_toList_len2 hargs2, ha0W, ha1W])⟩))
  subst mC
  rcases rawDagCtx_node_lookup hctx haBvLtNodes with ⟨haBnd, haD, anr, hanr⟩
  have hanb := nodeRec_bounds_of_rawDagCtx hctx haD hanr; dsimp only at hanb
  rcases hanb with ⟨_, _, _, _, haa0, haa1, _, haop, haar, _, _, _, _, hapoolB, _, _, _⟩
  rcases raw_op_ar_iff haop haar with ⟨_, haopWant, haar2Iff, haar3Iff⟩
  let araw := rawNodeRec in0 cert aBv.toNat
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr aBv.toNat hctx.1 rfl rfl rfl haBnd hmDag
    fun _ hmAnode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmAnode rfl ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmAnode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun haopAndB => ?_)
  have haopAnd : anr.op = NodeOp.and.toUInt16 := (haopWant 0x0009#32 (by decide)).mp
    (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at haopAndB; exact haopAndB))
  c0_hstraight
  refine wp_jnz_split' (fun haar2B => ?_) (fun _ => ?_)
  · have haar2 : anr.ar = .inline2 := haar2Iff.mp
      (of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at haar2B; exact haar2B))
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcLt2B => ?_)
    have hcLt2 : cIdx.toNat < 2 := arg_ule32_false hcLt2B
    refine wp_join_state (ts := [i32]) (fun ch : BitVec 32 => (ch, ()))
      (fun ch mCh => mCh = m ∧ ch = (if cIdx.toNat = 0 then anr.a0 else anr.a1).toBitVec)
      (fun _ ch mCh ⟨hmCh, hchEq⟩ => by
        subst mCh
        refine wp_ret_ternary fun _ hJT => ?_
        c0_hstraight
        refine wp_jnz_split'
          (fun hchConclB => by
            have hchConcl : (if cIdx.toNat = 0 then anr.a0 else anr.a1) = s.header.concl := by
              have h1 : ch = sh.concl :=
                of_decide_eq_true
                  (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hchConclB; exact hchConclB)
              rw [hchEq] at h1; rw [hconclW]; exact UInt32.toBitVec_inj.mp h1
            c0_hstraight
            refine hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => ⟨hopcLo, hopcHi, Or.inl ⟨hfast.1,
              aTid, cIdx.toNat, hptA, hargsOk, ?_⟩⟩)
            change match (⟨p, c⟩ : DagView).nodeRec? aBv.toNat with
              | some anr => _
              | none => False
            rw [hanr]; exact ⟨haopAnd, Or.inl ⟨haar2, hcLt2, hchConcl⟩⟩)
          (fun _ => by c0_hstraight; exact hJT 0#64 herr0))
      (fun JCh hJCh => by
        c0_hstraight
        refine wp_jnz_split'
          (fun hc0B => by
            have hc0 : cIdx.toNat = 0 := by
              have h1 : cIdx = 0#32 :=
                of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hc0B; exact hc0B)
              rw [h1]; rfl
            (try c0_hstraight); refine wp_ld_nr_a0 hmAnode rfl ?_; c0_hstraight
            exact hJCh _ m ⟨rfl, by simp [hc0, haa0]⟩)
          (fun hcNe0B => by
            have hcNe0 : cIdx.toNat ≠ 0 := fun h0 =>
              (of_decide_eq_false
                (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hcNe0B; exact hcNe0B))
                (BitVec.eq_of_toNat_eq h0)
            (try c0_hstraight); refine wp_ld_nr_a1 hmAnode rfl ?_; c0_hstraight
            exact hJCh _ m ⟨rfl, by simp [hcNe0, haa1]⟩))
  · c0_hstraight
    refine wp_jnz_split' (fun haar3B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    have haar3 : anr.ar = .pooled := haar3Iff.mp
      (of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at haar3B; exact haar3B))
    have hapoolLe : anr.a0.toNat + anr.a1.toNat ≤
        ((⟨p, c⟩ : DagView).poolForNode aBv.toNat).size := (hapoolB haar3).1
    (try c0_hstraight); refine wp_ld_nr_a1 hmAnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcLtA1B => ?_)
    have hcLtA1 : cIdx.toNat < anr.a1.toNat := by
      have := arg_ule32_false hcLtA1B; rwa [haa1] at this
    (try c0_hstraight)
    refine wp_call_node_pool_base hPoolBase aBv.toNat hctx.1 rfl rfl rfl hmDag ?_
    refine wp_ret_ternary fun _ hJT => ?_
    (try c0_hstraight); refine wp_ld_nr_a0 hmAnode rfl ?_; (try c0_hstraight)
    let apool := (⟨p, c⟩ : DagView).poolForNode aBv.toNat
    have haIdxLt : anr.a0.toNat + cIdx.toNat < apool.size := by
      show anr.a0.toNat + cIdx.toNat < ((⟨p, c⟩ : DagView).poolForNode aBv.toNat).size; omega
    refine wp_call_pool_rd_u32 hRd32 hctx aBv.toNat (anr.a0.toNat + cIdx.toNat) hmDag rfl
      (sw64_add_u32_eq haa0) haIdxLt ?_
    c0_hstraight
    refine wp_jnz_split'
      (fun hchConclB => by
        have hchConcl : apool[anr.a0.toNat + cIdx.toNat]'haIdxLt = s.header.concl := by
          have h1 : (apool[anr.a0.toNat + cIdx.toNat]'haIdxLt).toBitVec = sh.concl :=
            of_decide_eq_true
              (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hchConclB; exact hchConclB)
          rw [hconclW]; exact UInt32.toBitVec_inj.mp h1
        c0_hstraight
        refine hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => ⟨hopcLo, hopcHi, Or.inl ⟨hfast.1,
          aTid, cIdx.toNat, hptA, hargsOk, ?_⟩⟩)
        change match (⟨p, c⟩ : DagView).nodeRec? aBv.toNat with
          | some anr => _
          | none => False
        rw [hanr]
        refine ⟨haopAnd, Or.inr ⟨haar3, hcLtA1, ?_⟩⟩
        change apool[anr.a0.toNat + cIdx.toNat]? = some s.header.concl
        rw [Array.getElem?_eq_getElem haIdxLt, hchConcl])
      (fun _ => by c0_hstraight; exact hJT 0#64 herr0)

private theorem tseitin_clausal_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (h2Lit : Γ.Has "cpc_check_tseitin_2lit" cpcCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "cpc_check_tseitin_3lit" cpcCheckTseitin3LitSpec)
    (hNary : Γ.Has "cpc_check_tseitin_nary" cpcCheckTseitinNarySpec)
    {workPtr stepBase pos : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff)
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms)
    (hnofast : ¬ (s.header.opc = StepOp.cnfAndPos.toUInt16 ∧ s.header.nPrem = 1 ∧
      (s.header.nArg = 1 ∨ s.header.nArg = 2)))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawTseitinStepOk p c s premTerms) → Q (r, ()) m) :
    Func.wp Γ cpc_check_tseitin_body (workPtr, stepBase, pos, ()) m Q X := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases unpack_tseitin_step hstepBase hact with
    ⟨hnP, hnC, _, _, _, _, hstepBnd, hnextLe, hopcU16, hopcNat,
     hconclW, hnPremW, hnArgW, _, hswLt, hshAddr, _, _⟩
  rcases hact with ⟨hctx, _, _, hstEq, _, _, _, _, _, _, _, _, hconclLtHdr, _⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh :=
    bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCertOnly
  have hmWsFocus := hm
  focus_slice [.state] at hmWsFocus
  dsimp only [Ws.Store.get] at hmWsFocus
  let restMem := Ws.Rest
    (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens ws [.state]
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    dsimp only [restMem]; framecalc using hmWsFocus
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  unfold Func.wp cpc_check_tseitin_body
  (try c0_hstraight)
  refine wp_load_state_0 hmSt rfl ?_; (try c0_hstraight)
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  (try c0_hstraight)
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  rw [hstIn0, hstCert]
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hge40B => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hle54B => ?_)
  have hopcLo : 0x0040 ≤ s.header.opc.toNat := by
    have := bv32_ult_false (by dsimp [Arg.val] at hge40B; exact hge40B); rwa [hopcNat]
  have hopcHi : s.header.opc.toNat ≤ 0x0054 := by
    have := bv32_ult_false (by dsimp [Arg.val] at hle54B; exact hle54B); rwa [hopcNat]
  have hopc16 : (sh.opc_flags &&& (65535 : BitVec 32)).toNat < 2 ^ 16 := by
    change (sh.opc_flags &&& 0xFFFF#32).toNat < 2 ^ 16; rw [← hopcNat]; omega
  have hopcW' : UInt16.ofNat (sh.opc_flags &&& (65535 : BitVec 32)).toNat = s.header.opc :=
    hopcU16.symm
  have hconclLtNodes : sh.concl.toNat < p.nodes.size + c.nodesX.size := by
    rw [hnP, hnC]; rw [hconclW] at hconclLtHdr; exact hconclLtHdr
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
    (fun _ _ m' hm' => ?_)
    (fun Jclausal hJclausal => by
      c0_hstraight
      refine wp_jnz_split' (fun hopcB => ?_) (fun _ => by c0_hstraight; exact hJclausal () m rfl)
      have hopcA : s.header.opc = StepOp.cnfAndPos.toUInt16 := by
        have h1 : (sh.opc_flags &&& 0xFFFF#32) = 0x0040#32 :=
          of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hopcB; exact hopcB)
        rw [hopcU16, h1]; rfl
      c0_hstraight
      refine wp_jnz_split' (fun hnpB => ?_) (fun _ => by c0_hstraight; exact hJclausal () m rfl)
      have hnp1 : s.header.nPrem = 1 := by
        have h1 : sh.n_prem = 1#32 :=
          of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hnpB; exact hnpB)
        rw [hnPremW, h1]; rfl
      refine wp_join_state (fun _ : Unit => ()) (fun _ _ => False)
        (fun _ _ _ hf => False.elim hf)
        (fun _ _ => by
          c0_hstraight
          refine wp_jnz_split'
            (fun hna1B => by
              have hna1 : s.header.nArg = 1 := by
                have h1 : sh.n_arg = 1#32 :=
                  of_decide_eq_true
                    (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hna1B; exact hna1B)
                rw [hnArgW, h1]; rfl
              exact False.elim (hnofast ⟨hopcA, hnp1, Or.inl hna1⟩))
            (fun _ => by
              c0_hstraight
              refine wp_jnz_split'
                (fun hna2B => by
                  have hna2 : s.header.nArg = 2 := by
                    have h1 : sh.n_arg = 2#32 :=
                      of_decide_eq_true
                        (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hna2B; exact hna2B)
                    rw [hnArgW, h1]; rfl
                  exact False.elim (hnofast ⟨hopcA, hnp1, Or.inr hna2⟩))
                (fun _ => by c0_hstraight; exact hJclausal () m rfl))))
  subst m'
  rcases rawDagCtx_node_lookup hctx hconclLtNodes with ⟨hcBnd, hcD, cnr, hcnr⟩
  have hcnb := nodeRec_bounds_of_rawDagCtx hctx hcD hcnr; dsimp only at hcnb
  rcases hcnb with ⟨_, _, _, _, hca0, hca1, _, hcop, hcar, _, _, _, hcin2B, hcpoolB, _, _, _⟩
  rcases raw_op_ar_iff hcop hcar with ⟨_, hcopWant, hcar2Iff, hcar3Iff⟩
  let craw := rawNodeRec in0 cert sh.concl.toNat
  have hcnrAt : (⟨p, c⟩ : DagView).nodeRec? s.header.concl.toNat = some cnr := by rwa [hconclW]
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr sh.concl.toNat hctx.1 rfl rfl rfl hcBnd hmDag
    fun _ hmCnode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmCnode rfl ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmCnode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcopOrB => ?_)
  have hcopOr : cnr.op = NodeOp.or.toUInt16 := (hcopWant 0x000A#32 (by decide)).mp
    (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hcopOrB; exact hcopOrB))
  c0_hstraight
  refine wp_jnz_split' (fun hcar2B => ?_) (fun _ => ?_)
  · have hcar2 : cnr.ar = .inline2 := hcar2Iff.mp
      (of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hcar2B; exact hcar2B))
    have hl01Lt : cnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
        cnr.a1.toNat < p.nodes.size + c.nodesX.size := by
      rcases hcin2B hcar2 with hdt | ⟨_, h0, h1⟩
      · exfalso; have h := hdt.1; rw [hcopOr] at h; cases h
      · exact ⟨Nat.lt_trans h0 hconclLtNodes, Nat.lt_trans h1 hconclLtNodes⟩
    (try c0_hstraight); refine wp_ld_nr_a0 hmCnode rfl ?_
    (try c0_hstraight); refine wp_ld_nr_a1 hmCnode rfl ?_; (try c0_hstraight)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply h2Lit
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctx, by rw [hca0]; exact hl01Lt.1, by rw [hca1]; exact hl01Lt.2, hopc16, hmDag,
      fun r2 _ hr2Ok => ?_⟩
    c0_hstraight
    refine wp_jnz_split'
      (fun hr21B => by
        have hr21 : r2 = 1#64 :=
          of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hr21B; exact hr21B)
        have h2ok := hr2Ok hr21; rw [hopcW', hca0, hca1] at h2ok
        c0_hfast_nogrp_nobound
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inl ⟨hcar2, Or.inl h2ok⟩⟩⟩)
      (fun _ => ?_)
    rcases rawDagCtx_node_lookup hctx hl01Lt.2 with ⟨hrBnd, hrD, rnr, hrnr⟩
    have hrnb := nodeRec_bounds_of_rawDagCtx hctx hrD hrnr; dsimp only at hrnb
    rcases hrnb with ⟨_, _, _, _, hra0, hra1, _, hrop, hrar, _, _, _, hrin2B, _, _, _, _⟩
    rcases raw_op_ar_iff hrop hrar with ⟨hropArIff, _, _⟩
    (try c0_hstraight)
    refine wp_call_node_addr_focus hAddr cnr.a1.toNat hctx.1 rfl rfl
      (by dsimp [Arg.val]; rw [hca1]; rfl) hrBnd hmDag fun _ hmRnode => ?_
    (try c0_hstraight); refine wp_ld_nr_opar hmRnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun hropOrB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    rcases (hropArIff NodeOp.or.toUInt16 .inline2).mp
      (of_decide_eq_true
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hropOrB; exact hropOrB)) with
      ⟨hrar2, hropOr⟩
    have hr01Lt : rnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
        rnr.a1.toNat < p.nodes.size + c.nodesX.size := by
      rcases hrin2B hrar2 with hdt | ⟨_, h0, h1⟩
      · exfalso; have h := hdt.1; rw [hropOr] at h; cases h
      · exact ⟨Nat.lt_trans h0 hl01Lt.2, Nat.lt_trans h1 hl01Lt.2⟩
    (try c0_hstraight); refine wp_ld_nr_a0 hmRnode rfl ?_
    (try c0_hstraight); refine wp_ld_nr_a1 hmRnode rfl ?_; (try c0_hstraight)
    rcases pack_u32_pair_props rnr.a0.toBitVec rnr.a1.toBitVec with ⟨hpkLo, hpkHi, _⟩
    change BitVec.setWidth 32
      (BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32) =
      rnr.a0.toBitVec at hpkLo
    change BitVec.setWidth 32
      ((BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32) >>> 32) =
      rnr.a1.toBitVec at hpkHi
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hca0, hra0, hra1]; apply h3Lit
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctx, hl01Lt.1, ?_, ?_, hopc16, hmDag, fun r3 hr301 hr3Ok => ?_⟩
    · change (BitVec.setWidth 32
        (BitVec.setWidth 64 rnr.a0.toBitVec |||
          BitVec.setWidth 64 rnr.a1.toBitVec <<< 32)).toNat < _
      rw [hpkLo]; exact hr01Lt.1
    · change (BitVec.setWidth 32
        ((BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32) >>>
          32)).toNat < _
      rw [hpkHi]; exact hr01Lt.2
    · c0_hfast_nogrp_nobound
      refine hQ r3 hr301 fun hr31 => ?_
      have h3ok := hr3Ok hr31
      change dagTseitin3LitB ⟨p, c⟩ _ cnr.a0
        (UInt32.ofBitVec (BitVec.setWidth 32
          (BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32)))
        (UInt32.ofBitVec (BitVec.setWidth 32
          ((BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32) >>>
            32))) = true at h3ok
      rw [hopcW', hpkLo, hpkHi] at h3ok
      exact ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr,
        Or.inl ⟨hcar2, Or.inr ⟨rnr, hrnr, hrar2, hropOr, h3ok⟩⟩⟩⟩
  · c0_hstraight
    refine wp_jnz_split' (fun hcar3B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    have hcar3 : cnr.ar = .pooled := hcar3Iff.mp
      (of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hcar3B; exact hcar3B))
    rcases hcpoolB hcar3 with ⟨hcpoolLe, hdtU | ⟨_, _, hcChLt⟩⟩
    · exfalso; have h := hdtU.1; rw [hcopOr] at h; cases h
    let cpool := (⟨p, c⟩ : DagView).poolForNode sh.concl.toNat
    have hcpoolEq : (⟨p, c⟩ : DagView).poolForNode s.header.concl.toNat = cpool := by
      rw [hconclW]; rfl
    have hca0Lt32 : cnr.a0.toBitVec.toNat < 4294967296 := cnr.a0.toBitVec.isLt
    (try c0_hstraight)
    refine wp_call_node_pool_base hPoolBase sh.concl.toNat hctx.1 rfl rfl rfl hmDag ?_
    (try c0_hstraight); refine wp_ld_nr_a0 hmCnode rfl ?_
    (try c0_hstraight); refine wp_ld_nr_a1 hmCnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun hclen2B => ?_) (fun _ => ?_)
    · have hclen2 : cnr.a1 = 2 := UInt32.toBitVec_inj.mp (by
        rw [← hca1]
        exact of_decide_eq_true
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hclen2B; exact hclen2B))
      have hlen2N : cnr.a1.toNat = 2 := by rw [hclen2]; rfl
      have h0L : cnr.a0.toNat < cpool.size := by
        show cnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have h1L : cnr.a0.toNat + 1 < cpool.size := by
        show cnr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have hi0N : (BitVec.setWidth 64 craw.a0).toNat = cnr.a0.toNat := by
        rw [hca0, bv32_setWidth64_toNat]; rfl
      (try c0_hstraight)
      refine wp_call_pool_rd_u32 hRd32 hctx sh.concl.toNat cnr.a0.toNat hmDag rfl hi0N h0L ?_
      (try c0_hstraight)
      refine wp_call_pool_rd_u32 hRd32 hctx sh.concl.toNat (cnr.a0.toNat + 1) hmDag rfl
        (sw64_add_imm_eq 1 hca0 (by decide)) h1L ?_
      let l0U := cpool[cnr.a0.toNat]'h0L
      let l1U := cpool[cnr.a0.toNat + 1]'h1L
      have hl0Lt : l0U.toNat < p.nodes.size + c.nodesX.size := by
        have h0' : cnr.a0.toNat + 0 < cpool.size := by omega
        have h1 := hcChLt 0 (by omega) h0'
        have hEq : cpool[cnr.a0.toNat + 0]'h0' = l0U := by congr 1
        rw [hEq] at h1; exact Nat.lt_trans h1 hconclLtNodes
      have hl1Lt : l1U.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans (hcChLt 1 (by omega) h1L) hconclLtNodes
      (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply h2Lit
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
        hctx, hl0Lt, hl1Lt, hopc16, hmDag, fun r2 hr201 hr2Ok => ?_⟩
      c0_hfast_nogrp_nobound
      refine hQ r2 hr201 fun hr21 => ?_
      have h2ok := hr2Ok hr21; rw [hopcW'] at h2ok
      refine ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inr ⟨hcar3, Or.inl ⟨hclen2,
        l0U, l1U, ?_, ?_, h2ok⟩⟩⟩⟩
      · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h0L
      · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h1L
    · refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
        (fun _ _ m' hm' => by
          subst m'
          (try c0_hstraight)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNary
          refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
            hctx, hconclLtNodes, hopc16, hmDag, fun rn hrn01 hrnOk => ?_⟩
          c0_hfast_nogrp_nobound
          refine hQ rn hrn01 fun hrn1 => ?_
          have hnok := hrnOk hrn1; rw [hopcW'] at hnok
          have hnok' : dagTseitinNaryB ⟨p, c⟩ s.header.opc s.header.concl.toNat = true := by
            rwa [hconclW]
          exact ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr,
            Or.inr ⟨hcar3, Or.inr (Or.inr hnok')⟩⟩⟩)
        (fun Jnary hJnary => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun hclen3B => ?_) (fun _ => by c0_hstraight; exact hJnary () m rfl)
      have hclen3 : cnr.a1 = 3 := UInt32.toBitVec_inj.mp (by
        rw [← hca1]
        exact of_decide_eq_true
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hclen3B; exact hclen3B))
      have hlen3N : cnr.a1.toNat = 3 := by rw [hclen3]; rfl
      have h0L : cnr.a0.toNat < cpool.size := by
        show cnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have h1L : cnr.a0.toNat + 1 < cpool.size := by
        show cnr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have h2L : cnr.a0.toNat + 2 < cpool.size := by
        show cnr.a0.toNat + 2 < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have hi0N : (BitVec.setWidth 64 craw.a0).toNat = cnr.a0.toNat := by
        rw [hca0, bv32_setWidth64_toNat]; rfl
      (try c0_hstraight)
      refine wp_call_pool_rd_u32 hRd32 hctx sh.concl.toNat cnr.a0.toNat hmDag rfl hi0N h0L ?_
      (try c0_hstraight)
      refine wp_call_pool_rd_u32 hRd32 hctx sh.concl.toNat (cnr.a0.toNat + 1) hmDag rfl
        (sw64_add_imm_eq 1 hca0 (by decide)) h1L ?_
      (try c0_hstraight)
      refine wp_call_pool_rd_u32 hRd32 hctx sh.concl.toNat (cnr.a0.toNat + 2) hmDag rfl
        (sw64_add_imm_eq 2 hca0 (by decide)) h2L ?_
      let l0U := cpool[cnr.a0.toNat]'h0L
      let l1U := cpool[cnr.a0.toNat + 1]'h1L
      let l2U := cpool[cnr.a0.toNat + 2]'h2L
      have hl0Lt : l0U.toNat < p.nodes.size + c.nodesX.size := by
        have h0' : cnr.a0.toNat + 0 < cpool.size := by omega
        have h1 := hcChLt 0 (by omega) h0'
        have hEq : cpool[cnr.a0.toNat + 0]'h0' = l0U := by congr 1
        rw [hEq] at h1; exact Nat.lt_trans h1 hconclLtNodes
      have hl1Lt : l1U.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans (hcChLt 1 (by omega) h1L) hconclLtNodes
      have hl2Lt : l2U.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans (hcChLt 2 (by omega) h2L) hconclLtNodes
      rcases pack_u32_pair_props l1U.toBitVec l2U.toBitVec with ⟨hpkLo, hpkHi, _⟩
      change BitVec.setWidth 32
        (BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32) =
        l1U.toBitVec at hpkLo
      change BitVec.setWidth 32
        ((BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32) >>> 32) =
        l2U.toBitVec at hpkHi
      (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply h3Lit
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
        hctx, hl0Lt, ?_, ?_, hopc16, hmDag, fun r3 _ hr3Ok => ?_⟩
      · change (BitVec.setWidth 32
          (BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32)).toNat < _
        rw [hpkLo]; exact hl1Lt
      · change (BitVec.setWidth 32
          ((BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32) >>>
            32)).toNat < _
        rw [hpkHi]; exact hl2Lt
      · c0_hstraight
        refine wp_jnz_split'
          (fun hr31B => by
            have hr31 : r3 = 1#64 :=
              of_decide_eq_true
                (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hr31B; exact hr31B)
            have h3ok := hr3Ok hr31
            change dagTseitin3LitB ⟨p, c⟩ _ l0U
              (UInt32.ofBitVec (BitVec.setWidth 32
                (BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32)))
              (UInt32.ofBitVec (BitVec.setWidth 32
                ((BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32) >>>
                  32))) = true at h3ok
            rw [hopcW', hpkLo, hpkHi] at h3ok
            c0_hfast_nogrp_nobound
            refine hQ 1#64 (Or.inr rfl) fun _ =>
              ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inr ⟨hcar3,
                Or.inr (Or.inl ⟨hclen3, l0U, l1U, l2U, ?_, ?_, ?_, h3ok⟩)⟩⟩⟩
            · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h0L
            · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h1L
            · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h2L)
          (fun _ => by c0_hstraight; exact hJnary () m rfl)

public theorem cpc_check_tseitin_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (h2Lit : Γ.Has "cpc_check_tseitin_2lit" cpcCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "cpc_check_tseitin_3lit" cpcCheckTseitin3LitSpec)
    (hNary : Γ.Has "cpc_check_tseitin_nary" cpcCheckTseitinNarySpec) :
    ∀ xs m Q X, cpcCheckTseitinSpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F,
     hstepBase, hact, hm, hQ⟩
  by_cases hfast : s.header.opc = StepOp.cnfAndPos.toUInt16 ∧ s.header.nPrem = 1 ∧
      (s.header.nArg = 1 ∨ s.header.nArg = 2)
  · exact tseitin_fast_wp Γ hRd32 hAddr hPoolBase hstepBase hact hfast hm hQ
  · exact tseitin_clausal_wp Γ hRd32 hAddr hPoolBase h2Lit h3Lit hNary hstepBase hact hfast hm hQ

#assert_std3 cpc_check_tseitin_3lit_wp
#assert_std3 cpc_check_tseitin_nary_wp
#assert_std3 cpc_check_tseitin_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

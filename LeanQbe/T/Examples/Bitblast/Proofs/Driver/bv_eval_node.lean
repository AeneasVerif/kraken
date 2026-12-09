/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_node
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_ops_core
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_ops_shift_mul
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_ops_div_cpop
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_beq
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Src.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Driver0Helpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `bv_eval_node` (`Proofs.Driver.bv_eval_node`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_eval_node` against `bvEvalNodeSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Driver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

open scoped LeanQbe.T.C0Grind

/-! ## 1. Pure Boolean `ParsedBVP1` & Call Helpers (`BCONST`, `BNOT`, `GATE_*`, `ITE`) -/

private theorem drv_read_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec) {p : BitVec 64} {progBytes : List UInt8}
    {idxNat : Nat} {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i32] → Expr Val Cont rs}
    (hfit : p.toNat + progBytes.length < 2 ^ 64)
    (hidx : (vals args).2.1.toNat = idxNat ∧ 4 * ((vals args).2.1.toNat + 1) ≤ progBytes.length)
    (hm : m =*> bytes p progBytes)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32At progBytes idxNat), ())) m)
    (hp : (vals args).1 = p := by rfl) :
    wp Γ Q X (.call "bv_read_u32" args k) m := by
  subst hp; obtain ⟨R', hm'⟩ := hm; rw [← hidx.1] at hk
  exact wp_call_of_spec args k (hRead _ _ _ _ ⟨progBytes, R', hfit, hidx.2, hm', hk⟩)

private abbrev blastAigRest (cfg : BVWorkspaceCfg) (progPtr : BitVec 64) (progBytes : List UInt8)
    (atomBases sliceOffs litsPool : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes progPtr progBytes ⋆
  array (t := i32) (cfg.work_base + 128) atomBases ⋆
  region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
    (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
  array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) sliceOffs ⋆
  region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
    (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
  array (t := i32) cfg.lits_ptr litsPool ⋆
  region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
    (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ R

private theorem drv1_aig_focus {hp : BitVec 64} {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {progPtr : BitVec 64} {progBytes : List UInt8}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (haig : hdr.aig_ptr = cfg.aig_ptr) (hht : hdr.ht_ptr = cfg.ht_ptr)
    (hm : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr ab so aw ht lp ⋆ R) m) :
    (bvHdrMem hp hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      blastAigRest cfg progPtr progBytes ab so lp R) m := by
  rw [haig, hht]; unfold bvBlastMemAt at hm; unfold blastAigRest; exact sep_ac hm

private theorem drv1_aig_unfocus {hp : BitVec 64} {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {progPtr : BitVec 64} {progBytes : List UInt8}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (haig : hdr.aig_ptr = cfg.aig_ptr) (hht : hdr.ht_ptr = cfg.ht_ptr)
    (hm : (bvHdrMem hp hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      blastAigRest cfg progPtr progBytes ab so lp R) m) :
    (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr ab so aw ht lp ⋆ R) m := by
  rw [haig, hht] at hm; unfold blastAigRest at hm; unfold bvBlastMemAt; exact sep_ac hm

private theorem parsed_node_bconst {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {k : Nat}
    (hp : ParsedBVP1 bs vars cwords nodes prog) (hk : k < u32At bs 3)
    (hop : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k) = opBConst) :
    let nw0 := nodesOff (u32At bs 2) (u32At bs 4)
    let a := u32At bs (nw0 + 5 * k + 2)
    a < 2 ∧ nodes.get? k = some (.bool (.const (Nat.beq a 1))) := by
  have hval := hp.valid.nodes_ok k hk
  have hw1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1 := by
    by_cases h : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1
    · exact h
    · rw [validNodeAt_w_ne1 (by rw [hop]; unfold opAshr opBConst; decide)
        (by rw [hop]; unfold opBConst; decide) h] at hval
      cases hval
  rw [validNodeAt_bconst hop hw1] at hval
  simp only [decide_eq_true_eq] at hval
  obtain ⟨nd, hget, hdec, _⟩ := hp.nodes_step k hk
  simp only [decodeNode, hop, hw1, opBConst, nat_blt_eq_decide, nat_beq_eq_decide, hval] at hdec
  injection hdec with heq; subst heq; exact ⟨hval, hget⟩

private theorem parsed_node_bnot {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {k : Nat}
    (hp : ParsedBVP1 bs vars cwords nodes prog) (hk : k < u32At bs 3)
    (hop : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k) = opBNot) :
    let nw0 := nodesOff (u32At bs 2) (u32At bs 4)
    let a := u32At bs (nw0 + 5 * k + 2)
    a < k ∧ opEq ≤ u32At bs (nw0 + 5 * a) ∧
    ∃ ea : BVLogicalExpr,
      nodes.get? a = some (.bool ea) ∧ nodes.get? k = some (.bool (.not ea)) := by
  have hval := hp.valid.nodes_ok k hk
  have hw1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1 := by
    by_cases h : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1
    · exact h
    · rw [validNodeAt_w_ne1 (by rw [hop]; unfold opAshr opBNot; decide)
        (by rw [hop]; unfold opBNot; decide) h] at hval
      cases hval
  rw [validNodeAt_bnot hop hw1] at hval; dsimp only at hval
  split at hval
  · cases hval
  · rename_i hge
    generalize ha_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 2) = a
    generalize hb_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 3) = b
    generalize hc_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 4) = c
    rw [ha_eq] at hge hval
    have ha : a < k := by c0_grind
    simp only [decide_eq_true_eq] at hval
    obtain ⟨nda, hga, _, _, hbo⟩ := hp.nodes_step a (by c0_grind)
    obtain ⟨ea, rfl⟩ := hbo hval
    obtain ⟨nd, hget, hdec, _⟩ := hp.nodes_step k hk
    rw [hop, hw1, ha_eq, hb_eq, hc_eq] at hdec
    simp only [decodeNode, opBNot, nat_blt_eq_decide, nat_beq_eq_decide, hga] at hdec
    injection hdec with heq; subst heq; subst ha_eq
    exact ⟨ha, hval, ea, hga, hget⟩

private theorem parsed_node_gate {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {k opCode : Nat} {gt : Gate}
    (hp : ParsedBVP1 bs vars cwords nodes prog) (hk : k < u32At bs 3)
    (hop : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k) = opCode)
    (hcode : (opCode = opGateAnd ∧ gt = .and) ∨ (opCode = opGateXor ∧ gt = .xor) ∨
      (opCode = opGateBeq ∧ gt = .beq) ∨ (opCode = opGateOr ∧ gt = .or)) :
    let nw0 := nodesOff (u32At bs 2) (u32At bs 4)
    let a := u32At bs (nw0 + 5 * k + 2)
    let b := u32At bs (nw0 + 5 * k + 3)
    a < k ∧ b < k ∧ ∃ ea eb : BVLogicalExpr,
      nodes.get? a = some (.bool ea) ∧ nodes.get? b = some (.bool eb) ∧
      nodes.get? k = some (.bool (.gate gt ea eb)) := by
  have hgt : opBNot < u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k) := by
    rw [hop]; rcases hcode with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hle : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k) ≤ opGateOr := by
    rw [hop]; rcases hcode with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hval := hp.valid.nodes_ok k hk
  have hw1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1 := by
    by_cases h : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1
    · exact h
    · rw [validNodeAt_w_ne1 (by unfold opAshr opBNot at *; c0_grind)
        (by unfold opGateOr at *; c0_grind) h] at hval
      cases hval
  rw [validNodeAt_gate hgt hle hw1] at hval; dsimp only at hval
  split at hval
  · cases hval
  · rename_i hor
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hor
    simp only [decide_eq_true_eq] at hval
    generalize ha_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 2) = a
    generalize hb_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 3) = b
    generalize hc_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 4) = c
    rw [ha_eq, hb_eq] at hor hval
    obtain ⟨nda, hga, _, _, hboa⟩ := hp.nodes_step a (by c0_grind)
    obtain ⟨ea, rfl⟩ := hboa hval.1
    obtain ⟨ndb, hgb, _, _, hbob⟩ := hp.nodes_step b (by c0_grind)
    obtain ⟨eb, rfl⟩ := hbob hval.2
    obtain ⟨nd, hget, hdec, _⟩ := hp.nodes_step k hk
    rw [hop, hw1, ha_eq, hb_eq, hc_eq] at hdec
    have hgt_dec : decodeNode vars cwords nodes opCode 1 a b c = some (.bool (.gate gt ea eb)) := by
      rcases hcode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [decodeNode, mkGateNode, opGateAnd, opGateXor, opGateBeq, opGateOr,
          nat_blt_eq_decide, hga, hgb]
    rw [hgt_dec] at hdec; injection hdec with heq; subst heq ha_eq hb_eq
    exact ⟨hor.1, hor.2, ea, eb, hga, hgb, hget⟩

private theorem parsed_node_ite {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {k : Nat}
    (hp : ParsedBVP1 bs vars cwords nodes prog) (hk : k < u32At bs 3)
    (hop : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k) = opIte) :
    let nw0 := nodesOff (u32At bs 2) (u32At bs 4)
    let a := u32At bs (nw0 + 5 * k + 2)
    let b := u32At bs (nw0 + 5 * k + 3)
    let c := u32At bs (nw0 + 5 * k + 4)
    a < k ∧ b < k ∧ c < k ∧
    ∃ ea eb ec : BVLogicalExpr,
      nodes.get? a = some (.bool ea) ∧ nodes.get? b = some (.bool eb) ∧
      nodes.get? c = some (.bool ec) ∧ nodes.get? k = some (.bool (.ite ea eb ec)) := by
  have hval := hp.valid.nodes_ok k hk
  have hw1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1 := by
    by_cases h : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1
    · exact h
    · rw [validNodeAt_w_ne1 (by rw [hop]; unfold opAshr opIte; decide)
        (by rw [hop]; unfold opIte; decide) h] at hval
      cases hval
  rw [validNodeAt_ite (by rw [hop]; unfold opGateOr opIte; decide)
    (by rw [hop]; unfold opIte; decide) hw1] at hval; dsimp only at hval
  split at hval
  · cases hval
  · rename_i hor
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hor
    simp only [decide_eq_true_eq] at hval
    generalize ha_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 2) = a
    generalize hb_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 3) = b
    generalize hc_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 4) = c
    rw [ha_eq, hb_eq, hc_eq] at hor hval
    obtain ⟨nda, hga, _, _, hboa⟩ := hp.nodes_step a (by c0_grind)
    obtain ⟨ea, rfl⟩ := hboa hval.1
    obtain ⟨ndb, hgb, _, _, hbob⟩ := hp.nodes_step b (by c0_grind)
    obtain ⟨eb, rfl⟩ := hbob hval.2.1
    obtain ⟨ndc, hgc, _, _, hboc⟩ := hp.nodes_step c (by c0_grind)
    obtain ⟨ec, rfl⟩ := hboc hval.2.2
    obtain ⟨nd, hget, hdec, _⟩ := hp.nodes_step k hk
    rw [hop, hw1, ha_eq, hb_eq, hc_eq] at hdec
    simp only [decodeNode, opIte, nat_blt_eq_decide, nat_beq_eq_decide, hga, hgb, hgc] at hdec
    injection hdec with heq; subst heq; subst ha_eq hb_eq hc_eq
    exact ⟨hor.1.1, hor.1.2, hor.2, ea, eb, ec, hga, hgb, hgc, hget⟩

private abbrev BvEvalNodeQGen (pin : Bool) (hp : BitVec 64) (cfg : BVWorkspaceCfg)
    (progPtr : BitVec 64) (progBytes : List UInt8) (vars : BinTree VarEntry)
    (cwords : BinTree Nat) (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
    (hdr : BVHdrState) (g : Aig) (atomBases sliceOffs : List (BitVec 32))
    (nodeIdx : BitVec 32) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig) (sliceOffs' : List (BitVec 32))
    (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
    BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' →
    AigInv hdr' g' aigWords' htSlots' → g ≤ g' →
    hdr'.prog_ptr = progPtr → hdr'.n_cwords = hdr.n_cwords → hdr'.root_node = hdr.root_node →
    (ret = true → hdr'.oom = 0#32 ∧ BlastEvalInvGen pin cfg progPtr progBytes vars cwords
      nodes prog hdr' g' atomBases sliceOffs' aigWords' htSlots' litsPool' (nodeIdx.toNat + 1)) →
    (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opBConst →
      ret = true ∧ g' = g ∧ sliceOffs' = sliceOffs.set nodeIdx.toNat (BitVec.ofNat 32
        (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat + 2) % 2))) →
    (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
    Q (ret, ⟨⟩) m'

private theorem drv1_gate_oom {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g g1 : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords aw1 : List (BitVec 64)}
    {htSlots hts1 litsPool : List (BitVec 32)} {nodeIdx : BitVec 32} {R : Mem 64 → Prop}
    {m1 : Mem 64} {Q : Post [.bool]}
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 atomBases sliceOffs aw1 hts1 litsPool)
    (haig1 : AigInv hdr1 g1 aw1 hts1) (hfr1 : hdr.AigFrame hdr1) (hext1 : g ≤ g1)
    (hno_ne25 : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) ≠
      opBConst)
    (hQ : BvEvalNodeQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs nodeIdx R Q)
    (hm1 : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 atomBases sliceOffs aw1 hts1 litsPool ⋆ R) m1) :
    Q (false, ⟨⟩) m1 :=
  hQ false hdr1 g1 sliceOffs aw1 hts1 litsPool m1 hok1 haig1 hext1
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (fun hf => absurd hf Bool.false_ne_true) (fun h => absurd h hno_ne25) hm1

private theorem drv1_gate_ok {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog en : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g g1 : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords aw1 : List (BitVec 64)}
    {htSlots hts1 litsPool : List (BitVec 32)} {nodeIdx res : BitVec 32} {R : Mem 64 → Prop}
    {m1' : Mem 64} {Q : Post [.bool]} (hoom0 : hdr.oom = 0#32)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (_hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 atomBases sliceOffs aw1 hts1 litsPool)
    (haig1 : AigInv hdr1 g1 aw1 hts1) (hfr1 : hdr.AigFrame hdr1) (hext1 : g ≤ g1)
    (hoom1 : hdr1.oom = 0#32)
    (hno_ne25 : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) ≠
      opBConst)
    (hnd : nodes.get? nodeIdx.toNat = some (.bool en))
    (hbd : (res >>> 1).toNat < hdr1.aig_len.toNat)
    (hev : ∀ assign : BVExpr.Assignment,
      g1.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec res) = en.eval assign)
    (hm_fin : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 atomBases (sliceOffs.set nodeIdx.toNat res) aw1 hts1 litsPool ⋆
        R) m1')
    (hQ : BvEvalNodeQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs nodeIdx R Q) :
    Q (true, ⟨⟩) m1' := by
  have hni_so : nodeIdx.toNat < sliceOffs.length := by rw [hok1.so_len]; exact hni_lt
  have hok2 := BVWorkspaceOk.set_sliceOffs nodeIdx.toNat res hok1
  refine hQ true hdr1 g1 (sliceOffs.set nodeIdx.toNat res) aw1 hts1 litsPool _ hok2 haig1 hext1
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (fun _ => ⟨hoom1, ?_⟩) (fun h => absurd h hno_ne25) hm_fin
  refine blastEvalInv_step hoom0 hinv hok2 haig1 hext1 hni_lt
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (by rw [hfr1.lits_len]; exact Nat.le_refl _) (by rw [hfr1.lits_len]; exact hinv.lits_le_cap)
    (fun _ _ => rfl) ?_
  exact nodeDenotes_set_bool hnd (by rw [← haig1.aig_len_eq]; exact hbd) hev hni_so

private theorem drv1_child_prep {pin : Bool} {progBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {hdr : BVHdrState} {g : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {nodeIdx : BitVec 32} {a : Nat}
    {ea : BVLogicalExpr} (_ha_lt : a < 4294967296) (ha_lt_ni : a < nodeIdx.toNat)
    (hoom0 : hdr.oom = 0#32)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hni_lt : nodeIdx.toNat < cfg.n_nodes) (hga : nodes.get? a = some (.bool ea)) :
    ∃ ha_so : a < sliceOffs.length,
      sliceOffs[a]'ha_so = sliceOffs.getD a 0#32 ∧
      ((sliceOffs[a]'ha_so >>> 1).toNat < hdr.aig_len.toNat) ∧
      (∀ assign, g.evalLit (atomAssign progBytes assign)
        (UInt32.ofBitVec (sliceOffs[a]'ha_so)) = ea.eval assign) := by
  have ha_so : a < sliceOffs.length := by
    rw [hinv.ws_ok.so_len]; c0_grind
  have hnd_a := hinv.prefix_ok hoom0 a ha_lt_ni
  unfold NodeDenotes at hnd_a; rw [hga] at hnd_a
  have hsa_get : sliceOffs[a]'ha_so = sliceOffs.getD a 0#32 :=
    list_getD_eq_getElem _ 0#32 ha_so
  refine ⟨ha_so, hsa_get, ?_, fun assign => ?_⟩
  · rw [hinv.aig_inv.aig_len_eq, hsa_get]; exact hnd_a.1
  · rw [hsa_get]; exact hnd_a.2 assign

private theorem drv1_bconst_post {pin : Bool} {hp : BitVec 64} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {hdr : BVHdrState}
    {g : Aig} {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {nodeIdx : BitVec 32} {a : Nat}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [.bool]}
    (hoom0 : hdr.oom = 0#32) (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (haig : AigInv hdr g aigWords htSlots)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (ha_lt : a < 4294967296) (ha_2 : a < 2)
    (ha_eq : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat + 2) = a)
    (hnd_bc : nodes.get? nodeIdx.toNat = some (.bool (.const (Nat.beq a 1))))
    (hm_fin : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr atomBases
      (sliceOffs.set nodeIdx.toNat (BitVec.ofNat 32 a &&& 1#32)) aigWords htSlots litsPool ⋆
        R) m')
    (hQ : BvEvalNodeQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  have hni_so : nodeIdx.toNat < sliceOffs.length := by rw [hok.so_len]; exact hni_lt
  let litv : BitVec 32 := BitVec.ofNat 32 a &&& 1#32
  have hlitv_eq : litv = BitVec.ofNat 32 (a % 2) := by
    dsimp only [litv]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
      show (1 : Nat) % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod]
    c0_grind
  have hok' := BVWorkspaceOk.set_sliceOffs nodeIdx.toNat litv hok
  refine hQ true hdr g (sliceOffs.set nodeIdx.toNat litv) aigWords htSlots litsPool _ hok' haig
    (Aig.extends_rfl g) hinv.prog_ptr_eq rfl rfl (fun _ => ⟨hoom0, ?_⟩)
    (fun _ => ⟨rfl, rfl, by rw [hlitv_eq, ← ha_eq]⟩) hm_fin
  refine blastEvalInv_step hoom0 hinv hok' haig (Aig.extends_rfl g) hni_lt hinv.prog_ptr_eq
    rfl rfl (Nat.le_refl _) hinv.lits_le_cap (fun _ _ => rfl) ?_
  refine nodeDenotes_set_bool hnd_bc ?_ (fun assign => ?_) hni_so
  · rw [hlitv_eq, bv32_lsr1_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by c0_grind : a % 2 < 2 ^ 32)]
    c0_grind
  · rw [hlitv_eq]; rcases (by c0_grind : a = 0 ∨ a = 1) with rfl | rfl
    · exact Aig.evalLit_zero g _
    · exact Aig.evalLit_one g _

/-! ## 2. `bv_eval_node_wp` -/

/-- Header-move-polymorphic WP soundness proof for `bv_eval_node`. -/
public theorem bv_eval_node_gen_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hNot : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hOr : Γ.Has "bv_aig_or" bvAigOrSpec)
    (hXor : Γ.Has "bv_aig_xor" bvAigXorSpec)
    (hBeq : Γ.Has "bv_aig_beq" bvAigBeqSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    (hCore : Γ.Has "bv_eval_ops_core" (bvEvalSubSpecGen pin))
    (hShiftMul : Γ.Has "bv_eval_ops_shift_mul" (bvEvalSubSpecGen pin))
    (hDivCpop : Γ.Has "bv_eval_ops_div_cpop" (bvEvalSubSpecGen pin)) :
    (bvEvalNodeSpecGen pin).Le (Func.wp Γ bv_eval_node_body) := by
  rintro ⟨h, nodeIdx, ⟨⟩⟩ m Q X
    ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, atomBases, sliceOffs,
      aigWords, htSlots, litsPool, R, hh_eq, hni_lt, hoom0, hinv, hm, hQ⟩
  have hok := hinv.ws_ok; have hp := hinv.parsed
  have haig := hinv.aig_inv; have hfit_ := hinv.prog_fit
  have _ := hinv.prog_ptr_eq; have _ := hok.hdr_so
  have _ := hok.hdr_aig; have _ := hok.hdr_ht; have _ := hok.hdr_lits
  have _ : nodeIdx.toNat < sliceOffs.length := hok.so_len ▸ hni_lt
  have hn_lt : nodeIdx.toNat < u32At progBytes 3 := hinv.nn_eq ▸ hni_lt
  have hw0_ := drv_node_word0_ok hp hinv.nv_eq hinv.nn_eq hinv.nc_eq
    hok.hdr_nv hok.nv_lt hni_lt
  have hw2_ := drv_node_word_ok hp hinv.nv_eq hinv.nn_eq hinv.nc_eq
    hok.hdr_nv hok.nv_lt hni_lt 2 2 rfl (by decide)
  have hw3_ := drv_node_word_ok hp hinv.nv_eq hinv.nn_eq hinv.nc_eq
    hok.hdr_nv hok.nv_lt hni_lt 3 3 rfl (by decide)
  have hw4_ := drv_node_word_ok hp hinv.nv_eq hinv.nn_eq hinv.nc_eq
    hok.hdr_nv hok.nv_lt hni_lt 4 4 rfl (by decide)
  have hfit'_ : hdr.prog_ptr.toNat + progBytes.length < 2 ^ 64 := hinv.prog_ptr_eq ▸ hfit_
  have hpb_ := mk_progRo hinv.prog_ptr_eq hm
  obtain ⟨F_hdr, hm_hdr, hunf_hdr⟩ := blast_hdr_only_focus hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic => refine drv_read_step hRead hfit'_ hw0_ hpb_.val ?_
    fsteps_nogrp
    ftactic => refine drv_read_step hRead hfit'_ hw2_ hpb_.val ?_
    fsteps_nogrp
    ftactic => refine drv_read_step hRead hfit'_ hw3_ hpb_.val ?_
    fsteps_nogrp
    tactic =>
      refine drv_read_step hRead hfit'_ hw4_ hpb_.val ?_
      clear hw0_ hw2_ hw3_ hw4_ hpb_
      generalize hop_eq : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat +
        5 * nodeIdx.toNat) = op
      generalize ha_eq : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat +
        5 * nodeIdx.toNat + 2) = a
      generalize hb_eq : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat +
        5 * nodeIdx.toNat + 3) = b
      generalize hc_eq : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat +
        5 * nodeIdx.toNat + 4) = c
      have hop_lt : op < 4294967296 := hop_eq ▸ u32At_lt progBytes _
      have ha_lt : a < 4294967296 := ha_eq ▸ u32At_lt progBytes _
      have hb_lt : b < 4294967296 := hb_eq ▸ u32At_lt progBytes _
      have hc_lt : c < 4294967296 := hc_eq ▸ u32At_lt progBytes _
      sym =>
        fsteps_nogrp
        · tactic =>
            have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
            have hop25 : op = opBConst := op_eq_of_bv32 hop_lt (by unfold opBConst; c0_grind)
            have hbc := parsed_node_bconst hp hn_lt
              (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop25)
            dsimp only at hbc; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq] at hbc
            rcases hbc with ⟨ha_2, hnd_bc⟩
            obtain ⟨F_so, hm_so, hunf_so⟩ := blast_so_only_focus hok.hdr_so hm
            clear hm
            sym =>
              fsteps
              tactic =>
                rename_i m_st pk pk_h _ hm_st
                rw [pk_h] at hm_st
                exact drv1_bconst_post hoom0 hni_lt hok haig hinv ha_lt ha_2 ha_eq hnd_bc
                  (hunf_so _ _ (sep_ac hm_st)) hQ
        · tactic =>
            have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
            have hop26 : op = opBNot := op_eq_of_bv32 hop_lt (by unfold opBNot; c0_grind)
            have hbn := parsed_node_bnot hp hn_lt
              (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop26)
            dsimp only at hbn; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq] at hbn
            rcases hbn with ⟨ha_lt_ni, _, ea, hga, hnd_bn⟩
            obtain ⟨ha_so, _, ha_bd, ha_ev⟩ := drv1_child_prep ha_lt ha_lt_ni hoom0 hinv hni_lt hga
            obtain ⟨F_so, hm_so, hunf_so⟩ := blast_so_only_focus hok.hdr_so hm
            clear hm
            sym =>
              fsteps
              tactic =>
                refine wp_call_of_spec _ _ (hNot _ _ _ _ ?_)
                try dsimp only [vals, Arg.val, bvAigNotSpec]
                sym =>
                  fsteps
                  tactic =>
                    rename_i m_st pk pk_h _ hm_st
                    rw [pk_h] at hm_st
                    refine drv1_gate_ok (res := sliceOffs[a]'ha_so ^^^ 1#32)
                      hoom0 hinv hni_lt hok hok haig (Modifies.refl _ _)
                      (Aig.extends_rfl g) hoom0 (by rw [hop_eq, hop26]; decide) hnd_bn ?_
                      (fun assign => ?_) (hunf_so _ _ (sep_ac hm_st)) hQ
                    · rw [bv32_xor1_lsr1]; exact ha_bd
                    · rw [evalLit_xor1, ha_ev assign]; rfl
        · tactic =>
            have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
            have hop27 : op = opGateAnd := op_eq_of_bv32 hop_lt (by unfold opGateAnd; c0_grind)
            have hgt := parsed_node_gate (gt := Gate.and) hp hn_lt
              (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop27]) (by simp)
            dsimp only at hgt; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hb_eq] at hgt
            rcases hgt with ⟨ha_lt_ni, hb_lt_ni, ea, eb, hga, hgb, hnd_gt⟩
            obtain ⟨ha_so, _, hsa_bd, ha_ev⟩ :=
              drv1_child_prep ha_lt ha_lt_ni hoom0 hinv hni_lt hga
            obtain ⟨hb_so, _, hsb_bd, hb_ev⟩ :=
              drv1_child_prep hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
            obtain ⟨F_so, hm_so, hunf_so⟩ := blast_so_only_focus hok.hdr_so hm; clear hm
            sym =>
              fsteps
              tactic =>
                have hm := hunf_so _ _ hm_so; clear F_so hm_so hunf_so
                refine wp_call_of_spec _ _ (hMkAnd _ _ _ _ ?_); try dsimp only [vals, Arg.val]
                refine ⟨hdr, g, aigWords, htSlots,
                  blastAigRest cfg progPtr progBytes atomBases sliceOffs litsPool R, haig,
                  fun _ => ⟨hsa_bd, hsb_bd⟩, drv1_aig_focus hok.hdr_aig hok.hdr_ht hm, ?_⟩
                intro res hdr1 g1 aw1 hts1 m1 hfr1 hext1 _ haig1 _ _ hres hm1
                have hok1 := bvWorkspaceOk_of_aigFrame hok hfr1 haig1
                have hm1_b := drv1_aig_unfocus hok1.hdr_aig hok1.hdr_ht hm1
                obtain ⟨F_p, hm_p, hunf_p⟩ := blast_hdr_so_only_focus hok.hdr_so hm1_b
                clear hm1 hm1_b
                sym =>
                  fsteps
                  · tactic =>
                      exact drv1_gate_oom hinv hok1 haig1 hfr1 hext1
                        (by rw [hop_eq, hop27]; decide) hQ (hunf_p _ _ hm_p)
                  · tactic =>
                      rename_i m_st pk pk_h _ hm_st; rw [pk_h] at hm_st
                      have hoom1 : hdr1.oom = 0#32 := by c0_grind
                      have hres1 := hres hoom1
                      refine drv1_gate_ok (res := res) hoom0 hinv hni_lt hok hok1 haig1 hfr1 hext1
                        hoom1 (by rw [hop_eq, hop27]; decide) hnd_gt hres1.1 (fun assign => ?_)
                        (hunf_p _ _ (sep_ac hm_st)) hQ
                      have hraw := hres1.2 (atomAssign progBytes assign); dsimp only at hraw
                      rw [hraw, ha_ev assign, hb_ev assign]; rfl
        · tactic =>
            have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
            have hop28 : op = opGateXor := op_eq_of_bv32 hop_lt (by unfold opGateXor; c0_grind)
            have hgt := parsed_node_gate (gt := Gate.xor) hp hn_lt
              (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop28]) (by simp)
            dsimp only at hgt; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hb_eq] at hgt
            rcases hgt with ⟨ha_lt_ni, hb_lt_ni, ea, eb, hga, hgb, hnd_gt⟩
            obtain ⟨ha_so, _, hsa_bd, ha_ev⟩ :=
              drv1_child_prep ha_lt ha_lt_ni hoom0 hinv hni_lt hga
            obtain ⟨hb_so, _, hsb_bd, hb_ev⟩ :=
              drv1_child_prep hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
            obtain ⟨F_so, hm_so, hunf_so⟩ := blast_so_only_focus hok.hdr_so hm; clear hm
            sym =>
              fsteps
              tactic =>
                have hm := hunf_so _ _ hm_so; clear F_so hm_so hunf_so
                refine wp_call_of_spec _ _ (hXor _ _ _ _ ?_); try dsimp only [vals, Arg.val]
                refine ⟨hdr, g, aigWords, htSlots,
                  blastAigRest cfg progPtr progBytes atomBases sliceOffs litsPool R, haig,
                  fun _ => ⟨hsa_bd, hsb_bd⟩, drv1_aig_focus hok.hdr_aig hok.hdr_ht hm, ?_⟩
                intro res hdr1 g1 aw1 hts1 m1 hfr1 hext1 _ haig1 _ _ hres hm1
                have hok1 := bvWorkspaceOk_of_aigFrame hok hfr1 haig1
                have hm1_b := drv1_aig_unfocus hok1.hdr_aig hok1.hdr_ht hm1
                obtain ⟨F_p, hm_p, hunf_p⟩ := blast_hdr_so_only_focus hok.hdr_so hm1_b
                clear hm1 hm1_b
                sym =>
                  fsteps
                  · tactic =>
                      exact drv1_gate_oom hinv hok1 haig1 hfr1 hext1
                        (by rw [hop_eq, hop28]; decide) hQ (hunf_p _ _ hm_p)
                  · tactic =>
                      rename_i m_st pk pk_h _ hm_st; rw [pk_h] at hm_st
                      have hoom1 : hdr1.oom = 0#32 := by c0_grind
                      have hres1 := hres hoom1
                      refine drv1_gate_ok (res := res) hoom0 hinv hni_lt hok hok1 haig1 hfr1 hext1
                        hoom1 (by rw [hop_eq, hop28]; decide) hnd_gt hres1.1 (fun assign => ?_)
                        (hunf_p _ _ (sep_ac hm_st)) hQ
                      have hraw := hres1.2 (atomAssign progBytes assign); dsimp only at hraw
                      rw [hraw, ha_ev assign, hb_ev assign]; rfl
        · tactic =>
            have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
            have hop29 : op = opGateBeq := op_eq_of_bv32 hop_lt (by unfold opGateBeq; c0_grind)
            have hgt := parsed_node_gate (gt := Gate.beq) hp hn_lt
              (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop29]) (by simp)
            dsimp only at hgt; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hb_eq] at hgt
            rcases hgt with ⟨ha_lt_ni, hb_lt_ni, ea, eb, hga, hgb, hnd_gt⟩
            obtain ⟨ha_so, _, hsa_bd, ha_ev⟩ :=
              drv1_child_prep ha_lt ha_lt_ni hoom0 hinv hni_lt hga
            obtain ⟨hb_so, _, hsb_bd, hb_ev⟩ :=
              drv1_child_prep hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
            obtain ⟨F_so, hm_so, hunf_so⟩ := blast_so_only_focus hok.hdr_so hm; clear hm
            sym =>
              fsteps
              tactic =>
                have hm := hunf_so _ _ hm_so; clear F_so hm_so hunf_so
                refine wp_call_of_spec _ _ (hBeq _ _ _ _ ?_); try dsimp only [vals, Arg.val]
                refine ⟨hdr, g, aigWords, htSlots,
                  blastAigRest cfg progPtr progBytes atomBases sliceOffs litsPool R, haig,
                  fun _ => ⟨hsa_bd, hsb_bd⟩, drv1_aig_focus hok.hdr_aig hok.hdr_ht hm, ?_⟩
                intro res hdr1 g1 aw1 hts1 m1 hfr1 hext1 _ haig1 _ _ hres hm1
                have hok1 := bvWorkspaceOk_of_aigFrame hok hfr1 haig1
                have hm1_b := drv1_aig_unfocus hok1.hdr_aig hok1.hdr_ht hm1
                obtain ⟨F_p, hm_p, hunf_p⟩ := blast_hdr_so_only_focus hok.hdr_so hm1_b
                clear hm1 hm1_b
                sym =>
                  fsteps
                  · tactic =>
                      exact drv1_gate_oom hinv hok1 haig1 hfr1 hext1
                        (by rw [hop_eq, hop29]; decide) hQ (hunf_p _ _ hm_p)
                  · tactic =>
                      rename_i m_st pk pk_h _ hm_st; rw [pk_h] at hm_st
                      have hoom1 : hdr1.oom = 0#32 := by c0_grind
                      have hres1 := hres hoom1
                      refine drv1_gate_ok (res := res) hoom0 hinv hni_lt hok hok1 haig1 hfr1 hext1
                        hoom1 (by rw [hop_eq, hop29]; decide) hnd_gt hres1.1 (fun assign => ?_)
                        (hunf_p _ _ (sep_ac hm_st)) hQ
                      have hraw := hres1.2 (atomAssign progBytes assign); dsimp only at hraw
                      rw [hraw, ha_ev assign, hb_ev assign]; rfl
        · tactic =>
            have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
            have hop30 : op = opGateOr := op_eq_of_bv32 hop_lt (by unfold opGateOr; c0_grind)
            have hgt := parsed_node_gate (gt := Gate.or) hp hn_lt
              (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop30]) (by simp)
            dsimp only at hgt; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hb_eq] at hgt
            rcases hgt with ⟨ha_lt_ni, hb_lt_ni, ea, eb, hga, hgb, hnd_gt⟩
            obtain ⟨ha_so, _, hsa_bd, ha_ev⟩ :=
              drv1_child_prep ha_lt ha_lt_ni hoom0 hinv hni_lt hga
            obtain ⟨hb_so, _, hsb_bd, hb_ev⟩ :=
              drv1_child_prep hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
            obtain ⟨F_so, hm_so, hunf_so⟩ := blast_so_only_focus hok.hdr_so hm; clear hm
            sym =>
              fsteps
              tactic =>
                have hm := hunf_so _ _ hm_so; clear F_so hm_so hunf_so
                refine wp_call_of_spec _ _ (hOr _ _ _ _ ?_); try dsimp only [vals, Arg.val]
                refine ⟨hdr, g, aigWords, htSlots,
                  blastAigRest cfg progPtr progBytes atomBases sliceOffs litsPool R, haig,
                  fun _ => ⟨hsa_bd, hsb_bd⟩, drv1_aig_focus hok.hdr_aig hok.hdr_ht hm, ?_⟩
                intro res hdr1 g1 aw1 hts1 m1 hfr1 hext1 _ haig1 _ _ hres hm1
                have hok1 := bvWorkspaceOk_of_aigFrame hok hfr1 haig1
                have hm1_b := drv1_aig_unfocus hok1.hdr_aig hok1.hdr_ht hm1
                obtain ⟨F_p, hm_p, hunf_p⟩ := blast_hdr_so_only_focus hok.hdr_so hm1_b
                clear hm1 hm1_b
                sym =>
                  fsteps
                  · tactic =>
                      exact drv1_gate_oom hinv hok1 haig1 hfr1 hext1
                        (by rw [hop_eq, hop30]; decide) hQ (hunf_p _ _ hm_p)
                  · tactic =>
                      rename_i m_st pk pk_h _ hm_st; rw [pk_h] at hm_st
                      have hoom1 : hdr1.oom = 0#32 := by c0_grind
                      have hres1 := hres hoom1
                      refine drv1_gate_ok (res := res) hoom0 hinv hni_lt hok hok1 haig1 hfr1 hext1
                        hoom1 (by rw [hop_eq, hop30]; decide) hnd_gt hres1.1 (fun assign => ?_)
                        (hunf_p _ _ (sep_ac hm_st)) hQ
                      have hraw := hres1.2 (atomAssign progBytes assign); dsimp only at hraw
                      rw [hraw, ha_ev assign, hb_ev assign]; rfl
        · tactic =>
            have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
            have hop31 : op = opIte := op_eq_of_bv32 hop_lt (by unfold opIte; c0_grind)
            have hite := parsed_node_ite hp hn_lt
              (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop31)
            dsimp only at hite; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hb_eq, hc_eq] at hite
            rcases hite with ⟨ha_lt_ni, hb_lt_ni, hc_lt_ni, ea, eb, ec, hga, hgb, hgc, hnd_ite⟩
            obtain ⟨ha_so, _, hsa_bd, ha_ev⟩ := drv1_child_prep ha_lt ha_lt_ni hoom0 hinv hni_lt hga
            obtain ⟨hb_so, _, hsb_bd, hb_ev⟩ := drv1_child_prep hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
            obtain ⟨hc_so, _, hsc_bd, hc_ev⟩ := drv1_child_prep hc_lt hc_lt_ni hoom0 hinv hni_lt hgc
            let sa := sliceOffs[a]'ha_so
            let sb := sliceOffs[b]'hb_so
            let sc := sliceOffs[c]'hc_so
            obtain ⟨F_so, hm_so, hunf_so⟩ := blast_so_only_focus hok.hdr_so hm; clear hm
            sym =>
              fsteps
              tactic =>
                have hm := hunf_so _ _ hm_so; clear F_so hm_so hunf_so
                refine wp_call_of_spec _ _ (hIte _ _ _ _ ?_)
                try dsimp only [vals, Arg.val]
                refine ⟨hdr, g, aigWords, htSlots,
                  blastAigRest cfg progPtr progBytes atomBases sliceOffs litsPool R, haig,
                  fun _ => ⟨hsa_bd, hsb_bd, hsc_bd⟩,
                  drv1_aig_focus hok.hdr_aig hok.hdr_ht hm, ?_⟩
                intro res hdr1 g1 aw1 hts1 m1 hfr1 hext1 _ haig1 _ _ hres hm1
                have hok1 := bvWorkspaceOk_of_aigFrame hok hfr1 haig1
                have hm1_b := drv1_aig_unfocus hok1.hdr_aig hok1.hdr_ht hm1
                obtain ⟨F_p, hm_p, hunf_p⟩ := blast_hdr_so_only_focus hok.hdr_so hm1_b
                clear hm1 hm1_b
                sym =>
                  fsteps
                  · tactic =>
                      exact drv1_gate_oom hinv hok1 haig1 hfr1 hext1
                        (by rw [hop_eq, hop31]; decide) hQ (hunf_p _ _ hm_p)
                  · tactic =>
                      rename_i m_st pk pk_h _ hm_st
                      rw [pk_h] at hm_st
                      have hoom1 : hdr1.oom = 0#32 := by c0_grind
                      have hres1 := hres hoom1
                      refine drv1_gate_ok (res := res) hoom0 hinv hni_lt hok hok1 haig1 hfr1 hext1
                        hoom1 (by rw [hop_eq, hop31]; decide) hnd_ite hres1.1 (fun assign => ?_)
                        (hunf_p _ _ (sep_ac hm_st)) hQ
                      have hraw := hres1.2 (atomAssign progBytes assign)
                      change g1.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec res) =
                        cond (g.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec sa))
                          (g.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec sb))
                          (g.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec sc)) at hraw
                      rw [hraw, ha_ev assign, hb_ev assign, hc_ev assign]; rfl
        · tactic =>
            have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
            have hno_ne25 : u32At progBytes
                (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) ≠ opBConst :=
              fun h25 => by
                rw [hop_eq] at h25; subst h25; unfold opBConst at *
                first | contradiction | c0_grind
            have subCall : BvEvalSubQGen pin h cfg progPtr progBytes vars cwords nodes prog hdr g
                atomBases nodeIdx R Q :=
              fun ret hdr' g' sliceOffs' aw' hts' lp' m' hok' haig' hext' hpp' hnc' hrt' htr' hm' =>
                hQ ret hdr' g' sliceOffs' aw' hts' lp' m' hok' haig' hext' hpp' hnc' hrt'
                  htr' (fun h => absurd h hno_ne25) hm'
            refine wp_join0 (fun ml => ml = m) ?_ ?_
            · intro _ ml hml; subst hml
              refine wp_call_of_spec _ _ (hCore _ _ _ _ ?_)
              try dsimp only [vals, Arg.val]
              exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, atomBases,
                sliceOffs, aigWords, htSlots, litsPool, R, hh_eq, hni_lt, hoom0, hinv, hm, subCall⟩
            · intro J1 hJ1
              sym =>
                fsteps_nogrp
                all_goals
                  tactic =>
                    first
                    | rfl
                    | exact hJ1 m rfl
                    | (refine wp_join0 (fun ml => ml = m) ?_ ?_
                       · intro _ ml hml; subst hml
                         refine wp_call_of_spec _ _ (hDivCpop _ _ _ _ ?_)
                         try dsimp only [vals, Arg.val]
                         exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g,
                           atomBases, sliceOffs, aigWords, htSlots, litsPool, R, hh_eq, hni_lt,
                           hoom0, hinv, hm, subCall⟩
                       · intro J2 hJ2
                         sym =>
                           fsteps_nogrp
                           all_goals
                             tactic =>
                               first
                               | rfl
                               | exact hJ2 m rfl
                               | (refine wp_call_of_spec _ _ (hShiftMul _ _ _ _ ?_)
                                  try dsimp only [vals, Arg.val]
                                  exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g,
                                    atomBases, sliceOffs, aigWords, htSlots, litsPool, R, hh_eq,
                                    hni_lt, hoom0, hinv, hm, subCall⟩))

/-- Unpinned WP soundness proof for `bv_eval_node` against `bvEvalNodeAtSpec`. -/
public theorem bv_eval_node_at_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hNot : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hOr : Γ.Has "bv_aig_or" bvAigOrSpec)
    (hXor : Γ.Has "bv_aig_xor" bvAigXorSpec)
    (hBeq : Γ.Has "bv_aig_beq" bvAigBeqSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    (hCore : Γ.Has "bv_eval_ops_core" bvEvalOpsCoreAtSpec)
    (hShiftMul : Γ.Has "bv_eval_ops_shift_mul" bvEvalOpsShiftMulAtSpec)
    (hDivCpop : Γ.Has "bv_eval_ops_div_cpop" bvEvalOpsDivCpopAtSpec) :
    bvEvalNodeAtSpec.Le (Func.wp Γ bv_eval_node_body) :=
  bv_eval_node_gen_wp false Γ hRead hMkAnd hNot hOr hXor hBeq hIte hCore hShiftMul hDivCpop

/-- WP soundness proof for `bv_eval_node` against `bvEvalNodeSpec`. -/
public theorem bv_eval_node_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hNot : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hOr : Γ.Has "bv_aig_or" bvAigOrSpec)
    (hXor : Γ.Has "bv_aig_xor" bvAigXorSpec)
    (hBeq : Γ.Has "bv_aig_beq" bvAigBeqSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    (hCore : Γ.Has "bv_eval_ops_core" bvEvalOpsCoreSpec)
    (hShiftMul : Γ.Has "bv_eval_ops_shift_mul" bvEvalOpsShiftMulSpec)
    (hDivCpop : Γ.Has "bv_eval_ops_div_cpop" bvEvalOpsDivCpopSpec) :
    bvEvalNodeSpec.Le (Func.wp Γ bv_eval_node_body) :=
  fun xs m Q X h =>
    bv_eval_node_gen_wp true Γ hRead hMkAnd hNot hOr hXor hBeq hIte
      (fun xs' m' Q' X' h' => hCore xs' m' Q' X' (bvEvalSubSpecGenTrue_le_spec xs' m' Q' X' h'))
      (fun xs' m' Q' X' h' =>
        hShiftMul xs' m' Q' X' (bvEvalSubSpecGenTrue_le_spec xs' m' Q' X' h'))
      (fun xs' m' Q' X' h' =>
        hDivCpop xs' m' Q' X' (bvEvalSubSpecGenTrue_le_spec xs' m' Q' X' h'))
      xs m Q X (bvEvalNodeSpec_le_genTrue xs m Q X h)

end LeanQbe.T.Examples.Bitblast.Proofs.Driver

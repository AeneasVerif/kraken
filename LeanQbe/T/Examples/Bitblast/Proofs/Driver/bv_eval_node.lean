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
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_eval_node` (`Proofs.Driver.bv_eval_node`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_eval_node` against `bvEvalNodeSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Driver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ## 1. Local Memory Access Helpers (`array i32`) -/

private theorem drv1_bv32_mul4_add_eq (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hi32 := idx.isLt
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx.toNat * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * idx.toNat < 2 ^ 64)]
  omega

private theorem drv1_load_array32_mul4 {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m) :
    loadVal m i32 (base + idx.setWidth 64 * 4) = some (xs[idx.toNat]'hi) := by
  rw [drv1_bv32_mul4_add_eq]
  exact loadVal_array (t := i32) (by decide) hi hm

private theorem drv1_store_array32_mul4 {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m) :
    storeOk m i32 (base + idx.setWidth 64 * 4) ∧
      (array (t := i32) base (xs.set idx.toNat v) ⋆ R)
        (storeMem m i32 (base + idx.setWidth 64 * 4) v) := by
  rw [drv1_bv32_mul4_add_eq]
  exact store_array (t := i32) v (by decide) hi hm

/-! ## 2. Pure Boolean `ParsedBVP1` Helpers (`BCONST`, `BNOT`, `GATE_*`, `ITE`) -/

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
  injection hdec with heq
  subst heq
  exact ⟨hval, hget⟩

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
  rw [validNodeAt_bnot hop hw1] at hval
  dsimp only at hval
  split at hval
  · cases hval
  · rename_i hge
    generalize ha_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 2) = a
    generalize hb_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 3) = b
    generalize hc_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 4) = c
    rw [ha_eq] at hge hval
    have ha : a < k := by omega
    simp only [decide_eq_true_eq] at hval
    obtain ⟨nda, hga, _, _, hbo⟩ := hp.nodes_step a (by omega)
    obtain ⟨ea, rfl⟩ := hbo hval
    obtain ⟨nd, hget, hdec, _⟩ := hp.nodes_step k hk
    rw [hop, hw1, ha_eq, hb_eq, hc_eq] at hdec
    simp only [decodeNode, opBNot, nat_blt_eq_decide, nat_beq_eq_decide, hga] at hdec
    injection hdec with heq
    subst heq
    subst ha_eq
    exact ⟨ha, hval, ea, hga, hget⟩

private theorem parsed_node_gate {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {k : Nat}
    (hp : ParsedBVP1 bs vars cwords nodes prog) (hk : k < u32At bs 3)
    (hgt : opBNot < u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k))
    (hle : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k) ≤ opGateOr) :
    let nw0 := nodesOff (u32At bs 2) (u32At bs 4)
    let op := u32At bs (nw0 + 5 * k)
    let a := u32At bs (nw0 + 5 * k + 2)
    let b := u32At bs (nw0 + 5 * k + 3)
    a < k ∧ b < k ∧ opEq ≤ u32At bs (nw0 + 5 * a) ∧ opEq ≤ u32At bs (nw0 + 5 * b) ∧
    ∃ (gt : Gate) (ea eb : BVLogicalExpr),
      (op = opGateAnd → gt = .and) ∧
      (op = opGateXor → gt = .xor) ∧
      (op = opGateBeq → gt = .beq) ∧
      (op = opGateOr → gt = .or) ∧
      nodes.get? a = some (.bool ea) ∧ nodes.get? b = some (.bool eb) ∧
      nodes.get? k = some (.bool (.gate gt ea eb)) := by
  have hval := hp.valid.nodes_ok k hk
  have hw1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1 := by
    by_cases h : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 1) = 1
    · exact h
    · rw [validNodeAt_w_ne1 (by unfold opAshr opBNot at *; omega)
        (by unfold opGateOr at *; omega) h] at hval
      cases hval
  rw [validNodeAt_gate hgt hle hw1] at hval
  dsimp only at hval
  split at hval
  · cases hval
  · rename_i hor
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hor
    simp only [decide_eq_true_eq] at hval
    generalize hop_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k) = op
    generalize ha_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 2) = a
    generalize hb_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 3) = b
    generalize hc_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 4) = c
    rw [hop_eq] at hgt hle
    rw [ha_eq, hb_eq] at hor hval
    obtain ⟨nda, hga, _, _, hboa⟩ := hp.nodes_step a (by omega)
    obtain ⟨ea, rfl⟩ := hboa hval.1
    obtain ⟨ndb, hgb, _, _, hbob⟩ := hp.nodes_step b (by omega)
    obtain ⟨eb, rfl⟩ := hbob hval.2
    obtain ⟨nd, hget, hdec, _⟩ := hp.nodes_step k hk
    rw [hop_eq, hw1, ha_eq, hb_eq, hc_eq] at hdec
    have hop_c : op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 := by
      unfold opBNot at hgt; unfold opGateOr at hle; omega
    let gt : Gate :=
      if op = 27 then .and else if op = 28 then .xor else if op = 29 then .beq else .or
    have hgt_dec : decodeNode vars cwords nodes op 1 a b c = some (.bool (.gate gt ea eb)) := by
      rcases hop_c with rfl | rfl | rfl | rfl <;>
        simp [decodeNode, mkGateNode, gt, nat_blt_eq_decide, hga, hgb]
    rw [hgt_dec] at hdec
    injection hdec with heq
    subst heq
    subst hop_eq ha_eq hb_eq
    refine ⟨hor.1, hor.2, hval.1, hval.2, gt, ea, eb, ?_, ?_, ?_, ?_, hga, hgb, hget⟩
    · intro h; simp [h, gt, opGateAnd]
    · intro h; simp [h, gt, opGateXor]
    · intro h; simp [h, gt, opGateBeq]
    · intro h; simp [h, gt, opGateOr]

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
    (by rw [hop]; unfold opIte; decide) hw1] at hval
  dsimp only at hval
  split at hval
  · cases hval
  · rename_i hor
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hor
    simp only [decide_eq_true_eq] at hval
    generalize ha_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 2) = a
    generalize hb_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 3) = b
    generalize hc_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * k + 4) = c
    rw [ha_eq, hb_eq, hc_eq] at hor hval
    obtain ⟨nda, hga, _, _, hboa⟩ := hp.nodes_step a (by omega)
    obtain ⟨ea, rfl⟩ := hboa hval.1
    obtain ⟨ndb, hgb, _, _, hbob⟩ := hp.nodes_step b (by omega)
    obtain ⟨eb, rfl⟩ := hbob hval.2.1
    obtain ⟨ndc, hgc, _, _, hboc⟩ := hp.nodes_step c (by omega)
    obtain ⟨ec, rfl⟩ := hboc hval.2.2
    obtain ⟨nd, hget, hdec, _⟩ := hp.nodes_step k hk
    rw [hop, hw1, ha_eq, hb_eq, hc_eq] at hdec
    simp only [decodeNode, opIte, nat_blt_eq_decide, nat_beq_eq_decide, hga, hgb, hgc] at hdec
    injection hdec with heq
    subst heq
    subst ha_eq hb_eq hc_eq
    exact ⟨hor.1.1, hor.1.2, hor.2, ea, eb, ec, hga, hgb, hgc, hget⟩

private theorem drv1_gate_oom {pin : Bool} {hp : BitVec 64}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {hdr hdr1 : BVHdrState} {g g1 : Aig} {atomBases sliceOffs : List (BitVec 32)}
    {aigWords aw1 : List (BitVec 64)} {htSlots hts1 litsPool : List (BitVec 32)}
    {nodeIdx : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [.bool]}
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 atomBases sliceOffs aw1 hts1 litsPool)
    (haig1 : AigInv hdr1 g1 aw1 hts1)
    (hfr1 : hdr.AigFrame hdr1) (hext1 : g ≤ g1)
    (hno_ne25 : u32At progBytes
      (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) ≠ opBConst)
    (hQ : ∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig)
      (sliceOffs' : List (BitVec 32)) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' →
      AigInv hdr' g' aigWords' htSlots' → g ≤ g' →
      hdr'.prog_ptr = progPtr →
      hdr'.n_cwords = hdr.n_cwords → hdr'.root_node = hdr.root_node →
      (ret = true → hdr'.oom = 0#32 ∧ BlastEvalInvGen pin cfg progPtr progBytes vars cwords
        nodes prog hdr' g' atomBases sliceOffs' aigWords' htSlots' litsPool'
        (nodeIdx.toNat + 1)) →
      (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opBConst →
        ret = true ∧ g' = g ∧
        sliceOffs' = sliceOffs.set nodeIdx.toNat (BitVec.ofNat 32
          (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat + 2) %
            2))) →
      (bytes progPtr progBytes ⋆
        bvBlastMemAt hp cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m')
    (hm1 : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 atomBases sliceOffs aw1 hts1 litsPool ⋆ R) m1) :
    Q (false, ⟨⟩) m1 :=
  hQ false hdr1 g1 sliceOffs aw1 hts1 litsPool m1 hok1 haig1 hext1
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (fun hf => absurd hf Bool.false_ne_true) (fun h => absurd h hno_ne25) hm1

private theorem drv1_gate_ok {pin : Bool} {hp : BitVec 64}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {en : BVLogicalExpr}
    {hdr hdr1 : BVHdrState} {g g1 : Aig} {atomBases sliceOffs : List (BitVec 32)}
    {aigWords aw1 : List (BitVec 64)} {htSlots hts1 litsPool : List (BitVec 32)}
    {nodeIdx res : BitVec 32} {R : Mem 64 → Prop} {m1' : Mem 64}
    {Q : Post [.bool]}
    (hoom0 : hdr.oom = 0#32)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 atomBases sliceOffs aw1 hts1 litsPool)
    (haig1 : AigInv hdr1 g1 aw1 hts1)
    (hfr1 : hdr.AigFrame hdr1) (hext1 : g ≤ g1) (hoom1 : hdr1.oom = 0#32)
    (hno_ne25 : u32At progBytes
      (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) ≠ opBConst)
    (hnd : nodes.get? nodeIdx.toNat = some (.bool en))
    (hbd : (res >>> 1).toNat < hdr1.aig_len.toNat)
    (hev : ∀ assign : BVExpr.Assignment,
      g1.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec res) = en.eval assign)
    (hm1' : (array (t := i32) hdr.slice_off_ptr (sliceOffs.set nodeIdx.toNat res) ⋆
      blastSoRestAt hp cfg hdr1 progPtr progBytes atomBases aw1 hts1 litsPool R) m1')
    (hQ : ∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig)
      (sliceOffs' : List (BitVec 32)) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' →
      AigInv hdr' g' aigWords' htSlots' → g ≤ g' →
      hdr'.prog_ptr = progPtr →
      hdr'.n_cwords = hdr.n_cwords → hdr'.root_node = hdr.root_node →
      (ret = true → hdr'.oom = 0#32 ∧ BlastEvalInvGen pin cfg progPtr progBytes vars cwords
        nodes prog hdr' g' atomBases sliceOffs' aigWords' htSlots' litsPool'
        (nodeIdx.toNat + 1)) →
      (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opBConst →
        ret = true ∧ g' = g ∧
        sliceOffs' = sliceOffs.set nodeIdx.toNat (BitVec.ofNat 32
          (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat + 2) %
            2))) →
      (bytes progPtr progBytes ⋆
        bvBlastMemAt hp cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Q (true, ⟨⟩) m1' := by
  have hso_ptr : hdr1.slice_off_ptr = hdr.slice_off_ptr := hok1.hdr_so.trans hok.hdr_so.symm
  have hni_so : nodeIdx.toNat < sliceOffs.length := by rw [hok1.so_len]; exact hni_lt
  let sliceOffs' := sliceOffs.set nodeIdx.toNat res
  have hok2 := BVWorkspaceOk.set_sliceOffs nodeIdx.toNat res hok1
  refine hQ true hdr1 g1 sliceOffs' aw1 hts1 litsPool _ hok2 haig1 hext1
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (fun _ => ⟨hoom1, ?_⟩) (fun h => absurd h hno_ne25) ?_
  · refine blastEvalInv_step hoom0 hinv hok2 haig1 hext1 hni_lt
      (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
      (by rw [hfr1.lits_len]; exact Nat.le_refl _) (by rw [hfr1.lits_len]; exact hinv.lits_le_cap)
      (fun _ _ => rfl) ?_
    exact nodeDenotes_set_bool hnd (by rw [← haig1.aig_len_eq]; exact hbd) hev hni_so
  · exact blast_so_unfocus hok1.hdr_so (by rw [hso_ptr]; exact hm1')

private theorem drv1_child_prep {pin : Bool} {progBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {hdr : BVHdrState} {g : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {nodeIdx : BitVec 32} {a : Nat}
    {ea : BVLogicalExpr} (ha_lt : a < 4294967296) (ha_lt_ni : a < nodeIdx.toNat)
    (hoom0 : hdr.oom = 0#32)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hga : nodes.get? a = some (.bool ea)) :
    ∃ ha_so : (BitVec.ofNat 32 a).toNat < sliceOffs.length,
      sliceOffs[(BitVec.ofNat 32 a).toNat]'ha_so = sliceOffs.getD a 0#32 ∧
      ((sliceOffs[(BitVec.ofNat 32 a).toNat]'ha_so >>> 1).toNat < hdr.aig_len.toNat) ∧
      (∀ assign, g.evalLit (atomAssign progBytes assign)
        (UInt32.ofBitVec (sliceOffs[(BitVec.ofNat 32 a).toNat]'ha_so)) = ea.eval assign) := by
  have ha_so : (BitVec.ofNat 32 a).toNat < sliceOffs.length := by
    rw [hinv.ws_ok.so_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; omega
  have hnd_a := hinv.prefix_ok hoom0 a ha_lt_ni
  unfold NodeDenotes at hnd_a; rw [hga] at hnd_a
  have hsa_get : sliceOffs[(BitVec.ofNat 32 a).toNat]'ha_so = sliceOffs.getD a 0#32 := by
    rw [list_getD_eq_getElem _ 0#32]; simp [BitVec.toNat_ofNat]
  refine ⟨ha_so, hsa_get, ?_, fun assign => ?_⟩
  · rw [hinv.aig_inv.aig_len_eq, hsa_get]; exact hnd_a.1
  · rw [hsa_get]; exact hnd_a.2 assign

private theorem drv1_bconst_post {pin : Bool} {hp : BitVec 64}
    {progBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {hdr : BVHdrState} {g : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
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
    (hm_so : (array (t := i32) hdr.slice_off_ptr (sliceOffs.set nodeIdx.toNat
      (BitVec.ofNat 32 a &&& 1#32)) ⋆
      blastSoRestAt hp cfg hdr progPtr progBytes atomBases aigWords htSlots litsPool R) m')
    (hQ : ∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig)
      (sliceOffs' : List (BitVec 32)) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' →
      AigInv hdr' g' aigWords' htSlots' → g ≤ g' →
      hdr'.prog_ptr = progPtr →
      hdr'.n_cwords = hdr.n_cwords → hdr'.root_node = hdr.root_node →
      (ret = true → hdr'.oom = 0#32 ∧ BlastEvalInvGen pin cfg progPtr progBytes vars cwords
        nodes prog hdr' g' atomBases sliceOffs' aigWords' htSlots' litsPool'
        (nodeIdx.toNat + 1)) →
      (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opBConst →
        ret = true ∧ g' = g ∧
        sliceOffs' = sliceOffs.set nodeIdx.toNat (BitVec.ofNat 32
          (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat + 2) %
            2))) →
      (bytes progPtr progBytes ⋆
        bvBlastMemAt hp cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Q (true, ⟨⟩) m' := by
  have hni_so : nodeIdx.toNat < sliceOffs.length := by rw [hok.so_len]; exact hni_lt
  let litv : BitVec 32 := BitVec.ofNat 32 a &&& 1#32
  have hlitv_eq : litv = BitVec.ofNat 32 (a % 2) := by
    dsimp only [litv]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
      show (1 : Nat) % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod]
    omega
  have hok' := BVWorkspaceOk.set_sliceOffs nodeIdx.toNat litv hok
  refine hQ true hdr g (sliceOffs.set nodeIdx.toNat litv) aigWords htSlots litsPool _ hok' haig
    (Aig.extends_rfl g) hinv.prog_ptr_eq rfl rfl (fun _ => ⟨hoom0, ?_⟩)
    (fun _ => ⟨rfl, rfl, by rw [hlitv_eq, ← ha_eq]⟩) (blast_so_unfocus hok.hdr_so hm_so)
  refine blastEvalInv_step hoom0 hinv hok' haig (Aig.extends_rfl g) hni_lt hinv.prog_ptr_eq
    rfl rfl (Nat.le_refl _) hinv.lits_le_cap (fun _ _ => rfl) ?_
  refine nodeDenotes_set_bool hnd_bc ?_ (fun assign => ?_) hni_so
  · rw [hlitv_eq, bv32_lsr1_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a % 2 < 2 ^ 32)]
    omega
  · rw [hlitv_eq]; rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      simp [BVLogicalExpr.eval, Nat.beq, Aig.evalLit_zero, Aig.evalLit_one]

local macro "drv1_gate_bin_branch" hOp:ident hok:ident haig:ident hinv:ident hoom0:ident
    hni_lt:ident ha_lt:ident ha_lt_ni:ident hb_lt:ident hb_lt_ni:ident hga:ident hgb:ident
    hnd_gt:ident hno_ne25:ident hm:ident hQ:ident
    sliceOffs:ident a:ident b:ident hdr:ident g:ident aigWords:ident htSlots:ident
    nodeIdx:ident progBytes:ident : tactic => `(tactic| (
  obtain ⟨ha_so, hsa_get, hsa_bd, ha_ev⟩ :=
    drv1_child_prep $ha_lt $ha_lt_ni $hoom0 $hinv $hni_lt $hga
  obtain ⟨hb_so, hsb_get, hsb_bd, hb_ev⟩ :=
    drv1_child_prep $hb_lt $hb_lt_ni $hoom0 $hinv $hni_lt $hgb
  have hml_so := blast_so_focus ($hok).hdr_so $hm; clear $hm
  c0_hstraight
  refine FC.Head.head_wp_load rfl (drv1_load_array32_mul4 ha_so hml_so) ?_; c0_hstraight
  refine FC.Head.head_wp_load rfl (drv1_load_array32_mul4 hb_so hml_so) ?_; c0_hstraight
  have hml_aig := blast_aig_focus ($hok).hdr_aig ($hok).hdr_ht
    (blast_so_unfocus ($hok).hdr_so hml_so)
  clear hml_so
  let sa := ($sliceOffs)[(BitVec.ofNat 32 $a).toNat]'ha_so
  let sb := ($sliceOffs)[(BitVec.ofNat 32 $b).toNat]'hb_so
  c0_hcall $hOp
  refine ⟨$hdr, $g, $aigWords, $htSlots, _, $haig, fun _ => ⟨hsa_bd, hsb_bd⟩, hml_aig, ?_⟩
  intro res hdr1 g1 aw1 hts1 m1 hfr1 hext1 _ haig1 _ _ hres hm1
  have hml1 := blast_aig_unfocus (hfr1.aig_ptr.trans ($hok).hdr_aig)
    (hfr1.ht_ptr.trans ($hok).hdr_ht) hm1; clear hm1
  have hok1 := bvWorkspaceOk_of_aigFrame $hok hfr1 haig1
  have hml1_hdr := blast_hdr_left hml1
  c0_hstraight
  refine FC.Head.head_wp_load rfl (load_hdr_oom_ofNat hml1_hdr) ?_; c0_hstraight; clear hml1_hdr
  c0_hsplit
  · c0_hstraight; exact drv1_gate_oom $hinv hok1 haig1 hfr1 hext1 $hno_ne25 $hQ hml1
  · have hoom1 : hdr1.oom = 0#32 := by assumption
    have hres1 := hres hoom1
    have hso_ptr : hdr1.slice_off_ptr = ($hdr).slice_off_ptr :=
      hok1.hdr_so.trans ($hok).hdr_so.symm
    have hml_so1 := blast_so_focus hok1.hdr_so hml1; clear hml1
    rw [hso_ptr] at hml_so1
    have hni_so : ($nodeIdx).toNat < ($sliceOffs).length := by rw [hok1.so_len]; exact $hni_lt
    c0_hstraight
    refine FC.Head.head_wp_store rfl rfl (drv1_store_array32_mul4 res hni_so hml_so1)
      fun _ hm2 => ?_; c0_hstraight
    refine drv1_gate_ok $hoom0 $hinv $hni_lt $hok hok1 haig1 hfr1 hext1 hoom1 $hno_ne25 $hnd_gt
      hres1.1 (fun assign => ?_) hm2 $hQ
    have hraw := hres1.2 (atomAssign $progBytes assign)
    dsimp only at hraw
    rw [hraw, ha_ev assign, hb_ev assign]; rfl))

/-! ## 3. `bv_eval_node_wp` -/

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
  have hok := hinv.ws_ok
  have hp := hinv.parsed
  have haig := hinv.aig_inv
  have hfit := hinv.prog_fit
  have hn_lt : nodeIdx.toNat < u32At progBytes 3 := by rw [← hinv.nn_eq]; exact hni_lt
  have hm_bytes : (bytes progPtr progBytes ⋆
      (bvBlastMemAt h cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R)) m := sep_ac hm
  have hm_hdr := blast_hdr_left hm
  have hw0 := drv_node_word0_ok hp hinv.nv_eq hinv.nn_eq hinv.nc_eq
    hok.hdr_nv hok.nv_lt hni_lt
  have hw2 := drv_node_word_ok hp hinv.nv_eq hinv.nn_eq hinv.nc_eq
    hok.hdr_nv hok.nv_lt hni_lt 2 2 rfl (by decide)
  have hw3 := drv_node_word_ok hp hinv.nv_eq hinv.nn_eq hinv.nc_eq
    hok.hdr_nv hok.nv_lt hni_lt 3 3 rfl (by decide)
  have hw4 := drv_node_word_ok hp hinv.nv_eq hinv.nn_eq hinv.nc_eq
    hok.hdr_nv hok.nv_lt hni_lt 4 4 rfl (by decide)
  have hfit' : hdr.prog_ptr.toNat + progBytes.length < 2 ^ 64 := by
    rw [hinv.prog_ptr_eq]; exact hfit
  have hm_bytes' : (bytes hdr.prog_ptr progBytes ⋆
      (bvBlastMemAt h cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R)) m := by
    rw [hinv.prog_ptr_eq]; exact hm_bytes
  c0_hstraight
  refine FC.Head.head_wp_load rfl (load_hdr_n_vars_ofNat hm_hdr) ?_; c0_hstraight
  refine FC.Head.head_wp_load rfl (load_hdr_n_cwords_ofNat hm_hdr) ?_; c0_hstraight
  refine FC.Head.head_wp_load rfl (load_hdr_prog_ptr_ofNat hm_hdr) ?_; c0_hstraight
  c0_hcall hRead
  refine ⟨progBytes, _, hfit', hw0.2, hm_bytes', ?_⟩
  c0_hstraight
  refine FC.Head.head_wp_load rfl (load_hdr_prog_ptr_ofNat hm_hdr) ?_; c0_hstraight
  c0_hcall hRead
  refine ⟨progBytes, _, hfit', hw2.2, hm_bytes', ?_⟩
  c0_hstraight
  refine FC.Head.head_wp_load rfl (load_hdr_prog_ptr_ofNat hm_hdr) ?_; c0_hstraight
  c0_hcall hRead
  refine ⟨progBytes, _, hfit', hw3.2, hm_bytes', ?_⟩
  c0_hstraight
  refine FC.Head.head_wp_load rfl (load_hdr_prog_ptr_ofNat hm_hdr) ?_; c0_hstraight
  c0_hcall hRead
  refine ⟨progBytes, _, hfit', hw4.2, hm_bytes', ?_⟩
  c0_hstraight
  refine FC.Head.head_wp_load rfl (load_hdr_slice_off_ptr_ofNat hm_hdr) ?_; c0_hstraight
  clear hm_bytes hm_bytes' hm_hdr hfit'
  rw [hw0.1, hw2.1, hw3.1, hw4.1]
  clear hw0 hw2 hw3 hw4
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
  c0_hsplit
  · -- Branch 1: op == BV_OP_BCONST (25)
    have hop25 : op = opBConst := by unfold opBConst; c0_bv_omega [hop_lt]
    clear hc
    have hno_op : u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
        5 * nodeIdx.toNat) = opBConst := by
      rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop25
    have hbc := parsed_node_bconst hp hn_lt hno_op
    dsimp only at hbc
    rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq] at hbc
    rcases hbc with ⟨ha_2, hnd_bc⟩
    have hml_so := blast_so_focus hok.hdr_so hm; clear hm
    have hni_so : nodeIdx.toNat < sliceOffs.length := by rw [hok.so_len]; exact hni_lt
    c0_hstraight
    refine FC.Head.head_wp_store rfl rfl (drv1_store_array32_mul4 _ hni_so hml_so)
      fun _ hm2 => ?_; c0_hstraight
    exact drv1_bconst_post hoom0 hni_lt hok haig hinv ha_lt ha_2 ha_eq hnd_bc hm2 hQ
  · have hop_ne25 : op ≠ opBConst := fun h => by
      apply hc; subst h; unfold opBConst; decide
    have hno_ne25 : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat +
        5 * nodeIdx.toNat) ≠ opBConst := by
      rw [hop_eq]; exact hop_ne25
    clear hc; c0_hstraight; c0_hsplit
    · -- Branch 2: op == BV_OP_BNOT (26)
      have hop26 : op = opBNot := by unfold opBNot; c0_bv_omega [hop_lt]
      clear hc
      have hno_op : u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
          5 * nodeIdx.toNat) = opBNot := by
        rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop26
      have hbn := parsed_node_bnot hp hn_lt hno_op
      dsimp only at hbn
      rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq] at hbn
      rcases hbn with ⟨ha_lt_ni, _, ea, hga, hnd_bn⟩
      have ha_so : (BitVec.ofNat 32 a).toNat < sliceOffs.length := by
        rw [hok.so_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; omega
      have hnd_a := hinv.prefix_ok hoom0 a ha_lt_ni
      unfold NodeDenotes at hnd_a
      rw [hga] at hnd_a
      rcases hnd_a with ⟨ha_bd, ha_ev⟩
      have hml_so := blast_so_focus hok.hdr_so hm
      clear hm
      have hni_so : nodeIdx.toNat < sliceOffs.length := by rw [hok.so_len]; exact hni_lt
      c0_hstraight
      refine FC.Head.head_wp_load rfl (drv1_load_array32_mul4 ha_so hml_so) ?_; c0_hstraight
      c0_hcall hNot
      dsimp only [bvAigNotSpec]
      let sa := sliceOffs[(BitVec.ofNat 32 a).toNat]'ha_so
      let litv := sa ^^^ 1#32
      let sliceOffs' := sliceOffs.set nodeIdx.toNat litv
      refine FC.Head.head_wp_store rfl rfl (drv1_store_array32_mul4 litv hni_so hml_so)
        fun _ hm2 => ?_; c0_hstraight
      have hsa_get : sa = sliceOffs.getD a 0#32 := by
        dsimp only [sa]; rw [list_getD_eq_getElem _ 0#32]
        simp [BitVec.toNat_ofNat]
      refine drv1_gate_ok hoom0 hinv hni_lt hok hok haig
        (Modifies.refl _ _) (Aig.extends_rfl g)
        hoom0 hno_ne25 hnd_bn ?_ (fun assign => ?_) hm2 hQ
      · rw [bv32_xor1_lsr1]; dsimp only [sa]
        rw [list_getD_eq_getElem _ 0#32]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, haig.aig_len_eq]; exact ha_bd
      · rw [evalLit_xor1]; dsimp only [sa]
        rw [list_getD_eq_getElem _ 0#32]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, ha_ev assign]; rfl
    · have hop_ne26 : op ≠ opBNot := fun h => by
        apply hc; subst h; unfold opBNot; decide
      clear hc; c0_hstraight; c0_hsplit
      · -- Branch 3: op == BV_OP_GATE_AND (27)
        have hop27 : op = opGateAnd := by unfold opGateAnd; c0_bv_omega [hop_lt]
        clear hc
        have hno_op : u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
            5 * nodeIdx.toNat) = opGateAnd := by
          rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop27
        have hgt := parsed_node_gate hp hn_lt
          (by rw [hno_op]; unfold opBNot opGateAnd; decide)
          (by rw [hno_op]; unfold opGateAnd opGateOr; decide)
        dsimp only at hgt
        rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, ha_eq, hb_eq] at hgt
        rcases hgt with ⟨ha_lt_ni, hb_lt_ni, _, _, gt, ea, eb, hgt_eq, _, _, _, hga, hgb, hnd_gt⟩
        rw [hgt_eq hop27] at hnd_gt
        drv1_gate_bin_branch hMkAnd hok haig hinv hoom0 hni_lt ha_lt ha_lt_ni hb_lt hb_lt_ni
          hga hgb hnd_gt hno_ne25 hm hQ sliceOffs a b hdr g aigWords htSlots nodeIdx progBytes
      · have hop_ne27 : op ≠ opGateAnd := fun h => by
          apply hc; subst h; unfold opGateAnd; decide
        clear hc; c0_hstraight; c0_hsplit
        · -- Branch 4: op == BV_OP_GATE_XOR (28)
          have hop28 : op = opGateXor := by unfold opGateXor; c0_bv_omega [hop_lt]
          clear hc
          have hno_op : u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
              5 * nodeIdx.toNat) = opGateXor := by
            rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop28
          have hgt := parsed_node_gate hp hn_lt
            (by rw [hno_op]; unfold opBNot opGateXor; decide)
            (by rw [hno_op]; unfold opGateXor opGateOr; decide)
          dsimp only at hgt
          rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, ha_eq, hb_eq] at hgt
          rcases hgt with ⟨ha_lt_ni, hb_lt_ni, _, _, gt, ea, eb, _, hgt_eq, _, _, hga, hgb, hnd_gt⟩
          rw [hgt_eq hop28] at hnd_gt
          drv1_gate_bin_branch hXor hok haig hinv hoom0 hni_lt ha_lt ha_lt_ni hb_lt hb_lt_ni
            hga hgb hnd_gt hno_ne25 hm hQ sliceOffs a b hdr g aigWords htSlots nodeIdx progBytes
        · have hop_ne28 : op ≠ opGateXor := fun h => by
            apply hc; subst h; unfold opGateXor; decide
          clear hc; c0_hstraight; c0_hsplit
          · -- Branch 5: op == BV_OP_GATE_BEQ (29)
            have hop29 : op = opGateBeq := by unfold opGateBeq; c0_bv_omega [hop_lt]
            clear hc
            have hno_op : u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                5 * nodeIdx.toNat) = opGateBeq := by
              rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop29
            have hgt := parsed_node_gate hp hn_lt
              (by rw [hno_op]; unfold opBNot opGateBeq; decide)
              (by rw [hno_op]; unfold opGateBeq opGateOr; decide)
            dsimp only at hgt
            rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, ha_eq, hb_eq] at hgt
            rcases hgt with
              ⟨ha_lt_ni, hb_lt_ni, _, _, gt, ea, eb, _, _, hgt_eq, _, hga, hgb, hnd_gt⟩
            rw [hgt_eq hop29] at hnd_gt
            drv1_gate_bin_branch hBeq hok haig hinv hoom0 hni_lt ha_lt ha_lt_ni hb_lt hb_lt_ni
              hga hgb hnd_gt hno_ne25 hm hQ sliceOffs a b hdr g aigWords htSlots nodeIdx progBytes
          · have hop_ne29 : op ≠ opGateBeq := fun h => by
              apply hc; subst h; unfold opGateBeq; decide
            clear hc; c0_hstraight; c0_hsplit
            · -- Branch 6: op == BV_OP_GATE_OR (30)
              have hop30 : op = opGateOr := by unfold opGateOr; c0_bv_omega [hop_lt]
              clear hc
              have hno_op : u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                  5 * nodeIdx.toNat) = opGateOr := by
                rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop30
              have hgt := parsed_node_gate hp hn_lt
                (by rw [hno_op]; unfold opBNot opGateOr; decide)
                (by rw [hno_op]; unfold opGateOr; decide)
              dsimp only at hgt
              rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, ha_eq, hb_eq] at hgt
              rcases hgt with
                ⟨ha_lt_ni, hb_lt_ni, _, _, gt, ea, eb, _, _, _, hgt_eq, hga, hgb, hnd_gt⟩
              rw [hgt_eq hop30] at hnd_gt
              drv1_gate_bin_branch hOr hok haig hinv hoom0 hni_lt ha_lt ha_lt_ni hb_lt hb_lt_ni
                hga hgb hnd_gt hno_ne25 hm hQ sliceOffs a b hdr g aigWords htSlots nodeIdx progBytes
            · have hop_ne30 : op ≠ opGateOr := fun h => by
                apply hc; subst h; unfold opGateOr; decide
              clear hc; c0_hstraight; c0_hsplit
              · -- Branch 7: op == BV_OP_ITE (31)
                have hop31 : op = opIte := by unfold opIte; c0_bv_omega [hop_lt]
                clear hc
                have hno_op : u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                    5 * nodeIdx.toNat) = opIte := by
                  rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop31
                have hite := parsed_node_ite hp hn_lt hno_op
                dsimp only at hite
                rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hb_eq, hc_eq] at hite
                rcases hite with
                  ⟨ha_lt_ni, hb_lt_ni, hc_lt_ni, ea, eb, ec, hga, hgb, hgc, hnd_ite⟩
                obtain ⟨ha_so, hsa_get, hsa_bd, ha_ev⟩ :=
                  drv1_child_prep ha_lt ha_lt_ni hoom0 hinv hni_lt hga
                obtain ⟨hb_so, hsb_get, hsb_bd, hb_ev⟩ :=
                  drv1_child_prep hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
                obtain ⟨hc_so, hsc_get, hsc_bd, hc_ev⟩ :=
                  drv1_child_prep hc_lt hc_lt_ni hoom0 hinv hni_lt hgc
                have hml_so := blast_so_focus hok.hdr_so hm; clear hm
                c0_hstraight
                refine FC.Head.head_wp_load rfl (drv1_load_array32_mul4 ha_so hml_so) ?_
                c0_hstraight
                refine FC.Head.head_wp_load rfl (drv1_load_array32_mul4 hb_so hml_so) ?_
                c0_hstraight
                refine FC.Head.head_wp_load rfl (drv1_load_array32_mul4 hc_so hml_so) ?_
                c0_hstraight
                have hml_aig :=
                  blast_aig_focus hok.hdr_aig hok.hdr_ht (blast_so_unfocus hok.hdr_so hml_so)
                clear hml_so
                let sa := sliceOffs[(BitVec.ofNat 32 a).toNat]'ha_so
                let sb := sliceOffs[(BitVec.ofNat 32 b).toNat]'hb_so
                let sc := sliceOffs[(BitVec.ofNat 32 c).toNat]'hc_so
                c0_hcall hIte
                refine ⟨hdr, g, aigWords, htSlots, _, haig,
                  fun _ => ⟨hsa_bd, hsb_bd, hsc_bd⟩, hml_aig, ?_⟩
                intro res hdr1 g1 aw1 hts1 m1 hfr1 hext1 _ haig1 _ _ hres hm1
                have hml1 := blast_aig_unfocus (hfr1.aig_ptr.trans hok.hdr_aig)
                  (hfr1.ht_ptr.trans hok.hdr_ht) hm1; clear hm1
                have hok1 := bvWorkspaceOk_of_aigFrame hok hfr1 haig1
                have hml1_hdr := blast_hdr_left hml1
                c0_hstraight
                refine FC.Head.head_wp_load rfl (load_hdr_oom_ofNat hml1_hdr) ?_; c0_hstraight
                clear hml1_hdr
                c0_hsplit
                · c0_hstraight; exact drv1_gate_oom hinv hok1 haig1 hfr1 hext1 hno_ne25 hQ hml1
                · have hoom1 : hdr1.oom = 0#32 := hc; clear hc
                  have hres1 := hres hoom1
                  have hso_ptr : hdr1.slice_off_ptr = hdr.slice_off_ptr :=
                    hok1.hdr_so.trans hok.hdr_so.symm
                  have hml_so1 := blast_so_focus hok1.hdr_so hml1; clear hml1
                  rw [hso_ptr] at hml_so1
                  have hni_so : nodeIdx.toNat < sliceOffs.length := by
                    rw [hok1.so_len]; exact hni_lt
                  c0_hstraight
                  refine FC.Head.head_wp_store rfl rfl
                    (drv1_store_array32_mul4 res hni_so hml_so1) fun _ hm2 => ?_; c0_hstraight
                  refine drv1_gate_ok hoom0 hinv hni_lt hok hok1 haig1 hfr1 hext1 hoom1 hno_ne25
                    hnd_ite hres1.1 (fun assign => ?_) hm2 hQ
                  have hraw := hres1.2 (atomAssign progBytes assign)
                  change g1.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec res) =
                    cond (g.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec sa))
                      (g.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec sb))
                      (g.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec sc)) at hraw
                  rw [hraw, ha_ev assign, hb_ev assign, hc_ev assign]; rfl
              · -- Branch 8: delegate to core / div_cpop / shift_mul
                have hop_ne31 : op ≠ opIte := fun h => by
                  apply hc; subst h; unfold opIte; decide
                clear hc
                have subCall :
                    (ret : Bool) → (hdr' : BVHdrState) → (g' : Aig) →
                    (sliceOffs' : List (BitVec 32)) → (aigWords' : List (BitVec 64)) →
                    (htSlots' litsPool' : List (BitVec 32)) → (m' : Mem 64) →
                    BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs'
                      aigWords' htSlots' litsPool' →
                    AigInv hdr' g' aigWords' htSlots' → g ≤ g' →
                    hdr'.prog_ptr = progPtr →
                    hdr'.n_cwords = hdr.n_cwords → hdr'.root_node = hdr.root_node →
                    (ret = true → hdr'.oom = 0#32 ∧ BlastEvalInvGen pin cfg progPtr progBytes
                      vars cwords nodes prog hdr' g' atomBases sliceOffs' aigWords' htSlots'
                      litsPool' (nodeIdx.toNat + 1)) →
                    (bytes progPtr progBytes ⋆ bvBlastMemAt h cfg hdr' atomBases
                      sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
                    Q (ret, ⟨⟩) m' :=
                  fun ret hdr' g' sliceOffs' aw' hts' lp' m' hok' haig' hext' hpp'
                    hnc' hrt' htr' hm' =>
                    hQ ret hdr' g' sliceOffs' aw' hts' lp' m' hok' haig' hext' hpp' hnc' hrt'
                      htr' (fun h => absurd h hno_ne25) hm'
                refine wp_join0 (fun ml => ml = m) ?_ ?_
                · intro _ ml hml; subst hml
                  c0_hcall hCore
                  exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, atomBases,
                    sliceOffs, aigWords, htSlots, litsPool, R, hh_eq, hni_lt, hoom0, hinv, hm,
                    subCall⟩
                · intro J1 hJ1
                  c0_hsteps_nogrp
                  all_goals first
                    | exact hJ1 m rfl
                    | (refine wp_join0 (fun ml => ml = m) ?_ ?_
                       · intro _ ml hml; subst hml
                         c0_hcall hDivCpop
                         exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g,
                           atomBases, sliceOffs, aigWords, htSlots, litsPool, R, hh_eq, hni_lt,
                           hoom0, hinv, hm, subCall⟩
                       · intro J2 hJ2
                         c0_hsteps_nogrp
                         all_goals first
                           | exact hJ2 m rfl
                           | (c0_hcall hShiftMul
                              exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g,
                                atomBases, sliceOffs, aigWords, htSlots, litsPool, R, hh_eq, hni_lt,
                                hoom0, hinv, hm, subCall⟩))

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

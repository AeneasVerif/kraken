/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_up
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_deactivate_variable` (`Proofs.Internal.kissat_deactivate_variable`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

private structure HdrEq (a b : FullHdr) : Prop where
  eq : a = b

private structure CfgEq (a b : FullHdr) : Prop where
  eq : a.cfg = b.cfg

private theorem cfgEq_of_eq {a b c : FullHdr} (heq : a = b) (hcfg : b.cfg = c.cfg) :
    CfgEq a c :=
  ⟨by rw [heq]; exact hcfg⟩

private theorem cv_of_hdrEq {a b : FullHdr} (heq : a = b) : a.cur_vars = b.cur_vars := by
  rw [heq]

private theorem cfg_unass (h : FullHdr) (x : BitVec 64) : (h.set_unassigned x).cfg = h.cfg := by
  cases h; rfl

private theorem cfg_q2 (h : FullHdr) (a b : BitVec 64) :
    ((h.set_q_search_idx a).set_q_search_stamp b).cfg = h.cfg := by cases h; rfl

private theorem cv_q2 (h : FullHdr) (a b : BitVec 64) :
    ((h.set_q_search_idx a).set_q_search_stamp b).cur_vars = h.cur_vars := by cases h; rfl

private theorem cfg_qf (h : FullHdr) (a : BitVec 64) : (h.set_q_first a).cfg = h.cfg := by
  cases h; rfl

private theorem cv_qf (h : FullHdr) (a : BitVec 64) :
    (h.set_q_first a).cur_vars = h.cur_vars := by cases h; rfl

private theorem cfg_ql (h : FullHdr) (a : BitVec 64) : (h.set_q_last a).cfg = h.cfg := by
  cases h; rfl

private theorem cfg_q4 (h : FullHdr) (a b c d : BitVec 64) :
    ((((h.set_q_search_idx a).set_q_search_stamp b).set_q_first c).set_q_last d).cfg = h.cfg := by
  cases h; rfl

private theorem cv_q4 (h : FullHdr) (a b c d : BitVec 64) :
    ((((h.set_q_search_idx a).set_q_search_stamp b).set_q_first c).set_q_last d).cur_vars =
      h.cur_vars := by cases h; rfl

private theorem cfg_hl (h : FullHdr) (a : BitVec 64) : (h.set_heap_len a).cfg = h.cfg := by
  cases h; rfl

private theorem cv_hl (h : FullHdr) (a : BitVec 64) :
    (h.set_heap_len a).cur_vars = h.cur_vars := by cases h; rfl

private theorem q4_assoc (h1 : FullHdr) (qsi qss qf ql : BitVec 64) :
    ((((h1.set_q_search_idx qsi).set_q_search_stamp qss).set_q_first qf).set_q_last ql) =
      ((((h1.set_q_search_idx qsi).set_q_search_stamp qss).set_q_first qf).set_q_last ql) := rfl

private theorem zext32_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

private theorem bv64_zext_mul4_div4 (v : BitVec 32) :
    (BitVec.setWidth 64 v * 4#64).toNat / 4 = v.toNat := by
  have hv := zext32_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  rw [BitVec.toNat_mul, hv, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : v.toNat * 4 < 2 ^ 64)]
  omega

private theorem bv64_zext_shl1_div1 (v : BitVec 32) :
    (BitVec.setWidth 64 v <<< (1 : Nat)).toNat / 1 = 2 * v.toNat := by
  have hv := zext32_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  rw [Nat.div_one, BitVec.toNat_shiftLeft, hv, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : v.toNat * 2 ^ 1 < 2 ^ 64)]
  omega

private theorem bv64_sub1_mul4_div4 {n cv : BitVec 64}
    (hcv32 : cv.toNat < 2 ^ 32) (hpos : 0 < n.toNat) (hle : n.toNat ≤ cv.toNat) :
    ((n - 1#64) * 4#64).toNat / 4 = n.toNat - 1 := by
  have hsub : (n - 1#64).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]
    have h1 : 2 ^ 64 - 1 + n.toNat = (n.toNat - 1) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hsub, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : (n.toNat - 1) * 4 < 2 ^ 64)]
  omega

private def deactStage1Mem (p : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl

private def deactFixed6 (h : FullHdr) (qp qn qs hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) : Mem 64 → Prop :=
  array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
  array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.heap hp ⋆
  array (t := i32) h.pos ps ⋆ array64 h.score sc

private def deactVmtfMem (p : BitVec 64) (h : FullHdr)
    (qp qn qs : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i32) h.q_prev qp ⋆
  array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs

private def deactVmtfFixed (h : FullHdr) (vals : List (BitVec 8))
    (fl hp ps : List (BitVec 32)) (sc : List (BitVec 64)) : Mem 64 → Prop :=
  array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
  array (t := i32) h.heap hp ⋆ array (t := i32) h.pos ps ⋆ array64 h.score sc

private def deactHeapFixed (h : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
  array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
  array (t := i32) h.q_stamp qs

private theorem deactivateMem_eq_stage1 (p : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop) :
    (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) =
      (deactStage1Mem p h vals fl ⋆ (deactFixed6 h qp qn qs hp ps sc ⋆ R)) := by
  funext m; apply propext; constructor
  · intro hm; unfold deactivateMem at hm; unfold deactStage1Mem deactFixed6; exact sep_ac hm
  · intro hm; unfold deactStage1Mem deactFixed6 at hm; unfold deactivateMem; exact sep_ac hm

private theorem deactivateMem_eq_vmtf (p : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop) :
    (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) =
      (deactVmtfMem p h qp qn qs ⋆ (deactVmtfFixed h vals fl hp ps sc ⋆ R)) := by
  funext m; apply propext; constructor
  · intro hm; unfold deactivateMem at hm; unfold deactVmtfMem deactVmtfFixed; exact sep_ac hm
  · intro hm; unfold deactVmtfMem deactVmtfFixed at hm; unfold deactivateMem; exact sep_ac hm

private theorem deactivateMem_eq_heap (p : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop) :
    (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) =
      (HeapMem p h hp ps sc ⋆ (deactHeapFixed h vals fl qp qn qs ⋆ R)) := by
  funext m; apply propext; constructor
  · intro hm; unfold deactivateMem at hm; unfold HeapMem deactHeapFixed; exact sep_ac hm
  · intro hm; unfold HeapMem deactHeapFixed at hm; unfold deactivateMem; exact sep_ac hm

private theorem deactStage1Mem_cfg {p : BitVec 64} {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (vals : List (BitVec 8)) (fl : List (BitVec 32)) :
    deactStage1Mem p h1 vals fl =
      (Eq (h1.At p) ⋆ array (t := i8) h2.values vals ⋆ array (t := i32) h2.flags fl) := by
  have hv : h1.values = h2.values := congrArg FullHdrCfg.values hc
  have hfl : h1.flags = h2.flags := congrArg FullHdrCfg.flags hc
  simp only [deactStage1Mem, hv, hfl]

private theorem deactFixed6_cfg {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    deactFixed6 h1 qp qn qs hp ps sc = deactFixed6 h2 qp qn qs hp ps sc := by
  have hqp : h1.q_prev = h2.q_prev := congrArg FullHdrCfg.q_prev hc
  have hqn : h1.q_next = h2.q_next := congrArg FullHdrCfg.q_next hc
  have hqs : h1.q_stamp = h2.q_stamp := congrArg FullHdrCfg.q_stamp hc
  have hhp : h1.heap = h2.heap := congrArg FullHdrCfg.heap hc
  have hps : h1.pos = h2.pos := congrArg FullHdrCfg.pos hc
  have hsc : h1.score = h2.score := congrArg FullHdrCfg.score hc
  simp only [deactFixed6, hqp, hqn, hqs, hhp, hps, hsc]

private theorem deactVmtfFixed_cfg {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (vals : List (BitVec 8)) (fl hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    deactVmtfFixed h1 vals fl hp ps sc = deactVmtfFixed h2 vals fl hp ps sc := by
  have hv : h1.values = h2.values := congrArg FullHdrCfg.values hc
  have hfl : h1.flags = h2.flags := congrArg FullHdrCfg.flags hc
  have hhp : h1.heap = h2.heap := congrArg FullHdrCfg.heap hc
  have hps : h1.pos = h2.pos := congrArg FullHdrCfg.pos hc
  have hsc : h1.score = h2.score := congrArg FullHdrCfg.score hc
  simp only [deactVmtfFixed, hv, hfl, hhp, hps, hsc]

private theorem deactHeapFixed_cfg {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (vals : List (BitVec 8)) (fl qp qn qs : List (BitVec 32)) :
    deactHeapFixed h1 vals fl qp qn qs = deactHeapFixed h2 vals fl qp qn qs := by
  have hv : h1.values = h2.values := congrArg FullHdrCfg.values hc
  have hfl : h1.flags = h2.flags := congrArg FullHdrCfg.flags hc
  have hqp : h1.q_prev = h2.q_prev := congrArg FullHdrCfg.q_prev hc
  have hqn : h1.q_next = h2.q_next := congrArg FullHdrCfg.q_next hc
  have hqs : h1.q_stamp = h2.q_stamp := congrArg FullHdrCfg.q_stamp hc
  simp only [deactHeapFixed, hv, hfl, hqp, hqn, hqs]

private theorem deactVmtfMem_cfg {p : BitVec 64} {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (qp qn qs : List (BitVec 32)) :
    deactVmtfMem p h1 qp qn qs =
      (Eq (h1.At p) ⋆ array (t := i32) h2.q_prev qp ⋆
        array (t := i32) h2.q_next qn ⋆ array (t := i32) h2.q_stamp qs) := by
  have hqp : h1.q_prev = h2.q_prev := congrArg FullHdrCfg.q_prev hc
  have hqn : h1.q_next = h2.q_next := congrArg FullHdrCfg.q_next hc
  have hqs : h1.q_stamp = h2.q_stamp := congrArg FullHdrCfg.q_stamp hc
  simp only [deactVmtfMem, hqp, hqn, hqs]

private theorem deact_stage1_to_vmtf {p : BitVec 64} {h1 h : FullHdr} (hc : h1.cfg = h.cfg)
    {vals : List (BitVec 8)} {fl1 qp qn qs hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h1.toBytes.At p) ⋆
      (array (t := i8) h.values vals ⋆
        (array (t := i32) h.flags fl1 ⋆
          (deactFixed6 h qp qn qs hp ps sc ⋆ R)))) m) :
    (deactVmtfMem p h1 qp qn qs ⋆ (deactVmtfFixed h vals fl1 hp ps sc ⋆ R)) m := by
  rw [deactVmtfMem_cfg hc]
  unfold deactFixed6 at hm
  unfold deactVmtfFixed
  dsimp only [FullHdr.At]
  exact sep_ac hm

@[expose] public def DeactCompat (h0 h1 : FullHdr)
    (vals0 vals1 : List (BitVec 8))
    (fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1 : List (BitVec 32))
    (sc0 sc1 : List (BitVec 64)) : Prop :=
  h1 = ((((((h0.set_unassigned h1.unassigned).set_q_search_idx h1.q_search_idx).set_q_search_stamp
    h1.q_search_stamp).set_q_first h1.q_first).set_q_last h1.q_last).set_heap_len h1.heap_len) ∧
  vals1 = vals0 ∧ fl1.length = fl0.length ∧ qp1.length = qp0.length ∧
  qn1.length = qn0.length ∧ qs1 = qs0 ∧ hp1.length = hp0.length ∧
  ps1.length = ps0.length ∧ sc1 = sc0

@[expose] public def DeactHeapCall (fn : Sym) (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 8) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 64) → (Mem 64 → Prop) → Prop) : Prop :=
  ∀ p (v : BitVec 32) h vals fl qp qn qs hp ps sc R m Q X,
    P p h vals fl qp qn qs hp ps sc R →
    h.cur_vars.toNat < 2 ^ 32 → v.toNat < h.cur_vars.toNat →
    h.cur_vars.toNat ≤ hp.length → h.cur_vars.toNat ≤ ps.length →
    h.cur_vars.toNat ≤ sc.length →
    (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) m →
    (∀ hp' ps' m', hp'.length = hp.length → ps'.length = ps.length →
      (deactivateMem p h vals fl qp qn qs hp' ps' sc ⋆ R) m' → Q () m') →
    Γ fn [i64, i32] [] (p, v, ()) m Q X

private theorem heapMem_cfg {p : BitVec 64} {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    HeapMem p h1 hp ps sc =
      (Eq (h1.At p) ⋆ array (t := i32) h2.heap hp ⋆
        array (t := i32) h2.pos ps ⋆ array64 h2.score sc) := by
  have hhp : h1.heap = h2.heap := congrArg FullHdrCfg.heap hc
  have hps : h1.pos = h2.pos := congrArg FullHdrCfg.pos hc
  have hsc : h1.score = h2.score := congrArg FullHdrCfg.score hc
  simp only [HeapMem, hhp, hps, hsc]

@[expose] public def DeactDownCall (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 8) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (Final : Mem 64 → Prop) : Prop :=
  ∀ p (v : BitVec 32) h vals fl qp qn qs hp ps sc R m Q X,
    P p h vals fl qp qn qs hp ps sc R →
    h.cur_vars.toNat < 2 ^ 32 → v.toNat < h.cur_vars.toNat →
    h.cur_vars.toNat ≤ hp.length → h.cur_vars.toNat ≤ ps.length →
    h.cur_vars.toNat ≤ sc.length →
    (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) m →
    (∀ hp' ps' m', hp'.length = hp.length → ps'.length = ps.length →
      (deactivateMem p h vals fl qp qn qs hp' ps' sc ⋆ R) m' → Final m') →
    (∀ m', Final m' → Q () m') →
    Γ "kissat_bubble_down" [i64, i32] [] (p, v, ()) m Q X

private theorem deactCompat_cfg_pres {h0 h1 h2 h3 : FullHdr} {u1 qsi qss qf ql hl : BitVec 64}
    {vals : List (BitVec 8)} {fl fl1 qp qp2 qn qn2 qs hp hp3 ps ps3 : List (BitVec 32)}
    {sc : List (BitVec 64)}
    (hh1 : h1 = h0.set_unassigned u1)
    (hh2 : h2 = (((h1.set_q_search_idx qsi).set_q_search_stamp qss).set_q_first qf).set_q_last ql)
    (hh3 : h3 = h2.set_heap_len hl) (_hcfg : CfgEq h3 h0) (_hcv : h3.cur_vars = h0.cur_vars)
    (lfl1 : fl1.length = fl.length) (lqp2 : qp2.length = qp.length) (lqn2 : qn2.length = qn.length)
    (lhp3 : hp3.length = hp.length) (lps3 : ps3.length = ps.length) :
    DeactCompat h0 h3 vals vals fl fl1 qp qp2 qn qn2 qs qs hp hp3 ps ps3 sc sc := by
  have he : h3 = (((((h0.set_unassigned u1).set_q_search_idx qsi).set_q_search_stamp
      qss).set_q_first qf).set_q_last ql).set_heap_len hl := by rw [hh3, hh2, hh1]
  exact ⟨by rw [he]; cases h0; rfl, rfl, lfl1, lqp2, lqn2, rfl, lhp3, lps3, rfl⟩

private theorem deact_vmtf_q2_step {p : BitVec 64} {h h1 : FullHdr} {qp qn qs : List (BitVec 32)}
    {Rfix : Mem 64 → Prop} {m : Mem 64} (qsi qss : BitVec 64) (h1c : CfgEq h1 h)
    (hm : (Eq (((h1.set_q_search_idx qsi).set_q_search_stamp qss).At p) ⋆
      array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
      array (t := i32) h.q_stamp qs ⋆ Rfix) m) :
    ∃ (hs2 : FullHdr) (qsi2 qss2 : BitVec 64),
      HdrEq hs2 ((h1.set_q_search_idx qsi2).set_q_search_stamp qss2) ∧
      (deactVmtfMem p hs2 qp qn qs ⋆ Rfix) m := by
  let hs2 := (h1.set_q_search_idx qsi).set_q_search_stamp qss
  have hs2_cfg : CfgEq hs2 h := ⟨by rw [cfg_q2]; exact h1c.eq⟩
  refine ⟨hs2, qsi, qss, ⟨rfl⟩, ?_⟩
  rw [deactVmtfMem_cfg hs2_cfg.eq]
  exact hm

/-- Generic WP soundness proof for `kissat_deactivate_variable`. -/
public theorem kissat_deactivate_variable_wp_gen (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 8) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (hUp : DeactHeapCall "kissat_bubble_up" Γ P)
    {p : BitVec 64} {v flag : BitVec 32} {h : FullHdr}
    {vals : List (BitVec 8)} {fl qp qn qs hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hDown : DeactDownCall Γ P (Q ()))
    (hCompat : ∀ p h0 h1 vals0 vals1 fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1 sc0 sc1 R,
      DeactCompat h0 h1 vals0 vals1 fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1 sc0 sc1 →
      P p h0 vals0 fl0 qp0 qn0 qs0 hp0 ps0 sc0 R →
      P p h1 vals1 fl1 qp1 qn1 qs1 hp1 ps1 sc1 R)
    (hcv32 : h.cur_vars.toNat < 2 ^ 32)
    (hvals : 2 * h.cur_vars.toNat ≤ vals.length) (hfl : h.cur_vars.toNat ≤ fl.length)
    (hqp : h.cur_vars.toNat ≤ qp.length) (hqn : h.cur_vars.toNat ≤ qn.length)
    (hqs : h.cur_vars.toNat ≤ qs.length) (hhp : h.cur_vars.toNat ≤ hp.length)
    (hps : h.cur_vars.toNat ≤ ps.length) (hsc : h.cur_vars.toNat ≤ sc.length)
    (hP : v.toNat < h.cur_vars.toNat → P p h vals fl qp qn qs hp ps sc R)
    (hm : (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) m)
    (hQ : if h.cur_vars.toNat ≤ v.toNat then Q () m else
      ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
        fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
        hp'.length = hp.length → ps'.length = ps.length →
        (deactivateMem p
          ((((((h.set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first
            qf').set_q_last ql').set_heap_len hl') vals fl' qp' qn' qs hp' ps' sc ⋆ R) m' →
        Q () m') :
    Func.wp Γ kissat_deactivate_variable_body (p, v, flag, ()) m Q X := by
  have hz32 := zext32_toNat v
  have hv_m4 := bv64_zext_mul4_div4 v
  have hv_s1 := bv64_zext_shl1_div1 v
  unfold Func.wp kissat_deactivate_variable_body
  rw [deactivateMem_eq_stage1] at hm
  dsimp only [deactStage1Mem] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hvp := v.isLt
        have hle : h.cur_vars.toNat ≤ v.toNat := by omega
        rw [ite_eq_left hle] at hQ
        exact hQ
    · ftactic =>
        have hvp := v.isLt
        have hlt : v.toNat < h.cur_vars.toNat := by omega
        rw [ite_eq_right (by omega)] at hQ
        have hv_fl : v.toNat < fl.length := by omega
        have hv_vals : 2 * v.toNat < vals.length := by omega
        refine wp_join_group (ts := []) (fun _ m1 =>
          ∃ (h1 : FullHdr) (unass1 : BitVec 64),
            HdrEq h1 (h.set_unassigned unass1) ∧
            (deactivateMem p h1 vals fl qp qn qs hp ps sc ⋆ R) m1) ?_ ?_
        · rintro _ ⟨⟩ m1 ⟨h1, unass1, hh1, hm1⟩
          rw [Blocks.get_here]
          have h1_cfg : CfgEq h1 h := cfgEq_of_eq hh1.eq (cfg_unass h unass1)
          have h1_cv : h1.cur_vars = h.cur_vars := by rw [hh1.eq]; cases h; rfl
          have h1_qp : h1.q_prev = h.q_prev := congrArg FullHdrCfg.q_prev h1_cfg.eq
          have h1_qn : h1.q_next = h.q_next := congrArg FullHdrCfg.q_next h1_cfg.eq
          have h1_qs : h1.q_stamp = h.q_stamp := congrArg FullHdrCfg.q_stamp h1_cfg.eq
          have h1_hp : h1.heap = h.heap := congrArg FullHdrCfg.heap h1_cfg.eq
          have h1_ps : h1.pos = h.pos := congrArg FullHdrCfg.pos h1_cfg.eq
          rw [deactivateMem_eq_stage1, deactStage1Mem_cfg h1_cfg.eq,
            deactFixed6_cfg h1_cfg.eq] at hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              subst_vars
              let fl1 := fl.set v.toNat ((fl[v.toNat] &&& ~~~1#32) ||| flag)
              have lfl1 : fl1.length = fl.length := by simp [fl1]
              have hv_qp : v.toNat < qp.length := by omega
              have hv_qn : v.toNat < qn.length := by omega
              rename_i hm1f
              clear hm1
              replace hm1f := deact_stage1_to_vmtf h1_cfg.eq hm1f
              dsimp only [deactVmtfMem] at hm1f
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := []) (fun _ m2 =>
                    ∃ (h2 : FullHdr) (qsi2 qss2 qf2 ql2 : BitVec 64)
                      (qp2 qn2 : List (BitVec 32)),
                      HdrEq h2 ((((h1.set_q_search_idx qsi2).set_q_search_stamp qss2).set_q_first
                        qf2).set_q_last ql2) ∧
                      qp2.length = qp.length ∧ qn2.length = qn.length ∧
                      (deactivateMem p h2 vals fl1 qp2 qn2 qs hp ps sc ⋆ R) m2) ?_ ?_
                  · rintro _ ⟨⟩ m2 ⟨h2, qsi2, qss2, qf2, ql2, qp2, qn2, hh2, lqp2, lqn2, hm2⟩
                    rw [Blocks.get_here]
                    have h2_cfg : CfgEq h2 h :=
                      ⟨by rw [hh2.eq, cfg_q4]; exact h1_cfg.eq⟩
                    have h2_cv : h2.cur_vars = h.cur_vars := by
                      rw [hh2.eq, cv_q4]; exact h1_cv
                    have h2_hp : h2.heap = h.heap := congrArg FullHdrCfg.heap h2_cfg.eq
                    have h2_ps : h2.pos = h.pos := congrArg FullHdrCfg.pos h2_cfg.eq
                    have hv_ps : v.toNat < ps.length := by omega
                    rw [deactivateMem_eq_heap, heapMem_cfg h2_cfg.eq,
                      deactHeapFixed_cfg h2_cfg.eq] at hm2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := []) (fun _ m3 =>
                          Q () m3 ∨
                          ∃ (h3 : FullHdr) (hl3 : BitVec 64) (hp3 ps3 : List (BitVec 32)),
                            HdrEq h3 (h2.set_heap_len hl3) ∧
                            hp3.length = hp.length ∧ ps3.length = ps.length ∧
                            (deactivateMem p h3 vals fl1 qp2 qn2 qs hp3 ps3 sc ⋆ R) m3) ?_ ?_
                        · rintro _ ⟨⟩ m3 (hf | ⟨h3, hl3, hp3, ps3, hh3, lhp3, lps3, hm3⟩)
                          · rw [Blocks.get_here]; exact hf
                          · rw [Blocks.get_here]
                            rw [hh3.eq, hh2.eq, hh1.eq] at hm3
                            exact hQ unass1 qsi2 qss2 qf2 ql2 hl3 fl1 qp2 qn2 hp3 ps3 m3
                              lfl1 lqp2 lqn2 lhp3 lps3 hm3
                        · intro Jd hJd
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hcv_m : h2.cur_vars.toNat = h.cur_vars.toNat := by rw [h2_cv]
                                have hn_pos' : 0 < h2.heap_len.toNat := by omega
                                have hn_le' : h2.heap_len.toNat ≤ h.cur_vars.toNat := by omega
                                have hn_sub1_m4 := bv64_sub1_mul4_div4 hcv32 hn_pos' hn_le'
                                have hn_sub1_lt : h2.heap_len.toNat - 1 < hp.length := by omega
                                have hp_m4 := bv64_zext_mul4_div4 ps[v.toNat]
                                have hpslt := (ps[v.toNat]).isLt
                                have hp_lt' : ps[v.toNat].toNat < h2.heap_len.toNat := by omega
                                obtain ⟨h3, hh3⟩ : ∃ h3 : FullHdr,
                                    HdrEq h3 (h2.set_heap_len (h2.heap_len - 1#64)) :=
                                  ⟨_, ⟨rfl⟩⟩
                                have h3_cfg : CfgEq h3 h :=
                                  ⟨by rw [hh3.eq, cfg_hl]; exact h2_cfg.eq⟩
                                have h3_cv : h3.cur_vars = h.cur_vars := by
                                  rw [hh3.eq, cv_hl]; exact h2_cv
                                refine wp_join_group (ts := []) (fun _ m3 =>
                                  Q () m3 ∨
                                  ∃ (h3' : FullHdr) (hl3 : BitVec 64)
                                      (hp3 ps3 : List (BitVec 32)),
                                    HdrEq h3' (h2.set_heap_len hl3) ∧
                                    hp3.length = hp.length ∧ ps3.length = ps.length ∧
                                    (deactivateMem p h3' vals fl1 qp2 qn2 qs hp3 ps3 sc ⋆
                                      R) m3) ?_ ?_
                                · rintro _ ⟨⟩ m3 (hf | ⟨h3', hl3, hp3, ps3, hh3', lhp3, lps3, hm3⟩)
                                  · rw [Blocks.get_here, wp_jump]
                                    exact hJd () m3 (Or.inl hf)
                                  · rw [Blocks.get_here, wp_jump]
                                    exact hJd () m3
                                      (Or.inr ⟨h3', hl3, hp3, ps3, hh3', lhp3, lps3, hm3⟩)
                                · intro Jhd hJhd
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        let last__ :=
                                          hp[((h2.heap_len - 1#64) * 4#64).toNat / 4]
                                        have hlast_lt : last__.toNat < h.cur_vars.toNat := by
                                          have hl32 := last__.isLt
                                          dsimp only [last__] at hl32 ⊢
                                          simp only [BitVec.toNat_mul, BitVec.toNat_sub,
                                            BitVec.toNat_ofNat] at *
                                          omega
                                        have hlast_m4 := bv64_zext_mul4_div4 last__
                                        have hlast_lt_ps : last__.toNat <
                                            (ps.set v.toNat 0xFFFFFFFF#32).length := by
                                          simp; omega
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            let hp_sw := hp.set ps[v.toNat].toNat last__
                                            let ps_sw := (ps.set v.toNat 0xFFFFFFFF#32).set
                                              last__.toNat ps[v.toNat]
                                            have hP3 : P p h3 vals fl1 qp2 qn2 qs hp_sw ps_sw
                                                sc R :=
                                              hCompat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                                                (deactCompat_cfg_pres hh1.eq hh2.eq hh3.eq
                                                  h3_cfg h3_cv lfl1 lqp2 lqn2
                                                  (by simp [hp_sw]) (by simp [ps_sw])) (hP hlt)
                                            refine ⟨_, X, hUp p last__ h3 vals fl1 qp2 qn2 qs hp_sw
                                              ps_sw sc R _ _ X hP3
                                              (by rw [h3_cv]; exact hcv32)
                                              (by rw [h3_cv]; exact hlast_lt)
                                              (by rw [h3_cv]; simp [hp_sw]; omega)
                                              (by rw [h3_cv]; simp [ps_sw]; omega)
                                              (by rw [h3_cv]; exact hsc) ?_ ?_,
                                              fun _ _ h => h, fun _ _ _ _ h => h⟩
                                            · rw [deactivateMem_eq_heap, heapMem_cfg h3_cfg.eq,
                                                deactHeapFixed_cfg h3_cfg.eq]
                                              dsimp only [FullHdr.At, HeapMem]
                                              rw [hh3.eq]
                                              framecalc
                                            · intro hp4 ps4 m4 lhp4 lps4 hm4
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  have hP4 : P p h3 vals fl1 qp2 qn2 qs hp4 ps4
                                                      sc R :=
                                                    hCompat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                                                      (deactCompat_cfg_pres hh1.eq hh2.eq hh3.eq
                                                        h3_cfg h3_cv lfl1 lqp2 lqn2
                                                        (by simp [lhp4, hp_sw])
                                                        (by simp [lps4, ps_sw])) (hP hlt)
                                                  have hh_all : h3 = (((((h.set_unassigned unass1
                                                      ).set_q_search_idx qsi2).set_q_search_stamp
                                                      qss2).set_q_first qf2).set_q_last
                                                      ql2).set_heap_len (h2.heap_len - 1#64) := by
                                                    rw [hh3.eq, hh2.eq, hh1.eq]
                                                  refine ⟨_, X, hDown p last__ h3 vals fl1 qp2
                                                    qn2 qs hp4 ps4 sc R _ _ X hP4
                                                    (by rw [h3_cv]; exact hcv32)
                                                    (by rw [h3_cv]; exact hlast_lt)
                                                    (by rw [h3_cv]; simp [lhp4, hp_sw]; omega)
                                                    (by rw [h3_cv]; simp [lps4, ps_sw]; omega)
                                                    (by rw [h3_cv]; exact hsc) hm4
                                                    (fun hp5 ps5 m5 lhp5 lps5 hm5 => by
                                                      rw [hh_all] at hm5
                                                      exact hQ _ _ _ _ _ _ fl1 qp2 qn2 hp5 ps5
                                                        m5 lfl1 lqp2 lqn2
                                                        (by simp [lhp5, lhp4, hp_sw])
                                                        (by simp [lps5, lps4, ps_sw]) hm5)
                                                    ?_,
                                                    fun _ _ h => h, fun _ _ _ _ h => h⟩
                                                  intro m5 hm5
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => exact Or.inl hm5
                                    all_goals
                                      (ftactic =>
                                        refine Or.inr ⟨h3, h2.heap_len - 1#64, hp,
                                          ps.set v.toNat 0xFFFFFFFF#32, hh3, rfl, by simp, ?_⟩
                                        rw [deactivateMem_eq_heap, heapMem_cfg h3_cfg.eq,
                                          deactHeapFixed_cfg h3_cfg.eq]
                                        dsimp only [FullHdr.At]
                                        rw [hh3.eq]
                                        framecalc)
                            all_goals
                              (ftactic =>
                                refine Or.inr ⟨h2, h2.heap_len, hp, ps, ⟨by cases h2; rfl⟩,
                                  rfl, rfl, ?_⟩
                                rw [deactivateMem_eq_heap, heapMem_cfg h2_cfg.eq,
                                  deactHeapFixed_cfg h2_cfg.eq]
                                exact hm2)
                  · intro Jv hJv
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := []) (fun _ mq =>
                          (deactVmtfMem p h1 qp qn qs ⋆
                            (deactVmtfFixed h vals fl1 hp ps sc ⋆ R)) mq) ?_ ?_
                        · rintro _ ⟨⟩ mq hmq
                          rw [Blocks.get_here]
                          clear hm1f
                          dsimp only [deactVmtfMem] at hmq
                          refine wp_join_group (ts := []) (fun _ mq2 =>
                            ∃ (hs2 : FullHdr) (qsi2 qss2 : BitVec 64),
                              HdrEq hs2 ((h1.set_q_search_idx qsi2).set_q_search_stamp qss2) ∧
                              (deactVmtfMem p hs2 qp qn qs ⋆
                                (deactVmtfFixed h vals fl1 hp ps sc ⋆ R)) mq2) ?_ ?_
                          · rintro _ ⟨⟩ mq2 ⟨hs2, qsi2, qss2, hhs2, hmq2⟩
                            rw [Blocks.get_here]
                            have hs2_cfg : CfgEq hs2 h :=
                              ⟨by rw [hhs2.eq, cfg_q2]; exact h1_cfg.eq⟩
                            have hs2_cv : hs2.cur_vars = h.cur_vars := by
                              rw [hhs2.eq, cv_q2]; exact h1_cv
                            rw [deactVmtfMem_cfg hs2_cfg.eq] at hmq2
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_group (ts := []) (fun _ mq3 =>
                                  ∃ (hs3 : FullHdr) (qf3 : BitVec 64) (qn3 : List (BitVec 32)),
                                    HdrEq hs3 (hs2.set_q_first qf3) ∧ qn3.length = qn.length ∧
                                    (deactVmtfMem p hs3 (qp.set v.toNat 0xFFFFFFFF#32) qn3 qs ⋆
                                      (deactVmtfFixed h vals fl1 hp ps sc ⋆ R)) mq3) ?_ ?_
                                · rintro _ ⟨⟩ mq3 ⟨hs3, qf3, qn3, hhs3, lqn3, hmq3⟩
                                  rw [Blocks.get_here]
                                  have hs3_cfg : CfgEq hs3 h :=
                                    ⟨by rw [hhs3.eq, cfg_qf]; exact hs2_cfg.eq⟩
                                  have hs3_cv : hs3.cur_vars = h.cur_vars := by
                                    rw [hhs3.eq, cv_qf]; exact hs2_cv
                                  rw [deactVmtfMem_cfg hs3_cfg.eq] at hmq3
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_group (ts := []) (fun _ mq4 =>
                                        ∃ (h2 : FullHdr) (ql4 : BitVec 64)
                                          (qp4 : List (BitVec 32)),
                                          HdrEq h2 (hs3.set_q_last ql4) ∧ qp4.length = qp.length ∧
                                          (deactVmtfMem p h2 qp4 qn3 qs ⋆
                                            (deactVmtfFixed h vals fl1 hp ps sc ⋆ R)) mq4) ?_ ?_
                                      · rintro _ ⟨⟩ mq4 ⟨h2, ql4, qp4, hh2, lqp4, hmq4⟩
                                        rw [Blocks.get_here, wp_jump]
                                        have h2_cfg : CfgEq h2 h :=
                                          ⟨by rw [hh2.eq, cfg_ql]; exact hs3_cfg.eq⟩
                                        refine hJv () mq4 ⟨h2, qsi2, qss2, qf3, ql4, qp4, qn3,
                                          ⟨by rw [hh2.eq, hhs3.eq, hhs2.eq]⟩, lqp4, lqn3, ?_⟩
                                        rw [deactivateMem_eq_vmtf, deactVmtfFixed_cfg h2_cfg.eq]
                                        exact hmq4
                                      · intro J4 hJ4
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              obtain ⟨h2, hh2⟩ : ∃ h2 : FullHdr,
                                                  HdrEq h2 (hs3.set_q_last
                                                    (BitVec.setWidth 64 qp[v.toNat])) :=
                                                ⟨_, ⟨rfl⟩⟩
                                              have h2_cfg : CfgEq h2 h :=
                                                ⟨by rw [hh2.eq, cfg_ql]; exact hs3_cfg.eq⟩
                                              refine ⟨h2, BitVec.setWidth 64 qp[v.toNat],
                                                qp.set v.toNat 0xFFFFFFFF#32, hh2, by simp, ?_⟩
                                              rw [deactVmtfMem_cfg h2_cfg.eq]
                                              dsimp only [FullHdr.At]
                                              rw [hh2.eq]
                                              framecalc
                                          · ftactic =>
                                              have hnv_idx : (qn[v.toNat]).toNat <
                                                  (qp.set v.toNat 0xFFFFFFFF#32).length := by
                                                have hl32 := (qn[v.toNat]).isLt
                                                have hcv3 := hs3_cv
                                                simp; omega
                                              have hnv_m4 := bv64_zext_mul4_div4 qn[v.toNat]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine ⟨hs3, hs3.q_last,
                                                    (qp.set v.toNat 0xFFFFFFFF#32).set
                                                      (qn[v.toNat]).toNat qp[v.toNat],
                                                    ⟨by cases hs3; rfl⟩, by simp, ?_⟩
                                                  rw [deactVmtfMem_cfg hs3_cfg.eq]
                                                  dsimp only [FullHdr.At]
                                                  framecalc
                                · intro J3 hJ3
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        obtain ⟨hs3, hhs3⟩ : ∃ hs3 : FullHdr,
                                            HdrEq hs3 (hs2.set_q_first
                                              (BitVec.setWidth 64 qn[v.toNat])) :=
                                          ⟨_, ⟨rfl⟩⟩
                                        have hs3_cfg : CfgEq hs3 h :=
                                          ⟨by rw [hhs3.eq, cfg_qf]; exact hs2_cfg.eq⟩
                                        refine ⟨hs3, BitVec.setWidth 64 qn[v.toNat],
                                          qn.set v.toNat 0xFFFFFFFF#32, hhs3, by simp, ?_⟩
                                        rw [deactVmtfMem_cfg hs3_cfg.eq]
                                        dsimp only [FullHdr.At]
                                        rw [hhs3.eq]
                                        framecalc
                                    · ftactic =>
                                        have hpv_idx : (qp[v.toNat]).toNat <
                                            (qn.set v.toNat 0xFFFFFFFF#32).length := by
                                          have hl32 := (qp[v.toNat]).isLt
                                          have hcv2 := hs2_cv
                                          simp; omega
                                        have hpv_m4 := bv64_zext_mul4_div4 qp[v.toNat]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine ⟨hs2, hs2.q_first,
                                              (qn.set v.toNat 0xFFFFFFFF#32).set
                                                (qp[v.toNat]).toNat qn[v.toNat],
                                              ⟨by cases hs2; rfl⟩, by simp, ?_⟩
                                            rw [deactVmtfMem_cfg hs2_cfg.eq]
                                            dsimp only [FullHdr.At]
                                            framecalc
                          · intro J2 hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_join_group (ts := [i32]) (fun xs mq2 =>
                                    xs.1 = (if (BitVec.setWidth 64 qn[v.toNat]).ult h1.cur_vars
                                      then qn[v.toNat] else qp[v.toNat]) ∧
                                    (deactVmtfMem p h1 qp qn qs ⋆
                                      (deactVmtfFixed h vals fl1 hp ps sc ⋆ R)) mq2) ?_ ?_
                                  · rintro _ ⟨srch, ⟨⟩⟩ mq2 ⟨hsrch, hmq2⟩
                                    rw [Blocks.get_here]
                                    rw [deactVmtfMem_cfg h1_cfg.eq] at hmq2
                                    refine wp_join_group (ts := []) (fun _ mq3 =>
                                      ∃ (hs2 : FullHdr) (qsi2 qss2 : BitVec 64),
                                        HdrEq hs2
                                          ((h1.set_q_search_idx qsi2).set_q_search_stamp qss2) ∧
                                        (deactVmtfMem p hs2 qp qn qs ⋆
                                          (deactVmtfFixed h vals fl1 hp ps sc ⋆ R)) mq3) ?_ ?_
                                    · rintro _ ⟨⟩ mq3 ⟨hs2, qsi2, qss2, hhs2, hmq3⟩
                                      rw [Blocks.get_here, wp_jump]
                                      exact hJ2 () mq3 ⟨hs2, qsi2, qss2, hhs2, hmq3⟩
                                    · intro J2' hJ2'
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine deact_vmtf_q2_step 0xFFFFFFFF#64 0#64 h1_cfg ?_
                                            dsimp only [FullHdr.At]; framecalc
                                        · ftactic =>
                                            have hsrch_idx : srch.toNat < qs.length := by
                                              have := srch.isLt; omega
                                            have hsrch_m4 := bv64_zext_mul4_div4 srch
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine deact_vmtf_q2_step (BitVec.setWidth 64 srch)
                                                  (BitVec.setWidth 64 qs[srch.toNat]) h1_cfg ?_
                                                dsimp only [FullHdr.At]; framecalc
                                  · intro Js hJs
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have := qn[v.toNat].isLt
                                          have heq : qp[v.toNat] =
                                              if (BitVec.setWidth 64 qn[v.toNat]).ult h1.cur_vars
                                              then qn[v.toNat] else qp[v.toNat] := by
                                            rw [h1_cv, BitVec.ult, zext32_toNat,
                                              decide_eq_false (by omega)]; rfl
                                          exact ⟨heq, hmq⟩
                                      · ftactic =>
                                          have := qn[v.toNat].isLt
                                          have heq : qn[v.toNat] =
                                              if (BitVec.setWidth 64 qn[v.toNat]).ult h1.cur_vars
                                              then qn[v.toNat] else qp[v.toNat] := by
                                            rw [h1_cv, BitVec.ult, zext32_toNat,
                                              decide_eq_true (by omega)]; rfl
                                          exact ⟨heq, hmq⟩
                              · ftactic =>
                                  refine ⟨h1, h1.q_search_idx, h1.q_search_stamp,
                                    ⟨by cases h1; rfl⟩, hmq⟩
                        · intro Jq hJq
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hm1f
                            · ftactic => exact hm1f
                            · ftactic => exact hm1f
                            · ftactic => exact hm1f
                            · ftactic =>
                                refine ⟨h1, h1.q_search_idx, h1.q_search_stamp, h1.q_first,
                                  h1.q_last, qp, qn, ⟨by cases h1; rfl⟩, rfl, rfl, ?_⟩
                                rw [deactivateMem_eq_vmtf, deactVmtfFixed_cfg h1_cfg.eq]
                                exact hm1f
        · intro J1 hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
                obtain ⟨h1, hh1⟩ : ∃ h1 : FullHdr,
                    HdrEq h1 (h.set_unassigned (h.unassigned - 1#64)) := ⟨_, ⟨rfl⟩⟩
                refine ⟨h1, h.unassigned - 1#64, hh1, ?_⟩
                have h1c : h1.cfg = h.cfg := by rw [hh1.eq]; rfl
                rw [deactivateMem_eq_stage1, deactStage1Mem_cfg h1c, deactFixed6_cfg h1c]
                dsimp only [FullHdr.At]; rw [hh1.eq]; framecalc
            all_goals
              (ftactic =>
                refine ⟨h, h.unassigned, ⟨by cases h; rfl⟩, ?_⟩
                rw [deactivateMem_eq_stage1]; exact hm)

private theorem deactHeapCall_of_spec {fn : Sym} {Γ : Env}
    (hSpec : Γ.Has fn bubbleUpSpec) :
    DeactHeapCall fn Γ (fun _ _ _ _ _ _ _ _ _ _ _ => True) := by
  rintro p v h vals fl qp qn qs hp ps sc R m Q X _ hcv hv hhp hps hsc hm hk
  exact hSpec (p, v, ()) m Q X ⟨h, hp, ps, sc, (deactHeapFixed h vals fl qp qn qs ⋆ R),
    ⟨hcv, hhp, hps, hsc⟩,
    (congrFun (deactivateMem_eq_heap p h vals fl qp qn qs hp ps sc R) m).mp hm,
    fun hp' ps' m' lhp lps hm' => hk hp' ps' m' lhp lps
      ((congrFun (deactivateMem_eq_heap p h vals fl qp qn qs hp' ps' sc R) m').mpr hm')⟩

private theorem deactDownCall_of_spec {Γ : Env}
    (hSpec : Γ.Has "kissat_bubble_down" bubbleDownSpec) (Final : Mem 64 → Prop) :
    DeactDownCall Γ (fun _ _ _ _ _ _ _ _ _ _ _ => True) Final := by
  rintro p v h vals fl qp qn qs hp ps sc R m Q X _ hcv hv hhp hps hsc hm hk1 hk2
  exact hSpec (p, v, ()) m Q X ⟨h, hp, ps, sc, (deactHeapFixed h vals fl qp qn qs ⋆ R),
    ⟨hcv, hhp, hps, hsc⟩,
    (congrFun (deactivateMem_eq_heap p h vals fl qp qn qs hp ps sc R) m).mp hm,
    fun hp' ps' m' lhp lps hm' => hk2 m' (hk1 hp' ps' m' lhp lps
      ((congrFun (deactivateMem_eq_heap p h vals fl qp qn qs hp' ps' sc R) m').mpr hm'))⟩

/-- WP soundness proof for `kissat_deactivate_variable`. -/
public theorem kissat_deactivate_variable_wp (Γ : Env)
    (hUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hDown : Γ.Has "kissat_bubble_down" bubbleDownSpec) :
    ∀ a m Q X, kissatDeactivateVariableSpec a m Q X →
      Func.wp Γ kissat_deactivate_variable_body a m Q X := by
  rintro ⟨p, v, flag, ⟨⟩⟩ m Q X
    ⟨h, vals, fl, qp, qn, qs, hp, ps, sc, R,
      hcv32, hvals, hfl, hqp, hqn, hqs, hhp, hps, hsc, hm, hQ⟩
  exact kissat_deactivate_variable_wp_gen Γ _ (deactHeapCall_of_spec hUp)
    (deactDownCall_of_spec hDown (Q ())) (by intros; trivial)
    hcv32 hvals hfl hqp hqn hqs hhp hps hsc (fun _ => trivial) hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Internal

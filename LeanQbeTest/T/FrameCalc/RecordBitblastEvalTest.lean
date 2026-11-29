/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Src.Header
import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proof.Arena
import LeanQbe.T.Examples.Bitblast.Proof.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proof.OpsCoreHelpers
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbeTest.T.FrameCalc.Budget

/-!
# Level 2 Evaluation: 22-field 128B `BVHdr` (`Bitblast` `Arena` + `OpsCore1`)

Tests `c0_header_record_bytes! "bitblast_internal.h"` (`bytes h (BVHdr.toBytes s)`) on:
1. Arena framing theorems (`bvhdr_to_region`, `bvhdr_region_merge`, `bvHdrMem_eq_toBytes`)
2. All 3 real C0 WP theorems from `Bitblast/Proof/OpsCore1.lean`:
   - `bitwise_gate_branch`
   - `bv_blast_bin_bitwise_wp`
   - `bv_full_adder_carry_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.OpsCore
open LeanQbe.T.Examples.Bitblast.Proof
open scoped LeanQbe.T.FC

namespace FCRecordBitblastEvalTest

/-! ## 1. One-Line `BVHdr` Byte View Generation -/

c0_header_record_bytes! "bitblast_internal.h"

/-! ## 2. Arena Framing Theorems & Legacy Bridge -/

theorem bvhdr_to_region {h : BitVec 64} {s : BVHdr} {m : Mem 64}
    (hm : bytes h (BVHdr.toBytes s) m) : region h 128 m := by
  framecalc

theorem bvhdr_region_merge {h : BitVec 64} {avail : Nat} {s : BVHdr} {m : Mem 64}
    (hle : 128 ≤ avail) (hfit : avail ≤ 2 ^ 64)
    (hm : (bytes h (BVHdr.toBytes s) ⋆ region (h + 128) (avail - 128)) m) :
    region h avail m := by
  framecalc

/-- Convert legacy `BVHdrState` into generated `BVHdr`. -/
def toBVHdr (s : BVHdrState) : BVHdr :=
  { work_base := s.work_base, work_end := s.work_end, prog_ptr := s.prog_ptr
  , aig_ptr := s.aig_ptr, ht_ptr := s.ht_ptr, atom_base_ptr := s.atom_base_ptr
  , slice_off_ptr := s.slice_off_ptr, lits_ptr := s.lits_ptr, marks_ptr := s.marks_ptr
  , dimacs_start := s.dimacs_start, n_vars := s.n_vars, n_nodes := s.n_nodes
  , n_cwords := s.n_cwords, root_node := s.root_node, num_atoms := s.num_atoms
  , aig_len := s.aig_len, aig_cap := s.aig_cap, ht_mask := s.ht_mask
  , lits_len := s.lits_len, lits_cap := s.lits_cap, oom := s.oom
  , dimacs_len := s.dimacs_len }

theorem bvHdrMem_eq_toBytes (h : BitVec 64) (s : BVHdrState) :
    bvHdrMem h s = bytes h (BVHdr.toBytes (toBVHdr s)) := by
  unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s BVHdr.toBytes toBVHdr
  have hb4 : i32.bytes = 4 := rfl
  have hw4 : ∀ v : BitVec 32, BitVec.setWidth (8 * i32.bytes) (toBits i32 v) = v :=
    BitVec.setWidth_eq
  simp only [array64, array, cell64, cell, bytes, Std.ExtHashMap.sep_emp,
    Std.ExtHashMap.sep_assoc, BitVec.add_assoc, hw4, hb4]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [List.length_append, Int.toBytes_length, Std.ExtHashMap.sep_assoc, BitVec.add_assoc]
  rfl

/-! ## 3. `BVHdr`-Native Specs for `OpsCore1` -/

private structure AigInvR (hdr : BVHdr) (g : Aig)
    (aigWords : List (BitVec 64)) (htSlots : List (BitVec 32)) : Prop where
  wf : g.Wf
  num_atoms_eq : hdr.num_atoms.toNat = g.A
  aig_len_eq : hdr.aig_len.toNat = g.A + 1 + g.nodes.size
  aig_len_le_cap : g.A + 1 + g.nodes.size ≤ aigWords.length
  aig_cap_eq : hdr.aig_cap.toNat = aigWords.length
  aig_cap_lt : aigWords.length < bvDimacsBound
  gates_bound : g.nodes.size ≤ bvMaxGates
  words_match : AigWordsMatch g aigWords
  ht_len : htSlots.length = hdr.ht_mask.toNat + 1
  ht_mask_lt : ∀ x : BitVec 32, (x &&& hdr.ht_mask).toNat < htSlots.length
  ht_pos : 0 < htSlots.length
  ht_bound : htSlots.length ≤ 2 ^ 30

private structure AigFrameR (h1 h2 : BVHdr) : Prop where
  work_base : h2.work_base = h1.work_base
  work_end : h2.work_end = h1.work_end
  prog_ptr : h2.prog_ptr = h1.prog_ptr
  aig_ptr : h2.aig_ptr = h1.aig_ptr
  ht_ptr : h2.ht_ptr = h1.ht_ptr
  atom_base_ptr : h2.atom_base_ptr = h1.atom_base_ptr
  slice_off_ptr : h2.slice_off_ptr = h1.slice_off_ptr
  lits_ptr : h2.lits_ptr = h1.lits_ptr
  marks_ptr : h2.marks_ptr = h1.marks_ptr
  dimacs_start : h2.dimacs_start = h1.dimacs_start
  n_vars : h2.n_vars = h1.n_vars
  n_nodes : h2.n_nodes = h1.n_nodes
  n_cwords : h2.n_cwords = h1.n_cwords
  root_node : h2.root_node = h1.root_node
  num_atoms : h2.num_atoms = h1.num_atoms
  aig_cap : h2.aig_cap = h1.aig_cap
  ht_mask : h2.ht_mask = h1.ht_mask
  lits_len : h2.lits_len = h1.lits_len
  lits_cap : h2.lits_cap = h1.lits_cap
  dimacs_len : h2.dimacs_len = h1.dimacs_len

private theorem AigFrameR.refl (h : BVHdr) : AigFrameR h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem AigFrameR.trans {h1 h2 h3 : BVHdr}
    (a : AigFrameR h1 h2) (b : AigFrameR h2 h3) : AigFrameR h1 h3 :=
  ⟨b.work_base.trans a.work_base, b.work_end.trans a.work_end, b.prog_ptr.trans a.prog_ptr,
   b.aig_ptr.trans a.aig_ptr, b.ht_ptr.trans a.ht_ptr, b.atom_base_ptr.trans a.atom_base_ptr,
   b.slice_off_ptr.trans a.slice_off_ptr, b.lits_ptr.trans a.lits_ptr,
   b.marks_ptr.trans a.marks_ptr, b.dimacs_start.trans a.dimacs_start,
   b.n_vars.trans a.n_vars, b.n_nodes.trans a.n_nodes, b.n_cwords.trans a.n_cwords,
   b.root_node.trans a.root_node, b.num_atoms.trans a.num_atoms, b.aig_cap.trans a.aig_cap,
   b.ht_mask.trans a.ht_mask, b.lits_len.trans a.lits_len, b.lits_cap.trans a.lits_cap,
   b.dimacs_len.trans a.dimacs_len⟩

private structure BlastFrameR (h1 h2 : BVHdr) : Prop where
  work_base : h2.work_base = h1.work_base
  work_end : h2.work_end = h1.work_end
  prog_ptr : h2.prog_ptr = h1.prog_ptr
  aig_ptr : h2.aig_ptr = h1.aig_ptr
  ht_ptr : h2.ht_ptr = h1.ht_ptr
  atom_base_ptr : h2.atom_base_ptr = h1.atom_base_ptr
  slice_off_ptr : h2.slice_off_ptr = h1.slice_off_ptr
  lits_ptr : h2.lits_ptr = h1.lits_ptr
  marks_ptr : h2.marks_ptr = h1.marks_ptr
  dimacs_start : h2.dimacs_start = h1.dimacs_start
  n_vars : h2.n_vars = h1.n_vars
  n_nodes : h2.n_nodes = h1.n_nodes
  n_cwords : h2.n_cwords = h1.n_cwords
  root_node : h2.root_node = h1.root_node
  num_atoms : h2.num_atoms = h1.num_atoms
  aig_cap : h2.aig_cap = h1.aig_cap
  ht_mask : h2.ht_mask = h1.ht_mask
  lits_cap : h2.lits_cap = h1.lits_cap
  dimacs_len : h2.dimacs_len = h1.dimacs_len

private theorem BlastFrameR.trans {h1 h2 h3 : BVHdr}
    (a : BlastFrameR h1 h2) (b : BlastFrameR h2 h3) : BlastFrameR h1 h3 :=
  ⟨b.work_base.trans a.work_base, b.work_end.trans a.work_end, b.prog_ptr.trans a.prog_ptr,
   b.aig_ptr.trans a.aig_ptr, b.ht_ptr.trans a.ht_ptr, b.atom_base_ptr.trans a.atom_base_ptr,
   b.slice_off_ptr.trans a.slice_off_ptr, b.lits_ptr.trans a.lits_ptr,
   b.marks_ptr.trans a.marks_ptr, b.dimacs_start.trans a.dimacs_start,
   b.n_vars.trans a.n_vars, b.n_nodes.trans a.n_nodes, b.n_cwords.trans a.n_cwords,
   b.root_node.trans a.root_node, b.num_atoms.trans a.num_atoms, b.aig_cap.trans a.aig_cap,
   b.ht_mask.trans a.ht_mask, b.lits_cap.trans a.lits_cap, b.dimacs_len.trans a.dimacs_len⟩

private theorem AigFrameR.toBlast {h1 h2 : BVHdr} (a : AigFrameR h1 h2) : BlastFrameR h1 h2 :=
  ⟨a.work_base, a.work_end, a.prog_ptr, a.aig_ptr, a.ht_ptr, a.atom_base_ptr, a.slice_off_ptr,
   a.lits_ptr, a.marks_ptr, a.dimacs_start, a.n_vars, a.n_nodes, a.n_cwords, a.root_node,
   a.num_atoms, a.aig_cap, a.ht_mask, a.lits_cap, a.dimacs_len⟩

private theorem BlastFrameR.set_oom (h : BVHdr) (v : BitVec 32) :
    BlastFrameR h { h with oom := v } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem BlastFrameR.set_lits_len (h : BVHdr) (v : BitVec 32) :
    BlastFrameR h { h with lits_len := v } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem aigInvR_set_oom {hdr : BVHdr} {g : Aig} {aigW : List (BitVec 64)}
    {htS : List (BitVec 32)} (v : BitVec 32) (h : AigInvR hdr g aigW htS) :
    AigInvR { hdr with oom := v } g aigW htS :=
  ⟨h.wf, h.num_atoms_eq, h.aig_len_eq, h.aig_len_le_cap, h.aig_cap_eq, h.aig_cap_lt,
   h.gates_bound, h.words_match, h.ht_len, h.ht_mask_lt, h.ht_pos, h.ht_bound⟩

private theorem aigInvR_set_litsLen {hdr : BVHdr} {g : Aig} {aigW : List (BitVec 64)}
    {htS : List (BitVec 32)} (v : BitVec 32) (h : AigInvR hdr g aigW htS) :
    AigInvR { hdr with lits_len := v } g aigW htS :=
  ⟨h.wf, h.num_atoms_eq, h.aig_len_eq, h.aig_len_le_cap, h.aig_cap_eq, h.aig_cap_lt,
   h.gates_bound, h.words_match, h.ht_len, h.ht_mask_lt, h.ht_pos, h.ht_bound⟩

private theorem aigInvR_aigLen_mono {hdr1 hdr2 : BVHdr} {g1 g2 : Aig}
    {aig1 aig2 : List (BitVec 64)} {ht1 ht2 : List (BitVec 32)}
    (h1 : AigInvR hdr1 g1 aig1 ht1) (h2 : AigInvR hdr2 g2 aig2 ht2) (hext : g1 ≤ g2) :
    hdr1.aig_len.toNat ≤ hdr2.aig_len.toNat := by
  have hA := hext.1; have hsz := hext.2.1
  have := h1.aig_len_eq; have := h2.aig_len_eq; omega

private theorem evalLitR_extend_of_lt {g g' : Aig} {hdr : BVHdr}
    {aigW : List (BitVec 64)} {htS : List (BitVec 32)} {lit : BitVec 32}
    (hinv : AigInvR hdr g aigW htS) (hext : g ≤ g')
    (hlt : (lit >>> 1).toNat < hdr.aig_len.toNat) (ρ : Nat → Bool) :
    g'.evalLit ρ (UInt32.ofBitVec lit) = g.evalLit ρ (UInt32.ofBitVec lit) := by
  rw [hinv.aig_len_eq] at hlt
  have hv : (UInt32.ofBitVec lit).toNat < 2 * (g.A + 1 + g.nodes.size) := by
    have hs : (lit >>> 1).toNat = (UInt32.ofBitVec lit).toNat / 2 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  exact Aig.evalLit_extend hext hv

private theorem sliceAigWfR_evalLit_extend {g g' : Aig} {hdr : BVHdr}
    {aigW : List (BitVec 64)} {htS : List (BitVec 32)} {xs : List (BitVec 32)} {off w : Nat}
    (hinv : AigInvR hdr g aigW htS) (hext : g ≤ g')
    (hwf : SliceAigWf hdr.aig_len.toNat xs off w) (ρ : Nat → Bool) {j : Nat} (hj : j < w) :
    g'.evalLit ρ (UInt32.ofBitVec (xs.getD (off + j) 0#32)) =
      g.evalLit ρ (UInt32.ofBitVec (xs.getD (off + j) 0#32)) :=
  evalLitR_extend_of_lt hinv hext (hwf j hj) ρ

private def sliceBoundsOkR (hdr : BVHdr) (off w : BitVec 32) : Bool :=
  decide (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
    (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
    off.toNat ≤ hdr.lits_len.toNat ∧
    w.toNat ≤ hdr.lits_len.toNat - off.toNat)

private theorem sliceBoundsOkR_sum {hdr : BVHdr} {off w : BitVec 32}
    (h : sliceBoundsOkR hdr off w = true) :
    hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      off.toNat + w.toNat ≤ hdr.lits_len.toNat := by
  simp only [sliceBoundsOkR, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, by omega⟩

private def bvSliceOkSpecR : Spec [i64, i32, i32] [Ty.bool] :=
  fun (h, off, w, ⟨⟩) m Q _X =>
    ∃ hdr R,
      (bytes h (BVHdr.toBytes hdr) ⋆ R) m ∧
      Q (sliceBoundsOkR hdr off w, ⟨⟩) m

private def bvLitsAllocSpecR : Spec [i64, i32] [i32] :=
  fun ⟨h, count, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdr) (R : Mem 64 → Prop),
      (bytes h (BVHdr.toBytes hdr) ⋆ R) m ∧
      if hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
          count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat then
        ∀ m' : Mem 64,
          (bytes h (BVHdr.toBytes { hdr with lits_len := hdr.lits_len + count }) ⋆ R) m' →
          Q (hdr.lits_len, ⟨⟩) m'
      else
        let oom' := if hdr.oom ≠ 0#32 then hdr.oom else 1#32
        ∀ m' : Mem 64,
          (bytes h (BVHdr.toBytes { hdr with oom := oom' }) ⋆ R) m' →
          Q (0xFFFFFFFF#32, ⟨⟩) m'

private def bvAigBinSpecR (op : Bool → Bool → Bool) (maxNewGates : Nat) :
    Spec [i64, i32, i32] [i32] :=
  fun ⟨h, lhs, rhs, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdr) (g : Aig) (aigWords : List (BitVec 64))
      (htSlots : List (BitVec 32)) (R : Mem 64 → Prop),
      AigInvR hdr g aigWords htSlots ∧
      (hdr.oom = 0#32 →
        (lhs >>> 1).toNat < hdr.aig_len.toNat ∧ (rhs >>> 1).toNat < hdr.aig_len.toNat) ∧
      (bytes h (BVHdr.toBytes hdr) ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdr) (g' : Aig)
        (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
        AigFrameR hdr hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + maxNewGates →
        AigInvR hdr' g' aigWords' htSlots' →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + maxNewGates ≤ hdr.aig_cap.toNat →
          g.nodes.size + maxNewGates ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
          ∀ ρ : Nat → Bool,
            g'.evalLit ρ (UInt32.ofBitVec ret) =
              op (g.evalLit ρ (UInt32.ofBitVec lhs)) (g.evalLit ρ (UInt32.ofBitVec rhs))) →
        (bytes h (BVHdr.toBytes hdr') ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

private abbrev bvMkAndSpecR := bvAigBinSpecR (· && ·) 1
private abbrev bvAigOrSpecR := bvAigBinSpecR (· || ·) 1
private abbrev bvAigXorSpecR := bvAigBinSpecR (· ^^ ·) 3

private def bvBlastBinBitwiseSpecR : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun (h, a_off, b_off, w, op, ⟨⟩) m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInvR hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → bitwiseOpValid op = true →
        sliceBoundsOkR hdr a_off w = true → sliceBoundsOkR hdr b_off w = true →
        SliceAigWf hdr.aig_len.toNat litsPool a_off.toNat w.toNat ∧
        SliceAigWf hdr.aig_len.toNat litsPool b_off.toNat w.toNat) ∧
      (bytes h (BVHdr.toBytes hdr) ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdr) (g' : Aig) (aigWords' : List (BitVec 64))
        (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        BlastFrameR hdr hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + bitwiseUnitGates op * w.toNat →
        AigInvR hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ i < hdr.lits_len.toNat, litsPool'.getD i 0#32 = litsPool.getD i 0#32) →
        hdr.lits_len.toNat ≤ hdr'.lits_len.toNat →
        hdr'.lits_len.toNat ≤ hdr.lits_len.toNat + w.toNat →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → bitwiseOpValid op = true →
          sliceBoundsOkR hdr a_off w = true → sliceBoundsOkR hdr b_off w = true →
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + bitwiseUnitGates op * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + bitwiseUnitGates op * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ bitwiseOpValid op = true ∧
          sliceBoundsOkR hdr a_off w = true ∧ sliceBoundsOkR hdr b_off w = true ∧
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
          ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + w ∧
          SliceAigWf hdr'.aig_len.toNat litsPool' ret.toNat w.toNat ∧
          ∀ j < w.toNat, ∀ ρ : Nat → Bool,
            g'.evalLit ρ (UInt32.ofBitVec (litsPool'.getD (ret.toNat + j) 0#32)) =
              bitwiseOpFn op
                (g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (a_off.toNat + j) 0#32)))
                (g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (b_off.toNat + j) 0#32)))) →
        (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
        (bytes h (BVHdr.toBytes hdr') ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆
          R) m' →
        Q (ret, ⟨⟩) m'

private def bvFullAdderCarrySpecR : Spec [i64, i32, i32, i32] [i32] :=
  fun (h, a, b, cin, ⟨⟩) m Q _X =>
    ∃ hdr g aigWords htSlots R,
      AigInvR hdr g aigWords htSlots ∧
      (hdr.oom = 0#32 → (a >>> 1).toNat < hdr.aig_len.toNat ∧
        (b >>> 1).toNat < hdr.aig_len.toNat ∧ (cin >>> 1).toNat < hdr.aig_len.toNat) ∧
      (bytes h (BVHdr.toBytes hdr) ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdr) (g' : Aig) (aigWords' : List (BitVec 64))
        (htSlots' : List (BitVec 32)) (m' : Mem 64),
        AigFrameR hdr hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 6 →
        AigInvR hdr' g' aigWords' htSlots' →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 6 ≤ hdr.aig_cap.toNat →
          g.nodes.size + 6 ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 → hdr.oom = 0#32 ∧ (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
          ∀ ρ : Nat → Bool,
            g'.evalLit ρ (UInt32.ofBitVec ret) =
              (g.evalLit ρ (UInt32.ofBitVec a)).atLeastTwo
                (g.evalLit ρ (UInt32.ofBitVec b)) (g.evalLit ρ (UInt32.ofBitVec cin))) →
        (hdr'.oom ≠ 0#32 → ret = 0#32) →
        (bytes h (BVHdr.toBytes hdr') ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

private theorem aig_le_refl (g : Aig) : g ≤ g :=
  ⟨rfl, Nat.le_refl _, fun _ hi => Array.getElem?_eq_getElem hi⟩

private theorem u32_add_mul4_div4 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by
  bv_omega

/-! ## 4. WP Theorem 1: `bv_full_adder_carry_wp` -/

private theorem fac_oom_exit {h : BitVec 64} {a b cin : BitVec 32}
    {hdr hdr1 : BVHdr} {g g1 : Aig} {aig1 : List (BitVec 64)} {ht1 : List (BitVec 32)}
    {m1 : Mem 64} {R : Mem 64 → Prop} {Q : (BitVec 32 × PUnit) → Mem 64 → Prop} {k : Nat}
    (hk6 : k ≤ 6) (hfr : AigFrameR hdr hdr1) (hgg : g ≤ g1)
    (hsz : g1.nodes.size ≤ g.nodes.size + k) (hinv1 : AigInvR hdr1 g1 aig1 ht1)
    (hne : hdr1.oom ≠ 0#32)
    (hok : hdr.oom = 0#32 → g.A + 1 + g.nodes.size + k ≤ hdr.aig_cap.toNat →
      g.nodes.size + k ≤ bvMaxGates → hdr1.oom = 0#32)
    (hm1 : (bytes h (BVHdr.toBytes hdr1) ⋆ array64 hdr1.aig_ptr aig1 ⋆
      array (t := i32) hdr1.ht_ptr ht1 ⋆ R) m1)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdr) (g' : Aig) (aig' : List (BitVec 64))
      (ht' : List (BitVec 32)) (m' : Mem 64),
      AigFrameR hdr hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 6 →
      AigInvR hdr' g' aig' ht' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 6 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 6 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → hdr.oom = 0#32 ∧ (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ : Nat → Bool, g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec a)).atLeastTwo
            (g.evalLit ρ (UInt32.ofBitVec b)) (g.evalLit ρ (UInt32.ofBitVec cin))) →
      (hdr'.oom ≠ 0#32 → ret = 0#32) →
      (bytes h (BVHdr.toBytes hdr') ⋆ array64 hdr'.aig_ptr aig' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ R) m' → Q (ret, ⟨⟩) m') :
    Q (0#32, ⟨⟩) m1 :=
  hQ 0#32 hdr1 g1 aig1 ht1 m1 hfr hgg (by omega) hinv1 (fun _ => hne)
    (fun h0 hcap hgmax => hok h0 (by omega) (by omega))
    (fun h0' => absurd h0' hne) (fun _ => rfl) hm1

theorem bv_full_adder_carry_wp (Γ : Env)
    (hMkAnd : ∀ xs m Q X, bvMkAndSpecR xs m Q X →
      Γ "bv_mk_and" [i64, i32, i32] [i32] xs m Q X)
    (hAigOr : ∀ xs m Q X, bvAigOrSpecR xs m Q X →
      Γ "bv_aig_or" [i64, i32, i32] [i32] xs m Q X)
    (hAigXor : ∀ xs m Q X, bvAigXorSpecR xs m Q X →
      Γ "bv_aig_xor" [i64, i32, i32] [i32] xs m Q X) :
    ∀ xs m Q X, bvFullAdderCarrySpecR xs m Q X →
      Func.wp Γ bv_full_adder_carry_body xs m Q X := by
  rintro ⟨h, a, b, cin, ⟨⟩⟩ m Q X ⟨hdr, g, aigW, htS, R, hinv0, hbnd, hm, hQ⟩
  sym =>
    fsteps
    · ftactic =>
        exact hQ 0#32 hdr g aigW htS m (AigFrameR.refl hdr) (aig_le_refl g)
          (Nat.le_add_right _ _) hinv0 (fun hne => hne) (fun h0 _ _ => absurd h0 ‹hdr.oom ≠ 0#32›)
          (fun h0 => absurd h0 ‹hdr.oom ≠ 0#32›) (fun _ => rfl) hm
    · ftactic =>
        have h0 : hdr.oom = 0#32 := ‹hdr.oom = 0#32›
        obtain ⟨ha0, hb0, hc0⟩ := hbnd h0
        c0_hcall hAigXor
        refine ⟨hdr, g, aigW, htS, R, hinv0, fun _ => ⟨ha0, hb0⟩, hm, ?_⟩
        intro p1 hdr1 g1 aig1 ht1 m1 hfr1 hgg1 hsz1 hinv1 _ hok1 hpost1 hm1
        dsimp only [Arg.val]
      fsteps
      · ftactic =>
          exact fac_oom_exit (k := 3) (by decide) hfr1 hgg1 hsz1 hinv1 ‹hdr1.oom ≠ 0#32› hok1 hm1 hQ
      · ftactic =>
          have h01 : hdr1.oom = 0#32 := ‹hdr1.oom = 0#32›
          obtain ⟨hp1_lt, hp1_ev⟩ := hpost1 h01
          have hlen1 := aigInvR_aigLen_mono hinv0 hinv1 hgg1
          c0_hcall hMkAnd
          refine ⟨hdr1, g1, aig1, ht1, R, hinv1,
            fun _ => ⟨hp1_lt, Nat.lt_of_lt_of_le hc0 hlen1⟩, hm1, ?_⟩
          intro c2 hdr2 g2 aig2 ht2 m2 hfr2 hgg2 hsz2 hinv2 _ hok2 hpost2 hm2
          dsimp only [Arg.val]
        fsteps
        · ftactic =>
            refine fac_oom_exit (k := 4) (by decide) (hfr1.trans hfr2)
              (Aig.extends_trans hgg1 hgg2) (by omega) hinv2 ‹hdr2.oom ≠ 0#32›
              (fun _ hcap hmaxg => ?_) hm2 hQ
            apply hok2 h01
            · rw [← hgg1.1, hfr1.aig_cap]; omega
            · omega
        · ftactic =>
            have h02 : hdr2.oom = 0#32 := ‹hdr2.oom = 0#32›
            obtain ⟨hc2_lt, hc2_ev⟩ := hpost2 h02
            have hlen2 := aigInvR_aigLen_mono hinv1 hinv2 hgg2
            c0_hcall hMkAnd
            refine ⟨hdr2, g2, aig2, ht2, R, hinv2,
              fun _ => ⟨Nat.lt_of_lt_of_le ha0 (Nat.le_trans hlen1 hlen2),
                Nat.lt_of_lt_of_le hb0 (Nat.le_trans hlen1 hlen2)⟩, hm2, ?_⟩
            intro c1 hdr3 g3 aig3 ht3 m3 hfr3 hgg3 hsz3 hinv3 _ hok3 hpost3 hm3
            dsimp only [Arg.val]
          fsteps
          · ftactic =>
              have hgg12 := Aig.extends_trans hgg1 hgg2
              refine fac_oom_exit (k := 5) (by decide) ((hfr1.trans hfr2).trans hfr3)
                (Aig.extends_trans hgg12 hgg3) (by omega) hinv3 ‹hdr3.oom ≠ 0#32›
                (fun _ hcap hmaxg => ?_) hm3 hQ
              apply hok3 h02
              · rw [← hgg12.1, (hfr1.trans hfr2).aig_cap]; omega
              · omega
          · ftactic =>
              have h03 : hdr3.oom = 0#32 := ‹hdr3.oom = 0#32›
              obtain ⟨hc1_lt, hc1_ev⟩ := hpost3 h03
              have hlen3 := aigInvR_aigLen_mono hinv2 hinv3 hgg3
              c0_hcall hAigOr
              refine ⟨hdr3, g3, aig3, ht3, R, hinv3,
                fun _ => ⟨Nat.lt_of_lt_of_le hc2_lt hlen3, hc1_lt⟩, hm3, ?_⟩
              intro res hdr4 g4 aig4 ht4 m4 hfr4 hgg4 hsz4 hinv4 _ hok4 hpost4 hm4
              dsimp only [Arg.val]
            fsteps
            · ftactic =>
                have hgg123 := Aig.extends_trans (Aig.extends_trans hgg1 hgg2) hgg3
                refine fac_oom_exit (k := 6) (by decide)
                  (((hfr1.trans hfr2).trans hfr3).trans hfr4)
                  (Aig.extends_trans hgg123 hgg4) (by omega) hinv4 ‹hdr4.oom ≠ 0#32›
                  (fun _ hcap hmaxg => ?_) hm4 hQ
                apply hok4 h03
                · rw [← hgg123.1, ((hfr1.trans hfr2).trans hfr3).aig_cap]; omega
                · omega
            · ftactic =>
                have h04 : hdr4.oom = 0#32 := ‹hdr4.oom = 0#32›
                obtain ⟨hres_lt, hres_ev⟩ := hpost4 h04
                have hgg12 := Aig.extends_trans hgg1 hgg2
                have hgg13 := Aig.extends_trans hgg12 hgg3
                have hfr04 := ((hfr1.trans hfr2).trans hfr3).trans hfr4
                have hgg04 := Aig.extends_trans hgg13 hgg4
                refine hQ res hdr4 g4 aig4 ht4 m4 hfr04 hgg04 (by omega) hinv4
                  (fun hne => absurd h0 hne) (fun _ _ _ => h04) ?_
                  (fun hne => absurd h04 hne) hm4
                refine fun _ => ⟨h0, hres_lt, fun ρ => ?_⟩
                have hc2_eq : g3.evalLit ρ (UInt32.ofBitVec c2) =
                    (((g.evalLit ρ (UInt32.ofBitVec a)) ^^
                      (g.evalLit ρ (UInt32.ofBitVec b))) &&
                    g.evalLit ρ (UInt32.ofBitVec cin)) := by
                  rw [evalLitR_extend_of_lt hinv2 hgg3 hc2_lt ρ, hc2_ev ρ, hp1_ev ρ,
                    evalLitR_extend_of_lt hinv0 hgg1 hc0 ρ]
                have hc1_eq : g3.evalLit ρ (UInt32.ofBitVec c1) =
                    ((g.evalLit ρ (UInt32.ofBitVec a)) &&
                    (g.evalLit ρ (UInt32.ofBitVec b))) := by
                  rw [hc1_ev ρ,
                    evalLitR_extend_of_lt hinv0 hgg12 ha0 ρ,
                    evalLitR_extend_of_lt hinv0 hgg12 hb0 ρ]
                rw [hres_ev ρ, hc2_eq, hc1_eq]
                dsimp only
                rw [bool_atLeastTwo_eq_adder]

/-! ## 5. WP Theorems 2 & 3: `bitwise_gate_branch` & `bv_blast_bin_bitwise_wp` -/

private structure BitwiseStR where
  j : BitVec 32
  hdr : BVHdr
  g : Aig
  aigW : List (BitVec 64)
  htS : List (BitVec 32)
  xs : List (BitVec 32)

private def BitwiseInvR (a_off b_off w op : BitVec 32) (hdr0 : BVHdr) (g0 : Aig)
    (lits0 : List (BitVec 32)) (st : BitwiseStR) : Prop :=
  st.j.toNat ≤ w.toNat ∧
  BlastFrameR hdr0 st.hdr ∧
  st.hdr.lits_len = hdr0.lits_len + w ∧
  st.hdr.oom = 0#32 ∧
  g0 ≤ st.g ∧
  st.g.nodes.size ≤ g0.nodes.size + bitwiseUnitGates op * st.j.toNat ∧
  AigInvR st.hdr st.g st.aigW st.htS ∧
  st.xs.length = lits0.length ∧
  (∀ i < hdr0.lits_len.toNat, st.xs.getD i 0#32 = lits0.getD i 0#32) ∧
  SliceAigWf st.hdr.aig_len.toNat st.xs hdr0.lits_len.toNat st.j.toNat ∧
  ∀ i < st.j.toNat, ∀ ρ : Nat → Bool,
    st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (hdr0.lits_len.toNat + i) 0#32)) =
      bitwiseOpFn op
        (g0.evalLit ρ (UInt32.ofBitVec (lits0.getD (a_off.toNat + i) 0#32)))
        (g0.evalLit ρ (UInt32.ofBitVec (lits0.getD (b_off.toNat + i) 0#32)))

private def BitwiseGateJoinR (h : BitVec 64) (a_off b_off op : BitVec 32)
    (hdr0 : BVHdr) (st : BitwiseStR)
    (R : Mem 64 → Prop) : Tup Val [i32] → Mem 64 → Prop :=
  fun (ret, ⟨⟩) ml =>
    ∃ hdr' g' aig' ht',
      BlastFrameR hdr0 hdr' ∧
      hdr'.lits_len = st.hdr.lits_len ∧
      st.g ≤ g' ∧
      g'.nodes.size ≤ st.g.nodes.size + bitwiseUnitGates op ∧
      AigInvR hdr' g' aig' ht' ∧
      (st.hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) ∧
      (st.hdr.oom = 0#32 →
        st.g.A + 1 + st.g.nodes.size + bitwiseUnitGates op ≤ st.hdr.aig_cap.toNat →
        st.g.nodes.size + bitwiseUnitGates op ≤ bvMaxGates → hdr'.oom = 0#32) ∧
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ : Nat → Bool,
          g'.evalLit ρ (UInt32.ofBitVec ret) =
            bitwiseOpFn op
              (st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (a_off.toNat + st.j.toNat) 0#32)))
              (st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (b_off.toNat + st.j.toNat) 0#32)))) ∧
      (bytes h (BVHdr.toBytes hdr') ⋆ array64 hdr'.aig_ptr aig' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr st.xs ⋆ R) ml

private theorem bitwise_gate_branch {Γ : Env} {Q : Post [i32]} {X : XPost} {J : Cont [i32]}
    {nm : Sym} {opFn : Bool → Bool → Bool} {ug : Nat}
    {h : BitVec 64} {a_off b_off w op : BitVec 32} {hdr0 : BVHdr} {g0 : Aig}
    {lits0 : List (BitVec 32)} {st : BitwiseStR} {R : Mem 64 → Prop} {m : Mem 64}
    (hFn : ∀ xs m Q X, bvAigBinSpecR opFn ug xs m Q X →
      Γ nm [i64, i32, i32] [i32] xs m Q X)
    (hsA : a_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hsB : b_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hwfA : SliceAigWf hdr0.aig_len.toNat lits0 a_off.toNat w.toNat)
    (hwfB : SliceAigWf hdr0.aig_len.toNat lits0 b_off.toNat w.toNat)
    (hlen0 : hdr0.aig_len.toNat ≤ st.hdr.aig_len.toNat)
    (hinv : BitwiseInvR a_off b_off w op hdr0 g0 lits0 st)
    (hlt : st.j.toNat < w.toNat)
    (hop_fn : opFn = bitwiseOpFn op)
    (hug_le : ug ≤ bitwiseUnitGates op)
    (hm : (bytes h (BVHdr.toBytes st.hdr) ⋆ array64 st.hdr.aig_ptr st.aigW ⋆
      array (t := i32) st.hdr.ht_ptr st.htS ⋆ array (t := i32) st.hdr.lits_ptr st.xs ⋆ R) m)
    (hJ : ∀ xs ml, BitwiseGateJoinR h a_off b_off op hdr0 st R xs ml → J xs ml) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i32]) nm
      (Arg.var h, Arg.var (st.xs.getD (a_off.toNat + st.j.toNat) 0#32),
        Arg.var (st.xs.getD (b_off.toNat + st.j.toNat) 0#32), ())
      fun (p : BitVec 32 × Unit) => .jump J (Arg.var p.fst, ())) m := by
  let la := st.xs.getD (a_off.toNat + st.j.toNat) 0#32
  let lb := st.xs.getD (b_off.toNat + st.j.toNat) 0#32
  have hbnd : st.hdr.oom = 0#32 →
      (la >>> 1).toNat < st.hdr.aig_len.toNat ∧ (lb >>> 1).toNat < st.hdr.aig_len.toNat := by
    intro _
    have hpa : la = lits0.getD (a_off.toNat + st.j.toNat) 0#32 :=
      hinv.2.2.2.2.2.2.2.2.1 _ (by omega)
    have hpb : lb = lits0.getD (b_off.toNat + st.j.toNat) 0#32 :=
      hinv.2.2.2.2.2.2.2.2.1 _ (by omega)
    rw [hpa, hpb]
    exact ⟨Nat.lt_of_lt_of_le (hwfA _ hlt) hlen0, Nat.lt_of_lt_of_le (hwfB _ hlt) hlen0⟩
  c0_hcall hFn
  · refine ⟨st.hdr, st.g, st.aigW, st.htS, array (t := i32) st.hdr.lits_ptr st.xs ⋆ R,
      hinv.2.2.2.2.2.2.1, hbnd, by framecalc, ?_⟩
    intro ret hdr' g' aigW' htS' m' hfr hgg' hsz' hinv' hoom' hok' hpost' hm'
    dsimp only [Arg.val]
    sym =>
      fsteps
      ftactic =>
        refine ⟨hdr', g', aigW', htS', hinv.2.1.trans hfr.toBlast,
          hfr.lits_len.trans rfl, hgg', by omega, hinv', hoom', ?_, ?_, ?_⟩
        · intro ho hcap hgmax
          exact hok' ho (by omega) (by omega)
        · intro ho0
          obtain ⟨hrb, hev⟩ := hpost' ho0
          exact ⟨hrb, fun ρ => by rw [← hop_fn]; exact hev ρ⟩
        · have hlp : hdr'.lits_ptr = st.hdr.lits_ptr := hfr.lits_ptr
          framecalc

private theorem bitwiseInvR_step {a_off b_off w op : BitVec 32}
    {hdr0 : BVHdr} {g0 : Aig} {aig0 : List (BitVec 64)} {ht0 : List (BitVec 32)}
    {lits0 : List (BitVec 32)} {st : BitwiseStR} {hdr' : BVHdr} {g' : Aig}
    {aigW' : List (BitVec 64)} {htS' : List (BitVec 32)} {ret : BitVec 32}
    (hsA : a_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hsB : b_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hwfA : SliceAigWf hdr0.aig_len.toNat lits0 a_off.toNat w.toNat)
    (hwfB : SliceAigWf hdr0.aig_len.toNat lits0 b_off.toNat w.toNat)
    (hinv0 : AigInvR hdr0 g0 aig0 ht0)
    (hinv : BitwiseInvR a_off b_off w op hdr0 g0 lits0 st)
    (hlt : st.j.toNat < w.toNat)
    (hfr0' : BlastFrameR hdr0 hdr') (hlen' : hdr'.lits_len = st.hdr.lits_len)
    (ho0' : hdr'.oom = 0#32) (hgg' : st.g ≤ g')
    (hsz' : g'.nodes.size ≤ st.g.nodes.size + bitwiseUnitGates op)
    (hinv' : AigInvR hdr' g' aigW' htS')
    (hrb : (ret >>> 1).toNat < hdr'.aig_len.toNat)
    (hev : ∀ ρ : Nat → Bool, g'.evalLit ρ (UInt32.ofBitVec ret) = bitwiseOpFn op
      (st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (a_off.toNat + st.j.toNat) 0#32)))
      (st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (b_off.toNat + st.j.toNat) 0#32))))
    (hi_out : hdr0.lits_len.toNat + st.j.toNat < st.xs.length) :
    (st.j + 1#32).toNat = st.j.toNat + 1 ∧
      BitwiseInvR a_off b_off w op hdr0 g0 lits0
        { j := st.j + 1#32, hdr := hdr', g := g', aigW := aigW', htS := htS',
          xs := st.xs.set (hdr0.lits_len.toNat + st.j.toNat) ret } := by
  have hj1 : (st.j + 1#32).toNat = st.j.toNat + 1 := by
    have := w.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hlen_mono : st.hdr.aig_len.toNat ≤ hdr'.aig_len.toNat :=
    aigInvR_aigLen_mono hinv.2.2.2.2.2.2.1 hinv' hgg'
  refine ⟨hj1, by dsimp only; omega, hfr0', hlen'.trans hinv.2.2.1, ho0',
    Aig.extends_trans hinv.2.2.2.2.1 hgg',
    by dsimp only; have := hinv.2.2.2.2.2.1; rw [hj1, Nat.mul_succ]; omega, hinv',
    by simp [hinv.2.2.2.2.2.2.2.1], ?_, ?_, ?_⟩
  · intro i hi; rw [list_getD_set_ne (by omega)]; exact hinv.2.2.2.2.2.2.2.2.1 i hi
  · intro i hi
    by_cases hie : i = st.j.toNat
    · subst hie; rw [list_getD_set_self st.xs 0#32 _ hi_out]; exact hrb
    · rw [list_getD_set_ne (by omega)]
      exact Nat.lt_of_lt_of_le (hinv.2.2.2.2.2.2.2.2.2.1 i (by dsimp only at hi; omega)) hlen_mono
  · intro i hi ρ
    by_cases hie : i = st.j.toNat
    · subst hie
      rw [list_getD_set_self st.xs 0#32 _ hi_out, hev ρ]
      have hpa : st.xs.getD (a_off.toNat + st.j.toNat) 0#32 =
          lits0.getD (a_off.toNat + st.j.toNat) 0#32 :=
        hinv.2.2.2.2.2.2.2.2.1 _ (by omega)
      have hpb : st.xs.getD (b_off.toNat + st.j.toNat) 0#32 =
          lits0.getD (b_off.toNat + st.j.toNat) 0#32 :=
        hinv.2.2.2.2.2.2.2.2.1 _ (by omega)
      have heva0 := sliceAigWfR_evalLit_extend hinv0 hinv.2.2.2.2.1 hwfA ρ hlt
      have hevb0 := sliceAigWfR_evalLit_extend hinv0 hinv.2.2.2.2.1 hwfB ρ hlt
      rw [hpa, hpb, heva0, hevb0]
    · rw [list_getD_set_ne (by omega)]
      have hlt_i : i < st.j.toNat := by dsimp only at hi; omega
      have hext := sliceAigWfR_evalLit_extend hinv.2.2.2.2.2.2.1 hgg'
        hinv.2.2.2.2.2.2.2.2.2.1 (off := hdr0.lits_len.toNat) ρ hlt_i
      rw [hext]
      exact hinv.2.2.2.2.2.2.2.2.2.2 i hlt_i ρ

theorem bv_blast_bin_bitwise_wp (Γ : Env)
    (hSliceOk : ∀ xs m Q X, bvSliceOkSpecR xs m Q X →
      Γ "bv_slice_ok" [i64, i32, i32] [.bool] xs m Q X)
    (hLitsAlloc : ∀ xs m Q X, bvLitsAllocSpecR xs m Q X →
      Γ "bv_lits_alloc" [i64, i32] [i32] xs m Q X)
    (hMkAnd : ∀ xs m Q X, bvMkAndSpecR xs m Q X →
      Γ "bv_mk_and" [i64, i32, i32] [i32] xs m Q X)
    (hAigOr : ∀ xs m Q X, bvAigOrSpecR xs m Q X →
      Γ "bv_aig_or" [i64, i32, i32] [i32] xs m Q X)
    (hAigXor : ∀ xs m Q X, bvAigXorSpecR xs m Q X →
      Γ "bv_aig_xor" [i64, i32, i32] [i32] xs m Q X) :
    ∀ xs m Q X, bvBlastBinBitwiseSpecR xs m Q X →
      Func.wp Γ bv_blast_bin_bitwise_body xs m Q X := by
  rintro ⟨h, a_off, b_off, w, op, ⟨⟩⟩ m Q X
    ⟨hdr, g, aigW, htS, lits0, R, hinv0, hlits_cap, hwf, hm, hQ⟩
  refine wp_join_group (ts := []) (fun _ ml => m = ml ∧ bitwiseOpValid op = true) ?_ ?_
  · rintro _ _ ml ⟨rfl, hop⟩
    refine wp_join_group (ts := [])
      (fun _ ml2 => m = ml2 ∧ ¬ (hdr.oom = 0#32 ∧
        sliceBoundsOkR hdr a_off w = true ∧ sliceBoundsOkR hdr b_off w = true)) ?_ ?_
    · rintro _ _ ml2 ⟨rfl, hfail⟩
      sym =>
        fsteps
        ftactic =>
          have hfr : BlastFrameR hdr { hdr with oom := 1#32 } := BlastFrameR.set_oom hdr 1#32
          refine hQ 0xFFFFFFFF#32 { hdr with oom := 1#32 } g aigW htS lits0 _ hfr
            (aig_le_refl g) (Nat.le_add_right _ _) (aigInvR_set_oom 1#32 hinv0) rfl
            (fun _ _ => rfl) (Nat.le_refl _) (Nat.le_add_right _ _) (fun _ => by simp)
            (fun h0 _ h1 h2 _ _ _ => False.elim (hfail ⟨h0, h1, h2⟩))
            (fun h0 => False.elim (by simp at h0)) (fun _ => rfl) ?_
        fframe
    · intro J2 hJ2
      sym =>
        fsteps
        · tactic => exact ⟨rfl, fun ⟨h0, _⟩ => ‹hdr.oom ≠ 0#32› h0⟩
        · ftactic =>
            have h0 : hdr.oom = 0#32 := ‹hdr.oom = 0#32›
            c0_hcall hSliceOk
            refine ⟨hdr, array64 hdr.aig_ptr aigW ⋆ array (t := i32) hdr.ht_ptr htS ⋆
              array (t := i32) hdr.lits_ptr lits0 ⋆ R, by framecalc, ?_⟩
            dsimp only [Arg.val]
            sym =>
              fsteps
              · ftactic =>
                  have hsA : sliceBoundsOkR hdr a_off w = true :=
                    ‹sliceBoundsOkR hdr a_off w = true›
                  obtain ⟨hsA_cap, _, hsA_sum⟩ := sliceBoundsOkR_sum hsA
                  c0_hcall hSliceOk
                  refine ⟨hdr, array64 hdr.aig_ptr aigW ⋆ array (t := i32) hdr.ht_ptr htS ⋆
                    array (t := i32) hdr.lits_ptr lits0 ⋆ R, by framecalc, ?_⟩
                  dsimp only [Arg.val]
                  sym =>
                    fsteps
                    · ftactic =>
                        have hsB : sliceBoundsOkR hdr b_off w = true :=
                          ‹sliceBoundsOkR hdr b_off w = true›
                        obtain ⟨_, _, hsB_sum⟩ := sliceBoundsOkR_sum hsB
                        obtain ⟨hwfA, hwfB⟩ := hwf h0 hop hsA hsB
                        c0_hcall hLitsAlloc
                        refine ⟨hdr, array64 hdr.aig_ptr aigW ⋆
                          array (t := i32) hdr.ht_ptr htS ⋆
                          array (t := i32) hdr.lits_ptr lits0 ⋆ R, by framecalc, ?_⟩
                        dsimp only [Arg.val]
                        split
                        · next hroom =>
                          intro m1 hm1
                          obtain ⟨_, _, hroom'⟩ := hroom
                          let hdr1 : BVHdr := { hdr with lits_len := hdr.lits_len + w }
                          have hfr1 : BlastFrameR hdr hdr1 := BlastFrameR.set_lits_len hdr _
                          have hinv1 := aigInvR_set_litsLen (hdr.lits_len + w) hinv0
                          sym =>
                            fsteps
                            ftactic =>
                              refine wp_while_record
                                (proj := fun st : BitwiseStR => (st.j, ⟨⟩))
                                (μ := fun st => w.toNat - st.j.toNat)
                                (Inv := BitwiseInvR a_off b_off w op hdr g lits0)
                                (MemPred := fun st => bytes h (BVHdr.toBytes st.hdr) ⋆
                                  array64 st.hdr.aig_ptr st.aigW ⋆
                                  array (t := i32) st.hdr.ht_ptr st.htS ⋆
                                  array (t := i32) st.hdr.lits_ptr st.xs)
                                (R := R) ?_ ?_
                              · intro Jw hJw
                                refine hJw ⟨0#32, hdr1, g, aigW, htS, lits0⟩ m1 ?_ (by framecalc)
                                have hz : (0#32 : BitVec 32).toNat = 0 := rfl
                                exact ⟨by simp [hz], hfr1, rfl, h0, aig_le_refl g, by simp [hz],
                                  hinv1, rfl, fun _ _ => rfl, fun i hi => by simp [hz] at hi,
                                  fun i hi => by simp [hz] at hi⟩
                              · intro Jw st ml3 hinv hml3 hrec
                                have hlp : st.hdr.lits_ptr = hdr.lits_ptr := hinv.2.1.lits_ptr
                                have hxs_len : st.xs.length = lits0.length :=
                                  hinv.2.2.2.2.2.2.2.1
                                rw [hlp] at hml3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hlt : st.j.toNat < w.toNat := ‹st.j.toNat < w.toNat›
                                      have hwa : a_off.toNat + st.j.toNat < 2 ^ 32 := by
                                        have := hdr.lits_len.isLt; omega
                                      have hwb : b_off.toNat + st.j.toNat < 2 ^ 32 := by
                                        have := hdr.lits_len.isLt; omega
                                      have hwo : hdr.lits_len.toNat + st.j.toNat < 2 ^ 32 := by
                                        have := hdr.lits_cap.isLt; omega
                                      have hia : a_off.toNat + st.j.toNat < st.xs.length := by
                                        omega
                                      have hib : b_off.toNat + st.j.toNat < st.xs.length := by
                                        omega
                                      have hio : hdr.lits_len.toNat + st.j.toNat < st.xs.length :=
                                        by omega
                                      have ha_idx := u32_add_mul4_div4 hwa
                                      have hb_idx := u32_add_mul4_div4 hwb
                                    fsteps_nogrp
                                    ftactic =>
                                      rw [ops_list_getElem_eq_getD st.xs 0#32 _ ha_idx,
                                        ops_list_getElem_eq_getD st.xs 0#32 _ hb_idx]
                                      refine wp_join_group
                                        (BitwiseGateJoinR h a_off b_off op hdr st R) ?_ ?_
                                      · rintro Jg ⟨g_res, ⟨⟩⟩ ml4 ⟨hdr4, g4, aig4, ht4, hfr04,
                                          hlen4, hgg4, hsz4, hinv4, _, hok4, hpost4, hml4⟩
                                        have hlp4 : hdr4.lits_ptr = hdr.lits_ptr := hfr04.lits_ptr
                                        rw [hlp4] at hml4
                                        have ho_idx := u32_add_mul4_div4 hwo
                                        sym =>
                                          fsteps
                                          · ftactic =>
                                              have hne4 : hdr4.oom ≠ 0#32 := ‹hdr4.oom ≠ 0#32›
                                              have hlen_le :
                                                  hdr.lits_len.toNat ≤ hdr4.lits_len.toNat := by
                                                have := hdr.lits_cap.isLt
                                                rw [hlen4, hinv.2.2.1, BitVec.toNat_add,
                                                  Nat.mod_eq_of_lt (by omega)]
                                                omega
                                              have hlen_sum :
                                                  hdr4.lits_len.toNat ≤
                                                    hdr.lits_len.toNat + w.toNat := by
                                                rw [hlen4, hinv.2.2.1, BitVec.toNat_add]
                                                exact Nat.mod_le _ _
                                              have hmul_le :
                                                  bitwiseUnitGates op * (st.j.toNat + 1) ≤
                                                    bitwiseUnitGates op * w.toNat :=
                                                Nat.mul_le_mul_left _ (by omega)
                                              rw [Nat.mul_succ] at hmul_le
                                              refine hQ 0xFFFFFFFF#32 hdr4 g4 aig4 ht4 st.xs ml4
                                                hfr04 (Aig.extends_trans hinv.2.2.2.2.1 hgg4)
                                                (by have := hinv.2.2.2.2.2.1; omega) hinv4 hxs_len
                                                hinv.2.2.2.2.2.2.2.2.1 hlen_le hlen_sum
                                                (fun _ => hne4) ?_ (fun h0' => absurd h0' hne4)
                                                (fun _ => rfl) (by rw [hlp4]; exact hml4)
                                              intro _ _ _ _ _ haig_cap hmaxg
                                              apply hok4 hinv.2.2.2.1
                                              · rw [← hinv.2.2.2.2.1.1, hinv.2.1.aig_cap]
                                                have := hinv.2.2.2.2.2.1; omega
                                              · have := hinv.2.2.2.2.2.1; omega
                                          · ftactic =>
                                              have hoom04 : hdr4.oom = 0#32 := ‹hdr4.oom = 0#32›
                                              obtain ⟨hrb4, hev4⟩ := hpost4 hoom04
                                              obtain ⟨hj1, hinv'⟩ := bitwiseInvR_step hsA_sum
                                                hsB_sum hwfA hwfB hinv0 hinv hlt hfr04 hlen4 hoom04
                                                hgg4 hsz4 hinv4 hrb4 hev4 hio
                                              refine hrec ⟨st.j + 1#32, hdr4, g4, aig4, ht4,
                                                  st.xs.set (hdr.lits_len.toNat + st.j.toNat)
                                                    g_res⟩ _ (by dsimp only; omega) hinv' ?_
                                              dsimp only
                                              rw [hlp4, ← ho_idx, ← ‹_ = st.xs.set _ g_res›]
                                            fframe
                                      · intro Jg hJg
                                        have hlen0 := aigInvR_aigLen_mono hinv0
                                          hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.1
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hop3 : op = 3#32 := ‹op = 3#32›
                                              exact bitwise_gate_branch hMkAnd hsA_sum hsB_sum hwfA
                                                hwfB hlen0 hinv hlt (by rw [hop3]; rfl)
                                                (by rw [hop3]; simp [bitwiseUnitGates])
                                                (by rw [hlp]; exact hml3) hJg
                                          · ftactic =>
                                              have hne3 : op ≠ 3#32 := ‹op ≠ 3#32›
                                              refine wp_join_group
                                                (BitwiseGateJoinR h a_off b_off op hdr st R)
                                                (fun _ ⟨_, ⟨⟩⟩ _ h4 => by
                                                  sym => fsteps; ftactic => exact h4) ?_
                                              intro Jg2 hJg2
                                              sym =>
                                                fsteps
                                                · ftactic =>
                                                    have hop4 : op = 4#32 := ‹op = 4#32›
                                                    exact bitwise_gate_branch hAigOr hsA_sum
                                                      hsB_sum hwfA hwfB hlen0 hinv hlt
                                                      (by rw [hop4]; rfl)
                                                      (by rw [hop4]; simp [bitwiseUnitGates])
                                                      (by rw [hlp]; exact hml3) hJg2
                                                · ftactic =>
                                                    have hne4 : op ≠ 4#32 := ‹op ≠ 4#32›
                                                    have hop5 : op = 5#32 := by
                                                      have := hop
                                                      simp only [bitwiseOpValid,
                                                        decide_eq_true_eq] at this
                                                      rcases this with rfl | rfl | rfl
                                                      · exact absurd rfl hne3
                                                      · exact absurd rfl hne4
                                                      · rfl
                                                    exact bitwise_gate_branch hAigXor hsA_sum
                                                      hsB_sum hwfA hwfB hlen0 hinv hlt
                                                      (by rw [hop5]; rfl)
                                                      (by rw [hop5]; simp [bitwiseUnitGates])
                                                      (by rw [hlp]; exact hml3) hJg2
                                  · ftactic =>
                                      have hge : w.toNat ≤ st.j.toNat :=
                                        Nat.le_of_not_lt ‹¬ st.j.toNat < w.toNat›
                                      have heq : st.j.toNat = w.toNat := by have := hinv.1; omega
                                      have hlen_le :
                                          hdr.lits_len.toNat ≤ st.hdr.lits_len.toNat := by
                                        have := hdr.lits_cap.isLt
                                        rw [hinv.2.2.1, BitVec.toNat_add,
                                          Nat.mod_eq_of_lt (by omega)]
                                        omega
                                      have hlen_sum :
                                          st.hdr.lits_len.toNat ≤ hdr.lits_len.toNat + w.toNat := by
                                        rw [hinv.2.2.1, BitVec.toNat_add]; exact Nat.mod_le _ _
                                      refine hQ hdr.lits_len st.hdr st.g st.aigW st.htS st.xs ml3
                                        hinv.2.1 hinv.2.2.2.2.1 (heq ▸ hinv.2.2.2.2.2.1)
                                        hinv.2.2.2.2.2.2.1 hxs_len hinv.2.2.2.2.2.2.2.2.1 hlen_le
                                        hlen_sum (fun hne => absurd h0 hne)
                                        (fun _ _ _ _ _ _ _ => hinv.2.2.2.1) ?_
                                        (fun hne => absurd hinv.2.2.2.1 hne)
                                        (by rw [hlp]; exact hml3)
                                      intro _
                                      exact ⟨h0, hop, hsA, hsB, hroom', rfl, hinv.2.2.1,
                                        heq ▸ hinv.2.2.2.2.2.2.2.2.2.1,
                                        fun i hi => hinv.2.2.2.2.2.2.2.2.2.2 i (heq ▸ hi)⟩
                        · next hnroom =>
                          intro m1 hm1
                          let hdr1 : BVHdr :=
                            { hdr with oom := if hdr.oom ≠ 0#32 then hdr.oom else 1#32 }
                          have hoom1 : hdr1.oom = 1#32 := by simp [hdr1, h0]
                          have hfr1 : BlastFrameR hdr hdr1 := BlastFrameR.set_oom hdr _
                          sym =>
                            fsteps
                            ftactic =>
                              refine hQ 0xFFFFFFFF#32 hdr1 g aigW htS lits0 m1 hfr1 (aig_le_refl g)
                                (Nat.le_add_right _ _) (aigInvR_set_oom _ hinv0) rfl
                                (fun _ _ => rfl) (Nat.le_refl _) (Nat.le_add_right _ _)
                                (fun hne => absurd h0 hne)
                                (fun _ _ _ _ hr _ _ => False.elim (hnroom ⟨h0, hsA_cap, hr⟩))
                                (fun h0' => absurd h0' (by rw [hoom1]; decide)) (fun _ => rfl) ?_
                            fframe
                    · tactic =>
                        exact ⟨rfl, fun ⟨_, _, hs⟩ =>
                          Bool.noConfusion (hs.symm.trans ‹sliceBoundsOkR hdr b_off w = false›)⟩
              · tactic =>
                  exact ⟨rfl, fun ⟨_, hs, _⟩ =>
                    Bool.noConfusion (hs.symm.trans ‹sliceBoundsOkR hdr a_off w = false›)⟩
  · intro J1 hJ1
    sym =>
      fsteps
      · ftactic =>
          have hne3 : op ≠ 3#32 := ‹op ≠ 3#32›
          have hne4 : op ≠ 4#32 := ‹op ≠ 4#32›
          have hne5 : op ≠ 5#32 := ‹op ≠ 5#32›
          have hfr : BlastFrameR hdr { hdr with oom := 1#32 } := BlastFrameR.set_oom hdr 1#32
          have hinv_bad : bitwiseOpValid op = false := by
            simp only [bitwiseOpValid, decide_eq_false_iff_not]
            rintro (rfl | rfl | rfl) <;> contradiction
          refine hQ 0xFFFFFFFF#32 { hdr with oom := 1#32 } g aigW htS lits0 _ hfr (aig_le_refl g)
            (Nat.le_add_right _ _) (aigInvR_set_oom 1#32 hinv0) rfl (fun _ _ => rfl)
            (Nat.le_refl _) (Nat.le_add_right _ _) (fun _ => by simp)
            (fun _ hv => by rw [hinv_bad] at hv; cases hv)
            (fun h0 => False.elim (by simp at h0)) (fun _ => rfl) ?_
        fframe
      · tactic => exact ⟨rfl, by simp [bitwiseOpValid, ‹op = 5#32›]⟩
      · tactic => exact ⟨rfl, by simp [bitwiseOpValid, ‹op = 4#32›]⟩
      · tactic => exact ⟨rfl, by simp [bitwiseOpValid, ‹op = 3#32›]⟩

/-! ## 6. Axiom Audit (standard axioms only, zero `sorryAx`) -/

#eval Lean.collectAxioms ``bvhdr_to_region
#eval Lean.collectAxioms ``bvhdr_region_merge
#eval Lean.collectAxioms ``bvHdrMem_eq_toBytes
#eval Lean.collectAxioms ``bitwise_gate_branch
#eval Lean.collectAxioms ``bv_blast_bin_bitwise_wp
#eval Lean.collectAxioms ``bv_full_adder_carry_wp

end FCRecordBitblastEvalTest

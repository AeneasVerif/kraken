/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_gates
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_next_u32
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_parse_gates` (`Proofs.Driver.cec_parse_gates`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Bitblast.Ref

private theorem rd32At_eq_rd32LE (bs : List UInt8) {off : Nat} (h : off + 4 ≤ bs.length) :
    rd32LE bs off = some (rd32At bs off, off + 4) := by
  have h0 : bs[off]?.getD 0 = bs[off] := by
    simp [List.getElem?_eq_getElem (by omega : off < bs.length)]
  have h1 : bs[off + 1]?.getD 0 = bs[off + 1] := by
    simp [List.getElem?_eq_getElem (by omega : off + 1 < bs.length)]
  have h2 : bs[off + 2]?.getD 0 = bs[off + 2] := by
    simp [List.getElem?_eq_getElem (by omega : off + 2 < bs.length)]
  have h3 : bs[off + 3]?.getD 0 = bs[off + 3] := by
    simp [List.getElem?_eq_getElem (by omega : off + 3 < bs.length)]
  simp [rd32LE, h, rd32At, h0, h1, h2, h3]

private theorem bv64_or_shl32_eq_encode (l0 l1 : BitVec 32) :
    (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64))) =
      encodeGate64 (UInt32.ofBitVec l0) (UInt32.ofBitVec l1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeGate64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.zeroExtend_eq_setWidth]
  by_cases h32 : i < 32
  · simp [hi, h32]
  · simp [hi, h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega]

private structure GateParseSt (s0 : CecCtxState) (probBs : List UInt8) where
  g : BitVec 32
  s : CecCtxState
  origW : List (BitVec 64)
  nodes : Array (UInt32 × UInt32)
  hsEq : { s0 with pos_ptr := s.pos_ptr } = s
  hstr : StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs
  hgGe : s0.n_pi.toNat + 1 ≤ g.toNat
  hgLe : g.toNat ≤ s0.orig_len.toNat
  hpos : s.pos_ptr = s0.pos_ptr + BitVec.ofNat 64 (8 * (g.toNat - (s0.n_pi.toNat + 1)))
  horigLen : origW.length = s0.orig_len.toNat
  hnodesSz : nodes.size = g.toNat - (s0.n_pi.toNat + 1)
  hwf : ({ A := s0.n_pi.toNat, nodes := nodes } : Aig).Wf
  hgate : ∀ i, s0.n_pi.toNat + 1 ≤ i → i < g.toNat →
    ∃ gate, nodes[i - (s0.n_pi.toNat + 1)]? = some gate ∧
      origW[i]? = some (encodeGate64 gate.1 gate.2) ∧
      gate.1.toNat / 2 < i ∧ gate.2.toNat / 2 < i
  hpref : parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
      (s0.pos_ptr.toNat - s0.prob_ptr.toNat) 0 #[] =
    parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
      (s.pos_ptr.toNat - s0.prob_ptr.toNat) (g.toNat - (s0.n_pi.toNat + 1)) nodes

private theorem gateParseSt_push {s0 : CecCtxState} {probBs : List UInt8}
    (st : GateParseSt s0 probBs) (hng : st.g.toNat < s0.orig_len.toNat)
    (horigSum : s0.n_pi.toNat + 1 + s0.n_gates.toNat = s0.orig_len.toNat)
    (hmax : s0.orig_len.toNat < cecMaxNodesNat)
    (l0 l1 : BitVec 32)
    (hl0 : (l0 >>> 1).toNat < st.g.toNat) (hl1 : (l1 >>> 1).toNat < st.g.toNat)
    (hrem : 4 ≤ st.s.prob_end.toNat - st.s.pos_ptr.toNat)
    (hrem2 : 4 ≤ st.s.prob_end.toNat - (st.s.pos_ptr + 4#64).toNat)
    (hl0Eq : l0 = (rd32At probBs (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat)).toBitVec)
    (hl1Eq : l1 =
      (rd32At probBs ((st.s.pos_ptr + 4#64).toNat - st.s.prob_ptr.toNat)).toBitVec) :
    let s' := { st.s with pos_ptr := (st.s.pos_ptr + 4#64) + 4#64 }
    let origW' := st.origW.set st.g.toNat
      (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64)))
    let nodes' := st.nodes.push (UInt32.ofBitVec l0, UInt32.ofBitVec l1)
    ∃ st' : GateParseSt s0 probBs,
      st'.g = st.g + 1#32 ∧ st'.s = s' ∧ st'.origW = origW' ∧ st'.nodes = nodes' := by
  have hg32 : st.g.toNat + 1 < 2 ^ 32 := by
    have := hmax; unfold cecMaxNodesNat at *; omega
  have hg1 : (st.g + 1#32).toNat = st.g.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hg32]
  have hstr0 := st.hstr
  rcases hstr0 with ⟨hsb, hse, hlen⟩
  have hp4Lt : st.s.pos_ptr.toNat + 4 < 2 ^ 64 := by
    have := st.s.prob_end.isLt; omega
  have hp4 : (st.s.pos_ptr + 4#64).toNat = st.s.pos_ptr.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt hp4Lt]
  have hp8Lt : st.s.pos_ptr.toNat + 8 < 2 ^ 64 := by
    rw [hp4] at hrem2
    have := st.s.prob_end.isLt; omega
  have hp8 : ((st.s.pos_ptr + 4#64) + 4#64).toNat = st.s.pos_ptr.toNat + 8 := by
    rw [BitVec.toNat_add, hp4, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt hp8Lt]
  have hoff : (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 4 ≤ probBs.length := by omega
  have hoff2 : ((st.s.pos_ptr + 4#64).toNat - st.s.prob_ptr.toNat) + 4 ≤ probBs.length := by
    rw [hp4]; omega
  let s' := { st.s with pos_ptr := (st.s.pos_ptr + 4#64) + 4#64 }
  let origW' := st.origW.set st.g.toNat
    (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64)))
  let nodes' := st.nodes.push (UInt32.ofBitVec l0, UInt32.ofBitVec l1)
  have hsEq' : { s0 with pos_ptr := s'.pos_ptr } = s' := by
    calc { s0 with pos_ptr := s'.pos_ptr }
        = { { s0 with pos_ptr := st.s.pos_ptr } with pos_ptr := (st.s.pos_ptr + 4#64) + 4#64 } :=
          rfl
      _ = s' := by rw [st.hsEq]
  have hstr' : StreamReadable s'.prob_ptr s'.pos_ptr s'.prob_end probBs := by
    change StreamReadable st.s.prob_ptr ((st.s.pos_ptr + 4#64) + 4#64) st.s.prob_end probBs
    exact ⟨by rw [hp8]; omega, by rw [hp8]; omega, hlen⟩
  have hpos' : (st.s.pos_ptr + 4#64) + 4#64 =
      s0.pos_ptr + BitVec.ofNat 64 (8 * ((st.g + 1#32).toNat - (s0.n_pi.toNat + 1))) := by
    rw [hg1, st.hpos, BitVec.add_assoc, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq
    have hp0 := s0.pos_ptr.isLt; have := st.hgGe
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hm2 : 8 * (st.g.toNat - (s0.n_pi.toNat + 1)) < 2 ^ 64 := by
      have := hmax; unfold cecMaxNodesNat at *; omega
    have h4lt : 4 < 2 ^ 64 := by omega
    have h8lt : 4 + 4 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt h4lt, Nat.mod_eq_of_lt h8lt]
    have hm1 : (8 * (st.g.toNat - (s0.n_pi.toNat + 1)) + (4 + 4)) % 2 ^ 64 =
        (8 * (st.g.toNat + 1 - (s0.n_pi.toNat + 1))) % 2 ^ 64 := by
      rw [show 8 * (st.g.toNat - (s0.n_pi.toNat + 1)) + (4 + 4) =
        8 * (st.g.toNat + 1 - (s0.n_pi.toNat + 1)) by omega]
    exact hm1
  have hdiv : ∀ x : BitVec 32, (x >>> 1).toNat = x.toNat / 2 := fun x => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hl0Div : l0.toNat / 2 < st.g.toNat := by rwa [← hdiv]
  have hl1Div : l1.toNat / 2 < st.g.toNat := by rwa [← hdiv]
  have hwf' : Aig.Wf ⟨s0.n_pi.toNat, nodes'⟩ := by
    intro idx hidx
    simp only [nodes', Array.size_push] at hidx
    by_cases hlast : idx = st.nodes.size
    · subst hlast
      simp only [nodes', Array.getElem_push_eq]
      have := st.hgGe
      have hidxEq : s0.n_pi.toNat + 1 + st.nodes.size = st.g.toNat := by
        rw [st.hnodesSz]; omega
      rw [hidxEq]
      have hu0 : ((UInt32.ofBitVec l0) >>> 1).toNat = l0.toNat / 2 := by
        rw [UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
        simp [Nat.shiftRight_eq_div_pow]
      have hu1 : ((UInt32.ofBitVec l1) >>> 1).toNat = l1.toNat / 2 := by
        rw [UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
        simp [Nat.shiftRight_eq_div_pow]
      exact ⟨by rw [hu0]; exact hl0Div, by rw [hu1]; exact hl1Div⟩
    · have hlt : idx < st.nodes.size := by omega
      simp only [nodes', Array.getElem_push_lt hlt]
      exact st.hwf idx hlt
  have hgate' : ∀ i, s0.n_pi.toNat + 1 ≤ i → i < (st.g + 1#32).toNat →
      ∃ gate, nodes'[i - (s0.n_pi.toNat + 1)]? = some gate ∧
        origW'[i]? = some (encodeGate64 gate.1 gate.2) ∧
        gate.1.toNat / 2 < i ∧ gate.2.toNat / 2 < i := by
    intro i hi1 hi2
    rw [hg1] at hi2
    by_cases heq : i = st.g.toNat
    · subst heq
      have hsub : st.g.toNat - (s0.n_pi.toNat + 1) = st.nodes.size := by
        rw [st.hnodesSz]
      have hltLen : st.g.toNat < st.origW.length := by rw [st.horigLen]; exact hng
      refine ⟨(UInt32.ofBitVec l0, UInt32.ofBitVec l1), ?_, ?_, hl0Div, hl1Div⟩
      · simp only [nodes']; rw [hsub, Array.getElem?_push_size]
      · simp only [origW']; rw [List.getElem?_set_self hltLen, bv64_or_shl32_eq_encode]
    · have hltg : i < st.g.toNat := by omega
      obtain ⟨gate, hn, ho, h1, h2⟩ := st.hgate i hi1 hltg
      have hltSz : i - (s0.n_pi.toNat + 1) < st.nodes.size := by rw [st.hnodesSz]; omega
      refine ⟨gate, ?_, ?_, h1, h2⟩
      · simp only [nodes']
        rw [Array.getElem?_push_lt hltSz, ← Array.getElem?_eq_getElem hltSz]
        exact hn
      · simp only [origW']; rw [List.getElem?_set_ne (Ne.symm heq)]; exact ho
  have hpref' : parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
        (s0.pos_ptr.toNat - s0.prob_ptr.toNat) 0 #[] =
      parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
        (s'.pos_ptr.toNat - s0.prob_ptr.toNat)
        ((st.g + 1#32).toNat - (s0.n_pi.toNat + 1)) nodes' := by
    rw [st.hpref]
    have := st.hgGe
    have hidxLt : st.g.toNat - (s0.n_pi.toNat + 1) < s0.n_gates.toNat := by omega
    have hr1 : rd32LE probBs (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) =
        some (UInt32.ofBitVec l0, (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 4) := by
      rw [rd32At_eq_rd32LE probBs hoff, hl0Eq]
    have hr2 : rd32LE probBs ((st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 4) =
        some (UInt32.ofBitVec l1, (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 8) := by
      have hsub4 : (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 4 =
          (st.s.pos_ptr + 4#64).toNat - st.s.prob_ptr.toNat := by rw [hp4]; omega
      rw [hsub4, rd32At_eq_rd32LE probBs hoff2, hl1Eq, hp4]
      have : ((st.s.pos_ptr.toNat + 4) - st.s.prob_ptr.toNat) + 4 =
          (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 8 := by omega
      rw [this]
    have hnd : s0.n_pi.toNat + 1 + (st.g.toNat - (s0.n_pi.toNat + 1)) = st.g.toNat := by omega
    have hu0 : ((UInt32.ofBitVec l0) >>> 1).toNat < st.g.toNat := by
      rw [UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
      simpa [Nat.shiftRight_eq_div_pow] using hl0Div
    have hu1 : ((UInt32.ofBitVec l1) >>> 1).toNat < st.g.toNat := by
      rw [UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
      simpa [Nat.shiftRight_eq_div_pow] using hl1Div
    have hp8Sub : s'.pos_ptr.toNat - s0.prob_ptr.toNat =
        (st.s.pos_ptr.toNat - s0.prob_ptr.toNat) + 8 := by
      have hpbEq : st.s.prob_ptr = s0.prob_ptr := by rw [← st.hsEq]
      change ((st.s.pos_ptr + 4#64) + 4#64).toNat - s0.prob_ptr.toNat = _
      rw [hp8, ← hpbEq]; omega
    have hgSub : (st.g + 1#32).toNat - (s0.n_pi.toNat + 1) =
        (st.g.toNat - (s0.n_pi.toNat + 1)) + 1 := by omega
    have hpbEq : st.s.prob_ptr = s0.prob_ptr := by rw [← st.hsEq]
    rw [hpbEq] at hr1 hr2
    have hstep : parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
          (st.s.pos_ptr.toNat - s0.prob_ptr.toNat) (st.g.toNat - (s0.n_pi.toNat + 1)) st.nodes =
        parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
          (s'.pos_ptr.toNat - s0.prob_ptr.toNat)
          ((st.g + 1#32).toNat - (s0.n_pi.toNat + 1)) nodes' := by
      have hguard : (decide ((UInt32.ofBitVec l0 >>> 1).toNat < st.g.toNat) &&
          decide ((UInt32.ofBitVec l1 >>> 1).toNat < st.g.toNat)) = true := by
        simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hl0Div, hl1Div]
      conv => lhs; unfold parseGates
      simp only [hidxLt, ↓reduceIte]
      rw [hr1]
      dsimp only
      rw [hr2]
      dsimp only
      simp only [hnd, hguard, ↓reduceIte]
      rw [← hp8Sub, ← hgSub]
    exact hstep
  have hprefOut : parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
        (s0.pos_ptr.toNat - s0.prob_ptr.toNat) 0 #[] =
      parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
        (s'.pos_ptr.toNat - s0.prob_ptr.toNat)
        ((st.g + 1#32).toNat - (s0.n_pi.toNat + 1)) nodes' := hpref'
  have hge' : s0.n_pi.toNat + 1 ≤ (st.g + 1#32).toNat := by
    have := st.hgGe; rw [hg1]; omega
  have hle' : (st.g + 1#32).toNat ≤ s0.orig_len.toNat := by
    rw [hg1]; omega
  exact ⟨⟨st.g + 1#32, s', origW', nodes', hsEq', hstr', hge', hle', hpos',
    by simp [origW', st.horigLen],
    by have := st.hgGe; simp [nodes', st.hnodesSz, hg1]; omega,
    hwf', hgate', hprefOut⟩, rfl, rfl, rfl, rfl⟩

/-- WP soundness proof for `cec_parse_gates`. -/
public theorem cec_parse_gates_wp (Γ : Env)
    (hNext : ∀ xs m Q X, cecNextU32Spec xs m Q X →
      Γ "cec_next_u32" [i64] [.bool, i32] xs m Q X) :
    ∀ xs m Q X, cecParseGatesSpec xs m Q X →
      Func.wp Γ cec_parse_gates_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s0, origW0, probBs, R, hstr0, horigLen0, horigSum, hmax, hm0, hQ⟩
  have hcEq : s0.orig_aig = s0.orig_aig := rfl
  have hpi32 : s0.n_pi.toNat + 1 ≤ s0.orig_len.toNat := by omega
  have hgInitLt : s0.n_pi.toNat + 1 < 2 ^ 32 := by
    have := hmax; unfold cecMaxNodesNat at *; omega
  have hgInitNat : (s0.n_pi + 1#32).toNat = s0.n_pi.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hgInitLt]
  let hst0 : GateParseSt s0 probBs :=
    ⟨s0.n_pi + 1#32, s0, origW0, #[], rfl, hstr0, by omega, by omega,
      by simp [hgInitNat], horigLen0, by simp [hgInitNat],
      fun i hi => by simp at hi, fun i h1 h2 => by omega, by simp [hgInitNat]⟩
  rw [cecCtxMem_eq_At] at hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_record (ts := [i32, .bool, i32, i32])
          (proj := fun st : GateParseSt s0 probBs × Bool × BitVec 32 × BitVec 32 =>
            (st.1.g, st.2.1, st.2.2.1, st.2.2.2, ()))
          (μ := fun st => s0.orig_len.toNat - st.1.g.toNat)
          (Inv := fun _ => True)
          (MemPred := fun st => Eq ((toCecCtx st.1.s).At cxPtr) ⋆
            array64 s0.orig_aig st.1.origW ⋆ bytesMem s0.prob_ptr probBs)
          (R := R) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic => exact hJ ⟨hst0, false, 0#32, 0#32⟩ m trivial hm0
        · rintro J ⟨st, ok0, v0, v1⟩ ml _ hmst ih
          dsimp only at hmst ⊢
          rw [Blocks.get_here]
          dsimp only
          have hsEq := st.hsEq
          have hoa : st.s.orig_aig = s0.orig_aig := by rw [← hsEq]
          have hol : st.s.orig_len = s0.orig_len := by rw [← hsEq]
          have hpb : st.s.prob_ptr = s0.prob_ptr := by rw [← hsEq]
          have hpe : st.s.prob_end = s0.prob_end := by rw [← hsEq]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hglt : st.g.toNat < s0.orig_len.toNat := by bv_omega
                sym =>
                  fsteps
                  ftactic =>
                    have hstr := st.hstr
                    apply wp_call_of_spec
                    apply hNext
                    unfold vals Arg.val; dsimp only
                    refine ⟨st.s, probBs, array64 s0.orig_aig st.origW ⋆ R,
                      hstr.1, hstr.2.2, ?_, ?_⟩
                    · rw [cecCtxMem_eq_At, hpb]; framecalc using hmst
                    · by_cases hrem : st.s.pos_ptr.toNat ≤ st.s.prob_end.toNat ∧
                          4 ≤ st.s.prob_end.toNat - st.s.pos_ptr.toNat
                      · simp only [hrem]
                        intro m1 hm1
                        rw [cecCtxMem_eq_At] at hm1
                        sym =>
                          fsteps
                          ftactic =>
                            let s1 := { st.s with pos_ptr := st.s.pos_ptr + 4#64 }
                            have hp4Lt : st.s.pos_ptr.toNat + 4 < 2 ^ 64 := by
                              have := st.s.prob_end.isLt; omega
                            have hp4 : s1.pos_ptr.toNat = st.s.pos_ptr.toNat + 4 := by
                              change (st.s.pos_ptr + 4#64).toNat = _
                              rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
                                Nat.mod_eq_of_lt hp4Lt]
                            have hlen1 : s1.prob_end.toNat = s1.prob_ptr.toNat + probBs.length :=
                              hstr.2.2
                            apply wp_call_of_spec
                            apply hNext
                            unfold vals Arg.val; dsimp only
                            refine ⟨s1, probBs, array64 s0.orig_aig st.origW ⋆ R,
                              by have := hstr.1
                                 change st.s.prob_ptr.toNat ≤ s1.pos_ptr.toNat
                                 rw [hp4]; omega,
                              hlen1, ?_, ?_⟩
                            · rw [cecCtxMem_eq_At, hpb]; framecalc using hm1
                            by_cases hrem2 : s1.pos_ptr.toNat ≤ s1.prob_end.toNat ∧
                                4 ≤ s1.prob_end.toNat - s1.pos_ptr.toNat
                            · simp only [hrem2]
                              intro m2 hm2
                              let l0 : BitVec 32 :=
                                (rd32At probBs (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat)).toBitVec
                              let l1 : BitVec 32 :=
                                (rd32At probBs (s1.pos_ptr.toNat - s1.prob_ptr.toNat)).toBitVec
                              rw [cecCtxMem_eq_At] at hm2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hse2 : { s0 with pos_ptr := s1.pos_ptr + 4#64 } =
                                        { st.s with pos_ptr := s1.pos_ptr + 4#64 } := by
                                      calc { s0 with pos_ptr := s1.pos_ptr + 4#64 }
                                          = { { s0 with pos_ptr := st.s.pos_ptr } with
                                              pos_ptr := s1.pos_ptr + 4#64 } := rfl
                                        _ = { st.s with pos_ptr := s1.pos_ptr + 4#64 } := by
                                            rw [hsEq]
                                    refine hQ false { st.s with pos_ptr := s1.pos_ptr + 4#64 }
                                      st.origW _ (by rw [st.horigLen]) hse2 ?_
                                      (fun h => by cases h)
                                    have hpb2 : s1.prob_ptr = s0.prob_ptr := hpb
                                    rw [hpb2] at hm2
                                    rw [cecCtxMem_eq_At]; framecalc using hm2
                                · ftactic =>
                                    have hse2 : { s0 with pos_ptr := s1.pos_ptr + 4#64 } =
                                        { st.s with pos_ptr := s1.pos_ptr + 4#64 } := by
                                      calc { s0 with pos_ptr := s1.pos_ptr + 4#64 }
                                          = { { s0 with pos_ptr := st.s.pos_ptr } with
                                              pos_ptr := s1.pos_ptr + 4#64 } := rfl
                                        _ = { st.s with pos_ptr := s1.pos_ptr + 4#64 } := by
                                            rw [hsEq]
                                    refine hQ false { st.s with pos_ptr := s1.pos_ptr + 4#64 }
                                      st.origW _ (by rw [st.horigLen]) hse2 ?_
                                      (fun h => by cases h)
                                    have hpb2 : s1.prob_ptr = s0.prob_ptr := hpb
                                    rw [hpb2] at hm2
                                    rw [cecCtxMem_eq_At]; framecalc using hm2
                                · ftactic =>
                                    have hl0 : (l0 >>> 1).toNat < st.g.toNat :=
                                      Nat.lt_of_not_le (by assumption)
                                    have hl1 : (l1 >>> 1).toNat < st.g.toNat :=
                                      Nat.lt_of_not_le (by assumption)
                                    have hgLtLen : st.g.toNat < st.origW.length := by
                                      rw [st.horigLen]; exact hglt
                                    obtain ⟨st', hg', hs', ho', hn'⟩ := gateParseSt_push st hglt
                                      horigSum hmax l0 l1 hl0 hl1 hrem.2 hrem2.2 rfl rfl
                                    sym =>
                                      fsteps
                                      ftactic =>
                                        rw [show st.g + (1 : BitVec 32) = st'.g from hg'.symm]
                                        refine ih ⟨st', true, l0, l1⟩ _
                                          (by dsimp only; rw [hg']; bv_omega) trivial ?_
                                        dsimp only
                                        rw [hs', ho', ← hpb]
                                        framecalc
                            · simp only [hrem2, ↓reduceIte]
                              sym =>
                                fsteps
                                ftactic =>
                                  have hse1 : { s0 with pos_ptr := s1.pos_ptr } = s1 := by
                                    calc { s0 with pos_ptr := s1.pos_ptr }
                                        = { { s0 with pos_ptr := st.s.pos_ptr } with
                                            pos_ptr := st.s.pos_ptr + 4#64 } := rfl
                                      _ = s1 := by rw [hsEq]
                                  refine hQ false s1 st.origW _ (by rw [st.horigLen])
                                    hse1 ?_ (fun h => by cases h)
                                  have hpb1 : st.s.prob_ptr = s0.prob_ptr := hpb
                                  rw [hpb1] at hm1
                                  rw [cecCtxMem_eq_At]; framecalc using hm1
                      · simp only [hrem, ↓reduceIte]
                        sym =>
                          fsteps
                          ftactic =>
                            refine hQ false st.s st.origW _ (by rw [st.horigLen]) hsEq ?_
                              (fun h => by cases h)
                            rw [cecCtxMem_eq_At]; framecalc using hmst
            · ftactic =>
                have hle := st.hgLe
                have hdone : st.g.toNat = s0.orig_len.toNat := by bv_omega
                have hgNodes : st.nodes.size = s0.n_gates.toNat := by
                  rw [st.hnodesSz, hdone]; omega
                let g : Aig := { A := s0.n_pi.toNat, nodes := st.nodes }
                have hsEq' := st.hsEq
                have hOrigInv : OrigAigInv st.s st.origW g := by
                  refine ⟨st.hwf, by rw [← hsEq'], by rw [← hsEq', hgNodes]; exact horigSum.symm,
                    by rw [← hsEq']; exact hmax, by rw [← hsEq', st.horigLen], fun i h1 h2 => ?_⟩
                  rw [← hsEq'] at h2
                  rw [← hdone] at h2
                  exact st.hgate i h1 h2
                have hposEnd : st.s.pos_ptr =
                    s0.pos_ptr + BitVec.ofNat 64 (8 * s0.n_gates.toNat) := by
                  rw [st.hpos, hdone]
                  congr 2; omega
                have hprefEnd : parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
                    (s0.pos_ptr.toNat - s0.prob_ptr.toNat) 0 #[] =
                    some (g.nodes, st.s.pos_ptr.toNat - s0.prob_ptr.toNat) := by
                  rw [st.hpref, hdone]
                  have hsubEq : s0.orig_len.toNat - (s0.n_pi.toNat + 1) = s0.n_gates.toNat := by
                    omega
                  rw [hsubEq]
                  unfold parseGates
                  simp [g]
                refine hQ true st.s st.origW ml st.horigLen hsEq ?_
                  (fun _ => ⟨st.hstr, g, hOrigInv, hprefEnd, hposEnd⟩)
                rw [cecCtxMem_eq_At]
                framecalc using hmst

end LeanQbe.T.Examples.Cec.Proofs.Driver

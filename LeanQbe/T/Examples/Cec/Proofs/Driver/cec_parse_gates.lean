/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_gates
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_next_u32
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_parse_outs
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_parse_gates` (`Proofs.Driver.cec_parse_gates`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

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

private abbrev GateParseData :=
  BitVec 32 × CecCtxState × List (BitVec 64) × Array (UInt32 × UInt32)

private def GateParseInv (s0 : CecCtxState) (probBs : List UInt8) (d : GateParseData) : Prop :=
  let (g, s, origW, nodes) := d
  { s0 with pos_ptr := s.pos_ptr } = s ∧
  StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs ∧
  s0.n_pi.toNat + 1 ≤ g.toNat ∧
  g.toNat ≤ s0.orig_len.toNat ∧
  s.pos_ptr = s0.pos_ptr + BitVec.ofNat 64 (8 * (g.toNat - (s0.n_pi.toNat + 1))) ∧
  origW.length = s0.orig_len.toNat ∧
  nodes.size = g.toNat - (s0.n_pi.toNat + 1) ∧
  ({ A := s0.n_pi.toNat, nodes := nodes } : Aig).Wf ∧
  (∀ i, s0.n_pi.toNat + 1 ≤ i → i < g.toNat →
    ∃ gate, nodes[i - (s0.n_pi.toNat + 1)]? = some gate ∧
      origW[i]? = some (encodeGate64 gate.1 gate.2) ∧
      gate.1.toNat / 2 < i ∧ gate.2.toNat / 2 < i) ∧
  parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
      (s0.pos_ptr.toNat - s0.prob_ptr.toNat) 0 #[] =
    parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
      (s.pos_ptr.toNat - s0.prob_ptr.toNat) (g.toNat - (s0.n_pi.toNat + 1)) nodes

private theorem bv32_add1_lt_pg {x n : BitVec 32} (h : x.toNat < n.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem pg_sub_succ_lt {g n : Nat} (h : g < n) : n - (g + 1) < n - g := by omega
private theorem pg_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega
private theorem pg_sub_eq_of_sum {a b c : Nat} (h : a + b = c) : c - a = b := by omega
private theorem pg_add4_add4_pos (p0 : BitVec 64) {k : Nat} :
    (p0 + BitVec.ofNat 64 (8 * k) + 4#64) + 4#64 = p0 + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (8 * k) + (BitVec.ofNat 64 4 + BitVec.ofNat 64 4) = _
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1

private theorem gateParseInv_push {s0 s : CecCtxState} {probBs : List UInt8}
    {g : BitVec 32} {origW : List (BitVec 64)} {nodes : Array (UInt32 × UInt32)}
    (hinv : GateParseInv s0 probBs (g, s, origW, nodes))
    (hng : g.toNat < s0.orig_len.toNat)
    (horigSum : s0.n_pi.toNat + 1 + s0.n_gates.toNat = s0.orig_len.toNat)
    (l0 l1 : BitVec 32)
    (hl0 : (l0 >>> 1).toNat < g.toNat) (hl1 : (l1 >>> 1).toNat < g.toNat)
    (hrem : 4 ≤ s.prob_end.toNat - s.pos_ptr.toNat)
    (hrem2 : 4 ≤ s.prob_end.toNat - (s.pos_ptr + 4#64).toNat)
    (hl0Eq : l0 = (rd32At probBs (s.pos_ptr.toNat - s.prob_ptr.toNat)).toBitVec)
    (hl1Eq : l1 = (rd32At probBs ((s.pos_ptr + 4#64).toNat - s.prob_ptr.toNat)).toBitVec) :
    GateParseInv s0 probBs
      (g + 1#32,
       { s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 },
       origW.set g.toNat (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64))),
       nodes.push (UInt32.ofBitVec l0, UInt32.ofBitVec l1)) := by
  rcases hinv with ⟨hsEq, hstr, hgGe, _, hpos, horigLen, hnodesSz, hwf, hgate, hpref⟩
  have hg1 : (g + 1#32).toNat = g.toNat + 1 := bv32_add1_lt_pg hng
  have hl0Div : l0.toNat / 2 < g.toNat := by rwa [← bv32_lsr1_toNat]
  have hl1Div : l1.toNat / 2 < g.toNat := by rwa [← bv32_lsr1_toNat]
  obtain ⟨hsEq', hstr', hp8Sub, hr1, hr2⟩ :=
    cec_stream_read_u32_pair hsEq hstr hrem hrem2 hl0Eq hl1Eq
  let s' := { s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 }
  let origW' := origW.set g.toNat
    (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64)))
  let nodes' := nodes.push (UInt32.ofBitVec l0, UInt32.ofBitVec l1)
  have hgSub : (g + 1#32).toNat - (s0.n_pi.toNat + 1) =
      (g.toNat - (s0.n_pi.toNat + 1)) + 1 := by omega
  have hpos' : (s.pos_ptr + 4#64) + 4#64 =
      s0.pos_ptr + BitVec.ofNat 64 (8 * ((g + 1#32).toNat - (s0.n_pi.toNat + 1))) := by
    rw [hpos, hgSub]; exact pg_add4_add4_pos s0.pos_ptr
  have hwf' : Aig.Wf ⟨s0.n_pi.toNat, nodes'⟩ := by
    intro idx hidx
    simp only [nodes', Array.size_push] at hidx
    by_cases hlast : idx = nodes.size
    · subst hlast
      simp only [nodes', Array.getElem_push_eq,
        show s0.n_pi.toNat + 1 + nodes.size = g.toNat by rw [hnodesSz]; omega,
        u32_ofBV_lsr1_toNat]
      exact ⟨hl0Div, hl1Div⟩
    · have hlt : idx < nodes.size := by omega
      simpa only [nodes', Array.getElem_push_lt hlt] using hwf idx hlt
  have hgate' : ∀ i, s0.n_pi.toNat + 1 ≤ i → i < (g + 1#32).toNat →
      ∃ gate, nodes'[i - (s0.n_pi.toNat + 1)]? = some gate ∧
        origW'[i]? = some (encodeGate64 gate.1 gate.2) ∧
        gate.1.toNat / 2 < i ∧ gate.2.toNat / 2 < i := by
    intro i hi1 hi2; rw [hg1] at hi2
    by_cases heq : i = g.toNat
    · subst heq
      have hltLen : g.toNat < origW.length := by rw [horigLen]; exact hng
      refine ⟨(UInt32.ofBitVec l0, UInt32.ofBitVec l1),
        by simp only [nodes', hnodesSz.symm, Array.getElem?_push_size],
        by simp only [origW', List.getElem?_set_self hltLen, bv64_or_shl32_eq_encodeGate64],
        hl0Div, hl1Div⟩
    · obtain ⟨gate, hn, ho, h1, h2⟩ := hgate i hi1 (by omega)
      have hltSz : i - (s0.n_pi.toNat + 1) < nodes.size := by rw [hnodesSz]; omega
      exact ⟨gate,
        by simp only [nodes']; rw [Array.getElem?_push_lt hltSz, ← Array.getElem?_eq_getElem hltSz]
           exact hn,
        by simp only [origW']; rw [List.getElem?_set_ne (Ne.symm heq)]; exact ho, h1, h2⟩
  have hprefOut : parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
        (s0.pos_ptr.toNat - s0.prob_ptr.toNat) 0 #[] =
      parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
        (s'.pos_ptr.toNat - s0.prob_ptr.toNat)
        ((g + 1#32).toNat - (s0.n_pi.toNat + 1)) nodes' := by
    rw [hpref]
    have hidxLt : g.toNat - (s0.n_pi.toNat + 1) < s0.n_gates.toNat := by omega
    have hnd : s0.n_pi.toNat + 1 + (g.toNat - (s0.n_pi.toNat + 1)) = g.toNat := by omega
    have hguard : (decide ((UInt32.ofBitVec l0 >>> 1).toNat < g.toNat) &&
        decide ((UInt32.ofBitVec l1 >>> 1).toNat < g.toNat)) = true := by
      simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hl0Div, hl1Div]
    conv => lhs; unfold parseGates
    simp only [hidxLt, ↓reduceIte]
    rw [hr1]; dsimp only; rw [hr2]; dsimp only
    simp only [hnd, hguard, ↓reduceIte]
    rw [← hp8Sub, ← hgSub]
  exact ⟨hsEq', hstr', by rw [hg1]; omega, by rw [hg1]; omega, hpos',
    by simp [horigLen], by simp only [Array.size_push, hnodesSz, hgSub],
    hwf', hgate', hprefOut⟩

private theorem gateParseInv_init {s0 : CecCtxState} {origW0 : List (BitVec 64)}
    {probBs : List UInt8}
    (hstr0 : StreamReadable s0.prob_ptr s0.pos_ptr s0.prob_end probBs)
    (horigLen0 : origW0.length = s0.orig_len.toNat)
    (horigSum : s0.n_pi.toNat + 1 + s0.n_gates.toNat = s0.orig_len.toNat)
    (hmax : s0.orig_len.toNat < cecMaxNodesNat) :
    GateParseInv s0 probBs (s0.n_pi + 1#32, s0, origW0, #[]) := by
  have hgInitNat : (s0.n_pi + 1#32).toNat = s0.n_pi.toNat + 1 := by
    unfold cecMaxNodesNat at hmax
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, hstr0, by omega, by omega, by simp [hgInitNat], horigLen0, by simp [hgInitNat],
    fun _ hi => by simp at hi, fun _ h1 h2 => by omega, by simp [hgInitNat]⟩

/-- WP soundness proof for `cec_parse_gates`. -/
public theorem cec_parse_gates_wp (Γ : Env)
    (hNext : ∀ xs m Q X, cecNextU32Spec xs m Q X →
      Γ "cec_next_u32" [i64] [.bool, i32] xs m Q X) :
    ∀ xs m Q X, cecParseGatesSpec xs m Q X →
      Func.wp Γ cec_parse_gates_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s0, origW0, probBs, R, hstr0, horigLen0, horigSum, hmax, hm0, hQ⟩
  have hinv0 := gateParseInv_init hstr0 horigLen0 horigSum hmax
  rw [cecCtxMem_eq_At] at hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_record (ts := [i32, .bool, i32, i32])
          (proj := fun st : GateParseData × Bool × BitVec 32 × BitVec 32 =>
            (st.1.1, st.2.1, st.2.2.1, st.2.2.2, ()))
          (μ := fun st => s0.orig_len.toNat - st.1.1.toNat)
          (Inv := fun st => GateParseInv s0 probBs st.1)
          (MemPred := fun st => Eq ((toCecCtx st.1.2.1).At cxPtr) ⋆
            array64 s0.orig_aig st.1.2.2.1 ⋆ bytesMem s0.prob_ptr probBs)
          (R := R) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic => exact hJ ⟨(s0.n_pi + 1#32, s0, origW0, #[]), false, 0#32, 0#32⟩ m hinv0 hm0
        · rintro J ⟨⟨g, s, origW, nodes⟩, ok0, v0, v1⟩ ml hinv hmst ih
          dsimp only at hinv hmst ⊢
          rw [Blocks.get_here]; dsimp only
          have hsEq := hinv.1
          have hol : s.orig_len = s0.orig_len := by rw [← hsEq]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hglt : g.toNat < s0.orig_len.toNat := hol ▸ ‹g.toNat < s.orig_len.toNat›
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_cec_next_u32_step hNext hsEq hinv.2.1 hmst
                    · intro hmF
                      sym =>
                        fsteps
                        ftactic =>
                          exact hQ false s origW _ hinv.2.2.2.2.2.1 hsEq hmF
                            (fun h => by cases h)
                    intro s1 m1 hs1Def hsEq1 hrem1 hstr1 hm1
                    subst hs1Def
                    sym =>
                      fsteps
                      ftactic =>
                        apply wp_cec_next_u32_step hNext hsEq1 hstr1 hm1
                        · intro hmF1
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ false _ origW _ hinv.2.2.2.2.2.1 hsEq1 hmF1
                                (fun h => by cases h)
                        intro s2 m2 hs2Def hsEq2 hrem2 _ hm2
                        subst hs2Def
                        let s1 := { s with pos_ptr := s.pos_ptr + 4#64 }
                        let l0 : BitVec 32 :=
                          (rd32At probBs (s.pos_ptr.toNat - s.prob_ptr.toNat)).toBitVec
                        let l1 : BitVec 32 :=
                          (rd32At probBs (s1.pos_ptr.toNat - s1.prob_ptr.toNat)).toBitVec
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine hQ false _ origW _ hinv.2.2.2.2.2.1 hsEq2 ?_
                                (fun h => by cases h)
                              rw [cecCtxMem_eq_At]; framecalc using hm2
                          · ftactic =>
                              refine hQ false _ origW _ hinv.2.2.2.2.2.1 hsEq2 ?_
                                (fun h => by cases h)
                              rw [cecCtxMem_eq_At]; framecalc using hm2
                          · ftactic =>
                              have hl0 : (l0 >>> 1).toNat < g.toNat :=
                                Nat.lt_of_not_le (by assumption)
                              have hl1 : (l1 >>> 1).toNat < g.toNat :=
                                Nat.lt_of_not_le (by assumption)
                              have hgLtLen : g.toNat < origW.length :=
                                hinv.2.2.2.2.2.1.symm ▸ hglt
                              have hinv' := gateParseInv_push hinv hglt
                                horigSum l0 l1 hl0 hl1 hrem1 hrem2 rfl rfl
                              sym =>
                                fsteps
                                ftactic =>
                                  refine ih ⟨(g + 1#32,
                                    { s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 },
                                    origW.set g.toNat (BitVec.setWidth 64 l0 |||
                                      (BitVec.setWidth 64 l1 <<< (32 : BitVec 64))),
                                    nodes.push (UInt32.ofBitVec l0, UInt32.ofBitVec l1)),
                                    true, l0, l1⟩ _
                                    (by dsimp only; rw [bv32_add1_lt_pg hglt]
                                        exact pg_sub_succ_lt hglt) hinv' ?_
                                  dsimp only; framecalc
            · ftactic =>
                rcases hinv with
                  ⟨hsEq, hstr, _, hgLe, hpos, horigLen, hnodesSz, hwf, hgate, hpref⟩
                have hdone : g.toNat = s0.orig_len.toNat :=
                  pg_eq_of_le_not_lt hgLe (hol ▸ ‹¬ g.toNat < s.orig_len.toNat›)
                have hsubNg : s0.orig_len.toNat - (s0.n_pi.toNat + 1) = s0.n_gates.toNat :=
                  pg_sub_eq_of_sum horigSum
                have hgNodes : nodes.size = s0.n_gates.toNat := by
                  rw [hnodesSz, hdone, hsubNg]
                let ga : Aig := { A := s0.n_pi.toNat, nodes := nodes }
                have hOrigInv : OrigAigInv s origW ga := by
                  refine ⟨hwf, by rw [← hsEq], by rw [← hsEq, hgNodes]; exact horigSum.symm,
                    by rw [← hsEq]; exact hmax, by rw [← hsEq, horigLen], fun i h1 h2 => ?_⟩
                  rw [← hsEq, ← hdone] at h2
                  exact hgate i h1 h2
                have hposEnd : s.pos_ptr =
                    s0.pos_ptr + BitVec.ofNat 64 (8 * s0.n_gates.toNat) := by
                  rw [hpos, hdone, hsubNg]
                have hprefEnd : parseGates probBs s0.n_pi.toNat s0.n_gates.toNat
                    (s0.pos_ptr.toNat - s0.prob_ptr.toNat) 0 #[] =
                    some (ga.nodes, s.pos_ptr.toNat - s0.prob_ptr.toNat) := by
                  rw [hpref, hdone, hsubNg]
                  unfold parseGates
                  simp [ga]
                refine hQ true s origW ml horigLen hsEq ?_
                  (fun _ => ⟨hstr, ga, hOrigInv, hprefEnd, hposEnd⟩)
                rw [cecCtxMem_eq_At]; framecalc using hmst

end LeanQbe.T.Examples.Cec.Proofs.Driver

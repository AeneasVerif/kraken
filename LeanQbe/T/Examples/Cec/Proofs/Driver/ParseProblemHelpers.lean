/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_problem
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_next_u32
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_compute_layout
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_init_tables
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_gates
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_outs
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith

/-!
# Helpers for `cec_parse_problem` (`Proofs.Driver.ParseProblemHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Bitblast.Ref

public theorem wp_next_u32_prob {Γ : Env}
    (hNext : ∀ xs m Q X, cecNextU32Spec xs m Q X →
      Γ "cec_next_u32" [i64] [.bool, i32] xs m Q X)
    {cxPtr : BitVec 64} {s0 : CecCtxState} {tailBs probBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (K : Tup Val [.bool, i32] → Expr Val Cont [.bool])
    (k : Nat) (hk : k ≤ 16)
    (hm : (cecCtxMem cxPtr { s0 with pos_ptr := s0.prob_ptr + BitVec.ofNat 64 k } ⋆
      bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem s0.prob_ptr probBs ⋆ R) m)
    (hpend : s0.prob_end.toNat = s0.prob_ptr.toNat + probBs.length)
    (hle : k ≤ probBs.length)
    (hFail : (cecCtxMem cxPtr { s0 with pos_ptr := s0.prob_ptr + BitVec.ofNat 64 k } ⋆
      bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem s0.prob_ptr probBs ⋆ R) m →
      wp Γ Q X (K (false, 0#32, ())) m)
    (hOk : ∀ m', k + 4 ≤ probBs.length →
      (cecCtxMem cxPtr { s0 with pos_ptr := s0.prob_ptr + BitVec.ofNat 64 (k + 4) } ⋆
        bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
        bytesMem s0.prob_ptr probBs ⋆ R) m' →
      wp Γ Q X (K (true, (rd32At probBs k).toBitVec, ())) m') :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
        "cec_next_u32" (Arg.var cxPtr, ()) K)
      m := by
  let s : CecCtxState := { s0 with pos_ptr := s0.prob_ptr + BitVec.ofNat 64 k }
  have hfit : s.prob_ptr.toNat + k < 2 ^ 64 := by
    have := s0.prob_end.isLt; exact Nat.lt_of_le_of_lt (by dsimp only [s]; omega) this
  have hposNat : s.pos_ptr.toNat = s.prob_ptr.toNat + k := by
    dsimp only [s]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.mod_eq_of_lt hfit]
  have hge : s.prob_ptr.toNat ≤ s.pos_ptr.toNat := by omega
  have hoff : s.pos_ptr.toNat - s.prob_ptr.toNat = k := by omega
  apply wp_call_of_spec
  apply hNext
  simp only [vals, Arg.val]
  refine ⟨s, probBs, bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R,
    hge, hpend, by framecalc using hm, ?_⟩
  by_cases hrem : s.pos_ptr.toNat ≤ s.prob_end.toNat ∧ 4 ≤ s.prob_end.toNat - s.pos_ptr.toNat
  · simp only [hrem]
    intro m' hm'
    have hk4 : k + 4 ≤ probBs.length := by
      dsimp only [s] at hposNat hrem
      omega
    have hadd4 : s.pos_ptr + 4#64 = s0.prob_ptr + BitVec.ofNat 64 (k + 4) := by
      dsimp only [s]
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod]
    rw [hoff]
    rw [hadd4] at hm'
    exact hOk m' hk4 (by framecalc using hm')
  · simp only [hrem, ↓reduceIte]
    exact hFail hm

private theorem parseCecProb_of_parsed {probBs : List UInt8}
    {orig : Aig} {outs : List (UInt32 × UInt32)} {pos1 : Nat}
    (h20 : 20 ≤ probBs.length)
    (hm : (rd32At probBs 0).toBitVec = 843269443#32)
    (hv : (rd32At probBs 4).toBitVec = 2#32)
    (hpi : (rd32At probBs 8).toBitVec.toNat = orig.A)
    (hol : orig.A + 1 + (rd32At probBs 12).toBitVec.toNat < cecMaxNodesNat)
    (hno1 : 1 ≤ (rd32At probBs 16).toBitVec.toNat)
    (hno2 : (rd32At probBs 16).toBitVec.toNat ≤ cecMaxOutNat)
    (hg : parseGates probBs orig.A (rd32At probBs 12).toBitVec.toNat 20 0 #[] =
      some (orig.nodes, pos1))
    (ho : parseOutPairs probBs (orig.A + 1 + (rd32At probBs 12).toBitVec.toNat)
      (rd32At probBs 16).toBitVec.toNat pos1 [] = some (outs, probBs.length)) :
    parseCecProb probBs = some ⟨orig, outs⟩ := by
  unfold parseCecProb
  rw [rd32List_five probBs h20]
  dsimp only
  have hm' : (rd32At probBs 0 == cec2Magic) = true := by
    rw [beq_iff_eq]
    apply UInt32.eq_of_toBitVec_eq
    exact hm
  have hv' : (rd32At probBs 4 == cec2Version) = true := by
    rw [beq_iff_eq]
    apply UInt32.eq_of_toBitVec_eq
    exact hv
  have hg0 : (#[rd32At probBs 0, rd32At probBs 4, rd32At probBs 8, rd32At probBs 12,
      rd32At probBs 16].getD 0 0) = rd32At probBs 0 := rfl
  have hg1 : (#[rd32At probBs 0, rd32At probBs 4, rd32At probBs 8, rd32At probBs 12,
      rd32At probBs 16].getD 1 0) = rd32At probBs 4 := rfl
  have hg2 : (#[rd32At probBs 0, rd32At probBs 4, rd32At probBs 8, rd32At probBs 12,
      rd32At probBs 16].getD 2 0) = rd32At probBs 8 := rfl
  have hg3 : (#[rd32At probBs 0, rd32At probBs 4, rd32At probBs 8, rd32At probBs 12,
      rd32At probBs 16].getD 3 0) = rd32At probBs 12 := rfl
  have hg4 : (#[rd32At probBs 0, rd32At probBs 4, rd32At probBs 8, rd32At probBs 12,
      rd32At probBs 16].getD 4 0) = rd32At probBs 16 := rfl
  have hpi' : (#[rd32At probBs 0, rd32At probBs 4, rd32At probBs 8, rd32At probBs 12,
      rd32At probBs 16].getD 2 0).toNat = orig.A := by rw [hg2]; exact hpi
  have hol' : (orig.A + 1 + (#[rd32At probBs 0, rd32At probBs 4, rd32At probBs 8,
      rd32At probBs 12, rd32At probBs 16].getD 3 0).toNat) < cecMaxNodes := by
    rw [hg3]; exact hol
  have hno1' : 1 ≤ (#[rd32At probBs 0, rd32At probBs 4, rd32At probBs 8, rd32At probBs 12,
      rd32At probBs 16].getD 4 0).toNat := by rw [hg4]; exact hno1
  have hno2' : (#[rd32At probBs 0, rd32At probBs 4, rd32At probBs 8, rd32At probBs 12,
      rd32At probBs 16].getD 4 0).toNat ≤ cecMaxOut := by rw [hg4]; exact hno2
  simp only [hg0, hg1, hm', hv', hpi', hol', hno1', hno2',
    decide_true, Bool.and_self, ↓reduceIte]
  have hg' : parseGates probBs orig.A (rd32At probBs 12).toNat 20 0 #[] =
      some (orig.nodes, pos1) := hg
  have ho' : parseOutPairs probBs (orig.A + 1 + (rd32At probBs 12).toNat)
      (rd32At probBs 16).toNat pos1 [] = some (outs, probBs.length) := ho
  rw [hg3, hg4, hg']
  dsimp only
  rw [ho']
  simp only [beq_self_eq_true, ↓reduceIte]

private theorem cecModelInv_after_gates_outs
    {s8 s9 s10 : CecCtxState} {b8 : CecBufs}
    {origW' outW' : List (BitVec 64)} {orig : Aig} {outs : List (UInt32 × UInt32)}
    (hlay10 : CecLayoutInv s10 { b8 with origW := origW', outW := outW' })
    (horig9 : OrigAigInv s9 origW' orig)
    (hnew8 : NewAigInv s8 b8.newW { A := s8.n_pi.toNat, nodes := #[] })
    (hht8 : HtInv s8 b8.newW b8.ht)
    (hsub8 : SubstInv s8 b8.sub)
    (hout10 : OutPairsInv s10 outW' outs)
    (hn2l8 : LocalClearInv s8.new_cap.toNat b8.n2l)
    (hs9 : { s8 with pos_ptr := s9.pos_ptr } = s9)
    (hs10 : { s9 with pos_ptr := s10.pos_ptr } = s10)
    (hcur8 : s8.cur.toNat = s8.n_pi.toNat + 1) :
    CecModelInv s10 { b8 with origW := origW', outW := outW' } orig
      { A := s8.n_pi.toNat, nodes := #[] } outs ∧
    SubstOk orig { A := s8.n_pi.toNat, nodes := #[] }
      (b8.sub.map UInt32.ofBitVec).toArray s10.cur.toNat := by
  have hpi9 : s9.n_pi = s8.n_pi := by rw [← hs9]
  have hol9 : s9.orig_len = s8.orig_len := by rw [← hs9]
  have hpi10 : s10.n_pi = s9.n_pi := by rw [← hs10]
  have hol10 : s10.orig_len = s9.orig_len := by rw [← hs10]
  have hnl10 : s10.new_len = s8.new_len := by rw [← hs10, ← hs9]
  have hnc10 : s10.new_cap = s8.new_cap := by rw [← hs10, ← hs9]
  have hhc10 : s10.ht_cap = s8.ht_cap := by rw [← hs10, ← hs9]
  have hcu10 : s10.cur = s8.cur := by rw [← hs10, ← hs9]
  have horig10 : OrigAigInv s10 origW' orig := by
    rcases horig9 with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, by rw [hpi10]; exact h2, by rw [hol10]; exact h3, by rw [hol10]; exact h4,
      by rw [hol10]; exact h5, fun i hi1 hi2 => by rw [hol10] at hi2; exact h6 i hi1 hi2⟩
  have hnew10 : NewAigInv s10 b8.newW { A := s8.n_pi.toNat, nodes := #[] } := by
    rcases hnew8 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, by rw [hpi10, hpi9], by rw [hnl10]; exact h3,
      by rw [hnl10, hnc10]; exact h4, by rw [hnc10]; exact h5, by rw [hnc10]; exact h6,
      fun i hi1 hi2 => by rw [hnl10] at hi2; exact h7 i hi1 hi2⟩
  have hht10 : HtInv s10 b8.newW b8.ht := by
    rcases hht8 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨by rw [hhc10]; exact h1, by rw [hhc10]; exact h2, by rw [hhc10]; exact h3,
      by rw [hhc10]; exact h4, by rw [hhc10, hnc10]; exact h5,
      fun sl hsl => by rw [hhc10] at hsl; rw [hpi10, hpi9, hnl10]; exact h6 sl hsl,
      fun i j hi hj => by rw [hhc10] at hi hj; exact h7 i j hi hj,
      fun nid hn1 hn2 => by
        rw [hpi10, hpi9] at hn1; rw [hnl10] at hn2; rw [hhc10]; exact h8 nid hn1 hn2,
      fun sl idx hsl => by rw [hhc10] at hsl; rw [hhc10]; exact h9 sl idx hsl⟩
  have hsub10 : SubstInv s10 b8.sub := by
    rcases hsub8 with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by rw [hol10, hol9]; exact h1, by rw [hpi10, hpi9, hcu10]; exact h2,
      by rw [hcu10, hol10, hol9]; exact h3, h4,
      fun i hi1 hi2 => by rw [hpi10, hpi9] at hi2; exact h5 i hi1 hi2,
      fun i hi => by
        rw [hcu10] at hi; obtain ⟨v, hv, hlt⟩ := h6 i hi
        exact ⟨v, hv, by rw [hnl10]; exact hlt⟩⟩
  have hn2l10 : LocalClearInv s10.new_cap.toNat b8.n2l := by
    rw [hnc10]
    exact hn2l8
  have hmod10 : CecModelInv s10 { b8 with origW := origW', outW := outW' } orig
      { A := s8.n_pi.toNat, nodes := #[] } outs :=
    ⟨hlay10, horig10, hnew10, hht10, hsub10, hout10, hn2l10⟩
  have hok10 : SubstOk orig { A := s8.n_pi.toNat, nodes := #[] }
      (b8.sub.map UInt32.ofBitVec).toArray s10.cur.toNat := by
    have hcur10 : s10.cur.toNat = s10.n_pi.toNat + 1 := by
      rw [hcu10, hpi10, hpi9]; exact hcur8
    have hnew' : NewAigInv s10 b8.newW { A := s10.n_pi.toNat, nodes := #[] } := by
      rw [hpi10, hpi9]; exact hnew10
    have hsok := substOk_init horig10 hnew' hsub10 hcur10
    rw [hpi10, hpi9] at hsok
    exact hsok
  exact ⟨hmod10, hok10⟩

private theorem wp_parse_problem_gates_outs {Γ : Env}
    (hGates : ∀ xs m Q X, cecParseGatesSpec xs m Q X →
      Γ "cec_parse_gates" [i64] [.bool] xs m Q X)
    (hOuts : ∀ xs m Q X, cecParseOutsSpec xs m Q X →
      Γ "cec_parse_outs" [i64] [.bool] xs m Q X)
    {cxPtr : BitVec 64} {s s6 s7 s8 : CecCtxState} {b8 : CecBufs} {probBs : List UInt8}
    {R : Mem 64 → Prop} {m8 : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b : CecBufs) m',
      (ok = true →
        s' = { s with pos_ptr := s'.pos_ptr, orig_aig := s'.orig_aig,
                      new_aig := s'.new_aig, subst := s'.subst, ht := s'.ht,
                      out_pairs := s'.out_pairs, node_to_local := s'.node_to_local,
                      local_to_node := s'.local_to_node, cone_buf := s'.cone_buf,
                      lits_buf := s'.lits_buf, dimacs_buf := s'.dimacs_buf,
                      sub_work := s'.sub_work, n_pi := s'.n_pi, n_gates := s'.n_gates,
                      orig_len := s'.orig_len, n_out := s'.n_out,
                      cur := s'.cur, new_len := s'.new_len,
                      new_cap := s'.new_cap, ht_cap := s'.ht_cap,
                      dimacs_cap := s'.dimacs_cap,
                      out_ok := 0#32, cex_found := 0#32 } ∧
        ∃ (orig ng : Aig) (outs : List (UInt32 × UInt32)),
          CecModelInv s' b orig ng outs ∧
          SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s'.cur.toNat ∧
          parseCecProb probBs = some ⟨orig, outs⟩ ∧
          s'.orig_len.toNat ≤ s'.new_cap.toNat ∧
          (cecArenaMem s' b ⋆ bytesMem s.prob_ptr probBs ⋆ R) m') →
      (ok = false →
        s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
        s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
        s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
        ∃ rawWork : List UInt8,
          rawWork.length = s.work_end.toNat - s.work_base.toNat ∧
          (bytesMem s.work_base rawWork ⋆ bytesMem s.prob_ptr probBs ⋆ R) m') →
      Q (ok, ()) m')
    (hs6 :
      s6 = { s with
        pos_ptr := s.prob_ptr + 20#64
        n_pi := s6.n_pi
        n_gates := s6.n_gates
        orig_len := s6.orig_len
        n_out := s6.n_out
        new_cap := s6.new_cap })
    (hcx : cxPtr = s.work_base) (_hcx6 : cxPtr = s6.work_base)
    (hpend : s.prob_end.toNat = s.prob_ptr.toNat + probBs.length)
    (h20 : 20 ≤ probBs.length)
    (hmHdr : (rd32At probBs 0).toBitVec = 843269443#32 ∧ (rd32At probBs 4).toBitVec = 2#32)
    (hnPiEq : s6.n_pi = (rd32At probBs 8).toBitVec)
    (hnGatesEq : s6.n_gates = (rd32At probBs 12).toBitVec)
    (hnOutEq : s6.n_out = (rd32At probBs 16).toBitVec)
    (horigSum : s6.n_pi.toNat + 1 + s6.n_gates.toNat = s6.orig_len.toNat)
    (horigMax : s6.orig_len.toNat < cecMaxNodesNat)
    (hleCap : s6.orig_len.toNat ≤ s6.new_cap.toNat)
    (houtBd : 1 ≤ s6.n_out.toNat ∧ s6.n_out.toNat ≤ cecMaxOutNat)
    (hs7 :
      s7 = { s6 with orig_aig := s7.orig_aig, new_aig := s7.new_aig,
                     subst := s7.subst, ht := s7.ht, out_pairs := s7.out_pairs,
                     node_to_local := s7.node_to_local, local_to_node := s7.local_to_node,
                     cone_buf := s7.cone_buf, lits_buf := s7.lits_buf,
                     dimacs_buf := s7.dimacs_buf, sub_work := s7.sub_work,
                     ht_cap := s7.ht_cap, dimacs_cap := s7.dimacs_cap })
    (hc7 : s7.work_base = cxPtr)
    (hpi7 : s7.n_pi = s6.n_pi) (hol7 : s7.orig_len = s6.orig_len)
    (hs8 :
      s8 = { s7 with
        cur := BitVec.ofNat 32 (s7.n_pi.toNat + 1),
        new_len := BitVec.ofNat 32 (s7.n_pi.toNat + 1),
        out_ok := 0#32, cex_found := 0#32 })
    (hlay8 : CecLayoutInv s8 b8)
    (hNew8 : NewAigInv s8 b8.newW { A := s8.n_pi.toNat, nodes := #[] })
    (hHt8 : HtInv s8 b8.newW b8.ht)
    (hSub8 : SubstInv s8 b8.sub)
    (hn2l8 : LocalClearInv s8.new_cap.toNat b8.n2l)
    (hm8Arena : (cecArenaMem s8 b8 ⋆ bytesMem s.prob_ptr probBs ⋆ R) m8) :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [.bool]) "cec_parse_gates" (Arg.var cxPtr, ())
        fun (p_1 : Tup Val [.bool]) =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.call (as := [i64]) (bs := [.bool]) "cec_parse_outs" (Arg.var cxPtr, ())
              fun (p_2 : Tup Val [.bool]) =>
                Expr.ret (Arg.var p_2.fst, ()))
            (Expr.ret (Arg.imm (t := .bool) false, ()))) m8 := by
  have hprob8 : s8.prob_ptr = s.prob_ptr := by rw [hs8, hs7, hs6]
  have hpos8 : s8.pos_ptr = s.prob_ptr + 20#64 := by rw [hs8, hs7, hs6]
  have hpend8 : s8.prob_end = s.prob_end := by rw [hs8, hs7, hs6]
  have hstr8 : StreamReadable s8.prob_ptr s8.pos_ptr s8.prob_end probBs := by
    have hfit20 : s.prob_ptr.toNat + 20 ≤ s.prob_end.toNat := by omega
    have hlt20 : s.prob_ptr.toNat + 20 < 2 ^ 64 := by
      have := s.prob_end.isLt; omega
    have hp20 : (s.prob_ptr + 20#64).toNat = s.prob_ptr.toNat + 20 := by
      rw [BitVec.toNat_add, show (20#64 : BitVec 64).toNat = 20 from rfl,
        Nat.mod_eq_of_lt hlt20]
    rw [hprob8, hpos8, hpend8]
    exact ⟨by rw [hp20]; omega, by rw [hp20]; omega, hpend⟩
  have hwb8'' : s8.work_base = cxPtr := by rw [hs8, hc7]
  have hpi8 : s8.n_pi = s6.n_pi := by rw [hs8, hpi7]
  have hng8 : s8.n_gates = s6.n_gates := by rw [hs8, hs7]
  have hol8 : s8.orig_len = s6.orig_len := by rw [hs8, hol7]
  apply wp_call_of_spec
  apply hGates
  simp only [vals, Arg.val]
  have horigLen8 : b8.origW.length = s8.orig_len.toNat := by
    have hlay8' := hlay8
    rcases hlay8' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hO8, _⟩
    exact hO8
  refine ⟨s8, b8.origW, probBs,
    array64 s8.new_aig b8.newW ⋆ array (t := i32) s8.subst b8.sub ⋆
      bytesMem (s8.subst + BitVec.ofNat 64 (4 * s8.orig_len.toNat)) b8.subPad ⋆
      array (t := i32) s8.ht b8.ht ⋆ array64 s8.out_pairs b8.outW ⋆
      array (t := i32) s8.node_to_local b8.n2l ⋆
      array (t := i32) s8.local_to_node b8.l2n ⋆
      array (t := i32) s8.cone_buf b8.cone ⋆
      array (t := i32) s8.lits_buf b8.lits ⋆ bytesMem s8.dimacs_buf b8.dimBs ⋆
      cecSubWorkMem s8.sub_work (s8.work_end.toNat - s8.sub_work.toNat)
        (s8.kitten_ok != 0#32) s8.kissat_hdr s8.kitten_max_v.toNat ⋆ R,
    hstr8, horigLen8, by rw [hpi8, hng8, hol8]; exact horigSum,
    by rw [hol8]; exact horigMax, ?_, ?_⟩
  · rw [cecArenaMem_eq_parseGates] at hm8Arena
    rw [← hwb8'', hprob8]
    framecalc using hm8Arena
  · intro okG s9 origW9 m9 horigLen9 hs9 hm9 hOkG
    let b9 : CecBufs := { b8 with origW := origW9 }
    have hlay9 : CecLayoutInv s9 b9 := by
      have hlay8' := hlay8
      rcases hlay8' with ⟨_, _, _, _, hspL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, hNewL', hSubL', hHtL', hOutL', hN2lL', hL2nL', hConeL', hLitsL', hDimL'⟩
      exact cecLayoutInv_of_eq hlay8 (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9])
        (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9])
        (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9])
        (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9]) (by rw [← hs9])
        (by rw [← hs9]; exact horigLen9) (by rw [← hs9]; exact hNewL')
        (by rw [← hs9]; exact hSubL') (by rw [← hs9]; exact hspL)
        (by rw [← hs9]; exact hHtL') (by rw [← hs9]; exact hOutL')
        (by rw [← hs9]; exact hN2lL') (by rw [← hs9]; exact hL2nL')
        (by rw [← hs9]; exact hConeL') hLitsL' (by rw [← hs9]; exact hDimL')
    have hm9Arena : (cecArenaMem s9 b9 ⋆ bytesMem s.prob_ptr probBs ⋆ R) m9 := by
      rw [cecArenaMem_eq_parseGates]
      rw [show s9.work_base = cxPtr by rw [← hs9, hwb8''],
        show s9.orig_aig = s8.orig_aig by rw [← hs9],
        show s9.new_aig = s8.new_aig by rw [← hs9],
        show s9.subst = s8.subst by rw [← hs9],
        show s9.orig_len = s8.orig_len by rw [← hs9],
        show s9.ht = s8.ht by rw [← hs9],
        show s9.out_pairs = s8.out_pairs by rw [← hs9],
        show s9.node_to_local = s8.node_to_local by rw [← hs9],
        show s9.local_to_node = s8.local_to_node by rw [← hs9],
        show s9.cone_buf = s8.cone_buf by rw [← hs9],
        show s9.lits_buf = s8.lits_buf by rw [← hs9],
        show s9.dimacs_buf = s8.dimacs_buf by rw [← hs9],
        show s9.sub_work = s8.sub_work by rw [← hs9],
        show s9.work_end = s8.work_end by rw [← hs9],
        show s9.kitten_ok = s8.kitten_ok by rw [← hs9],
        show s9.kitten_max_v = s8.kitten_max_v by rw [← hs9],
        show s9.kissat_hdr = s8.kissat_hdr by rw [← hs9]]
      rw [hprob8] at hm9
      framecalc using hm9
    by_cases hokG' : okG
    · subst hokG'
      obtain ⟨hstr9, orig, hOrig9, hpGates, hpos9⟩ := hOkG rfl
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec
          apply hOuts
          simp only [vals, Arg.val]
          have hwb9 : s9.work_base = cxPtr := by rw [← hs9, hwb8'']
          have hprob9 : s9.prob_ptr = s.prob_ptr := by rw [← hs9, hprob8]
          have hno9 : s9.n_out = s6.n_out := by rw [← hs9, hs8, hs7]
          have houtLen9 : b9.outW.length = s9.n_out.toNat := by
            have h9' := hlay9
            rcases h9' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, hOut9, _⟩
            exact hOut9
          refine ⟨s9, b9.outW, probBs,
            array64 s9.orig_aig b9.origW ⋆ array64 s9.new_aig b9.newW ⋆
              array (t := i32) s9.subst b9.sub ⋆
              bytesMem (s9.subst + BitVec.ofNat 64 (4 * s9.orig_len.toNat)) b9.subPad ⋆
              array (t := i32) s9.ht b9.ht ⋆
              array (t := i32) s9.node_to_local b9.n2l ⋆
              array (t := i32) s9.local_to_node b9.l2n ⋆
              array (t := i32) s9.cone_buf b9.cone ⋆
              array (t := i32) s9.lits_buf b9.lits ⋆ bytesMem s9.dimacs_buf b9.dimBs ⋆
              cecSubWorkMem s9.sub_work (s9.work_end.toNat - s9.sub_work.toNat)
                (s9.kitten_ok != 0#32) s9.kissat_hdr s9.kitten_max_v.toNat ⋆ R,
            hstr9, houtLen9, by rw [hno9]; exact houtBd.1, by rw [hno9]; exact houtBd.2,
            ?_, ?_⟩
          · rw [cecArenaMem_eq_parseOuts] at hm9Arena
            rw [← hwb9, hprob9]
            framecalc using hm9Arena
          · intro okO s10 outW10 m10 houtLen10 hs10 hm10 hOkO
            let b10 : CecBufs := { b9 with outW := outW10 }
            have hlay10 : CecLayoutInv s10 b10 := by
              have h9' := hlay9
              rcases h9' with ⟨_, _, _, _, hspL, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, hOrig9L, hNew9L, hSub9L, hHt9L, _, hN2l9L, hL2n9L, hCone9L, hLits9L,
                hDim9L⟩
              exact cecLayoutInv_of_eq hlay9 (by rw [← hs10]) (by rw [← hs10])
                (by rw [← hs10]) (by rw [← hs10]) (by rw [← hs10]) (by rw [← hs10])
                (by rw [← hs10]) (by rw [← hs10]) (by rw [← hs10]) (by rw [← hs10])
                (by rw [← hs10]) (by rw [← hs10]) (by rw [← hs10]) (by rw [← hs10])
                (by rw [← hs10]) (by rw [← hs10]) (by rw [← hs10]) (by rw [← hs10])
                (by rw [← hs10]; exact hOrig9L) (by rw [← hs10]; exact hNew9L)
                (by rw [← hs10]; exact hSub9L) (by rw [← hs10]; exact hspL)
                (by rw [← hs10]; exact hHt9L) (by rw [← hs10]; exact houtLen10)
                (by rw [← hs10]; exact hN2l9L) (by rw [← hs10]; exact hL2n9L)
                (by rw [← hs10]; exact hCone9L) hLits9L (by rw [← hs10]; exact hDim9L)
            have hm10Arena :
                (cecArenaMem s10 b10 ⋆ bytesMem s.prob_ptr probBs ⋆ R) m10 := by
              rw [hprob9] at hm10
              rw [cecArenaMem_eq_parseOuts]
              rw [show s10.work_base = cxPtr by rw [← hs10, hwb9],
                show s10.out_pairs = s9.out_pairs by rw [← hs10],
                show s10.orig_aig = s9.orig_aig by rw [← hs10],
                show s10.new_aig = s9.new_aig by rw [← hs10],
                show s10.subst = s9.subst by rw [← hs10],
                show s10.orig_len = s9.orig_len by rw [← hs10],
                show s10.ht = s9.ht by rw [← hs10],
                show s10.node_to_local = s9.node_to_local by rw [← hs10],
                show s10.local_to_node = s9.local_to_node by rw [← hs10],
                show s10.cone_buf = s9.cone_buf by rw [← hs10],
                show s10.lits_buf = s9.lits_buf by rw [← hs10],
                show s10.dimacs_buf = s9.dimacs_buf by rw [← hs10],
                show s10.sub_work = s9.sub_work by rw [← hs10],
                show s10.work_end = s9.work_end by rw [← hs10],
                show s10.kitten_ok = s9.kitten_ok by rw [← hs10],
                show s10.kitten_max_v = s9.kitten_max_v by rw [← hs10],
                show s10.kissat_hdr = s9.kissat_hdr by rw [← hs10]]
              framecalc using hm10
            sym =>
              fsteps
              ftactic =>
                by_cases hokO' : okO
                · subst hokO'
                  obtain ⟨outs, hOut10, hpOuts, hposEnd⟩ := hOkO rfl
                  have hcur8 : s8.cur.toNat = s8.n_pi.toNat + 1 := by
                    rw [hs8, hpi7]
                    have : s6.n_pi.toNat + 1 < 2 ^ 32 := by omega
                    simp [this]
                  obtain ⟨hmod10, hsok10⟩ :=
                    cecModelInv_after_gates_outs hlay10 hOrig9
                      hNew8 hHt8 hSub8 hOut10 hn2l8 hs9 hs10 hcur8
                  have hs10Eq : s10 = { s with
                      pos_ptr := s10.pos_ptr, orig_aig := s10.orig_aig,
                      new_aig := s10.new_aig, subst := s10.subst, ht := s10.ht,
                      out_pairs := s10.out_pairs, node_to_local := s10.node_to_local,
                      local_to_node := s10.local_to_node, cone_buf := s10.cone_buf,
                      lits_buf := s10.lits_buf, dimacs_buf := s10.dimacs_buf,
                      sub_work := s10.sub_work, n_pi := s10.n_pi, n_gates := s10.n_gates,
                      orig_len := s10.orig_len, n_out := s10.n_out,
                      cur := s10.cur, new_len := s10.new_len,
                      new_cap := s10.new_cap, ht_cap := s10.ht_cap,
                      dimacs_cap := s10.dimacs_cap,
                      out_ok := 0#32, cex_found := 0#32 } := by
                    rw [← hs10, ← hs9, hs8, hs7, hs6]
                  have hprob10 : parseCecProb probBs =
                      some ⟨orig, outs⟩ := by
                    have h20' : 20 ≤ probBs.length := h20
                    have horigA : (rd32At probBs 8).toBitVec.toNat = orig.A := by
                      rw [← hnPiEq, ← hpi8, show s8.n_pi = s9.n_pi by rw [← hs9]]
                      exact hOrig9.2.1
                    have hol' : orig.A + 1 + (rd32At probBs 12).toBitVec.toNat <
                        cecMaxNodesNat := by
                      rw [← horigA, ← hnPiEq, ← hnGatesEq]; omega
                    have hposOff8 : s8.pos_ptr.toNat - s8.prob_ptr.toNat = 20 := by
                      rw [hprob8, hpos8]
                      have := hpend
                      have := s.prob_end.isLt
                      rw [BitVec.toNat_add, show (20#64 : BitVec 64).toNat = 20 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                      omega
                    have hposOff9 : s9.pos_ptr.toNat - s9.prob_ptr.toNat =
                        s9.pos_ptr.toNat - s8.prob_ptr.toNat := by
                      rw [hprob9, hprob8]
                    have hposOff10 : s10.pos_ptr.toNat - s9.prob_ptr.toNat =
                        probBs.length := by
                      rw [hposEnd, hprob9,
                        show s9.prob_end = s.prob_end by rw [← hs9, hpend8]]
                      omega
                    rw [hposOff8, hpi8, hng8, show s6.n_pi.toNat = orig.A by
                      rw [hnPiEq, horigA],
                      show s6.n_gates.toNat = (rd32At probBs 12).toBitVec.toNat by
                        rw [hnGatesEq]] at hpGates
                    rw [show s9.orig_len.toNat =
                        orig.A + 1 + (rd32At probBs 12).toBitVec.toNat by
                        rw [← hs9, hol8, ← horigSum, hnPiEq, hnGatesEq, horigA],
                      show s9.n_out.toNat = (rd32At probBs 16).toBitVec.toNat by
                        rw [hno9, hnOutEq],
                      hposOff9, hposOff10] at hpOuts
                    exact parseCecProb_of_parsed h20' hmHdr.1 hmHdr.2 horigA hol'
                      (by rw [← hnOutEq]; exact houtBd.1)
                      (by rw [← hnOutEq]; exact houtBd.2) hpGates hpOuts
                  have hleCap10 : s10.orig_len.toNat ≤ s10.new_cap.toNat := by
                    rw [← hs10, ← hs9, hs8, hs7]; exact hleCap
                  exact hQ true s10 b10 m10
                    (fun _ => ⟨hs10Eq, orig, { A := s8.n_pi.toNat, nodes := #[] }, outs,
                      hmod10, hsok10, hprob10, hleCap10, hm10Arena⟩)
                    (fun h => by cases h)
                · have hfalse : okO = false := Bool.eq_false_iff.mpr hokO'
                  subst hfalse
                  obtain ⟨rawW, hrl, hrm⟩ :=
                    cecArenaMem_collapse_toNat_frame (R := bytesMem s.prob_ptr probBs ⋆ R)
                      hlay10 (by rw [← sep_assoc]; exact hm10Arena)
                  have h10base : s10.work_base = s.work_base := by
                    rw [← hs10, ← hs9, hwb8'', hcx]
                  have h10end : s10.work_end = s.work_end := by
                    rw [← hs10, ← hs9, hs8, hs7, hs6]
                  have h10pp : s10.prob_ptr = s.prob_ptr := by rw [← hs10, hprob9]
                  have h10pe : s10.prob_end = s.prob_end := by
                    rw [← hs10, ← hs9, hpend8]
                  have h10hp : s10.hints_ptr = s.hints_ptr := by
                    rw [← hs10, ← hs9, hs8, hs7, hs6]
                  have h10he : s10.hints_end = s.hints_end := by
                    rw [← hs10, ← hs9, hs8, hs7, hs6]
                  rw [h10base, h10end] at hrl
                  rw [h10base, ← sep_assoc] at hrm
                  exact hQ false s10 b10 m10 (fun h => by cases h)
                    (fun _ => ⟨h10base, h10end, h10pp, h10pe, h10hp, h10he, rawW, hrl, hrm⟩)
    · have hfalse : okG = false := Bool.eq_false_iff.mpr hokG'
      subst hfalse
      sym =>
        fsteps
        ftactic =>
          obtain ⟨rawW, hrl, hrm⟩ :=
            cecArenaMem_collapse_toNat_frame (R := bytesMem s.prob_ptr probBs ⋆ R)
              hlay9 (by rw [← sep_assoc]; exact hm9Arena)
          have h9base : s9.work_base = s.work_base := by rw [← hs9, hwb8'', hcx]
          have h9end : s9.work_end = s.work_end := by rw [← hs9, hs8, hs7, hs6]
          have h9pp : s9.prob_ptr = s.prob_ptr := by rw [← hs9, hprob8]
          have h9pe : s9.prob_end = s.prob_end := by rw [← hs9, hpend8]
          have h9hp : s9.hints_ptr = s.hints_ptr := by rw [← hs9, hs8, hs7, hs6]
          have h9he : s9.hints_end = s.hints_end := by rw [← hs9, hs8, hs7, hs6]
          rw [h9base, h9end] at hrl
          rw [h9base, ← sep_assoc] at hrm
          exact hQ false s9 b9 m9 (fun h => by cases h)
            (fun _ => ⟨h9base, h9end, h9pp, h9pe, h9hp, h9he, rawW, hrl, hrm⟩)

public theorem wp_parse_problem_after_hdr {Γ : Env}
    (hLay : ∀ xs m Q X, cecComputeLayoutSpec xs m Q X →
      Γ "cec_compute_layout" [i64] [.bool] xs m Q X)
    (hTab : ∀ xs m Q X, cecInitTablesSpec xs m Q X →
      Γ "cec_init_tables" [i64] [] xs m Q X)
    (hGates : ∀ xs m Q X, cecParseGatesSpec xs m Q X →
      Γ "cec_parse_gates" [i64] [.bool] xs m Q X)
    (hOuts : ∀ xs m Q X, cecParseOutsSpec xs m Q X →
      Γ "cec_parse_outs" [i64] [.bool] xs m Q X)
    {cxPtr : BitVec 64} {s s6 : CecCtxState} {tailBs probBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b : CecBufs) m',
      (ok = true →
        s' = { s with pos_ptr := s'.pos_ptr, orig_aig := s'.orig_aig,
                      new_aig := s'.new_aig, subst := s'.subst, ht := s'.ht,
                      out_pairs := s'.out_pairs, node_to_local := s'.node_to_local,
                      local_to_node := s'.local_to_node, cone_buf := s'.cone_buf,
                      lits_buf := s'.lits_buf, dimacs_buf := s'.dimacs_buf,
                      sub_work := s'.sub_work, n_pi := s'.n_pi, n_gates := s'.n_gates,
                      orig_len := s'.orig_len, n_out := s'.n_out,
                      cur := s'.cur, new_len := s'.new_len,
                      new_cap := s'.new_cap, ht_cap := s'.ht_cap,
                      dimacs_cap := s'.dimacs_cap,
                      out_ok := 0#32, cex_found := 0#32 } ∧
        ∃ (orig ng : Aig) (outs : List (UInt32 × UInt32)),
          CecModelInv s' b orig ng outs ∧
          SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s'.cur.toNat ∧
          parseCecProb probBs = some ⟨orig, outs⟩ ∧
          s'.orig_len.toNat ≤ s'.new_cap.toNat ∧
          (cecArenaMem s' b ⋆ bytesMem s.prob_ptr probBs ⋆ R) m') →
      (ok = false →
        s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
        s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
        s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
        ∃ rawWork : List UInt8,
          rawWork.length = s.work_end.toNat - s.work_base.toNat ∧
          (bytesMem s.work_base rawWork ⋆ bytesMem s.prob_ptr probBs ⋆ R) m') →
      Q (ok, ()) m')
    (hs6 :
      s6 = { s with
        pos_ptr := s.prob_ptr + 20#64
        n_pi := s6.n_pi
        n_gates := s6.n_gates
        orig_len := s6.orig_len
        n_out := s6.n_out
        new_cap := s6.new_cap })
    (hcx : cxPtr = s.work_base) (hwb8 : s.work_base.toNat % 8 = 0)
    (htailLen : s.work_base.toNat + cecCtxBytesNat + tailBs.length = s.work_end.toNat)
    (hk0 : s.kitten_ok = 0#32)
    (hpend : s.prob_end.toNat = s.prob_ptr.toNat + probBs.length)
    (h20 : 20 ≤ probBs.length)
    (hmHdr : (rd32At probBs 0).toBitVec = 843269443#32 ∧ (rd32At probBs 4).toBitVec = 2#32)
    (hnPiEq : s6.n_pi = (rd32At probBs 8).toBitVec)
    (hnGatesEq : s6.n_gates = (rd32At probBs 12).toBitVec)
    (hnOutEq : s6.n_out = (rd32At probBs 16).toBitVec)
    (horigSum : s6.n_pi.toNat + 1 + s6.n_gates.toNat = s6.orig_len.toNat)
    (horigMax : s6.orig_len.toNat < cecMaxNodesNat)
    (hncAlign : ((s6.orig_len.toNat + 4 * s6.n_out.toNat + 1) / 2) * 2 = s6.new_cap.toNat)
    (hncBd : s6.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (houtBd : 1 ≤ s6.n_out.toNat ∧ s6.n_out.toNat ≤ cecMaxOutNat)
    (hm : (cecCtxMem cxPtr s6 ⋆ bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem s.prob_ptr probBs ⋆ R) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [.bool]) "cec_compute_layout" (Arg.var cxPtr, ())
      fun (p : Tup Val [.bool]) =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64]) (bs := []) "cec_init_tables" (Arg.var cxPtr, ())
            fun (_ : Tup Val []) =>
              Expr.call (as := [i64]) (bs := [.bool]) "cec_parse_gates" (Arg.var cxPtr, ())
                fun (p_1 : Tup Val [.bool]) =>
                  Expr.jnz (Arg.var p_1.fst)
                    (Expr.call (as := [i64]) (bs := [.bool]) "cec_parse_outs" (Arg.var cxPtr, ())
                      fun (p_2 : Tup Val [.bool]) =>
                        Expr.ret (Arg.var p_2.fst, ()))
                    (Expr.ret (Arg.imm (t := .bool) false, ())))
          (Expr.ret (Arg.imm (t := .bool) false, ()))) m := by
  have hcap : cecCtxBytesNat + tailBs.length = s.work_end.toNat - s.work_base.toNat := by omega
  have hcx6 : cxPtr = s6.work_base := by rw [hcx, hs6]
  have hwb8_6 : s6.work_base.toNat % 8 = 0 := by rw [← hcx6, hcx]; exact hwb8
  have htail6 : s6.work_base.toNat + cecCtxBytesNat + tailBs.length = s6.work_end.toNat := by
    have hb : s6.work_base = s.work_base := by rw [← hcx6, hcx]
    have he : s6.work_end = s.work_end := by rw [hs6]
    rw [hb, he]; exact htailLen
  have hk6 : s6.kitten_ok = 0#32 := by rw [hs6]; exact hk0
  apply wp_call_of_spec
  apply hLay
  simp only [vals, Arg.val]
  refine ⟨s6, tailBs, bytesMem s.prob_ptr probBs ⋆ R, hcx6, hwb8_6, htail6, hk6,
    ⟨horigSum, horigMax⟩, hncAlign, hncBd, houtBd, by framecalc using hm, ?_⟩
  intro okLay s7 b7 m7 hLayOut
  by_cases hokL : okLay
  · subst hokL
    simp only [↓reduceIte] at hLayOut
    rcases hLayOut with ⟨hs7, hhtLo, hhtHi, hhtPow, hht2, hlay7, hm7⟩
    sym =>
      fsteps
      ftactic =>
        have hc7 : s7.work_base = cxPtr := by
          have : s7.work_base = s6.work_base := by rw [hs7]
          rw [this, ← hcx6]
        have hpi7 : s7.n_pi = s6.n_pi := by rw [hs7]
        have hol7 : s7.orig_len = s6.orig_len := by rw [hs7]
        have hnc7 : s7.new_cap = s6.new_cap := by rw [hs7]
        have hlay7' := hlay7
        rcases hlay7' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, hNewL, hSubL, hHtL, _, hN2lL, _, _, _, _⟩
        apply wp_call_of_spec
        apply hTab
        simp only [vals, Arg.val]
        refine ⟨s7, b7.newW, b7.sub, b7.ht, b7.n2l,
          array64 s7.orig_aig b7.origW ⋆
            bytesMem (s7.subst + BitVec.ofNat 64 (4 * s7.orig_len.toNat)) b7.subPad ⋆
            array64 s7.out_pairs b7.outW ⋆ array (t := i32) s7.local_to_node b7.l2n ⋆
            array (t := i32) s7.cone_buf b7.cone ⋆ array (t := i32) s7.lits_buf b7.lits ⋆
            bytesMem s7.dimacs_buf b7.dimBs ⋆
            cecSubWorkMem s7.sub_work (s7.work_end.toNat - s7.sub_work.toNat)
              (s7.kitten_ok != 0#32) s7.kissat_hdr s7.kitten_max_v.toNat ⋆
            bytesMem s.prob_ptr probBs ⋆ R,
          hc7.symm, by rw [hpi7, hol7]; omega, by rw [hol7, hnc7]; omega,
          by rw [hnc7]; exact hncBd, ⟨hNewL, hSubL⟩, ⟨hHtL, hN2lL⟩, ⟨hhtLo, hhtHi⟩, hht2, hhtPow,
          ?_, ?_⟩
        · rw [cecArenaMem_eq_initTables] at hm7
          framecalc using hm7
        · dsimp only
          intro s8 sub8 ht8 n2l8 m8 hNew8 hHt8 hSub8 hn2l8 hs8 hm8
          let b8 : CecBufs := { b7 with sub := sub8, ht := ht8, n2l := n2l8 }
          have hlay8 : CecLayoutInv s8 b8 := by
            have hw : s8.work_base = s7.work_base := by rw [hs8]
            have hwe : s8.work_end = s7.work_end := by rw [hs8]
            have hol : s8.orig_len = s7.orig_len := by rw [hs8]
            have hnc : s8.new_cap = s7.new_cap := by rw [hs8]
            have hhc : s8.ht_cap = s7.ht_cap := by rw [hs8]
            have hdc : s8.dimacs_cap = s7.dimacs_cap := by rw [hs8]
            have hno : s8.n_out = s7.n_out := by rw [hs8]
            have hoa : s8.orig_aig = s7.orig_aig := by rw [hs8]
            have hna : s8.new_aig = s7.new_aig := by rw [hs8]
            have hsu : s8.subst = s7.subst := by rw [hs8]
            have hh : s8.ht = s7.ht := by rw [hs8]
            have hou : s8.out_pairs = s7.out_pairs := by rw [hs8]
            have hn2 : s8.node_to_local = s7.node_to_local := by rw [hs8]
            have hl2 : s8.local_to_node = s7.local_to_node := by rw [hs8]
            have hcb : s8.cone_buf = s7.cone_buf := by rw [hs8]
            have hlb : s8.lits_buf = s7.lits_buf := by rw [hs8]
            have hdb : s8.dimacs_buf = s7.dimacs_buf := by rw [hs8]
            have hsw : s8.sub_work = s7.sub_work := by rw [hs8]
            have hlay7'' := hlay7
            rcases hlay7'' with ⟨_, _, _, _, hspL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              hOrigL, hNewL', _, _, hOutL, _, hL2nL, hConeL, hLitsL, hDimL⟩
            exact cecLayoutInv_of_eq hlay7 hw hwe hol hnc hhc hdc hno hoa hna hsu hh hou hn2 hl2 hcb
              hlb hdb hsw (by rw [hol]; exact hOrigL) (by rw [hnc]; exact hNewL')
              hSub8.1 (by rw [hol]; exact hspL)
              hHt8.1 (by rw [hno]; exact hOutL)
              (by rw [hnc]; exact hn2l8.1) (by rw [hnc]; exact hL2nL)
              (by rw [hnc]; exact hConeL) hLitsL (by rw [hdc]; exact hDimL)
          have hm8Arena : (cecArenaMem s8 b8 ⋆ bytesMem s.prob_ptr probBs ⋆ R) m8 := by
            have hk8 : s8.kitten_ok = s7.kitten_ok := by rw [hs8]
            have hkm8 : s8.kitten_max_v = s7.kitten_max_v := by rw [hs8]
            have hkh8 : s8.kissat_hdr = s7.kissat_hdr := by rw [hs8]
            have hwb8' : s8.work_base = cxPtr := by rw [hs8, hc7]
            rw [cecArenaMem_eq_initTables]
            rw [hwb8', show s8.new_aig = s7.new_aig by rw [hs8],
              show s8.subst = s7.subst by rw [hs8], show s8.ht = s7.ht by rw [hs8],
              show s8.node_to_local = s7.node_to_local by rw [hs8],
              show s8.orig_aig = s7.orig_aig by rw [hs8],
              show s8.orig_len = s7.orig_len by rw [hs8],
              show s8.out_pairs = s7.out_pairs by rw [hs8],
              show s8.local_to_node = s7.local_to_node by rw [hs8],
              show s8.cone_buf = s7.cone_buf by rw [hs8],
              show s8.lits_buf = s7.lits_buf by rw [hs8],
              show s8.dimacs_buf = s7.dimacs_buf by rw [hs8],
              show s8.sub_work = s7.sub_work by rw [hs8],
              show s8.work_end = s7.work_end by rw [hs8], hk8, hkm8, hkh8]
            framecalc using hm8
          exact wp_parse_problem_gates_outs hGates hOuts hQ hs6 hcx hcx6 hpend h20 hmHdr
            hnPiEq hnGatesEq hnOutEq horigSum horigMax (by omega) houtBd hs7 hc7 hpi7 hol7 hs8
            hlay8 (by rw [show s8.n_pi = s7.n_pi by rw [hs8]]; exact hNew8) hHt8 hSub8
            (by rw [show s8.new_cap = s7.new_cap by rw [hs8]]; exact hn2l8) hm8Arena
  · have hfalse : okLay = false := Bool.eq_false_iff.mpr hokL
    subst hfalse
    simp only [Bool.false_eq_true, ↓reduceIte] at hLayOut
    rcases hLayOut with ⟨hs7, hm7⟩
    sym =>
      fsteps
      ftactic =>
        have h7base : s7.work_base = s.work_base := by rw [hs7, hs6]
        have h7end : s7.work_end = s.work_end := by rw [hs7, hs6]
        have h7pp : s7.prob_ptr = s.prob_ptr := by rw [hs7, hs6]
        have h7pe : s7.prob_end = s.prob_end := by rw [hs7, hs6]
        have h7hp : s7.hints_ptr = s.hints_ptr := by rw [hs7, hs6]
        have h7he : s7.hints_end = s.hints_end := by rw [hs7, hs6]
        rw [hcx] at hm7
        obtain ⟨rawW, hrl, hrm⟩ := cecCtx_tail_collapse hcap hm7
        rw [← h7base] at hrm
        let bDummy : CecBufs := ⟨[], [], [], [], [], [], [], [], [], [], []⟩
        exact hQ false s7 bDummy m7 (fun h => by cases h)
          (fun _ => ⟨h7base, h7end, h7pp, h7pe, h7hp, h7he, rawW, hrl,
            by framecalc using hrm⟩)

public theorem wp_parse_hdr_store4 {Γ : Env}
    {cxPtr : BitVec 64} {s5 s5d : CecCtxState} {tailBs probBs : List UInt8}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (nPi nGates nOut : BitVec 32)
    (K : Expr Val Cont [.bool])
    (hs5d : s5d = { s5 with
      n_pi := nPi, n_gates := nGates, orig_len := nPi + 1#32 + nGates, n_out := nOut })
    (hm5 : (cecCtxMem cxPtr s5 ⋆
      bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem s5.prob_ptr probBs ⋆ R) m5)
    (hK : ∀ m',
      (cecCtxMem cxPtr s5d ⋆
        bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
        bytesMem s5.prob_ptr probBs ⋆ R) m' →
      wp Γ Q X K m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var cxPtr, Arg.imm 184#64, ()) } fun p_10 =>
        Expr.store (t := i32) (Arg.var nPi) (Arg.var p_10.fst)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var cxPtr, Arg.imm 188#64, ()) } fun p_11 =>
            Expr.store (t := i32) (Arg.var nGates) (Arg.var p_11.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var nPi, Arg.imm 1#32, ()) } fun p_12 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_12.fst, Arg.var nGates, ()) } fun p_13 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var cxPtr, Arg.imm 192#64, ()) } fun p_14 =>
                    Expr.store (t := i32) (Arg.var p_13.fst) (Arg.var p_14.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var cxPtr, Arg.imm 196#64, ()) } fun p_15 =>
                        Expr.store (t := i32) (Arg.var nOut) (Arg.var p_15.fst) K)))) m5 := by
  let s5a : CecCtxState := { s5 with n_pi := nPi }
  let s5b : CecCtxState := { s5a with n_gates := nGates }
  let s5c : CecCtxState := { s5b with orig_len := nPi + 1#32 + nGates }
  rw [cecCtxMem_eq_At] at hm5
  sym =>
    fsteps
    ftactic =>
      apply hK
      rw [cecCtxMem_eq_At]
      rw [show s5d = { s5c with n_out := nOut } from by
        rw [hs5d]]
      rw [← toCecCtx_set_n_out s5c nOut, ← toCecCtx_set_orig_len s5b (nPi + 1#32 + nGates),
        ← toCecCtx_set_n_gates s5a nGates, ← toCecCtx_set_n_pi s5 nPi]
      framecalc

/-- Arithmetic helper deriving `nPi + 1 + nGates < cecMaxNodesNat` from the subtraction guard. -/
public theorem hdr_orig_max_of_not_ge (nPi nGates : BitVec 32)
    (hnPiLt : nPi.toNat < cecMaxNodesNat - 1)
    (hnc : ¬ (2 ^ 32 - nPi.toNat + (2 ^ 32 - 1 % 2 ^ 32 + 67108864)) % 2 ^ 32 ≤ nGates.toNat) :
    nPi.toNat + 1 + nGates.toNat < cecMaxNodesNat := by
  unfold cecMaxNodesNat at hnPiLt ⊢
  have hpi : nPi.toNat < 67108863 := hnPiLt
  have heq : (2 ^ 32 - nPi.toNat + (2 ^ 32 - 1 % 2 ^ 32 + 67108864)) % 2 ^ 32 =
      67108863 - nPi.toNat := by
    have hsum : 2 ^ 32 - nPi.toNat + (2 ^ 32 - 1 % 2 ^ 32 + 67108864) =
        2 ^ 32 * 2 + (67108863 - nPi.toNat) := by omega
    rw [hsum, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [heq] at hnc
  omega

end LeanQbe.T.Examples.Cec.Proofs.Driver

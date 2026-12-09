/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_chunk
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_cut_word
public import LeanQbe.T.Examples.Cec.Src.ConeSim
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# WP Soundness Proof for `cec_sim_chunk` (`Cec.Proofs.ConeSim.cec_sim_chunk`)

Proves `cec_sim_chunk_wp` against `cecSimChunkSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSim

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Src.ConeSim
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem evalSimNode_input {ng : Aig} {n2l l2n : List (BitVec 32)}
    {nCut assign u : Nat} (hu : u < nCut) :
    evalSimNode ng n2l l2n nCut assign (1 + u) =
      (((assign >>> u) % 2) == 1) := by
  rw [Nat.add_comm 1 u, evalSimNode.eq_2]
  simp only [hu, ↓reduceIte, Nat.testBit]
  rw [Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (assign >>> u) with h | h <;> simp [h]

private theorem evalSimNode_gate_step {ng : Aig} {n2l l2n : List (BitVec 32)}
    {nCut nCone assign i : Nat} {nd : BitVec 32} {gate : UInt32 × UInt32} {v0 v1 : BitVec 32}
    (_hi : i < nCone)
    (hl2n : l2n[1 + nCut + i]? = some nd)
    (hgate : ng.nodes[nd.toNat - (ng.A + 1)]? = some gate)
    (hv0 : n2l[(gate.1 >>> 1).toNat]? = some v0) (hv0_lt : v0.toNat < 1 + nCut + i)
    (hv1 : n2l[(gate.2 >>> 1).toNat]? = some v1) (hv1_lt : v1.toNat < 1 + nCut + i) :
    evalSimNode ng n2l l2n nCut assign (1 + nCut + i) =
      (xor (evalSimNode ng n2l l2n nCut assign v0.toNat) ((gate.1 &&& 1) != 0) &&
       xor (evalSimNode ng n2l l2n nCut assign v1.toNat) ((gate.2 &&& 1) != 0)) := by
  have h1 : 1 + nCut + i = (nCut + i) + 1 := by omega
  have hnlt : ¬ nCut + i < nCut := by omega
  rw [h1, evalSimNode.eq_2]
  simp only [hnlt, ↓reduceIte]
  have hnd : (l2n[(nCut + i) + 1]?.getD 0#32).toNat = nd.toNat := by
    rw [show (nCut + i) + 1 = 1 + nCut + i by omega, hl2n, Option.getD_some]
  have hgd : ng.nodes.getD (nd.toNat - (ng.A + 1)) (0, 0) = gate := by
    rw [Array.getD_eq_getD_getElem?, hgate, Option.getD_some]
  have hv0d : (n2l[(gate.1 >>> 1).toNat]?.getD 0#32).toNat = v0.toNat := by
    rw [hv0, Option.getD_some]
  have hv1d : (n2l[(gate.2 >>> 1).toNat]?.getD 0#32).toNat = v1.toNat := by
    rw [hv1, Option.getD_some]
  rw [hnd, hgd, hv0d, hv1d]
  have h0' : v0.toNat < nCut + i + 1 := by omega
  have h1' : v1.toNat < nCut + i + 1 := by omega
  simp only [h0', h1', ↓reduceDIte]

private theorem bv32_add1_lt_ck {x n : BitVec 32} (h : x.toNat < n.toNat) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem bv32_add_1_nCut_i {nCut i nCone newLen : BitVec 32}
    (hi : i.toNat < nCone.toNat) (hbd : 1 + nCut.toNat + nCone.toNat ≤ newLen.toNat) :
    (1 + nCut + i).toNat = 1 + nCut.toNat + i.toNat := by
  have hlt := newLen.isLt
  have h1 : (1 + nCut).toNat = 1 + nCut.toNat := by
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_add_1_j {j nCut nCone newLen : BitVec 32}
    (hj : j.toNat < nCut.toNat) (hbd : 1 + nCut.toNat + nCone.toNat ≤ newLen.toNat) :
    (1 + j).toNat = 1 + j.toNat := by
  have hlt := newLen.isLt
  have _ := hbd
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem ck_sub_succ_lt {i n : Nat} (h : i < n) : n - (i + 1) < n - i := by omega
private theorem ck_lt_prev {v a i : Nat} (h1 : v < a + (i + 1)) (h2 : v ≠ a + i) : v < a + i := by
  omega
private theorem ck_lt_prev_u {u j : Nat} (h1 : u < j + 1) (h2 : u ≠ j) : u < j := by omega
private theorem ck_zero_ne_add1 (j : Nat) : 0 ≠ 1 + j := by omega
private theorem ck_add1_ne_add1 {u j : Nat} (h : u ≠ j) : 1 + u ≠ 1 + j := by omega
private theorem ck_pos_add3 (a b : Nat) : 0 < 1 + a + b := by omega
private theorem ck_add1_lt_add3 {j a b : Nat} (hj : j < a) : 1 + j < 1 + a + b := by omega
private theorem ck_add3_lt_add3 {a i b : Nat} (hi : i < b) : 1 + a + i < 1 + a + b := by omega
private theorem ck_lt_of_lt_add3 {v a i b : Nat} (hv : v < 1 + a + i) (hi : i < b) :
    v < 1 + a + b := by omega
private theorem ck_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega
private theorem ck_lt_zero_false {u : Nat} (h : u < BitVec.toNat (0 : BitVec 32)) : False := by
  rw [show (0 : BitVec 32).toNat = 0 from rfl] at h; exact Nat.not_lt_zero u h
private theorem ck_add_zero_lt {v a : Nat} (h : v < a + BitVec.toNat (0 : BitVec 32)) : v < a := by
  rw [show (0 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at h; exact h
private theorem ck_succ_lt_of_lt {u n : Nat} (h : u + 1 < 1 + n) : u < n := by omega

private theorem ck_encodeGate64_lo (l0 l1 : UInt32) :
    BitVec.setWidth 32 (encodeGate64 l0 l1 &&& 4294967295#64) = l0.toBitVec := by
  have hmask : ∀ k < 32, (4294967295#64 : BitVec 64).getLsbD k = true :=
    fun k hk =>
      (by decide : ∀ j : Fin 32, (4294967295#64 : BitVec 64).getLsbD j.1 = true) ⟨k, hk⟩
  have h1 : BitVec.setWidth 32 (encodeGate64 l0 l1 &&& 4294967295#64) =
      (encodeGate64 l0 l1).truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [hk, hmask k hk]
  rw [h1]
  exact congrArg (UInt32.toBitVec ∘ Prod.fst) (decodeGate64_encodeGate64 l0 l1)

private theorem ck_encodeGate64_hi (l0 l1 : UInt32) :
    BitVec.setWidth 32 (encodeGate64 l0 l1 >>> (BitVec.signExtend 64 32#32).toNat) =
      l1.toBitVec := by
  rw [show (BitVec.signExtend 64 32#32).toNat = 32 from rfl]
  exact congrArg (UInt32.toBitVec ∘ Prod.snd) (decodeGate64_encodeGate64 l0 l1)

private theorem ck_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private def simChunkGateRest (cxPtr : BitVec 64) (s : CecCtxState) (nCut nCone : BitVec 32)
    (tailBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cecCtxMem cxPtr s ⋆
    bytesMem (s.dimacs_buf + BitVec.ofNat 64 (8 * (1 + nCut.toNat + nCone.toNat))) tailBs ⋆ R

private def simChunkCutRest (cxPtr : BitVec 64) (s : CecCtxState) (newW : List (BitVec 64))
    (n2l cone : List (BitVec 32)) (nCut nCone : BitVec 32)
    (tailBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
    array (t := i32) s.cone_buf cone ⋆
    bytesMem (s.dimacs_buf + BitVec.ofNat 64 (8 * (1 + nCut.toNat + nCone.toNat))) tailBs ⋆ R

private theorem wp_sim_mask64 {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (lit : BitVec 32) (m : Mem 64) (k : Tup Val [i64] → Expr Val Cont [.bool])
    (hk : wp Γ Q X
      (k (if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFFFFFFFFFF#64 else 0#64, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.and i32, (Arg.var lit, Arg.imm (t := i32) 1, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.cmp .ne i32 .bool rfl,
          (Arg.var p.1, Arg.imm (t := i32) 0, ())⟩ fun p =>
        Expr.jnz (Arg.var (t := .bool) p.1)
          (Expr.jump Js.1 (Arg.imm (t := i64) 18446744073709551615, ()))
          (Expr.jump Js.1 (Arg.imm (t := i64) 0, ()))) m := by
  sym =>
    fjoin (fun (mv, ()) (m' : Mem 64) =>
      mv = (if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFFFFFFFFFF#64 else 0#64) ∧ m' = m)
    · tactic =>
        rename_i mv m' hmv hmeq
        subst hmeq; subst hmv
        exact hk
    · fsteps
      · tactic =>
          refine ⟨?_, rfl⟩
          have hc : ¬(lit &&& 1#32) = 0#32 := ‹_›
          simp [hc]
      · tactic =>
          refine ⟨?_, rfl⟩
          have hc : (lit &&& 1#32) = 0#32 := ‹_›
          simp [hc]

c0_subexpr! simChunkGatesExpr from cec_sim_chunk_body at
  [ letSkip 1, loadSkip 1, letSkip 1, loadSkip 1
  , letSkip 1, loadSkip 1, letSkip 1, loadSkip 1
  , letSkip 3, storeSkip 1
  , group, body 0, letSkip 1, jnzF ]

private theorem wp_sim_chunk_gates {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (cxPtr : BitVec 64) (lhs rhs nCut nCone chunk : BitVec 32)
    (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
    (vals0 : List (BitVec 64)) (tailBs dimBs : List UInt8) (ng : Aig)
    (R : Mem 64 → Prop) (m0 : Mem 64)
    (_hcut : nCut.toNat ≤ cecSimMaxCutNat)
    (hnvBound : 1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat)
    (_hdimFit : dimBs.length ≤ 2 ^ 64)
    (_hlhsLt : (lhs >>> 1).toNat < s.new_len.toNat)
    (_hrhsLt : (rhs >>> 1).toNat < s.new_len.toNat)
    (haig : NewAigInv s newW ng)
    (hconeInv : SimCutConeInv s ng nCut.toNat nCone.toNat
      (1 + nCut.toNat + nCone.toNat) n2l l2n cone)
    (hvl : ∃ vl, n2l[(lhs >>> 1).toNat]? = some vl ∧ vl ≠ cecNone32)
    (hvr : ∃ vr, n2l[(rhs >>> 1).toNat]? = some vr ∧ vr ≠ cecNone32)
    (hvals0Len : vals0.length = 1 + nCut.toNat + nCone.toNat)
    (htailLen : tailBs.length = dimBs.length - 8 * (1 + nCut.toNat + nCone.toNat))
    (hdimNeed : 8 * (1 + nCut.toNat + nCone.toNat) ≤ dimBs.length)
    (hbase : ∀ v, v < 1 + nCut.toNat → ∀ b, b < 64 →
      (vals0[v]?.getD 0#64).getLsbD b =
        evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) v)
    (hm0 : (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
      array (t := i32) s.cone_buf cone ⋆ array64 s.dimacs_buf vals0 ⋆
      bytesMem (s.dimacs_buf + BitVec.ofNat 64 (8 * (1 + nCut.toNat + nCone.toNat))) tailBs ⋆
      R) m0)
    (hQ : ∀ (ok : Bool) (dimBs' : List UInt8) m',
      dimBs'.length = dimBs.length →
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.cone_buf cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) m' →
      (ok = true → ∀ b, b < 64 →
        evalSimLit ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (UInt32.ofBitVec lhs) =
          evalSimLit ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (UInt32.ofBitVec rhs)) →
      Q (ok, ()) m') :
    wp Γ Q X
      (simChunkGatesExpr lhs rhs nCut nCone
        s.dimacs_buf s.new_aig s.node_to_local s.cone_buf) m0 := by
  dsimp only [simChunkGatesExpr]
  have hpm := hconeInv.2.1
  have hcbv := hconeInv.2.2.2.2.1
  have hsim := hconeInv.2.2.2.2.2
  have hcapLt := s.new_cap.isLt
  sym =>
    fsteps_nogrp
    fwhile (proj := fun st : Tup Val [i32] => st)
      (μ := fun st => nCone.toNat - st.1.toNat)
      (inv := fun st => st.1.toNat ≤ nCone.toNat)
      (mem := fun st ml => ∃ valsL : List (BitVec 64),
        valsL.length = 1 + nCut.toNat + nCone.toNat ∧
        (∀ v, v < 1 + nCut.toNat + st.1.toNat → ∀ b, b < 64 →
          (valsL[v]?.getD 0#64).getLsbD b =
            evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) v) ∧
        (array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
          array (t := i32) s.cone_buf cone ⋆ array64 s.dimacs_buf valsL ⋆
          simChunkGateRest cxPtr s nCut nCone tailBs R) ml)
      (R := emp)
    · fsteps
      · tactic => exact Nat.zero_le _
      · tactic =>
          rw [Std.ExtHashMap.sep_emp]
          refine ⟨vals0, hvals0Len, fun v hv => hbase v (ck_add_zero_lt hv), ?_⟩
          unfold simChunkGateRest; exact ck_sep_of_eq hm0 (by ac_rfl)
    · tactic =>
        rename_i st ml hiLe hmem ih
        rcases st with ⟨i, ⟨⟩⟩
        rw [Std.ExtHashMap.sep_emp] at hmem
        rcases hmem with ⟨valsL, hvalsLen, hvalsOk, hml⟩
        dsimp only at hiLe hvalsOk ⊢
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < nCone.toNat := ‹i.toNat < nCone.toNat›
              obtain ⟨nd, gate, v0, v1, hconeI, hndA, hndLen, hlk, hngGate, hv0, hv0Lt, hv1,
                hv1Lt⟩ := hsim.gates_ok i.toNat hiLt
              have hndConeLen : i.toNat < cone.length :=
                (List.getElem?_eq_some_iff.mp hconeI).1
              have hndNewLen : nd.toNat < s.new_len.toNat := haig.2.2.1.symm ▸ hndLen
              obtain ⟨g, hg, hnewW, _⟩ := haig.2.2.2.2.2.2 nd.toNat hndA hndNewLen
              rw [hngGate] at hg
              have hgEq : g = gate := Option.some.inj hg.symm
              rw [hgEq] at hnewW
              have hconeAt : cone[i.toNat]'hndConeLen = nd :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hndConeLen, hconeI])
              have hndNewW : nd.toNat < newW.length := (List.getElem?_eq_some_iff.mp hnewW).1
              have hconeNewW : (cone[i.toNat]'hndConeLen).toNat < newW.length := by
                simpa only [hconeAt] using hndNewW
              dsimp only
              sym =>
                fsteps_nogrp
                tactic =>
                  apply wp_sim_mask64
                  dsimp only
                  apply wp_sim_mask64
                  dsimp only
                  have hnewAt : newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW =
                      encodeGate64 gate.1 gate.2 := by
                    simp only [hconeAt]
                    exact Option.some.inj (by rw [← List.getElem?_eq_getElem hndNewW, hnewW])
                  have hl0Val : BitVec.setWidth 32
                      (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW &&& 4294967295#64) =
                      gate.1.toBitVec := by
                    rw [hnewAt]; exact ck_encodeGate64_lo gate.1 gate.2
                  have hl1Val : BitVec.setWidth 32
                      (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW >>>
                        (BitVec.signExtend 64 32#32).toNat) = gate.2.toBitVec := by
                    rw [hnewAt]; exact ck_encodeGate64_hi gate.1 gate.2
                  have hl0Div : (gate.1 >>> 1).toNat < n2l.length :=
                    (List.getElem?_eq_some_iff.mp hv0).1
                  have hl1Div : (gate.2 >>> 1).toNat < n2l.length :=
                    (List.getElem?_eq_some_iff.mp hv1).1
                  have hl0N2l :
                      ((BitVec.setWidth 32
                        (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW &&&
                          4294967295#64)) >>> 1).toNat < n2l.length := by
                    rw [hl0Val]; exact hl0Div
                  have hl1N2l :
                      ((BitVec.setWidth 32
                        (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW >>>
                          (BitVec.signExtend 64 32#32).toNat)) >>> 1).toNat < n2l.length := by
                    rw [hl1Val]; exact hl1Div
                  have hv0Val : (n2l[((BitVec.setWidth 32
                      (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW &&& 4294967295#64)) >>>
                      1).toNat]'hl0N2l).toNat < valsL.length := by
                    simp only [hl0Val]
                    have h : n2l[(gate.1 >>> 1).toNat]'hl0Div = v0 :=
                      Option.some.inj (by rw [← List.getElem?_eq_getElem hl0Div, hv0])
                    change n2l[(gate.1 >>> 1).toNat].toNat < valsL.length
                    rw [h, hvalsLen]; exact ck_lt_of_lt_add3 hv0Lt hiLt
                  have hv1Val : (n2l[((BitVec.setWidth 32
                      (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW >>>
                        (BitVec.signExtend 64 32#32).toNat)) >>> 1).toNat]'hl1N2l).toNat <
                      valsL.length := by
                    simp only [hl1Val]
                    have h : n2l[(gate.2 >>> 1).toNat]'hl1Div = v1 :=
                      Option.some.inj (by rw [← List.getElem?_eq_getElem hl1Div, hv1])
                    change n2l[(gate.2 >>> 1).toNat].toNat < valsL.length
                    rw [h, hvalsLen]; exact ck_lt_of_lt_add3 hv1Lt hiLt
                  have hdstIdx : (1 + nCut + i).toNat = 1 + nCut.toNat + i.toNat :=
                    bv32_add_1_nCut_i hiLt hnvBound
                  have hdstLtNat : 1 + nCut.toNat + i.toNat < valsL.length :=
                    hvalsLen.symm ▸ ck_add3_lt_add3 hiLt
                  have hdstLt : (1 + nCut + i).toNat < valsL.length := hdstIdx.symm ▸ hdstLtNat
                  have hi1 : (i + 1).toNat = i.toNat + 1 := bv32_add1_lt_ck hiLt
                  sym =>
                    fsteps
                    · tactic => rw [hi1]; exact ck_sub_succ_lt hiLt
                    · tactic => rw [hi1]; exact Nat.succ_le_of_lt hiLt
                    · tactic =>
                        let l0Bv := BitVec.setWidth 32
                          (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW &&& 4294967295#64)
                        let l1Bv := BitVec.setWidth 32
                          (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW >>>
                            (BitVec.signExtend 64 32#32).toNat)
                        let wNew : BitVec 64 :=
                          (valsL[(n2l[(l0Bv >>> 1).toNat]'hl0N2l).toNat]'hv0Val ^^^
                            if (l0Bv &&& 1#32) ≠ 0#32 then 0xFFFFFFFFFFFFFFFF#64 else 0#64) &&&
                          (valsL[(n2l[(l1Bv >>> 1).toNat]'hl1N2l).toNat]'hv1Val ^^^
                            if (l1Bv &&& 1#32) ≠ 0#32 then 0xFFFFFFFFFFFFFFFF#64 else 0#64)
                        rw [Std.ExtHashMap.sep_emp]
                        refine ⟨valsL.set (1 + nCut.toNat + i.toNat) wNew,
                          by simp [hvalsLen], ?_, ?_⟩
                        · intro v hv b hb
                          by_cases hvi : v = 1 + nCut.toNat + i.toNat
                          · subst hvi
                            rw [List.getElem?_set_self hdstLtNat, Option.getD_some]
                            rw [evalSimNode_gate_step hiLt hlk hngGate hv0 hv0Lt hv1 hv1Lt]
                            have h0ValEq :
                                valsL[(n2l[(l0Bv >>> 1).toNat]'hl0N2l).toNat]'hv0Val =
                                  valsL[v0.toNat]?.getD 0#64 := by
                              have hi : (n2l[(l0Bv >>> 1).toNat]'hl0N2l).toNat = v0.toNat := by
                                have hidx : (l0Bv >>> 1).toNat = (gate.1 >>> 1).toNat := by
                                  have hbv : l0Bv = gate.1.toBitVec := hl0Val
                                  rw [hbv]; rfl
                                have h : n2l[(l0Bv >>> 1).toNat]'hl0N2l = v0 := by
                                  apply Option.some.inj
                                  rw [← List.getElem?_eq_getElem hl0N2l, hidx, hv0]
                                rw [h]
                              have hget : ∀ k (hk : k < valsL.length),
                                  valsL[k]'hk = valsL[k]?.getD 0#64 := fun k hk => by
                                rw [List.getElem?_eq_getElem hk, Option.getD_some]
                              rw [hget _ hv0Val, hi]
                            have h1ValEq :
                                valsL[(n2l[(l1Bv >>> 1).toNat]'hl1N2l).toNat]'hv1Val =
                                  valsL[v1.toNat]?.getD 0#64 := by
                              have hi : (n2l[(l1Bv >>> 1).toNat]'hl1N2l).toNat = v1.toNat := by
                                have hidx : (l1Bv >>> 1).toNat = (gate.2 >>> 1).toNat := by
                                  have hbv : l1Bv = gate.2.toBitVec := hl1Val
                                  rw [hbv]; rfl
                                have h : n2l[(l1Bv >>> 1).toNat]'hl1N2l = v1 := by
                                  apply Option.some.inj
                                  rw [← List.getElem?_eq_getElem hl1N2l, hidx, hv1]
                                rw [h]
                              have hget : ∀ k (hk : k < valsL.length),
                                  valsL[k]'hk = valsL[k]?.getD 0#64 := fun k hk => by
                                rw [List.getElem?_eq_getElem hk, Option.getD_some]
                              rw [hget _ hv1Val, hi]
                            dsimp only [wNew]
                            rw [h0ValEq, h1ValEq]
                            simp only [l0Bv, l1Bv, hl0Val, hl1Val]
                            rw [BitVec.getLsbD_and]
                            have h0m := bv64_word_xor_mask_getLsbD (valsL[v0.toNat]?.getD 0#64)
                              gate.1 hb
                            have h1m := bv64_word_xor_mask_getLsbD (valsL[v1.toNat]?.getD 0#64)
                              gate.2 hb
                            have h0v := hvalsOk v0.toNat hv0Lt b hb
                            have h1v := hvalsOk v1.toNat hv1Lt b hb
                            rw [h0m, h1m, h0v, h1v]
                          · rw [List.getElem?_set_ne (Ne.symm hvi)]
                            exact hvalsOk v (ck_lt_prev (hi1 ▸ hv) hvi) b hb
                        · rw [← hdstIdx]; framecalc
          · tactic =>
              have hiEq : i.toNat = nCone.toNat :=
                ck_eq_of_le_not_lt hiLe ‹¬ i.toNat < nCone.toNat›
              rw [hiEq] at hvalsOk
              rcases hvl with ⟨vl, hvlEq, hvlNe⟩
              rcases hvr with ⟨vr, hvrEq, hvrNe⟩
              have hlhsN2l : (lhs >>> 1).toNat < n2l.length :=
                (List.getElem?_eq_some_iff.mp hvlEq).1
              have hrhsN2l : (rhs >>> 1).toNat < n2l.length :=
                (List.getElem?_eq_some_iff.mp hvrEq).1
              have hvlLt : vl.toNat < 1 + nCut.toNat + nCone.toNat :=
                conePartialMap_lookup_v_lt hpm hcapLt (by rw [← hpm.1]; exact hlhsN2l)
                  hvlEq hvlNe
              have hvrLt : vr.toNat < 1 + nCut.toNat + nCone.toNat :=
                conePartialMap_lookup_v_lt hpm hcapLt (by rw [← hpm.1]; exact hrhsN2l)
                  hvrEq hvrNe
              have hlhsIdx : (n2l[(lhs >>> 1).toNat]'hlhsN2l).toNat < valsL.length := by
                have h : n2l[(lhs >>> 1).toNat]'hlhsN2l = vl :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hlhsN2l, hvlEq])
                rw [h, hvalsLen]; exact hvlLt
              have hrhsIdx : (n2l[(rhs >>> 1).toNat]'hrhsN2l).toNat < valsL.length := by
                have h : n2l[(rhs >>> 1).toNat]'hrhsN2l = vr :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hrhsN2l, hvrEq])
                rw [h, hvalsLen]; exact hvrLt
              apply wp_sim_mask64
              dsimp only
              apply wp_sim_mask64
              dsimp only
              sym =>
                fsteps
                tactic =>
                  have hm_arr : (array64 s.dimacs_buf valsL ⋆
                      bytesMem (s.dimacs_buf +
                        BitVec.ofNat 64 (8 * (1 + nCut.toNat + nCone.toNat)))
                        tailBs ⋆
                      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
                        array (t := i32) s.node_to_local n2l ⋆
                        array (t := i32) s.cone_buf cone ⋆ R)) ml := by
                    unfold simChunkGateRest at hml; exact ck_sep_of_eq hml (by ac_rfl)
                  obtain ⟨dimBs', hdimLen', hmJoined⟩ :=
                    dimBs_join_sim hvalsLen htailLen hdimNeed hm_arr
                  refine hQ _ dimBs' _ hdimLen' (ck_sep_of_eq hmJoined (by ac_rfl)) ?_
                  intro hok b hb
                  have hbeq :
                      ((valsL[(n2l[(lhs >>> 1).toNat]'hlhsN2l).toNat]'(hlhsIdx)) ^^^ _) =
                        ((valsL[(n2l[(rhs >>> 1).toNat]'hrhsN2l).toNat]'(hrhsIdx)) ^^^ _) :=
                    eq_of_beq hok
                  have hbit := congrArg (fun w : BitVec 64 => w.getLsbD b) hbeq
                  have hl_m := bv64_word_xor_mask_getLsbD (valsL[vl.toNat]?.getD 0#64)
                    (UInt32.ofBitVec lhs) hb
                  have hr_m := bv64_word_xor_mask_getLsbD (valsL[vr.toNat]?.getD 0#64)
                    (UInt32.ofBitVec rhs) hb
                  have hlv := hvalsOk vl.toNat hvlLt b hb
                  have hrv := hvalsOk vr.toNat hvrLt b hb
                  unfold evalSimLit
                  have hlNat : ((UInt32.ofBitVec lhs) >>> 1).toNat = (lhs >>> 1).toNat := rfl
                  have hrNat : ((UInt32.ofBitVec rhs) >>> 1).toNat = (rhs >>> 1).toNat := rfl
                  have hlGet : n2l[(lhs >>> 1).toNat]'hlhsN2l = vl :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem hlhsN2l, hvlEq])
                  have hrGet : n2l[(rhs >>> 1).toNat]'hrhsN2l = vr :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem hrhsN2l, hvrEq])
                  have hget64 : ∀ (k : Nat) (hk : k < valsL.length),
                      valsL[k]'hk = valsL[k]?.getD 0#64 := fun k hk => by
                    rw [List.getElem?_eq_getElem hk, Option.getD_some]
                  rw [hget64 _ hlhsIdx, hget64 _ hrhsIdx, hlGet, hrGet] at hbit
                  have hlNat' : (UInt32.ofBitVec lhs >>> 1).toNat = (lhs >>> 1).toNat := rfl
                  have hrNat' : (UInt32.ofBitVec rhs >>> 1).toNat = (rhs >>> 1).toNat := rfl
                  change (evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b)
                      (n2l[(UInt32.ofBitVec lhs >>> 1).toNat]?.getD 0#32).toNat ^^
                      ((UInt32.ofBitVec lhs &&& 1) != 0)) =
                    (evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b)
                      (n2l[(UInt32.ofBitVec rhs >>> 1).toNat]?.getD 0#32).toNat ^^
                      ((UInt32.ofBitVec rhs &&& 1) != 0))
                  rw [hlNat', hrNat', hvlEq, hvrEq, Option.getD_some, Option.getD_some]
                  rw [← hlv, ← hrv, ← hl_m, ← hr_m]
                  exact hbit

/-- WP soundness proof for `cec_sim_chunk` against `cecSimChunkSpec`. -/
public theorem cec_sim_chunk_wp (Γ : Env)
    (hCutWord : Γ.Has "cec_sim_cut_word" cecSimCutWordSpec) :
    ∀ xs m Q X, cecSimChunkSpec xs m Q X →
      Func.wp Γ cec_sim_chunk_body xs m Q X := by
  rintro ⟨cxPtr, lhs, rhs, nCut, nCone, chunk, ⟨⟩⟩ m Q X
    ⟨s, newW, n2l, l2n, cone, dimBs, ng, R,
      hcut, hnvBound, hdimNeed, hdimFit, hdimWrap, hlhsLt, hrhsLt,
      haig, hconeInv, hvl, hvr, hm, hQ⟩
  have hmDim : (bytesMem s.dimacs_buf dimBs ⋆
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
        array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.cone_buf cone ⋆ R)) m := by
    exact ck_sep_of_eq hm (by ac_rfl)
  obtain ⟨vals, tailBs, hvalsLen, htailLen, hmSplit⟩ :=
    dimBs_split_sim hdimNeed hdimFit hmDim
  rw [cecCtxMem_eq_At] at hmSplit
  have hsim := hconeInv.2.2.2.2.2
  unfold Func.wp cec_sim_chunk_body
  sym =>
    fsteps_nogrp
    fwhile (proj := fun st : Tup Val [i32] => st)
      (μ := fun st => nCut.toNat - st.1.toNat)
      (inv := fun st => st.1.toNat ≤ nCut.toNat)
      (mem := fun st ml => ∃ valsL : List (BitVec 64),
        valsL.length = 1 + nCut.toNat + nCone.toNat ∧
        valsL[0]? = some 0#64 ∧
        (∀ u, u < st.1.toNat → ∀ b, b < 64 →
          (valsL[1 + u]?.getD 0#64).getLsbD b =
            evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (1 + u)) ∧
        (array64 s.dimacs_buf valsL ⋆
          simChunkCutRest cxPtr s newW n2l cone nCut nCone tailBs R) ml)
      (R := emp)
    · fsteps
      · tactic => exact Nat.zero_le _
      · tactic =>
          rw [Std.ExtHashMap.sep_emp]
          refine ⟨vals.set 0 0#64, by simp [hvalsLen],
            List.getElem?_set_self (hvalsLen.symm ▸ ck_pos_add3 _ _),
            fun _ hu => False.elim (ck_lt_zero_false hu), ?_⟩
          unfold simChunkCutRest; rw [cecCtxMem_eq_At]; framecalc
    · tactic =>
        rename_i st ml hjLe hmem ih
        rcases st with ⟨j, ⟨⟩⟩
        rw [Std.ExtHashMap.sep_emp] at hmem
        rcases hmem with ⟨valsL, hvalsL, hv0Eq, hcuts, hml⟩
        dsimp only at hjLe hcuts
        sym =>
          fsteps
          · tactic =>
              have hjLt : j.toNat < nCut.toNat := ‹j.toNat < nCut.toNat›
              apply LeanQbe.T.wp_call_of_spec
              apply hCutWord
              simp only [T.vals, Arg.val]
              refine ⟨Nat.lt_of_lt_of_le hjLt hcut, ?_⟩
              intro w hw
              have h1j : (1 + j).toNat = 1 + j.toNat := bv32_add_1_j hjLt hnvBound
              have h1jLtNat : 1 + j.toNat < valsL.length :=
                hvalsL.symm ▸ ck_add1_lt_add3 hjLt
              have h1jLt : (1 + j).toNat < valsL.length := h1j.symm ▸ h1jLtNat
              have hj1 : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt_ck hjLt
              sym =>
                fsteps
                · tactic => rw [hj1]; exact ck_sub_succ_lt hjLt
                · tactic => rw [hj1]; exact Nat.succ_le_of_lt hjLt
                · tactic =>
                    rw [Std.ExtHashMap.sep_emp]
                    refine ⟨valsL.set (1 + j.toNat) w, by simp [hvalsL],
                      by rw [List.getElem?_set_ne (ck_zero_ne_add1 j.toNat).symm]; exact hv0Eq,
                      ?_, ?_⟩
                    · intro u hu b hb
                      by_cases huj : u = j.toNat
                      · subst huj
                        rw [List.getElem?_set_self h1jLtNat, Option.getD_some,
                          evalSimNode_input hjLt]
                        exact hw b hb
                      · rw [List.getElem?_set_ne (ck_add1_ne_add1 huj).symm]
                        exact hcuts u (ck_lt_prev_u (hj1 ▸ hu) huj) b hb
                    · rw [← h1j]; framecalc
          · tactic =>
              have hjEq : j.toNat = nCut.toNat :=
                ck_eq_of_le_not_lt hjLe ‹¬ j.toNat < nCut.toNat›
              rw [hjEq] at hcuts
              have hbase : ∀ v, v < 1 + nCut.toNat → ∀ b, b < 64 →
                  (valsL[v]?.getD 0#64).getLsbD b =
                    evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) v := by
                intro v hv b hb
                cases v with
                | zero =>
                  rw [hv0Eq, Option.getD_some, BitVec.getLsbD_zero, evalSimNode.eq_1]
                | succ u =>
                  rw [Nat.add_comm u 1]
                  exact hcuts u (ck_succ_lt_of_lt hv) b hb
              have hml' : (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
                  array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.cone_buf cone ⋆
                  array64 s.dimacs_buf valsL ⋆
                  bytesMem (s.dimacs_buf + BitVec.ofNat 64 (8 * (1 + nCut.toNat + nCone.toNat)))
                    tailBs ⋆ R) ml := by
                unfold simChunkCutRest at hml; exact ck_sep_of_eq hml (by ac_rfl)
              exact wp_sim_chunk_gates cxPtr lhs rhs nCut nCone chunk s newW n2l l2n cone
                valsL tailBs dimBs ng R ml hcut hnvBound hdimFit hlhsLt hrhsLt haig hconeInv
                hvl hvr hvalsL htailLen hdimNeed hbase hml' hQ

end LeanQbe.T.Examples.Cec.Proofs.ConeSim

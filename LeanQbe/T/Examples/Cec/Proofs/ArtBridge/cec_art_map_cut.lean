/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_cut
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `cec_art_map_cut` (`Proofs.ArtBridge.cec_art_map_cut`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common

/-- WP soundness proof for `cec_art_map_cut` against `cecArtMapCutSpec`. -/
public theorem cec_art_map_cut_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec) :
    ∀ xs m Q X, cecArtMapCutSpec xs m Q X → Func.wp Γ cec_art_map_cut_body xs m Q X := by
  rintro ⟨cxPtr, nCut, ⟨⟩⟩ m Q X
    ⟨s, n2l, l2n, hintsBs, R, hnew1, hnewLe, hclr, hl2nLen, hstr, hm, hQ⟩
  have hcapLt : s.new_cap.toNat < 2 ^ 32 := s.new_cap.isLt
  have hn2lLen : n2l.length = s.new_cap.toNat := hclr.1
  have hn2lFit : 4 * n2l.length ≤ 2 ^ 64 := by omega
  have hl2nFit : 4 * l2n.length ≤ 2 ^ 64 := by omega
  have h0n2l : (0 : Nat) < n2l.length := by omega
  have h0l2n : (0 : Nat) < l2n.length := by omega
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_art_map_cut_body
  sym =>
    fsteps_nogrp
    · tactic =>
        refine hQ false 0#32 s n2l l2n m rfl hstr hl2nLen (fun h => by cases h)
          (fun _ => hclr) ?_
        rw [cecCtxMem_eq_At]
        framecalc
    · tactic =>
        have hncutLt : nCut.toNat < s.new_len.toNat := by bv_omega
        refine wp_loop_inv (ts := [i32, i32, .bool, i32])
          (fun (nv, k, _ok, _nd, ()) ml =>
            ∃ (sL : CecCtxState) (n2lL l2nL : List (BitVec 32)),
              k.toNat ≤ nCut.toNat ∧
              sL = { s with hints_pos := sL.hints_pos } ∧
              StreamReadable sL.hints_ptr sL.hints_pos sL.hints_end hintsBs ∧
              CutMapInv s.new_len.toNat s.new_cap.toNat k.toNat nv.toNat n2lL l2nL ∧
              (Eq ((toCecCtx sL).toBytes.At cxPtr) ⋆
                array (t := i32) s.node_to_local n2lL ⋆
                array (t := i32) s.local_to_node l2nL ⋆
                bytesMem s.hints_ptr hintsBs ⋆ R) ml)
          (fun (_nv, k, _ok, _nd, ()) _ => nCut.toNat - k.toNat)
          (fun J hJ => by
            sym =>
              fsteps
              tactic =>
                refine ⟨s, n2l.set 0 0#32, l2n.set 0 0#32, Nat.zero_le _, rfl, hstr,
                  cutMapInv_init_zero hnew1 hnewLe hcapLt hclr hl2nLen, ?_⟩
                framecalc)
          (fun J (nv, k, _ok, _nd, ()) ml ⟨sL, n2lL, l2nL, hkLe, hsEq, hstrL, hcmL, hml⟩ ih => by
            have hclearExit : ∀ (sE : CecCtxState) (mE : Mem 64),
                sE = { s with hints_pos := sE.hints_pos } →
                StreamReadable sE.hints_ptr sE.hints_pos sE.hints_end hintsBs →
                (Eq ((toCecCtx sE).toBytes.At cxPtr) ⋆
                  array (t := i32) s.node_to_local n2lL ⋆
                  array (t := i32) s.local_to_node l2nL ⋆
                  bytesMem s.hints_ptr hintsBs ⋆ R) mE →
                wp Γ Q X
                  (Expr.call (rs := [.bool, i32]) (as := [i64, i32]) (bs := [])
                    "cec_clear_local" (Arg.var cxPtr, Arg.var nv, ()) fun _ =>
                    Expr.ret (Arg.imm (t := .bool) false, Arg.imm (t := i32) 0#32, ())) mE := by
              intro sE mE hsE hstrE hmE
              c0_call hClear
              have hnlE : sE.new_len = s.new_len := by rw [hsE]
              have hncE : sE.new_cap = s.new_cap := by rw [hsE]
              have hn2lE : sE.node_to_local = s.node_to_local := by rw [hsE]
              have hl2nE : sE.local_to_node = s.local_to_node := by rw [hsE]
              refine ⟨sE, n2lL, l2nL, bytesMem s.hints_ptr hintsBs ⋆ R,
                by rw [hnlE, hncE]; exact hcmL.2.1, ?_, ?_⟩
              · rw [cecCtxMem_eq_At, hn2lE, hl2nE]
                framecalc using hmE
              · intro n2l' m' hclr' hm'
                sym =>
                  fsteps
                  tactic =>
                    refine hQ false 0#32 sE n2l' l2nL m' hsE hstrE hcmL.2.1.2.1
                      (fun h => by cases h) (fun _ => by rwa [← hncE]) ?_
                    rw [hn2lE, hl2nE] at hm'
                    framecalc using hm'
            sym =>
              fsteps
              · tactic =>
                  have hkLt : k.toNat < nCut.toNat := by bv_omega
                  c0_call hHint
                  dsimp only [vals, Arg.val]
                  have hptrEq : sL.hints_ptr = s.hints_ptr := by rw [hsEq]
                  refine ⟨sL, hintsBs,
                    array (t := i32) s.node_to_local n2lL ⋆
                      array (t := i32) s.local_to_node l2nL ⋆ R,
                    hstrL.1, hstrL.2.2, ?_, ?_⟩
                  · rw [cecCtxMem_eq_At, hptrEq]
                    framecalc using hml
                  · by_cases hrem : sL.hints_pos.toNat ≤ sL.hints_end.toNat ∧
                        4 ≤ sL.hints_end.toNat - sL.hints_pos.toNat
                    · simp only [hrem]
                      intro m1 hm1
                      generalize hndDef :
                        (rd32At hintsBs (sL.hints_pos.toNat - sL.hints_ptr.toNat)).toBitVec = nd
                      let s1 : CecCtxState := { sL with hints_pos := sL.hints_pos + 4#64 }
                      have hs1Eq : s1 = { s with hints_pos := s1.hints_pos } := by
                        dsimp only [s1]; rw [hsEq]
                      have hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs :=
                        streamReadable_advance hstrL hrem.2
                      rw [cecCtxMem_eq_At, hptrEq] at hm1
                      sym =>
                        fsteps
                        · tactic => exact hclearExit s1 m1 hs1Eq hstr1 (by framecalc using hm1)
                        · tactic => exact hclearExit s1 m1 hs1Eq hstr1 (by framecalc using hm1)
                        · tactic =>
                            have hndPos : 0 < nd.toNat := by bv_omega
                            have hndLt : nd.toNat < s.new_len.toNat := by
                              have h1 : sL.new_len = s.new_len := by rw [hsEq]
                              rw [← h1]; bv_omega
                            have hndN2l : nd.toNat < n2lL.length := by
                              rw [hcmL.2.1.1]; omega
                            have hnvLt : nv.toNat < s.new_len.toNat := by
                              have := hcmL.1; omega
                            have hnvL2n : nv.toNat < l2nL.length := by
                              rw [hcmL.2.1.2.1]; omega
                            sym =>
                              fsteps
                              · tactic =>
                                  exact hclearExit s1 m1 hs1Eq hstr1 (by framecalc using hm1)
                              · tactic => bv_omega
                              · tactic =>
                                  have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                                  have hnv1 : (nv + 1).toNat = nv.toNat + 1 := by
                                    have := s.new_len.isLt; bv_omega
                                  have hndNone : n2lL[nd.toNat]? = some cecNone32 := by
                                    have heq : n2lL[nd.toNat]'hndN2l = 4294967295#32 := by bv_omega
                                    rw [List.getElem?_eq_getElem hndN2l, heq]; rfl
                                  have hnvOf : BitVec.ofNat 32 nv.toNat = nv :=
                                    BitVec.eq_of_toNat_eq
                                      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nv.isLt])
                                  have hcmNext :
                                      CutMapInv s.new_len.toNat s.new_cap.toNat
                                        (k + 1).toNat (nv + 1).toNat
                                        (n2lL.set nd.toNat nv) (l2nL.set nv.toNat nd) := by
                                    rw [hk1, hnv1]
                                    simpa only [hnvOf] using
                                      cutMapInv_insert hcmL hnvLt hcapLt hndPos hndLt hndNone
                                  refine ⟨s1, n2lL.set nd.toNat nv, l2nL.set nv.toNat nd,
                                    by rw [hk1]; omega, hs1Eq, hstr1, hcmNext, ?_⟩
                                  framecalc
                    · simp only [hrem, ↓reduceIte]
                      sym =>
                        fsteps
                        tactic => exact hclearExit sL ml hsEq hstrL (by framecalc using hml)
              · tactic =>
                  have hkEq : k.toNat = nCut.toNat := by bv_omega
                  refine hQ true nv sL n2lL l2nL ml hsEq hstrL hcmL.2.1.2.1
                    (fun _ => by rwa [← hkEq]) (fun h => by cases h) ?_
                  rw [cecCtxMem_eq_At]
                  framecalc)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge

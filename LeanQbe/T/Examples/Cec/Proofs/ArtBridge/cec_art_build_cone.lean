/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_build_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `cec_art_build_cone` (`Proofs.ArtBridge.cec_art_build_cone`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver

/-- WP soundness proof for `cec_art_build_cone` against `cecArtBuildConeSpec`. -/
public theorem cec_art_build_cone_wp (Γ : Env)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec) :
    ∀ xs m Q X, cecArtBuildConeSpec xs m Q X → Func.wp Γ cec_art_build_cone_body xs m Q X := by
  rintro ⟨cxPtr, aigPtr, nCone, nv, ⟨⟩⟩ m Q X
    ⟨s, newW, aig, n2l, l2n, cone, ng, nCut, R, haig, hconeBuf, hcm, haigLen, hm, hQ⟩
  have hcapLt : s.new_cap.toNat < 2 ^ 32 := s.new_cap.isLt
  have hcapBd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat := haig.2.2.2.2.1
  have hnewLe : s.new_len.toNat ≤ s.new_cap.toNat := haig.2.2.2.1
  have hnvLe : nv.toNat ≤ s.new_len.toNat := hcm.2.1.2.2.1
  have hnvEq0 : nv.toNat = 1 + nCut := hcm.1
  have hnewWLen : newW.length = s.new_cap.toNat := haig.2.2.2.2.2.1
  have hn2lLen : n2l.length = s.new_cap.toNat := hcm.2.1.1
  have hl2nLen : l2n.length = s.new_cap.toNat := hcm.2.1.2.1
  have hnewWFit : 8 * newW.length ≤ 2 ^ 64 := by omega
  have haigFit : 8 * aig.length ≤ 2 ^ 64 := by
    have := hconeBuf.1; omega
  have hn2lFit : 4 * n2l.length ≤ 2 ^ 64 := by omega
  have hl2nFit : 4 * l2n.length ≤ 2 ^ 64 := by omega
  have hclearExit : ∀ (nvE : BitVec 32) (n2lE l2nE : List (BitVec 32))
      (aigE : List (BitVec 64)) (mE : Mem 64),
      ConePartialMap s.new_len.toNat s.new_cap.toNat nvE.toNat n2lE l2nE →
      aigE.length = aig.length →
      (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
        array (t := i32) s.node_to_local n2lE ⋆ array (t := i32) s.local_to_node l2nE ⋆
        array (t := i32) s.cone_buf cone ⋆ array64 aigPtr aigE ⋆ R) mE →
      wp Γ Q X
        (Expr.call (rs := [.bool, i32]) (as := [i64, i32]) (bs := [])
          "cec_clear_local" (Arg.var cxPtr, Arg.var nvE, ()) fun _ =>
          Expr.ret (Arg.imm (t := .bool) false, Arg.imm (t := i32) 0#32, ())) mE := by
    intro nvE n2lE l2nE aigE mE hpmE haigLenE hmE
    c0_call hClear
    refine ⟨s, n2lE, l2nE,
      array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ array64 aigPtr aigE ⋆ R,
      hpmE, ?_, ?_⟩
    · rw [cecCtxMem_eq_At]
      framecalc using hmE
    · intro n2l' m' hclr' hm'
      sym =>
        fsteps
        tactic =>
          refine hQ false 0#32 n2l' l2nE aigE m' hpmE.2.1 haigLenE (fun h => by cases h)
            (fun _ => hclr') ?_
          framecalc using hm'
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_art_build_cone_body
  sym =>
    fsteps_nogrp
    · tactic => exact hclearExit nv n2l l2n aig m hcm.2.1 rfl hm
    · tactic =>
        have hsumLe : nv.toNat + nCone.toNat ≤ s.new_len.toNat := by
          have hsub : (s.new_len - nv).toNat = s.new_len.toNat - nv.toNat := by bv_omega
          have hle : nCone.toNat ≤ (s.new_len - nv).toNat := by bv_omega
          omega
        refine wp_loop_inv (ts := [i32])
          (fun (z, ()) ml => ∃ aigZ : List (BitVec 64),
            z.toNat ≤ nv.toNat ∧
            aigZ.length = aig.length ∧
            (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
              array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
              array (t := i32) s.cone_buf cone ⋆ array64 aigPtr aigZ ⋆ R) ml)
          (fun (z, ()) _ => nv.toNat - z.toNat)
          (fun J hJ => by
            sym =>
              fsteps
              tactic =>
                refine ⟨aig, Nat.zero_le _, rfl, ?_⟩
                framecalc)
          (fun J (z, ()) ml ⟨aigZ, hzLe, haigZLen, hml⟩ ih => by
            sym =>
              fsteps
              · tactic => bv_omega
              · tactic =>
                  have hzLt : z.toNat < nv.toNat := by bv_omega
                  have hz1 : (z + 1).toNat = z.toNat + 1 := by bv_omega
                  refine ⟨aigZ.set z.toNat 0#64, by rw [hz1]; omega,
                    by simp [haigZLen], ?_⟩
                  subst_vars
                  framecalc
              · tactic =>
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine wp_loop_inv (ts := [i32, i32])
                        (fun (nvL, i, ()) ml2 =>
                          ∃ (n2lL l2nL : List (BitVec 32)) (aigL : List (BitVec 64)),
                            i.toNat ≤ nCone.toNat ∧
                            nvL.toNat = nv.toNat + i.toNat ∧
                            aigL.length = aig.length ∧
                            ConePartialMap s.new_len.toNat s.new_cap.toNat nvL.toNat n2lL l2nL ∧
                            l2nL[0]? = some 0#32 ∧
                            n2lL[0]? = some 0#32 ∧
                            CutMapOk ng (cutAigOfWords nCut i.toNat aigL)
                              (n2lFun n2lL) (l2nFun l2nL) ∧
                            (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
                              array (t := i32) s.node_to_local n2lL ⋆
                              array (t := i32) s.local_to_node l2nL ⋆
                              array (t := i32) s.cone_buf cone ⋆
                              array64 aigPtr aigL ⋆ R) ml2)
                        (fun (_nvL, i, ()) _ => nCone.toNat - i.toNat)
                        (fun J2 hJ2 => by
                          sym =>
                            fsteps
                            tactic =>
                              refine ⟨n2l, l2n, aigZ, Nat.zero_le _, by simp, haigZLen,
                                hcm.2.1, hcm.2.2.1, hcm.2.2.2.1,
                                cutMapOk_base haig hcm, ?_⟩
                              framecalc)
                        (fun J2 (nvL, i, ()) ml2
                            ⟨n2lL, l2nL, aigL, hiLe, hnvLEq, haigLLen, hpmL, hl0L, hn0L,
                              hcmOkL, hml2⟩ ih2 => by
                          sym =>
                            fsteps
                            · tactic =>
                                have hiLt : i.toNat < nCone.toNat := by bv_omega
                                have hiCone : i.toNat < cone.length := by
                                  have := hconeBuf.2.1; omega
                                obtain ⟨nd, hconeI, hndPi, hndLt⟩ := hconeBuf.2.2.1 i.toNat hiLt
                                have hndGet : cone[i.toNat]'hiCone = nd :=
                                  Option.some.inj
                                    (by rw [← List.getElem?_eq_getElem hiCone, hconeI])
                                have hndN2l : (cone[i.toNat]'hiCone).toNat < n2lL.length := by
                                  rw [hndGet, hpmL.1]; omega
                                sym =>
                                  fsteps
                                  · tactic =>
                                      exact hclearExit nvL n2lL l2nL aigL ml2 hpmL haigLLen
                                        (by framecalc using hml2)
                                  · tactic =>
                                      have hndNone : n2lL[nd.toNat]? = some cecNone32 := by
                                        have h1 : n2lL[(cone[i.toNat]'hiCone).toNat]'hndN2l =
                                            4294967295#32 := by bv_omega
                                        rw [List.getElem?_eq_getElem (by rw [hpmL.1]; omega)]
                                        have h2 : n2lL[nd.toNat]'(by rw [hpmL.1]; omega) =
                                            4294967295#32 := by
                                          simpa only [hndGet] using h1
                                        rw [h2]; rfl
                                      have hndNewW :
                                          (cone[i.toNat]'hiCone).toNat < newW.length := by
                                        rw [hndGet, hnewWLen]; omega
                                      have hngA : ng.A = s.n_pi.toNat := haig.2.1.symm
                                      obtain ⟨gate, hgateNode, hnewWAt, _, _, _, hg1Lt, hg2Lt⟩ :=
                                        haig.2.2.2.2.2.2 nd.toNat (by omega) hndLt
                                      have hnewWGet :
                                          newW[(cone[i.toNat]'hiCone).toNat]'hndNewW =
                                            encodeGate64 gate.1 gate.2 :=
                                        Option.some.inj
                                          (by rw [← List.getElem?_eq_getElem hndNewW, hndGet,
                                            hnewWAt])
                                      have hl0Eq :
                                          ((newW[(cone[i.toNat]'hiCone).toNat]'hndNewW &&&
                                              4294967295#64).setWidth 32) =
                                            gate.1.toBitVec := by
                                        rw [hnewWGet]
                                        exact bv64_encodeGate64_lo gate.1 gate.2
                                      have hl1Eq :
                                          ((newW[(cone[i.toNat]'hiCone).toNat]'hndNewW >>>
                                              32#64).setWidth 32) = gate.2.toBitVec := by
                                        rw [hnewWGet]
                                        exact bv64_encodeGate64_hi gate.1 gate.2
                                      have hg1N2l :
                                          ((((newW[(cone[i.toNat]'hiCone).toNat]'hndNewW &&&
                                              4294967295#64).setWidth 32) >>> 1#32).toNat) <
                                            n2lL.length := by
                                        rw [hl0Eq, bv32_lsr1_toNat, hpmL.1]
                                        change gate.1.toNat / 2 < s.new_cap.toNat
                                        omega
                                      have hg2N2l :
                                          ((((newW[(cone[i.toNat]'hiCone).toNat]'hndNewW >>>
                                              32#64).setWidth 32) >>> 1#32).toNat) <
                                            n2lL.length := by
                                        rw [hl1Eq, bv32_lsr1_toNat, hpmL.1]
                                        change gate.2.toNat / 2 < s.new_cap.toNat
                                        omega
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            exact hclearExit nvL n2lL l2nL aigL ml2 hpmL haigLLen
                                              (by framecalc using hml2)
                                        · tactic =>
                                            exact hclearExit nvL n2lL l2nL aigL ml2 hpmL haigLLen
                                              (by framecalc using hml2)
                                        · tactic =>
                                            have hnvAig : nvL.toNat < aigL.length := by omega
                                            have hnvL2n : nvL.toNat < l2nL.length := by
                                              rw [hpmL.2.1]; omega
                                            sym =>
                                              fsteps
                                              · tactic => bv_omega
                                              · tactic =>
                                                have hi1 : (i + 1).toNat = i.toNat + 1 := by
                                                  have := nCone.isLt; bv_omega
                                                have hnv1 : (nvL + 1).toNat = nvL.toNat + 1 := by
                                                  have := s.new_len.isLt; bv_omega
                                                have hg1N2l' :
                                                    (gate.1 >>> 1).toNat < n2lL.length := by
                                                  rw [hpmL.1, u32_ofBitVec_lsr1_toNat]
                                                  change gate.1.toNat / 2 < s.new_cap.toNat
                                                  omega
                                                have hg2N2l' :
                                                    (gate.2 >>> 1).toNat < n2lL.length := by
                                                  rw [hpmL.1, u32_ofBitVec_lsr1_toNat]
                                                  change gate.2.toNat / 2 < s.new_cap.toNat
                                                  omega
                                                let wCur :=
                                                  newW[(cone[i.toNat]'hiCone).toNat]'hndNewW
                                                let v0 := n2lL[(gate.1 >>> 1).toNat]'hg1N2l'
                                                let v1 := n2lL[(gate.2 >>> 1).toNat]'hg2N2l'
                                                have hg1Idx :
                                                    (((wCur &&& 4294967295#64).setWidth 32) >>>
                                                        1#32).toNat = (gate.1 >>> 1).toNat := by
                                                  rw [hl0Eq, bv32_lsr1_toNat]
                                                  exact (u32_ofBitVec_lsr1_toNat
                                                    gate.1.toBitVec).symm
                                                have hg2Idx :
                                                    (((wCur >>> 32#64).setWidth 32) >>>
                                                        1#32).toNat = (gate.2 >>> 1).toNat := by
                                                  rw [hl1Eq, bv32_lsr1_toNat]
                                                  exact (u32_ofBitVec_lsr1_toNat
                                                    gate.2.toBitVec).symm
                                                have hv0Get :
                                                    n2lL[(((wCur &&& 4294967295#64).setWidth 32) >>>
                                                        1#32).toNat]'hg1N2l = v0 := by
                                                  simp only [v0, hg1Idx]
                                                have hv1Get :
                                                    n2lL[(((wCur >>> 32#64).setWidth 32) >>>
                                                        1#32).toNat]'hg2N2l = v1 := by
                                                  simp only [v1, hg2Idx]
                                                have hv0Ne : v0 ≠ cecNone32 := by
                                                  have hidx :
                                                      (wCur &&& 4294967295#64).toNat % 2 ^ 32 /
                                                          2 ^ 1 = (gate.1 >>> 1).toNat := by
                                                    rw [← hg1Idx, bv32_lsr1_toNat,
                                                      BitVec.toNat_setWidth]
                                                  have h1 :
                                                      ¬ n2lL[(wCur &&& 4294967295#64).toNat %
                                                          2 ^ 32 / 2 ^ 1]'(by
                                                            rw [hidx]; exact hg1N2l') =
                                                        4294967295#32 := by assumption
                                                  simpa only [v0, hidx, cecNone32] using h1
                                                have hv1Ne : v1 ≠ cecNone32 := by
                                                  have hidx :
                                                      wCur.toNat / 2 ^ 32 % 2 ^ 32 / 2 ^ 1 =
                                                        (gate.2 >>> 1).toNat := by
                                                    rw [← hg2Idx, bv32_lsr1_toNat,
                                                      BitVec.toNat_setWidth, BitVec.ushiftRight_eq',
                                                      BitVec.toNat_ushiftRight,
                                                      Nat.shiftRight_eq_div_pow]
                                                    rfl
                                                  have h1 :
                                                      ¬ n2lL[wCur.toNat / 2 ^ 32 % 2 ^ 32 /
                                                          2 ^ 1]'(by rw [hidx]; exact hg2N2l') =
                                                        4294967295#32 := by assumption
                                                  simpa only [v1, hidx, cecNone32] using h1
                                                have hv0Some :
                                                    n2lL[(gate.1 >>> 1).toNat]? = some v0 :=
                                                  List.getElem?_eq_getElem _
                                                have hv1Some :
                                                    n2lL[(gate.2 >>> 1).toNat]? = some v1 :=
                                                  List.getElem?_eq_getElem _
                                                have hstep := cutMapOk_step haig
                                                  (by omega : nvL.toNat = nCut + 1 + i.toNat)
                                                  (by omega : nvL.toNat < s.new_len.toNat)
                                                  hnvAig hpmL hcmOkL hndPi hndLt hndNone
                                                  hgateNode hv0Some hv0Ne hv1Some hv1Ne
                                                let loc0 :=
                                                  (v0 <<< 1#32) ||| (gate.1.toBitVec &&& 1#32)
                                                let loc1 :=
                                                  (v1 <<< 1#32) ||| (gate.2.toBitVec &&& 1#32)
                                                let gw :=
                                                  loc0.zeroExtend 64 |||
                                                    (loc1.zeroExtend 64 <<< 32#64)
                                                have hnvOf : BitVec.ofNat 32 nvL.toNat = nvL :=
                                                  BitVec.eq_of_toNat_eq
                                                    (by rw [BitVec.toNat_ofNat,
                                                      Nat.mod_eq_of_lt nvL.isLt])
                                                have haigSetEq :
                                                    aigL.set nvL.toNat
                                                        (((n2lL[(((wCur &&&
                                                              4294967295#64).setWidth 32) >>>
                                                            1#32).toNat]'hg1N2l <<< 1#32) |||
                                                          (((wCur &&&
                                                              4294967295#64).setWidth 32) &&&
                                                            1#32)).setWidth 64 |||
                                                          (((n2lL[(((wCur >>> 32#64).setWidth 32)
                                                            >>> 1#32).toNat]'hg2N2l <<< 1#32) |||
                                                          (((wCur >>> 32#64).setWidth 32) &&&
                                                            1#32)).setWidth 64 <<< 32#64)) =
                                                      aigL.set nvL.toNat gw := by
                                                  rw [hv0Get, hv1Get, hl0Eq, hl1Eq]
                                                have hn2lSetEq :
                                                    n2lL.set (cone[i.toNat]'hiCone).toNat nvL =
                                                      n2lL.set nd.toNat
                                                        (BitVec.ofNat 32 nvL.toNat) := by
                                                  rw [hndGet, hnvOf]
                                                have hl2nSetEq :
                                                    l2nL.set nvL.toNat (cone[i.toNat]'hiCone) =
                                                      l2nL.set nvL.toNat nd := by
                                                  rw [hndGet]
                                                refine ⟨
                                                  n2lL.set nd.toNat (BitVec.ofNat 32 nvL.toNat),
                                                  l2nL.set nvL.toNat nd, aigL.set nvL.toNat gw,
                                                  by rw [hi1]; omega, by rw [hnv1, hi1]; omega,
                                                  by simp [haigLLen],
                                                  by rw [hnv1]; exact hstep.1,
                                                  (by rw [List.getElem?_set_ne (by omega)]
                                                      exact hl0L),
                                                  (by rw [List.getElem?_set_ne (by omega)]
                                                      exact hn0L),
                                                  by rw [hi1]; exact hstep.2, ?_⟩
                                                rw [← haigSetEq, ← hn2lSetEq, ← hl2nSetEq]
                                                framecalc
                            · tactic =>
                                have hiEq : i.toNat = nCone.toNat := by bv_omega
                                have hcutCone :
                                    CutConeInv s ng nCut nCone.toNat nvL.toNat n2lL l2nL aigL :=
                                  ⟨by omega, by omega, hpmL, hl0L, hn0L, by rwa [← hiEq]⟩
                                refine hQ true nvL n2lL l2nL aigL ml2 hpmL.2.1 haigLLen
                                  (fun _ => hcutCone) (fun h => by cases h) ?_
                                rw [cecCtxMem_eq_At]
                                framecalc))

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge

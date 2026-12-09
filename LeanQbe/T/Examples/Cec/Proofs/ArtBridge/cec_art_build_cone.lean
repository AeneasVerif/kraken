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
import LeanQbe.T.Logic.TailrecLoop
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
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver

private theorem abc_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem abc_ctx_at (p : BitVec 64) (s : CecCtxState) :
    cecCtxMem p s = Eq ((toCecCtx s).toBytes.At p) := cecCtxMem_eq_At p s

private theorem abc_mul8_fit {len cap : Nat} (h1 : len = cap) (h2 : cap < 2 ^ 32) :
    8 * len ≤ 2 ^ 64 := by omega

private theorem abc_aig_fit {aigLen nv nCone newLen cap : Nat}
    (h1 : aigLen = nv + nCone) (h2 : nv ≤ newLen) (h3 : nCone ≤ newLen)
    (h4 : newLen ≤ cap) (h5 : cap < 2 ^ 32) : 8 * aigLen ≤ 2 ^ 64 := by omega

private theorem abc_sum_le_of_sub {nv nCone newLen : Nat}
    (h1 : nv ≤ newLen) (h2 : nCone ≤ newLen - nv) : nv + nCone ≤ newLen := by omega

private theorem abc_sub_succ_lt {z n : Nat} (h : z < n) : n - (z + 1) < n - z := by omega

private theorem abc_lt_of_lt_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c := by omega

private theorem abc_lt_of_lt_lt_le {a b c d : Nat} (h1 : a < b) (h2 : b < c) (h3 : c ≤ d) :
    a < d := by omega

private theorem abc_nv_lt_aig {nvL nv i nCone aigLen : Nat}
    (h1 : nvL = nv + i) (h2 : i < nCone) (h3 : aigLen = nv + nCone) : nvL < aigLen := by omega

private theorem abc_nv_lt_len {nvL nv i nCone newLen : Nat}
    (h1 : nvL = nv + i) (h2 : i < nCone) (h3 : nv + nCone ≤ newLen) : nvL < newLen := by omega

private theorem abc_nv_eq_cut {nvL nv i nCut : Nat}
    (h1 : nvL = nv + i) (h2 : nv = 1 + nCut) : nvL = nCut + 1 + i := by omega

private theorem abc_nv_add1_eq {nvL nv i : Nat} (h : nvL = nv + i) :
    nvL + 1 = nv + (i + 1) := by omega

private theorem abc_ne_zero_of_pos {x a b c : Nat} (h1 : x = a + b) (h2 : a = 1 + c) : x ≠ 0 := by
  omega

private theorem abc_ne_zero_of_lt {a b : Nat} (h : a < b) : b ≠ 0 := by omega

private theorem abc_cut_end_eq {nvL nv i nCut nCone aigLen : Nat}
    (h1 : nvL = nv + i) (h2 : i = nCone) (h3 : nv = 1 + nCut) (h4 : aigLen = nv + nCone) :
    nvL = 1 + nCut + nCone ∧ aigLen = nvL := by omega

private def HideBox (P : Prop) : Prop := P
private theorem hideBox {P : Prop} (h : P) : HideBox P := h
private theorem unhideBox {P : Prop} (h : HideBox P) : P := h

private theorem bv32_add1_toNat {x lim : BitVec 32} (h : x.toNat < lim.toNat) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) lim.isLt)

private theorem bv32_sub_toNat {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le h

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
  have hnewWLen : newW.length = s.new_cap.toNat := haig.2.2.2.2.2.1
  have hconeLen : nCone.toNat ≤ cone.length := hconeBuf.2.1
  have hnewWFit : 8 * newW.length ≤ 2 ^ 64 := abc_mul8_fit hnewWLen hcapLt
  have haigFit : 8 * aig.length ≤ 2 ^ 64 :=
    abc_aig_fit haigLen hnvLe hconeBuf.1 hnewLe hcapLt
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
    apply wp_call_of_spec; apply hClear
    dsimp only [vals, Arg.val]
    refine ⟨s, n2lE, l2nE,
      array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ array64 aigPtr aigE ⋆ R,
      hpmE, ?_, ?_⟩
    · rw [abc_ctx_at]
      exact abc_sep_of_eq hmE (by ac_rfl)
    · intro n2l' m' hclr' hm'
      sym =>
        fsteps
        tactic =>
          refine hQ false 0#32 n2l' l2nE aigE m' hpmE.2.1 haigLenE (fun h => by cases h)
            (fun _ => hclr') ?_
          exact abc_sep_of_eq hm' (by ac_rfl)
  rw [abc_ctx_at] at hm
  unfold Func.wp cec_art_build_cone_body
  have hBox0 := hideBox (And.intro hcm (And.intro hconeBuf (And.intro haig
    (And.intro hclearExit hQ))))
  clear hcm hconeBuf haig hclearExit hQ
  sym =>
    fsteps_nogrp
    · tactic => exact (unhideBox hBox0).2.2.2.1 nv n2l l2n aig m (unhideBox hBox0).1.2.1 rfl hm
    · tactic =>
        have hsumLe : nv.toNat + nCone.toNat ≤ s.new_len.toNat := by
          have hsub : (s.new_len - nv).toNat = s.new_len.toNat - nv.toNat := bv32_sub_toNat hnvLe
          have hle : nCone.toNat ≤ (s.new_len - nv).toNat :=
            Nat.le_of_not_lt ‹¬ (s.new_len - nv).toNat < nCone.toNat›
          exact abc_sum_le_of_sub hnvLe (hsub ▸ hle)
        clear ‹¬ (s.new_len - nv).toNat < nCone.toNat›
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
              tactic => exact ⟨aig, Nat.zero_le _, rfl, hm⟩)
          (fun J (z, ()) ml ⟨aigZ, hzLe, haigZLen, hml⟩ ih => by
            sym =>
              fsteps
              · tactic =>
                  have hzLt : z.toNat < nv.toNat := ‹z.toNat < nv.toNat›
                  rw [bv32_add1_toNat hzLt]; exact abc_sub_succ_lt hzLt
              · tactic =>
                  have hzLt : z.toNat < nv.toNat := ‹z.toNat < nv.toNat›
                  have hz1 : (z + 1).toNat = z.toNat + 1 := bv32_add1_toNat hzLt
                  refine ⟨aigZ.set z.toNat 0#64, by rw [hz1]; exact Nat.succ_le_of_lt hzLt,
                    by simp [haigZLen], ?_⟩
                  subst_vars
                  framecalc
              · tactic =>
                  clear J ih hzLe
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine wp_loop_inv (ts := [i32, i32])
                        (fun (nvL, i, ()) ml2 =>
                          ∃ (n2lL l2nL : List (BitVec 32)) (aigL : List (BitVec 64)),
                            i.toNat ≤ nCone.toNat ∧
                            nvL.toNat = nv.toNat + i.toNat ∧
                            aigL.length = aig.length ∧
                            n2lL.length = s.new_cap.toNat ∧
                            l2nL.length = s.new_cap.toNat ∧
                            HideBox (ConePartialMap s.new_len.toNat s.new_cap.toNat
                                nvL.toNat n2lL l2nL ∧
                              l2nL[0]? = some 0#32 ∧
                              n2lL[0]? = some 0#32 ∧
                              CutMapOk ng (cutAigOfWords nCut i.toNat aigL)
                                (n2lFun n2lL) (l2nFun l2nL)) ∧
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
                              exact ⟨n2l, l2n, aigZ, Nat.zero_le _, by simp, haigZLen,
                                (unhideBox hBox0).1.2.1.1, (unhideBox hBox0).1.2.1.2.1,
                                hideBox ⟨(unhideBox hBox0).1.2.1, (unhideBox hBox0).1.2.2.1,
                                  (unhideBox hBox0).1.2.2.2.1,
                                  cutMapOk_base (unhideBox hBox0).2.2.1 (unhideBox hBox0).1⟩,
                                hml⟩)
                        (fun J2 (nvL, i, ()) ml2
                            ⟨n2lL, l2nL, aigL, hiLe, hnvLEq, haigLLen, hn2lLLen, hl2nLLen,
                              hInvBox, hml2⟩ ih2 => by
                          clear aigZ haigZLen hml hm
                          sym =>
                            fsteps
                            · tactic =>
                                have hiLt : i.toNat < nCone.toNat := ‹i.toNat < nCone.toNat›
                                have hiCone : i.toNat < cone.length :=
                                  Nat.lt_of_lt_of_le hiLt hconeLen
                                obtain ⟨nd, hconeI, hndPi, hndLt⟩ :=
                                  (unhideBox hBox0).2.1.2.2.1 i.toNat hiLt
                                have hndGet : cone[i.toNat]'hiCone = nd :=
                                  Option.some.inj
                                    (by rw [← List.getElem?_eq_getElem hiCone, hconeI])
                                have hndN2l : (cone[i.toNat]'hiCone).toNat < n2lL.length := by
                                  rw [hndGet, hn2lLLen]; exact abc_lt_of_lt_le hndLt hnewLe
                                have hndBox := hideBox (And.intro hconeI (And.intro hndPi hndLt))
                                clear hconeI hndPi hndLt
                                sym =>
                                  fsteps
                                  · tactic =>
                                      exact (unhideBox hBox0).2.2.2.1 nvL n2lL l2nL aigL ml2
                                        (unhideBox hInvBox).1 haigLLen hml2
                                  · tactic =>
                                      have hndNone : n2lL[nd.toNat]? = some cecNone32 := by
                                        have h1 : n2lL[(cone[i.toNat]'hiCone).toNat]'hndN2l =
                                            4294967295#32 := by
                                          simpa using
                                            ‹n2lL[(cone[i.toNat]'hiCone).toNat]'hndN2l =
                                              4294967295#32›
                                        have hndN2l' : nd.toNat < n2lL.length :=
                                          hn2lLLen.symm ▸
                                            abc_lt_of_lt_le (unhideBox hndBox).2.2 hnewLe
                                        rw [List.getElem?_eq_getElem hndN2l']
                                        have h2 : n2lL[nd.toNat]'hndN2l' = 4294967295#32 := by
                                          simpa only [hndGet] using h1
                                        rw [h2]; rfl
                                      have hndNewW :
                                          (cone[i.toNat]'hiCone).toNat < newW.length := by
                                        rw [hndGet, hnewWLen]
                                        exact abc_lt_of_lt_le (unhideBox hndBox).2.2 hnewLe
                                      have hngA : ng.A = s.n_pi.toNat :=
                                        (unhideBox hBox0).2.2.1.2.1.symm
                                      obtain ⟨gate, hgateNode, hnewWAt, _, _, _, hg1Lt, hg2Lt⟩ :=
                                        (unhideBox hBox0).2.2.1.2.2.2.2.2.2 nd.toNat
                                          (hngA.symm ▸ Nat.succ_le_of_lt (unhideBox hndBox).2.1)
                                          (unhideBox hndBox).2.2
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
                                        rw [hl0Eq, bv32_lsr1_toNat, hn2lLLen]
                                        exact abc_lt_of_lt_lt_le hg1Lt (unhideBox hndBox).2.2 hnewLe
                                      have hg2N2l :
                                          ((((newW[(cone[i.toNat]'hiCone).toNat]'hndNewW >>>
                                              32#64).setWidth 32) >>> 1#32).toNat) <
                                            n2lL.length := by
                                        rw [hl1Eq, bv32_lsr1_toNat, hn2lLLen]
                                        exact abc_lt_of_lt_lt_le hg2Lt (unhideBox hndBox).2.2 hnewLe
                                      have hgateBox := hideBox (And.intro hndNone
                                        (And.intro hgateNode
                                          (And.intro hg1Lt (And.intro hg2Lt
                                            (And.intro hl0Eq hl1Eq)))))
                                      clear hndNone hgateNode hnewWAt hg1Lt hg2Lt
                                      clear hnewWGet hl0Eq hl1Eq hngA
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            exact (unhideBox hBox0).2.2.2.1 nvL n2lL l2nL aigL ml2
                                              (unhideBox hInvBox).1 haigLLen hml2
                                        · tactic =>
                                            exact (unhideBox hBox0).2.2.2.1 nvL n2lL l2nL aigL ml2
                                              (unhideBox hInvBox).1 haigLLen hml2
                                        · tactic =>
                                            rw [bv32_add1_toNat hiLt]; exact abc_sub_succ_lt hiLt
                                        · tactic =>
                                                have hnvAig : nvL.toNat < aigL.length :=
                                                  abc_nv_lt_aig hnvLEq hiLt (haigLLen.trans haigLen)
                                                have hi1 : (i + 1).toNat = i.toNat + 1 :=
                                                  bv32_add1_toNat hiLt
                                                have hnvLtLen : nvL.toNat < s.new_len.toNat :=
                                                  abc_nv_lt_len hnvLEq hiLt hsumLe
                                                have hnv1 : (nvL + 1).toNat = nvL.toNat + 1 :=
                                                  bv32_add1_toNat hnvLtLen
                                                have hg1N2l' :
                                                    (gate.1 >>> 1).toNat < n2lL.length := by
                                                  rw [hn2lLLen, u32_ofBitVec_lsr1_toNat]
                                                  exact abc_lt_of_lt_lt_le
                                                    (unhideBox hgateBox).2.2.1
                                                    (unhideBox hndBox).2.2 hnewLe
                                                have hg2N2l' :
                                                    (gate.2 >>> 1).toNat < n2lL.length := by
                                                  rw [hn2lLLen, u32_ofBitVec_lsr1_toNat]
                                                  exact abc_lt_of_lt_lt_le
                                                    (unhideBox hgateBox).2.2.2.1
                                                    (unhideBox hndBox).2.2 hnewLe
                                                let wCur :=
                                                  newW[(cone[i.toNat]'hiCone).toNat]'hndNewW
                                                let v0 := n2lL[(gate.1 >>> 1).toNat]'hg1N2l'
                                                let v1 := n2lL[(gate.2 >>> 1).toNat]'hg2N2l'
                                                have hl0Eq := (unhideBox hgateBox).2.2.2.2.1
                                                have hl1Eq := (unhideBox hgateBox).2.2.2.2.2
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
                                                  rw [← hv1Get]
                                                  have h1 : n2lL[(BitVec.setWidth 32
                                                      (wCur >>> 32#64) >>> 1#32).toNat]'(by
                                                        rw [hg2Idx]; exact hg2N2l') ≠
                                                      4294967295#32 := hc
                                                  exact h1
                                                have hv0Some :
                                                    n2lL[(gate.1 >>> 1).toNat]? = some v0 :=
                                                  List.getElem?_eq_getElem _
                                                have hv1Some :
                                                    n2lL[(gate.2 >>> 1).toNat]? = some v1 :=
                                                  List.getElem?_eq_getElem _
                                                have hnvEq0 : nv.toNat = 1 + nCut :=
                                                  (unhideBox hBox0).1.1
                                                have hstep := cutMapOk_step (unhideBox hBox0).2.2.1
                                                  (abc_nv_eq_cut hnvLEq hnvEq0) hnvLtLen
                                                  hnvAig (unhideBox hInvBox).1
                                                  (unhideBox hInvBox).2.2.2
                                                  (unhideBox hndBox).2.1 (unhideBox hndBox).2.2
                                                  (unhideBox hgateBox).1 (unhideBox hgateBox).2.1
                                                  hv0Some hv0Ne hv1Some hv1Ne
                                                let loc0 :=
                                                  (v0 <<< 1#32) ||| (gate.1.toBitVec &&& 1#32)
                                                let loc1 :=
                                                  (v1 <<< 1#32) ||| (gate.2.toBitVec &&& 1#32)
                                                let gw :=
                                                  loc0.zeroExtend 64 |||
                                                    (loc1.zeroExtend 64 <<< 32#64)
                                                have hnvOf : BitVec.ofNat 32 nvL.toNat = nvL :=
                                                  BitVec.ofNat_toNat 32 nvL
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
                                                  by rw [hi1]; exact Nat.succ_le_of_lt hiLt,
                                                  by rw [hnv1, hi1]; exact abc_nv_add1_eq hnvLEq,
                                                  by simp [haigLLen],
                                                  by simp [hn2lLLen],
                                                  by simp [hl2nLLen],
                                                  hideBox ⟨by rw [hnv1]; exact hstep.1,
                                                   (by rw [List.getElem?_set_ne
                                                         (abc_ne_zero_of_pos hnvLEq hnvEq0)]
                                                       exact (unhideBox hInvBox).2.1),
                                                   (by rw [List.getElem?_set_ne
                                                         (abc_ne_zero_of_lt (unhideBox hndBox).2.1)]
                                                       exact (unhideBox hInvBox).2.2.1),
                                                   by rw [hi1]; exact hstep.2⟩, ?_⟩
                                                rw [← haigSetEq, ← hn2lSetEq, ← hl2nSetEq]
                                                framecalc
                            · tactic =>
                                have hiEq : i.toNat = nCone.toNat :=
                                  Nat.le_antisymm hiLe (Nat.le_of_not_lt ‹¬ i.toNat < nCone.toNat›)
                                have hnvEq0 : nv.toNat = 1 + nCut := (unhideBox hBox0).1.1
                                have ⟨hnvEnd1, hnvEnd2⟩ :=
                                  abc_cut_end_eq hnvLEq hiEq hnvEq0 (haigLLen.trans haigLen)
                                have hcutCone :
                                    CutConeInv s ng nCut nCone.toNat nvL.toNat n2lL l2nL aigL :=
                                  ⟨hnvEnd1, hnvEnd2, (unhideBox hInvBox).1,
                                    (unhideBox hInvBox).2.1, (unhideBox hInvBox).2.2.1,
                                    by rw [← hiEq]; exact (unhideBox hInvBox).2.2.2⟩
                                refine (unhideBox hBox0).2.2.2.2 true nvL n2lL l2nL aigL ml2
                                  (unhideBox hInvBox).1.2.1 haigLLen
                                  (fun _ => hcutCone) (fun h => by cases h) ?_
                                rw [abc_ctx_at]
                                exact hml2))

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge

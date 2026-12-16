/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmChHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `srv_step_ch` (`Proofs.Ssl.Tls13Server.srv_step_ch`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem wpRoInd_with_mem_sch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hm : P m) (k : ∀ m', P m' → wpRoInd ro Γ Ψ Q X e m') :
    wpRoInd ro Γ Ψ Q X e m := k m hm

private theorem beU24_toNat_lt_sch {bs : List UInt8} {off : Nat} :
    (beU24 bs off).toNat < 2 ^ 24 := by
  unfold beU24
  have hb0 := (bs.getD off 0).toBitVec.isLt
  have hb1 := (bs.getD (off + 1) 0).toBitVec.isLt
  have hb2 := (bs.getD (off + 2) 0).toBitVec.isLt
  apply Nat.lt_of_lt_of_le (Nat.or_lt_two_pow _ _) (Nat.le_refl _)
  · apply Nat.or_lt_two_pow
    · rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
      have : (bs.getD off 0).toBitVec.toNat < 256 := hb0
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
      have : (bs.getD (off + 1) 0).toBitVec.toNat < 256 := hb1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_setWidth]; omega

private theorem srvWorkMem_same_dom_sch (hs : SSL_HANDSHAKE) {bs1 bs2 : List UInt8}
    (hlen : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 → bs1.length = bs2.length) :
    ∀ a1 a2, SrvWorkMem hs bs1 a1 → SrvWorkMem hs bs2 a2 → ∀ k, k ∈ a1 ↔ k ∈ a2 := by
  intro a1 a2 ha1 ha2
  unfold SrvWorkMem at ha1 ha2
  refine sep_same_dom_srv (fun x1 x2 hx1 hx2 => by
    by_cases hw : hs.work_buf = 0#64
    · rw [ite_eq_left hw] at hx1 hx2
      rw [emp_iff.mp hx1, emp_iff.mp hx2]; intro _; exact Iff.rfl
    · rw [ite_eq_right hw] at hx1 hx2
      exact region_same_dom_srv hx1 hx2)
    (fun y1 y2 hy1 hy2 => by
      unfold HsBufMem at hy1 hy2
      by_cases hh : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64
      · rw [ite_eq_left hh] at hy1 hy2
        subst hy1; subst hy2; exact at_same_dom_of_len_srv (hlen hh)
      · rw [ite_eq_right hh] at hy1 hy2
        rw [emp_iff.mp hy1, emp_iff.mp hy2]; intro _; exact Iff.rfl) ha1 ha2

private theorem same_dom_sch {ctxPtr outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {cA cB : SSL_SERVER_CTX} {hs0 : SSL_HANDSHAKE} {bsA bsB trBuf : List UInt8}
    {mR mA mB : Mem 64}
    (hlen : hs0.hs_buf ≠ 0#64 ∧ hs0.hs_buf_cap ≠ 0#64 → bsA.length = bsB.length)
    (hA : (Eq (cA.At ctxPtr) ⋆ SrvWorkMem hs0 bsA ⋆ TrBufMem hs0.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) mA)
    (hB : (Eq (cB.At ctxPtr) ⋆ SrvWorkMem hs0 bsB ⋆ TrBufMem hs0.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) mB) :
    ∀ k, k ∈ mA ↔ k ∈ mB :=
  sep_same_dom_srv (A1 := Eq (cA.At ctxPtr)) (A2 := Eq (cB.At ctxPtr))
    (B1 := SrvWorkMem hs0 bsA ⋆ (TrBufMem hs0.transcript trBuf ⋆
      ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆ (cell64 outLenPtr 0#64 ⋆ Eq mR))))
    (B2 := SrvWorkMem hs0 bsB ⋆ (TrBufMem hs0.transcript trBuf ⋆
      ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆ (cell64 outLenPtr 0#64 ⋆ Eq mR))))
    (fun _ _ h1 h2 => by
      subst h1; subst h2; exact at_same_dom_of_len_srv (by simp [SSL_SERVER_CTX.toBytes_length]))
    (fun _ _ h1 h2 => sep_same_dom_srv (srvWorkMem_same_dom_sch hs0 hlen)
      (fun _ _ h1 h2 => sep_same_dom_srv (trBufMem_same_dom_srv rfl fun _ => rfl)
        (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ ha hb => by
            by_cases h0 : outPtr = 0#64
            · rw [ite_eq_left h0] at ha hb
              rw [emp_iff.mp ha, emp_iff.mp hb]; exact fun _ => Iff.rfl
            · rw [ite_eq_right h0] at ha hb; exact region_same_dom_srv ha hb)
          (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ h1 h2 => by
              subst h1; subst h2; intro _; exact Iff.rfl)
            eq_same_dom_srv h1 h2) h1 h2) h1 h2) h1 h2)
    (by fperm hA) (by fperm hB)

private theorem srvOutSliceMem_empty_sch {outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr 0#64 ⋆ F) m) :
    (SrvOutSliceMem outPtr outLenPtr outCap [] ⋆ F) m := by
  unfold SrvOutSliceMem
  by_cases h0 : outPtr = 0#64
  · rw [ite_eq_left h0] at hm ⊢; fperm hm
  · rw [ite_eq_right h0] at hm ⊢
    simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
    rw [show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr]
    fperm hm

private theorem list_take_getD_eq {bs : List UInt8} {n i : Nat} (hi : i < n) :
    (bs.take n).getD i 0 = bs.getD i 0 := by
  simp only [List.getD, List.getElem?_take, hi, ↓reduceIte]

private theorem beU24_take_eq {bs : List UInt8} {n : Nat} (h4 : 4 ≤ n) :
    beU24 (bs.take n) 1 = beU24 bs 1 := by
  unfold beU24
  rw [list_take_getD_eq (by omega), list_take_getD_eq (by omega), list_take_getD_eq (by omega)]

private theorem srvCtxMatchesPure_failClosed_sch {ro : RoState} {ctxPtr : BitVec 64}
    {ctxCur : SSL_SERVER_CTX} {hsBufBs trBuf trBuf' : List UInt8}
    {stCur : SrvPureState} (alert : BitVec 32)
    (hDead : stCur.dead = false)
    (hM : SrvCtxMatchesPure ro ctxPtr ctxCur hsBufBs trBuf stCur)
    (hTrL : ctxCur.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) :
    SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctxCur alert) hsBufBs trBuf'
      (srvFailPure stCur alert) := by
  rcases hM with ⟨_, hSendCcs, _, _, _, hInHs, hIsSrv, hHrr, hFinV, hCcs, hCid, hGrp, hHL, hKL,
    hSidL, hSid, hRand, _, _, _, _, _, _, _, _, hEmp, hWarn, hConsec, hPeerAl, _, hUnp, hHsEn,
    hHsBuf, hWcap, hWlim, _, _, _, _, hTrWf0, _, _⟩
  have hTrWf := hTrWf0 hDead
  refine ⟨rfl, hSendCcs, rfl, rfl, (by decide : decide (1#8 ≠ 0#8) = true), hInHs, hIsSrv, hHrr,
    hFinV, hCcs, hCid, hGrp, hHL,
    hKL, hSidL, hSid, hRand, c0ArrToByteList_zero 32, c0ArrToByteList_zero 32,
    c0ArrToByteList_zero 65, c0ArrToByteList_zero 32, c0ArrToByteList_zero 65,
    c0ArrToByteList_zero 32, (fun _ h => by cases h), (fun _ h => by cases h),
    hEmp, hWarn, hConsec, hPeerAl, rfl, hUnp, hHsEn, hHsBuf, hWcap, hWlim,
    rfl, (fun _ _ _ h => by cases h), rfl, (fun _ _ _ h => by cases h),
    (fun h => by cases h), (fun _ => ⟨?_, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩),
    (fun ⟨_, h⟩ => by cases h)⟩
  unfold TrBufWf; dsimp only [srvCtxFailClosed, hsFailClosed,
    SSL_SERVER_CTX.set_srv_state, SSL_SERVER_CTX.set_hs]
  by_cases hb0 : ctxCur.hs.transcript.buffer = 0#64
  · left; exact hb0
  · right
    rcases hTrWf.2.1 with h0 | ⟨hcap, _, hmax⟩
    · exact absurd h0 hb0
    · refine ⟨hcap.trans (by rw [hTrL hb0]), Nat.zero_le _, ?_⟩
      rw [hTrL hb0]; exact hmax

private theorem srvCtxMatchesPure_set_empty_sch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState} (c1 : BitVec 8)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    SrvCtxMatchesPure ro ctxPtr (ctx.set_hs_empty_record_count c1) hsBufBs trBuf
      { st with emptyRecCount := c1 } := by
  rcases hM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, _, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, rfl, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41⟩

private theorem srvCtxMatchesPure_clr_sch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    let ctx2 := ((ctx.set_hs_empty_record_count 0#8).set_hs_warning_alert_count
      0#8).set_hs_consec_ccs_count 0#8
    SrvCtxMatchesPure ro ctxPtr ctx2 hsBufBs trBuf
      { st with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 } := by
  rcases hM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, _, _, _, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, rfl, rfl, rfl, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41⟩

private theorem srvCtxMatchesPure_hsbuf_sch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx2 : SSL_SERVER_CTX} {hsBufBs hsBufBs' trBuf buf' : List UInt8}
    {stClr : SrvPureState} (len' : BitVec 64) (unp' : BitVec 8)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx2 hsBufBs trBuf stClr)
    (hHsBuf' : stClr.hsBufEnabled = true →
      hsBufBs'.length = ctx2.hs.hs_buf_cap.toNat ∧ ctx2.hs.hs_buf_cap.toNat = stClr.hsBufCap ∧
      len'.toNat = buf'.length ∧ buf'.length ≤ stClr.hsBufCap ∧
      hsBufBs'.take buf'.length = buf') :
    SrvCtxMatchesPure ro ctxPtr
      ((ctx2.set_hs_hs_buf_len len').set_hs_hs_has_unprocessed unp') hsBufBs' trBuf
      { stClr with hsBuf := buf', hsHasUnprocessed := decide (unp' ≠ 0#8) } := by
  rcases hM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, h31, _, h33, h34, h35, h36,
    h37, h38, h39, h40, h41⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, rfl, h31, hHsBuf', h33, h34, h35, h36, h37,
    h38, h39, h40, h41⟩

private theorem srvCtxMatchesPure_hsbuf_len_sch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx2 : SSL_SERVER_CTX} {hsBufBs hsBufBs' trBuf buf' : List UInt8}
    {stClr : SrvPureState} (len' : BitVec 64)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx2 hsBufBs trBuf stClr)
    (hHsBuf' : stClr.hsBufEnabled = true →
      hsBufBs'.length = ctx2.hs.hs_buf_cap.toNat ∧ ctx2.hs.hs_buf_cap.toNat = stClr.hsBufCap ∧
      len'.toNat = buf'.length ∧ buf'.length ≤ stClr.hsBufCap ∧
      hsBufBs'.take buf'.length = buf') :
    SrvCtxMatchesPure ro ctxPtr (ctx2.set_hs_hs_buf_len len') hsBufBs' trBuf
      { stClr with hsBuf := buf' } := by
  rcases hM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, _, h33, h34, h35, h36,
    h37, h38, h39, h40, h41⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, hHsBuf', h33, h34, h35, h36, h37,
    h38, h39, h40, h41⟩

private theorem srv_step_fail_other (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    {ctxPtr outPtr outLenPtr : BitVec 64} {outCap : Nat} {alert : BitVec 32}
    {ctx ctxCur : SSL_SERVER_CTX} {stCur : SrvPureState} {res : SrvStepRes}
    {hsBufBs' trBuf : List UInt8} {R : Mem 64 → Prop} {m mR : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hCtxNN : ctxPtr ≠ 0#64) (hAlertNeg : (-alert).toInt < 0)
    (hResEq : res = ⟨-alert, srvFailPure stCur alert, []⟩)
    (hDead : stCur.dead = false) (hBufP : SrvCtxBufPreserved ctxCur ctx)
    (hTrEq : ctxCur.hs.transcript = ctx.hs.transcript)
    (hMatchCur : SrvCtxMatchesPure ro ctxPtr ctxCur hsBufBs' trBuf stCur)
    (hTrWf : TrBufWf ctx.hs.transcript trBuf)
    (hVtab : HsAeadVtablesRo ro m ctxCur.hs) (hDisj : m.inter ro.mem = ∅) (hmR : R mR)
    (hm : (Eq (ctxCur.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m)
    (hQ : ∀ (ctx' : SSL_SERVER_CTX) (hsBufBsOut trBuf' : List UInt8) (outLen' : BitVec 64) m',
      SrvCtxBufPreserved ctx' ctx → m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
      SrvCtxMatchesPure ro ctxPtr ctx' hsBufBsOut trBuf' res.st →
      (res.rc = 1#32 ∨ res.rc = 2#32 →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m') ∧
      (res.rc.toInt < 0 →
        (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i32]) (bs := [i32]) "fsm_fail"
        (Arg.var ctxPtr, Arg.imm alert, ()) fun r => .ret (Arg.var r.fst, ())) m := by
  exact fsm_fail_call_fch hFail (ctx := ctxCur) (trBuf := trBuf)
    (R := SrvWorkMem ctx.hs hsBufBs' ⋆ (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr 0#64 ⋆ Eq mR)
    hCtxNN (hTrEq ▸ hTrWf) hVtab hDisj (by rw [hTrEq]; fperm hm) fun trBuf' m' hDisj' hTrL hm' => by
      rw [hTrEq] at hm'
      have hBufTot := srvCtxBufPreserved_trans (srvCtxFailClosed_bufPreserved ctxCur alert).1 hBufP
      have hVtF : HsAeadVtablesRo ro m' (srvCtxFailClosed ctxCur alert).hs :=
        ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
      have hMatchF := srvCtxMatchesPure_failClosed_sch alert hDead hMatchCur hTrL
      have hQ' := hQ (srvCtxFailClosed ctxCur alert) hsBufBs' trBuf' 0#64 m' hBufTot hDisj' hVtF
      rw [hResEq] at hQ'
      refine (hQ' hMatchF).2 hAlertNeg (fun _ => Nat.zero_le _) (fun _ => rfl) ?_
      obtain ⟨ma, mb, hu, hd, hma, rfl⟩ := sep_iff.mp (by fperm hm' :
        ((Eq ((srvCtxFailClosed ctxCur alert).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
          TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64) ⋆
          Eq mR) m')
      have h2 := sep_iff.mpr ⟨ma, mR, hu, hd, hma, hmR⟩; fperm h2

private theorem srv_step_memcpy_hsbuf (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    {ctxPtr inPtr srcArg recBody outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {ctx ctx2 : SSL_SERVER_CTX} {recBs hsBufBs trBuf : List UInt8} {m mR : Mem 64}
    {Q : Post [i32]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i32]}
    (hSrcArg : srcArg = inPtr + 5#64)
    (hBufNN : ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64)
    (hRecL : recBs.length = 5 + recBody.toNat) (hRecMax : recBody.toNat + 32 < 2 ^ 64)
    (hHsL : hsBufBs.length = ctx.hs.hs_buf_cap.toNat)
    (hCapMax : ctx.hs.hs_buf_cap.toNat + 32 < 2 ^ 64)
    (hFit : ctx.hs.hs_buf_len.toNat + recBody.toNat ≤ ctx.hs.hs_buf_cap.toNat)
    (hInTr : TrFrameBytesReadable ro m (Eq mR) inPtr recBs)
    (hNull : tlsBothNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m)
    (hk : ∀ (hsBufBs' : List UInt8) (m' : Mem 64),
      hsBufBs'.length = ctx.hs.hs_buf_cap.toNat →
      hsBufBs'.take (ctx.hs.hs_buf_len.toNat + recBody.toNat) =
        hsBufBs.take ctx.hs.hs_buf_len.toNat ++ recBs.drop 5 →
      m'.inter ro.mem = ∅ → tlsBothNullReserved ro m' →
      (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
        (Arg.var (ctx.hs.hs_buf + ctx.hs.hs_buf_len), Arg.var srcArg, Arg.var recBody, ())
        k) m := by
  rw [hSrcArg]
  let OutReg : Mem 64 → Prop := if outPtr = 0#64 then emp else region outPtr outCap
  let bodyBs := recBs.drop 5
  have hBodyL : bodyBs.length = recBody.toNat := by
    dsimp only [bodyBs]; rw [List.length_drop]; omega
  let hsBufBs' := hsBufBs.take ctx.hs.hs_buf_len.toNat ++ bodyBs ++
    hsBufBs.drop (ctx.hs.hs_buf_len.toNat + recBody.toNat)
  have hNewL : hsBufBs'.length = ctx.hs.hs_buf_cap.toNat := by
    dsimp only [hsBufBs']; rw [List.length_append, List.length_append, List.length_take,
      hBodyL, List.length_drop, hHsL]; omega
  have hTakeNew : hsBufBs'.take (ctx.hs.hs_buf_len.toNat + recBody.toNat) =
      hsBufBs.take ctx.hs.hs_buf_len.toNat ++ recBs.drop 5 := by
    dsimp only [hsBufBs', bodyBs]
    have hl : (hsBufBs.take ctx.hs.hs_buf_len.toNat ++ recBs.drop 5).length =
        ctx.hs.hs_buf_len.toNat + recBody.toNat := by
      rw [List.length_append, List.length_take, List.length_drop]; omega
    rw [← hl, List.take_left]
  let off := ctx.hs.hs_buf_len.toNat
  let workPart := if ctx.hs.work_buf = 0#64 then emp else region ctx.hs.work_buf (srvWlim ctx.hs)
  have hUnf : SrvWorkMem ctx.hs hsBufBs = (workPart ⋆ Eq (hsBufBs.At ctx.hs.hs_buf)) := by
    unfold SrvWorkMem HsBufMem; rw [ite_eq_left hBufNN]
  have hUnf' : SrvWorkMem ctx.hs hsBufBs' = (workPart ⋆ Eq (hsBufBs'.At ctx.hs.hs_buf)) := by
    unfold SrvWorkMem HsBufMem; rw [ite_eq_left hBufNN]
  have hmU : (Eq (hsBufBs.At ctx.hs.hs_buf) ⋆ (Eq (ctx2.At ctxPtr) ⋆ workPart ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
      Eq mR)) m := by rw [hUnf] at hm; dsimp only [OutReg]; fperm hm
  have hFoc := sep_slice_focus ctx.hs.hs_buf hsBufBs ctx.hs.hs_buf_cap.toNat off recBody.toNat
    (Eq (ctx2.At ctxPtr) ⋆ workPart ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
      cell64 outLenPtr 0#64 ⋆ Eq mR) m hHsL (by omega) (by omega) hmU
  have hoffBv : BitVec.ofNat 64 off = ctx.hs.hs_buf_len := by
    apply BitVec.eq_of_toNat_eq; simp [off]
  rw [hoffBv] at hFoc
  let Rcp : Mem 64 → Prop :=
    (Eq ((hsBufBs.take off).At ctx.hs.hs_buf) ⋆
      Eq ((hsBufBs.drop (off + recBody.toNat)).At
        (ctx.hs.hs_buf + ctx.hs.hs_buf_len + BitVec.ofNat 64 recBody.toNat)) ⋆
      Eq (ctx2.At ctxPtr) ⋆ workPart ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      OutReg ⋆ cell64 outLenPtr 0#64) ⋆ Eq mR
  have hBodyBr : BytesReadableDisj ro Rcp m (inPtr + 5#64) bodyBs := by
    have h1 := trFrame_slice_fch (off := 5) (n := recBody.toNat) (by omega) (by omega) hInTr
    have htk : (recBs.drop 5).take recBody.toNat = bodyBs :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [htk] at h1
    exact trFrame_to_bytesReadableDisj_fch (trFrame_weaken_frame_fch h1)
  have hSliceL : ((hsBufBs.drop off).take recBody.toNat).length = recBody.toNat := by
    rw [List.length_take, List.length_drop, hHsL]; omega
  refine ⟨fun _ m' => (Eq (bodyBs.At (ctx.hs.hs_buf + ctx.hs.hs_buf_len)) ⋆ Rcp) m', X,
    hMemcpy _ m _ X ?_, fun ⟨⟩ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
  · dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
    refine Or.inr (Or.inr ⟨bodyBs, Rcp, hBodyL, ?_, hBodyBr, fun m' hm' => hm'⟩)
    have h1 : (Eq (((hsBufBs.drop off).take recBody.toNat).At
        (ctx.hs.hs_buf + ctx.hs.hs_buf_len)) ⋆ Rcp) m := by dsimp only [Rcp]; fperm hFoc
    obtain ⟨m1, m2, hu, hd, h1', h2'⟩ := sep_iff.mp h1
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨_, hSliceL, h1'.symm⟩, h2'⟩
  · have hRep := sep_slice_repack ctx.hs.hs_buf hsBufBs bodyBs hsBufBs' ctx.hs.hs_buf_cap.toNat
      off recBody.toNat (Eq (ctx2.At ctxPtr) ⋆ workPart ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m' hHsL hBodyL (by omega)
      (by omega) rfl (by
        rw [hoffBv]; dsimp only [Rcp] at hm'; fperm hm')
    have hmFin : (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
        Eq mR) m' := by rw [hUnf']; fperm hRep
    have hdom := same_dom_sch (fun _ => hHsL.trans hNewL.symm) hm hmFin
    exact hk hsBufBs' m' hNewL hTakeNew (mem_inter_ro_of_same_dom_srv hdom hDisj)
      (nullReserved_of_same_dom_srv hdom hNull) hmFin

private theorem srv_step_dispatch_call (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDispatch : Γ.Has "srv_dispatch_ch" (srvDispatchChSpec ro))
    {ctxPtr chPtr chTotal outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {ctx ctxCur : SSL_SERVER_CTX} {stCur : SrvPureState} {res : SrvStepRes}
    {chBs certDer hsBufBs' trBuf : List UInt8} {R : Mem 64 → Prop} {m mR : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hEnv : SrvCtxEnvOk ro ctxPtr ctxCur stCur certDer hsBufBs' trBuf m)
    (hChL : chBs.length = chTotal.toNat) (hChGe4 : 4 ≤ chBs.length)
    (hChMax : chBs.length + 16 < 2 ^ 64)
    (hPre : SrvPlainChPre stCur chBs.length certDer.length)
    (hOutLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hBufP : SrvCtxBufPreserved ctxCur ctx)
    (hResEq : res = srvDispatchChPure stCur certDer (c0ArrToByteList ctx.cred.priv_seed) chBs
      (decide (outPtr ≠ 0#64)))
    (hChSrc : (ctxCur.hs.hs_buf ≠ 0#64 ∧ ctxCur.hs.hs_buf_cap ≠ 0#64 ∧ chPtr = ctxCur.hs.hs_buf ∧
        chBs = hsBufBs'.take chTotal.toNat ∧ chTotal.toNat ≤ hsBufBs'.length ∧
        hsBufBs'.length < 2 ^ 64) ∨
      TrFrameBytesReadable ro m (Eq mR) chPtr chBs)
    (hCertBr : BytesReadableDisj ro (Eq mR) m ctxCur.cred.cert_der certDer)
    (hDisj : m.inter ro.mem = ∅) (hmR : R mR)
    (hm : (Eq (ctxCur.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m)
    (hQ : ∀ (ctx' : SSL_SERVER_CTX) (hsBufBsOut trBuf' : List UInt8) (outLen' : BitVec 64) m',
      SrvCtxBufPreserved ctx' ctx → m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
      SrvCtxMatchesPure ro ctxPtr ctx' hsBufBsOut trBuf' res.st →
      (res.rc = 1#32 ∨ res.rc = 2#32 →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m') ∧
      (res.rc.toInt < 0 →
        (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i32]) "srv_dispatch_ch"
        (Arg.var ctxPtr, Arg.var chPtr, Arg.var chTotal, Arg.var outPtr, Arg.var outLenPtr, ())
        fun r => .ret (Arg.var r.fst, ())) m := by
  have hwkEq : SrvWorkMem ctxCur.hs hsBufBs' = SrvWorkMem ctx.hs hsBufBs' := by
    unfold SrvWorkMem HsBufMem srvWlim
    rw [hBufP.1.2.2.2.1, hBufP.1.2.2.2.2.1, hBufP.1.2.2.2.2.2.1, hBufP.1.2.2.2.2.2.2.1]
  have htbEq : ∀ tb, TrBufMem ctxCur.hs.transcript tb = TrBufMem ctx.hs.transcript tb := by
    intro tb; unfold TrBufMem; rw [hBufP.1.2.2.2.2.2.2.2.1]
  have hCredEq : ctxCur.cred = ctx.cred := hBufP.2
  refine ⟨Q, X, hDispatch _ m Q X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
  dsimp only [srvDispatchChSpec, vals, Arg.val]
  refine ⟨ctxCur, stCur, chBs, certDer, hsBufBs', trBuf, outCap, Eq mR, hEnv, hChL, hChGe4, hChMax,
    hPre, hOutLenNN, hOutCap, by rw [hwkEq, htbEq]; exact hm, hChSrc, hCertBr, hDisj, ?_⟩
  intro ctx' trBuf' outLen' m' hBuf2 _ hDisj' hVt' hMatch'
  rw [hCredEq, ← hResEq] at hMatch' ⊢
  have hQ' := hQ ctx' hsBufBs' trBuf' outLen' m' (srvCtxBufPreserved_trans hBuf2 hBufP)
    hDisj' hVt' hMatch'
  constructor
  · intro h1 hm'
    rw [hwkEq, htbEq] at hm'
    rw [← h1]; refine hQ'.1 (Or.inl h1) ?_
    obtain ⟨ma, mb, hu, hd, hma, rfl⟩ := sep_iff.mp (by fperm hm' :
      ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
        SrvOutSliceMem outPtr outLenPtr outCap res.outBs) ⋆ Eq mR) m')
    have h2 := sep_iff.mpr ⟨ma, mR, hu, hd, hma, hmR⟩; fperm h2
  · intro hNeg hLe hZ hm'
    rw [hwkEq, htbEq] at hm'
    refine hQ'.2 hNeg hLe hZ ?_
    obtain ⟨ma, mb, hu, hd, hma, rfl⟩ := sep_iff.mp (by fperm hm' :
      ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr outLen') ⋆ Eq mR) m')
    have h2 := sep_iff.mpr ⟨ma, mR, hu, hd, hma, hmR⟩; fperm h2

private theorem srvCtxMatchesPure_proj_sch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (hDead : st.dead = false) (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    ctx.hs.empty_record_count = st.emptyRecCount ∧
    decide (ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64) = st.hsBufEnabled ∧
    (st.hsBufEnabled = true →
      hsBufBs.length = ctx.hs.hs_buf_cap.toNat ∧ ctx.hs.hs_buf_cap.toNat = st.hsBufCap ∧
      ctx.hs.hs_buf_len.toNat = st.hsBuf.length ∧ st.hsBuf.length ≤ st.hsBufCap ∧
      hsBufBs.take st.hsBuf.length = st.hsBuf) ∧
    SrvTrWf ro ctxPtr ctx.hs st.bt st.btCid? trBuf := by
  rcases hM with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hEmp, _, _, _, _, _, hEn, hHB, _, _, _, _, _, _, hTrWf0, _, _⟩
  exact ⟨hEmp, hEn, hHB, hTrWf0 hDead⟩

private theorem srvPlainChPre_mono_sch {st : SrvPureState} {n1 n2 certLen : Nat}
    (hle : n1 ≤ n2) (h : SrvPlainChPre st n2 certLen) : SrvPlainChPre st n1 certLen := by
  refine ⟨h.1, h.2.1, fun c hmd => ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have h1 := h.2.2.1 c hmd; omega

private theorem srv_step_ret2 {ro : RoState} {ctxPtr outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {ctx ctxCur : SSL_SERVER_CTX} {stCur : SrvPureState} {res : SrvStepRes}
    {hsBufBs' trBuf : List UInt8} {R : Mem 64 → Prop} {m mR mCur : Mem 64} {Q : Post [i32]}
    (hVtab : HsAeadVtablesRo ro m ctx.hs) (hmR : R mR)
    (hResEq : res = ⟨2#32, stCur, []⟩) (hBP : SrvCtxBufPreserved ctxCur ctx)
    (hRa : ctxCur.hs.read_aead = ctx.hs.read_aead)
    (hWa : ctxCur.hs.write_aead = ctx.hs.write_aead)
    (hMCur : SrvCtxMatchesPure ro ctxPtr ctxCur hsBufBs' trBuf stCur)
    (hDj : mCur.inter ro.mem = ∅)
    (hmC : (Eq (ctxCur.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) mCur)
    (hRest : ∀ (ctx' : SSL_SERVER_CTX) (hsBufBsOut trBuf' : List UInt8) (outLen' : BitVec 64) m',
      SrvCtxBufPreserved ctx' ctx → m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
      SrvCtxMatchesPure ro ctxPtr ctx' hsBufBsOut trBuf' res.st →
      (res.rc = 1#32 ∨ res.rc = 2#32 →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m') ∧
      (res.rc.toInt < 0 →
        (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')) :
    Q (2#32, ()) mCur := by
  have hQ' := hRest ctxCur hsBufBs' trBuf 0#64 mCur hBP hDj
    (hsAeadVtablesRo_of_same_aead hVtab hRa hWa hDj)
  rw [hResEq] at hQ'
  obtain ⟨ma, mb, hu, hd, hma, rfl⟩ := sep_iff.mp (by fperm hmC :
    ((Eq (ctxCur.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64) ⋆
      Eq mR) mCur)
  have h1 := sep_iff.mpr ⟨ma, mR, hu, hd, hma, hmR⟩
  have h2 := srvOutSliceMem_empty_sch (outPtr := outPtr) (outLenPtr := outLenPtr) (outCap := outCap)
    (F := Eq (ctxCur.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆ R) (by fperm h1)
  exact (hQ' hMCur).1 (Or.inr rfl) (by fperm h2)

private theorem srv_step_direct_disp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDispatch : Γ.Has "srv_dispatch_ch" (srvDispatchChSpec ro))
    {ctxPtr inPtr recBody outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {ctx : SSL_SERVER_CTX} {st : SrvPureState} {res : SrvStepRes}
    {recBs certDer hsBufBs trBuf : List UInt8} {R : Mem 64 → Prop} {m mR m2 : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hEnv : SrvCtxEnvOk ro ctxPtr ctx st certDer hsBufBs trBuf m)
    (hRecL : recBs.length = 5 + recBody.toNat) (hRecMax : recBody.toNat + 32 < 2 ^ 64)
    (hGe4 : 4 ≤ recBody.toNat)
    (hPre : SrvPlainChPre st (max recBody.toNat st.hsBufCap) certDer.length)
    (hOutLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hResDisp : res = srvDispatchChPure
      { st with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
      certDer (c0ArrToByteList ctx.cred.priv_seed) (recBs.drop 5) (decide (outPtr ≠ 0#64)))
    (hInTrEq : TrFrameBytesReadable ro m (Eq mR) inPtr recBs)
    (hCertBrEq : BytesReadableDisj ro (Eq mR) m ctx.cred.cert_der certDer)
    (hmEq : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m)
    (hm2 : (Eq ((((ctx.set_hs_empty_record_count 0#8).set_hs_warning_alert_count
        0#8).set_hs_consec_ccs_count 0#8).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m2)
    (hDisj2 : m2.inter ro.mem = ∅) (hmR : R mR)
    (hRest : ∀ (ctx' : SSL_SERVER_CTX) (hsBufBsOut trBuf' : List UInt8) (outLen' : BitVec 64) m',
      SrvCtxBufPreserved ctx' ctx → m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
      SrvCtxMatchesPure ro ctxPtr ctx' hsBufBsOut trBuf' res.st →
      (res.rc = 1#32 ∨ res.rc = 2#32 →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m') ∧
      (res.rc.toInt < 0 →
        (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i32]) "srv_dispatch_ch"
        (Arg.var ctxPtr, Arg.var (inPtr + BitVec.signExtend 64 5#32), Arg.var recBody,
          Arg.var outPtr, Arg.var outLenPtr, ())
        fun r => .ret (Arg.var r.fst, ())) m2 := by
  have ⟨hCtxV, hVtab, hNullRes, hStDead, hMatch, hMethRo, hEvpMd, hEvpAead, hHrrRo,
    hCertL, hCertMax, hWork, hHsCapMax⟩ := hEnv
  let ctx2 := ((ctx.set_hs_empty_record_count 0#8).set_hs_warning_alert_count
    0#8).set_hs_consec_ccs_count 0#8
  let stClr : SrvPureState :=
    { st with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
  have hdom2 := same_dom_sch (fun _ => rfl) hmEq hm2
  have hNull2 := nullReserved_of_same_dom_srv hdom2 hNullRes
  let chBs := recBs.drop 5
  have hChL : chBs.length = recBody.toNat := by dsimp only [chBs]; rw [List.length_drop]; omega
  have hChTr : TrFrameBytesReadable ro m2 (Eq mR) (inPtr + 5#64) chBs := by
    have h1 := trFrame_slice_fch (off := 5) (n := recBody.toNat) (by omega) (by omega) hInTrEq
    have htk : (recBs.drop 5).take recBody.toNat = chBs :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rwa [htk] at h1
  have hEnv2 : SrvCtxEnvOk ro ctxPtr ctx2 stClr certDer hsBufBs trBuf m2 :=
    ⟨hCtxV, hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisj2, hNull2, hStDead,
      srvCtxMatchesPure_clr_sch hMatch, hMethRo, hEvpMd, hEvpAead, hHrrRo,
      hCertL, hCertMax, hWork, hHsCapMax⟩
  rw [show BitVec.signExtend 64 5#32 = 5#64 by decide]
  exact srv_step_dispatch_call ro Γ Ψ hDispatch (ctxCur := ctx2) (res := res) hEnv2
    hChL (by omega) (by omega)
    (srvPlainChPre_mono_sch (by have := Nat.le_max_left recBody.toNat st.hsBufCap; omega) hPre)
    hOutLenNN hOutCap (srvCtxBufPreserved_refl ctx) hResDisp (Or.inr hChTr)
    (bytesReadableDisj_mono_m hCertBrEq fun _ => hDisj2) hDisj2 hmR hm2 hRest

private theorem srv_step_hsbuf_disp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDispatch : Γ.Has "srv_dispatch_ch" (srvDispatchChSpec ro))
    {ctxPtr outPtr outLenPtr recBody newLen : BitVec 64} {outCap : Nat}
    {ctx : SSL_SERVER_CTX} {st : SrvPureState} {res : SrvStepRes}
    {certDer hsBufBs hsBufBs' trBuf buf1 : List UInt8} {R : Mem 64 → Prop} {m mR m4 m5 : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hEnv : SrvCtxEnvOk ro ctxPtr ctx st certDer hsBufBs trBuf m)
    (hUseBuf : ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64)
    (hNewL : hsBufBs'.length = ctx.hs.hs_buf_cap.toNat)
    (hCapEq : ctx.hs.hs_buf_cap.toNat = st.hsBufCap)
    (hCapMax : ctx.hs.hs_buf_cap.toNat + 32 < 2 ^ 64)
    (hBuf1L : buf1.length = newLen.toNat) (hGe4 : 4 ≤ newLen.toNat)
    (hBuf1Eq : hsBufBs'.take newLen.toNat = buf1) (hFit : newLen.toNat ≤ ctx.hs.hs_buf_cap.toNat)
    (hPre : SrvPlainChPre st (max recBody.toNat st.hsBufCap) certDer.length)
    (hOutLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hResDisp : res = srvDispatchChPure
      { st with
        emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8,
        hsBuf := [], hsHasUnprocessed := false }
      certDer (c0ArrToByteList ctx.cred.priv_seed) buf1 (decide (outPtr ≠ 0#64)))
    (hCertBrEq : BytesReadableDisj ro (Eq mR) m ctx.cred.cert_der certDer)
    (hNull4 : tlsBothNullReserved ro m4)
    (hm4 : (Eq (((((ctx.set_hs_empty_record_count 0#8).set_hs_warning_alert_count
        0#8).set_hs_consec_ccs_count 0#8).set_hs_hs_buf_len newLen).At ctxPtr) ⋆
        SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m4)
    (hm5 : (Eq (((((((ctx.set_hs_empty_record_count 0#8).set_hs_warning_alert_count
        0#8).set_hs_consec_ccs_count 0#8).set_hs_hs_buf_len newLen).set_hs_hs_buf_len
        0#64).set_hs_hs_has_unprocessed 0#8).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m5)
    (hDisj5 : m5.inter ro.mem = ∅) (hmR : R mR)
    (hRest : ∀ (ctx' : SSL_SERVER_CTX) (hsBufBsOut trBuf' : List UInt8) (outLen' : BitVec 64) m',
      SrvCtxBufPreserved ctx' ctx → m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
      SrvCtxMatchesPure ro ctxPtr ctx' hsBufBsOut trBuf' res.st →
      (res.rc = 1#32 ∨ res.rc = 2#32 →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m') ∧
      (res.rc.toInt < 0 →
        (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBsOut ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i32]) "srv_dispatch_ch"
        (Arg.var ctxPtr, Arg.var ctx.hs.hs_buf, Arg.var newLen, Arg.var outPtr,
          Arg.var outLenPtr, ())
        fun r => .ret (Arg.var r.fst, ())) m5 := by
  obtain ⟨hCtxV, hVtab, _, hStDead, hMatch, hMethRo, hEvpMd, hEvpAead, hHrrRo,
    hCertL, hCertMax, hWork, hHsCapMax⟩ := hEnv
  let ctx2 := ((ctx.set_hs_empty_record_count 0#8).set_hs_warning_alert_count
    0#8).set_hs_consec_ccs_count 0#8
  let ctx4 := ((ctx2.set_hs_hs_buf_len newLen).set_hs_hs_buf_len 0#64).set_hs_hs_has_unprocessed 0#8
  have hCtx4Eq : ctx4 = (ctx2.set_hs_hs_buf_len 0#64).set_hs_hs_has_unprocessed 0#8 := by
    cases ctx; rename_i hs _ _ _ _ _ _ _; cases hs; rfl
  have hdom5 := same_dom_sch (fun _ => rfl) hm4 hm5
  have hNull5 := nullReserved_of_same_dom_srv hdom5 hNull4
  have hM4 : SrvCtxMatchesPure ro ctxPtr ctx4 hsBufBs' trBuf
      { st with
        emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8,
        hsBuf := [], hsHasUnprocessed := false } := by
    have h := srvCtxMatchesPure_hsbuf_sch (hsBufBs' := hsBufBs') (buf' := []) 0#64 0#8
      (srvCtxMatchesPure_clr_sch hMatch) (fun _ => ⟨hNewL, hCapEq, rfl, Nat.zero_le _, rfl⟩)
    simpa [hCtx4Eq] using h
  have hEnv4 : SrvCtxEnvOk ro ctxPtr ctx4
      { st with
        emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8,
        hsBuf := [], hsHasUnprocessed := false } certDer hsBufBs' trBuf m5 :=
    ⟨hCtxV, hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisj5, hNull5, hStDead, hM4,
      hMethRo, hEvpMd, hEvpAead, hHrrRo, hCertL, hCertMax, hWork, hHsCapMax⟩
  exact srv_step_dispatch_call ro Γ Ψ hDispatch (ctxCur := ctx4) (res := res) (chBs := buf1) hEnv4
    hBuf1L (by rw [hBuf1L]; exact hGe4) (by omega)
    (srvPlainChPre_mono_sch (by have := Nat.le_max_right recBody.toNat st.hsBufCap; omega) hPre)
    hOutLenNN hOutCap (srvCtxBufPreserved_refl ctx) hResDisp
    (Or.inl ⟨hUseBuf.1, hUseBuf.2, rfl, hBuf1Eq.symm, by rw [hNewL]; exact hFit, by omega⟩)
    (bytesReadableDisj_mono_m hCertBrEq fun _ => hDisj5) hDisj5 hmR hm5 hRest

private theorem bv8_inc_u32_sch (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x + 1#32) = x + 1#8 := by
  apply BitVec.eq_of_toNat_eq
  have hlt := x.isLt
  simp [BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]

private theorem load_byte0_readable_sch {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hpos : 0 < bs.length) (hmax : bs.length < 2 ^ 64)
    (hbr : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 p = some (bs.getD 0 0).toBitVec := by
  have h := load_byte_readable (off := 0) hpos hmax hbr
  simp only [BitVec.add_zero] at h
  have hg : bs.getD 0 0 = bs[0]'hpos := by
    simp [List.getD, List.getElem?_eq_getElem hpos]
  rwa [hg]

private theorem u8_zext32_ne_sch {b k : UInt8} (hne : b ≠ k) :
    BitVec.setWidth 32 b.toBitVec ≠ BitVec.setWidth 32 k.toBitVec := by
  intro h1; apply hne
  have hn := congrArg BitVec.toNat h1
  rw [bv_zext_toNat (by decide), bv_zext_toNat (by decide)] at hn
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)

set_option maxHeartbeats 400000 in
public theorem srv_step_ch_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU24 : Γ.Has "fsm_u24" (fsmU24Spec ro))
    (hDispatch : Γ.Has "srv_dispatch_ch" (srvDispatchChSpec ro)) :
    ∀ xs m Q X, srvStepChSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_step_ch_body xs m Q X := by
  rintro ⟨ctxPtr, inPtr, recBody, outPtr, outLenPtr, ⟨⟩⟩ m Q X
    ⟨ctx, st, recBs, certDer, hsBufBs, trBuf, outCap, R, hEnv, hRecL, hRecMax, hPre,
      hOutLenNN, hOutCap, hm0, hInTr0, hCertBr0, hDisj, hRest⟩
  have ⟨hCtxV, hVtab, hNullRes, hStDead, hMatch, hMethRo, hEvpMd, hEvpAead, hHrrRo,
    hCertL, hCertMax, hWork, hHsCapMax⟩ := hEnv
  obtain ⟨hEmpEq, hHsEnEq, hHsBufSpec, hTrWf⟩ := srvCtxMatchesPure_proj_sch hStDead hMatch
  let OutReg : Mem 64 → Prop := if outPtr = 0#64 then emp else region outPtr outCap
  let res := srvStepChPure st certDer (c0ArrToByteList ctx.cred.priv_seed) recBs
    (decide (outPtr ≠ 0#64))
  obtain ⟨mCore, mR, hu0, hd0, hmCore, hmR⟩ := sep_iff.mp (by dsimp only [OutReg]; fperm hm0 :
    ((Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      OutReg ⋆ cell64 outLenPtr 0#64) ⋆ R) m)
  have hmEq : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m := by
    have h := sep_iff.mpr ⟨mCore, mR, hu0, hd0, hmCore, rfl⟩; fperm h
  clear hm0 hmCore hu0 hd0
  have hInTrEq : TrFrameBytesReadable ro m (Eq mR) inPtr recBs :=
    trFrame_of_eq_frame_fch hmR hInTr0
  have hCertBrEq := bytesReadableDisj_of_eq_frame hmR hCertBr0
  have hbrIn : BytesReadable ro m inPtr recBs :=
    bytesReadable_of_disj (P := Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64)
      (by fperm hmEq) (trFrame_to_bytesReadableDisj_fch hInTrEq)
  have hld0 := load_byte0_readable_sch (by omega) (by omega) hbrIn
  have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hSext1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
  have hSext5 : BitVec.signExtend 64 (5 : BitVec 32) = 5#64 := by decide
  dsimp only [Func.wpRoInd, srv_step_ch_body]
  sym =>
    fstep; fstep
    ftactic =>
      rw [hSext0, BitVec.add_zero]
      refine ⟨(recBs.getD 0 0).toBitVec, hld0, ?_⟩
      by_cases hb0 : recBs.getD 0 0 ≠ 22
      · have hRes10 : res = ⟨-10#32, srvFailPure st 10#32, []⟩ := by
          dsimp only [res, srvStepChPure]; rw [ite_eq_left hb0]
        have hne32 : BitVec.setWidth 32 (recBs.getD 0 0).toBitVec ≠ 22#32 :=
          u8_zext32_ne_sch (k := 22) hb0
        sym =>
          fsteps_nogrp
          ftactic =>
            exact srv_step_fail_other ro Γ Ψ hFail (ctxCur := ctx) (stCur := st) (res := res)
              (alert := 10#32) hCtxV.1 (by decide) hRes10 hStDead (srvCtxBufPreserved_refl ctx) rfl
              hMatch hTrWf.2.1 hVtab hDisj hmR hmEq hRest
      · have hb0eq : recBs.getD 0 0 = 22 := Classical.not_not.mp hb0
        have heq32 : BitVec.setWidth 32 (recBs.getD 0 0).toBitVec = 22#32 := by rw [hb0eq]; rfl
        by_cases hZero : recBody = 0#64
        · have hEmpBody : (recBs.drop 5).isEmpty = true := by
            rw [List.isEmpty_iff_length_eq_zero, List.length_drop, hRecL, hZero]; rfl
          let c1 := ctx.hs.empty_record_count + 1#8
          let ctx1 := ctx.set_hs_empty_record_count c1
          let st1 := { st with emptyRecCount := c1 }
          have hc1St : st.emptyRecCount + 1#8 = c1 := by rw [← hEmpEq]
          have hMatch1 := srvCtxMatchesPure_set_empty_sch c1 hMatch
          have hC1Eq : BitVec.setWidth 8 (BitVec.setWidth 32 ctx.hs.empty_record_count + 1#32) =
              c1 := bv8_inc_u32_sch ctx.hs.empty_record_count
          by_cases hOver : 32 < c1.toNat
          · have hRes10 : res = ⟨-10#32, srvFailPure st1 10#32, []⟩ := by
              dsimp only [res, srvStepChPure]
              rw [ite_eq_right hb0, hEmpBody, ite_eq_left rfl, hc1St, ite_eq_left hOver]
            have hGt32 : BitVec.ult 32#32 (BitVec.setWidth 32
                (BitVec.setWidth 8 (BitVec.setWidth 32 ctx.hs.empty_record_count + 1#32))) =
                true := by
              rw [hC1Eq, BitVec.ult, decide_eq_true_eq, bv_zext_toNat (by decide)]; exact hOver
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wpRoInd_with_mem_sch (P := fun m1 =>
                    (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                      TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                      cell64 outLenPtr 0#64 ⋆ Eq mR) m1 ∧ m1.inter ro.mem = ∅)
                  ⟨by rw [hC1Eq] at *; framecalc, by assumption⟩ fun m1 ⟨hm1, hDisj1⟩ =>
                  srv_step_fail_other ro Γ Ψ hFail (ctxCur := ctx1) (stCur := st1) (res := res)
                    (alert := 10#32) hCtxV.1 (by decide) hRes10 hStDead
                    (srvCtxBufPreserved_refl ctx) rfl hMatch1 hTrWf.2.1
                    (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisj1) hDisj1 hmR hm1 hRest
          · have hRes2 : res = ⟨2#32, st1, []⟩ := by
              dsimp only [res, srvStepChPure]
              rw [ite_eq_right hb0, hEmpBody, ite_eq_left rfl, hc1St, ite_eq_right hOver]
            have hGt32F : BitVec.ult 32#32 (BitVec.setWidth 32
                (BitVec.setWidth 8 (BitVec.setWidth 32 ctx.hs.empty_record_count + 1#32))) =
                false := by
              rw [hC1Eq, BitVec.ult, decide_eq_false_iff_not, bv_zext_toNat (by decide)]
              exact hOver
            sym =>
              fsteps_nogrp
              ftactic =>
                exact srv_step_ret2 (ctxCur := ctx1) (res := res) hVtab hmR hRes2
                  (srvCtxBufPreserved_refl ctx) rfl rfl hMatch1 (by assumption)
                  (by rw [hC1Eq] at *; change (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                    TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) _
                      framecalc) hRest
        · have hBodyPos : 0 < recBody.toNat := by
            have hne : recBody.toNat ≠ 0 := fun h0 => hZero (BitVec.eq_of_toNat_eq h0); omega
          have hEmpBodyF : (recBs.drop 5).isEmpty = false := by
            cases hdb : recBs.drop 5 with
            | nil =>
              have h0 := congrArg List.length hdb
              simp only [List.length_drop, hRecL, List.length_nil] at h0; omega
            | cons _ _ => rfl
          let ctx2 := ((ctx.set_hs_empty_record_count 0#8).set_hs_warning_alert_count
            0#8).set_hs_consec_ccs_count 0#8
          let stClr : SrvPureState :=
            { st with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
          have hBufP2 : SrvCtxBufPreserved ctx2 ctx := srvCtxBufPreserved_refl ctx
          have hMatch2 := srvCtxMatchesPure_clr_sch hMatch
          by_cases hUseBuf : ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64
          · have hEnTrue : st.hsBufEnabled = true := by rw [← hHsEnEq, decide_eq_true hUseBuf]
            obtain ⟨hHsL, hCapEq, hLenEq, hLenLe, hTakeEq⟩ := hHsBufSpec hEnTrue
            have hCapMax : ctx.hs.hs_buf_cap.toNat + 32 < 2 ^ 64 := by
              rw [hCapEq]; exact hHsCapMax hEnTrue
            have hCapPos : BitVec.ult 0#64 ctx.hs.hs_buf_cap = true := by
              rw [BitVec.ult, decide_eq_true_eq]
              have hne : ctx.hs.hs_buf_cap.toNat ≠ 0 := fun h0 =>
                hUseBuf.2 (BitVec.eq_of_toNat_eq h0)
              simp; omega
            have hRemNat : (ctx.hs.hs_buf_cap - ctx.hs.hs_buf_len).toNat =
                ctx.hs.hs_buf_cap.toNat - ctx.hs.hs_buf_len.toNat :=
              BitVec.toNat_sub_of_le (show ctx.hs.hs_buf_len ≤ ctx.hs.hs_buf_cap from
                BitVec.le_def.mpr (by omega))
            by_cases hOv : ctx.hs.hs_buf_cap.toNat - ctx.hs.hs_buf_len.toNat < recBody.toNat
            · have hRes47 : res = ⟨-47#32, srvFailPure stClr 47#32, []⟩ := by
                dsimp only [res, srvStepChPure]
                rw [ite_eq_right hb0, hEmpBodyF, ite_eq_right (by decide), ite_eq_left hEnTrue,
                  ite_eq_left (by rw [List.length_drop, hRecL, ← hCapEq, ← hLenEq]; omega)]
              have hOvBv : BitVec.ult (ctx.hs.hs_buf_cap - ctx.hs.hs_buf_len) recBody = true := by
                rw [BitVec.ult, decide_eq_true_eq, hRemNat]; exact hOv
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wpRoInd_with_mem_sch (P := fun m2 =>
                      (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                        TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                        cell64 outLenPtr 0#64 ⋆ Eq mR) m2 ∧ m2.inter ro.mem = ∅)
                    ⟨by framecalc, by assumption⟩ fun m2 ⟨hm2, hDisj2⟩ =>
                    srv_step_fail_other ro Γ Ψ hFail (ctxCur := ctx2) (stCur := stClr) (res := res)
                      (alert := 47#32) hCtxV.1 (by decide) hRes47 hStDead hBufP2 rfl hMatch2
                      hTrWf.2.1 (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisj2) hDisj2 hmR
                      hm2 hRest
            · have hFit : ctx.hs.hs_buf_len.toNat + recBody.toNat ≤ ctx.hs.hs_buf_cap.toNat := by
                omega
              have hOvBvF : BitVec.ult (ctx.hs.hs_buf_cap - ctx.hs.hs_buf_len) recBody = false := by
                rw [BitVec.ult, decide_eq_false_iff_not, hRemNat]; exact hOv
              have hNotOv : ¬ ((recBs.drop 5).length > st.hsBufCap - st.hsBuf.length) := by
                rw [List.length_drop, hRecL, ← hCapEq, ← hLenEq]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wpRoInd_with_mem_sch (P := fun m2 =>
                      (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                        TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                        cell64 outLenPtr 0#64 ⋆ Eq mR) m2 ∧ m2.inter ro.mem = ∅)
                    ⟨by framecalc, by assumption⟩ fun m2 ⟨hm2, hDisj2⟩ => ?_
                  have hdom2 := same_dom_sch (fun _ => rfl) hmEq hm2
                  have hNull2 := nullReserved_of_same_dom_srv hdom2 hNullRes
                  refine srv_step_memcpy_hsbuf ro Γ Ψ hMemcpy (by rw [hSext5]) hUseBuf hRecL hRecMax
                    hHsL hCapMax hFit hInTrEq hNull2 hDisj2 hm2
                    fun hsBufBs' m3 hNewL hTakeNew hDisj3 hNull3 hm3' => ?_
                  have hm3 : (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
                      TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                      cell64 outLenPtr 0#64 ⋆ Eq mR) m3 := hm3'
                  clear hm3'
                  let newLen := ctx2.hs.hs_buf_len + recBody
                  have hNewLenNat : newLen.toNat = ctx.hs.hs_buf_len.toNat + recBody.toNat := by
                    change (ctx.hs.hs_buf_len + recBody).toNat = _
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  let buf1 := st.hsBuf ++ recBs.drop 5
                  have hBuf1Eq : hsBufBs'.take newLen.toNat = buf1 := by
                    rw [hNewLenNat, hTakeNew, hLenEq, hTakeEq]
                  have hBuf1L : buf1.length = newLen.toNat := by
                    dsimp only [buf1]; rw [List.length_append, List.length_drop, hRecL]; omega
                  have hBuf1Le : buf1.length ≤ st.hsBufCap := by
                    rw [hBuf1L, hNewLenNat, ← hCapEq]; exact hFit
                  let ctx3 := ctx2.set_hs_hs_buf_len newLen
                  have hCtxZ : ∀ (x : BitVec 64), ctx3.set_hs_hs_buf_len x =
                      ctx2.set_hs_hs_buf_len x := fun _ => by
                    cases ctx; rename_i hs _ _ _ _ _ _ _; cases hs; rfl
                  by_cases hLt4 : newLen.toNat < 4
                  · have hRes2 : res =
                        ⟨2#32, { stClr with hsBuf := buf1, hsHasUnprocessed := true }, []⟩ := by
                      dsimp only [res, srvStepChPure]
                      rw [ite_eq_right hb0, hEmpBodyF, ite_eq_right (by decide),
                        ite_eq_left hEnTrue, ite_eq_right hNotOv,
                        ite_eq_left (by change buf1.length < 4; omega)]
                    have hLt4Bv : BitVec.ult newLen 4#64 = true := by
                      rw [BitVec.ult, decide_eq_true_eq]; exact hLt4
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        let ctx4 := ctx3.set_hs_hs_has_unprocessed 1#8
                        have hM4 := srvCtxMatchesPure_hsbuf_sch (hsBufBs' := hsBufBs')
                          (buf' := buf1) newLen 1#8 hMatch2
                          (fun _ => ⟨hNewL, hCapEq, hBuf1L.symm, hBuf1Le,
                            by rw [hBuf1L]; exact hBuf1Eq⟩)
                        exact srv_step_ret2 (ctxCur := ctx4) (res := res) hVtab hmR hRes2
                          (srvCtxBufPreserved_refl ctx) rfl rfl (by simpa [ctx4, ctx3] using hM4)
                          (by assumption)
                          (by change (Eq (ctx4.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
                            TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
                            Eq mR) _; framecalc) hRest
                  · have hGe4 : 4 ≤ newLen.toNat := Nat.le_of_not_lt hLt4
                    have hLt4BvF : BitVec.ult newLen 4#64 = false := by
                      rw [BitVec.ult, decide_eq_false_iff_not]; exact hLt4
                    have hNotLt4 : ¬ (buf1.length < 4) := by omega
                    have hBuf1B0 : buf1.getD 0 0 = hsBufBs'.getD 0 0 := by
                      rw [← hBuf1Eq]; exact list_take_getD_eq (by omega)
                    have hBuf1U24 : beU24 buf1 1 = beU24 hsBufBs' 1 := by
                      rw [← hBuf1Eq]; exact beU24_take_eq hGe4
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wpRoInd_with_mem_sch (P := fun m4 =>
                            (Eq (ctx3.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
                              TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                              cell64 outLenPtr 0#64 ⋆ Eq mR) m4 ∧ m4.inter ro.mem = ∅)
                          ⟨by framecalc, by assumption⟩ fun m4 ⟨hm4, hDisj4⟩ => ?_
                        have hdom4 := same_dom_sch (fun _ => rfl) hm3 hm4
                        have hNull4 := nullReserved_of_same_dom_srv hdom4 hNull3
                        have hbrHs : BytesReadable ro m4 ctx.hs.hs_buf hsBufBs' := by
                          left; unfold SrvWorkMem HsBufMem at hm4
                          rw [ite_eq_left hUseBuf] at hm4
                          exact ⟨_, by fperm hm4⟩
                        have hldH0 := load_byte0_readable_sch (by omega) (by omega) hbrHs
                        rw [hSext0, BitVec.add_zero]
                        refine ⟨(hsBufBs'.getD 0 0).toBitVec, hldH0, ?_⟩
                        by_cases hh0 : hsBufBs'.getD 0 0 ≠ 1
                        · have hRes10 : res =
                              ⟨-10#32, srvFailPure { stClr with hsBuf := [] } 10#32, []⟩ := by
                            dsimp only [res, srvStepChPure]
                            rw [ite_eq_right hb0, hEmpBodyF, ite_eq_right (by decide),
                              ite_eq_left hEnTrue, ite_eq_right hNotOv, ite_eq_right hNotLt4,
                              ite_eq_left (by rw [hBuf1B0]; exact hh0)]
                          have hne32 : BitVec.setWidth 32 (hsBufBs'.getD 0 0).toBitVec ≠ 1#32 :=
                            u8_zext32_ne_sch (k := 1) hh0
                          let ctxZ := ctx3.set_hs_hs_buf_len 0#64
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wpRoInd_with_mem_sch (P := fun m5 =>
                                  (Eq (ctxZ.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
                                    TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                    cell64 outLenPtr 0#64 ⋆ Eq mR) m5 ∧ m5.inter ro.mem = ∅)
                                ⟨by framecalc, by assumption⟩ fun m5 ⟨hm5, hDisj5⟩ =>
                                srv_step_fail_other ro Γ Ψ hFail (ctxCur := ctxZ)
                                  (stCur := { stClr with hsBuf := [] }) (res := res)
                                  (alert := 10#32) hCtxV.1 (by decide) hRes10 hStDead
                                  (srvCtxBufPreserved_refl ctx) rfl
                                  (by
                                    rw [show ctxZ = ctx2.set_hs_hs_buf_len 0#64 from hCtxZ 0#64]
                                    exact srvCtxMatchesPure_hsbuf_len_sch (hsBufBs' := hsBufBs')
                                      (buf' := []) 0#64 hMatch2
                                      (fun _ => ⟨hNewL, hCapEq, rfl, Nat.zero_le _, rfl⟩))
                                  hTrWf.2.1 (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisj5)
                                  hDisj5 hmR hm5 hRest
                        · have hh0eq : hsBufBs'.getD 0 0 = 1 := Classical.not_not.mp hh0
                          have hNotH0 : ¬ (buf1.getD 0 0 ≠ 1) := by rw [hBuf1B0]; exact hh0
                          have heq32H : BitVec.setWidth 32 (hsBufBs'.getD 0 0).toBitVec = 1#32 := by
                            rw [hh0eq]; rfl
                          have hbrH3 :=
                            bytesReadable_of_three (off := 1) (by omega) (by omega) hbrHs
                          have hU24Eq : beU24 [hsBufBs'.getD 1 0, hsBufBs'.getD 2 0,
                              hsBufBs'.getD 3 0] 0 = beU24 hsBufBs' 1 := rfl
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine ⟨fun r m5 => r = (beU24 hsBufBs' 1, ()) ∧ m5 = m4, X,
                                hU24 _ m4 _ X ⟨hsBufBs'.getD 1 0, hsBufBs'.getD 2 0,
                                  hsBufBs'.getD 3 0, by rw [hSext1]; exact hbrH3,
                                  by rw [hU24Eq]; exact ⟨rfl, rfl⟩⟩,
                                fun ⟨u, ⟨⟩⟩ m5 ⟨hu, hm5⟩ => ?_, fun _ _ _ _ hx => hx⟩
                              cases hu; cases hm5
                              let chMlen := (beU24 hsBufBs' 1).toNat
                              have hMlenLt : chMlen < 2 ^ 24 := beU24_toNat_lt_sch
                              have h4AddNat : (4#64 + BitVec.setWidth 64 (beU24 hsBufBs' 1)).toNat =
                                  4 + chMlen := by
                                rw [BitVec.toNat_add, bv_zext_toNat (by decide), BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
                                  Nat.mod_eq_of_lt (by omega : 4 + chMlen < 2 ^ 64)]
                              by_cases hGtCap : ctx.hs.hs_buf_cap.toNat < 4 + chMlen
                              · have hRes47 : res =
                                    ⟨-47#32, srvFailPure { stClr with hsBuf := [] } 47#32, []⟩ := by
                                  dsimp only [res, srvStepChPure]
                                  rw [ite_eq_right hb0, hEmpBodyF, ite_eq_right (by decide),
                                    ite_eq_left hEnTrue, ite_eq_right hNotOv,
                                    ite_eq_right hNotLt4, ite_eq_right hNotH0,
                                    ite_eq_left (by rw [hBuf1U24, ← hCapEq]; exact hGtCap)]
                                have hGtCapBv : BitVec.ult ctx3.hs.hs_buf_cap
                                    (4#64 + BitVec.setWidth 64 (beU24 hsBufBs' 1)) = true := by
                                  rw [BitVec.ult, decide_eq_true_eq, h4AddNat]; exact hGtCap
                                let ctxZ := ctx3.set_hs_hs_buf_len 0#64
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wpRoInd_with_mem_sch (P := fun m5 =>
                                        (Eq (ctxZ.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
                                          TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                          cell64 outLenPtr 0#64 ⋆ Eq mR) m5 ∧ m5.inter ro.mem = ∅)
                                      ⟨by framecalc, by assumption⟩ fun m5 ⟨hm5, hDisj5⟩ =>
                                      srv_step_fail_other ro Γ Ψ hFail (ctxCur := ctxZ)
                                        (stCur := { stClr with hsBuf := [] }) (res := res)
                                        (alert := 47#32) hCtxV.1 (by decide) hRes47 hStDead
                                        (srvCtxBufPreserved_refl ctx) rfl
                                        (by
                                          rw [show ctxZ = ctx2.set_hs_hs_buf_len 0#64 from
                                            hCtxZ 0#64]
                                          exact srvCtxMatchesPure_hsbuf_len_sch
                                            (hsBufBs' := hsBufBs') (buf' := []) 0#64 hMatch2
                                            (fun _ => ⟨hNewL, hCapEq, rfl, Nat.zero_le _, rfl⟩))
                                        hTrWf.2.1
                                        (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisj5)
                                        hDisj5 hmR hm5 hRest
                              · have hNotGtCap : ¬ (4 + (beU24 buf1 1).toNat > st.hsBufCap) := by
                                  rw [hBuf1U24, ← hCapEq]; exact hGtCap
                                have hGtCapF : BitVec.ult ctx3.hs.hs_buf_cap
                                    (4#64 + BitVec.setWidth 64 (beU24 hsBufBs' 1)) = false := by
                                  rw [BitVec.ult, decide_eq_false_iff_not, h4AddNat]; exact hGtCap
                                by_cases hGtLen : newLen.toNat < 4 + chMlen
                                · have hRes2 : res =
                                      ⟨2#32,
                                        { stClr with hsBuf := buf1, hsHasUnprocessed := true },
                                        []⟩ := by
                                    dsimp only [res, srvStepChPure]
                                    rw [ite_eq_right hb0, hEmpBodyF, ite_eq_right (by decide),
                                      ite_eq_left hEnTrue, ite_eq_right hNotOv,
                                      ite_eq_right hNotLt4, ite_eq_right hNotH0,
                                      ite_eq_right hNotGtCap,
                                      ite_eq_left (by rw [hBuf1U24, hBuf1L]; exact hGtLen)]
                                  have hGtLenBv : BitVec.ult ctx3.hs.hs_buf_len
                                      (4#64 + BitVec.setWidth 64 (beU24 hsBufBs' 1)) = true := by
                                    change BitVec.ult newLen _ = true
                                    rw [BitVec.ult, decide_eq_true_eq, h4AddNat]; exact hGtLen
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      let ctx4 := ctx3.set_hs_hs_has_unprocessed 1#8
                                      have hM4 := srvCtxMatchesPure_hsbuf_sch (hsBufBs' := hsBufBs')
                                        (buf' := buf1) newLen 1#8 hMatch2
                                        (fun _ => ⟨hNewL, hCapEq, hBuf1L.symm, hBuf1Le,
                                          by rw [hBuf1L]; exact hBuf1Eq⟩)
                                      exact srv_step_ret2 (ctxCur := ctx4) (res := res) hVtab hmR
                                        hRes2 (srvCtxBufPreserved_refl ctx) rfl rfl
                                        (by simpa [ctx4, ctx3] using hM4) (by assumption)
                                        (by change (Eq (ctx4.At ctxPtr) ⋆
                                          SrvWorkMem ctx.hs hsBufBs' ⋆
                                          TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                          cell64 outLenPtr 0#64 ⋆ Eq mR) _; framecalc) hRest
                                · have hResDisp : res =
                                      srvDispatchChPure
                                        { stClr with hsBuf := [], hsHasUnprocessed := false }
                                        certDer (c0ArrToByteList ctx.cred.priv_seed) buf1
                                        (decide (outPtr ≠ 0#64)) := by
                                    dsimp only [res, srvStepChPure]
                                    rw [ite_eq_right hb0, hEmpBodyF, ite_eq_right (by decide),
                                      ite_eq_left hEnTrue, ite_eq_right hNotOv,
                                      ite_eq_right hNotLt4, ite_eq_right hNotH0,
                                      ite_eq_right hNotGtCap,
                                      ite_eq_right (by rw [hBuf1U24, hBuf1L]; exact hGtLen)]
                                  have hGtLenF : BitVec.ult ctx3.hs.hs_buf_len
                                      (4#64 + BitVec.setWidth 64 (beU24 hsBufBs' 1)) = false := by
                                    change BitVec.ult newLen _ = false
                                    rw [BitVec.ult, decide_eq_false_iff_not, h4AddNat]; exact hGtLen
                                  let ctx4 :=
                                    (ctx3.set_hs_hs_buf_len 0#64).set_hs_hs_has_unprocessed 0#8
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wpRoInd_with_mem_sch (P := fun m5 =>
                                          (Eq (ctx4.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
                                            TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                            cell64 outLenPtr 0#64 ⋆ Eq mR) m5 ∧ m5.inter ro.mem = ∅)
                                        ⟨by framecalc, by assumption⟩ fun m5 ⟨hm5, hDisj5⟩ =>
                                        srv_step_hsbuf_disp ro Γ Ψ hDispatch (res := res)
                                          hEnv hUseBuf hNewL hCapEq hCapMax hBuf1L hGe4 hBuf1Eq
                                          (by change newLen.toNat ≤ _; rw [hNewLenNat]; exact hFit)
                                          hPre hOutLenNN hOutCap hResDisp hCertBrEq hNull4 hm4 hm5
                                          hDisj5 hmR hRest
          · have hEnFalse : st.hsBufEnabled = false := by rw [← hHsEnEq, decide_eq_false hUseBuf]
            have hNotBoth :
                ¬ (ctx2.hs.hs_buf ≠ 0#64 ∧ BitVec.ult 0#64 ctx2.hs.hs_buf_cap = true) := by
              rintro ⟨h1, h2⟩
              apply hUseBuf; refine ⟨h1, fun h0 => ?_⟩
              change BitVec.ult 0#64 ctx.hs.hs_buf_cap = true at h2
              rw [h0] at h2; exact absurd h2 (by decide)
            by_cases hLt4 : recBody.toNat < 4
            · have hLt4Bv : BitVec.ult recBody 4#64 = true := by
                rw [BitVec.ult, decide_eq_true_eq]; exact hLt4
              have hRes50 : res = ⟨-50#32, srvFailPure stClr 50#32, []⟩ := by
                dsimp only [res, srvStepChPure]
                rw [ite_eq_right hb0, hEmpBodyF, ite_eq_right (by decide),
                  ite_eq_right (by rw [hEnFalse]; decide),
                  ite_eq_left (by rw [List.length_drop, hRecL]; omega)]
              sym =>
                fsteps_nogrp
                all_goals
                  ftactic =>
                    first
                    | exact absurd ⟨by assumption, by assumption⟩ hNotBoth
                    | exact srv_step_fail_other ro Γ Ψ hFail (ctxCur := ctx2) (stCur := stClr)
                        (res := res) (alert := 50#32) hCtxV.1 (by decide) hRes50 hStDead hBufP2 rfl
                        hMatch2 hTrWf.2.1 (hsAeadVtablesRo_of_same_aead hVtab rfl rfl
                          (by assumption)) (by assumption) hmR
                        (by change (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                          TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
                          Eq mR) _; framecalc) hRest
            · have hGe4 : 4 ≤ recBody.toNat := Nat.le_of_not_lt hLt4
              have hLt4BvF : BitVec.ult recBody 4#64 = false := by
                rw [BitVec.ult, decide_eq_false_iff_not]; exact hLt4
              have hResDisp : res = srvDispatchChPure stClr certDer
                  (c0ArrToByteList ctx.cred.priv_seed) (recBs.drop 5) (decide (outPtr ≠ 0#64)) := by
                dsimp only [res, srvStepChPure]
                rw [ite_eq_right hb0, hEmpBodyF, ite_eq_right (by decide),
                  ite_eq_right (by rw [hEnFalse]; decide),
                  ite_eq_right (by rw [List.length_drop, hRecL]; omega)]
              sym =>
                fsteps_nogrp
                all_goals
                  ftactic =>
                    first
                    | exact absurd ⟨by assumption, by assumption⟩ hNotBoth
                    | exact srv_step_direct_disp ro Γ Ψ hDispatch (res := res) hEnv hRecL hRecMax
                        hGe4 hPre hOutLenNN hOutCap hResDisp hInTrEq hCertBrEq hmEq
                        (by change (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                          TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
                          Eq mR) _; framecalc) (by assumption) hmR hRest

#assert_std3 srv_step_ch_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

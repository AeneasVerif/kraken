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
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FlightHelpers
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
# WP Soundness Proof for `srv_dispatch_ch` (`Proofs.Ssl.Tls13Server.srv_dispatch_ch`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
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

private theorem wpRoInd_with_mem_dch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hm : P m) (k : ∀ m', P m' → wpRoInd ro Γ Ψ Q X e m') :
    wpRoInd ro Γ Ψ Q X e m := k m hm

private theorem stackalloc_exit2_disj {ro : RoState} {H : Mem 64 → Prop} (p0 p1 : BitVec 64)
    {s0 s1 : Nat} {m : Mem 64} {r : BitVec 32 × PUnit} {done0 : Post [i32]} {P : Mem 64 → Prop}
    (hm : (H ⋆ region p0 s0 ⋆ region p1 s1) m) (hDisj : m.inter ro.mem = ∅)
    (hd0 : ∀ mA, (∃ mB, (Eq mB ⋆ region p0 s0) mA ∧ P mB) → done0 r mA)
    (hP : ∀ mB, H mB → mB.inter ro.mem = ∅ → P mB) :
    ∃ mA, (Eq mA ⋆ region p1 s1) m ∧ done0 r mA := by
  obtain ⟨mA, m1, hu1, hd1, hmA, hm1⟩ := sep_iff.mp hm
  have hDisjA : mA.inter ro.mem = ∅ := inter_of_union_left (hu1 ▸ hDisj)
  obtain ⟨mB, m0, hu0, hd0m, hmB, hm0⟩ := sep_iff.mp hmA
  have hDisjB : mB.inter ro.mem = ∅ := inter_of_union_left (hu0 ▸ hDisjA)
  exact ⟨mA, sep_iff.mpr ⟨mA, m1, hu1, hd1, rfl, hm1⟩,
    hd0 mA ⟨mB, sep_iff.mpr ⟨mB, m0, hu0, hd0m, rfl, hm0⟩, hP mB hmB hDisjB⟩⟩

private theorem region32_split8_dch (p : BitVec 64) :
    region p 32 =
      (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8) := by
  have h := regionList_eq p [8, 8, 8, 8] (by decide)
  dsimp only [regionList, List.sum_cons, List.sum_nil] at h
  simp only [bv64_add_ofNat_srv, sep_emp] at h
  change (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆ region (p + 24#64) 8))) =
    region p 32 at h
  rw [← h]; funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

private theorem region8_elim_cell64 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ F) m) : ∃ v : BitVec 64, (cell64 p v ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, rfl⟩, h2⟩ := sep_iff.mp hm
  let v := BitVec.ofInt 64 (Int.ofBytes bs)
  have htb : Int.toBytes 8 v.toInt = bs := FC.toBytes_ofInt_ofBytes 64 8 rfl hlen
  exact ⟨v, sep_iff.mpr ⟨bs.At p, m2, hu, hd, by
    change Eq ((Int.toBytes 8 v.toInt).At p) _; rw [htb], h2⟩⟩

private theorem ch_trFrame_dch {ro : RoState} {ctx : SSL_SERVER_CTX}
    {chPtr chTotal : BitVec 64} {chBs hsBufBs : List UInt8}
    {m mR : Mem 64} {R : Mem 64 → Prop} (hmR : R mR)
    (hChSrc : (ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 ∧ chPtr = ctx.hs.hs_buf ∧
        chBs = hsBufBs.take chTotal.toNat ∧ chTotal.toNat ≤ hsBufBs.length ∧
        hsBufBs.length < 2 ^ 64) ∨
      TrFrameBytesReadable ro m R chPtr chBs) :
    TrFrameBytesReadable ro m (SrvWorkMem ctx.hs hsBufBs ⋆ Eq mR) chPtr chBs := by
  rcases hChSrc with ⟨hnn, hcap, hPtrEq, hBsEq, hle, hmax⟩ | htr
  · subst hPtrEq; subst hBsEq
    intro mr hmr
    unfold SrvWorkMem HsBufMem at hmr
    have hhh : ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 := ⟨hnn, hcap⟩
    rw [ite_eq_left (c := ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64) hhh] at hmr
    have hf := sep_slice_focus ctx.hs.hs_buf hsBufBs hsBufBs.length 0 chTotal.toNat _ mr
      rfl (by omega) hmax (by fperm hmr)
    simp only [BitVec.add_zero, List.drop_zero] at hf
    exact ⟨_, by fperm hf⟩
  · exact trFrame_weaken_frame_fch (trFrame_of_eq_frame_fch hmR htr)

private theorem beU24_toNat_lt {bs : List UInt8} {off : Nat} : (beU24 bs off).toNat < 2 ^ 24 := by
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

private theorem bv32_neg_neg_eq (v : BitVec 32) : -(-v) = v := BitVec.neg_neg

private theorem bv32_slt_zero_of_neg {v : BitVec 32} (h : v.toInt < 0) :
    BitVec.slt v 0#32 = true := by
  rw [BitVec.slt, decide_eq_true_eq, BitVec.toInt_zero]; exact h

private theorem srvWorkMem_same_dom (hs : SSL_HANDSHAKE) (hsBufBs : List UInt8) :
    ∀ a1 a2, SrvWorkMem hs hsBufBs a1 → SrvWorkMem hs hsBufBs a2 → ∀ k, k ∈ a1 ↔ k ∈ a2 := by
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
        subst hy1; subst hy2; intro _; exact Iff.rfl
      · rw [ite_eq_right hh] at hy1 hy2
        rw [emp_iff.mp hy1, emp_iff.mp hy2]; intro _; exact Iff.rfl) ha1 ha2

private theorem same_dom_dch_stack {ctxPtr outPtr outLenPtr pSidBuf pSidLen : BitVec 64}
    {outCap : Nat} {cA cB : SSL_SERVER_CTX} {hs0 : SSL_HANDSHAKE} {hsBufBs trBuf : List UInt8}
    {mR mA mB : Mem 64}
    (hA : (Eq (cA.At ctxPtr) ⋆ SrvWorkMem hs0 hsBufBs ⋆ TrBufMem hs0.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
      region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) mA)
    (hB : (Eq (cB.At ctxPtr) ⋆ SrvWorkMem hs0 hsBufBs ⋆ TrBufMem hs0.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
      region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) mB) : ∀ k, k ∈ mA ↔ k ∈ mB :=
  sep_same_dom_srv (A1 := Eq (cA.At ctxPtr)) (A2 := Eq (cB.At ctxPtr))
    (B1 := SrvWorkMem hs0 hsBufBs ⋆ (TrBufMem hs0.transcript trBuf ⋆
      ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆ (cell64 outLenPtr 0#64 ⋆
        (region pSidBuf 32 ⋆ (region pSidLen 8 ⋆ Eq mR))))))
    (B2 := SrvWorkMem hs0 hsBufBs ⋆ (TrBufMem hs0.transcript trBuf ⋆
      ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆ (cell64 outLenPtr 0#64 ⋆
        (region pSidBuf 32 ⋆ (region pSidLen 8 ⋆ Eq mR))))))
    (fun _ _ h1 h2 => by
      subst h1; subst h2; exact at_same_dom_of_len_srv (by simp [SSL_SERVER_CTX.toBytes_length]))
    (fun _ _ h1 h2 => sep_same_dom_srv (srvWorkMem_same_dom hs0 hsBufBs)
      (fun _ _ h1 h2 => sep_same_dom_srv (trBufMem_same_dom_srv rfl fun _ => rfl)
        (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ ha hb => by
            by_cases h0 : outPtr = 0#64
            · rw [ite_eq_left h0] at ha hb
              rw [emp_iff.mp ha, emp_iff.mp hb]; exact fun _ => Iff.rfl
            · rw [ite_eq_right h0] at ha hb; exact region_same_dom_srv ha hb)
          (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ h1 h2 => by
              subst h1; subst h2; intro _; exact Iff.rfl)
            (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv)
              (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv)
                eq_same_dom_srv h1 h2) h1 h2) h1 h2) h1 h2) h1 h2) h1 h2)
    (by fperm hA) (by fperm hB)

private theorem srvOutSliceMem_empty_to_reg_dch {outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (SrvOutSliceMem outPtr outLenPtr outCap [] ⋆ F) m) :
    ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ F) m := by
  unfold SrvOutSliceMem at hm
  by_cases h0 : outPtr = 0#64
  · rw [ite_eq_left h0] at hm ⊢; fperm hm
  · rw [ite_eq_right h0] at hm ⊢
    simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero] at hm
    rw [show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr] at hm
    fperm hm

private theorem srvSendHrrPure_cases_dch (st : SrvPureState) (chBs sidBs : List UInt8)
    (hasOut : Bool) :
    let res := srvSendHrrPure st chBs sidBs hasOut
    res.rc = 1#32 ∨ (res.rc.toInt < 0 ∧ res.outBs = []) := by
  unfold srvSendHrrPure
  split
  · right; dsimp only; exact ⟨by decide, rfl⟩
  · cases cipherIdToCipher? st.cipherId with
    | none => right; dsimp only; exact ⟨by decide, rfl⟩
    | some _ =>
      dsimp only; split
      · right; dsimp only; exact ⟨by decide, rfl⟩
      · left; rfl

private theorem srvP256KeygenSec1_length {s pub : List UInt8}
    (h : srvP256KeygenSec1 s = some pub) : pub.length = 65 := by
  unfold srvP256KeygenSec1 at h
  split at h
  · split at h
    · injection h with heq; subst heq
      simp [LeanQbe.T.Native.decodeBytesAux_length]
    · cases h
  · cases h

private theorem srvComputeEcdheState_ok_props {st stE : SrvPureState}
    (h : srvComputeEcdheState st = .ok stE) :
    stE.selectedGroup = st.selectedGroup ∧ stE.legacySidLen = st.legacySidLen ∧
    stE.serverRandom = st.serverRandom ∧
    (stE.selectedGroup = 0x0017#16 → stE.ecdhePublicP.length = 65) ∧
    (stE.selectedGroup ≠ 0x0017#16 → stE.ecdhePublicX.length = 32) := by
  unfold srvComputeEcdheState at h
  split at h
  · rename_i hgrp
    dsimp only at h
    cases hp1 : srvP256KeygenSec1 st.ecdhePrivate with
    | some pub65 =>
      rw [hp1] at h; dsimp only at h
      split at h; · cases h
      injection h with heq; subst heq
      exact ⟨rfl, rfl, rfl, fun _ => srvP256KeygenSec1_length hp1, fun hne => absurd hgrp hne⟩
    | none =>
      rw [hp1] at h; dsimp only at h
      cases hp2 : srvP256KeygenSec1 (p256ClampBytes st.ecdhePrivate) with
      | none => rw [hp2] at h; cases h
      | some pub65 =>
        rw [hp2] at h; dsimp only at h
        split at h; · cases h
        injection h with heq; subst heq
        exact ⟨rfl, rfl, rfl, fun _ => srvP256KeygenSec1_length hp2, fun hne => absurd hgrp hne⟩
  · rename_i hgrp
    dsimp only at h
    split at h; · cases h
    injection h with heq; subst heq
    exact ⟨rfl, rfl, rfl, fun heq => absurd heq hgrp, fun _ => X25519.encodeUCoordinate_length _⟩

private theorem emitShRecBytes_sh_len (grp cipher : BitVec 16)
    (sid rand32 pubX pubP : List UInt8) (hr : rand32.length = 32)
    (hX : grp ≠ 0x0017#16 → pubX.length = 32) (hP : grp = 0x0017#16 → pubP.length = 65) :
    (emitShRecBytes grp cipher false sid rand32 pubX pubP).length =
      63 + sid.length + (if grp = 0x0017#16 then 65 else 32) := by
  unfold emitShRecBytes
  by_cases hg : grp = 0x0017#16
  · simp only [hg, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, List.length_append,
      List.length_cons, List.length_nil, u16BeBytes_length, u24BeBytes_length, hr, hP hg]
    omega
  · simp only [beq_false_of_ne hg, Bool.false_eq_true, ↓reduceIte,
      show (0x001d#16 == 0x0017#16) = false from by decide, List.length_append,
      List.length_cons, List.length_nil, u16BeBytes_length, u24BeBytes_length, hr, hX hg]
    rw [ite_eq_right hg]; omega

private theorem srvFlightPure_bounds (st : SrvPureState) (certDer privSeed chMsg : List UInt8)
    (pos0 outCap : Nat) (hPosLe : pos0 ≤ outCap) (hSidLe : st.legacySidLen.toNat ≤ 32)
    (hRandL : st.serverRandom.length = 32) (hSeedL : privSeed.length = 32) :
    match srvFlightPure st certDer privSeed chMsg pos0 outCap with
    | .ok _ flightBs _ => pos0 + flightBs.length ≤ outCap
    | .err al posErr stF =>
      (-al).toInt < 0 ∧ posErr ≤ outCap ∧ stF.rdAead? = none ∧ stF.wrAead? = none := by
  unfold srvFlightPure
  cases hecdhe : srvComputeEcdheState st with
  | err al stE =>
    have hal : al = 80#32 ∨ al = 47#32 := by
      unfold srvComputeEcdheState at hecdhe
      split at hecdhe
      · dsimp only at hecdhe; split at hecdhe
        · injection hecdhe with h _; exact Or.inl h.symm
        · split at hecdhe
          · injection hecdhe with h _; exact Or.inr h.symm
          · cases hecdhe
      · dsimp only at hecdhe; split at hecdhe
        · injection hecdhe with h _; exact Or.inr h.symm
        · cases hecdhe
    dsimp only
    exact ⟨by rcases hal with rfl | rfl <;> decide, hPosLe, rfl, rfl⟩
  | ok stE =>
    obtain ⟨_, hSidLeE, hRandE, hPubP, hPubX⟩ := srvComputeEcdheState_ok_props hecdhe
    dsimp only
    by_cases hGuard : pos0 > outCap ∨ outCap - pos0 < 256 ∨ stE.workCap < 2048
    · rw [ite_eq_left hGuard]; exact ⟨by decide, hPosLe, rfl, rfl⟩
    · rw [ite_eq_right hGuard]
      have hRoom256 : pos0 + 256 ≤ outCap := by omega
      let shRec := emitShRecBytes stE.selectedGroup stE.cipherId false
        (stE.legacySid.take stE.legacySidLen.toNat) stE.serverRandom stE.ecdhePublicX
        stE.ecdhePublicP
      have hShLen : shRec.length ≤ 160 := by
        dsimp only [shRec]
        rw [emitShRecBytes_sh_len stE.selectedGroup _ _ _ _ _
          ((congrArg List.length hRandE).trans hRandL) hPubX hPubP]
        have h1 : (stE.legacySid.take stE.legacySidLen.toNat).length ≤ 32 := by
          rw [List.length_take, hSidLeE]; omega
        split <;> omega
      suffices ∀ (o : Option (Tls13Cipher × BufferedTranscript)),
          match
            (match o with
            | none => SrvFlightOutcome.err 80#32 (pos0 + shRec.length) (srvFailPure stE 80#32)
            | some (c, bt0) =>
              let btSh := ((bt0.update chMsg).2.update (shRec.drop 5)).2
              let ccsOpt :=
                if stE.sendCcs ∧ !stE.ccsSent ∧ pos0 + shRec.length + 6 ≤ outCap
                then ccsRecordBytes else []
              let pos2 := pos0 + shRec.length + ccsOpt.length
              let stCcs := { stE with ccsSent := stE.ccsSent || !ccsOpt.isEmpty }
              let stKm := { stCcs with hashLen := c.hash.digestLen, keyLen := c.keyLen }
              if stE.hashLen ≠ c.hash.digestLen then
                .err 80#32 pos2 (srvFailPure stKm 80#32)
              else
                let thSh := c.hash.hash btSh.hashedMsgs
                let ksHs := ksDeriveHandshake (ksAdvance (ksInit c none) stE.ecdheShared) thSh
                let hsWrKeys := deriveTrafficKeys c ksHs.serverHsSecret
                let hsRdKeys := deriveTrafficKeys c ksHs.clientHsSecret
                if outCap < pos2 + 38 then .err 80#32 pos2 (srvFailPure stKm 80#32)
                else
                  let eeRec := tls13RecordSeal c hsWrKeys 0 srvEeMsgBytes ssl3RtHandshake 0
                  let pos3 := pos2 + eeRec.length
                  let btEe := (btSh.update srvEeMsgBytes).2
                  let certMsg := srvCertMsgBytes certDer
                  if outCap < pos3 + certMsg.length + 64 ∨ stE.wlim < certMsg.length then
                    .err 80#32 pos3 (srvFailPure stKm 80#32)
                  else if 16384 < certMsg.length then
                    .err 22#32 pos3 (srvFailPure stKm 22#32)
                  else
                    let certRec := tls13RecordSeal c hsWrKeys 1 certMsg ssl3RtHandshake 0
                    let pos4 := pos3 + certRec.length
                    let btCert := (btEe.update certMsg).2
                    let thCert := c.hash.hash btCert.hashedMsgs
                    let sig64 := srvEd25519Sign privSeed (certVerifySigInput true thCert)
                    let cvMsg := srvCvMsgBytes sig64
                    if outCap < pos4 + 104 then .err 80#32 pos4 (srvFailPure stKm 80#32)
                    else
                      let cvRec := tls13RecordSeal c hsWrKeys 2 cvMsg ssl3RtHandshake 0
                      let pos5 := pos4 + cvRec.length
                      let btCv := (btCert.update cvMsg).2
                      let thCv := c.hash.hash btCv.hashedMsgs
                      let fkey :=
                        hkdfExpandLabel c.hash ksHs.serverHsSecret labelFinished [] c.hash.digestLen
                      let sfin := tls13FinishedVerifyData c.hash fkey thCv
                      let finMsg := srvFinMsgBytes sfin
                      if outCap < pos5 + finMsg.length + 32 then
                        .err 80#32 pos5 (srvFailPure stKm 80#32)
                      else
                        let finRec := tls13RecordSeal c hsWrKeys 3 finMsg ssl3RtHandshake 0
                        let btFin := (btCv.update finMsg).2
                        let thFin := c.hash.hash btFin.hashedMsgs
                        let ksApp := ksDeriveApplication
                          (ksAdvance ksHs (List.replicate c.hash.digestLen 0)) thFin
                        let appWrKeys := deriveTrafficKeys c ksApp.serverTrafficSecret0
                        let flightBs := shRec ++ ccsOpt ++ eeRec ++ certRec ++ cvRec ++ finRec
                        let secs : SrvHsSecrets :=
                          ⟨ksApp.secret, ksHs.clientHsSecret, ksHs.serverHsSecret,
                           ksApp.clientTrafficSecret0, ksApp.serverTrafficSecret0⟩
                        let stFin : SrvPureState :=
                          { stCcs with
                            srvState := 4#32, hsState := 7#32, wait := 3#32, dead := false,
                            keyLen := c.keyLen, hsSecrets? := some secs, bt := btFin,
                            btCid? := some c,
                            rdAead? := some (c, hsRdKeys, 0#64),
                            wrAead? := some (c, appWrKeys, 0#64) }
                        .ok c flightBs stFin : SrvFlightOutcome)
          with
          | .ok _ flightBs _ => pos0 + flightBs.length ≤ outCap
          | .err al posErr stF =>
            (-al).toInt < 0 ∧ posErr ≤ outCap ∧ stF.rdAead? = none ∧ stF.wrAead? = none by
        exact this _
      rintro (_ | ⟨c, bt0⟩)
      · exact ⟨by decide, by change pos0 + shRec.length ≤ outCap; omega, rfl, rfl⟩
      · dsimp only
        let ccsOpt :=
          if stE.sendCcs = true ∧ (!stE.ccsSent) = true ∧ pos0 + shRec.length + 6 ≤ outCap
          then ccsRecordBytes else []
        have hPos2Le : pos0 + shRec.length + ccsOpt.length ≤ outCap := by
          dsimp only [ccsOpt]; split
          · rename_i h; simp [ccsRecordBytes]; omega
          · simp; omega
        by_cases hHL : stE.hashLen ≠ c.hash.digestLen
        · rw [ite_eq_left hHL]; exact ⟨by decide, hPos2Le, rfl, rfl⟩
        · rw [ite_eq_right hHL]
          by_cases hCapEe : outCap < pos0 + shRec.length + ccsOpt.length + 38
          · rw [ite_eq_left hCapEe]; exact ⟨by decide, hPos2Le, rfl, rfl⟩
          · rw [ite_eq_right hCapEe]
            let btSh := ((bt0.update chMsg).2.update (shRec.drop 5)).2
            let ksHs := ksDeriveHandshake (ksAdvance (ksInit c none) stE.ecdheShared)
              (c.hash.hash btSh.hashedMsgs)
            let hsWrKeys := deriveTrafficKeys c ksHs.serverHsSecret
            have hEeL : (tls13RecordSeal c hsWrKeys 0 srvEeMsgBytes ssl3RtHandshake 0).length =
                28 := by rw [tls13RecordSeal_length]; rfl
            let pos3 := pos0 + shRec.length + ccsOpt.length +
              (tls13RecordSeal c hsWrKeys 0 srvEeMsgBytes ssl3RtHandshake 0).length
            have hPos3Eq : pos3 = pos0 + shRec.length + ccsOpt.length + 28 := by
              dsimp only [pos3]; rw [hEeL]
            by_cases hCapCert : outCap < pos3 + (srvCertMsgBytes certDer).length + 64 ∨
                stE.wlim < (srvCertMsgBytes certDer).length
            · rw [ite_eq_left hCapCert]; exact ⟨by decide, by change pos3 ≤ outCap; omega, rfl, rfl⟩
            · rw [ite_eq_right hCapCert]
              by_cases hCertOv : 16384 < (srvCertMsgBytes certDer).length
              · rw [ite_eq_left hCertOv]
                exact ⟨by decide, by change pos3 ≤ outCap; omega, rfl, rfl⟩
              · rw [ite_eq_right hCertOv]
                have hCertL : (tls13RecordSeal c hsWrKeys 1 (srvCertMsgBytes certDer)
                    ssl3RtHandshake 0).length = (srvCertMsgBytes certDer).length + 22 :=
                  tls13RecordSeal_length _ _ _ _ _
                let pos4 := pos3 + (tls13RecordSeal c hsWrKeys 1 (srvCertMsgBytes certDer)
                  ssl3RtHandshake 0).length
                have hPos4Eq : pos4 = pos3 + (srvCertMsgBytes certDer).length + 22 := by
                  dsimp only [pos4]; rw [hCertL]; omega
                by_cases hCapCv : outCap < pos4 + 104
                · rw [ite_eq_left hCapCv]
                  exact ⟨by decide, by change pos4 ≤ outCap; omega, rfl, rfl⟩
                · rw [ite_eq_right hCapCv]
                  let thCert := c.hash.hash
                    (((btSh.update srvEeMsgBytes).2.update (srvCertMsgBytes certDer)).2).hashedMsgs
                  let cvMsg := srvCvMsgBytes
                    (srvEd25519Sign privSeed (certVerifySigInput true thCert))
                  have hCvL : (tls13RecordSeal c hsWrKeys 2 cvMsg ssl3RtHandshake 0).length =
                      94 := by
                    rw [tls13RecordSeal_length]
                    dsimp only [cvMsg]; unfold srvCvMsgBytes
                    simp [encodeU16BE, srvEd25519Sign_length hSeedL]
                  let pos5 := pos4 + (tls13RecordSeal c hsWrKeys 2 cvMsg ssl3RtHandshake 0).length
                  have hPos5Eq : pos5 = pos4 + 94 := by dsimp only [pos5]; rw [hCvL]
                  let thCv := c.hash.hash
                    ((((btSh.update srvEeMsgBytes).2.update
                      (srvCertMsgBytes certDer)).2.update cvMsg).2).hashedMsgs
                  let finMsg := srvFinMsgBytes (tls13FinishedVerifyData c.hash
                    (hkdfExpandLabel c.hash ksHs.serverHsSecret labelFinished [] c.hash.digestLen)
                    thCv)
                  by_cases hCapFin : outCap < pos5 + finMsg.length + 32
                  · rw [ite_eq_left hCapFin]
                    exact ⟨by decide, by change pos5 ≤ outCap; omega, rfl, rfl⟩
                  · rw [ite_eq_right hCapFin]
                    have hFinL : (tls13RecordSeal c hsWrKeys 3 finMsg ssl3RtHandshake 0).length =
                        finMsg.length + 22 := tls13RecordSeal_length _ _ _ _ _
                    simp only [List.length_append]
                    change pos0 + (shRec.length + ccsOpt.length +
                      (tls13RecordSeal c hsWrKeys 0 srvEeMsgBytes ssl3RtHandshake 0).length +
                      (tls13RecordSeal c hsWrKeys 1 (srvCertMsgBytes certDer)
                        ssl3RtHandshake 0).length +
                      (tls13RecordSeal c hsWrKeys 2 cvMsg ssl3RtHandshake 0).length +
                      (tls13RecordSeal c hsWrKeys 3 finMsg ssl3RtHandshake 0).length) ≤ outCap
                    rw [hEeL, hCertL, hCvL, hFinL]
                    omega

private theorem srvCtxMatchesPure_proj_dch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (hDead : st.dead = false) (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    ctx.hs.dead = 0#8 ∧
    decide (ctx.hs.hrr_received ≠ 0#8) = st.hrrReceived ∧
    ctx.hs.cipher_id = st.cipherId ∧ ctx.hs.selected_group = st.selectedGroup ∧
    ctx.hs.legacy_session_id_len = st.legacySidLen ∧
    c0ArrToByteList ctx.hs.legacy_session_id = st.legacySid ∧
    st.serverRandom.length = 32 ∧
    SrvTrWf ro ctxPtr ctx.hs st.bt st.btCid? trBuf := by
  rcases hM with ⟨_, _, _, _, hDd, _, _, hHrr, _, _, hCid, hGrp, _, _, hSidL, hSid, hRand,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTrWf0, _, _⟩
  refine ⟨?_, hHrr, hCid, hGrp, hSidL, hSid, ?_, hTrWf0 hDead⟩
  · rw [hDead, decide_eq_false_iff_not] at hDd; exact Classical.not_not.mp hDd
  · rw [← hRand, c0ArrToByteList_length]

private theorem srvCtxMatchesPure_failClosed_pk_dch {ro : RoState} {ctxPtr : BitVec 64}
    {ctxBase : SSL_SERVER_CTX} {pk' : C0Arr (BitVec 8) 32} {sLen : BitVec 64}
    {hsBufBs trBuf trBuf' : List UInt8} {stBase : SrvPureState} (alert : BitVec 32)
    (hDead : stBase.dead = false)
    (hM : SrvCtxMatchesPure ro ctxPtr ctxBase hsBufBs trBuf stBase)
    (hTrL : ctxBase.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) :
    let ctxCur := (ctxBase.set_hs (ctxBase.hs.set_peer_pubkey pk')).set_in_len sLen
    SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctxCur alert) hsBufBs trBuf'
      (srvFailPure stBase alert) := by
  rcases hM with ⟨_, hSendCcs, _, _, _, hInHs, hIsSrv, hHrr, hFinV, hCcs, hCid, hGrp, hHL, hKL,
    hSidL, hSid, hRand, _, _, _, _, _, _, _, _, hEmp, hWarn, hConsec, hPeerAl, _, hUnp, hHsEn,
    hHsBuf, hWcap, hWlim, _, _, _, _, hTrWf0, _, _⟩
  have hTrWf := hTrWf0 hDead
  refine ⟨rfl, hSendCcs, rfl, rfl, (by decide : decide (1#8 ≠ 0#8) = true), hInHs, hIsSrv, hHrr,
    hFinV, hCcs, hCid, hGrp, hHL, hKL, hSidL, hSid, hRand, c0ArrToByteList_zero 32,
    c0ArrToByteList_zero 32, c0ArrToByteList_zero 65, c0ArrToByteList_zero 32,
    c0ArrToByteList_zero 65, c0ArrToByteList_zero 32,
    (fun _ h => by cases h), (fun _ h => by cases h),
    hEmp, hWarn, hConsec, hPeerAl, rfl, hUnp, hHsEn, hHsBuf, hWcap, hWlim,
    rfl, (fun _ _ _ h => by cases h), rfl, (fun _ _ _ h => by cases h),
    (fun h => by cases h), (fun _ => ⟨?_, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩),
    (fun ⟨_, h⟩ => by cases h)⟩
  unfold TrBufWf; dsimp only [srvCtxFailClosed, hsFailClosed,
    SSL_SERVER_CTX.set_srv_state, SSL_SERVER_CTX.set_hs, SSL_SERVER_CTX.set_in_len,
    SSL_HANDSHAKE.set_peer_pubkey]
  by_cases hb0 : ctxBase.hs.transcript.buffer = 0#64
  · left; exact hb0
  · right
    rcases hTrWf.2.1 with h0 | ⟨hcap, _, hmax⟩
    · exact absurd h0 hb0
    · refine ⟨hcap.trans (by rw [hTrL hb0]), Nat.zero_le _, by rw [hTrL hb0]; exact hmax⟩

private theorem srvCtxMatchesPure_failClosed_dch {ro : RoState} {ctxPtr : BitVec 64}
    {ctxCur : SSL_SERVER_CTX} {hsBufBs trBuf trBuf' : List UInt8}
    {stCur : SrvPureState} (alert : BitVec 32)
    (hDead : stCur.dead = false)
    (hM : SrvCtxMatchesPure ro ctxPtr ctxCur hsBufBs trBuf stCur)
    (hTrL : ctxCur.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) :
    SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctxCur alert) hsBufBs trBuf'
      (srvFailPure stCur alert) := by
  have hSelf : (ctxCur.set_hs (ctxCur.hs.set_peer_pubkey ctxCur.hs.peer_pubkey)).set_in_len
      ctxCur.in_len = ctxCur := by
    cases ctxCur; rename_i hs _ _ _ _ _ _ _; cases hs; rfl
  have h := srvCtxMatchesPure_failClosed_pk_dch (pk' := ctxCur.hs.peer_pubkey)
    (sLen := ctxCur.in_len) alert hDead hM hTrL
  simpa [hSelf] using h

private theorem srvCtxMatchesPure_set_unp_dch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    SrvCtxMatchesPure ro ctxPtr (ctx.set_hs (ctx.hs.set_hs_has_unprocessed 1#8)) hsBufBs trBuf
      { st with hsHasUnprocessed := true } := by
  rcases hM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, (by decide : decide (1#8 ≠ 0#8) = true), h31,
    h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

private theorem srvCtxMatchesPure_peerX_dch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    {ox : Option (List UInt8)} {sLen : BitVec 64}
    (hOx : ∀ x, ox = some x → x.length = 32)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    let hs1 := match ox with
      | some x => ctx.hs.set_peer_pubkey (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 x)
      | none => ctx.hs
    SrvCtxMatchesPure ro ctxPtr ((ctx.set_hs hs1).set_in_len sLen) hsBufBs trBuf
      { st with peerPubX := ox.getD st.peerPubX } := by
  rcases hM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41⟩
  cases ox with
  | none =>
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
      h37, h38, h39, h40, h41⟩
  | some x =>
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, c0ArrToByteList_fromBytes 32 x (hOx x rfl), h21, h22, h23, h24, h25, h26, h27, h28, h29,
      h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

private theorem srvCtxMatchesPure_peerP_dch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf p : List UInt8} {st : SrvPureState}
    (hpL : p.length = 65) (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    SrvCtxMatchesPure ro ctxPtr
      (ctx.set_hs (ctx.hs.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p)))
      hsBufBs trBuf { st with peerPubP := p } := by
  rcases hM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, _, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, c0ArrToByteList_fromBytes 65 p hpL, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
    h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

private theorem srvCtxMatchesPure_ch1_base_dch {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf sid : List UInt8} {st : SrvPureState}
    {cipher : BitVec 16} {grpBits : BitVec 8} {ox : Option (List UInt8)}
    (hSidLe : sid.length ≤ 32) (hOx : ∀ x, ox = some x → x.length = 32)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    let hs1 := match ox with
      | some x => ctx.hs.set_peer_pubkey (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 x)
      | none => ctx.hs
    let selGrp : BitVec 16 := if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16
    let hLen : BitVec 8 := if cipher == 0x1302#16 then 48#8 else 32#8
    let kLen : BitVec 8 := if cipher == 0x1301#16 then 16#8 else 32#8
    let hs2 :=
      ((((hs1.set_cipher_id cipher).set_hash_len hLen).set_key_len kLen).set_legacy_session_id_len
        (BitVec.ofNat 8 sid.length)).set_selected_group selGrp
    let ctx2 := (ctx.set_hs hs2).set_in_len (BitVec.ofNat 64 sid.length)
    let ctx3 := if 0 < sid.length then
        ctx2.set_hs (ctx2.hs.set_legacy_session_id (c0ArrSetPrefix ctx2.hs.legacy_session_id sid))
      else ctx2
    let st1 := { st with peerPubX := ox.getD st.peerPubX }
    SrvCtxMatchesPure ro ctxPtr ctx3 hsBufBs trBuf
      { st1 with
        cipherId := cipher, hashLen := if cipher == 0x1302#16 then 48 else 32,
        keyLen := if cipher == 0x1301#16 then 16 else 32,
        legacySidLen := BitVec.ofNat 8 sid.length,
        legacySid := if sid.length > 0 then sid ++ st.legacySid.drop sid.length else st.legacySid,
        selectedGroup := selGrp, hsSecrets? := none, resumptionSecret? := none } := by
  have hHL : (if cipher == 0x1302#16 then (48#8 : BitVec 8) else 32#8).toNat =
      if cipher == 0x1302#16 then 48 else 32 := by split <;> rfl
  have hKL : (if cipher == 0x1301#16 then (16#8 : BitVec 8) else 32#8).toNat =
      if cipher == 0x1301#16 then 16 else 32 := by split <;> rfl
  have hM1 := srvCtxMatchesPure_peerX_dch (sLen := BitVec.ofNat 64 sid.length) hOx hM
  cases ox with
  | none =>
    dsimp only at hM1 ⊢
    rcases hM1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, hSid0, h16, h17, h18,
      h19, h20, h21, h22, _, _, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
      h38, h39, h40, h41⟩
    by_cases hpos : 0 < sid.length
    · rw [ite_eq_left hpos, ite_eq_left hpos]
      have hSidSet : c0ArrToByteList (c0ArrSetPrefix ctx.hs.legacy_session_id sid) =
          sid ++ st.legacySid.drop sid.length := by
        unfold c0ArrSetPrefix
        have harrL : (sid ++ (c0ArrToByteList ctx.hs.legacy_session_id).drop sid.length).length =
            32 := by rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega
        have hSid0' : c0ArrToByteList ctx.hs.legacy_session_id = st.legacySid := hSid0
        rw [c0ArrToByteList_fromBytes 32 _ harrL, hSid0']
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl, hHL, hKL, rfl, hSidSet, h16, h17,
        h18, h19, h20, h21, h22, (fun _ h => by cases h), (fun _ h => by cases h), h25, h26, h27,
        h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩
    · rw [ite_eq_right hpos, ite_eq_right hpos]
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl, hHL, hKL, rfl, hSid0, h16, h17, h18,
        h19, h20, h21, h22, (fun _ h => by cases h), (fun _ h => by cases h), h25, h26, h27, h28,
        h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩
  | some x =>
    dsimp only at hM1 ⊢
    rcases hM1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, hSid0, h16, h17, h18,
      h19, h20, h21, h22, _, _, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
      h38, h39, h40, h41⟩
    by_cases hpos : 0 < sid.length
    · rw [ite_eq_left hpos, ite_eq_left hpos]
      have hSidSet : c0ArrToByteList (c0ArrSetPrefix ctx.hs.legacy_session_id sid) =
          sid ++ st.legacySid.drop sid.length := by
        unfold c0ArrSetPrefix
        have harrL : (sid ++ (c0ArrToByteList ctx.hs.legacy_session_id).drop sid.length).length =
            32 := by rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega
        have hSid0' : c0ArrToByteList ctx.hs.legacy_session_id = st.legacySid := hSid0
        rw [c0ArrToByteList_fromBytes 32 _ harrL, hSid0']
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl, hHL, hKL, rfl, hSidSet, h16, h17,
        h18, h19, h20, h21, h22, (fun _ h => by cases h), (fun _ h => by cases h), h25, h26, h27,
        h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩
    · rw [ite_eq_right hpos, ite_eq_right hpos]
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl, hHL, hKL, rfl, hSid0, h16, h17, h18,
        h19, h20, h21, h22, (fun _ h => by cases h), (fun _ h => by cases h), h25, h26, h27, h28,
        h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

private theorem chCtxUpdate_matches_pure {ro : RoState} {ctxPtr outPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {st : SrvPureState} {chBs certDer hsBufBs trBuf sid : List UInt8}
    {cipher : BitVec 16} {grpBits : BitVec 8} {ox op : Option (List UInt8)}
    {prc : BitVec 32} {hs1 : SSL_HANDSHAKE}
    (hDead : st.dead = false) (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hPre : SrvPlainChPre st chBs.length certDer.length)
    (hCh0 : chBs.getD 0 0 = 1) (hLenEq : 4 + (beU24 chBs 1).toNat = chBs.length)
    (hParse : chpParseChCorePure (chBs.drop 4) = .ok cipher sid grpBits ox op)
    (hPair : chCtxUpdate ctx.hs cipher sid grpBits ox op = (prc, hs1)) :
    let ctx2 := (ctx.set_hs hs1).set_in_len (BitVec.ofNat 64 sid.length)
    let ctx3 := if ctx.hs.hrr_received = 0#8 ∧ 0 < sid.length then
        ctx2.set_hs (ctx2.hs.set_legacy_session_id (c0ArrSetPrefix ctx2.hs.legacy_session_id sid))
      else ctx2
    let res := srvDispatchChPure st certDer (c0ArrToByteList ctx.cred.priv_seed) chBs
      (decide (outPtr ≠ 0#64))
    sid.length ≤ 32 ∧ SrvCtxBufPreserved ctx2 ctx ∧ ctx2.hs.hs_buf_len = ctx.hs.hs_buf_len ∧
    ctx2.hs.hrr_received = ctx.hs.hrr_received ∧ ctx2.hs.transcript = ctx.hs.transcript ∧
    ctx2.hs.read_aead = ctx.hs.read_aead ∧ ctx2.hs.write_aead = ctx.hs.write_aead ∧
    ((prc = -47#32 ∧ ∃ st1, st1.dead = false ∧
        SrvCtxMatchesPure ro ctxPtr ctx2 hsBufBs trBuf st1 ∧
        res = ⟨-47#32, srvFailPure st1 47#32, []⟩) ∨
     (prc = 2#32 ∧ ∃ st3 sid3, st3.dead = false ∧
        SrvCtxMatchesPure ro ctxPtr ctx3 hsBufBs trBuf st3 ∧
        SrvPlainChPre st3 chBs.length certDer.length ∧
        sid3.length = sid.length ∧
        (0 < sid3.length → sid3 = (c0ArrToByteList ctx3.hs.legacy_session_id).take sid3.length) ∧
        res = srvSendHrrPure st3 chBs sid3 (decide (outPtr ≠ 0#64))) ∨
     (prc = 1#32 ∧ ∃ st3, st3.dead = false ∧
        SrvCtxMatchesPure ro ctxPtr ctx3 hsBufBs trBuf st3 ∧
        SrvPlainChPre st3 chBs.length certDer.length ∧
        st3.legacySidLen.toNat ≤ 32 ∧
        res = (if !decide (outPtr ≠ 0#64) then ⟨-80#32, st3, []⟩
               else match srvFlightPure st3 certDer (c0ArrToByteList ctx.cred.priv_seed) chBs
                      0 16384 with
                 | .ok _ fl stF => ⟨1#32, stF, fl⟩
                 | .err al _ stF => ⟨-al, stF, []⟩))) := by
  have hProps := chpParseChCorePure_props (chBs.drop 4)
  rw [hParse] at hProps
  obtain ⟨_, hSidLe, hOx, hOp⟩ := hProps
  obtain ⟨_, hHrrEq, hCidEq, hGrpEq, hSidLenEq, hSidEq, _, _⟩ := srvCtxMatchesPure_proj_dch hDead hM
  have hDispHead : srvDispatchChPure st certDer (c0ArrToByteList ctx.cred.priv_seed) chBs
      (decide (outPtr ≠ 0#64)) =
      let runFlight (stX : SrvPureState) : SrvStepRes :=
        if !decide (outPtr ≠ 0#64) then ⟨-80#32, stX, []⟩
        else match srvFlightPure stX certDer (c0ArrToByteList ctx.cred.priv_seed) chBs 0 16384 with
          | .ok _ flightBs stF => ⟨1#32, stF, flightBs⟩
          | .err al _ stF => ⟨-al, stF, []⟩
      let st1 := { st with peerPubX := ox.getD st.peerPubX }
      if st.hrrReceived then
        let curSid := st.legacySid.take st.legacySidLen.toNat
        let sidOk : Bool :=
          (cipher == st.cipherId) && (sid.length == st.legacySidLen.toNat) &&
          (sid.length == 0 || (sid == curSid))
        if !sidOk then ⟨-47#32, srvFailPure st1 47#32, []⟩
        else if st.selectedGroup == 0x0017#16 then
          match op with
          | some p => runFlight { st1 with peerPubP := p }
          | none => srvSendHrrPure st1 chBs curSid (decide (outPtr ≠ 0#64))
        else if ox.isSome then runFlight st1
        else srvSendHrrPure st1 chBs curSid (decide (outPtr ≠ 0#64))
      else
        let selGrp : BitVec 16 := if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16
        let stBase : SrvPureState :=
          { st1 with
            cipherId := cipher, hashLen := if cipher == 0x1302#16 then 48 else 32,
            keyLen := if cipher == 0x1301#16 then 16 else 32,
            legacySidLen := BitVec.ofNat 8 sid.length,
            legacySid :=
              if sid.length > 0 then sid ++ st.legacySid.drop sid.length else st.legacySid,
            selectedGroup := selGrp, hsSecrets? := none, resumptionSecret? := none }
        if selGrp == 0x0017#16 then
          match op with
          | some p => runFlight { stBase with peerPubP := p }
          | none => srvSendHrrPure stBase chBs sid (decide (outPtr ≠ 0#64))
        else if ox.isSome then runFlight stBase
        else srvSendHrrPure stBase chBs sid (decide (outPtr ≠ 0#64)) := by
    unfold srvDispatchChPure
    rw [ite_eq_right (Classical.not_not.mpr hCh0)]
    dsimp only
    rw [ite_eq_right (by omega : ¬ 4 + (beU24 chBs 1).toNat < chBs.length),
      ite_eq_right (by omega : ¬ 4 + (beU24 chBs 1).toNat ≠ chBs.length)]
    simp only [hParse]; cases op <;> rfl
  let hs0 := match ox with
    | some x => ctx.hs.set_peer_pubkey (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 x)
    | none => ctx.hs
  have h1Pres : SrvCtxBufPreserved ((ctx.set_hs hs0).set_in_len (BitVec.ofNat 64 sid.length)) ctx ∧
      hs0.hs_buf_len = ctx.hs.hs_buf_len ∧ hs0.hrr_received = ctx.hs.hrr_received ∧
      hs0.transcript = ctx.hs.transcript ∧ hs0.read_aead = ctx.hs.read_aead ∧
      hs0.write_aead = ctx.hs.write_aead ∧ hs0.legacy_session_id = ctx.hs.legacy_session_id := by
    dsimp only [hs0]; cases ox <;> exact ⟨srvCtxBufPreserved_refl ctx, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hBP1, hhl1, hhrr1, htr1, hra1, hwa1, hls1⟩ := h1Pres
  unfold chCtxUpdate at hPair
  dsimp only at hPair ⊢
  by_cases hh : ctx.hs.hrr_received ≠ 0#8
  · have hHrrT : st.hrrReceived = true := by rw [← hHrrEq, decide_eq_true hh]
    have hSidLeSt : st.legacySidLen.toNat ≤ 32 := hPre.2.1 hHrrT
    have hNotCopy : ¬ (ctx.hs.hrr_received = 0#8 ∧ 0 < sid.length) := fun h => hh h.1
    rw [ite_eq_left hh] at hPair
    rw [ite_eq_right hNotCopy, hDispHead, ite_eq_left hHrrT]
    let curSid := st.legacySid.take st.legacySidLen.toNat
    have hSidOkEq :
        ((cipher == ctx.hs.cipher_id) && (sid.length == ctx.hs.legacy_session_id_len.toNat) &&
          (sid.length == 0 ||
            (sid == (c0ArrToByteList ctx.hs.legacy_session_id).take sid.length))) =
        ((cipher == st.cipherId) && (sid.length == st.legacySidLen.toNat) &&
          (sid.length == 0 || (sid == curSid))) := by
      dsimp only [curSid]; rw [hCidEq, hSidLenEq, hSidEq]
      by_cases hlen : sid.length = st.legacySidLen.toNat
      · simp [hlen]
      · simp [beq_false_of_ne hlen]
    rw [hSidOkEq] at hPair
    let st1 := { st with peerPubX := ox.getD st.peerPubX }
    have hM1 : SrvCtxMatchesPure ro ctxPtr
        ((ctx.set_hs hs0).set_in_len (BitVec.ofNat 64 sid.length)) hsBufBs trBuf st1 := by
      have h := srvCtxMatchesPure_peerX_dch (sLen := BitVec.ofNat 64 sid.length) hOx hM
      cases ox <;> exact h
    by_cases hok : ((cipher == st.cipherId) && (sid.length == st.legacySidLen.toNat) &&
        (sid.length == 0 || (sid == curSid))) = true
    · rw [hok] at hPair
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPair
      dsimp only
      rw [show ((cipher == st.cipherId) && (sid.length == st.legacySidLen.toNat) &&
          (sid.length == 0 || (sid == st.legacySid.take st.legacySidLen.toNat))) = true from hok]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hLenSid : sid.length = st.legacySidLen.toNat := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.2
      have hCurLen : curSid.length = sid.length := by
        dsimp only [curSid]; rw [List.length_take, ← hSidEq, c0ArrToByteList_length]; omega
      by_cases hg17 : ctx.hs.selected_group = 0x0017#16
      · have hg17b : (ctx.hs.selected_group == 0x0017#16) = true := beq_iff_eq.mpr hg17
        have hg17s : (st.selectedGroup == 0x0017#16) = true := by rw [← hGrpEq]; exact hg17b
        simp only [hg17b, ↓reduceIte] at hPair
        simp only [hg17s, ↓reduceIte]
        cases op with
        | none =>
          dsimp only at hPair; injection hPair with hprc hhs; subst hprc; subst hhs
          refine ⟨hSidLe, hBP1, hhl1, hhrr1, htr1, hra1, hwa1,
            Or.inr (Or.inl ⟨rfl, st1, curSid, hDead, hM1, hPre, hCurLen, fun _ => by
              change curSid = (c0ArrToByteList hs0.legacy_session_id).take curSid.length
              rw [hls1, hSidEq, hCurLen, hLenSid], rfl⟩)⟩
        | some p =>
          dsimp only at hPair; injection hPair with hprc hhs; subst hprc; subst hhs
          have hMP : SrvCtxMatchesPure ro ctxPtr
              ((ctx.set_hs
                (hs0.set_peer_ecdhe_p256
                  (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p))).set_in_len
                (BitVec.ofNat 64 sid.length)) hsBufBs trBuf { st1 with peerPubP := p } := by
            have h := srvCtxMatchesPure_peerP_dch (hOp p rfl) hM1
            cases ox <;> exact h
          refine ⟨hSidLe, by cases ox <;> exact srvCtxBufPreserved_refl ctx,
            by cases ox <;> rfl, by cases ox <;> rfl, by cases ox <;> rfl,
            by cases ox <;> rfl, by cases ox <;> rfl,
            Or.inr (Or.inr ⟨rfl, { st1 with peerPubP := p }, hDead, hMP, hPre, hSidLeSt, rfl⟩)⟩
      · have hg17b : (ctx.hs.selected_group == 0x0017#16) = false := beq_false_of_ne hg17
        have hg17s : (st.selectedGroup == 0x0017#16) = false := by rw [← hGrpEq]; exact hg17b
        simp only [hg17b, Bool.false_eq_true, ↓reduceIte] at hPair
        simp only [hg17s, Bool.false_eq_true, ↓reduceIte]
        injection hPair with hprc hhs; subst hprc; subst hhs
        cases ox with
        | none =>
          refine ⟨hSidLe, hBP1, hhl1, hhrr1, htr1, hra1, hwa1,
            Or.inr (Or.inl ⟨rfl, st1, curSid, hDead, hM1, hPre, hCurLen, fun _ => by
              change curSid = (c0ArrToByteList hs0.legacy_session_id).take curSid.length
              rw [hls1, hSidEq, hCurLen, hLenSid], rfl⟩)⟩
        | some x =>
          refine ⟨hSidLe, hBP1, hhl1, hhrr1, htr1, hra1, hwa1,
            Or.inr (Or.inr ⟨rfl, st1, hDead, hM1, hPre, hSidLeSt, rfl⟩)⟩
    · have hokF : ((cipher == st.cipherId) && (sid.length == st.legacySidLen.toNat) &&
          (sid.length == 0 || (sid == curSid))) = false := Bool.eq_false_iff.mpr hok
      rw [hokF] at hPair
      simp only [Bool.not_false, ↓reduceIte] at hPair
      dsimp only
      rw [show ((cipher == st.cipherId) && (sid.length == st.legacySidLen.toNat) &&
          (sid.length == 0 || (sid == st.legacySid.take st.legacySidLen.toNat))) = false from hokF]
      simp only [Bool.not_false, ↓reduceIte]
      injection hPair with hprc hhs; subst hprc; subst hhs
      exact ⟨hSidLe, hBP1, hhl1, hhrr1, htr1, hra1, hwa1, Or.inl ⟨rfl, st1, hDead, hM1, rfl⟩⟩
  · have hh0 : ctx.hs.hrr_received = 0#8 := Classical.not_not.mp hh
    have hHrrF : st.hrrReceived = false := by rw [← hHrrEq, decide_eq_false hh]
    rw [ite_eq_right hh] at hPair
    rw [hDispHead, ite_eq_right (by rw [hHrrF]; decide)]
    have hCopyIff : (ctx.hs.hrr_received = 0#8 ∧ 0 < sid.length) ↔ 0 < sid.length :=
      ⟨fun h => h.2, fun h => ⟨hh0, h⟩⟩
    simp only [hCopyIff]
    let selGrp : BitVec 16 := if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16
    let hLen : BitVec 8 := if cipher == 0x1302#16 then 48#8 else 32#8
    let kLen : BitVec 8 := if cipher == 0x1301#16 then 16#8 else 32#8
    let hs2 : SSL_HANDSHAKE :=
      ((((hs0.set_cipher_id cipher).set_hash_len hLen).set_key_len kLen).set_legacy_session_id_len
        (BitVec.ofNat 8 sid.length)).set_selected_group selGrp
    let st1 := { st with peerPubX := ox.getD st.peerPubX }
    let stBase : SrvPureState :=
      { st1 with
        cipherId := cipher, hashLen := if cipher == 0x1302#16 then 48 else 32,
        keyLen := if cipher == 0x1301#16 then 16 else 32,
        legacySidLen := BitVec.ofNat 8 sid.length,
        legacySid :=
          if sid.length > 0 then sid ++ st.legacySid.drop sid.length else st.legacySid,
        selectedGroup := selGrp, hsSecrets? := none, resumptionSecret? := none }
    have hMBase := srvCtxMatchesPure_ch1_base_dch (cipher := cipher) (grpBits := grpBits) hSidLe
      hOx hM
    have hPreBase : SrvPlainChPre stBase chBs.length certDer.length := by
      refine ⟨hPre.1, (fun h => by rw [hHrrF] at h; cases h), hPre.2.2.1,
        (fun h => by rw [hHrrF] at h; cases h), hPre.2.2.2.2.1, fun hst hne => ?_⟩
      obtain ⟨_, _, hcs, _⟩ := hPre.2.2.2.2.2 hst hne
      have hnone := (hPre.2.2.2.2.1 hHrrF).1
      rw [hnone] at hcs; cases hcs
    have hSidLenB : stBase.legacySidLen.toNat ≤ 32 := by
      change (BitVec.ofNat 8 sid.length).toNat ≤ 32
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sid.length < 2 ^ 8)]; exact hSidLe
    have hSidAfter : ∀ (hsB : SSL_HANDSHAKE),
        0 < sid.length →
        sid = (c0ArrToByteList (c0ArrSetPrefix hsB.legacy_session_id sid)).take sid.length :=
      fun _ _ => (c0ArrSetPrefix_take _ _ hSidLe).symm
    by_cases hg : (grpBits &&& 2#8) ≠ 0#8
    · have hSel1d : selGrp = 0x001d#16 := ite_eq_left hg
      have hne17 : (selGrp == 0x0017#16) = false := by rw [hSel1d]; decide
      rw [ite_eq_right (by dsimp only [selGrp] at hne17; rw [hne17]; decide)] at hPair ⊢
      injection hPair with hprc hhs; subst hprc; subst hhs
      cases ox with
      | none =>
        refine ⟨hSidLe, srvCtxBufPreserved_refl ctx, rfl, rfl, rfl, rfl, rfl,
          Or.inr (Or.inl ⟨rfl, stBase, sid, hDead, hMBase, hPreBase, rfl, fun hpos => by
            rw [ite_eq_left hpos]; exact hSidAfter _ hpos, rfl⟩)⟩
      | some x =>
        refine ⟨hSidLe, srvCtxBufPreserved_refl ctx, rfl, rfl, rfl, rfl, rfl,
          Or.inr (Or.inr ⟨rfl, stBase, hDead, hMBase, hPreBase, hSidLenB, rfl⟩)⟩
    · have hSel17 : selGrp = 0x0017#16 := ite_eq_right hg
      have heq17 : (selGrp == 0x0017#16) = true := by rw [hSel17]; decide
      rw [ite_eq_left (by dsimp only [selGrp] at heq17; exact heq17)] at hPair ⊢
      cases op with
      | none =>
        dsimp only at hPair; injection hPair with hprc hhs; subst hprc; subst hhs
        refine ⟨hSidLe, by cases ox <;> exact srvCtxBufPreserved_refl ctx,
          by cases ox <;> rfl, by cases ox <;> rfl, by cases ox <;> rfl,
          by cases ox <;> rfl, by cases ox <;> rfl,
          Or.inr (Or.inl ⟨rfl, stBase, sid, hDead, hMBase, hPreBase, rfl, fun hpos => by
            rw [ite_eq_left hpos]; exact hSidAfter _ hpos, rfl⟩)⟩
      | some p =>
        dsimp only at hPair; injection hPair with hprc hhs; subst hprc; subst hhs
        let hs2P := hs2.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p)
        let ctx2P := (ctx.set_hs hs2P).set_in_len (BitVec.ofNat 64 sid.length)
        have hMP : SrvCtxMatchesPure ro ctxPtr
            (if 0 < sid.length then
              ctx2P.set_hs (ctx2P.hs.set_legacy_session_id
                (c0ArrSetPrefix ctx2P.hs.legacy_session_id sid))
             else ctx2P) hsBufBs trBuf { stBase with peerPubP := p } := by
          have h2 := srvCtxMatchesPure_peerP_dch (hOp p rfl) hMBase
          by_cases hpos : 0 < sid.length
          · rw [ite_eq_left hpos] at h2 ⊢; cases ox <;> exact h2
          · rw [ite_eq_right hpos] at h2 ⊢; cases ox <;> exact h2
        refine ⟨hSidLe, by cases ox <;> exact srvCtxBufPreserved_refl ctx,
          by cases ox <;> rfl, by cases ox <;> rfl, by cases ox <;> rfl,
          by cases ox <;> rfl, by cases ox <;> rfl,
          Or.inr (Or.inr ⟨rfl, { stBase with peerPubP := p }, hDead, hMP, hPreBase, hSidLenB, rfl⟩)⟩

private theorem srv_dispatch_fail_exit2 (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    {ctxPtr outPtr outLenPtr pSidBuf pSidLen : BitVec 64} {outCap : Nat}
    {alert : BitVec 32} {ctx ctxCur : SSL_SERVER_CTX} {res : SrvStepRes}
    {hsBufBs trBuf : List UInt8} {R : Mem 64 → Prop} {m mR : Mem 64}
    {Q Qout Qloc done0 : Post [i32]} {Xloc : XPost}
    (hCtxNN : ctxPtr ≠ 0#64) (hAlertNeg : (-alert).toInt < 0)
    (hResRc : res.rc = -alert)
    (hBufP : SrvCtxBufPreserved ctxCur ctx) (hLenP : ctxCur.hs.hs_buf_len = ctx.hs.hs_buf_len)
    (hTrWf : TrBufWf ctxCur.hs.transcript trBuf) (hVtab : HsAeadVtablesRo ro m ctxCur.hs)
    (hMatchF : ∀ trBuf', (ctxCur.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) →
      SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctxCur alert) hsBufBs trBuf' res.st)
    (hDisj : m.inter ro.mem = ∅) (hmR : R mR)
    (hm : (Eq (ctxCur.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
      region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m)
    (hd0 : ∀ r mA, (∃ mB, (Eq mB ⋆ region pSidBuf 32) mA ∧ Q r mB) → done0 r mA)
    (hDone1 : ∀ r mOut, (∃ mA, (Eq mA ⋆ region pSidLen 8) mOut ∧ done0 r mA) → Qloc r mOut)
    (hQ : ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) (outLen' : BitVec 64) m',
      SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
      m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
      SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' res.st →
      (res.rc = 1#32 →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (1#32, ()) m') ∧
      (res.rc.toInt < 0 →
        (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')) :
    wpRoInd ro Γ Ψ Qout Xloc
      (.call (as := [i64, i32]) (bs := [i32]) "fsm_fail"
        (Arg.var ctxPtr, Arg.var alert, ()) fun r => .jump Qloc (Arg.var r.fst, ())) m := by
  have htbEq : TrBufMem ctxCur.hs.transcript trBuf = TrBufMem ctx.hs.transcript trBuf := by
    unfold TrBufMem; rw [hBufP.1.2.2.2.2.2.2.2.1]
  have hm' : (Eq (ctxCur.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBuf ⋆
      (SrvWorkMem ctx.hs hsBufBs ⋆ (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR)) m := by
    rw [htbEq]; fperm hm
  obtain ⟨m12, mRest, hu, hd, hm12, hmRest⟩ := sep_iff.mp (by fperm hm' :
    ((Eq (ctxCur.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBuf) ⋆
      (SrvWorkMem ctx.hs hsBufBs ⋆ (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR)) m)
  have hmEq : (Eq (ctxCur.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBuf ⋆ Eq mRest) m := by
    have h := sep_iff.mpr ⟨m12, mRest, hu, hd, hm12, rfl⟩; fperm h
  let trBuf' :=
    if ctxCur.hs.transcript.buffer ≠ 0#64 ∧ ctxCur.hs.transcript.buffer_len ≠ 0#64 then
      List.replicate ctxCur.hs.transcript.buffer_len.toNat 0 ++
        trBuf.drop ctxCur.hs.transcript.buffer_len.toNat
    else trBuf
  have htrL : ctxCur.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length := by
    intro hb; dsimp only [trBuf']; split
    · rcases hTrWf with h0 | ⟨_, hle, _⟩
      · exact absurd h0 hb
      · rw [List.length_append, List.length_replicate, List.length_drop]; omega
    · rfl
  refine ⟨fun r m' => r = (-alert, ()) ∧
      (Eq ((srvCtxFailClosed ctxCur alert).At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBuf' ⋆
        Eq mRest) m',
    Xloc, hFail _ m _ Xloc ⟨ctxCur, trBuf, Eq mRest, hCtxNN, hTrWf, hVtab, hmEq,
      fun m' hm' => ⟨rfl, hm'⟩⟩,
    fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hmF⟩ => ?_, fun _ _ _ _ hx => hx⟩
  cases hrc
  have hdom : ∀ k, k ∈ m ↔ k ∈ m' :=
    sep_same_dom_srv (A1 := Eq (ctxCur.At ctxPtr))
      (A2 := Eq ((srvCtxFailClosed ctxCur alert).At ctxPtr))
      (B1 := TrBufMem ctxCur.hs.transcript trBuf ⋆ Eq mRest)
      (B2 := TrBufMem ctxCur.hs.transcript trBuf' ⋆ Eq mRest)
      (fun _ _ h1 h2 => by
        subst h1; subst h2; exact at_same_dom_of_len_srv (by simp [SSL_SERVER_CTX.toBytes_length]))
      (fun _ _ h1 h2 => sep_same_dom_srv
        (trBufMem_same_dom_srv rfl fun hb => (htrL hb).symm) eq_same_dom_srv h1 h2)
      (by fperm hmEq) (by fperm hmF)
  have hDisj' := mem_inter_ro_of_same_dom_srv hdom hDisj
  have htb' : TrBufMem ctxCur.hs.transcript trBuf' = TrBufMem ctx.hs.transcript trBuf' := by
    unfold TrBufMem; rw [hBufP.1.2.2.2.2.2.2.2.1]
  have hmFull : ((Eq ((srvCtxFailClosed ctxCur alert).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf' ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
      Eq mR) ⋆ region pSidBuf 32 ⋆ region pSidLen 8) m' := by
    obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp (by fperm hmF :
      ((Eq ((srvCtxFailClosed ctxCur alert).At ctxPtr) ⋆
        TrBufMem ctxCur.hs.transcript trBuf') ⋆ Eq mRest) m')
    subst hmb
    have h2 := sep_iff.mpr ⟨ma, mRest, hua, hda, hma, hmRest⟩
    rw [htb'] at h2; fperm h2
  have ⟨hFCP, hFCL⟩ := srvCtxFailClosed_bufPreserved ctxCur alert
  have hBufTot := srvCtxBufPreserved_trans hFCP hBufP
  refine hDone1 (-alert, ()) m' (stackalloc_exit2_disj pSidBuf pSidLen hmFull hDisj'
    (hd0 (-alert, ())) fun mD hmD hDisjD => ?_)
  have hVtF : HsAeadVtablesRo ro mD (srvCtxFailClosed ctxCur alert).hs :=
    ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  rw [← hResRc]
  refine (hQ (srvCtxFailClosed ctxCur alert) trBuf' 0#64 mD hBufTot (hFCL.trans hLenP) hDisjD hVtF
    (hMatchF trBuf' htrL)).2 (hResRc ▸ hAlertNeg) (fun _ => Nat.zero_le _) (fun _ => rfl) ?_
  obtain ⟨ma, mb, hua, hda, hma, rfl⟩ := sep_iff.mp (by fperm hmD :
    ((Eq ((srvCtxFailClosed ctxCur alert).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf' ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64) ⋆
      Eq mR) mD)
  have h := sep_iff.mpr ⟨ma, mR, hua, hda, hma, hmR⟩; fperm h

private theorem srv_dispatch_hrr_call (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSendHrr : Γ.Has "srv_send_hrr" (srvSendHrrSpec ro))
    {ctxPtr chPtr chTotal sidPtrArg outPtr outLenPtr pSidBuf pSidLen : BitVec 64} {outCap : Nat}
    {ctx ctx3 : SSL_SERVER_CTX} {st3 : SrvPureState} {res : SrvStepRes}
    {chBs sid3 certDer hsBufBs trBuf : List UInt8} {R : Mem 64 → Prop} {m mR : Mem 64}
    {Q Qout Qloc done0 : Post [i32]} {Xloc : XPost}
    (hSidArg : sidPtrArg = ctxPtr + 2280#64)
    (hCtxV : CtxPtrValid ctxPtr) (hVtab : HsAeadVtablesRo ro m ctx3.hs)
    (hDead3 : st3.dead = false) (hMatch3 : SrvCtxMatchesPure ro ctxPtr ctx3 hsBufBs trBuf st3)
    (hPre3 : SrvPlainChPre st3 chBs.length certDer.length)
    (hEvpMd : EvpMdRo ro) (hHrrRo : HrrRandomSrvRo ro)
    (hChL : chBs.length = chTotal.toNat) (hSidL : sid3.length = ctx3.in_len.toNat)
    (hInLe : ctx3.in_len.toNat ≤ 32) (hOutLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hSidMatch : 0 < sid3.length →
      sid3 = (c0ArrToByteList ctx3.hs.legacy_session_id).take sid3.length)
    (hBufP : SrvCtxBufPreserved ctx3 ctx) (hLenP : ctx3.hs.hs_buf_len = ctx.hs.hs_buf_len)
    (hResEq : res = srvSendHrrPure st3 chBs sid3 (decide (outPtr ≠ 0#64)))
    (hChTr : TrFrameBytesReadable ro m (SrvWorkMem ctx.hs hsBufBs ⋆ Eq mR) chPtr chBs)
    (hDisj : m.inter ro.mem = ∅) (hmR : R mR)
    (hm : (Eq (ctx3.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
      region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m)
    (hd0 : ∀ r mA, (∃ mB, (Eq mB ⋆ region pSidBuf 32) mA ∧ Q r mB) → done0 r mA)
    (hDone1 : ∀ r mOut, (∃ mA, (Eq mA ⋆ region pSidLen 8) mOut ∧ done0 r mA) → Qloc r mOut)
    (hQ : ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) (outLen' : BitVec 64) m',
      SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
      m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
      SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' res.st →
      (res.rc = 1#32 →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (1#32, ()) m') ∧
      (res.rc.toInt < 0 →
        (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')) :
    wpRoInd ro Γ Ψ Qout Xloc
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32]) "srv_send_hrr"
        (Arg.var ctxPtr, Arg.var chPtr, Arg.var chTotal, Arg.var sidPtrArg,
          Arg.var outPtr, Arg.var outLenPtr, ()) fun r => .jump Qloc (Arg.var r.fst, ())) m := by
  let Rhrr : Mem 64 → Prop :=
    (SrvWorkMem ctx.hs hsBufBs ⋆ Eq mR) ⋆ region pSidBuf 32 ⋆ region pSidLen 8
  have htb3 : TrBufMem ctx3.hs.transcript trBuf = TrBufMem ctx.hs.transcript trBuf := by
    unfold TrBufMem; rw [hBufP.1.2.2.2.2.2.2.2.1]
  have hChRhrr : TrFrameBytesReadable ro m Rhrr chPtr chBs := fun mr hmr => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by dsimp only [Rhrr] at hmr; fperm hmr :
      ((SrvWorkMem ctx.hs hsBufBs ⋆ Eq mR) ⋆ (region pSidBuf 32 ⋆ region pSidLen 8)) mr)
    obtain ⟨R', hR'⟩ := hChTr m1 h1
    have h3 := sep_iff.mpr ⟨m1, m2, hu, hd, hR', h2⟩
    exact ⟨R' ⋆ (region pSidBuf 32 ⋆ region pSidLen 8), by fperm h3⟩
  have hCidRel3 : ∀ c, cipherIdToCipher? st3.cipherId = some c →
      ((st3.btCid? = none ∧ st3.bt.md? = none) ∨
        (st3.btCid? = some c ∧ st3.bt.md? = some c.hash)) ∧
      st3.bt.buffer.length + st3.bt.hashedMsgs.length + chBs.length + 256 <
        maxHashMsgBytes c.hash := by
    intro c hc
    have hAlign : (st3.btCid? = none ∧ st3.bt.md? = none) ∨
        (st3.btCid? = some c ∧ st3.bt.md? = some c.hash) := by
      cases hh : st3.hrrReceived with
      | false => exact Or.inl (hPre3.2.2.2.2.1 hh)
      | true => exact hPre3.2.2.2.1 hh c hc
    refine ⟨hAlign, ?_⟩
    have hb := hPre3.2.2.1 c (hAlign.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
    omega
  have hOutCapHrr : outPtr ≠ 0#64 →
      (emitShRecBytes st3.selectedGroup st3.cipherId true sid3 kHelloRetryRequest
        st3.ecdhePublicX st3.ecdhePublicP).length + 6 ≤ outCap ∧ outCap ≤ 2 ^ 64 := by
    intro hOutNN
    obtain ⟨h16, hnw⟩ := hOutCap hOutNN
    have h1 : (emitShRecBytes st3.selectedGroup st3.cipherId true sid3 kHelloRetryRequest
        st3.ecdhePublicX st3.ecdhePublicP).length = 61 + sid3.length :=
      emitShRecBytes_hrr_len _ _ _ _ _ _ (by decide)
    omega
  refine ⟨Qloc, Xloc, hSendHrr _ m Qloc Xloc ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
  dsimp only [srvSendHrrSpec, vals, Arg.val]
  refine ⟨ctx3, st3, chBs, sid3, hsBufBs, trBuf, outCap, Rhrr, hCtxV, hVtab, hDead3, hMatch3,
    hEvpMd, hHrrRo, hChL, hSidL, hInLe, hOutLenNN, hOutCapHrr, hCidRel3,
    by dsimp only [Rhrr]; rw [htb3]; fperm hm, hChRhrr,
    fun hpos => Or.inl ⟨hSidArg, hSidMatch hpos⟩, hDisj, ?_⟩
  intro ctx' trBuf' m' hBuf2 hLen2 _ hDisj' hVt' hMatch' hm'
  rw [← hResEq] at hMatch' hm' ⊢
  have htb' : TrBufMem ctx3.hs.transcript trBuf' = TrBufMem ctx.hs.transcript trBuf' := by
    unfold TrBufMem; rw [hBufP.1.2.2.2.2.2.2.2.1]
  rw [htb'] at hm'
  refine hDone1 (res.rc, ()) m' (stackalloc_exit2_disj pSidBuf pSidLen
    (by dsimp only [Rhrr] at hm'; fperm hm') hDisj' (hd0 (res.rc, ())) fun mD hmD hDisjD => ?_)
  have hBufTot := srvCtxBufPreserved_trans hBuf2 hBufP
  have hVtD : HsAeadVtablesRo ro mD ctx'.hs := hsAeadVtablesRo_of_same_aead hVt' rfl rfl hDisjD
  have hQ' := hQ ctx' trBuf' 0#64 mD hBufTot (hLen2.trans hLenP) hDisjD hVtD hMatch'
  rcases hResEq ▸ srvSendHrrPure_cases_dch st3 chBs sid3 (decide (outPtr ≠ 0#64)) with
      h1 | ⟨hNeg, hEmpty⟩
  · rw [h1]; refine hQ'.1 h1 ?_
    obtain ⟨ma, mb, hua, hda, hma, rfl⟩ := sep_iff.mp (by fperm hmD :
      ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
        SrvOutSliceMem outPtr outLenPtr outCap res.outBs) ⋆ Eq mR) mD)
    have h2 := sep_iff.mpr ⟨ma, mR, hua, hda, hma, hmR⟩; fperm h2
  · refine hQ'.2 hNeg (fun _ => Nat.zero_le _) (fun _ => rfl) ?_
    rw [hEmpty] at hmD
    have hmReg := srvOutSliceMem_empty_to_reg_dch (outPtr := outPtr) (outLenPtr := outLenPtr)
      (outCap := outCap)
      (F := Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
        Eq mR) (by fperm hmD)
    obtain ⟨ma, mb, hua, hda, hma, rfl⟩ := sep_iff.mp (by fperm hmReg :
      ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64) ⋆
        Eq mR) mD)
    have h2 := sep_iff.mpr ⟨ma, mR, hua, hda, hma, hmR⟩; fperm h2

private theorem srv_dispatch_flight_call (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSendFlight : Γ.Has "bssl_srv_send_flight" (bsslSrvSendFlightSpec ro))
    {ctxPtr chPtr chTotal outPtr outLenPtr pSidBuf pSidLen : BitVec 64} {outCap : Nat}
    {ctx ctx3 : SSL_SERVER_CTX} {st3 : SrvPureState} {res : SrvStepRes}
    {chBs certDer hsBufBs trBuf : List UInt8} {R : Mem 64 → Prop} {m mR : Mem 64}
    {Q Qout Qloc done0 : Post [i32]} {Xloc : XPost}
    (hCtxV : CtxPtrValid ctxPtr) (hVtab : HsAeadVtablesRo ro m ctx3.hs)
    (hDead3 : st3.dead = false) (hMatch3 : SrvCtxMatchesPure ro ctxPtr ctx3 hsBufBs trBuf st3)
    (hPre3 : SrvPlainChPre st3 chBs.length certDer.length) (hSidLe3 : st3.legacySidLen.toNat ≤ 32)
    (hMethRo : SrvProtocolMethodRo ro ctx3.hs.method) (hEvpMd : EvpMdRo ro)
    (hEvpAead : EvpAeadRo ro) (hChL : chBs.length = chTotal.toNat)
    (hCertL : certDer.length = ctx3.cred.cert_der_len.toNat)
    (hCertMax : certDer.length + 16640 < 2 ^ 64)
    (hWork : 2048 ≤ st3.workCap →
      ctx3.hs.work_buf ≠ 0#64 ∧ 274 ≤ st3.wlim ∧ ctx3.hs.work_buf.toNat + 274 < 2 ^ 64)
    (hOutLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hBufP : SrvCtxBufPreserved ctx3 ctx) (hLenP : ctx3.hs.hs_buf_len = ctx.hs.hs_buf_len)
    (hResEq : res =
      if !decide (outPtr ≠ 0#64) then ⟨-80#32, st3, []⟩
      else match srvFlightPure st3 certDer (c0ArrToByteList ctx.cred.priv_seed) chBs 0 16384 with
        | .ok _ fl stF => ⟨1#32, stF, fl⟩
        | .err al _ stF => ⟨-al, stF, []⟩)
    (hChSrc : (ctx3.hs.hs_buf ≠ 0#64 ∧ ctx3.hs.hs_buf_cap ≠ 0#64 ∧ chPtr = ctx3.hs.hs_buf ∧
        chBs = hsBufBs.take chTotal.toNat ∧ chTotal.toNat ≤ hsBufBs.length ∧
        hsBufBs.length < 2 ^ 64) ∨
      TrFrameBytesReadable ro m (Eq mR) chPtr chBs)
    (hCertBr : BytesReadableDisj ro (Eq mR) m ctx3.cred.cert_der certDer)
    (hDisj : m.inter ro.mem = ∅) (hmR : R mR)
    (hm : (Eq (ctx3.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
      region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m)
    (hd0 : ∀ r mA, (∃ mB, (Eq mB ⋆ region pSidBuf 32) mA ∧ Q r mB) → done0 r mA)
    (hDone1 : ∀ r mOut, (∃ mA, (Eq mA ⋆ region pSidLen 8) mOut ∧ done0 r mA) → Qloc r mOut)
    (hQ : ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) (outLen' : BitVec 64) m',
      SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
      m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
      SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' res.st →
      (res.rc = 1#32 →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (1#32, ()) m') ∧
      (res.rc.toInt < 0 →
        (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')) :
    wpRoInd ro Γ Ψ Qout Xloc
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32]) "bssl_srv_send_flight"
        (Arg.var ctxPtr, Arg.var chPtr, Arg.var chTotal, Arg.var outPtr, Arg.var outLenPtr,
          Arg.imm 16384#64, ()) fun r => .jump Qloc (Arg.var r.fst, ())) m := by
  by_cases hOut0 : outPtr = 0#64
  · have hRes80 : res = ⟨-80#32, st3, []⟩ := by rw [hResEq]; simp [hOut0]
    refine ⟨Qloc, Xloc, hSendFlight _ m Qloc Xloc ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
    dsimp only [bsslSrvSendFlightSpec, vals, Arg.val]
    rw [ite_eq_left (Or.inr (Or.inl hOut0))]
    refine hDone1 (-80#32, ()) m (stackalloc_exit2_disj pSidBuf pSidLen
      (by fperm hm) hDisj (hd0 (-80#32, ())) fun mD hmD hDisjD => ?_)
    have hVtD : HsAeadVtablesRo ro mD ctx3.hs := hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisjD
    have hQ' := hQ ctx3 trBuf 0#64 mD hBufP hLenP hDisjD hVtD (hRes80 ▸ hMatch3)
    rw [hRes80] at hQ'; dsimp only at hQ'
    refine hQ'.2 (by decide) (fun h => absurd hOut0 h) (fun _ => rfl) ?_
    obtain ⟨ma, mb, hua, hda, hma, rfl⟩ := sep_iff.mp (by fperm hmD :
      ((Eq (ctx3.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64) ⋆
        Eq mR) mD)
    have h2 := sep_iff.mpr ⟨ma, mR, hua, hda, hma, hmR⟩; fperm h2
  · obtain ⟨hOutCap16, hOutNw⟩ := hOutCap hOut0
    rw [ite_eq_right hOut0] at hm
    let Rflt : Mem 64 → Prop :=
      region (outPtr + 16384#64) (outCap - 16384) ⋆ region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR
    have hspOut : region outPtr outCap =
        (region outPtr 16384 ⋆ region (outPtr + 16384#64) (outCap - 16384)) := by
      rw [← region_split (by omega), show 16384 + (outCap - 16384) = outCap by omega]
    have hwk3 : SrvWorkMem ctx3.hs hsBufBs = SrvWorkMem ctx.hs hsBufBs := by
      unfold SrvWorkMem HsBufMem srvWlim
      rw [hBufP.1.2.2.2.1, hBufP.1.2.2.2.2.1, hBufP.1.2.2.2.2.2.1, hBufP.1.2.2.2.2.2.2.1]
    have htb3 : TrBufMem ctx3.hs.transcript trBuf = TrBufMem ctx.hs.transcript trBuf := by
      unfold TrBufMem; rw [hBufP.1.2.2.2.2.2.2.2.1]
    have hNoNull : ¬ (ctxPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64) := by
      rintro (h | h | h); · exact hCtxV.1 h
      · exact hOut0 h
      · exact hOutLenNN h
    have hHashMd : ∀ h, st3.bt.md? = some h →
        st3.bt.hashedMsgs.length + chBs.length + 256 < maxHashMsgBytes h := by
      intro h hmd
      cases h with
      | sha256 =>
        have h1 := hPre3.2.2.1 .aes128GcmSha256 (Or.inr hmd)
        dsimp only [Tls13Cipher.hash] at h1; omega
      | sha384 =>
        have h1 := hPre3.2.2.1 .aes256GcmSha384 (Or.inr hmd)
        dsimp only [Tls13Cipher.hash] at h1; omega
    have hCidRel3 : ∀ c, cipherIdToCipher? st3.cipherId = some c →
        ((st3.btCid? = none ∧ st3.bt.md? = none) ∨
          (st3.btCid? = some c ∧ st3.bt.md? = some c.hash)) ∧
        st3.bt.buffer.length + st3.bt.hashedMsgs.length + chBs.length + certDer.length + 512 <
          maxHashMsgBytes c.hash := by
      intro c hc
      have hAlign : (st3.btCid? = none ∧ st3.bt.md? = none) ∨
          (st3.btCid? = some c ∧ st3.bt.md? = some c.hash) := by
        cases hh : st3.hrrReceived with
        | false => exact Or.inl (hPre3.2.2.2.2.1 hh)
        | true => exact hPre3.2.2.2.1 hh c hc
      exact ⟨hAlign, hPre3.2.2.1 c (hAlign.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))⟩
    obtain ⟨_, _, _, _, _, _, hRandL3, _⟩ := srvCtxMatchesPure_proj_dch hDead3 hMatch3
    have hFlBnd := srvFlightPure_bounds st3 certDer (c0ArrToByteList ctx.cred.priv_seed) chBs
      0 16384 (Nat.zero_le _) hSidLe3 hRandL3 (c0ArrToByteList_length _)
    have hCred3 : ctx3.cred = ctx.cred := hBufP.2
    refine ⟨Qloc, Xloc, hSendFlight _ m Qloc Xloc ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
    dsimp only [bsslSrvSendFlightSpec, vals, Arg.val]
    rw [ite_eq_right hNoNull]
    refine ⟨ctx3, st3, chBs, certDer, hsBufBs, trBuf, 0#64, Rflt, hCtxV, hVtab, hDead3,
      hPre3.1, hMatch3, hMethRo, hEvpMd, hEvpAead, hChL, hCertL, hSidLe3,
      by rw [show (16384#64 : BitVec 64).toNat = 16384 from rfl]; omega,
      by rw [show (16384#64 : BitVec 64).toNat = 16384 from rfl]; omega,
      hWork, hHashMd, hCidRel3, hPre3.2.2.2.2.2,
      by rw [show (16384#64 : BitVec 64).toNat = 16384 from rfl, hwk3, htb3]
         rw [hspOut] at hm; dsimp only [Rflt]; fperm hm,
      hChSrc.elim Or.inl (fun h => Or.inr (trFrame_weaken_frame_fch h)),
      bytesReadableDisj_weaken_frame hCertBr, hDisj, ?_⟩
    rw [hCred3, show (0#64 : BitVec 64).toNat = 0 from rfl,
      show (16384#64 : BitVec 64).toNat = 16384 from rfl]
    cases hfl : srvFlightPure st3 certDer (c0ArrToByteList ctx.cred.priv_seed) chBs 0 16384 with
    | ok c flightBs st' =>
      rw [hfl] at hFlBnd
      have hFlLe : flightBs.length ≤ 16384 := by omega
      have hResOk : res = ⟨1#32, st', flightBs⟩ := by rw [hResEq]; simp [hOut0, hfl]
      intro ctx' trBuf' m' hBuf2 hLen2 _ hDisj' hVt' hMatch' hm'
      have htb' : TrBufMem ctx3.hs.transcript trBuf' = TrBufMem ctx.hs.transcript trBuf' := by
        unfold TrBufMem; rw [hBufP.1.2.2.2.2.2.2.2.1]
      rw [hwk3, htb'] at hm'
      simp only [BitVec.toNat_ofNat, region_zero, BitVec.add_zero, BitVec.zero_add] at hm'
      rw [Nat.mod_eq_of_lt (by omega : flightBs.length < 2 ^ 64)] at hm'
      have hMergeOut : (region (outPtr + BitVec.ofNat 64 flightBs.length)
          (16384 - flightBs.length) ⋆ region (outPtr + 16384#64) (outCap - 16384)) =
          region (outPtr + BitVec.ofNat 64 flightBs.length) (outCap - flightBs.length) := by
        have hadd : outPtr + BitVec.ofNat 64 flightBs.length +
            BitVec.ofNat 64 (16384 - flightBs.length) = outPtr + 16384#64 := by
          rw [bv64_add_ofNat_srv, show flightBs.length + (16384 - flightBs.length) = 16384 by omega]
        rw [← hadd, ← region_split (by omega),
          show 16384 - flightBs.length + (outCap - 16384) = outCap - flightBs.length by omega]
      have hm1 : ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
          TrBufMem ctx.hs.transcript trBuf' ⋆ Eq (flightBs.At outPtr) ⋆
          region (outPtr + BitVec.ofNat 64 flightBs.length) (outCap - flightBs.length) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 flightBs.length) ⋆ Eq mR) ⋆
          region pSidBuf 32 ⋆ region pSidLen 8) m' := by
        have h1 : ((region (outPtr + BitVec.ofNat 64 flightBs.length) (16384 - flightBs.length) ⋆
            region (outPtr + 16384#64) (outCap - 16384)) ⋆
            (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
              TrBufMem ctx.hs.transcript trBuf' ⋆ Eq (flightBs.At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 flightBs.length) ⋆ Eq mR) ⋆
            region pSidBuf 32 ⋆ region pSidLen 8) m' := by
          dsimp only [Rflt] at hm'; fperm hm'
        rw [hMergeOut] at h1; fperm h1
      refine hDone1 (1#32, ()) m' (stackalloc_exit2_disj pSidBuf pSidLen hm1 hDisj'
        (hd0 (1#32, ())) fun mD hmD hDisjD => ?_)
      have hBufTot := srvCtxBufPreserved_trans hBuf2 hBufP
      have hVtD : HsAeadVtablesRo ro mD ctx'.hs := hsAeadVtablesRo_of_same_aead hVt' rfl rfl hDisjD
      have hQ' := hQ ctx' trBuf' (BitVec.ofNat 64 flightBs.length) mD hBufTot (hLen2.trans hLenP)
        hDisjD hVtD (hResOk ▸ hMatch')
      rw [hResOk] at hQ'
      refine hQ'.1 rfl ?_
      obtain ⟨ma, mb, hua, hda, hma, rfl⟩ := sep_iff.mp (by fperm hmD :
        ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          Eq (flightBs.At outPtr) ⋆
          region (outPtr + BitVec.ofNat 64 flightBs.length) (outCap - flightBs.length) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 flightBs.length)) ⋆ Eq mR) mD)
      have h2 := sep_iff.mpr ⟨ma, mR, hua, hda, hma, hmR⟩
      unfold SrvOutSliceMem; rw [ite_eq_right hOut0]; fperm h2
    | err al posErr stF =>
      rw [hfl] at hFlBnd
      obtain ⟨hAlNeg, hPosErrLe, hRdNone, hWrNone⟩ := hFlBnd
      have hResErr : res = ⟨-al, stF, []⟩ := by rw [hResEq]; simp [hOut0, hfl]
      intro ctx' trBuf' m' hBuf2 hLen2 _ hDisj' hMatch' hm'
      have htb' : TrBufMem ctx3.hs.transcript trBuf' = TrBufMem ctx.hs.transcript trBuf' := by
        unfold TrBufMem; rw [hBufP.1.2.2.2.2.2.2.2.1]
      rw [hwk3, htb'] at hm'
      have hmFull : ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
          TrBufMem ctx.hs.transcript trBuf' ⋆ region outPtr outCap ⋆
          cell64 outLenPtr (BitVec.ofNat 64 posErr) ⋆ Eq mR) ⋆
          region pSidBuf 32 ⋆ region pSidLen 8) m' := by
        have h1 : ((region outPtr 16384 ⋆ region (outPtr + 16384#64) (outCap - 16384)) ⋆
            (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
              TrBufMem ctx.hs.transcript trBuf' ⋆ cell64 outLenPtr (BitVec.ofNat 64 posErr) ⋆
              Eq mR) ⋆ region pSidBuf 32 ⋆ region pSidLen 8) m' := by
          dsimp only [Rflt] at hm'; fperm hm'
        rw [← hspOut] at h1; fperm h1
      refine hDone1 (-al, ()) m' (stackalloc_exit2_disj pSidBuf pSidLen hmFull hDisj'
        (hd0 (-al, ())) fun mD hmD hDisjD => ?_)
      have hBufTot := srvCtxBufPreserved_trans hBuf2 hBufP
      have hVtD : HsAeadVtablesRo ro mD ctx'.hs := by
        have hRd0 : ctx'.hs.read_aead.ctx.aead = 0#64 := by
          have h := hMatch'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [hRdNone] at h; exact h
        have hWr0 : ctx'.hs.write_aead.ctx.aead = 0#64 := by
          have h :=
            hMatch'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [hWrNone] at h; exact h
        exact ⟨fun h => absurd hRd0 h, fun h => absurd hWr0 h⟩
      have hQ' := hQ ctx' trBuf' (BitVec.ofNat 64 posErr) mD hBufTot (hLen2.trans hLenP) hDisjD
        hVtD (hResErr ▸ hMatch')
      rw [hResErr] at hQ'
      refine hQ'.2 hAlNeg (fun _ => by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : posErr < 2 ^ 64)]; omega)
        (fun h => absurd h hOut0) ?_
      rw [ite_eq_right hOut0]
      obtain ⟨ma, mb, hua, hda, hma, rfl⟩ := sep_iff.mp (by fperm hmD :
        ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          region outPtr outCap ⋆ cell64 outLenPtr (BitVec.ofNat 64 posErr)) ⋆ Eq mR) mD)
      have h2 := sep_iff.mpr ⟨ma, mR, hua, hda, hma, hmR⟩; fperm h2

private theorem srv_dispatch_parse_step (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hParseCh : Γ.Has "bssl_parse_tls13_ch_ctx" (bsslParseTls13ChCtxSpec ro))
    {ctxPtr chPtr chBodyPtr chMlenBv pSidBuf pSidLen pSidBufArg pSidLenArg outPtr outLenPtr :
      BitVec 64} {outCap : Nat}
    {ctx : SSL_SERVER_CTX} {chBs hsBufBs trBuf : List UInt8} {m mR : Mem 64}
    {Qloc : Post [i32]} {Xloc : XPost} {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hCtxV : CtxPtrValid ctxPtr) (hBodyPtr : chBodyPtr = chPtr + 4#64)
    (hpSidArg : pSidBufArg = pSidBuf) (hpLenArg : pSidLenArg = pSidLen)
    (hLenEq : 4 + chMlenBv.toNat = chBs.length) (hChMax : chBs.length + 16 < 2 ^ 64)
    (hpSidNN : pSidBuf ≠ 0#64)
    (hHrrSidLe : ctx.hs.hrr_received ≠ 0#8 → ctx.hs.legacy_session_id_len.toNat ≤ 32)
    (hChTr : TrFrameBytesReadable ro m (SrvWorkMem ctx.hs hsBufBs ⋆ Eq mR) chPtr chBs)
    (hNullRes : tlsBothNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
      region pSidBuf 32 ⋆ cell64 pSidLen 0#64 ⋆ Eq mR) m)
    (hShort : chMlenBv.toNat < 42 → wpRoInd ro Γ Ψ Qloc Xloc (k (-50#32, ())) m)
    (hErr : ∀ (code : BitVec 32) (pk' : C0Arr (BitVec 8) 32) (sLen : BitVec 64) (m1 : Mem 64),
      42 ≤ chMlenBv.toNat → chpParseChCorePure (chBs.drop 4) = .err code →
      code.toInt < 0 → m1.inter ro.mem = ∅ →
      (Eq ((ctx.set_hs (ctx.hs.set_peer_pubkey pk')).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
        region pSidBuf 32 ⋆ cell64 pSidLen sLen ⋆ Eq mR) m1 →
      wpRoInd ro Γ Ψ Qloc Xloc (k (code, ())) m1)
    (hOk : ∀ (cipher : BitVec 16) (sid : List UInt8) (grpBits : BitVec 8)
      (ox op : Option (List UInt8)) (prc : BitVec 32) (hs1 : SSL_HANDSHAKE) (m1 : Mem 64),
      42 ≤ chMlenBv.toNat → chpParseChCorePure (chBs.drop 4) = .ok cipher sid grpBits ox op →
      sid.length ≤ 32 → m1.inter ro.mem = ∅ →
      chCtxUpdate ctx.hs cipher sid grpBits ox op = (prc, hs1) →
      (Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
        Eq (sid.At pSidBuf) ⋆ region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length) ⋆
        cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆ Eq mR) m1 →
      wpRoInd ro Γ Ψ Qloc Xloc (k (prc, ())) m1) :
    wpRoInd ro Γ Ψ Qloc Xloc
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i32]) "bssl_parse_tls13_ch_ctx"
        (Arg.var ctxPtr, Arg.var chBodyPtr, Arg.var chMlenBv, Arg.var pSidBufArg,
          Arg.var pSidLenArg, ()) k) m := by
  rw [hpSidArg, hpLenArg]
  let OutReg : Mem 64 → Prop := if outPtr = 0#64 then emp else region outPtr outCap
  by_cases hlt42 : chMlenBv.toNat < 42
  · refine ⟨fun r m1 => r = (-50#32, ()) ∧ m1 = m, Xloc,
      hParseCh _ m _ Xloc (by
        dsimp only [bsslParseTls13ChCtxSpec, vals, Arg.val]
        rw [ite_eq_left hlt42]; exact ⟨rfl, rfl⟩),
      fun r m1 ⟨hr, hm1⟩ => by subst hr; subst hm1; exact hShort hlt42, fun _ _ _ _ hx => hx⟩
  · have hge42 : 42 ≤ chMlenBv.toNat := Nat.le_of_not_lt hlt42
    let body := chBs.drop 4
    have hBodyL : body.length = chMlenBv.toNat := by
      dsimp only [body]; rw [List.length_drop]; omega
    let Rparse : Mem 64 → Prop :=
      (Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        OutReg ⋆ cell64 outLenPtr 0#64) ⋆ (SrvWorkMem ctx.hs hsBufBs ⋆ Eq mR)
    have hmSplit : (Eq (ctx.hs.At ctxPtr) ⋆ region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Rparse) m := by
      have h1 : (Eq (ctx.At ctxPtr) ⋆ (SrvWorkMem ctx.hs hsBufBs ⋆
          TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
          region pSidBuf 32 ⋆ cell64 pSidLen 0#64 ⋆ Eq mR)) m := by dsimp only [OutReg]; fperm hm
      rw [ctx_split_hs_fch ctxPtr ctx] at h1
      dsimp only [Rparse]; framecalc using h1
    have hBodyBr : BytesReadableDisj ro Rparse m chBodyPtr body := by
      have h1 := trFrame_slice_fch (off := 4) (n := chMlenBv.toNat) (by omega) (by omega) hChTr
      have htk : (chBs.drop 4).take chMlenBv.toNat = body := by
        dsimp only [body]; exact List.take_of_length_le (by rw [List.length_drop]; omega)
      rw [htk, ← hBodyPtr] at h1
      exact trFrame_to_bytesReadableDisj_fch (trFrame_weaken_frame_fch h1)
    have hReg0 : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
        region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m := by
      dsimp only [OutReg]; framecalc using hm
    have hProps := chpParseChCorePure_props body
    cases hres : chpParseChCorePure body with
    | err code =>
      rw [hres] at hProps
      refine ⟨fun r m1 => r = (code, ()) ∧ ∃ pk' : C0Arr (BitVec 8) 32,
          (Eq ((ctx.hs.set_peer_pubkey pk').At ctxPtr) ⋆ region pSidBuf 32 ⋆ region pSidLen 8 ⋆
            Rparse) m1,
        Xloc, hParseCh _ m _ Xloc ?_, fun r m1 ⟨hr, pk', hm1⟩ => ?_, fun _ _ _ _ hx => hx⟩
      · dsimp only [bsslParseTls13ChCtxSpec, vals, Arg.val]
        rw [ite_eq_right hlt42]
        refine ⟨ctx.hs, body, Rparse, ctxPtrValid_hsPtrValid hCtxV, hNullRes, hBodyL, hHrrSidLe,
          ?_, hBodyBr, ?_⟩
        · rw [ite_eq_right hpSidNN]; exact hmSplit
        · rw [hres]; intro pk' m1 hm1; rw [ite_eq_right hpSidNN] at hm1
          exact ⟨rfl, pk', hm1⟩
      · subst hr
        have hre : (Eq ((ctx.set_hs (ctx.hs.set_peer_pubkey pk')).At ctxPtr) ⋆
            SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
            cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m1 := by
          have h1 : ((Eq ((ctx.hs.set_peer_pubkey pk').At ctxPtr) ⋆
              Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) ⋆
              (SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
                OutReg ⋆ cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆
                region pSidLen 8 ⋆ Eq mR)) m1 := by dsimp only [Rparse] at hm1; fperm hm1
          rw [ctx_repack_hs_fch] at h1; fperm h1
        have hdom := same_dom_dch_stack hReg0 hre
        have hDisj1 := mem_inter_ro_of_same_dom_srv hdom hDisj
        obtain ⟨sLen, hmCell⟩ := region8_elim_cell64 (by fperm hre :
          (region pSidLen 8 ⋆ (Eq ((ctx.set_hs (ctx.hs.set_peer_pubkey pk')).At ctxPtr) ⋆
            SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
            cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆ Eq mR)) m1)
        exact hErr code pk' sLen m1 hge42 hres hProps hDisj1
          (by dsimp only [OutReg] at hmCell; fperm hmCell)
    | ok cipher sid grpBits ox op =>
      rw [hres] at hProps
      obtain ⟨_, hSidLe, _, _⟩ := hProps
      rcases hPair : chCtxUpdate ctx.hs cipher sid grpBits ox op with ⟨prc, hs1⟩
      refine ⟨fun r m1 => r = (prc, ()) ∧
          (Eq (hs1.At ctxPtr) ⋆ Eq (sid.At pSidBuf) ⋆
            region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length) ⋆
            cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆ Rparse) m1,
        Xloc, hParseCh _ m _ Xloc ?_, fun r m1 ⟨hr, hm1⟩ => ?_, fun _ _ _ _ hx => hx⟩
      · dsimp only [bsslParseTls13ChCtxSpec, vals, Arg.val]
        rw [ite_eq_right hlt42]
        refine ⟨ctx.hs, body, Rparse, ctxPtrValid_hsPtrValid hCtxV, hNullRes, hBodyL, hHrrSidLe,
          ?_, hBodyBr, ?_⟩
        · rw [ite_eq_right hpSidNN]; exact hmSplit
        · rw [hres]; dsimp only; rw [hPair]; dsimp only
          refine ⟨fun _ _ => hpSidNN, fun m1 hm1 => ?_⟩
          rw [ite_eq_right hpSidNN] at hm1
          exact ⟨rfl, by fperm hm1⟩
      · subst hr
        have hre : (Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
            TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
            Eq (sid.At pSidBuf) ⋆ region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length) ⋆
            cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆ Eq mR) m1 := by
          have h1 : ((Eq (hs1.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) ⋆
              (SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
                OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq (sid.At pSidBuf) ⋆
                region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length) ⋆
                cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆ Eq mR)) m1 := by
            dsimp only [Rparse] at hm1; fperm hm1
          rw [ctx_repack_hs_fch] at h1; fperm h1
        have hReg1 : (Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
            TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
            cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m1 := by
          have hsp32 : region pSidBuf 32 = (region pSidBuf sid.length ⋆
              region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length)) := by
            rw [← region_split (by omega), show sid.length + (32 - sid.length) = 32 by omega]
          rw [hsp32]; framecalc using hre
        have hdom := same_dom_dch_stack hReg0 hReg1
        have hDisj1 := mem_inter_ro_of_same_dom_srv hdom hDisj
        exact hOk cipher sid grpBits ox op prc hs1 m1 hge42 hres hSidLe hDisj1 hPair hre

private theorem srv_dispatch_memcpy_step (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    {ctxPtr dstPtr pSidBuf pSidBufArg pSidLen outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {ctx ctx2 : SSL_SERVER_CTX} {sid hsBufBs trBuf : List UInt8} {m mR : Mem 64}
    {Qloc : Post [i32]} {Xloc : XPost} {k : Tup Val [] → Expr Val Cont [i32]}
    (hDst : dstPtr = ctxPtr + 2280#64) (hpSidArg : pSidBufArg = pSidBuf) (hSidLe : sid.length ≤ 32)
    (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
      Eq (sid.At pSidBuf) ⋆ region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length) ⋆
      cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆ Eq mR) m)
    (hk : ∀ m', m'.inter ro.mem = ∅ →
      let ctx3 := ctx2.set_hs (ctx2.hs.set_legacy_session_id
        (c0ArrSetPrefix ctx2.hs.legacy_session_id sid))
      (Eq (ctx3.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
        region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m' → wpRoInd ro Γ Ψ Qloc Xloc (k ()) m') :
    wpRoInd ro Γ Ψ Qloc Xloc
      (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
        (Arg.var dstPtr, Arg.var pSidBufArg, Arg.var (BitVec.ofNat 64 sid.length), ()) k) m := by
  rw [hpSidArg]
  let OutReg : Mem 64 → Prop := if outPtr = 0#64 then emp else region outPtr outCap
  let ctx3 := ctx2.set_hs (ctx2.hs.set_legacy_session_id
    (c0ArrSetPrefix ctx2.hs.legacy_session_id sid))
  have hsp32 : region pSidBuf 32 = (region pSidBuf sid.length ⋆
      region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length)) := by
    rw [← region_split (by omega), show sid.length + (32 - sid.length) = 32 by omega]
  have hReg0 : (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
      region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m := by
    dsimp only [OutReg]; rw [hsp32]; framecalc using hm
  let Rcp : Mem 64 → Prop :=
    Eq ((ctx2.hs.toBytes.drop (2280 + sid.length)).At
      (ctxPtr + BitVec.ofNat 64 (2280 + sid.length))) ⋆
    Eq ((ctx2.hs.toBytes.take 2280).At ctxPtr) ⋆
    Eq ((ctx2.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
    SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
    cell64 outLenPtr 0#64 ⋆ Eq (sid.At pSidBuf) ⋆
    region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length) ⋆
    cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆ Eq mR
  have hSplit := ctx_split_legacy_sid ctxPtr ctx2 sid.length hSidLe
    (F := SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
      cell64 outLenPtr 0#64 ⋆ Eq (sid.At pSidBuf) ⋆
      region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length) ⋆
      cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆ Eq mR) (by dsimp only [OutReg]; fperm hm)
  have hLenNat : (BitVec.ofNat 64 sid.length).toNat = sid.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sid.length < 2 ^ 64)]
  have hPrefL :
      ((c0ArrToByteList ctx2.hs.legacy_session_id).take sid.length).length = sid.length := by
    rw [List.length_take, c0ArrToByteList_length]; omega
  refine ⟨fun _ m' => (Eq (sid.At (ctxPtr + 2280#64)) ⋆ Rcp) m', Xloc,
    hMemcpy _ m _ Xloc ?_, fun ⟨⟩ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
  · dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
    refine Or.inr (Or.inr ⟨sid, Rcp, hLenNat.symm, ?_, Or.inl fun mr hmr => ?_, fun m' hm' => ?_⟩)
    · rw [hDst, hLenNat]; dsimp only [Rcp]
      have hreg : (region (ctxPtr + 2280#64) sid.length ⋆ Rcp) m := by
        have h2 : (Eq (((c0ArrToByteList ctx2.hs.legacy_session_id).take sid.length).At
            (ctxPtr + 2280#64)) ⋆ Rcp) m := by dsimp only [Rcp]; fperm hSplit
        obtain ⟨m1, m2, hu, hd, h1, h2'⟩ := sep_iff.mp h2
        exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨_, hPrefL, h1.symm⟩, h2'⟩
      exact hreg
    · exact ⟨_, by dsimp only [Rcp] at hmr; fperm hmr⟩
    · rw [hDst] at hm'; exact hm'
  · have hre := ctx_repack_legacy_sid ctxPtr ctx2 sid hSidLe
      (F := SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
        cell64 outLenPtr 0#64 ⋆ Eq (sid.At pSidBuf) ⋆
        region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length) ⋆
        cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆ Eq mR)
      (by dsimp only [Rcp] at hm'; fperm hm')
    have hmFin : (Eq (ctx3.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆
        region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m' := by rw [hsp32]; framecalc using hre
    have hdom := same_dom_dch_stack hReg0 hmFin
    exact hk m' (mem_inter_ro_of_same_dom_srv hdom hDisj) hmFin

private theorem srv_dispatch_finish_join (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSendHrr : Γ.Has "srv_send_hrr" (srvSendHrrSpec ro))
    (hSendFlight : Γ.Has "bssl_srv_send_flight" (bsslSrvSendFlightSpec ro))
    {ctxPtr chPtr chTotal outPtr outLenPtr pSidBuf pSidLen : BitVec 64} {outCap : Nat}
    {prc : BitVec 32} {ctx ctx3 : SSL_SERVER_CTX} {res : SrvStepRes}
    {chBs sid certDer hsBufBs trBuf : List UInt8}
    {R : Mem 64 → Prop} {m mR m3 : Mem 64} {Q Qout Qloc done0 : Post [i32]} {Xloc : XPost}
    (hCtxV : CtxPtrValid ctxPtr) (hVtab : HsAeadVtablesRo ro m ctx.hs)
    (hMethRo : SrvProtocolMethodRo ro ctx.hs.method)
    (hEvpMd : EvpMdRo ro) (hEvpAead : EvpAeadRo ro) (hHrrRo : HrrRandomSrvRo ro)
    (hChL : chBs.length = chTotal.toNat) (hCertL : certDer.length = ctx.cred.cert_der_len.toNat)
    (hCertMax : certDer.length + 16640 < 2 ^ 64) (hSidLe : sid.length ≤ 32)
    (hWork : 2048 ≤ ctx.hs.work_cap.toNat →
      ctx.hs.work_buf ≠ 0#64 ∧ 274 ≤ srvWlim ctx.hs ∧ ctx.hs.work_buf.toNat + 274 < 2 ^ 64)
    (hOutLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hIn3 : ctx3.in_len = BitVec.ofNat 64 sid.length)
    (hwa3 : ctx3.hs.write_aead = ctx.hs.write_aead) (hra3 : ctx3.hs.read_aead = ctx.hs.read_aead)
    (hhl3 : ctx3.hs.hs_buf_len = ctx.hs.hs_buf_len) (hBuf3 : SrvCtxBufPreserved ctx3 ctx)
    (hBranch :
      (prc = 2#32 ∧ ∃ st3 sid3, st3.dead = false ∧
        SrvCtxMatchesPure ro ctxPtr ctx3 hsBufBs trBuf st3 ∧
        SrvPlainChPre st3 chBs.length certDer.length ∧
        sid3.length = sid.length ∧
        (0 < sid3.length → sid3 = (c0ArrToByteList ctx3.hs.legacy_session_id).take sid3.length) ∧
        res = srvSendHrrPure st3 chBs sid3 (decide (outPtr ≠ 0#64))) ∨
      (prc = 1#32 ∧ ∃ st3, st3.dead = false ∧
        SrvCtxMatchesPure ro ctxPtr ctx3 hsBufBs trBuf st3 ∧
        SrvPlainChPre st3 chBs.length certDer.length ∧
        st3.legacySidLen.toNat ≤ 32 ∧
        res = (if !decide (outPtr ≠ 0#64) then ⟨-80#32, st3, []⟩
               else match srvFlightPure st3 certDer (c0ArrToByteList ctx.cred.priv_seed) chBs
                      0 16384 with
                 | .ok _ fl stF => ⟨1#32, stF, fl⟩
                 | .err al _ stF => ⟨-al, stF, []⟩)))
    (hChTr : TrFrameBytesReadable ro m (SrvWorkMem ctx.hs hsBufBs ⋆ Eq mR) chPtr chBs)
    (hChSrcEq : (ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 ∧ chPtr = ctx.hs.hs_buf ∧
        chBs = hsBufBs.take chTotal.toNat ∧ chTotal.toNat ≤ hsBufBs.length ∧
        hsBufBs.length < 2 ^ 64) ∨
      TrFrameBytesReadable ro m (Eq mR) chPtr chBs)
    (hCertBrEq : BytesReadableDisj ro (Eq mR) m ctx.cred.cert_der certDer)
    (hDisj3 : m3.inter ro.mem = ∅) (hmR : R mR)
    (hm3 : (Eq (ctx3.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆
      region pSidBuf 32 ⋆ region pSidLen 8 ⋆ Eq mR) m3)
    (hd0 : ∀ r mA, (∃ mB, (Eq mB ⋆ region pSidBuf 32) mA ∧ Q r mB) → done0 r mA)
    (hDone1 : ∀ r mOut, (∃ mA, (Eq mA ⋆ region pSidLen 8) mOut ∧ done0 r mA) → Qloc r mOut)
    (hRest : ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) (outLen' : BitVec 64) m',
      SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
      m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
      SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' res.st →
      (res.rc = 1#32 →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (1#32, ()) m') ∧
      (res.rc.toInt < 0 →
        (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
        (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')) :
    wpRoInd ro Γ Ψ Qout Xloc
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
          args := (Arg.var prc, Arg.imm 2#32, ()) }
        fun p => Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ctxPtr, Arg.imm 2280#64, ()) }
            fun p =>
            Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) }
              fun p_1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.fst, Arg.var p_1.fst, ()) }
                fun p =>
                Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32]) "srv_send_hrr"
                  (Arg.var ctxPtr, Arg.var chPtr, Arg.var chTotal, Arg.var p.fst, Arg.var outPtr,
                    Arg.var outLenPtr, ())
                  fun p => Expr.jump Qloc (Arg.var p.fst, ()))
          (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32]) "bssl_srv_send_flight"
            (Arg.var ctxPtr, Arg.var chPtr, Arg.var chTotal, Arg.var outPtr, Arg.var outLenPtr,
              Arg.imm 16384#64, ())
            fun p => Expr.jump Qloc (Arg.var p.fst, ()))) m3 := by
  have hVtab3 : HsAeadVtablesRo ro m3 ctx3.hs :=
    hsAeadVtablesRo_of_same_aead hVtab hra3 hwa3 hDisj3
  have hInLenNat : (BitVec.ofNat 64 sid.length).toNat = sid.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sid.length < 2 ^ 64)]
  rcases hBranch with ⟨rfl, st3, sid3, hDead3, hMatch3, hPre3, hSid3L, hSid3Eq, hResHrr⟩ |
      ⟨rfl, st3, hDead3, hMatch3, hPre3, hSidLe3, hResFl⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        exact srv_dispatch_hrr_call ro Γ Ψ hSendHrr (by simp) hCtxV hVtab3 hDead3 hMatch3 hPre3
          hEvpMd hHrrRo hChL (by rw [hIn3, hInLenNat, hSid3L])
          (by rw [hIn3, hInLenNat]; exact hSidLe) hOutLenNN hOutCap hSid3Eq hBuf3 hhl3 hResHrr
          hChTr hDisj3 hmR hm3 hd0 hDone1 hRest
  · have hWork3 : 2048 ≤ st3.workCap →
        ctx3.hs.work_buf ≠ 0#64 ∧ 274 ≤ st3.wlim ∧ ctx3.hs.work_buf.toNat + 274 < 2 ^ 64 := by
      have hWcEq : ctx3.hs.work_cap.toNat = st3.workCap :=
        hMatch3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hWlEq : srvWlim ctx3.hs = st3.wlim :=
        hMatch3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [← hWcEq, ← hWlEq]; unfold srvWlim
      rw [hBuf3.1.2.2.2.1, hBuf3.1.2.2.2.2.1, hBuf3.1.2.2.2.2.2.1]; exact hWork
    have hChSrc3 : (ctx3.hs.hs_buf ≠ 0#64 ∧ ctx3.hs.hs_buf_cap ≠ 0#64 ∧ chPtr = ctx3.hs.hs_buf ∧
        chBs = hsBufBs.take chTotal.toNat ∧ chTotal.toNat ≤ hsBufBs.length ∧
        hsBufBs.length < 2 ^ 64) ∨ TrFrameBytesReadable ro m3 (Eq mR) chPtr chBs := by
      rcases hChSrcEq with h1 | h2
      · left; rw [hBuf3.1.2.2.2.2.2.1, hBuf3.1.2.2.2.2.2.2.1]; exact h1
      · exact Or.inr h2
    sym =>
      fsteps_nogrp
      ftactic =>
        exact srv_dispatch_flight_call ro Γ Ψ hSendFlight hCtxV hVtab3 hDead3 hMatch3 hPre3
          hSidLe3 (hBuf3.1.2.2.2.2.2.2.2.2.2.symm ▸ hMethRo) hEvpMd hEvpAead hChL
          (hBuf3.2.symm ▸ hCertL) hCertMax hWork3 hOutLenNN hOutCap hBuf3 hhl3 hResFl hChSrc3
          (bytesReadableDisj_mono_m (hBuf3.2.symm ▸ hCertBrEq) fun _ => hDisj3)
          hDisj3 hmR hm3 hd0 hDone1 hRest

set_option maxHeartbeats 400000 in
public theorem srv_dispatch_ch_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    (hU24 : Γ.Has "fsm_u24" (fsmU24Spec ro))
    (hParseCh : Γ.Has "bssl_parse_tls13_ch_ctx" (bsslParseTls13ChCtxSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hSendHrr : Γ.Has "srv_send_hrr" (srvSendHrrSpec ro))
    (hSendFlight : Γ.Has "bssl_srv_send_flight" (bsslSrvSendFlightSpec ro)) :
    ∀ xs m Q X, srvDispatchChSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_dispatch_ch_body xs m Q X := by
  rintro ⟨ctxPtr, chPtr, chTotal, outPtr, outLenPtr, ⟨⟩⟩ m Q X
    ⟨ctx, st, chBs, certDer, hsBufBs, trBuf, outCap, R, hEnv, hChL, hChGe4, hChMax, hPre,
      hOutLenNN, hOutCap, hm0, hChSrc0, hCertBr0, hDisj, hRest⟩
  obtain ⟨hCtxV, hVtab, hNullRes, hStDead, hMatch, hMethRo, hEvpMd, hEvpAead, hHrrRo,
    hCertL, hCertMax, hWork0, _⟩ := hEnv
  obtain ⟨_, hHrrEq, _, _, hSidLenEq, _, _, hTrWf⟩ := srvCtxMatchesPure_proj_dch hStDead hMatch
  have hHrrSidLe : ctx.hs.hrr_received ≠ 0#8 → ctx.hs.legacy_session_id_len.toNat ≤ 32 := fun hh =>
    by rw [hSidLenEq]; exact hPre.2.1 (by rw [← hHrrEq, decide_eq_true hh])
  have hWork : 2048 ≤ ctx.hs.work_cap.toNat →
      ctx.hs.work_buf ≠ 0#64 ∧ 274 ≤ srvWlim ctx.hs ∧ ctx.hs.work_buf.toNat + 274 < 2 ^ 64 := by
    have hWc := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hWl := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hWc, hWl]; exact hWork0
  let OutReg : Mem 64 → Prop := if outPtr = 0#64 then emp else region outPtr outCap
  let res := srvDispatchChPure st certDer (c0ArrToByteList ctx.cred.priv_seed) chBs
    (decide (outPtr ≠ 0#64))
  obtain ⟨mCore, mR, hu0, hd0, hmCore, hmR⟩ := sep_iff.mp (by dsimp only [OutReg]; fperm hm0 :
    ((Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      OutReg ⋆ cell64 outLenPtr 0#64) ⋆ R) m)
  have hmEq : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m := by
    have h := sep_iff.mpr ⟨mCore, mR, hu0, hd0, hmCore, rfl⟩; fperm h
  clear hm0 hmCore hu0 hd0
  have hChTr := ch_trFrame_dch hmR hChSrc0
  have hCertBrEq := bytesReadableDisj_of_eq_frame hmR hCertBr0
  have hChSrcEq : (ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 ∧ chPtr = ctx.hs.hs_buf ∧
      chBs = hsBufBs.take chTotal.toNat ∧ chTotal.toNat ≤ hsBufBs.length ∧
      hsBufBs.length < 2 ^ 64) ∨ TrFrameBytesReadable ro m (Eq mR) chPtr chBs :=
    hChSrc0.elim Or.inl fun h => Or.inr (trFrame_of_eq_frame_fch hmR h)
  have failEarly : ∀ (cCur : SSL_SERVER_CTX) (stCur : SrvPureState) (alert : BitVec 32)
      (mCur : Mem 64), (-alert).toInt < 0 → res = ⟨-alert, srvFailPure stCur alert, []⟩ →
      stCur.dead = false → SrvCtxBufPreserved cCur ctx → cCur.hs.hs_buf_len = ctx.hs.hs_buf_len →
      cCur.hs.transcript = ctx.hs.transcript → cCur.hs.read_aead = ctx.hs.read_aead →
      cCur.hs.write_aead = ctx.hs.write_aead →
      SrvCtxMatchesPure ro ctxPtr cCur hsBufBs trBuf stCur → mCur.inter ro.mem = ∅ →
      (Eq (cCur.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) mCur →
      wpRoInd ro Γ Ψ Q X (.call (as := [i64, i32]) (bs := [i32]) "fsm_fail"
        (Arg.var ctxPtr, Arg.imm alert, ()) fun r => .ret (Arg.var r.fst, ())) mCur := by
    intro cCur stCur alert mCur hNeg hResEq hDeadC hBP hLP htr hra hwa hMC hDj hmC
    exact fsm_fail_call_fch hFail (ctx := cCur) (trBuf := trBuf)
      (R := SrvWorkMem ctx.hs hsBufBs ⋆ OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR)
      hCtxV.1 (htr ▸ hTrWf.2.1) (hsAeadVtablesRo_of_same_aead hVtab hra hwa hDj) hDj
      (by rw [htr]; fperm hmC) fun trBuf' m' hDj' hTrL hm' => by
        rw [htr] at hm'
        have ⟨hFCP, hFCL⟩ := srvCtxFailClosed_bufPreserved cCur alert
        have hVtF : HsAeadVtablesRo ro m' (srvCtxFailClosed cCur alert).hs :=
          ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
        have hMF := srvCtxMatchesPure_failClosed_dch alert hDeadC hMC hTrL
        have hQ' := hRest (srvCtxFailClosed cCur alert) trBuf' 0#64 m'
          (srvCtxBufPreserved_trans hFCP hBP) (hFCL.trans hLP) hDj' hVtF
        rw [show srvDispatchChPure st certDer (c0ArrToByteList ctx.cred.priv_seed) chBs
          (decide (outPtr ≠ 0#64)) = res from rfl, hResEq] at hQ'
        refine (hQ' hMF).2 hNeg (fun _ => Nat.zero_le _) (fun _ => rfl) ?_
        obtain ⟨ma, mb, hu, hd, hma, rfl⟩ := sep_iff.mp (by fperm hm' :
          ((Eq ((srvCtxFailClosed cCur alert).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
            TrBufMem ctx.hs.transcript trBuf' ⋆ OutReg ⋆ cell64 outLenPtr 0#64) ⋆ Eq mR) m')
        have h2 := sep_iff.mpr ⟨ma, mR, hu, hd, hma, hmR⟩; dsimp only [OutReg] at h2; fperm h2
  have hbrCh : BytesReadable ro m chPtr chBs :=
    bytesReadable_of_disj (P := Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      OutReg ⋆ cell64 outLenPtr 0#64) (by fperm hmEq) (trFrame_to_bytesReadableDisj_fch hChTr)
  have hld0 : loadVal (roLoadMem ro.mem m) i8 chPtr = some (chBs.getD 0 0).toBitVec := by
    have h := load_byte_readable (off := 0) (by omega) (by omega) hbrCh
    simp only [BitVec.add_zero] at h
    have hg : chBs.getD 0 0 = chBs[0]'(by omega) := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : 0 < chBs.length)]
    rwa [hg]
  have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hSext1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
  dsimp only [Func.wpRoInd, srv_dispatch_ch_body]
  sym =>
    fstep; fstep
    ftactic =>
      rw [hSext0, BitVec.add_zero]
      refine ⟨(chBs.getD 0 0).toBitVec, hld0, ?_⟩
      by_cases hb0 : chBs.getD 0 0 ≠ 1
      · have hRes10 : res = ⟨-10#32, srvFailPure st 10#32, []⟩ := by
          dsimp only [res, srvDispatchChPure]; rw [ite_eq_left hb0]
        have hne32 : BitVec.setWidth 32 (chBs.getD 0 0).toBitVec ≠ 1#32 := by
          intro h1; apply hb0
          have hn := congrArg BitVec.toNat h1
          rw [bv_zext_toNat (by decide)] at hn
          exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
        sym =>
          fsteps_nogrp
          ftactic =>
            exact failEarly ctx st 10#32 m (by decide) hRes10 hStDead
              (srvCtxBufPreserved_refl ctx) rfl rfl rfl rfl hMatch hDisj hmEq
      · have hb0eq : chBs.getD 0 0 = 1 := Classical.not_not.mp hb0
        have heq32 : BitVec.setWidth 32 (chBs.getD 0 0).toBitVec = 1#32 := by rw [hb0eq]; rfl
        have hbr3 := bytesReadable_of_three (off := 1) (by omega) (by omega) hbrCh
        have hU24Eq : beU24 [chBs.getD 1 0, chBs.getD 2 0, chBs.getD 3 0] 0 = beU24 chBs 1 := rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ⟨fun r m1 => r = (beU24 chBs 1, ()) ∧ m1 = m, X,
              hU24 _ m _ X ⟨chBs.getD 1 0, chBs.getD 2 0, chBs.getD 3 0,
                by rw [hSext1]; exact hbr3, by rw [hU24Eq]; exact ⟨rfl, rfl⟩⟩,
              fun ⟨u, ⟨⟩⟩ m1 ⟨hu, hm1⟩ => ?_, fun _ _ _ _ hx => hx⟩
            cases hu; cases hm1
            let chMlen := (beU24 chBs 1).toNat
            have hMlenLt : chMlen < 2 ^ 24 := beU24_toNat_lt
            have h4AddNat : (4#64 + BitVec.setWidth 64 (beU24 chBs 1)).toNat = 4 + chMlen := by
              rw [BitVec.toNat_add, bv_zext_toNat (by decide), BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 4 + chMlen < 2 ^ 64)]
            by_cases hlt : 4 + chMlen < chBs.length
            · have hRes10 : res =
                  ⟨-10#32, srvFailPure { st with hsHasUnprocessed := true } 10#32, []⟩ := by
                dsimp only [res, srvDispatchChPure]; rw [ite_eq_right hb0, ite_eq_left hlt]
              have hult : BitVec.ult (4#64 + BitVec.setWidth 64 (beU24 chBs 1)) chTotal = true := by
                rw [BitVec.ult, decide_eq_true_eq, h4AddNat, ← hChL]; exact hlt
              let ctx1 := ctx.set_hs (ctx.hs.set_hs_has_unprocessed 1#8)
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wpRoInd_with_mem_dch (P := fun m1 =>
                      (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                        TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                        cell64 outLenPtr 0#64 ⋆ Eq mR) m1 ∧ m1.inter ro.mem = ∅)
                    ⟨by framecalc, by assumption⟩ fun m1 ⟨hm1, hDisj1⟩ =>
                      failEarly ctx1 { st with hsHasUnprocessed := true } 10#32 m1 (by decide)
                        hRes10 hStDead (srvCtxBufPreserved_refl ctx) rfl rfl rfl rfl
                        (srvCtxMatchesPure_set_unp_dch hMatch) hDisj1 hm1
            · have hultF :
                  BitVec.ult (4#64 + BitVec.setWidth 64 (beU24 chBs 1)) chTotal = false := by
                rw [BitVec.ult, decide_eq_false_iff_not, h4AddNat, ← hChL]; exact hlt
              by_cases hne : 4 + chMlen ≠ chBs.length
              · have hRes50 : res = ⟨-50#32, srvFailPure st 50#32, []⟩ := by
                  dsimp only [res, srvDispatchChPure]
                  rw [ite_eq_right hb0, ite_eq_right hlt, ite_eq_left hne]
                have hneBv : 4#64 + BitVec.setWidth 64 (beU24 chBs 1) ≠ chTotal := fun h =>
                  hne (by rw [← h4AddNat, h, hChL])
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact failEarly ctx st 50#32 m (by decide) hRes50 hStDead
                      (srvCtxBufPreserved_refl ctx) rfl rfl rfl rfl hMatch hDisj hmEq
              · have hLenEq : 4 + chMlen = chBs.length := Classical.not_not.mp hne
                have hBvEq : 4#64 + BitVec.setWidth 64 (beU24 chBs 1) = chTotal := by
                  apply BitVec.eq_of_toNat_eq; rw [h4AddNat, hLenEq, hChL]
                sym =>
                  fstep; fstep; fstep; fstep; fstep; fstep; fstep
                  ftactic =>
                    refine ⟨by unfold StackAllocOk; decide,
                      fun pSidBuf bs0 _ hl0 hro0 mA0 hmA0 done0 hd0 => ?_⟩
                    have hpSidNN : pSidBuf ≠ 0#64 :=
                      stackalloc_ne_null_srv hNullRes hro0 hmA0 (by omega)
                    have hDisjA0 : mA0.inter ro.mem = ∅ := by
                      obtain ⟨_, _, hu, _, rfl, hb⟩ := sep_iff.mp hmA0
                      rw [← hu]; exact inter_union_empty hDisj (hb ▸ hro0)
                    have hmA0' : (Eq m ⋆ region pSidBuf 8 ⋆ region (pSidBuf + 8#64) 8 ⋆
                        region (pSidBuf + 16#64) 8 ⋆ region (pSidBuf + 24#64) 8) mA0 := by
                      have h1 : (Eq m ⋆ region pSidBuf 32) mA0 := by
                        obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hmA0
                        exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, ⟨bs0, hl0, h2.symm⟩⟩
                      rw [region32_split8_dch] at h1; fperm h1
                    clear hmA0
                    sym =>
                      fstep; fstep; fstep; fstep; fstep; fstep; fstep
                      ftactic =>
                        refine wpRoInd_with_mem_dch (P := fun mS0 =>
                            (Eq m ⋆ region pSidBuf 32) mS0 ∧ mS0.inter ro.mem = ∅)
                          ⟨by rw [region32_split8_dch]; framecalc, by assumption⟩
                          fun mS0 ⟨hmS0, hDisjS0⟩ => ?_
                        have hNullS0 : tlsBothNullReserved ro mS0 :=
                          nullReserved_of_sep_eq_srv hNullRes hmS0
                        refine ⟨by unfold StackAllocOk; decide,
                          fun pSidLen bs1 _ hl1 hro1 mA1 hmA1 Qloc hDone1 => ?_⟩
                        have hpLenNN : pSidLen ≠ 0#64 :=
                          stackalloc_ne_null_srv hNullS0 hro1 hmA1 (by omega)
                        have hDisjA1 : mA1.inter ro.mem = ∅ := by
                          obtain ⟨_, _, hu, _, rfl, hb⟩ := sep_iff.mp hmA1
                          rw [← hu]; exact inter_union_empty hDisjS0 (hb ▸ hro1)
                        have hmA1' : (Eq mS0 ⋆ region pSidLen 8) mA1 := by
                          obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hmA1
                          exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, ⟨bs1, hl1, h2.symm⟩⟩
                        clear hmA1
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wpRoInd_with_mem_dch (P := fun mS1 =>
                                (Eq mS0 ⋆ cell64 pSidLen 0#64) mS1 ∧ mS1.inter ro.mem = ∅)
                              ⟨by framecalc, by assumption⟩
                              fun mS1 ⟨hmS1_0, hDisjS1⟩ => ?_
                            have hmS1 : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                                TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆ cell64 pSidLen 0#64 ⋆
                                Eq mR) mS1 := by
                              have h1 := sep_of_eq_m hmS0 hmS1_0
                              have h2 := sep_of_eq_m hmEq (by
                                fperm h1 : (Eq m ⋆ (region pSidBuf 32 ⋆ cell64 pSidLen 0#64)) mS1)
                              fperm h2
                            have hNullS1 : tlsBothNullReserved ro mS1 :=
                              nullReserved_of_sep_eq_srv hNullS0 hmS1_0
                            clear hmS1_0
                            have hMlenBvNat :
                                (BitVec.setWidth 64 (beU24 chBs 1)).toNat = chMlen := by
                              rw [bv_zext_toNat (by decide)]
                            have hSext4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide
                            refine srv_dispatch_parse_step ro Γ Ψ hParseCh hCtxV
                              (by rw [hSext4]) (by simp) (by simp)
                              (by rw [hMlenBvNat]; exact hLenEq)
                              hChMax hpSidNN hHrrSidLe hChTr hNullS1 hDisjS1 hmS1 ?_ ?_ ?_
                            · intro hLt42
                              have hParse50 : chpParseChCorePure (chBs.drop 4) = .err (-50#32) := by
                                unfold chpParseChCorePure
                                rw [ite_eq_left (by rw [List.length_drop]; omega)]
                              have hRes50 : res = ⟨-50#32, srvFailPure st 50#32, []⟩ := by
                                dsimp only [res, srvDispatchChPure]
                                rw [ite_eq_right hb0, ite_eq_right hlt, ite_eq_right hne, hParse50]
                                rfl
                              have hSlt50 : BitVec.slt (-50#32 : BitVec 32) 0#32 = true := by decide
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wpRoInd_with_mem_dch (P := fun mF =>
                                      (Eq ((ctx.set_in_len 0#64).At ctxPtr) ⋆
                                        SrvWorkMem ctx.hs hsBufBs ⋆
                                        TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                        cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆
                                        region pSidLen 8 ⋆ Eq mR) mF ∧ mF.inter ro.mem = ∅)
                                    ⟨by framecalc, by assumption⟩ fun mF ⟨hmF, hDisjF⟩ =>
                                    srv_dispatch_fail_exit2 ro Γ Ψ hFail
                                      (ctxCur := ctx.set_in_len 0#64) (res := res)
                                      (alert := -(-50#32 : BitVec 32)) hCtxV.1 (by decide)
                                      (by rw [hRes50]; exact (by decide : (-50#32 : BitVec 32) =
                                        -(-(-50#32 : BitVec 32))))
                                      (srvCtxBufPreserved_refl ctx) rfl
                                      hTrWf.2.1 (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisjF)
                                      (fun trBuf' htrL => by
                                        rw [hRes50]
                                        exact srvCtxMatchesPure_failClosed_dch
                                          (alert := -(-50#32 : BitVec 32)) hStDead hMatch htrL)
                                      hDisjF hmR hmF hd0 hDone1 hRest
                            · intro code pk' sLen m1 _ hParseE hCodeNeg hDisj1 hm1
                              have hResE : res = ⟨code, srvFailPure st (-code), []⟩ := by
                                dsimp only [res, srvDispatchChPure]
                                rw [ite_eq_right hb0, ite_eq_right hlt, ite_eq_right hne, hParseE]
                              have hSlt : BitVec.slt code 0#32 = true :=
                                bv32_slt_zero_of_neg hCodeNeg
                              let ctxE := (ctx.set_hs (ctx.hs.set_peer_pubkey pk')).set_in_len sLen
                              have hm1O : (Eq ((ctx.set_hs (ctx.hs.set_peer_pubkey pk')).At ctxPtr)
                                  ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
                                  OutReg ⋆ cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆
                                  cell64 pSidLen sLen ⋆ Eq mR) m1 := hm1
                              clear hm1
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wpRoInd_with_mem_dch (P := fun mF =>
                                      (Eq (ctxE.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                                        TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                        cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆
                                        region pSidLen 8 ⋆ Eq mR) mF ∧ mF.inter ro.mem = ∅)
                                    ⟨by framecalc, by assumption⟩ fun mF ⟨hmF, hDisjF⟩ =>
                                    srv_dispatch_fail_exit2 ro Γ Ψ hFail (ctxCur := ctxE)
                                      (res := res) (alert := -code) hCtxV.1
                                      (by rw [bv32_neg_neg_eq]; exact hCodeNeg)
                                      (by rw [hResE, bv32_neg_neg_eq])
                                      (srvCtxBufPreserved_refl ctx) rfl hTrWf.2.1
                                      (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisjF)
                                      (fun trBuf' htrL => by
                                        rw [hResE]
                                        exact srvCtxMatchesPure_failClosed_pk_dch (-code) hStDead
                                          hMatch htrL)
                                      hDisjF hmR hmF hd0 hDone1 hRest
                            · intro cipher sid grpBits ox op prc hs1 m1 _ hParseOk hSidLe hDisj1
                                hPair hm1
                              have hm1O : (Eq ((ctx.set_hs hs1).At ctxPtr) ⋆
                                  SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
                                  OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq (sid.At pSidBuf) ⋆
                                  region (pSidBuf + BitVec.ofNat 64 sid.length) (32 - sid.length) ⋆
                                  cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆ Eq mR) m1 := hm1
                              clear hm1
                              obtain ⟨_, hBuf2, hhl1, hHrr1, htr1, hra1, hwa1, hCases⟩ :=
                                chCtxUpdate_matches_pure (outPtr := outPtr) hStDead hMatch hPre
                                  hb0eq hLenEq hParseOk hPair
                              have hHrr1' : hs1.hrr_received = ctx.hs.hrr_received := hHrr1
                              let ctx2 := (ctx.set_hs hs1).set_in_len (BitVec.ofNat 64 sid.length)
                              rcases hCases with ⟨rfl, st1, hDead1, hM1, hRes47⟩ | hOkCases
                              · have hSlt47 : BitVec.slt (-47#32 : BitVec 32) 0#32 = true := by
                                  decide
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    have hsp32 : region pSidBuf 32 = (region pSidBuf sid.length ⋆
                                        region (pSidBuf + BitVec.ofNat 64 sid.length)
                                          (32 - sid.length)) := by
                                      rw [← region_split (by omega),
                                        show sid.length + (32 - sid.length) = 32 by omega]
                                    refine wpRoInd_with_mem_dch (P := fun mF =>
                                        (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                                          TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                          cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆
                                          region pSidLen 8 ⋆ Eq mR) mF ∧ mF.inter ro.mem = ∅)
                                      ⟨by rw [hsp32]; framecalc, by assumption⟩
                                      fun mF ⟨hmF, hDisjF⟩ =>
                                      srv_dispatch_fail_exit2 ro Γ Ψ hFail (ctxCur := ctx2)
                                        (res := res) (alert := -(-47#32 : BitVec 32))
                                        hCtxV.1 (by decide)
                                        (by dsimp only [res]; rw [hRes47]; exact (by decide :
                                          (-47#32 : BitVec 32) = -(-(-47#32 : BitVec 32))))
                                        hBuf2 hhl1 (htr1 ▸ hTrWf.2.1)
                                        (hsAeadVtablesRo_of_same_aead hVtab hra1 hwa1 hDisjF)
                                        (fun trBuf' htrL => by
                                          dsimp only [res]; rw [hRes47]
                                          exact srvCtxMatchesPure_failClosed_dch
                                            (alert := -(-47#32 : BitVec 32)) hDead1 hM1 htrL)
                                        hDisjF hmR hmF hd0 hDone1 hRest
                              · have hSltF : BitVec.slt prc 0#32 = false := by
                                  rcases hOkCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
                                have hInLenNat : (BitVec.ofNat 64 sid.length).toNat =
                                    sid.length := by
                                  rw [BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (by omega : sid.length < 2 ^ 64)]
                                have hGt32F : BitVec.ult 32#64 (BitVec.ofNat 64 sid.length) =
                                    false := by
                                  rw [BitVec.ult, decide_eq_false_iff_not, hInLenNat]
                                  change ¬ (32 < sid.length); omega
                                by_cases hCopy : ctx.hs.hrr_received = 0#8 ∧ 0 < sid.length
                                · simp only [hCopy, and_self, ↓reduceIte] at hOkCases
                                  have hHrr0 : BitVec.setWidth 32 hs1.hrr_received = 0#32 := by
                                    rw [hHrr1', hCopy.1]; rfl
                                  have hInPos : BitVec.ult 0#64 (BitVec.ofNat 64 sid.length) =
                                      true := by
                                    rw [BitVec.ult, decide_eq_true_eq, hInLenNat]; exact hCopy.2
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wpRoInd_with_mem_dch (P := fun m2 =>
                                          (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                                            TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                            cell64 outLenPtr 0#64 ⋆ Eq (sid.At pSidBuf) ⋆
                                            region (pSidBuf + BitVec.ofNat 64 sid.length)
                                              (32 - sid.length) ⋆
                                            cell64 pSidLen (BitVec.ofNat 64 sid.length) ⋆
                                            Eq mR) m2 ∧ m2.inter ro.mem = ∅)
                                        ⟨by framecalc, by assumption⟩ fun m2 ⟨hm2, hDisj2⟩ => ?_
                                      refine srv_dispatch_memcpy_step ro Γ Ψ hMemcpy
                                        (by simp) (by simp) hSidLe hDisj2 hm2
                                        fun m3 hDisj3 hm3 => ?_
                                      apply hJ () m3
                                      let ctx3 := ctx2.set_hs (ctx2.hs.set_legacy_session_id
                                        (c0ArrSetPrefix ctx2.hs.legacy_session_id sid))
                                      exact srv_dispatch_finish_join ro Γ Ψ hSendHrr hSendFlight
                                        (ctx3 := ctx3) (res := res) hCtxV hVtab hMethRo hEvpMd
                                        hEvpAead hHrrRo hChL hCertL hCertMax hSidLe hWork
                                        hOutLenNN hOutCap rfl hwa1 hra1 hhl1 hBuf2 hOkCases
                                        hChTr hChSrcEq hCertBrEq hDisj3 hmR hm3 hd0 hDone1 hRest
                                · simp only [hCopy, ↓reduceIte] at hOkCases
                                  have hsp32 : region pSidBuf 32 = (region pSidBuf sid.length ⋆
                                      region (pSidBuf + BitVec.ofNat 64 sid.length)
                                        (32 - sid.length)) := by
                                    rw [← region_split (by omega),
                                      show sid.length + (32 - sid.length) = 32 by omega]
                                  have hNotBoth : ¬ (BitVec.setWidth 32 hs1.hrr_received = 0#32 ∧
                                      BitVec.ult 0#64 (BitVec.ofNat 64 sid.length) = true) := by
                                    rintro ⟨h0, hp⟩
                                    apply hCopy; constructor
                                    · have hn := congrArg BitVec.toNat h0
                                      rw [bv_zext_toNat (by decide), hHrr1'] at hn
                                      exact BitVec.eq_of_toNat_eq hn
                                    · rw [BitVec.ult, decide_eq_true_eq, hInLenNat] at hp
                                      exact hp
                                  rcases hOkCases with ⟨rfl, st3, sid3, hDead3, hM3, hPre3, hSid3L,
                                      hSid3Eq, hResHrr⟩ |
                                      ⟨rfl, st3, hDead3, hM3, hPre3, hSidLe3, hResFl⟩
                                  · sym =>
                                      fsteps_nogrp
                                      all_goals
                                        ftactic =>
                                          first
                                          | exact absurd ⟨by assumption, by assumption⟩ hNotBoth
                                          | (refine wpRoInd_with_mem_dch (P := fun mF =>
                                                (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                                                  TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                                  cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆
                                                  region pSidLen 8 ⋆ Eq mR) mF ∧
                                                mF.inter ro.mem = ∅)
                                              ⟨by rw [hsp32]; framecalc, by assumption⟩
                                              fun mF ⟨hmF, hDj⟩ =>
                                             srv_dispatch_hrr_call ro Γ Ψ hSendHrr (ctx := ctx)
                                               (ctx3 := ctx2) (res := res) (by simp) hCtxV
                                               (hsAeadVtablesRo_of_same_aead hVtab hra1 hwa1 hDj)
                                               hDead3 hM3 hPre3 hEvpMd hHrrRo hChL
                                               (by change _ = (BitVec.ofNat 64 sid.length).toNat
                                                   rw [hInLenNat, hSid3L])
                                               (by change (BitVec.ofNat 64 sid.length).toNat ≤ 32
                                                   rw [hInLenNat]; exact hSidLe)
                                               hOutLenNN hOutCap hSid3Eq hBuf2 hhl1 hResHrr hChTr
                                               hDj hmR hmF hd0 hDone1 hRest)
                                  · have hWork3 : 2048 ≤ st3.workCap →
                                        ctx2.hs.work_buf ≠ 0#64 ∧ 274 ≤ st3.wlim ∧
                                        ctx2.hs.work_buf.toNat + 274 < 2 ^ 64 := by
                                      have hM3t :=
                                        hM3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                      have hWc := hM3t.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                      have hWl := hM3t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                      rw [← hWc, ← hWl]; unfold srvWlim
                                      rw [hBuf2.1.2.2.2.1, hBuf2.1.2.2.2.2.1, hBuf2.1.2.2.2.2.2.1]
                                      exact hWork
                                    sym =>
                                      fsteps_nogrp
                                      all_goals
                                        ftactic =>
                                          first
                                          | exact absurd ⟨by assumption, by assumption⟩ hNotBoth
                                          | (refine wpRoInd_with_mem_dch (P := fun mF =>
                                                (Eq (ctx2.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                                                  TrBufMem ctx.hs.transcript trBuf ⋆ OutReg ⋆
                                                  cell64 outLenPtr 0#64 ⋆ region pSidBuf 32 ⋆
                                                  region pSidLen 8 ⋆ Eq mR) mF ∧
                                                mF.inter ro.mem = ∅)
                                              ⟨by rw [hsp32]; framecalc, by assumption⟩
                                              fun mF ⟨hmF, hDj⟩ => ?_
                                             have hChSrc2 : (ctx2.hs.hs_buf ≠ 0#64 ∧
                                                 ctx2.hs.hs_buf_cap ≠ 0#64 ∧
                                                 chPtr = ctx2.hs.hs_buf ∧
                                                 chBs = hsBufBs.take chTotal.toNat ∧
                                                 chTotal.toNat ≤ hsBufBs.length ∧
                                                 hsBufBs.length < 2 ^ 64) ∨
                                                 TrFrameBytesReadable ro mF (Eq mR) chPtr chBs :=
                                               hChSrcEq.elim
                                                 (fun h1 => Or.inl (by
                                                   rw [hBuf2.1.2.2.2.2.2.1, hBuf2.1.2.2.2.2.2.2.1]
                                                   exact h1))
                                                 Or.inr
                                             exact srv_dispatch_flight_call ro Γ Ψ hSendFlight
                                               (ctx3 := ctx2) (res := res) hCtxV
                                               (hsAeadVtablesRo_of_same_aead hVtab hra1 hwa1 hDj)
                                               hDead3 hM3 hPre3 hSidLe3
                                               (hBuf2.1.2.2.2.2.2.2.2.2.2.symm ▸ hMethRo)
                                               hEvpMd hEvpAead hChL hCertL hCertMax hWork3
                                               hOutLenNN hOutCap hBuf2 hhl1 hResFl hChSrc2
                                               (bytesReadableDisj_mono_m hCertBrEq fun _ => hDj)
                                               hDj hmR hmF hd0 hDone1 hRest)

#assert_std3 srv_dispatch_ch_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

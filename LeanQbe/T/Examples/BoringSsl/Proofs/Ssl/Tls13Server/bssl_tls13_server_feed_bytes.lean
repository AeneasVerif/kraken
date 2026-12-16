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
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmFinHelpers
import LeanQbe.T.Logic.MemLemmas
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
# WP Soundness Proof for `bssl_tls13_server_feed_bytes`
(`Proofs.Ssl.Tls13Server.bssl_tls13_server_feed_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13 LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure `srvFeedLoopPure`, `srvStepPure`, & `SrvCtxMatchesPure` Helpers -/

private theorem wp_group1_fb {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {e : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (he : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') → wpRoInd ro Γ Ψ Q X (e (J, ())) m)
    (hb : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) e) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  exact he J fun xs m' hi => hc.1 xs m' (hb xs m' hi)

private theorem feed_beU16_eq_decode {rbBs rem : List UInt8}
    (htk : rbBs.take rem.length = rem) (h5 : 5 ≤ rem.length) :
    (beU16 [rbBs.getD 3 0, rbBs.getD 4 0] 0).toNat =
      (decodeU16BE ((rem.drop 3).take 2)).getD 0 := by
  have hlen : rem.length ≤ rbBs.length := by
    have h := congrArg List.length htk; rw [List.length_take] at h; omega
  have hg : ∀ k, k < rem.length → rbBs.getD k 0 = rem.getD k 0 := fun k hk => by
    have heq : (rbBs.take rem.length)[k]'(by simp [List.length_take]; omega) = rem[k]'hk := by
      simp [htk]
    rw [List.getElem_take] at heq
    have hrk : k < rbBs.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hrk, heq]
  rw [hg 3 (by omega), hg 4 (by omega), beU16_toNat_eq_decodeU16BE]; congr 1
  have h3 : 3 < rem.length := by omega
  have h4 : 4 < rem.length := by omega
  rw [List.drop_eq_getElem_cons h3, List.take_succ_cons,
    List.drop_eq_getElem_cons h4, List.take_succ_cons, List.take_zero]
  simp [List.getD, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4]

private theorem srvFeedLoopPure_fuel_mono (certDer privSeed : List UInt8) (hasOut : Bool)
    (outCap : Nat) : ∀ f1 f2 (st : SrvPureState) (stream outAcc : List UInt8),
      stream.length ≤ f1 → stream.length ≤ f2 →
      srvFeedLoopPure certDer privSeed hasOut outCap f1 st stream outAcc =
        srvFeedLoopPure certDer privSeed hasOut outCap f2 st stream outAcc := by
  intro f1; induction f1 with
  | zero => intro f2 st stream outAcc h1 _; cases f2 <;>
      simp [srvFeedLoopPure, show stream.length < 5 by omega]
  | succ k1 ih =>
    intro f2 st stream outAcc h1 h2
    by_cases hstop : stream.length < 5 ∨ st.srvState = 5#32
    · cases f2 <;> simp [srvFeedLoopPure, hstop]
    · cases f2 with | zero => omega | succ k2 =>
      simp only [srvFeedLoopPure, hstop, ↓reduceIte]
      by_cases hov : (decodeU16BE ((stream.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen
      · simp only [hov, ↓reduceIte]
      · simp only [hov, ↓reduceIte]
        by_cases hgt : 5 + (decodeU16BE ((stream.drop 3).take 2)).getD 0 > stream.length
        · simp only [hgt, ↓reduceIte]
        · simp only [hgt, ↓reduceIte]; split; · rfl
          exact ih k2 _ _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

private theorem srvFeedLoopPure_stop {certDer privSeed : List UInt8} {hasOut : Bool}
    {outCap : Nat} {st : SrvPureState} {stream outAcc : List UInt8}
    (hstop : stream.length < 5 ∨ st.srvState = 5#32) :
    srvFeedLoopPure certDer privSeed hasOut outCap stream.length st stream outAcc =
      ⟨1#32, st, stream, outAcc⟩ := by
  cases hl : stream.length with
  | zero => rfl | succ k => simp only [srvFeedLoopPure, hl] at hstop ⊢; simp [hstop]

private theorem srvFeedLoopPure_rbody_overflow {certDer privSeed : List UInt8} {hasOut : Bool}
    {outCap : Nat} {st : SrvPureState} {stream outAcc : List UInt8}
    (h5 : 5 ≤ stream.length) (hne5 : st.srvState ≠ 5#32)
    (hov : (decodeU16BE ((stream.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen) :
    let hasAlertOut := hasOut && decide (outAcc.length + 64 ≤ outCap)
    let alertBs := if hasAlertOut then srvFailEmitBytesPure st 22#32 st.wrAead?.isNone else []
    let outFin := if outAcc.length + alertBs.length ≤ outCap then outAcc ++ alertBs else outAcc
    srvFeedLoopPure certDer privSeed hasOut outCap stream.length st stream outAcc =
      ⟨-22#32, srvFailEmitPure st 22#32 hasAlertOut, stream, outFin⟩ := by
  dsimp only; conv => lhs; rw [show stream.length = (stream.length - 1) + 1 by omega]
  simp only [srvFeedLoopPure, show ¬ (stream.length < 5 ∨ st.srvState = 5#32) by
      rintro (h | h); omega; exact hne5 h, hov, ↓reduceIte]

private theorem srvFeedLoopPure_short {certDer privSeed : List UInt8} {hasOut : Bool}
    {outCap : Nat} {st : SrvPureState} {stream outAcc : List UInt8}
    (h5 : 5 ≤ stream.length) (hne5 : st.srvState ≠ 5#32)
    (hle : ¬ (decodeU16BE ((stream.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen)
    (hgt : 5 + (decodeU16BE ((stream.drop 3).take 2)).getD 0 > stream.length) :
    srvFeedLoopPure certDer privSeed hasOut outCap stream.length st stream outAcc =
      ⟨1#32, st, stream, outAcc⟩ := by
  conv => lhs; rw [show stream.length = (stream.length - 1) + 1 by omega]
  simp only [srvFeedLoopPure, show ¬ (stream.length < 5 ∨ st.srvState = 5#32) by
      rintro (h | h); omega; exact hne5 h, hle, hgt, ↓reduceIte]

private theorem srvFeedLoopPure_step {certDer privSeed : List UInt8} {hasOut : Bool}
    {outCap : Nat} {st : SrvPureState} {stream outAcc : List UInt8}
    (h5 : 5 ≤ stream.length) (hne5 : st.srvState ≠ 5#32)
    (hle : ¬ (decodeU16BE ((stream.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen)
    (hfit : 5 + (decodeU16BE ((stream.drop 3).take 2)).getD 0 ≤ stream.length) :
    let rlen := 5 + (decodeU16BE ((stream.drop 3).take 2)).getD 0
    let hasStepOut := hasOut && decide (outAcc.length + 16384 ≤ outCap)
    let stepRes := srvStepPure st certDer privSeed 1#64 (stream.take rlen) hasStepOut
    let outNext :=
      if outAcc.length + stepRes.outBs.length ≤ outCap then outAcc ++ stepRes.outBs else outAcc
    srvFeedLoopPure certDer privSeed hasOut outCap stream.length st stream outAcc =
      if stepRes.rc.toInt < 0 then ⟨stepRes.rc, stepRes.st, stream.drop rlen, outNext⟩
      else srvFeedLoopPure certDer privSeed hasOut outCap (stream.drop rlen).length
        stepRes.st (stream.drop rlen) outNext := by
  dsimp only; conv => lhs; rw [show stream.length = (stream.length - 1) + 1 by omega]
  simp only [srvFeedLoopPure, show ¬ (stream.length < 5 ∨ st.srvState = 5#32) by
      rintro (h | h); omega; exact hne5 h, hle,
    show ¬ 5 + (decodeU16BE ((stream.drop 3).take 2)).getD 0 > stream.length by omega, ↓reduceIte]
  split; · rfl
  exact srvFeedLoopPure_fuel_mono certDer privSeed hasOut outCap (stream.length - 1) _ _ _ _
    (by rw [List.length_drop]; omega) (Nat.le_refl _)

private theorem srvStepPure_inPtr_irrel (st : SrvPureState) (certDer privSeed : List UInt8)
    {p : BitVec 64} (hp : p ≠ 0#64) (inBs : List UInt8) (hasOut : Bool) :
    srvStepPure st certDer privSeed p inBs hasOut =
      srvStepPure st certDer privSeed 1#64 inBs hasOut := by
  have h1 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have hfin : srvFinStepPure st p inBs hasOut = srvFinStepPure st 1#64 inBs hasOut := by
    unfold srvFinStepPure; simp only [hp, h1, false_or]
  unfold srvStepPure
  simp only [hp, h1, false_or, hfin]

private theorem srvFailEmitBytesPure_len_le_30 (st : SrvPureState) (alert : BitVec 32)
    (allowPlain : Bool) : (srvFailEmitBytesPure st alert allowPlain).length ≤ 30 := by
  unfold srvFailEmitBytesPure
  cases st.wrAead? with
  | none => cases allowPlain <;> simp [plainFatalAlertBytes]
  | some p =>
    rcases p with ⟨c, wrKeys, seq⟩; dsimp only
    by_cases hseq : seq = 0xffffffffffffffff#64
    · simp [hseq]
    · rw [ite_eq_right hseq]
      obtain ⟨sealed, hSeal, hLen⟩ := seal_alert_ok_len_ff c wrKeys (UInt64.ofBitVec seq)
        (UInt8.ofNat (alert.toNat % 256)) (by simpa using hseq)
      have hSeal' : tlsRecordSealBssl c wrKeys (UInt64.ofBitVec seq)
          [2, UInt8.ofNat (alert.toNat % 256)] ssl3RtAlert 0 = .ok sealed := hSeal
      rw [hSeal']; dsimp only; rw [List.length_append, hLen]; split <;> simp [ccsRecordBytes]

private theorem tls13RecordSeal_len_fb (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seq : UInt64)
    (content : List UInt8) (ctype : UInt8) :
    (tls13RecordSeal c keys seq content ctype 0).length = content.length + 22 := by
  dsimp only [tls13RecordSeal]
  rw [List.length_append, tls13RecordAad_length, tls13AeadSeal_length,
    tls13PackInnerPlaintext_length]; omega

private theorem srvEd25519Sign_len_fb {seed msg : List UInt8} (hs : seed.length = 32) :
    (srvEd25519Sign seed msg).length = 64 := by
  unfold srvEd25519Sign ed25519SignSpec
  simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
    List.length_append, Ed25519.edScalarMulAddBytes_length]
  unfold Ed25519.edScalarmultBaseSpec Ed25519.edPointEncode; simp [Ed25519.natToLEBytes_length]

private theorem emitShRecBytes_sh_len_le (grp cipher : BitVec 16)
    (sid rand32 pubX pubP : List UInt8) (hsid : sid.length ≤ 32)
    (hr : rand32.length = 32) (hx : pubX.length = 32) (hp : pubP.length = 65) :
    (emitShRecBytes grp cipher false sid rand32 pubX pubP).length ≤ 160 := by
  unfold emitShRecBytes
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
    u16BeBytes_length, u24BeBytes_length, hr]; split <;> simp [hx, hp] <;> omega

private theorem bt_update_some_fb {bt : BufferedTranscript} {h : Tls13Hash} (msg : List UInt8)
    (herr : bt.err = false) (hmd : bt.md? = some h) :
    (bt.update msg).2 = { bt with hashedMsgs := bt.hashedMsgs ++ msg } := by
  simp [BufferedTranscript.update, herr, hmd]

private theorem srvComputeEcdheState_ok_props {st stE : SrvPureState}
    (hx : st.ecdhePublicX.length = 32) (hp : st.ecdhePublicP.length = 65)
    (h : srvComputeEcdheState st = .ok stE) :
    stE.srvState = st.srvState ∧ stE.dead = st.dead ∧ stE.workCap = st.workCap ∧
    stE.wlim = st.wlim ∧ stE.hsBufEnabled = st.hsBufEnabled ∧ stE.hsBufCap = st.hsBufCap ∧
    stE.cipherId = st.cipherId ∧ stE.hashLen = st.hashLen ∧
    stE.legacySidLen = st.legacySidLen ∧ stE.serverRandom = st.serverRandom ∧
    stE.bt = st.bt ∧ stE.btCid? = st.btCid? ∧
    stE.ecdhePublicX.length = 32 ∧ stE.ecdhePublicP.length = 65 := by
  unfold srvComputeEcdheState at h; split at h <;> dsimp only at h
  · have hkgLen : ∀ s p, srvP256KeygenSec1 s = some p → p.length = 65 := fun s p hkg => by
      unfold srvP256KeygenSec1 at hkg; split at hkg
      · split at hkg
        · injection hkg with hEq; subst hEq; simp [LeanQbe.T.Native.decodeBytesAux_length]
        · cases hkg
      · cases hkg
    cases h1 : srvP256KeygenSec1 st.ecdhePrivate with
    | some pub =>
      rw [h1] at h; dsimp only at h
      cases h2 : srvP256EcdhSec1 st.ecdhePrivate st.peerPubP with
      | none => rw [h2] at h; cases h
      | some sh => rw [h2] at h; injection h with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx, hkgLen _ _ h1⟩
    | none =>
      rw [h1] at h; dsimp only at h
      cases h2 : srvP256KeygenSec1 (p256ClampBytes st.ecdhePrivate) with
      | none => rw [h2] at h; cases h
      | some pub =>
        rw [h2] at h; dsimp only at h
        cases h3 : srvP256EcdhSec1 (p256ClampBytes st.ecdhePrivate) st.peerPubP with
        | none => rw [h3] at h; cases h
        | some sh => rw [h3] at h; injection h with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx, hkgLen _ _ h2⟩
  · cases h1 : srvX25519Ecdh st.ecdhePrivate st.peerPubX with
    | none => rw [h1] at h; cases h
    | some sh => rw [h1] at h; injection h with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, LeanQbe.T.Native.decodeBytesAux_length _ 32, hp⟩

private theorem srvFlightPure_ok_props {st : SrvPureState} {certDer privSeed chMsg : List UInt8}
    {c : Tls13Cipher} {flightBs : List UInt8} {stFin : SrvPureState}
    (hsid : st.legacySidLen.toNat ≤ 32) (hpriv : privSeed.length = 32)
    (hrand : st.serverRandom.length = 32) (hx : st.ecdhePublicX.length = 32)
    (hp : st.ecdhePublicP.length = 65) (hchL : chMsg.length ≤ max 16384 st.hsBufCap)
    (hmd0 : st.srvState = 0#32 → st.bt.md? = none)
    (hbtBnd : ∀ (c' : Tls13Cipher), (st.bt.md? = none ∨ st.bt.md? = some c'.hash) →
      st.bt.buffer.length + st.bt.hashedMsgs.length +
        max 16384 st.hsBufCap + certDer.length + 512 < maxHashMsgBytes c'.hash)
    (h : srvFlightPure st certDer privSeed chMsg 0 16384 = .ok c flightBs stFin) :
    flightBs.length ≤ 16384 ∧ stFin.srvState = 4#32 ∧ stFin.hsState = 7#32 ∧
    stFin.dead = false ∧ stFin.workCap = st.workCap ∧ stFin.wlim = st.wlim ∧
    stFin.hsBufEnabled = st.hsBufEnabled ∧ stFin.hsBufCap = st.hsBufCap ∧
    stFin.legacySidLen = st.legacySidLen ∧ SrvReadFinPre stFin := by
  unfold srvFlightPure at h
  cases hec : srvComputeEcdheState st with
  | err _ _ => rw [hec] at h; cases h
  | ok stE =>
    rw [hec] at h; dsimp only at h
    obtain ⟨hsE, _, hwcE, hwlE, hhbE, hhcE, _, _, hsidE, hrandE, hbtE, _, hxE, hpE⟩ :=
      srvComputeEcdheState_ok_props hx hp hec
    by_cases hcap0 : 0 > 16384 ∨ 16384 - 0 < 256 ∨ stE.workCap < 2048
    · rw [ite_eq_left hcap0] at h; cases h
    rw [ite_eq_right hcap0] at h
    by_cases herr : stE.bt.err = true; · rw [ite_eq_left herr] at h; cases h
    rw [ite_eq_right herr] at h; have herrF : stE.bt.err = false := Bool.eq_false_iff.mpr herr
    cases hcc : cipherIdToCipher? stE.cipherId with
    | none => rw [hcc] at h; cases h
    | some c0 =>
      rw [hcc] at h; dsimp only at h
      have hbt0 : ∃ bt0 : BufferedTranscript,
          (if stE.srvState = 0#32 then
             if stE.bt.md?.isSome ∧ stE.btCid? ≠ some c0 then none
             else some (c0, (stE.bt.initHash (UInt16.ofBitVec stE.cipherId)).2)
           else if stE.bt.md? = some c0.hash then some (c0, stE.bt) else none) = some (c0, bt0) ∧
          bt0.err = false ∧ bt0.md? = some c0.hash ∧
          bt0.hashedMsgs.length + max 16384 st.hsBufCap + certDer.length + 512 <
            maxHashMsgBytes c0.hash := by
        by_cases hs0 : stE.srvState = 0#32
        · rw [ite_eq_left hs0] at h ⊢
          by_cases hmdB : stE.bt.md?.isSome ∧ stE.btCid? ≠ some c0
          · rw [ite_eq_left hmdB] at h; cases h
          rw [ite_eq_right hmdB]
          have hmdN : stE.bt.md? = none := by rw [hbtE]; exact hmd0 (hsE ▸ hs0)
          have hcf : cipherFromId? (UInt16.ofBitVec stE.cipherId) = some c0 := hcc
          have hih : (stE.bt.initHash (UInt16.ofBitVec stE.cipherId)).2 =
              { stE.bt with md? := some c0.hash, hashedMsgs := stE.bt.buffer, buffer := [] } := by
            simp [BufferedTranscript.initHash, herrF, hmdN, hcf]
          have hb := hbtBnd c0 (Or.inl (hbtE ▸ hmdN)); rw [← hbtE] at hb
          exact ⟨_, rfl, by simp [hih, herrF], by simp [hih], by simp [hih]; omega⟩
        · rw [ite_eq_right hs0] at h ⊢
          by_cases hmdEq : stE.bt.md? = some c0.hash
          · rw [ite_eq_left hmdEq]; have hb := hbtBnd c0 (Or.inr (hbtE ▸ hmdEq))
            rw [← hbtE] at hb; exact ⟨stE.bt, rfl, herrF, hmdEq, by omega⟩
          · rw [ite_eq_right hmdEq] at h; cases h
      obtain ⟨bt0, hbtEq, hbt0Err, hbt0Md, hbt0Bnd⟩ := hbt0
      rw [hbtEq] at h; dsimp only at h
      by_cases hhl : stE.hashLen ≠ c0.hash.digestLen; · rw [ite_eq_left hhl] at h; cases h
      rw [ite_eq_right hhl] at h; have hhl0 := Classical.not_not.mp hhl
      let shRec := emitShRecBytes stE.selectedGroup stE.cipherId false
        (stE.legacySid.take stE.legacySidLen.toNat) stE.serverRandom stE.ecdhePublicX
        stE.ecdhePublicP
      let btSh := ((bt0.update chMsg).2.update (shRec.drop 5)).2
      let ccsOpt :=
        if stE.sendCcs ∧ !stE.ccsSent ∧ 0 + shRec.length + 6 ≤ 16384 then ccsRecordBytes else []
      let pos2 := 0 + shRec.length + ccsOpt.length
      by_cases h2 : 16384 < pos2 + 38; · rw [ite_eq_left h2] at h; cases h
      rw [ite_eq_right h2] at h
      let ksHs := ksDeriveHandshake (ksAdvance (ksInit c0 none) stE.ecdheShared)
        (c0.hash.hash btSh.hashedMsgs)
      let hsWrKeys := deriveTrafficKeys c0 ksHs.serverHsSecret
      let eeRec := tls13RecordSeal c0 hsWrKeys 0 srvEeMsgBytes ssl3RtHandshake 0
      let certMsg := srvCertMsgBytes certDer
      by_cases h3 : 16384 < pos2 + eeRec.length + certMsg.length + 64 ∨ stE.wlim < certMsg.length
      · rw [ite_eq_left h3] at h; cases h
      rw [ite_eq_right h3] at h
      by_cases h4 : 16384 < certMsg.length; · rw [ite_eq_left h4] at h; cases h
      rw [ite_eq_right h4] at h
      let certRec := tls13RecordSeal c0 hsWrKeys 1 certMsg ssl3RtHandshake 0
      by_cases h5 : 16384 < pos2 + eeRec.length + certRec.length + 104
      · rw [ite_eq_left h5] at h; cases h
      rw [ite_eq_right h5] at h
      let btCert := ((btSh.update srvEeMsgBytes).2.update certMsg).2
      let cvMsg := srvCvMsgBytes (srvEd25519Sign privSeed
        (certVerifySigInput true (c0.hash.hash btCert.hashedMsgs)))
      let cvRec := tls13RecordSeal c0 hsWrKeys 2 cvMsg ssl3RtHandshake 0
      let btCv := (btCert.update cvMsg).2
      let finMsg := srvFinMsgBytes (tls13FinishedVerifyData c0.hash
        (hkdfExpandLabel c0.hash ksHs.serverHsSecret labelFinished [] c0.hash.digestLen)
        (c0.hash.hash btCv.hashedMsgs))
      by_cases h6 : 16384 < pos2 + eeRec.length + certRec.length + cvRec.length + finMsg.length + 32
      · rw [ite_eq_left h6] at h; cases h
      rw [ite_eq_right h6] at h
      injection h with hcEq hfbEq hstEq; subst hcEq hfbEq hstEq
      refine ⟨by
          dsimp only [pos2, shRec, ccsOpt, eeRec, certRec, cvRec, finMsg, certMsg, cvMsg, ksHs,
            hsWrKeys, btCv, btCert, btSh] at h6 ⊢
          simp only [List.length_append, tls13RecordSeal_len_fb] at h6 ⊢; omega,
        rfl, rfl, rfl, hwcE, hwlE, hhbE, hhcE, hsidE, fun c' hc' => ?_⟩
      change cipherIdToCipher? stE.cipherId = some c' at hc'
      rw [hcc] at hc'; injection hc' with hc'; subst hc'
      have hshL : shRec.length ≤ 160 := emitShRecBytes_sh_len_le _ _ _ _ _ _
        (by rw [List.length_take, hsidE]; omega) (hrandE ▸ hrand) hxE hpE
      have hcvL : cvMsg.length = 72 := by
        dsimp only [cvMsg, srvCvMsgBytes, encodeU16BE]; simp [srvEd25519Sign_len_fb hpriv]
      have hcertL : certMsg.length = 13 + certDer.length := by
        dsimp only [certMsg, srvCertMsgBytes, encodeU24BE]; simp; omega
      have hfinL : finMsg.length = 4 + c0.hash.digestLen := by
        dsimp only [finMsg, srvFinMsgBytes, encodeU24BE, tls13FinishedVerifyData]
        simp [Tls13Hash.hmac_length]; omega
      have hdl : c0.hash.digestLen ≤ 48 := by
        rcases cipher_digestLen_32_or_48 c0 with h | h <;> omega
      have hbu : ∀ (bt : BufferedTranscript) (msg : List UInt8), bt.err = false →
          bt.md? = some c0.hash → (bt.update msg).2.err = false ∧
          (bt.update msg).2.md? = some c0.hash ∧
          (bt.update msg).2.hashedMsgs.length = bt.hashedMsgs.length + msg.length :=
        fun bt msg he hm => by rw [bt_update_some_fb msg he hm]; exact ⟨he, hm, List.length_append⟩
      obtain ⟨he1, hm1, hl1⟩ := hbu bt0 chMsg hbt0Err hbt0Md
      obtain ⟨he2, hm2, hl2⟩ := hbu _ (shRec.drop 5) he1 hm1
      obtain ⟨he3, hm3, hl3⟩ := hbu btSh srvEeMsgBytes he2 hm2
      obtain ⟨he4, hm4, hl4⟩ := hbu _ certMsg he3 hm3
      obtain ⟨he5, hm5, hl5⟩ := hbu btCert cvMsg he4 hm4
      obtain ⟨he6, hm6, hl6⟩ := hbu btCv finMsg he5 hm5
      have hd5 : (shRec.drop 5).length ≤ 155 := by rw [List.length_drop]; omega
      have heeL : srvEeMsgBytes.length = 6 := rfl
      refine ⟨hhl0, rfl, he6, hm6, rfl, ?_⟩
      change (btCv.update finMsg).2.hashedMsgs.length + 128 < maxHashMsgBytes c0.hash
      dsimp only [btCv, btCert, btSh] at hl3 hl4 hl5 hl6 ⊢; omega

private theorem srvSendHrrPure_props (st : SrvPureState) (chBs sidBs : List UInt8) (hasOut : Bool) :
    let res := srvSendHrrPure st chBs sidBs hasOut
    (hasOut = false → res.outBs = []) ∧
    ((st.srvState ≠ 1#32 → sidBs.length ≤ 32) → res.outBs.length ≤ 16384) ∧
    (¬ res.rc.toInt < 0 → st.bt.md? = none → sidBs.length ≤ 32 →
      ∃ c, cipherIdToCipher? st.cipherId = some c ∧ res.st.srvState = 1#32 ∧
        res.st.hrrReceived = true ∧ res.st.dead = st.dead ∧
        res.st.finishedVerified = st.finishedVerified ∧ res.st.cipherId = st.cipherId ∧
        res.st.legacySidLen = st.legacySidLen ∧ res.st.workCap = st.workCap ∧
        res.st.wlim = st.wlim ∧ res.st.hsBufEnabled = st.hsBufEnabled ∧
        res.st.hsBufCap = st.hsBufCap ∧ res.st.btCid? = some c ∧ res.st.bt.err = false ∧
        res.st.bt.md? = some c.hash ∧ res.st.bt.buffer = [] ∧
        res.st.bt.hashedMsgs.length ≤ 140) := by
  unfold srvSendHrrPure
  by_cases h1 : st.srvState = 1#32
  · rw [ite_eq_left h1]
    exact ⟨fun _ => rfl, fun _ => Nat.zero_le _,
      fun h => absurd (by decide : (-47#32 : BitVec 32).toInt < 0) h⟩
  · rw [ite_eq_right h1]
    cases hcid : cipherIdToCipher? st.cipherId with
    | none => exact ⟨fun _ => rfl, fun _ => Nat.zero_le _,
        fun h => absurd (by decide : (-80#32 : BitVec 32).toInt < 0) h⟩
    | some c =>
      dsimp only
      by_cases hbad : st.bt.err ∨ (st.bt.md?.isSome ∧ st.btCid? ≠ some c) ∨ !hasOut
      · rw [ite_eq_left hbad]
        exact ⟨fun _ => rfl, fun _ => Nat.zero_le _,
          fun h => absurd (by decide : (-80#32 : BitVec 32).toInt < 0) h⟩
      · rw [ite_eq_right hbad]
        have hho : hasOut = true := by cases hasOut <;> simp_all
        have herr : st.bt.err = false := by cases he : st.bt.err <;> simp_all
        have hlen := emitShRecBytes_hrr_len st.selectedGroup st.cipherId sidBs
          kHelloRetryRequest st.ecdhePublicX st.ecdhePublicP rfl
        refine ⟨fun h => absurd h (by rw [hho]; decide), fun hsid => ?_, fun _ hmdN hsid => ?_⟩
        · have hsid32 := hsid h1
          rw [List.length_append, hlen]; split <;> simp [ccsRecordBytes] <;> omega
        · refine ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          have hcf : cipherFromId? (UInt16.ofBitVec st.cipherId) = some c := hcid
          have hdl : c.hash.digestLen ≤ 48 := by
            rcases cipher_digestLen_32_or_48 c with h | h <;> omega
          unfold srvHrrTranscript
          simp only [BufferedTranscript.initHash, BufferedTranscript.update,
            BufferedTranscript.updateForHrr, herr, hmdN, Option.isSome_none, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, hcf, List.length_append, List.length_cons,
            List.length_nil, List.length_drop, Tls13Hash.hash_length, hlen]
          exact ⟨trivial, trivial, trivial, by omega⟩

private def FeedPureInv (certDer : List UInt8) (st0 st : SrvPureState) : Prop :=
  st.dead = false ∧ st.srvState ≠ 255#32 ∧ st.workCap = st0.workCap ∧ st.wlim = st0.wlim ∧
  st.hsBufEnabled = st0.hsBufEnabled ∧ st.hsBufCap = st0.hsBufCap ∧
  (st.hrrReceived = true → st.legacySidLen.toNat ≤ 32) ∧
  (st.srvState = 0#32 → st.finishedVerified = false ∧ st.hrrReceived = false ∧
    st.btCid? = none ∧ st.bt.md? = none ∧ ∀ (c : Tls13Cipher),
      st.bt.buffer.length + st.bt.hashedMsgs.length +
        max 16384 st.hsBufCap + certDer.length + 768 < maxHashMsgBytes c.hash) ∧
  (st.srvState = 1#32 → st.finishedVerified = false ∧ st.hrrReceived = true ∧
    (∀ c, cipherIdToCipher? st.cipherId = some c →
      (st.btCid? = none ∧ st.bt.md? = none) ∨ (st.btCid? = some c ∧ st.bt.md? = some c.hash)) ∧
    (st.bt.err = false →
      ∃ c, cipherIdToCipher? st.cipherId = some c ∧ st.btCid? = some c ∧
        st.bt.md? = some c.hash) ∧
    ∀ (c : Tls13Cipher), (st.bt.md? = none ∨ st.bt.md? = some c.hash) →
      st.bt.buffer.length + st.bt.hashedMsgs.length +
        max 16384 st.hsBufCap + certDer.length + 512 < maxHashMsgBytes c.hash) ∧
  (st.srvState = 4#32 → st.hsState ≠ 14#32 → SrvReadFinPre st)

private abbrev StepPropsOk (certDer : List UInt8) (st0 : SrvPureState) (hasOut : Bool)
    (r : SrvStepRes) : Prop :=
  (hasOut = false → r.outBs = []) ∧ r.outBs.length ≤ 16384 ∧
  (¬ r.rc.toInt < 0 → FeedPureInv certDer st0 r.st)

private theorem stepPropsOk_err {certDer : List UInt8} {st0 stX : SrvPureState} {hasOut : Bool}
    (al : BitVec 32) (hneg : (-al).toInt < 0) :
    StepPropsOk certDer st0 hasOut ⟨-al, stX, []⟩ :=
  ⟨fun _ => rfl, Nat.zero_le _, fun h => absurd hneg h⟩

private theorem stepPropsOk_fail {certDer : List UInt8} {st0 stX : SrvPureState} {hasOut : Bool}
    (al : BitVec 32) (ap : Bool) (hneg : (-al).toInt < 0) :
    StepPropsOk certDer st0 hasOut ⟨-al, srvFailEmitPure stX al hasOut,
      if hasOut then srvFailEmitBytesPure stX al ap else []⟩ :=
  ⟨fun h => by simp [h], by
      split; exact Nat.le_trans (srvFailEmitBytesPure_len_le_30 _ _ _) (by decide)
      exact Nat.zero_le _, fun h => absurd hneg h⟩

private theorem srvDispatchChPure_props {st0 st : SrvPureState}
    {certDer privSeed chBs : List UInt8} {hasOut : Bool}
    (hInv : FeedPureInv certDer st0 st) (h01 : st.srvState = 0#32 ∨ st.srvState = 1#32)
    (hpriv : privSeed.length = 32) (hrand : st.serverRandom.length = 32)
    (hx : st.ecdhePublicX.length = 32) (hp : st.ecdhePublicP.length = 65)
    (hchL : chBs.length ≤ max 16384 st.hsBufCap) :
    StepPropsOk certDer st0 hasOut (srvDispatchChPure st certDer privSeed chBs hasOut) := by
  obtain ⟨hd, hne255, hwc, hwl, hhb, hhc, hsid32, hs0, hs1, hs4⟩ := hInv
  have hrunF : ∀ (stX : SrvPureState), stX.dead = false →
      (stX.srvState = 0#32 ∨ stX.srvState = 1#32) → stX.legacySidLen.toNat ≤ 32 →
      stX.serverRandom.length = 32 → stX.ecdhePublicX.length = 32 → stX.ecdhePublicP.length = 65 →
      stX.workCap = st0.workCap → stX.wlim = st0.wlim → stX.hsBufEnabled = st0.hsBufEnabled →
      stX.hsBufCap = st0.hsBufCap → (stX.srvState = 0#32 → stX.bt.md? = none) →
      (∀ (c' : Tls13Cipher), (stX.bt.md? = none ∨ stX.bt.md? = some c'.hash) →
        stX.bt.buffer.length + stX.bt.hashedMsgs.length +
          max 16384 stX.hsBufCap + certDer.length + 512 < maxHashMsgBytes c'.hash) →
      StepPropsOk certDer st0 hasOut (if !hasOut then ⟨-80#32, stX, []⟩ else
        match srvFlightPure stX certDer privSeed chBs 0 16384 with
        | .ok _ flightBs stF => ⟨1#32, stF, flightBs⟩ | .err al _ stF => ⟨-al, stF, []⟩) := by
    intro stX hdX h01X hsidX hrX hxX hpX hwcX hwlX hhbX hhcX hmd0X hbtX
    by_cases hho : hasOut = false
    · rw [ite_eq_left (by simp [hho] : (!hasOut) = true)]; exact stepPropsOk_err 80#32 (by decide)
    · have hht : hasOut = true := by cases hasOut <;> simp_all
      rw [ite_eq_right (by simp [hht] : ¬ (!hasOut) = true)]
      cases hfl : srvFlightPure stX certDer privSeed chBs 0 16384 with
      | ok c flightBs stF =>
        obtain ⟨hfbLe, hs4F, _, hdF, hwcF, hwlF, hhbF, hhcF, hsidF, hrfF⟩ :=
          srvFlightPure_ok_props hsidX hpriv hrX hxX hpX
            (by rw [hhcX, ← hhc]; exact hchL) hmd0X hbtX hfl
        exact ⟨fun h => absurd h hho, hfbLe, fun _ => ⟨hdF, by rw [hs4F]; decide,
          hwcF.trans hwcX, hwlF.trans hwlX, hhbF.trans hhbX, hhcF.trans hhcX,
          (fun _ => by rw [hsidF]; exact hsidX), (fun h => by rw [hs4F] at h; cases h),
          (fun h => by rw [hs4F] at h; cases h), fun _ _ => hrfF⟩⟩
      | err al _ stF =>
        refine stepPropsOk_err al ?_
        unfold srvFlightPure at hfl
        cases hec : srvComputeEcdheState stX with
        | err alE _ =>
          rw [hec] at hfl; injection hfl with hal _ _; subst hal
          unfold srvComputeEcdheState at hec; split at hec <;> dsimp only at hec
          · cases h1 : srvP256KeygenSec1 stX.ecdhePrivate <;> rw [h1] at hec <;> dsimp only at hec
            · cases h2 : srvP256KeygenSec1 _ <;> rw [h2] at hec <;> dsimp only at hec
              · cases hec; decide
              · cases h3 : srvP256EcdhSec1 _ _ <;> rw [h3] at hec <;> cases hec; decide
            · cases h2 : srvP256EcdhSec1 _ _ <;> rw [h2] at hec <;> cases hec; decide
          · cases h1 : srvX25519Ecdh _ _ <;> rw [h1] at hec <;> cases hec; decide
        | ok stE =>
          rw [hec] at hfl; dsimp only at hfl
          repeat (first | (split at hfl; try (cases hfl; decide)) | cases hfl)
  unfold srvDispatchChPure
  by_cases hmt : chBs.getD 0 0 ≠ 1
  · rw [ite_eq_left hmt]; exact stepPropsOk_err 10#32 (by decide)
  rw [ite_eq_right hmt]
  by_cases htr : 4 + (beU24 chBs 1).toNat < chBs.length
  · rw [ite_eq_left htr]; exact stepPropsOk_err 10#32 (by decide)
  rw [ite_eq_right htr]
  by_cases hneL : 4 + (beU24 chBs 1).toNat ≠ chBs.length
  · rw [ite_eq_left hneL]; exact stepPropsOk_err 50#32 (by decide)
  rw [ite_eq_right hneL]
  have hcp := chpParseChCorePure_props (chBs.drop 4)
  cases hres : chpParseChCorePure (chBs.drop 4) with
  | err code => rw [hres] at hcp; exact ⟨fun _ => rfl, Nat.zero_le _, fun h => absurd hcp h⟩
  | ok cipher sid grpBits ox op =>
    rw [hres] at hcp; obtain ⟨_, hsidL, _, _⟩ := hcp; dsimp only
    by_cases hhrr : st.hrrReceived = true
    · rw [ite_eq_left hhrr]
      have hs1Eq : st.srvState = 1#32 :=
        h01.elim (fun h0 => absurd hhrr (by rw [(hs0 h0).2.1]; decide)) id
      have hbt1 := (hs1 hs1Eq).2.2.2.2
      by_cases hbadSid : (!((cipher == st.cipherId) && (sid.length == st.legacySidLen.toNat) &&
          (sid.length == 0 || (sid == st.legacySid.take st.legacySidLen.toNat)))) = true
      · rw [ite_eq_left hbadSid]; exact stepPropsOk_err 47#32 (by decide)
      rw [ite_eq_right hbadSid]
      have hHrr1 : StepPropsOk certDer st0 hasOut (srvSendHrrPure
          { st with peerPubX := ox.getD st.peerPubX } chBs
          (st.legacySid.take st.legacySidLen.toNat) hasOut) := by
        have hh := srvSendHrrPure_props { st with peerPubX := ox.getD st.peerPubX } chBs
          (st.legacySid.take st.legacySidLen.toNat) hasOut
        exact ⟨hh.1, hh.2.1 (fun h => absurd hs1Eq h), fun hneg => by
          unfold srvSendHrrPure at hneg; simp [hs1Eq] at hneg⟩
      split
      · cases op with
        | some p =>
          exact hrunF _ hd h01 (hsid32 hhrr) hrand hx hp hwc hwl hhb hhc
            (fun h => by rw [hs1Eq] at h; cases h) hbt1
        | none => exact hHrr1
      · split
        · exact hrunF _ hd h01 (hsid32 hhrr) hrand hx hp hwc hwl hhb hhc
            (fun h => by rw [hs1Eq] at h; cases h) hbt1
        · exact hHrr1
    · rw [ite_eq_right hhrr]
      have hs0Eq : st.srvState = 0#32 := h01.elim id (fun h1 => absurd (hs1 h1).2.1 hhrr)
      obtain ⟨hfin0, _, hcidN, hmdN, hbt0⟩ := hs0 hs0Eq
      have hsidBv : (BitVec.ofNat 8 sid.length).toNat ≤ 32 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsidL
      have hbt0' : ∀ (c' : Tls13Cipher), (st.bt.md? = none ∨ st.bt.md? = some c'.hash) →
          st.bt.buffer.length + st.bt.hashedMsgs.length +
            max 16384 st.hsBufCap + certDer.length + 512 < maxHashMsgBytes c'.hash :=
        fun c' _ => by have := hbt0 c'; omega
      have hHrrOk : ∀ (stBase : SrvPureState), stBase.srvState = 0#32 → stBase.dead = false →
          stBase.finishedVerified = false → stBase.legacySidLen.toNat ≤ 32 →
          stBase.workCap = st0.workCap → stBase.wlim = st0.wlim →
          stBase.hsBufEnabled = st0.hsBufEnabled → stBase.hsBufCap = st0.hsBufCap →
          stBase.bt = st.bt → StepPropsOk certDer st0 hasOut
            (srvSendHrrPure stBase chBs sid hasOut) := by
        intro stBase hsB hdB hfinB hsidB hwcB hwlB hhbB hhcB hbtB
        have hh := srvSendHrrPure_props stBase chBs sid hasOut
        refine ⟨hh.1, hh.2.1 (fun _ => hsidL), fun hneg => ?_⟩
        obtain ⟨c, hcidC, hs1', hhrr', hd', hfin', hcidEq, hsidEq, hwc', hwl', hhb', hhc',
          hbtCid', herr', hmd', hbuf', hlen'⟩ := hh.2.2 hneg (hbtB ▸ hmdN) hsidL
        exact ⟨hd'.trans hdB, by rw [hs1']; decide, hwc'.trans hwcB, hwl'.trans hwlB,
          hhb'.trans hhbB, hhc'.trans hhcB, (fun _ => by rw [hsidEq]; exact hsidB),
          (fun h => by rw [hs1'] at h; cases h), (fun _ => ⟨hfin'.trans hfinB, hhrr',
            (fun c' hc' => by
              rw [hcidEq, hcidC] at hc'; injection hc' with hc'; subst hc'
              exact Or.inr ⟨hbtCid', hmd'⟩),
            (fun _ => ⟨c, hcidEq ▸ hcidC, hbtCid', hmd'⟩), fun c' _ => by
              have hb := hbt0 c'; rw [hbuf', hhc', hhcB, ← hhc]
              simp only [List.length_nil]; omega⟩), fun h => by rw [hs1'] at h; cases h⟩
      let selGrp : BitVec 16 := if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16
      let stBase : SrvPureState :=
        { st with
          peerPubX := ox.getD st.peerPubX, cipherId := cipher,
          hashLen := if cipher == 0x1302#16 then 48 else 32,
          keyLen := if cipher == 0x1301#16 then 16 else 32,
          legacySidLen := BitVec.ofNat 8 sid.length,
          legacySid :=
            if sid.length > 0 then sid ++ st.legacySid.drop sid.length else st.legacySid,
          selectedGroup := selGrp, hsSecrets? := none, resumptionSecret? := none }
      by_cases hgrp : (selGrp == 0x0017#16) = true
      · rw [ite_eq_left hgrp]
        cases op with
        | some p =>
          exact hrunF { stBase with peerPubP := p } hd h01 hsidBv hrand hx hp hwc hwl hhb hhc
            (fun _ => hmdN) hbt0'
        | none => exact hHrrOk stBase hs0Eq hd hfin0 hsidBv hwc hwl hhb hhc rfl
      · rw [ite_eq_right hgrp]
        by_cases hox : ox.isSome = true
        · rw [ite_eq_left hox]
          exact hrunF stBase hd h01 hsidBv hrand hx hp hwc hwl hhb hhc (fun _ => hmdN) hbt0'
        · rw [ite_eq_right hox]
          exact hHrrOk stBase hs0Eq hd hfin0 hsidBv hwc hwl hhb hhc rfl

private theorem srvStepChPure_props {st0 st : SrvPureState}
    {certDer privSeed recBs : List UInt8} {hasOut : Bool}
    (hInv : FeedPureInv certDer st0 st) (h01 : st.srvState = 0#32 ∨ st.srvState = 1#32)
    (hpriv : privSeed.length = 32) (hrand : st.serverRandom.length = 32)
    (hx : st.ecdhePublicX.length = 32) (hp : st.ecdhePublicP.length = 65)
    (hHbLe : st.hsBufEnabled = true → st.hsBuf.length ≤ st.hsBufCap)
    (hbodyLe : (recBs.drop 5).length ≤ 16384) :
    StepPropsOk certDer st0 hasOut (srvStepChPure st certDer privSeed recBs hasOut) := by
  unfold srvStepChPure
  by_cases hct : recBs.getD 0 0 ≠ 22
  · rw [ite_eq_left hct]; exact stepPropsOk_err 10#32 (by decide)
  rw [ite_eq_right hct]
  by_cases hemp : (recBs.drop 5).isEmpty = true
  · rw [ite_eq_left hemp]
    by_cases h32 : 32 < (st.emptyRecCount + 1#8).toNat
    · rw [ite_eq_left h32]; exact stepPropsOk_err 10#32 (by decide)
    · rw [ite_eq_right h32]; exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => hInv⟩
  · rw [ite_eq_right hemp]
    by_cases hhb : st.hsBufEnabled = true
    · rw [ite_eq_left hhb]; have hle := hHbLe hhb
      by_cases hov : (recBs.drop 5).length > st.hsBufCap - st.hsBuf.length
      · rw [ite_eq_left hov]; exact stepPropsOk_err 47#32 (by decide)
      rw [ite_eq_right hov]
      by_cases h4 : (st.hsBuf ++ recBs.drop 5).length < 4
      · rw [ite_eq_left h4]; exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => hInv⟩
      rw [ite_eq_right h4]
      by_cases ht1 : (st.hsBuf ++ recBs.drop 5).getD 0 0 ≠ 1
      · rw [ite_eq_left ht1]; exact stepPropsOk_err 10#32 (by decide)
      rw [ite_eq_right ht1]
      by_cases hcap : 4 + (beU24 (st.hsBuf ++ recBs.drop 5) 1).toNat > st.hsBufCap
      · rw [ite_eq_left hcap]; exact stepPropsOk_err 47#32 (by decide)
      rw [ite_eq_right hcap]
      by_cases hpart : 4 + (beU24 (st.hsBuf ++ recBs.drop 5) 1).toNat >
          (st.hsBuf ++ recBs.drop 5).length
      · rw [ite_eq_left hpart]; exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => hInv⟩
      rw [ite_eq_right hpart]
      exact srvDispatchChPure_props hInv h01 hpriv hrand hx hp
        (by dsimp only; rw [List.length_append]; omega)
    · rw [ite_eq_right hhb]
      by_cases h4 : (recBs.drop 5).length < 4
      · rw [ite_eq_left h4]; exact stepPropsOk_err 50#32 (by decide)
      rw [ite_eq_right h4]; exact srvDispatchChPure_props hInv h01 hpriv hrand hx hp (by omega)

private theorem srvAlertOutcomePure_peerFatal_neg {w : BitVec 8} {bs : List UInt8}
    {pr : BitVec 8} {pad : BitVec 32} (hAl : srvAlertOutcomePure w bs = .peerFatal pr pad) :
    (-pad).toInt < 0 := by
  have hbounds : 0 < pad.toNat ∧ pad.toNat < 256 := by
    unfold srvAlertOutcomePure at hAl
    match bs with
    | [a, b] =>
      dsimp only at hAl; split at hAl
      · split at hAl; · cases hAl
        split at hAl; · cases hAl
        split at hAl <;> cases hAl
      · split at hAl
        · injection hAl with _ hp; subst hp; split
          · rename_i hbn0; have hlt : b.toNat < 256 := b.toBitVec.isLt
            have hbpos : 0 < b.toNat := by
              by_cases hz : b.toNat = 0
              · exact absurd (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by simpa using hz)))
                  hbn0
              · omega
            rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
              Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
            exact ⟨hbpos, hlt⟩
          · decide
        · cases hAl
    | [] | [_] | _ :: _ :: _ :: _ => cases hAl
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg,
    Nat.mod_eq_of_lt (by omega : 2 ^ 32 - pad.toNat < 2 ^ 32)]
  split <;> omega

private theorem srvAlertOutcomePure_failEmit_neg {w : BitVec 8} {bs : List UInt8}
    {al : BitVec 32} (hAl : srvAlertOutcomePure w bs = .failEmit al) : (-al).toInt < 0 := by
  have hcases : al = 50#32 ∨ al = 47#32 := by
    unfold srvAlertOutcomePure at hAl
    match bs with
    | [a, b] =>
      dsimp only at hAl; split at hAl
      · split at hAl; · cases hAl
        split at hAl
        · injection hAl with h; exact Or.inl h.symm
        · split at hAl <;> cases hAl
      · split at hAl; · cases hAl
        injection hAl with h; exact Or.inr h.symm
    | [] | [_] | _ :: _ :: _ :: _ => injection hAl with h; exact Or.inl h.symm
  rcases hcases with rfl | rfl <;> decide

private theorem srvOpenRecordPure_err_pos
    {rdAead? : Option (Tls13Cipher × Tls13TrafficKeys × BitVec 64)}
    {inBs : List UInt8} {al : UInt8} (h : srvOpenRecordPure rdAead? inBs = .err al) :
    0 < al.toNat := by
  unfold srvOpenRecordPure at h
  match inBs with
  | _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only at h
    split at h; · cases h; decide
    split at h; · cases h; decide
    split at h; · cases h; decide
    cases rdAead? with
    | none => cases h; decide
    | some p =>
      rcases p with ⟨c, keys, seq⟩; dsimp only at h
      split at h; · cases h; decide
      split at h; · cases h; decide
      exact open_err_pos h
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => cases h; decide

private def FinStepNonNeg (certDer : List UInt8) (st0 : SrvPureState) (r : SrvStepRes) : Prop :=
  (r.rc = 1#32 ∧ r.st.hsState = 14#32 ∧ r.st.dead = false ∧ r.st.workCap = st0.workCap ∧
    r.st.wlim = st0.wlim ∧ r.st.hsBufEnabled = st0.hsBufEnabled ∧ r.st.hsBufCap = st0.hsBufCap ∧
    (r.st.hrrReceived = true → r.st.legacySidLen.toNat ≤ 32)) ∨
  (r.rc = 2#32 ∧ FeedPureInv certDer st0 r.st)

private theorem srvFinStepPure_props {certDer : List UInt8} {st0 st : SrvPureState}
    {inPtr : BitVec 64} {inBs : List UInt8} {hasOut : Bool}
    (hInv : FeedPureInv certDer st0 st) :
    let res := srvFinStepPure st inPtr inBs hasOut
    (hasOut = false → res.outBs = []) ∧ res.outBs.length ≤ 30 ∧
    (¬ res.rc.toInt < 0 → FinStepNonNeg certDer st0 res) := by
  have hfail : ∀ (al : BitVec 32) (stX : SrvPureState), (-al).toInt < 0 →
      let r : SrvStepRes := ⟨-al, srvFailEmitPure stX al hasOut,
        if hasOut then srvFailEmitBytesPure stX al false else []⟩
      (hasOut = false → r.outBs = []) ∧ r.outBs.length ≤ 30 ∧
      (¬ r.rc.toInt < 0 → FinStepNonNeg certDer st0 r) := fun al stX hneg =>
    ⟨fun h => by simp [h],
      by split; exact srvFailEmitBytesPure_len_le_30 _ _ _; exact Nat.zero_le _,
      fun h => absurd hneg h⟩
  have hchk : ∀ (stR : SrvPureState) (msgBs : List UInt8), FeedPureInv certDer st0 stR →
      let r : SrvStepRes :=
        if msgBs.length < 4 then ⟨-50#32, srvFailEmitPure stR 50#32 hasOut,
          if hasOut then srvFailEmitBytesPure stR 50#32 false else []⟩
        else if msgBs.getD 0 0 ≠ 20 then ⟨-10#32, srvFailEmitPure stR 10#32 hasOut,
          if hasOut then srvFailEmitBytesPure stR 10#32 false else []⟩
        else let flen := (beU24 msgBs 1).toNat
          if 4 + flen < msgBs.length then
            ⟨-10#32, srvFailEmitPure { stR with hsHasUnprocessed := true } 10#32 hasOut,
              if hasOut then srvFailEmitBytesPure { stR with hsHasUnprocessed := true } 10#32 false
              else []⟩
          else if 4 + flen ≠ msgBs.length ∨ flen ≠ stR.hashLen then
            ⟨-50#32, srvFailEmitPure stR 50#32 hasOut,
              if hasOut then srvFailEmitBytesPure stR 50#32 false else []⟩
          else srvFinVerifyPure stR msgBs hasOut
      (hasOut = false → r.outBs = []) ∧ r.outBs.length ≤ 30 ∧
      (¬ r.rc.toInt < 0 → FinStepNonNeg certDer st0 r) := by
    intro stR msgBs hIR
    by_cases h4 : msgBs.length < 4; · rw [ite_eq_left h4]; exact hfail 50#32 stR (by decide)
    rw [ite_eq_right h4]
    by_cases h20 : msgBs.getD 0 0 ≠ 20; · rw [ite_eq_left h20]; exact hfail 10#32 stR (by decide)
    rw [ite_eq_right h20]
    by_cases htr : 4 + (beU24 msgBs 1).toNat < msgBs.length
    · rw [ite_eq_left htr]; exact hfail 10#32 _ (by decide)
    rw [ite_eq_right htr]
    by_cases hne : 4 + (beU24 msgBs 1).toNat ≠ msgBs.length ∨ (beU24 msgBs 1).toNat ≠ stR.hashLen
    · rw [ite_eq_left hne]; exact hfail 50#32 stR (by decide)
    rw [ite_eq_right hne]; unfold srvFinVerifyPure
    cases cipherIdToCipher? stR.cipherId with
    | none => exact hfail 51#32 stR (by decide)
    | some c => cases stR.bt.getHash with
      | none => exact hfail 51#32 stR (by decide)
      | some th => cases stR.hsSecrets? with
        | none => exact hfail 51#32 stR (by decide)
        | some secs =>
          dsimp only
          by_cases hmac : msgBs.drop 4 ≠ tls13FinishedVerifyData c.hash
              (hkdfExpandLabel c.hash secs.clientHsSecret labelFinished [] c.hash.digestLen) th
          · rw [ite_eq_left hmac]; exact hfail 51#32 stR (by decide)
          · rw [ite_eq_right hmac]
            exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => Or.inl ⟨rfl, rfl, rfl, hIR.2.2.1,
              hIR.2.2.2.1, hIR.2.2.2.2.1, hIR.2.2.2.2.2.1, hIR.2.2.2.2.2.2.1⟩⟩
  unfold srvFinStepPure
  by_cases hd : st.dead ∨ st.hsState = 255#32
  · rw [ite_eq_left hd]
    exact ⟨fun _ => rfl, Nat.zero_le _,
      fun h => absurd (by decide : (-80#32 : BitVec 32).toInt < 0) h⟩
  rw [ite_eq_right hd]
  by_cases h14 : st.hsState = 14#32
  · rw [ite_eq_left h14]
    exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => Or.inl ⟨rfl, h14, hInv.1, hInv.2.2.1,
      hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1, hInv.2.2.2.2.2.2.1⟩⟩
  rw [ite_eq_right h14]
  by_cases hbad : inPtr = 0#64 ∨ !hasOut ∨ inBs.length < 5
  · rw [ite_eq_left hbad]; exact hfail 50#32 st (by decide)
  rw [ite_eq_right hbad]
  by_cases hccs : inBs.getD 0 0 = 20
  · rw [ite_eq_left hccs]
    by_cases hv : inBs.getD 1 0 ≠ 0x03; · rw [ite_eq_left hv]; exact hfail 70#32 st (by decide)
    rw [ite_eq_right hv]
    by_cases hok : inBs.length = 6 ∧ inBs.getD 3 0 = 0 ∧ inBs.getD 4 0 = 1 ∧
        inBs.getD 5 0 = 1 ∧ st.emptyRecCount.toNat < 32
    · rw [ite_eq_left hok]; exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => Or.inr ⟨rfl, hInv⟩⟩
    · rw [ite_eq_right hok]; exact hfail 10#32 st (by decide)
  rw [ite_eq_right hccs]
  cases ho : srvOpenRecordPure st.rdAead? inBs with
  | err al =>
    exact hfail (al.toBitVec.setWidth 32) st (alert_neg_slt_zero al (srvOpenRecordPure_err_pos ho))
  | ok ptBs ctype =>
    dsimp only
    by_cases h21 : ctype = 21
    · rw [ite_eq_left h21]
      cases hal : srvAlertOutcomePure st.warnAlertCount ptBs with
      | warningUserCanceled _ => exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => Or.inr ⟨rfl, hInv⟩⟩
      | warningOverflow _ => exact hfail 10#32 _ (by decide)
      | peerFatal _ _ =>
        exact ⟨fun _ => rfl, Nat.zero_le _,
          fun h => absurd (srvAlertOutcomePure_peerFatal_neg hal) h⟩
      | closeNotifyReject =>
        exact ⟨fun _ => rfl, Nat.zero_le _,
          fun h => absurd (by decide : (-10#32 : BitVec 32).toInt < 0) h⟩
      | failEmit al => exact hfail al _ (srvAlertOutcomePure_failEmit_neg hal)
    rw [ite_eq_right h21]
    by_cases h22 : ctype ≠ 22; · rw [ite_eq_left h22]; exact hfail 10#32 _ (by decide)
    rw [ite_eq_right h22]
    by_cases hhb : st.hsBufEnabled = true
    · rw [ite_eq_left hhb]
      by_cases hov : ptBs.length > st.hsBufCap - st.hsBuf.length
      · rw [ite_eq_left hov]; exact hfail 47#32 _ (by decide)
      rw [ite_eq_right hov]
      by_cases h4 : (st.hsBuf ++ ptBs).length < 4
      · rw [ite_eq_left h4]; exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => Or.inr ⟨rfl, hInv⟩⟩
      rw [ite_eq_right h4]
      by_cases ht20 : (st.hsBuf ++ ptBs).getD 0 0 ≠ 20
      · rw [ite_eq_left ht20]; exact hfail 10#32 _ (by decide)
      rw [ite_eq_right ht20]
      by_cases hcap : 4 + (beU24 (st.hsBuf ++ ptBs) 1).toNat > st.hsBufCap
      · rw [ite_eq_left hcap]; exact hfail 47#32 _ (by decide)
      rw [ite_eq_right hcap]
      by_cases hpart : 4 + (beU24 (st.hsBuf ++ ptBs) 1).toNat > (st.hsBuf ++ ptBs).length
      · rw [ite_eq_left hpart]; exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => Or.inr ⟨rfl, hInv⟩⟩
      rw [ite_eq_right hpart]; exact hchk _ _ hInv
    · rw [ite_eq_right hhb]; exact hchk _ _ hInv

private theorem srvStepPure_props {st0 st : SrvPureState}
    {certDer privSeed inBs : List UInt8} {hasOut : Bool}
    (hInv : FeedPureInv certDer st0 st) (hne5 : st.srvState ≠ 5#32)
    (hpriv : privSeed.length = 32) (hrand : st.serverRandom.length = 32)
    (hx : st.ecdhePublicX.length = 32) (hp : st.ecdhePublicP.length = 65)
    (hHbLe : st.hsBufEnabled = true → st.hsBuf.length ≤ st.hsBufCap) :
    StepPropsOk certDer st0 hasOut (srvStepPure st certDer privSeed 1#64 inBs hasOut) := by
  unfold srvStepPure
  have hnd : ¬ (st.dead = true ∨ st.srvState = 255#32) := by
    rintro (h | h); rw [hInv.1] at h; cases h; exact hInv.2.1 h
  rw [ite_eq_right hnd, ite_eq_right hne5]
  by_cases hbad : 1#64 = 0#64 ∨ inBs.length < 5 ∨
      5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≠ inBs.length
  · rw [ite_eq_left hbad]; exact stepPropsOk_fail 50#32 _ (by decide)
  rw [ite_eq_right hbad]
  have hrecEq : 5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 = inBs.length := by
    simp only [not_or, Classical.not_not] at hbad; exact hbad.2.2
  by_cases hap : decide (st.srvState = 0#32 ∨ st.srvState = 1#32) = true
  · rw [ite_eq_left hap]
    have h01 : st.srvState = 0#32 ∨ st.srvState = 1#32 := of_decide_eq_true hap
    by_cases hb1 : inBs.getD 1 0 ≠ 0x03
    · rw [ite_eq_left hb1]; exact stepPropsOk_fail 70#32 true (by decide)
    rw [ite_eq_right hb1]
    by_cases h16 : 16384 < (decodeU16BE ((inBs.drop 3).take 2)).getD 0
    · rw [ite_eq_left h16]; exact stepPropsOk_fail 22#32 true (by decide)
    rw [ite_eq_right h16]
    by_cases hb21 : inBs.getD 0 0 = 21
    · rw [ite_eq_left hb21]
      cases hal : srvAlertOutcomePure st.warnAlertCount (inBs.drop 5) with
      | warningUserCanceled _ => exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => hInv⟩
      | warningOverflow _ => exact stepPropsOk_fail 10#32 true (by decide)
      | peerFatal _ _ => exact stepPropsOk_err _ (srvAlertOutcomePure_peerFatal_neg hal)
      | closeNotifyReject => exact stepPropsOk_err 10#32 (by decide)
      | failEmit al => exact stepPropsOk_fail al true (srvAlertOutcomePure_failEmit_neg hal)
    rw [ite_eq_right hb21]
    by_cases hb20 : inBs.getD 0 0 = 20
    · rw [ite_eq_left hb20]
      by_cases hok : st.srvState = 1#32 ∧ (decodeU16BE ((inBs.drop 3).take 2)).getD 0 = 1 ∧
          inBs.getD 5 0 = 1 ∧ st.emptyRecCount.toNat < 32
      · rw [ite_eq_left hok]; exact ⟨fun _ => rfl, Nat.zero_le _, fun _ => hInv⟩
      · rw [ite_eq_right hok]; exact stepPropsOk_fail 10#32 true (by decide)
    rw [ite_eq_right hb20]
    have hch := srvStepChPure_props (recBs := inBs) (hasOut := hasOut) hInv h01 hpriv hrand hx hp
      hHbLe (by rw [List.length_drop]; omega)
    by_cases hneg : (srvStepChPure st certDer privSeed inBs hasOut).rc.toInt < 0
    · rw [ite_eq_left hneg]
      exact ⟨fun h => by simp [h], by split; simp [plainFatalAlertBytes]; exact Nat.zero_le _,
        fun h => absurd hneg h⟩
    · rw [ite_eq_right hneg]; exact hch
  · rw [ite_eq_right hap]
    by_cases h4 : st.srvState = 4#32
    · rw [ite_eq_left h4]
      have hf := srvFinStepPure_props (inPtr := 1#64) (inBs := inBs) (hasOut := hasOut) hInv
      dsimp only at hf ⊢
      refine ⟨hf.1, Nat.le_trans hf.2.1 (by decide), fun hneg => ?_⟩
      rcases hf.2.2 hneg with ⟨hrc1, h14, hd', hwc', hwl', hhb', hhc', hsid'⟩ | ⟨hrc2, hInv'⟩
      · have hst5 : (if (srvFinStepPure st 1#64 inBs hasOut).rc = 1#32 ∧
            (srvFinStepPure st 1#64 inBs hasOut).st.hsState = 14#32 then 5#32
          else if (srvFinStepPure st 1#64 inBs hasOut).rc.toInt < 0 then 255#32
          else (srvFinStepPure st 1#64 inBs hasOut).st.srvState) = 5#32 := by simp [hrc1, h14]
        exact ⟨hd', (by rw [hst5]; exact (by decide : (5#32 : BitVec 32) ≠ 255#32)),
          hwc', hwl', hhb', hhc', hsid', (fun h => by rw [hst5] at h; cases h),
          (fun h => by rw [hst5] at h; cases h), fun h => by rw [hst5] at h; cases h⟩
      · simpa [hrc2] using hInv'
    · rw [ite_eq_right h4]; exact stepPropsOk_err 80#32 (by decide)

private theorem srvCtxMatchesPure_set_read_buf_len {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState} (v : BitVec 64)
    (h : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    SrvCtxMatchesPure ro ctxPtr (ctx.set_hs (ctx.hs.set_read_buf_len v)) hsBufBs trBuf st := h

private theorem srvCtxMatchesPure_wrAead {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (h : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    SrvAeadState ro ctx.hs.write_aead (st.wrAead?.map fun (c, k, _) => (c, k)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hWr, _, _, _, _⟩ := h; exact hWr

private theorem srvCtxMatchesPure_wrAead_isNone {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (h : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    decide (ctx.hs.write_aead.ctx.aead = 0#64) = st.wrAead?.isNone := by
  have hWr := srvCtxMatchesPure_wrAead h
  cases hwr : st.wrAead? with
  | none => rw [hwr] at hWr; simp only [Option.map_none, SrvAeadState] at hWr; simp [hWr]
  | some p =>
    rcases p with ⟨c, k, s⟩; rw [hwr] at hWr; simp [hWr.1.2.2.2.1]

private theorem srvCtxMatchesPure_trBufWf {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (h : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    TrBufWf ctx.hs.transcript trBuf := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hT, hD, _⟩ := h
  cases hd : st.dead with | false => exact (hT hd).2.1 | true => exact (hD hd).1

private theorem srvCtxMatchesPure_hsBuf_len {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (h : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hb : ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64) :
    hsBufBs.length = ctx.hs.hs_buf_cap.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hEn, hP, _⟩ := h; exact (hP (hEn ▸ decide_eq_true hb)).1

private theorem srvCtxMatchesPure_hsBuf_le {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (h : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hen : st.hsBufEnabled = true) : st.hsBuf.length ≤ st.hsBufCap := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hP, _⟩ := h; exact (hP hen).2.2.2.1

private theorem srvCtxMatchesPure_arr_lens {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (h : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    st.serverRandom.length = 32 ∧ st.ecdhePublicX.length = 32 ∧ st.ecdhePublicP.length = 65 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsr, _, hpx, hpp, _⟩ := h
  exact ⟨hsr ▸ c0ArrToByteList_length _, hpx ▸ c0ArrToByteList_length _,
    hpp ▸ c0ArrToByteList_length _⟩

private theorem srvCtxMatchesPure_after_failEmit {ro : RoState}
    {ctxPtr outPtr outLenPtr : BitVec 64} {ctx : SSL_SERVER_CTX}
    {hsBufBs trBuf : List UInt8} {st : SrvPureState} {alert : BitVec 32}
    (hLenNN : outLenPtr ≠ 0#64)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    let trBuf' :=
      if ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64 then
        List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
          trBuf.drop ctx.hs.transcript.buffer_len.toNat
      else trBuf
    SrvCtxMatchesPure ro ctxPtr (srvCtxAfterFailEmit ctx alert outPtr outLenPtr) hsBufBs trBuf'
      (srvFailEmitPure st alert (decide (outPtr ≠ 0#64))) := by
  have hTrWf := srvCtxMatchesPure_trBufWf hM; have hWrNone := srvCtxMatchesPure_wrAead_isNone hM
  obtain ⟨_, hsc, _, _, _, hInHs, hIsSrv, hHrr, hFinV, hCcs, hCid, hGrp, hHl, hKl,
    hSidL, hSid, hRand, _, _, _, _, _, _, _, _, hEmp, hWarn, hCcsC, hPeerAl, _, hUnp,
    hHbEn, hHbP, hWc, hWl, _, _, _, _, _, _, _⟩ := hM
  have hTrWf' : TrBufWf (srvCtxAfterFailEmit ctx alert outPtr outLenPtr).hs.transcript
      (if ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64 then
        List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
          trBuf.drop ctx.hs.transcript.buffer_len.toNat
      else trBuf) := by
    have htrFields : (srvCtxAfterFailEmit ctx alert outPtr outLenPtr).hs.transcript.buffer =
          ctx.hs.transcript.buffer ∧
        (srvCtxAfterFailEmit ctx alert outPtr outLenPtr).hs.transcript.buffer_cap =
          ctx.hs.transcript.buffer_cap ∧
        (srvCtxAfterFailEmit ctx alert outPtr outLenPtr).hs.transcript.buffer_len = 0#64 := by
      unfold srvCtxAfterFailEmit hsAfterSrvFailEmit; split <;> exact ⟨rfl, rfl, rfl⟩
    rw [TrBufWf, htrFields.1, htrFields.2.1, htrFields.2.2]
    rcases hTrWf with h0 | ⟨hcap, hle, hmax⟩
    · exact Or.inl h0
    · right
      have hlen : (if ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64 then
          List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
            trBuf.drop ctx.hs.transcript.buffer_len.toNat
          else trBuf).length = trBuf.length := by
        split; · rw [List.length_append, List.length_replicate, List.length_drop]; omega
        · rfl
      rw [hlen]; exact ⟨hcap, Nat.zero_le _, hmax⟩
  have hCondIff : (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ ctx.hs.write_aead.ctx.aead ≠ 0#64 ∧
      ctx.hs.is_server = 0#8 ∧ ctx.hs.ccs_sent = 0#8 ∧ ctx.hs.in_handshake ≠ 0#8) ↔
      (decide (outPtr ≠ 0#64) = true ∧ st.wrAead?.isSome = true ∧ (!st.isServer) = true ∧
        (!st.ccsSent) = true ∧ st.inHandshake = true) := by
    have hWrSome : decide (ctx.hs.write_aead.ctx.aead ≠ 0#64) = st.wrAead?.isSome := by
      cases hwr : st.wrAead? <;> simp [hwr] at hWrNone ⊢ <;> exact hWrNone
    rw [← hWrSome, ← hIsSrv, ← hCcs, ← hInHs]; simp [hLenNN]
  have hZero : ∀ n, c0ArrToByteList (c0ArrZero n) = List.replicate n 0 := c0ArrToByteList_zero
  unfold SrvCtxMatchesPure SrvHsMatchesPure srvCtxAfterFailEmit hsAfterSrvFailEmit
    srvFailEmitPure srvFailPure
  by_cases hc : outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ ctx.hs.write_aead.ctx.aead ≠ 0#64 ∧
      ctx.hs.is_server = 0#8 ∧ ctx.hs.ccs_sent = 0#8 ∧ ctx.hs.in_handshake ≠ 0#8
  all_goals
    first | rw [ite_eq_left hc, ite_eq_left (hCondIff.mp hc)]
          | rw [ite_eq_right hc, ite_eq_right (mt hCondIff.mpr hc)]
    exact ⟨rfl, hsc, rfl, rfl, rfl, hInHs, hIsSrv, hHrr, hFinV,
      (by first | exact hCcs | exact (by decide : decide (1#8 ≠ 0#8) = true)),
      hCid, hGrp, hHl, hKl, hSidL, hSid, hRand,
      hZero 32, hZero 32, hZero 65, hZero 32, hZero 65, hZero 32, (fun _ h => by cases h),
      (fun _ h => by cases h), hEmp, hWarn, hCcsC, hPeerAl, rfl, hUnp, hHbEn, hHbP, hWc, hWl,
      rfl, (fun _ _ _ h => by cases h), rfl, (fun _ _ _ h => by cases h), (fun h => by cases h),
      (fun _ => ⟨by simpa [srvCtxAfterFailEmit, hsAfterSrvFailEmit, hc] using hTrWf',
        rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩), fun ⟨_, h⟩ => by cases h⟩

/-! ## 2. Domain, Buffer, Output-Slice, & Compaction Helpers -/

private theorem dom_eq_reg_reg_fb {p : BitVec 64} {n : Nat} :
    ∀ mp mq k, region p n mp → region p n mq → (k ∈ mp ↔ k ∈ mq) :=
  fun _ _ k ⟨_, ha, hp⟩ ⟨_, hb, hq⟩ => hp ▸ hq ▸ at_mem_same_len (ha.trans hb.symm) k

private theorem dom_eq_emp_emp_fb :
    ∀ (mp mq : Mem 64) (k : BitVec 64), emp mp → emp mq → (k ∈ mp ↔ k ∈ mq) :=
  fun _ _ _ hp hq => by rw [emp_iff.mp hp, emp_iff.mp hq]

private theorem dom_eq_srvWorkMem_fb {hs : SSL_HANDSHAKE} {a b : List UInt8}
    (hl : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 → a.length = b.length) :
    ∀ mp mq k, SrvWorkMem hs a mp → SrvWorkMem hs b mq → (k ∈ mp ↔ k ∈ mq) := by
  unfold SrvWorkMem HsBufMem
  refine dom_eq_sep ?_ ?_
  · by_cases hw : hs.work_buf = 0#64 <;> simp only [hw, ↓reduceIte]
    · exact dom_eq_emp_emp_fb
    · exact dom_eq_reg_reg_fb
  · by_cases hb : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64
    · rw [ite_eq_left hb, ite_eq_left hb]; exact dom_eq_bytes_bytes (hl hb)
    · rw [ite_eq_right hb, ite_eq_right hb]; exact dom_eq_emp_emp_fb

private theorem dom_eq_trBufMem_fb {tr : SSL_TRANSCRIPT} {a b : List UInt8}
    (hl : tr.buffer ≠ 0#64 → a.length = b.length) :
    ∀ mp mq k, TrBufMem tr a mp → TrBufMem tr b mq → (k ∈ mp ↔ k ∈ mq) := by
  unfold TrBufMem; by_cases hb : tr.buffer = 0#64 <;> simp only [hb, ↓reduceIte]
  · exact dom_eq_emp_emp_fb
  · exact dom_eq_bytes_bytes (hl hb)

private theorem ptr_add_bv_ne_zero {base off : BitVec 64} {len : Nat}
    (hNe : base ≠ 0#64) (hNoWrap : base.toNat + len < 2 ^ 64) (hOff : off.toNat < len) :
    base + off ≠ 0#64 := by simpa using ptr_add_ne_zero (off := off.toNat) hNe hNoWrap hOff

private def FeedBufPreserved (ctx ctx0 : SSL_SERVER_CTX) : Prop :=
  ctx.hs.read_buf = ctx0.hs.read_buf ∧ ctx.hs.read_buf_cap = ctx0.hs.read_buf_cap ∧
  ctx.hs.work_buf = ctx0.hs.work_buf ∧ ctx.hs.work_cap = ctx0.hs.work_cap ∧
  ctx.hs.hs_buf = ctx0.hs.hs_buf ∧ ctx.hs.hs_buf_cap = ctx0.hs.hs_buf_cap ∧
  ctx.hs.transcript.buffer = ctx0.hs.transcript.buffer ∧
  ctx.hs.transcript.buffer_cap = ctx0.hs.transcript.buffer_cap ∧
  ctx.hs.method = ctx0.hs.method ∧ ctx.cred = ctx0.cred

private theorem feedBufPreserved_trans {c2 c1 c0 : SSL_SERVER_CTX}
    (h12 : SrvCtxBufPreserved c2 c1) (h01 : FeedBufPreserved c1 c0) :
    FeedBufPreserved c2 c0 :=
  ⟨h12.1.1.trans h01.1, h12.1.2.1.trans h01.2.1, h12.1.2.2.2.1.trans h01.2.2.1,
   h12.1.2.2.2.2.1.trans h01.2.2.2.1, h12.1.2.2.2.2.2.1.trans h01.2.2.2.2.1,
   h12.1.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.1, h12.1.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.1,
   h12.1.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.1,
   h12.1.2.2.2.2.2.2.2.2.2.trans h01.2.2.2.2.2.2.2.2.1, h12.2.trans h01.2.2.2.2.2.2.2.2.2⟩

private theorem outAcc_split_for_dst {outPtr outCap totalOut : BitVec 64} {need : Nat}
    {outAcc : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hOutNoWrap : outPtr ≠ 0#64 → outPtr.toNat + outCap.toNat < 2 ^ 64) (hNeedPos : 0 < need)
    (hm : ((if outPtr = 0#64 then emp
            else Eq (outAcc.At outPtr) ⋆
              region (outPtr + totalOut) (outCap.toNat - totalOut.toNat)) ⋆ F) m) :
    let dst :=
      if outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat then outPtr + totalOut else 0#64
    ((if dst = 0#64 then emp else region dst (outCap.toNat - totalOut.toNat)) ⋆
      (if outPtr = 0#64 then emp
       else if outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat then Eq (outAcc.At outPtr)
       else Eq (outAcc.At outPtr) ⋆
         region (outPtr + totalOut) (outCap.toNat - totalOut.toNat)) ⋆ F) m := by
  dsimp only
  by_cases hcond : outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat
  · have hdstNN : outPtr + totalOut ≠ 0#64 :=
      ptr_add_bv_ne_zero hcond.1 (hOutNoWrap hcond.1) (by omega)
    rw [ite_eq_left hcond, ite_eq_right hdstNN, ite_eq_right hcond.1, ite_eq_left hcond]
    rw [ite_eq_right hcond.1] at hm; fperm hm
  · rw [ite_eq_right hcond, ite_eq_left rfl, emp_sep]
    by_cases ho : outPtr = 0#64
    · rw [ite_eq_left ho] at hm ⊢; exact hm
    · rw [ite_eq_right ho, ite_eq_right hcond]; rw [ite_eq_right ho] at hm; exact hm

private theorem outAcc_rejoin_slice_mem {outPtr outCap totalOut pStep : BitVec 64} {need : Nat}
    {outAcc addBs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hOutNoWrap : outPtr ≠ 0#64 → outPtr.toNat + outCap.toNat < 2 ^ 64) (hNeedPos : 0 < need)
    (hOutL : outAcc.length = totalOut.toNat) (hTotLe : totalOut.toNat ≤ outCap.toNat)
    (hAddLe : outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat →
      addBs.length ≤ outCap.toNat - totalOut.toNat)
    (hAddNil : ¬ (outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat) → addBs = [])
    (hm :
      let dst :=
        if outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat then outPtr + totalOut else 0#64
      (SrvOutSliceMem dst pStep (outCap.toNat - totalOut.toNat) addBs ⋆
        (if outPtr = 0#64 then emp
         else if outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat then Eq (outAcc.At outPtr)
         else Eq (outAcc.At outPtr) ⋆
           region (outPtr + totalOut) (outCap.toNat - totalOut.toNat)) ⋆ F) m) :
    let tot' := totalOut + BitVec.ofNat 64 addBs.length
    tot'.toNat = totalOut.toNat + addBs.length ∧ tot'.toNat ≤ outCap.toNat ∧
    ((if outPtr = 0#64 then emp
      else Eq ((outAcc ++ addBs).At outPtr) ⋆
        region (outPtr + tot') (outCap.toNat - tot'.toNat)) ⋆
      cell64 pStep (BitVec.ofNat 64 addBs.length) ⋆ F) m := by
  dsimp only [SrvOutSliceMem] at hm ⊢
  by_cases hcond : outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat
  · have hdstNN : outPtr + totalOut ≠ 0#64 :=
      ptr_add_bv_ne_zero hcond.1 (hOutNoWrap hcond.1) (by omega)
    have hle := hAddLe hcond
    have hAddNat : (totalOut + BitVec.ofNat 64 addBs.length).toNat =
        totalOut.toNat + addBs.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := outCap.isLt; omega),
        Nat.mod_eq_of_lt (by have := outCap.isLt; omega)]
    rw [ite_eq_left hcond, ite_eq_right hdstNN, ite_eq_right hcond.1, ite_eq_left hcond] at hm
    rw [ite_eq_right hcond.1]; refine ⟨hAddNat, by omega, ?_⟩
    have hJoin : Eq ((outAcc ++ addBs).At outPtr) =
        (Eq (outAcc.At outPtr) ⋆ Eq (addBs.At (outPtr + totalOut))) := by
      rw [Mem.At_append_sep outAcc addBs outPtr (by have := hOutNoWrap hcond.1; omega),
        hOutL, show BitVec.ofNat 64 totalOut.toNat = totalOut by simp]
    have hSub : outCap.toNat - (totalOut + BitVec.ofNat 64 addBs.length).toNat =
        outCap.toNat - totalOut.toNat - addBs.length := by omega
    rw [hJoin, hSub, ← BitVec.add_assoc]; fperm hm
  · have hnil := hAddNil hcond
    rw [ite_eq_right hcond, ite_eq_left rfl, hnil] at hm
    simp only [hnil, List.length_nil, List.append_nil, BitVec.add_zero, Nat.add_zero]
    refine ⟨trivial, hTotLe, ?_⟩
    by_cases ho : outPtr = 0#64
    · rw [ite_eq_left ho] at hm ⊢; fperm hm
    · rw [ite_eq_right ho, ite_eq_right hcond] at hm; rw [ite_eq_right ho]; fperm hm

private theorem compact_list_step {rb0 rb : List UInt8} {rlen rem i : Nat}
    (hCap : rb.length = rb0.length) (hFit : rlen + rem ≤ rb0.length) (hi : i < rem)
    (htk : rb.take i = (rb0.drop rlen).take i) (hdr : rb.drop i = rb0.drop i) (hrpos : 0 < rlen) :
    let rb' := rb.set i (rb.getD (rlen + i) 0)
    rb'.length = rb0.length ∧ rb'.take (i + 1) = (rb0.drop rlen).take (i + 1) ∧
    rb'.drop (i + 1) = rb0.drop (i + 1) := by
  intro rb'; have hiL : i < rb.length := by omega
  have hriL : rlen + i < rb.length := by omega
  have hriL0 : rlen + i < rb0.length := by omega
  have hvEq : rb.getD (rlen + i) 0 = rb0[rlen + i]'hriL0 := by
    have hget : (rb.drop i)[rlen]'(by rw [List.length_drop]; omega) =
        (rb0.drop i)[rlen]'(by rw [List.length_drop]; omega) := by simp [hdr]
    simp only [List.getElem_drop] at hget
    have heq : rb[rlen + i]'hriL = rb0[rlen + i]'hriL0 := by simpa [Nat.add_comm] using hget
    simp [List.getElem?_eq_getElem hriL, heq]
  refine ⟨by simp [rb', hCap], ?_, ?_⟩
  · apply List.ext_getElem
    · simp [rb', List.length_take, List.length_drop, hCap]; omega
    · intro j hj1 hj2; simp only [List.getElem_take, List.getElem_drop]
      by_cases hji : j = i
      · subst hji; dsimp only [rb']; rw [List.getElem_set_self, hvEq]
      · have hjlt : j < i := by simp [rb', List.length_take] at hj1; omega
        have heq : (rb.take i)[j]'(by rw [List.length_take]; omega) =
            ((rb0.drop rlen).take i)[j]'(by rw [List.length_take, List.length_drop]; omega) := by
          simp [htk]
        simp only [List.getElem_take, List.getElem_drop] at heq
        simp [rb', List.getElem_set_ne (Ne.symm hji), heq]
  · apply List.ext_getElem
    · simp [rb', List.length_drop, hCap]
    · intro j hj1 hj2; simp only [List.getElem_drop]
      have hget : (rb.drop i)[1 + j]'(by
            rw [List.length_drop]; simp [rb', List.length_drop] at hj1; omega) =
          (rb0.drop i)[1 + j]'(by
            rw [List.length_drop]; simp [List.length_drop] at hj2; omega) := by simp [hdr]
      simp only [List.getElem_drop, ← Nat.add_assoc] at hget
      simpa [rb', List.getElem_set_ne (by omega : i ≠ i + 1 + j)] using hget

private theorem compact_list_done {rb0 rb rem0 : List UInt8} {rlen rem : Nat}
    (htk0 : rb0.take (rlen + rem) = rem0) (htk : rb.take rem = (rb0.drop rlen).take rem) :
    rb.take rem = rem0.drop rlen := by
  rw [htk, ← htk0, List.drop_take, show rlen + rem - rlen = rem by omega]

private theorem int_toBytes_ofBytes_u8 (b : UInt8) :
    Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes [b])).toInt = [b] := by
  cases b with | ofBitVec v => revert v; decide

private theorem list_take_cons_drop_eq_set {α : Type _} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) : xs.take i ++ [v] ++ xs.drop (i + 1) = xs.set i v := by
  apply List.ext_getElem; · simp; omega
  intro j hj1 hj2; simp only [List.getElem_append, List.length_take] at hj1 ⊢
  by_cases h1 : j < i
  · simp [show j < min i xs.length by omega, show j < min i xs.length + 1 by omega,
      List.getElem_take, List.getElem_set_ne (by omega : i ≠ j)]
  · by_cases h2 : j = i
    · subst h2; simp [show min j xs.length = j by omega]
    · simp [show ¬ j < min i xs.length + 1 by omega, List.getElem_drop,
        List.getElem_set_ne (by omega : i ≠ j),
        show i + 1 + (j - (min i xs.length + 1)) = j by omega]

private theorem feed_compact_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {ctxPtr rbPtr rlenBv remLenBv : BitVec 64} {ctx' : SSL_SERVER_CTX}
    {rbBs_l rem : List UInt8} {rlen remLen : Nat} {m_rest mS : Mem 64}
    {Jcomp : Cont []} {Q : Post [i32]} {X : XPost}
    (hRbEq : ctx'.hs.read_buf = rbPtr) (hRbCap : rbBs_l.length = ctx'.hs.read_buf_cap.toNat)
    (hCapMax : ctx'.hs.read_buf_cap.toNat + 32 < 2 ^ 64)
    (hTkL : rbBs_l.take rem.length = rem) (hRpos : 0 < rlen) (hRle : rlen ≤ rem.length)
    (hRemLen : remLen = rem.length - rlen) (hRemLeCap : rem.length ≤ ctx'.hs.read_buf_cap.toNat)
    (hRlenNat : rlenBv.toNat = rlen) (hSubRem : remLenBv = BitVec.ofNat 64 remLen)
    (hDS : mS.inter ro.mem = ∅)
    (hmS : (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs_l.At rbPtr) ⋆ Eq m_rest) mS)
    (hJcomp : ∀ mC, (∃ rbBs' : List UInt8, rbBs'.length = ctx'.hs.read_buf_cap.toNat ∧
      rbBs'.take remLen = rem.drop rlen ∧ mC.inter ro.mem = ∅ ∧ (∀ k, k ∈ mS → k ∈ mC) ∧
      (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs'.At rbPtr) ⋆ Eq m_rest) mC) → Jcomp () mC) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]]) (fun Js_2 => .cons (fun p =>
        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                args := (Arg.var p.fst, Arg.var remLenBv, ()) } fun p_3 =>
        .jnz (Arg.var p_3.fst)
          (.let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var ctxPtr, Arg.imm 2720, ()) } fun p_4 =>
           .load i64 (Arg.var p_4.fst) fun ld =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var ld, Arg.var p.fst, ()) } fun p_5 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var ctxPtr, Arg.imm 2720, ()) } fun p_6 =>
           .load i64 (Arg.var p_6.fst) fun ld =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var rlenBv, Arg.var p.fst, ()) } fun p_7 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var ld, Arg.var p_7.fst, ()) } fun p_8 =>
           .load i8 (Arg.var p_8.fst) fun ld =>
           .store (Arg.var ld) (Arg.var p_5.fst)
             (.let_ { sig := [i64, i64], code := .add i64,
                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
              .jump Js_2.fst (Arg.var p.fst, ())))
          (.jump Jcomp ())) .nil)
        (fun Js => .jump Js.fst (Arg.imm 0, ()))) mS := by
  let CompInv (k : Nat) (p : Tup Val [i64]) (m_i : Mem 64) : Prop :=
    ∃ rbCur : List UInt8, p.fst.toNat ≤ remLen ∧ k = remLen - p.fst.toNat ∧
      rbCur.length = ctx'.hs.read_buf_cap.toNat ∧
      rbCur.take p.fst.toNat = (rbBs_l.drop rlen).take p.fst.toNat ∧
      rbCur.drop p.fst.toNat = rbBs_l.drop p.fst.toNat ∧ m_i.inter ro.mem = ∅ ∧
      (∀ addr, addr ∈ mS → addr ∈ m_i) ∧
      (Eq (ctx'.At ctxPtr) ⋆ Eq (rbCur.At rbPtr) ⋆ Eq m_rest) m_i
  refine wpRoInd_loop_group _ _ CompInv ?_ ?_
  · intro Js_2 k ⟨iBv, ⟨⟩⟩ m_i hRec2 ⟨rbCur, hiLe, hkEq, hCurCap, hCurTk, hCurDr, hDi, hdomSi, hmi⟩
    by_cases hilt : iBv.toNat < remLen
    · have hiltBv : iBv.toNat < remLenBv.toNat := by
        rw [hSubRem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remLen < 2 ^ 64)]; exact hilt
      sym => fsteps_nogrp; ftactic =>
        rename_i ld_i m_i' pk hpkEq hpkLen hm_i' hDi'
        have hAddRiNat : (rlenBv + iBv).toNat = rlen + iBv.toNat := by
          rw [BitVec.toNat_add, hRlenNat,
            Nat.mod_eq_of_lt (by omega : rlen + iBv.toNat < 2 ^ 64)]
        have hRiLt : rlen + iBv.toNat < rbCur.length := by omega
        have hSrcTake : List.take 1 (List.drop (rlenBv + iBv).toNat rbCur) =
            [rbCur[rlen + iBv.toNat]'hRiLt] := by
          rw [hAddRiNat, List.drop_eq_getElem_cons hRiLt, List.take_succ_cons, List.take_zero]
        have hBytes1 : Int.toBytes 1 ld_i.toInt = [rbCur.getD (rlen + iBv.toNat) 0] := by
          dsimp only [ld_i]; rw [hSrcTake, int_toBytes_ofBytes_u8]
          simp [List.getD, List.getElem?_eq_getElem hRiLt]
        have hPkSet : pk = rbCur.set iBv.toNat (rbCur.getD (rlen + iBv.toNat) 0) := by
          rw [hpkEq, hBytes1]; exact list_take_cons_drop_eq_set rbCur iBv.toNat _ (by omega)
        have hdomii' : ∀ addr, addr ∈ m_i → addr ∈ m_i' :=
          (sep_dom_eq_ro hDi
            (by fperm hmi : ((Eq (ctx'.At ctxPtr) ⋆ Eq (rbCur.At rbPtr)) ⋆ Eq m_rest) m_i)
            (by fperm hm_i' : ((Eq (ctx'.At ctxPtr) ⋆ Eq (pk.At rbPtr)) ⋆ Eq m_rest) m_i')
            (dom_eq_sep (dom_eq_bytes_bytes rfl) (dom_eq_bytes_bytes hpkLen.symm))).2
        have hi1Nat : (iBv + 1#64).toNat = iBv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨hCL', hCTk', hCDr'⟩ :=
          compact_list_step (by omega) (by omega) hilt hCurTk hCurDr hRpos
        exact hRec2 (remLen - (iBv.toNat + 1)) (iBv + 1#64, ()) m_i'
          (by dsimp only at hkEq; omega)
          ⟨pk, by rw [hi1Nat]; omega, by rw [hi1Nat], by rw [hpkLen, hCurCap],
            by rw [hPkSet, hi1Nat]; exact hCTk', by rw [hPkSet, hi1Nat]; exact hCDr',
            hDi', fun addr ha => hdomii' addr (hdomSi addr ha), by fperm hm_i'⟩
    · have hieq : iBv.toNat = remLen := by dsimp only at hiLe; omega
      have hgeBv : remLenBv.toNat ≤ iBv.toNat := by
        rw [hSubRem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remLen < 2 ^ 64)]; omega
      sym => fsteps_nogrp; tactic =>
        refine ⟨rbCur, hCurCap, ?_, hDi, hdomSi, hmi⟩
        rw [hieq] at hCurTk
        exact compact_list_done
          (by rw [show rlen + remLen = rem.length by omega]; exact hTkL) hCurTk
  · intro Js_2 hJs2; rw [wpRoInd]
    exact hJs2 remLen (0#64, ()) mS ⟨rbBs_l, Nat.zero_le _, by simp, hRbCap, by simp, by simp,
      hDS, fun _ h => h, hmS⟩

/-! ## 3. Early-Exit & Overflow Branch Lemmas -/

private theorem feed_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {ctxPtr dataPtr dataLen outPtr outLenPtr outCap : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hNull : ctxPtr = 0#64 ∨ outLenPtr = 0#64)
    (hSpec : if outLenPtr = 0#64 then Q (-80#32, ()) m
      else ∃ (ol0 : BitVec 64) (R : Mem 64 → Prop),
        (cell64 outLenPtr ol0 ⋆ R) m ∧ ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_feed_bytes_body
      (ctxPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_feed_bytes_body]
  by_cases hl : outLenPtr = 0#64
  · subst hl; rw [ite_eq_left rfl] at hSpec
    by_cases hc : ctxPtr = 0#64
    · subst hc; sym => fsteps_nogrp
    · sym => fsteps_nogrp
  · rw [ite_eq_right hl] at hSpec; rcases hSpec with ⟨ol0, R, hm, hQ⟩
    have hc : ctxPtr = 0#64 := hNull.resolve_right hl; subst hc
    sym => fsteps_nogrp; tactic => framecalc

private theorem feed_dead_rb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {ctxPtr dataPtr dataLen outPtr outLenPtr outCap ol0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {R0 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hCtxNN : ctxPtr ≠ 0#64) (hLenNN : outLenPtr ≠ 0#64)
    (hm0 : (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr ol0 ⋆ R0) m)
    (hBad : ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32 ∨ ctx.hs.read_buf = 0#64 ∨
      ctx.hs.read_buf_cap.toNat < 5)
    (hQ : ∀ m', (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' → Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_feed_bytes_body
      (ctxPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_feed_bytes_body]
  by_cases hd : ctx.hs.dead ≠ 0#8
  · sym => fsteps_nogrp; tactic => framecalc
  · have hd0 : ctx.hs.dead = 0#8 := Classical.not_not.mp hd
    by_cases hs255 : ctx.srv_state = 255#32
    · sym => fsteps_nogrp; tactic => framecalc
    · by_cases hrb0 : ctx.hs.read_buf = 0#64
      · sym => fsteps_nogrp; tactic => framecalc
      · have hcap5 : ctx.hs.read_buf_cap.toNat < 5 :=
          hBad.resolve_left hd |>.resolve_left hs255 |>.resolve_left hrb0
        sym => fsteps_nogrp; tactic => framecalc

private theorem feed_fail_emit_spec {ro : RoState}
    {ctxPtr outPtr outLenPtr : BitVec 64} {outCap : Nat} {ap : BitVec 8}
    {ctx : SSL_SERVER_CTX} {st : SrvPureState} {hsBufBs trBuf : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hCtxV : CtxPtrValid ctxPtr) (hVt : HsAeadVtablesRo ro m ctx.hs)
    (hNullRes : tlsBothNullReserved ro m)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hD : m.inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R) m)
    (hQ : let ctxF := srvCtxAfterFailEmit ctx 22#32 outPtr outLenPtr
      let outBs :=
        if outPtr ≠ 0#64 then srvFailEmitBytesPure st 22#32 (decide (ap ≠ 0#8)) else []
      let stF := srvFailEmitPure st 22#32 (decide (outPtr ≠ 0#64))
      ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ →
        SrvCtxMatchesPure ro ctxPtr ctxF hsBufBs trBuf' stF →
        (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap outBs ⋆ R) m' → Q (-22#32, ()) m') :
    fsmFailEmitSpec ro (ctxPtr, 22#32, outPtr, outLenPtr, ap, ()) m Q X := by
  refine ⟨ctx, trBuf, outCap, 0#64, st.wrAead?.map fun (c, k, _) => (c, k), R,
    hCtxV, hVt, srvCtxMatchesPure_trBufWf hMatch, srvCtxMatchesPure_wrAead hMatch,
    fun ⟨ho, _⟩ => ⟨(hOutCap ho).1, by have := (hOutCap ho).2; omega⟩,
    fun ⟨ho, _, _⟩ => ⟨hNullRes, fun _ =>
      ptr_add_ne_zero ho (hOutCap ho).2 (by have := (hOutCap ho).1; omega)⟩,
    by rw [ite_eq_right hLenNN]; exact hm, hD, fun m' hD' hm' => ?_⟩
  have hSl := srvOutSliceMem_of_failEmitOutMem hLenNN hMatch.2.2 (by fperm hm')
  exact hQ _ m' hD' (srvCtxMatchesPure_after_failEmit hLenNN hMatch) (by fperm hSl)

private theorem feed_overflow_pre_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "fsm_fail_emit" (fsmFailEmitSpec ro))
    {ctxPtr dataPtr dataLen outPtr outLenPtr outCap ol0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {st : SrvPureState} {rbBs hsBufBs trBuf : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hCtxNN : ctxPtr ≠ 0#64) (hLenNN : outLenPtr ≠ 0#64)
    (hd0 : ctx.hs.dead = 0#8) (hNe255 : ctx.srv_state ≠ 255#32)
    (hRbNN : ctx.hs.read_buf ≠ 0#64) (hRbCap5 : 5 ≤ ctx.hs.read_buf_cap.toNat)
    (hRbLe : ctx.hs.read_buf_len.toNat ≤ ctx.hs.read_buf_cap.toNat)
    (hOv : ctx.hs.read_buf_cap.toNat - ctx.hs.read_buf_len.toNat < dataLen.toNat)
    (hCtxV : CtxPtrValid ctxPtr) (hVtab : HsAeadVtablesRo ro m ctx.hs)
    (hNullRes : tlsBothNullReserved ro m)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap.toNat ∧ outPtr.toNat + outCap.toNat < 2 ^ 64)
    (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ Eq (rbBs.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆
      cell64 outLenPtr ol0 ⋆ R) m)
    (hSpec :
      let outBs := if outPtr ≠ 0#64 then srvFailEmitBytesPure st 22#32 st.wrAead?.isNone else []
      let stF := srvFailEmitPure st 22#32 (decide (outPtr ≠ 0#64))
      ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ →
        SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
        SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' stF →
        (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
          TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap.toNat outBs ⋆ R) m' → Q (-22#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_feed_bytes_body
      (ctxPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_feed_bytes_body]
  obtain ⟨m_ol, hm_ol, hol_rem⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (cell64 outLenPtr ol0 ⋆
      (Eq (ctx.At ctxPtr) ⋆ Eq (rbBs.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆ R)) m)
  let m1 := storeMem m i64 outLenPtr 0#64
  have hm1_ol : (cell64 outLenPtr 0#64 ⋆ Eq m_ol) m1 := (store_cell64 0#64 hm_ol).2
  obtain ⟨hD1, hdom1⟩ := sep_replace_cell64_ro_disj hDisj hm_ol hm1_ol
  have hNR1 : tlsBothNullReserved ro m1 := tlsBothNullReserved_of_dom_eq hNullRes hdom1
  have hm1' : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆ cell64 outLenPtr 0#64 ⋆
      (Eq (rbBs.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ R)) m1 := by
    have := sep_eq_rem_elim_ff hol_rem hm1_ol; fperm this
  have hVt1 : HsAeadVtablesRo ro m1 ctx.hs :=
    ⟨fun h => ⟨hD1, (hVtab.1 h).2⟩, fun h => ⟨hD1, (hVtab.2 h).2⟩⟩
  have hSubGt : (ctx.hs.read_buf_cap - ctx.hs.read_buf_len).toNat < dataLen.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hRbLe)]; exact hOv
  have hWrNone := srvCtxMatchesPure_wrAead_isNone hMatch
  have hPresF : SrvCtxBufPreserved (srvCtxAfterFailEmit ctx 22#32 outPtr outLenPtr) ctx ∧
      (srvCtxAfterFailEmit ctx 22#32 outPtr outLenPtr).hs.hs_buf_len = ctx.hs.hs_buf_len := by
    unfold srvCtxAfterFailEmit hsAfterSrvFailEmit; split <;>
      exact ⟨srvCtxBufPreserved_refl ctx, rfl⟩
  have hCall : ∀ (ap : BitVec 8), decide (ap ≠ 0#8) = st.wrAead?.isNone →
      wpRoInd ro Γ Ψ Q X
        (.call "fsm_fail_emit" (as := [i64, i32, i64, i64, i8]) (bs := [i32])
          (Arg.var ctxPtr, Arg.imm 22#32, Arg.var outPtr, Arg.var outLenPtr, Arg.var ap, ())
          fun p => .ret (Arg.var p.fst, ())) m1 := fun ap hap => by
    rw [wpRoInd]; dsimp only [vals, Arg.val]
    refine ⟨_, _, hFailEmit _ _ _ _ (feed_fail_emit_spec hCtxV hVt1 hNR1 hMatch hLenNN hOutCap
      hD1 hm1' fun trBuf' m' hD' hM' hm' => ?_), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
    exact hSpec _ trBuf' m' hD' hPresF.1 hPresF.2 hM' (by rw [hap] at hm'; fperm hm')
  by_cases ha0 : ctx.hs.write_aead.ctx.aead = 0#64
  · sym => fsteps_nogrp; ftactic => exact hCall 1#8 (by rw [← hWrNone]; simp [ha0])
  · sym => fsteps_nogrp; ftactic => exact hCall 0#8 (by rw [← hWrNone]; simp [ha0])

private theorem feed_memcpy_append_spec {ro : RoState}
    {rbPtr rbLen dataPtr dataLen : BitVec 64} {rbBs dataBs : List UInt8}
    {R F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hLen : dataBs.length = dataLen.toNat) (hCap : rbLen.toNat + dataLen.toNat ≤ rbBs.length)
    (hCapMax : rbBs.length + 32 < 2 ^ 64)
    (hD : m.inter ro.mem = ∅) (hm : (Eq (rbBs.At rbPtr) ⋆ F ⋆ R) m)
    (hBr : BytesReadableDisj ro R m dataPtr dataBs)
    (hQ : let rbBs' := rbBs.take rbLen.toNat ++ dataBs ++ rbBs.drop (rbLen.toNat + dataLen.toNat)
      ∀ m', m'.inter ro.mem = ∅ → (∀ k, k ∈ m → k ∈ m') →
        (Eq (rbBs'.At rbPtr) ⋆ F ⋆ R) m' → Q () m') :
    bsslMemcpyU8Spec ro (rbPtr + rbLen, dataPtr, dataLen, ()) m Q X := by
  let len0 := rbLen.toNat; let pre := rbBs.take len0
  let mid := (rbBs.drop len0).take dataLen.toNat; let suf := rbBs.drop (len0 + dataLen.toNat)
  have hpreL : pre.length = len0 := List.length_take_of_le (by omega)
  have hmidL : mid.length = dataLen.toNat := by
    simp only [mid, List.length_take, List.length_drop]; omega
  have hsufL : suf.length = rbBs.length - (len0 + dataLen.toNat) := by
    simp only [suf, List.length_drop]
  have hJoin3 : ∀ (xs : List UInt8), xs.length = dataLen.toNat →
      Eq ((pre ++ xs ++ suf).At rbPtr) =
        (Eq (pre.At rbPtr) ⋆ Eq (xs.At (rbPtr + rbLen)) ⋆
          Eq (suf.At (rbPtr + rbLen + BitVec.ofNat 64 dataLen.toNat))) := fun xs hxl => by
    rw [List.append_assoc,
      Mem.At_append_sep pre (xs ++ suf) rbPtr (by simp [hpreL, hxl, hsufL]; omega),
      Mem.At_append_sep xs suf (rbPtr + BitVec.ofNat 64 pre.length) (by simp [hxl, hsufL]; omega),
      hpreL, hxl, show BitVec.ofNat 64 len0 = rbLen by simp [len0]]
    funext m0; apply propext; constructor <;> intro h <;> fperm h
  have hRbEq : rbBs = pre ++ mid ++ suf := by
    rw [List.append_assoc, show mid ++ suf = rbBs.drop len0 from by
      simpa [mid, suf, List.drop_drop, Nat.add_comm] using
        List.take_append_drop dataLen.toNat (rbBs.drop len0)]
    exact (List.take_append_drop len0 rbBs).symm
  rw [hRbEq, hJoin3 mid hmidL] at hm
  let W : Mem 64 → Prop :=
    Eq (pre.At rbPtr) ⋆ Eq (suf.At (rbPtr + rbLen + BitVec.ofNat 64 dataLen.toNat)) ⋆ F ⋆ R
  obtain ⟨m_rem, hmR, hFrem⟩ :=
    sep_eq_rem_intro_ff (by fperm hm : (Eq (mid.At (rbPtr + rbLen)) ⋆ W) m)
  refine Or.inr (Or.inr ⟨dataBs, Eq m_rem, hLen, by framecalc using hmR, ?_, fun m' hm' => ?_⟩)
  · rcases hBr with hR | ⟨_, R_ro, hro⟩
    · refine Or.inl fun mr hmr => ?_; subst hmr
      obtain ⟨mL, mR, hu, hd, hL, hR'⟩ := sep_iff.mp (by dsimp only [W] at hFrem; fperm hFrem :
        ((Eq (pre.At rbPtr) ⋆ Eq (suf.At (rbPtr + rbLen + BitVec.ofNat 64 dataLen.toNat)) ⋆ F) ⋆ R)
          m_rem)
      obtain ⟨R', hInR⟩ := hR mR hR'
      exact ⟨_, by fperm (sep_iff.mpr ⟨mL, mR, hu, hd, hL, hInR⟩)⟩
    · exact Or.inr ⟨hD, R_ro, hro⟩
  · obtain ⟨hD', hdom'⟩ := sep_dom_eq_ro hD hmR hm' (dom_eq_bytes_bytes (hmidL.trans hLen.symm))
    have hm'1 := sep_eq_rem_elim_ff hFrem hm'
    refine hQ m' hD' hdom' ?_; rw [hJoin3 dataBs hLen]; dsimp only [W] at hm'1; fperm hm'1

/-! ## 4. Loop Invariant, Step Wrapper, & Main WP Proof -/

private def FeedMainEnv (ro : RoState) (ctxPtr dataPtr dataLen outPtr outCap : BitVec 64)
    (ctx0 : SSL_SERVER_CTX) (st0 : SrvPureState) (dataBs certDer : List UInt8)
    (R : Mem 64 → Prop) : Prop :=
  CtxPtrValid ctxPtr ∧ SrvProtocolMethodRo ro ctx0.hs.method ∧ EvpMdRo ro ∧ EvpAeadRo ro ∧
  HrrRandomSrvRo ro ∧ ctx0.hs.read_buf ≠ 0#64 ∧
  ctx0.hs.read_buf.toNat + ctx0.hs.read_buf_cap.toNat + 6 < 2 ^ 64 ∧
  ctx0.hs.read_buf_cap.toNat + 32 < 2 ^ 64 ∧ (dataPtr ≠ 0#64 → dataBs.length = dataLen.toNat) ∧
  certDer.length = ctx0.cred.cert_der_len.toNat ∧ certDer.length + 16640 < 2 ^ 64 ∧
  (2048 ≤ st0.workCap →
    ctx0.hs.work_buf ≠ 0#64 ∧ 274 ≤ st0.wlim ∧ ctx0.hs.work_buf.toNat + 274 < 2 ^ 64) ∧
  (ctx0.hs.work_buf ≠ 0#64 → 16384 ≤ st0.wlim) ∧
  (st0.hsBufEnabled = true → st0.hsBufCap + 32 < 2 ^ 64) ∧
  (outPtr ≠ 0#64 → 30 ≤ outCap.toNat ∧ outPtr.toNat + outCap.toNat < 2 ^ 64 ∧
    outCap.toNat + 16384 < 2 ^ 64) ∧
  ∀ m, m.inter ro.mem = ∅ → BytesReadableDisj ro R m ctx0.cred.cert_der certDer

private def FeedMainPost (ro : RoState) (ctxPtr outPtr outLenPtr outCap : BitVec 64)
    (ctx0 : SSL_SERVER_CTX) (res0 : SrvFeedRes) (R : Mem 64 → Prop) (Q : Post [i32]) : Prop :=
  ∀ (ctx' : SSL_SERVER_CTX) (rbBs' hsBufBs' trBuf' : List UInt8) m',
    rbBs'.length = ctx0.hs.read_buf_cap.toNat → ctx'.hs.read_buf = ctx0.hs.read_buf →
    ctx'.hs.read_buf_cap = ctx0.hs.read_buf_cap →
    ctx'.hs.read_buf_len = BitVec.ofNat 64 res0.rem.length →
    rbBs'.take res0.rem.length = res0.rem → m'.inter ro.mem = ∅ →
    HsAeadVtablesRo ro m' ctx'.hs → SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs' trBuf' res0.st →
    (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs'.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs' ⋆
      TrBufMem ctx0.hs.transcript trBuf' ⋆
      SrvOutSliceMem outPtr outLenPtr outCap.toNat res0.outBs ⋆ R) m' → Q (res0.rc, ()) m'

private abbrev FeedOutAcc (outPtr outCap totalOut : BitVec 64) (outAcc : List UInt8) :
    Mem 64 → Prop :=
  if outPtr = 0#64 then emp
  else Eq (outAcc.At outPtr) ⋆ region (outPtr + totalOut) (outCap.toNat - totalOut.toNat)

private def FeedLoopInv (ro : RoState) (ctxPtr outPtr outLenPtr outCap pStep : BitVec 64)
    (ctx0 : SSL_SERVER_CTX) (st0 : SrvPureState) (certDer : List UInt8)
    (res0 : SrvFeedRes) (R : Mem 64 → Prop) (n : Nat) (totalOut : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (ctx : SSL_SERVER_CTX) (st : SrvPureState) (rbBs hsBufBs trBuf stream outAcc : List UInt8),
    n = stream.length ∧ stream.length ≤ ctx0.hs.read_buf_cap.toNat ∧
    ctx.hs.read_buf_len = BitVec.ofNat 64 stream.length ∧
    rbBs.length = ctx0.hs.read_buf_cap.toNat ∧ rbBs.take stream.length = stream ∧
    FeedBufPreserved ctx ctx0 ∧ SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st ∧
    FeedPureInv certDer st0 st ∧ HsAeadVtablesRo ro m ctx.hs ∧ tlsBothNullReserved ro m ∧
    outAcc.length = totalOut.toNat ∧ totalOut.toNat ≤ outCap.toNat ∧
    (outPtr = 0#64 → outAcc = [] ∧ totalOut = 0#64) ∧ m.inter ro.mem = ∅ ∧
    srvFeedLoopPure certDer (c0ArrToByteList ctx0.cred.priv_seed)
      (decide (outPtr ≠ 0#64)) outCap.toNat stream.length st stream outAcc = res0 ∧
    (Eq (ctx.At ctxPtr) ⋆ Eq (rbBs.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs ⋆
      TrBufMem ctx0.hs.transcript trBuf ⋆ FeedOutAcc outPtr outCap totalOut outAcc ⋆
      cell64 outLenPtr 0#64 ⋆ region pStep 8 ⋆ R) m

private def FeedExitInv (ro : RoState) (ctxPtr outPtr outLenPtr outCap pStep : BitVec 64)
    (ctx0 : SSL_SERVER_CTX) (res0 : SrvFeedRes) (R : Mem 64 → Prop)
    (totalOut : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (ctx' : SSL_SERVER_CTX) (rbBs' hsBufBs' trBuf' : List UInt8),
    res0.rc = 1#32 ∧ rbBs'.length = ctx0.hs.read_buf_cap.toNat ∧
    ctx'.hs.read_buf = ctx0.hs.read_buf ∧ ctx'.hs.read_buf_cap = ctx0.hs.read_buf_cap ∧
    ctx'.hs.read_buf_len = BitVec.ofNat 64 res0.rem.length ∧
    rbBs'.take res0.rem.length = res0.rem ∧ res0.outBs.length = totalOut.toNat ∧
    m.inter ro.mem = ∅ ∧ HsAeadVtablesRo ro m ctx'.hs ∧
    SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs' trBuf' res0.st ∧
    (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs'.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs' ⋆
      TrBufMem ctx0.hs.transcript trBuf' ⋆ FeedOutAcc outPtr outCap totalOut res0.outBs ⋆
      cell64 outLenPtr 0#64 ⋆ region pStep 8 ⋆ R) m

private theorem feed_pop_done {ro : RoState}
    {ctxPtr outPtr outLenPtr outCap pStep totalOut : BitVec 64}
    {ctx0 ctx' : SSL_SERVER_CTX} {rbBs' hsBufBs' trBuf' : List UInt8}
    {res0 : SrvFeedRes} {R : Mem 64 → Prop} {mE : Mem 64} {Q : Post [i32]}
    (hRbCap : rbBs'.length = ctx0.hs.read_buf_cap.toNat) (hRb : ctx'.hs.read_buf = ctx0.hs.read_buf)
    (hRbC : ctx'.hs.read_buf_cap = ctx0.hs.read_buf_cap)
    (hRbL : ctx'.hs.read_buf_len = BitVec.ofNat 64 res0.rem.length)
    (hTk : rbBs'.take res0.rem.length = res0.rem) (hOutL : res0.outBs.length = totalOut.toNat)
    (hDE : mE.inter ro.mem = ∅) (hVtE : HsAeadVtablesRo ro mE ctx'.hs)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs' trBuf' res0.st)
    (hSpec : FeedMainPost ro ctxPtr outPtr outLenPtr outCap ctx0 res0 R Q)
    (hm : (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs'.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs' ⋆
      TrBufMem ctx0.hs.transcript trBuf' ⋆ FeedOutAcc outPtr outCap totalOut res0.outBs ⋆
      cell64 outLenPtr totalOut ⋆ region pStep 8 ⋆ R) mE) :
    ∃ m', (Eq m' ⋆ region pStep 8) mE ∧ Q (res0.rc, ()) m' := by
  have hm1 : ((Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs'.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs' ⋆
      TrBufMem ctx0.hs.transcript trBuf' ⋆
      SrvOutSliceMem outPtr outLenPtr outCap.toNat res0.outBs ⋆ R) ⋆ region pStep 8) mE := by
    have hbv : BitVec.ofNat 64 res0.outBs.length = totalOut := by rw [hOutL]; simp
    unfold SrvOutSliceMem; dsimp only [FeedOutAcc] at hm; rw [hbv, hOutL]; fperm hm
  obtain ⟨mPop, mP, hu, hd, hmPop, hmP⟩ := sep_iff.mp hm1
  have hDPop : mPop.inter ro.mem = ∅ := inter_of_union_left (hu.symm ▸ hDE)
  exact ⟨mPop, sep_iff.mpr ⟨mPop, mP, hu, hd, rfl, hmP⟩,
    hSpec ctx' rbBs' hsBufBs' trBuf' mPop hRbCap hRb hRbC hRbL hTk hDPop
      ⟨fun h => ⟨hDPop, (hVtE.1 h).2⟩, fun h => ⟨hDPop, (hVtE.2 h).2⟩⟩ hMatch hmPop⟩

private theorem feed_dst_cond {outPtr outCap totalOut : BitVec 64} {need : Nat}
    {outAcc : List UInt8} (hNeedPos : 0 < need) (hOutL : outAcc.length = totalOut.toNat)
    (hOutNoWrap : outPtr ≠ 0#64 → outPtr.toNat + outCap.toNat < 2 ^ 64) :
    let dst :=
      if outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat then outPtr + totalOut else 0#64
    (dst ≠ 0#64 ↔ outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat) ∧
    decide (dst ≠ 0#64) =
      (decide (outPtr ≠ 0#64) && decide (outAcc.length + need ≤ outCap.toNat)) := by
  dsimp only
  have hiff : (if outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat then outPtr + totalOut
      else 0#64) ≠ 0#64 ↔ outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat :=
    ⟨fun hne => Classical.byContradiction fun hc => by rw [ite_eq_right hc] at hne; exact hne rfl,
     fun hc => by rw [ite_eq_left hc]; exact ptr_add_bv_ne_zero hc.1 (hOutNoWrap hc.1) (by omega)⟩
  refine ⟨hiff, ?_⟩
  rw [hOutL]; by_cases hc : outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat
  · rw [decide_eq_true (hiff.mpr hc), decide_eq_true hc.1, decide_eq_true hc.2]; rfl
  · rw [decide_eq_false (mt hiff.mp hc)]
    by_cases ho : outPtr ≠ 0#64
    · simp [ho, show ¬ totalOut.toNat + need ≤ outCap.toNat from fun h => hc ⟨ho, h⟩]
    · simp [ho]

private theorem feed_step_spec_wrap {ro : RoState}
    {ctxPtr dataPtr dataLen outPtr outLenPtr outCap totalOut pStep : BitVec 64}
    {ctx0 ctx : SSL_SERVER_CTX} {st0 st : SrvPureState}
    {rbBs dataBs certDer hsBufBs trBuf stream outAcc : List UInt8}
    {rbody rlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEnv : FeedMainEnv ro ctxPtr dataPtr dataLen outPtr outCap ctx0 st0 dataBs certDer R)
    (hPres : FeedBufPreserved ctx ctx0) (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hInv : FeedPureInv certDer st0 st) (hne5 : st.srvState ≠ 5#32)
    (hVt : HsAeadVtablesRo ro m ctx.hs) (hNR : tlsBothNullReserved ro m)
    (hRbLen : rbBs.length = ctx0.hs.read_buf_cap.toNat)
    (hStreamLe : stream.length ≤ ctx0.hs.read_buf_cap.toNat)
    (hTk : rbBs.take stream.length = stream)
    (hrb : rbody = (decodeU16BE ((stream.drop 3).take 2)).getD 0) (hrl : rlen = 5 + rbody)
    (hRle : rlen ≤ stream.length) (hOutL : outAcc.length = totalOut.toNat)
    (hTotLe : totalOut.toNat ≤ outCap.toNat) (hStepNN : pStep ≠ 0#64) (hD : m.inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ Eq (rbBs.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs ⋆
      TrBufMem ctx0.hs.transcript trBuf ⋆ FeedOutAcc outPtr outCap totalOut outAcc ⋆
      cell64 outLenPtr 0#64 ⋆ cell64 pStep 0#64 ⋆ R) m)
    (hQ :
      let hasStepOut := decide (outPtr ≠ 0#64) && decide (outAcc.length + 16384 ≤ outCap.toNat)
      let stepRes := srvStepPure st certDer (c0ArrToByteList ctx0.cred.priv_seed) 1#64
        (stream.take rlen) hasStepOut
      let tot' := totalOut + BitVec.ofNat 64 stepRes.outBs.length
      ∀ (ctx' : SSL_SERVER_CTX) (hsBufBs' trBuf' : List UInt8) m', SrvCtxBufPreserved ctx' ctx →
        m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
        SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs' trBuf' stepRes.st →
        tot'.toNat = totalOut.toNat + stepRes.outBs.length → tot'.toNat ≤ outCap.toNat →
        (stepRes.st.dead = false → tlsBothNullReserved ro m') →
        (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs' ⋆
          TrBufMem ctx0.hs.transcript trBuf' ⋆
          FeedOutAcc outPtr outCap tot' (outAcc ++ stepRes.outBs) ⋆
          cell64 outLenPtr 0#64 ⋆ cell64 pStep (BitVec.ofNat 64 stepRes.outBs.length) ⋆ R) m' →
        Q (stepRes.rc, ()) m') :
    let dst :=
      if outPtr ≠ 0#64 ∧ totalOut.toNat + 16384 ≤ outCap.toNat then outPtr + totalOut else 0#64
    bsslTls13ServerStepSpec ro
      (ctxPtr, ctx0.hs.read_buf, BitVec.ofNat 64 rlen, dst, pStep, ()) m Q X := by
  obtain ⟨hCtxV, hMethRo, hEvpMd, hEvpAead, hHrrRo, hRbNN, hRbNoWrap, hRbCapMax, _,
    hCertL1, hCertL2, hWcap, hW16, hHbCap, hOutCap, hCertBr⟩ := hEnv
  dsimp only [bsslTls13ServerStepSpec]
  have hd0 : ctx.hs.dead = 0#8 := by
    have h := hMatch.2.2.2.2.1; rw [hInv.1] at h; simpa using h
  have hNe255 : ctx.srv_state ≠ 255#32 := by rw [hMatch.1]; exact hInv.2.1
  have hNe5Ctx : ctx.srv_state ≠ 5#32 := by rw [hMatch.1]; exact hne5
  have hNotDead : ¬ (ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32) := by
    rintro (h | h); exact h hd0; exact hNe255 h
  let dst :=
    if outPtr ≠ 0#64 ∧ totalOut.toNat + 16384 ≤ outCap.toNat then outPtr + totalOut else 0#64
  have hSrvWorkEq : ∀ hb, SrvWorkMem ctx.hs hb = SrvWorkMem ctx0.hs hb := fun _ => by
    unfold SrvWorkMem HsBufMem srvWlim
    rw [hPres.2.2.1, hPres.2.2.2.1, hPres.2.2.2.2.1, hPres.2.2.2.2.2.1]
  have hTrMemEq : ∀ tb, TrBufMem ctx.hs.transcript tb = TrBufMem ctx0.hs.transcript tb :=
    fun _ => by unfold TrBufMem; rw [hPres.2.2.2.2.2.2.1]
  have hmSp := outAcc_split_for_dst (need := 16384) (fun ho => (hOutCap ho).2.1) (by decide)
    (F := Eq (ctx.At ctxPtr) ⋆ Eq (rbBs.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs ⋆
      TrBufMem ctx0.hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆ cell64 pStep 0#64 ⋆ R)
    (by dsimp only [FeedOutAcc] at hm; fperm hm)
  let Rtail : Mem 64 → Prop :=
    if outPtr = 0#64 then emp
    else if outPtr ≠ 0#64 ∧ totalOut.toNat + 16384 ≤ outCap.toNat then Eq (outAcc.At outPtr)
    else Eq (outAcc.At outPtr) ⋆ region (outPtr + totalOut) (outCap.toNat - totalOut.toNat)
  let Rstep : Mem 64 → Prop := Eq (rbBs.At ctx0.hs.read_buf) ⋆ Rtail ⋆ cell64 outLenPtr 0#64 ⋆ R
  obtain ⟨m_rstep, hm_rstep, hFrstep⟩ := sep_eq_rem_intro_ff
    (by dsimp only at hmSp; rw [hSrvWorkEq, hTrMemEq]; dsimp only [Rstep, Rtail, dst]; fperm hmSp :
      ((Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if dst = 0#64 then emp else region dst (outCap.toNat - totalOut.toNat)) ⋆
        cell64 pStep 0#64) ⋆ Rstep) m)
  have hInEq : rbBs.take rlen = stream.take rlen := by
    rw [← hTk, List.take_take, Nat.min_eq_left hRle]
  have hRlenNat : (BitVec.ofNat 64 rlen).toNat = rlen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rlen < 2 ^ 64)]
  have hInBrR : TrFrameBytesReadable ro m (Eq m_rstep) ctx0.hs.read_buf (stream.take rlen) := by
    intro mr hmr; subst hmr
    have h1 : (Eq (rbBs.At ctx0.hs.read_buf) ⋆ (Rtail ⋆ cell64 outLenPtr 0#64 ⋆ R)) m_rstep := by
      dsimp only [Rstep] at hFrstep; fperm hFrstep
    have hsp : Eq (rbBs.At ctx0.hs.read_buf) =
        (Eq ((rbBs.take rlen).At ctx0.hs.read_buf) ⋆
          Eq ((rbBs.drop rlen).At (ctx0.hs.read_buf + BitVec.ofNat 64 rlen))) := by
      change bytes ctx0.hs.read_buf rbBs = _
      rw [bytes_split_n ctx0.hs.read_buf rbBs rlen (by omega) (by omega)]; rfl
    rw [hsp, hInEq] at h1; exact ⟨_, by fperm h1⟩
  have hCertBrR : BytesReadableDisj ro (Eq m_rstep) m ctx.cred.cert_der certDer := by
    rw [hPres.2.2.2.2.2.2.2.2.2]
    rcases hCertBr m hD with hR | ⟨_, R_ro, hro⟩
    · refine Or.inl fun mr hmr => ?_; subst hmr
      have h1 : ((Eq (rbBs.At ctx0.hs.read_buf) ⋆ Rtail ⋆ cell64 outLenPtr 0#64) ⋆ R) m_rstep := by
        dsimp only [Rstep] at hFrstep; fperm hFrstep
      obtain ⟨mL, mR, hu, hd, hL, hR'⟩ := sep_iff.mp h1
      obtain ⟨R', hC⟩ := hR mR hR'
      exact ⟨_, by fperm (sep_iff.mpr ⟨mL, mR, hu, hd, hL, hC⟩)⟩
    · exact Or.inr ⟨hD, R_ro, hro⟩
  obtain ⟨hDstCond, hHasStepEq⟩ :=
    feed_dst_cond (need := 16384) (by decide) hOutL (fun ho => (hOutCap ho).2.1)
  refine ⟨ctx, 0#64, Eq (rbBs.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs ⋆
    TrBufMem ctx0.hs.transcript trBuf ⋆ FeedOutAcc outPtr outCap totalOut outAcc ⋆
    cell64 outLenPtr 0#64 ⋆ R, by fperm hm, ?_⟩
  rw [ite_eq_right hNotDead, ite_eq_right hNe5Ctx]
  refine ⟨st, stream.take rlen, certDer, hsBufBs, trBuf, outCap.toNat - totalOut.toNat, Eq m_rstep,
    ⟨hCtxV, hVt, hNR, hInv.1, hMatch, by rw [hPres.2.2.2.2.2.2.2.2.1]; exact hMethRo, hEvpMd,
      hEvpAead, hHrrRo, by rw [hPres.2.2.2.2.2.2.2.2.2]; exact hCertL1, hCertL2,
      fun hwc => by
        rw [hInv.2.2.1] at hwc; obtain ⟨h1, h2, h3⟩ := hWcap hwc
        rw [hPres.2.2.1, hInv.2.2.2.1]; exact ⟨h1, h2, h3⟩,
      fun hhb => by rw [hInv.2.2.2.2.1] at hhb; rw [hInv.2.2.2.2.2.1]; exact hHbCap hhb⟩,
    fun _ => ⟨by rw [List.length_take, hRlenNat]; omega, by omega⟩,
    fun hAP => ?_, fun h4 h14 hdstNN _ _ _ => ?_, hStepNN, fun hdstNN => ?_,
    by fperm hm_rstep, fun _ _ => hInBrR, fun _ => hCertBrR, hD, ?_⟩
  · have h01 : st.srvState = 0#32 ∨ st.srvState = 1#32 := by
      rw [← hMatch.1]; exact of_decide_eq_true hAP
    refine ⟨h01.elim (fun h => (hInv.2.2.2.2.2.2.2.1 h).1)
        (fun h => (hInv.2.2.2.2.2.2.2.2.1 h).1), hInv.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro c hmd; rw [hRlenNat, hrl, show 5 + rbody - 5 = rbody by omega]
      rcases h01 with h0 | h1
      · have := (hInv.2.2.2.2.2.2.2.1 h0).2.2.2.2 c; omega
      · have := (hInv.2.2.2.2.2.2.2.2.1 h1).2.2.2.2 c hmd; omega
    · intro hhrr c hc; rcases h01 with h0 | h1
      · exact absurd hhrr (by rw [(hInv.2.2.2.2.2.2.2.1 h0).2.1]; decide)
      · exact (hInv.2.2.2.2.2.2.2.2.1 h1).2.2.1 c hc
    · intro hnhrr; rcases h01 with h0 | h1
      · exact ⟨(hInv.2.2.2.2.2.2.2.1 h0).2.2.1, (hInv.2.2.2.2.2.2.2.1 h0).2.2.2.1⟩
      · exact absurd (hInv.2.2.2.2.2.2.2.2.1 h1).2.1 (by rw [hnhrr]; decide)
    · intro hne0 herr; rcases h01 with h0 | h1
      · exact absurd h0 hne0
      · exact (hInv.2.2.2.2.2.2.2.2.1 h1).2.2.2.1 herr
  · have hc := hDstCond.mp hdstNN
    exact ⟨fun _ => by omega, fun hw => by
      rw [hPres.2.2.1] at hw; rw [hInv.2.2.2.1]; have := hW16 hw; omega,
      hInv.2.2.2.2.2.2.2.2.2 h4 h14⟩
  · have hc := hDstCond.mp hdstNN
    have hAdd : (outPtr + totalOut).toNat = outPtr.toNat + totalOut.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := (hOutCap hc.1).2.1; omega)]
    rw [ite_eq_left hc, hAdd]; split <;> exact ⟨by omega, by have := (hOutCap hc.1).2.1; omega⟩
  · intro ctx' hsBufBs' trBuf' m' hPresS hD' hVt' hMatch' hm'
    let hasStepOut := decide (outPtr ≠ 0#64) && decide (outAcc.length + 16384 ≤ outCap.toNat)
    let stepRes := srvStepPure st certDer (c0ArrToByteList ctx0.cred.priv_seed) 1#64
      (stream.take rlen) hasStepOut
    have hStepEq : srvStepPure st certDer (c0ArrToByteList ctx.cred.priv_seed) ctx0.hs.read_buf
        (stream.take rlen) (decide (dst ≠ 0#64)) = stepRes := by
      dsimp only [stepRes, hasStepOut]
      rw [hPres.2.2.2.2.2.2.2.2.2, srvStepPure_inPtr_irrel _ _ _ hRbNN, hHasStepEq]
    rw [hStepEq] at hMatch' hm' ⊢
    obtain ⟨hrand, hx, hp⟩ := srvCtxMatchesPure_arr_lens hMatch
    have hStepProps := srvStepPure_props (privSeed := c0ArrToByteList ctx0.cred.priv_seed)
      (inBs := stream.take rlen) (hasOut := hasStepOut) hInv hne5
      (c0ArrToByteList_length ctx0.cred.priv_seed) hrand hx hp (srvCtxMatchesPure_hsBuf_le hMatch)
    have hOutLe : outPtr ≠ 0#64 ∧ totalOut.toNat + 16384 ≤ outCap.toNat →
        stepRes.outBs.length ≤ outCap.toNat - totalOut.toNat := fun _ => by
      have := hStepProps.2.1; dsimp only [stepRes] at *; omega
    have hOutNil : ¬ (outPtr ≠ 0#64 ∧ totalOut.toNat + 16384 ≤ outCap.toNat) →
        stepRes.outBs = [] := fun hnc =>
      hStepProps.1 (by
        dsimp only [hasStepOut]; rw [← hHasStepEq, decide_eq_false (mt hDstCond.mp hnc)])
    have hNR' : stepRes.st.dead = false → tlsBothNullReserved ro m' := fun _ => by
      have hHbLenEq : ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 →
          hsBufBs.length = hsBufBs'.length := fun hb => by
        rw [srvCtxMatchesPure_hsBuf_len hMatch hb, srvCtxMatchesPure_hsBuf_len hMatch'
          (by rw [hPresS.1.2.2.2.2.2.1, hPresS.1.2.2.2.2.2.2.1]; exact hb),
          hPresS.1.2.2.2.2.2.2.1]
      have hTrLenEq : ctx.hs.transcript.buffer ≠ 0#64 → trBuf.length = trBuf'.length := fun hb => by
        rcases srvCtxMatchesPure_trBufWf hMatch with h0 | ⟨hc1, _, hl1⟩; · exact absurd h0 hb
        rcases srvCtxMatchesPure_trBufWf hMatch' with h0 | ⟨hc2, _, hl2⟩
        · exact absurd (hPresS.1.2.2.2.2.2.2.2.1.symm.trans h0) hb
        have hEq := hPresS.1.2.2.2.2.2.2.2.2.1; rw [hc1, hc2] at hEq
        have hN := congrArg BitVec.toNat hEq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1,
          Nat.mod_eq_of_lt hl2] at hN; exact hN.symm
      have hdom := (sep_dom_eq_ro hD hm_rstep
        (by unfold SrvOutSliceMem at hm'; fperm hm' :
          ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            (if dst = 0#64 then emp
             else Eq (stepRes.outBs.At dst) ⋆ region (dst + BitVec.ofNat 64 stepRes.outBs.length)
               (outCap.toNat - totalOut.toNat - stepRes.outBs.length)) ⋆
            cell64 pStep (BitVec.ofNat 64 stepRes.outBs.length)) ⋆ Eq m_rstep) m')
        (dom_eq_sep (dom_eq_sep (dom_eq_sep (dom_eq_sep
          (dom_eq_bytes_bytes (by simp [SSL_SERVER_CTX.toBytes_length]))
          (dom_eq_srvWorkMem_fb hHbLenEq)) (dom_eq_trBufMem_fb hTrLenEq))
          (by by_cases hd : dst = 0#64
              · rw [ite_eq_left hd, ite_eq_left hd]; exact dom_eq_emp_emp_fb
              · rw [ite_eq_right hd, ite_eq_right hd]
                have hle : stepRes.outBs.length ≤ outCap.toNat - totalOut.toNat :=
                  hOutLe (hDstCond.mp hd)
                have hsp : region dst (outCap.toNat - totalOut.toNat) =
                    (region dst stepRes.outBs.length ⋆
                      region (dst + BitVec.ofNat 64 stepRes.outBs.length)
                        (outCap.toNat - totalOut.toNat - stepRes.outBs.length)) := by
                  conv => lhs; rw [show outCap.toNat - totalOut.toNat =
                    stepRes.outBs.length + (outCap.toNat - totalOut.toNat - stepRes.outBs.length) by
                    omega]
                  exact region_split (by have := outCap.isLt; omega)
                rw [hsp]; exact dom_eq_sep (dom_eq_reg_bytes rfl) dom_eq_reg_reg_fb))
          (dom_eq_bytes_bytes (by simp [Int.toBytes_length])))).2
      exact tlsBothNullReserved_of_dom_eq hNR hdom
    have hm'1 := sep_eq_rem_elim_ff hFrstep (by fperm hm' :
      ((Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
        SrvOutSliceMem dst pStep (outCap.toNat - totalOut.toNat) _) ⋆ Eq m_rstep) m')
    rw [hSrvWorkEq, hTrMemEq] at hm'1
    obtain ⟨hAddNat, hTot', hmOut⟩ := outAcc_rejoin_slice_mem (need := 16384) (pStep := pStep)
      (m := m') (fun ho => (hOutCap ho).2.1) (by decide) hOutL hTotLe hOutLe hOutNil
      (F := Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs' ⋆
        TrBufMem ctx0.hs.transcript trBuf' ⋆ cell64 outLenPtr 0#64 ⋆ R)
      (by dsimp only; dsimp only [Rstep, Rtail, dst] at hm'1; fperm hm'1)
    exact hQ ctx' hsBufBs' trBuf' m' hPresS hD' hVt' hMatch' hAddNat hTot' hNR'
      (by dsimp only [FeedOutAcc]; fperm hmOut)

private abbrev totalOutGroupExpr (totalOut outCap pStep : BitVec 64)
    (b : Tup Val [i64] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .group (sig := [[i64]]) (fun _ => .cons b .nil) fun Js =>
    .let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm 0#32, ()) } fun p1 =>
    .let_ { sig := [i64, i64], code := .mul i64,
            args := (Arg.var p1.fst, Arg.imm 8#64, ()) } fun p2 =>
    .let_ { sig := [i64, i64], code := .add i64,
            args := (Arg.var pStep, Arg.var p2.fst, ()) } fun p3 =>
    .load i64 (Arg.var p3.fst) fun ld =>
    .let_ { sig := [i64, i64], code := .add i64,
            args := (Arg.var totalOut, Arg.var ld, ()) } fun p4 =>
    .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
            args := (Arg.var p4.fst, Arg.var outCap, ()) } fun p5 =>
    .jnz (Arg.var p5.fst)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm 0#32, ()) } fun q1 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var q1.fst, Arg.imm 8#64, ()) } fun q2 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var pStep, Arg.var q2.fst, ()) } fun q3 =>
       .load i64 (Arg.var q3.fst) fun ld2 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var totalOut, Arg.var ld2, ()) } fun q4 =>
       .jump Js.fst (Arg.var q4.fst, ())) (.jump Js.fst (Arg.var totalOut, ()))

private theorem feed_total_out_group_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {totalOut outCap pStep stepVal : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {b : Tup Val [i64] → Expr Val Cont [i32]}
    (hUle : (totalOut + stepVal).toNat ≤ outCap.toNat)
    (hm : (cell64 pStep stepVal ⋆ F) m) (hb : wpRoInd ro Γ Ψ Q X (b (totalOut + stepVal, ())) m) :
    wpRoInd ro Γ Ψ Q X (totalOutGroupExpr totalOut outCap pStep b) m := by
  refine wp_group1_fb (ts := [i64]) (fun p m' => p = (totalOut + stepVal, ()) ∧ m' = m)
    (fun J hJ => ?_) (fun ⟨v, ⟨⟩⟩ m' ⟨hv, hm'⟩ => by injection hv with hv; subst hv hm'; exact hb)
  have hStep0 : pStep + BitVec.signExtend 64 (0#32 : BitVec 32) * 8#64 = pStep := by simp
  sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩

private theorem feed_rbody_overflow_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hFailEmit : Γ.Has "fsm_fail_emit" (fsmFailEmitSpec ro))
    {ctxPtr outPtr outLenPtr outCap totalOut pStep : BitVec 64} {ap8 : BitVec 8}
    {ctx0 ctx_l : SSL_SERVER_CTX} {st_l : SrvPureState}
    {rbBs_l hsBufBs_l trBuf_l stream outAcc certDer : List UInt8}
    {res0 : SrvFeedRes} {R : Mem 64 → Prop} {m : Mem 64} {Q_cur Q : Post [i32]} {X_cur : XPost}
    {done : Cont [i32]} (hCtxV : CtxPtrValid ctxPtr) (hStepNN : pStep ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap.toNat ∧ outPtr.toNat + outCap.toNat < 2 ^ 64 ∧
      outCap.toNat + 16384 < 2 ^ 64)
    (h5 : 5 ≤ stream.length) (hNe5 : st_l.srvState ≠ 5#32)
    (hOv : (decodeU16BE ((stream.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen)
    (hRbCapL : rbBs_l.length = ctx0.hs.read_buf_cap.toNat)
    (hRbLenL : ctx_l.hs.read_buf_len = BitVec.ofNat 64 stream.length)
    (hTkL : rbBs_l.take stream.length = stream) (hPresL : FeedBufPreserved ctx_l ctx0)
    (hMatchL : SrvCtxMatchesPure ro ctxPtr ctx_l hsBufBs_l trBuf_l st_l)
    (hApEq : decide (ap8 ≠ 0#8) = st_l.wrAead?.isNone)
    (hOutLL : outAcc.length = totalOut.toNat) (hTotLeL : totalOut.toNat ≤ outCap.toNat)
    (hD : m.inter ro.mem = ∅) (hVt : HsAeadVtablesRo ro m ctx_l.hs)
    (hNR : tlsBothNullReserved ro m)
    (hLoopEq : srvFeedLoopPure certDer (c0ArrToByteList ctx0.cred.priv_seed)
      (decide (outPtr ≠ 0#64)) outCap.toNat stream.length st_l stream outAcc = res0)
    (hSpec : FeedMainPost ro ctxPtr outPtr outLenPtr outCap ctx0 res0 R Q)
    (hDone : ∀ r mE, (∃ m', (Eq m' ⋆ region pStep 8) mE ∧ Q r m') → done r mE)
    (hm : (Eq (ctx_l.At ctxPtr) ⋆ Eq (rbBs_l.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs_l ⋆
      TrBufMem ctx0.hs.transcript trBuf_l ⋆ FeedOutAcc outPtr outCap totalOut outAcc ⋆
      cell64 outLenPtr 0#64 ⋆ cell64 pStep 0#64 ⋆ R) m) :
    let adst :=
      if outPtr ≠ 0#64 ∧ totalOut.toNat + 64 ≤ outCap.toNat then outPtr + totalOut else 0#64
    wpRoInd ro Γ Ψ Q_cur X_cur
      (.call "fsm_fail_emit" (as := [i64, i32, i64, i64, i8]) (bs := [i32])
        (Arg.var ctxPtr, Arg.imm 22#32, Arg.var adst, Arg.var pStep, Arg.var ap8, ())
        fun p_37 => totalOutGroupExpr totalOut outCap pStep
          (fun p_38 => .store (Arg.var p_38.fst) (Arg.var outLenPtr)
            (.jump done (Arg.var p_37.fst, ())))) m := by
  let adst :=
    if outPtr ≠ 0#64 ∧ totalOut.toNat + 64 ≤ outCap.toNat then outPtr + totalOut else 0#64
  obtain ⟨hAdstCond, hHasAlEq⟩ :=
    feed_dst_cond (need := 64) (by decide) hOutLL (fun ho => (hOutCap ho).2.1)
  have hTrMemEq : ∀ tb, TrBufMem ctx_l.hs.transcript tb = TrBufMem ctx0.hs.transcript tb :=
    fun _ => by unfold TrBufMem; rw [hPresL.2.2.2.2.2.2.1]
  have hmSp := outAcc_split_for_dst (need := 64) (fun ho => (hOutCap ho).2.1) (by decide)
    (F := Eq (ctx_l.At ctxPtr) ⋆ Eq (rbBs_l.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs_l ⋆
      TrBufMem ctx0.hs.transcript trBuf_l ⋆ cell64 outLenPtr 0#64 ⋆ cell64 pStep 0#64 ⋆ R)
    (by dsimp only [FeedOutAcc] at hm; fperm hm)
  rw [wpRoInd]; dsimp only [vals, Arg.val]
  refine ⟨_, _, hFailEmit _ _ _ _ (feed_fail_emit_spec (outCap := outCap.toNat - totalOut.toNat)
    hCtxV hVt hNR hMatchL hStepNN (fun hne => by
      have hc := hAdstCond.mp hne
      have hAdd : (outPtr + totalOut).toNat = outPtr.toNat + totalOut.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := (hOutCap hc.1).2.1; omega)]
      rw [ite_eq_left hc, hAdd]; exact ⟨by omega, by have := (hOutCap hc.1).2.1; omega⟩)
    hD (by dsimp only at hmSp; rw [hTrMemEq]; fperm hmSp)
    fun trBuf' mF hDF hMatchF hmF => ?_), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  rw [hTrMemEq] at hmF
  let alertBs :=
    if adst ≠ 0#64 then srvFailEmitBytesPure st_l 22#32 (decide (ap8 ≠ 0#8)) else []
  have hAlLe : outPtr ≠ 0#64 ∧ totalOut.toNat + 64 ≤ outCap.toNat →
      alertBs.length ≤ outCap.toNat - totalOut.toNat := fun hc => by
    dsimp only [alertBs]; rw [ite_eq_left (hAdstCond.mpr hc)]
    have := srvFailEmitBytesPure_len_le_30 st_l 22#32 (decide (ap8 ≠ 0#8)); omega
  have hAlNil : ¬ (outPtr ≠ 0#64 ∧ totalOut.toNat + 64 ≤ outCap.toNat) → alertBs = [] :=
    fun hnc => by dsimp only [alertBs]; rw [ite_eq_right (mt hAdstCond.mp hnc)]
  obtain ⟨hAddNat, hTotLeF, hmF'⟩ := outAcc_rejoin_slice_mem (need := 64)
    (fun ho => (hOutCap ho).2.1) (by decide) hOutLL hTotLeL hAlLe hAlNil
    (F := Eq ((srvCtxAfterFailEmit ctx_l 22#32 adst pStep).At ctxPtr) ⋆
      Eq (rbBs_l.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs_l ⋆
      TrBufMem ctx0.hs.transcript trBuf' ⋆ cell64 outLenPtr 0#64 ⋆ R)
    (by dsimp only [adst, alertBs] at hmF ⊢; fperm hmF)
  have hUnfold := srvFeedLoopPure_rbody_overflow (certDer := certDer)
    (privSeed := c0ArrToByteList ctx0.cred.priv_seed) (hasOut := decide (outPtr ≠ 0#64))
    (outCap := outCap.toNat) (outAcc := outAcc) h5 hNe5 hOv
  rw [hLoopEq] at hUnfold; dsimp only at hUnfold
  have hAlertBsEq : (if (decide (outPtr ≠ 0#64) && decide (outAcc.length + 64 ≤ outCap.toNat)) =
      true then srvFailEmitBytesPure st_l 22#32 st_l.wrAead?.isNone else []) = alertBs := by
    rw [← hHasAlEq, ← hApEq]; dsimp only [alertBs]
    by_cases ha : adst ≠ 0#64
    · rw [decide_eq_true ha, ite_eq_left rfl, ite_eq_left ha]
    · rw [decide_eq_false ha, ite_eq_right (by decide), ite_eq_right ha]
  have hResEq : res0 = ⟨-22#32, srvFailEmitPure st_l 22#32 (decide (adst ≠ 0#64)),
      stream, outAcc ++ alertBs⟩ := by
    rw [hUnfold, hAlertBsEq, ite_eq_left (by omega : outAcc.length + alertBs.length ≤ outCap.toNat),
      ← hHasAlEq]
  refine feed_total_out_group_wp hTotLeF (by fperm hmF') ?_
  sym => fsteps_nogrp; tactic =>
    rename_i mE _ hmE hDE
    have hVtF : HsAeadVtablesRo ro mE (srvCtxAfterFailEmit ctx_l 22#32 adst pStep).hs := by
      unfold srvCtxAfterFailEmit hsAfterSrvFailEmit; split <;>
        exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
    have hRbF : (srvCtxAfterFailEmit ctx_l 22#32 adst pStep).hs.read_buf = ctx0.hs.read_buf ∧
        (srvCtxAfterFailEmit ctx_l 22#32 adst pStep).hs.read_buf_cap = ctx0.hs.read_buf_cap ∧
        (srvCtxAfterFailEmit ctx_l 22#32 adst pStep).hs.read_buf_len =
          BitVec.ofNat 64 stream.length := by
      unfold srvCtxAfterFailEmit hsAfterSrvFailEmit
      split <;> exact ⟨hPresL.1, hPresL.2.1, hRbLenL⟩
    rw [hResEq] at hSpec
    exact feed_pop_done hRbCapL hRbF.1 hRbF.2.1 hRbF.2.2 hTkL
      (by rw [List.length_append, hOutLL, hAddNat]) hDE hVtF hMatchF hSpec
      (by dsimp only [FeedOutAcc]; framecalc using hmE)

private theorem feed_exit_of_stop {ro : RoState}
    {ctxPtr outPtr outLenPtr outCap pStep totalOut : BitVec 64}
    {ctx0 ctx_l : SSL_SERVER_CTX} {st_l : SrvPureState}
    {rbBs_l hsBufBs_l trBuf_l stream outAcc : List UInt8}
    {res0 : SrvFeedRes} {R : Mem 64 → Prop} {m : Mem 64}
    (hEq : res0 = ⟨1#32, st_l, stream, outAcc⟩)
    (hRbCapL : rbBs_l.length = ctx0.hs.read_buf_cap.toNat) (hPresL : FeedBufPreserved ctx_l ctx0)
    (hRbLenL : ctx_l.hs.read_buf_len = BitVec.ofNat 64 stream.length)
    (hTkL : rbBs_l.take stream.length = stream) (hOutLL : outAcc.length = totalOut.toNat)
    (hD : m.inter ro.mem = ∅) (hVt : HsAeadVtablesRo ro m ctx_l.hs)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx_l hsBufBs_l trBuf_l st_l)
    (hm : (Eq (ctx_l.At ctxPtr) ⋆ Eq (rbBs_l.At ctx0.hs.read_buf) ⋆ SrvWorkMem ctx0.hs hsBufBs_l ⋆
      TrBufMem ctx0.hs.transcript trBuf_l ⋆ FeedOutAcc outPtr outCap totalOut outAcc ⋆
      cell64 outLenPtr 0#64 ⋆ region pStep 8 ⋆ R) m) :
    FeedExitInv ro ctxPtr outPtr outLenPtr outCap pStep ctx0 res0 R totalOut m :=
  hEq ▸ ⟨ctx_l, rbBs_l, hsBufBs_l, trBuf_l, rfl, hRbCapL, hPresL.1, hPresL.2.1,
    hRbLenL, hTkL, hOutLL, hD, hVt, hMatch, hm⟩

private theorem feed_loop_init_inv {ro : RoState}
    {ctxPtr outPtr outLenPtr outCap pStep : BitVec 64}
    {ctx : SSL_SERVER_CTX} {st : SrvPureState}
    {rbBs0 certDer hsBufBs trBuf stream0 : List UInt8}
    {res0 : SrvFeedRes} {R : Mem 64 → Prop} {mL mInit : Mem 64}
    (hStreamLe : stream0.length ≤ ctx.hs.read_buf_cap.toNat)
    (hRbLen0 : rbBs0.length = ctx.hs.read_buf_cap.toNat)
    (hTk0 : rbBs0.take stream0.length = stream0)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hPureInv : FeedPureInv certDer st st)
    (hVtL0 : HsAeadVtablesRo ro mL ctx.hs) (hNRL0 : tlsBothNullReserved ro mL)
    (hRes0 : res0 = srvFeedLoopPure certDer (c0ArrToByteList ctx.cred.priv_seed)
      (decide (outPtr ≠ 0#64)) outCap.toNat stream0.length st stream0 [])
    (hDInit : mInit.inter ro.mem = ∅)
    (hmL0 : (Eq ((ctx.set_hs
        (ctx.hs.set_read_buf_len (BitVec.ofNat 64 stream0.length))).At ctxPtr) ⋆
      Eq (rbBs0.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆
      cell64 outLenPtr 0#64 ⋆ R) mL)
    (hmInit : (Eq mL ⋆ cell64 pStep 0#64) mInit) :
    FeedLoopInv ro ctxPtr outPtr outLenPtr outCap pStep ctx st certDer res0 R
      stream0.length 0#64 mInit := by
  have hInitAll : (Eq ((ctx.set_hs
      (ctx.hs.set_read_buf_len (BitVec.ofNat 64 stream0.length))).At ctxPtr) ⋆
      Eq (rbBs0.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      FeedOutAcc outPtr outCap 0#64 [] ⋆ cell64 outLenPtr 0#64 ⋆ region pStep 8 ⋆ R) mInit := by
    have h1 := sep_eq_rem_elim_ff hmL0 (by fperm hmInit : (cell64 pStep 0#64 ⋆ Eq mL) mInit)
    dsimp only [FeedOutAcc]
    by_cases ho : outPtr = 0#64
    · rw [ite_eq_left ho] at h1 ⊢; framecalc using h1
    · rw [ite_eq_right ho] at h1 ⊢
      rw [show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr]
      simp only [BitVec.add_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero]
      framecalc using h1
  exact ⟨ctx.set_hs (ctx.hs.set_read_buf_len (BitVec.ofNat 64 stream0.length)), st, rbBs0,
    hsBufBs, trBuf, stream0, [], rfl, hStreamLe, rfl, hRbLen0, hTk0,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    srvCtxMatchesPure_set_read_buf_len _ hMatch, hPureInv,
    ⟨fun h => ⟨hDInit, (hVtL0.1 h).2⟩, fun h => ⟨hDInit, (hVtL0.2 h).2⟩⟩,
    tlsBothNullReserved_of_dom_eq hNRL0 (dom_mono_of_sep_left hmInit), rfl, Nat.zero_le _,
    fun _ => ⟨rfl, rfl⟩, hDInit, hRes0.symm, hInitAll⟩

private theorem feed_dst_group_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {outPtr totalOut outCap : BitVec 64} {need : Nat} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {b : Tup Val [i64] → Expr Val Cont [i32]}
    (hTotLe : totalOut.toNat ≤ outCap.toNat) (hNeedLe : need ≤ 16384)
    (hOutCap : outPtr ≠ 0#64 → outCap.toNat + 16384 < 2 ^ 64)
    (hb : wpRoInd ro Γ Ψ Q X (b (if outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat
      then outPtr + totalOut else 0#64, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]]) (fun _ => .cons b .nil) fun Js =>
        .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool (by decide),
                args := (Arg.var outPtr, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst)
          (.let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var totalOut, Arg.imm (BitVec.ofNat 64 need), ()) } fun p2 =>
           .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                   args := (Arg.var p2.fst, Arg.var outCap, ()) } fun p3 =>
           .jnz (Arg.var p3.fst)
             (.let_ { sig := [i64, i64], code := .add i64,
                      args := (Arg.var outPtr, Arg.var totalOut, ()) } fun p4 =>
              .jump Js.fst (Arg.var p4.fst, ()))
             (.jump Js.fst (Arg.imm 0#64, ())))
          (.jump Js.fst (Arg.imm 0#64, ()))) m := by
  let dst :=
    if outPtr ≠ 0#64 ∧ totalOut.toNat + need ≤ outCap.toNat then outPtr + totalOut else 0#64
  refine wp_group1_fb (ts := [i64]) (fun p m' => p = (dst, ()) ∧ m' = m)
    (fun J hJ => ?_) (fun ⟨v, ⟨⟩⟩ m' ⟨hv, hm'⟩ => by injection hv with hv; subst hv hm'; exact hb)
  by_cases ho : outPtr = 0#64
  · sym => fsteps_nogrp; tactic => exact ⟨by simp [dst, ho], rfl⟩
  · have hAdd : (totalOut + BitVec.ofNat 64 need).toNat = totalOut.toNat + need := by
      have := hOutCap ho
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    by_cases hle : totalOut.toNat + need ≤ outCap.toNat
    · sym => fsteps_nogrp; tactic => exact ⟨by simp [dst, ho, hle], rfl⟩
    · sym => fsteps_nogrp; tactic => exact ⟨by simp [dst, ho, hle], rfl⟩

private theorem feed_step_cont_inv {ro : RoState}
    {ctxPtr outPtr outLenPtr outCap pStep totalOut : BitVec 64}
    {ctx ctx_l ctx' : SSL_SERVER_CTX} {st st_l : SrvPureState} {stepRes : SrvStepRes}
    {rbBs' hsBufBs_l hsBufBs' trBuf_l trBuf' certDer stream outAcc : List UInt8}
    {res0 : SrvFeedRes} {rlen remLen : Nat} {hasStepOut : Bool}
    {R : Mem 64 → Prop} {mS mC mU : Mem 64}
    (hStreamLe : stream.length ≤ ctx.hs.read_buf_cap.toNat) (hRle : rlen ≤ stream.length)
    (hRemLen : remLen = stream.length - rlen) (hRbLen' : rbBs'.length = ctx.hs.read_buf_cap.toNat)
    (hTk' : rbBs'.take remLen = stream.drop rlen)
    (hPresL : FeedBufPreserved ctx_l ctx) (hPresS : SrvCtxBufPreserved ctx' ctx_l)
    (hMatchL : SrvCtxMatchesPure ro ctxPtr ctx_l hsBufBs_l trBuf_l st_l)
    (hPureL : FeedPureInv certDer st st_l) (hSt5Ne : st_l.srvState ≠ 5#32)
    (hOutLL : outAcc.length = totalOut.toNat)
    (hOut0L : outPtr = 0#64 → outAcc = [] ∧ totalOut = 0#64)
    (hVtS : HsAeadVtablesRo ro mS ctx'.hs) (hdomSC : ∀ k, k ∈ mS → k ∈ mC)
    (hdomCU : ∀ k, k ∈ mC → k ∈ mU) (hDU : mU.inter ro.mem = ∅)
    (hHasDef :
      hasStepOut = (decide (outPtr ≠ 0#64) && decide (outAcc.length + 16384 ≤ outCap.toNat)))
    (hStepDef : stepRes = srvStepPure st_l certDer (c0ArrToByteList ctx.cred.priv_seed) 1#64
      (stream.take rlen) hasStepOut)
    (hMatchS : SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs' trBuf' stepRes.st)
    (hAddNat : (totalOut + BitVec.ofNat 64 stepRes.outBs.length).toNat =
      totalOut.toNat + stepRes.outBs.length)
    (hTotS : (totalOut + BitVec.ofNat 64 stepRes.outBs.length).toNat ≤ outCap.toNat)
    (hNRS : stepRes.st.dead = false → tlsBothNullReserved ro mS) (hrcNeg : ¬ stepRes.rc.toInt < 0)
    (hLoopNext : srvFeedLoopPure certDer (c0ArrToByteList ctx.cred.priv_seed)
      (decide (outPtr ≠ 0#64)) outCap.toNat (stream.drop rlen).length
      stepRes.st (stream.drop rlen) (outAcc ++ stepRes.outBs) = res0)
    (hmUAll : (Eq ((ctx'.set_hs (ctx'.hs.set_read_buf_len (BitVec.ofNat 64 remLen))).At ctxPtr) ⋆
      Eq (rbBs'.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
      TrBufMem ctx.hs.transcript trBuf' ⋆
      FeedOutAcc outPtr outCap (totalOut + BitVec.ofNat 64 stepRes.outBs.length)
        (outAcc ++ stepRes.outBs) ⋆
      cell64 outLenPtr 0#64 ⋆ cell64 pStep (BitVec.ofNat 64 stepRes.outBs.length) ⋆ R) mU) :
    FeedLoopInv ro ctxPtr outPtr outLenPtr outCap pStep ctx st certDer res0 R remLen
      (totalOut + BitVec.ofNat 64 stepRes.outBs.length) mU := by
  subst hStepDef
  obtain ⟨hrand, hx, hp⟩ := srvCtxMatchesPure_arr_lens hMatchL
  have hStepProps := srvStepPure_props (privSeed := c0ArrToByteList ctx.cred.priv_seed)
    (inBs := stream.take rlen) (hasOut := hasStepOut) hPureL hSt5Ne
    (c0ArrToByteList_length ctx.cred.priv_seed) hrand hx hp (srvCtxMatchesPure_hsBuf_le hMatchL)
  have hPureNext := hStepProps.2.2 hrcNeg
  have hDropLen : (stream.drop rlen).length = remLen := by rw [List.length_drop, hRemLen]
  exact ⟨ctx'.set_hs (ctx'.hs.set_read_buf_len (BitVec.ofNat 64 remLen)), _, rbBs', hsBufBs',
    trBuf', stream.drop rlen, _, hDropLen.symm, by omega, by rw [hDropLen]; rfl, hRbLen',
    by rw [hDropLen]; exact hTk',
    (feedBufPreserved_trans hPresS hPresL : FeedBufPreserved ctx' ctx),
    srvCtxMatchesPure_set_read_buf_len _ hMatchS, hPureNext,
    ⟨fun h => ⟨hDU, (hVtS.1 h).2⟩, fun h => ⟨hDU, (hVtS.2 h).2⟩⟩,
    tlsBothNullReserved_of_dom_eq (hNRS hPureNext.1) (fun k hk => hdomCU k (hdomSC k hk)),
    by rw [List.length_append, hOutLL, hAddNat], hTotS,
    fun ho => by
      obtain ⟨hAcc0, hTot0⟩ := hOut0L ho; have hBs0 := hStepProps.1 (by simp [hHasDef, ho])
      simp [hAcc0, hTot0, hBs0], hDU, hLoopNext,
    by dsimp only [FeedOutAcc] at hmUAll ⊢; framecalc using hmUAll⟩

set_option maxHeartbeats 600000 in
private theorem feed_main_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "fsm_fail_emit" (fsmFailEmitSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU16 : Γ.Has "fsm_u16" (fsmU16Spec ro))
    (hStep : Γ.Has "bssl_tls13_server_step" (bsslTls13ServerStepSpec ro))
    {ctxPtr dataPtr dataLen outPtr outLenPtr outCap ol0 : BitVec 64}
    {ctx : SSL_SERVER_CTX} {st : SrvPureState}
    {rbBs dataBs certDer hsBufBs trBuf stream0 : List UInt8}
    {res0 : SrvFeedRes} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hCtxNN : ctxPtr ≠ 0#64) (hLenNN : outLenPtr ≠ 0#64)
    (hd0 : ctx.hs.dead = 0#8) (hNe255 : ctx.srv_state ≠ 255#32)
    (hRbCap5 : 5 ≤ ctx.hs.read_buf_cap.toNat) (hRbLen : rbBs.length = ctx.hs.read_buf_cap.toNat)
    (hRbLe : ctx.hs.read_buf_len.toNat ≤ ctx.hs.read_buf_cap.toNat)
    (hEnv : FeedMainEnv ro ctxPtr dataPtr dataLen outPtr outCap ctx st dataBs certDer R)
    (hVtab : HsAeadVtablesRo ro m ctx.hs) (hNullRes : tlsBothNullReserved ro m)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hPureInv : FeedPureInv certDer st st)
    (hDataBr : dataLen ≠ 0#64 → dataPtr ≠ 0#64 → BytesReadableDisj ro R m dataPtr dataBs)
    (hm : (Eq (ctx.At ctxPtr) ⋆ Eq (rbBs.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hDisj : m.inter ro.mem = ∅)
    (hFit : dataLen.toNat ≤ ctx.hs.read_buf_cap.toNat - ctx.hs.read_buf_len.toNat)
    (hStream0 : stream0 = rbBs.take ctx.hs.read_buf_len.toNat ++
      (if dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64 then dataBs else []))
    (hRes0 : res0 = srvFeedLoopPure certDer (c0ArrToByteList ctx.cred.priv_seed)
      (decide (outPtr ≠ 0#64)) outCap.toNat stream0.length st stream0 [])
    (hSpec : FeedMainPost ro ctxPtr outPtr outLenPtr outCap ctx res0 R Q) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_feed_bytes_body
      (ctxPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_feed_bytes_body]
  have hRbNN := hEnv.2.2.2.2.2.1; have hRbCapMax := hEnv.2.2.2.2.2.2.2.1
  have hDataLen := hEnv.2.2.2.2.2.2.2.2.1; have hOutCap := hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSubGe : dataLen.toNat ≤ (ctx.hs.read_buf_cap - ctx.hs.read_buf_len).toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hRbLe)]; exact hFit
  have hStreamLeCap : stream0.length ≤ ctx.hs.read_buf_cap.toNat := by
    rw [hStream0]; by_cases hA : dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64
    · rw [ite_eq_left hA, List.length_append, List.length_take, hRbLen, hDataLen hA.2]; omega
    · rw [ite_eq_right hA, List.length_append, List.length_take, List.length_nil, hRbLen]; omega
  let PostApp (mL : Mem 64) : Prop :=
    ∃ rbBs' : List UInt8, rbBs'.length = ctx.hs.read_buf_cap.toNat ∧
      rbBs'.take stream0.length = stream0 ∧ mL.inter ro.mem = ∅ ∧
      HsAeadVtablesRo ro mL ctx.hs ∧ tlsBothNullReserved ro mL ∧
      (Eq ((ctx.set_hs (ctx.hs.set_read_buf_len (BitVec.ofNat 64 stream0.length))).At ctxPtr) ⋆
        Eq (rbBs'.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆ cell64 outLenPtr 0#64 ⋆ R) mL
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    ftactic =>
      rename_i m1 hm1 hD1 _ _ _ _ _ _ _ _
      have hdom01 : ∀ k, k ∈ m → k ∈ m1 := by
        obtain ⟨_, hm_ol0, _⟩ := sep_eq_rem_intro_ff (by fperm hm : (cell64 outLenPtr ol0 ⋆
          (Eq (ctx.At ctxPtr) ⋆ Eq (rbBs.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
            TrBufMem ctx.hs.transcript trBuf ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆ R)) m)
        exact (sep_replace_cell64_ro_disj hDisj hm_ol0 (store_cell64 0#64 hm_ol0).2).2
      refine wp_group1_fb (ts := []) (fun _ mL => PostApp mL) (fun J hJ => ?_) ?_
      · have hVt1 : HsAeadVtablesRo ro m1 ctx.hs :=
          ⟨fun h => ⟨hD1, (hVtab.1 h).2⟩, fun h => ⟨hD1, (hVtab.2 h).2⟩⟩
        have hNR1 : tlsBothNullReserved ro m1 := tlsBothNullReserved_of_dom_eq hNullRes hdom01
        by_cases hApp : dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64
        · have hDlPos : 0 < dataLen.toNat := by
            by_cases hz : dataLen.toNat = 0; · exact absurd (BitVec.eq_of_toNat_eq hz) hApp.1
            · omega
          have hDataBr1 : BytesReadableDisj ro R m1 dataPtr dataBs :=
            bytesReadableDisj_mono_m (hDataBr hApp.1 hApp.2) (fun _ => hD1)
          sym => fsteps_nogrp; ftactic =>
            rw [wpRoInd]; dsimp only [vals, Arg.val]
            refine ⟨_, _, hMemcpy _ _ _ _ (feed_memcpy_append_spec (rbBs := rbBs)
              (hDataLen hApp.2) (by omega) (by omega) hD1 (by fperm hm1) hDataBr1
              fun m2 hD2 hdom12 hm2 => ?_), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
            let rbBs' := rbBs.take ctx.hs.read_buf_len.toNat ++ dataBs ++
              rbBs.drop (ctx.hs.read_buf_len.toNat + dataLen.toNat)
            have hStreamEq : stream0 = rbBs.take ctx.hs.read_buf_len.toNat ++ dataBs := by
              rw [hStream0, ite_eq_left hApp]
            have hStreamLen : stream0.length = ctx.hs.read_buf_len.toNat + dataLen.toNat := by
              rw [hStreamEq, List.length_append, List.length_take, hRbLen, hDataLen hApp.2]; omega
            have hAddEq : ctx.hs.read_buf_len + dataLen = BitVec.ofNat 64 stream0.length :=
              BitVec.eq_of_toNat_eq (by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, hStreamLen,
                  Nat.mod_eq_of_lt (by omega : ctx.hs.read_buf_len.toNat + dataLen.toNat < 2 ^ 64)])
            obtain ⟨_, hm2_ctx, hfr2⟩ := sep_eq_rem_intro_ff (by fperm hm2 : (Eq (ctx.At ctxPtr) ⋆
              (Eq (rbBs'.At ctx.hs.read_buf) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                TrBufMem ctx.hs.transcript trBuf ⋆
                (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆
                cell64 outLenPtr 0#64 ⋆ R)) m2)
            clear hm2
            sym => fsteps_nogrp; tactic =>
              rename_i m3 hm3 hD3
              have hdom23 := (sep_dom_eq_ro hD2 hm2_ctx hm3
                (dom_eq_bytes_bytes (by simp [SSL_SERVER_CTX.toBytes_length]))).2
              have hm3All := sep_eq_rem_elim_ff hfr2 hm3; rw [hAddEq] at hm3All
              exact ⟨rbBs', by simp only [rbBs', List.length_append, List.length_take,
                    List.length_drop, hRbLen, hDataLen hApp.2]; omega,
                by rw [hStreamEq]; dsimp only [rbBs']
                   rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length],
                hD3, ⟨fun h => ⟨hD3, (hVtab.1 h).2⟩, fun h => ⟨hD3, (hVtab.2 h).2⟩⟩,
                tlsBothNullReserved_of_dom_eq hNR1 (fun k hk => hdom23 k (hdom12 k hk)),
                by fperm hm3All⟩
        · have hStreamEq : stream0 = rbBs.take ctx.hs.read_buf_len.toNat := by
            rw [hStream0, ite_eq_right hApp, List.append_nil]
          have hStreamLen : stream0.length = ctx.hs.read_buf_len.toNat := by
            rw [hStreamEq, List.length_take, hRbLen]; omega
          have hCtxEq :
              ctx.set_hs (ctx.hs.set_read_buf_len (BitVec.ofNat 64 stream0.length)) = ctx := by
            rw [hStreamLen, show BitVec.ofNat 64 ctx.hs.read_buf_len.toNat = ctx.hs.read_buf_len by
              simp]
            cases ctx with | mk hs _ _ _ => cases hs; rfl
          have hNoApp : PostApp m1 :=
            ⟨rbBs, hRbLen, by rw [hStreamLen, hStreamEq], hD1, hVt1, hNR1,
              by rw [hCtxEq]; fperm hm1⟩
          by_cases hDl0 : dataLen = 0#64
          · sym => fsteps_nogrp
          · have hDp0 : dataPtr = 0#64 := Classical.not_not.mp fun h => hApp ⟨hDl0, h⟩
            have hDlPos : 0 < dataLen.toNat := by
              by_cases hz : dataLen.toNat = 0; · exact absurd (BitVec.eq_of_toNat_eq hz) hDl0
              · omega
            sym => fsteps_nogrp
      rintro ⟨⟩ mL ⟨rbBs0, hRbLen0, hTk0, hDL0, hVtL0, hNRL0, hmL0⟩
      clear hm hm1 hD1 hdom01 hFit hSubGe
      sym => fstep; fstep; ftactic =>
        rename_i pStep bs _ hbsLen hRoDisj m_all hm_all done hDone mInit hmInit hDInit
        have hStepNN : pStep ≠ 0#64 :=
          stackalloc_ne_zero_of_reserved hNRL0 (by omega) hm_all hRoDisj
        have hInv0 := feed_loop_init_inv hStreamLeCap hRbLen0 hTk0 hMatch hPureInv hVtL0 hNRL0
          hRes0 hDInit hmL0 hmInit
        clear hmL0 hmInit
        refine wp_group1_fb (ts := [i64])
          (fun p m' => FeedExitInv ro ctxPtr outPtr outLenPtr outCap pStep ctx res0 R p.fst m')
          (fun Jexit hJexit => ?_) (fun ⟨tot, ⟨⟩⟩ m' hEx => ?_)
        rotate_left
        · rcases hEx with ⟨ctx', rbBs', hsBufBs', trBuf', hRc1, hRbCap', hRb', hRbC', hRbL',
            hTk', hOutL', hD', hVt', hMatch', hmEx⟩
          sym => fsteps_nogrp; tactic =>
            rename_i mE hmE hDE; simp only [wpRoInd, vals, Arg.val]
            change ∃ m', (Eq m' ⋆ region pStep 8) mE ∧ Q (1#32, ()) m'; rw [← hRc1]
            exact feed_pop_done hRbCap' hRb' hRbC' hRbL' hTk' hOutL' hDE
              ⟨fun h => ⟨hDE, (hVt'.1 h).2⟩, fun h => ⟨hDE, (hVt'.2 h).2⟩⟩
              hMatch' hSpec (by fperm hmE)
        refine wpRoInd_loop_group _ _
          (fun n p m' =>
            FeedLoopInv ro ctxPtr outPtr outLenPtr outCap pStep ctx st certDer res0 R n p.fst m')
          ?_ (fun Js_1 hJs => by rw [wpRoInd]; exact hJs stream0.length (0#64, ()) mInit hInv0)
        intro Js_1 n ⟨totalOut, ⟨⟩⟩ m_l hRec hInv
        rcases hInv with ⟨ctx_l, st_l, rbBs_l, hsBufBs_l, trBuf_l, stream, outAcc, hn,
          hStreamLe, hRbLenL, hRbCapL, hTkL, hPresL, hMatchL, hPureL, hVtL, hNRL, hOutLL,
          hTotLeL, hOut0L, hDL, hLoopEq, hmL⟩
        dsimp only at hOutLL hTotLeL hOut0L hmL
        have hRbLenNat : ctx_l.hs.read_buf_len.toNat = stream.length := by
          rw [hRbLenL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stream.length < 2 ^ 64)]
        by_cases hLt5 : stream.length < 5
        · sym => fsteps_nogrp; tactic =>
            have hStop := srvFeedLoopPure_stop (certDer := certDer) (st := st_l)
              (privSeed := c0ArrToByteList ctx.cred.priv_seed) (hasOut := decide (outPtr ≠ 0#64))
              (outCap := outCap.toNat) (outAcc := outAcc) (Or.inl hLt5)
            rw [hLoopEq] at hStop
            exact feed_exit_of_stop hStop hRbCapL hPresL hRbLenL hTkL hOutLL hDL hVtL hMatchL hmL
        have hGe5 : 5 ≤ stream.length := by omega
        by_cases hSt5 : ctx_l.srv_state = 5#32
        · sym => fsteps_nogrp; tactic =>
            have hStop := srvFeedLoopPure_stop (certDer := certDer) (stream := stream)
              (privSeed := c0ArrToByteList ctx.cred.priv_seed) (hasOut := decide (outPtr ≠ 0#64))
              (outCap := outCap.toNat) (outAcc := outAcc) (Or.inr (hMatchL.1 ▸ hSt5))
            rw [hLoopEq] at hStop
            exact feed_exit_of_stop hStop hRbCapL hPresL hRbLenL hTkL hOutLL hDL hVtL hMatchL hmL
        have hSt5Ne : st_l.srvState ≠ 5#32 := by rw [← hMatchL.1]; exact hSt5
        have hU16Br : BytesReadable ro m_l (ctx.hs.read_buf + 3#64)
            [rbBs_l.getD 3 0, rbBs_l.getD 4 0] :=
          bytesReadable_of_two (off := 3) (by omega) (by omega) (Or.inl ⟨_, by fperm hmL⟩)
        sym => fsteps_nogrp; ftactic =>
          rw [wpRoInd]; dsimp only [vals, Arg.val]; rw [hPresL.1]
          refine ⟨_, _, hU16 _ _ _ _ ⟨rbBs_l.getD 3 0, rbBs_l.getD 4 0, hU16Br, ?_⟩,
            fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
          let rbody := (decodeU16BE ((stream.drop 3).take 2)).getD 0
          have hBeEq : (BitVec.setWidth 64
              (beU16 [rbBs_l.getD 3 0, rbBs_l.getD 4 0] 0)).toNat = rbody := by
            rw [bv_zext_toNat (by decide)]; exact feed_beU16_eq_decode hTkL hGe5
          have hRbodyLt : rbody < 65536 := by
            rw [← hBeEq, bv_zext_toNat (by decide)]; exact (beU16 _ 0).isLt
          have hStep0 : pStep + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) *
              (8 : Val (Ty.bits 64)) = pStep := by simp
          obtain ⟨m_reg, hm_reg, hFreg⟩ := sep_eq_rem_intro_ff (by fperm hmL :
            (region pStep 8 ⋆ (Eq (ctx_l.At ctxPtr) ⋆ Eq (rbBs_l.At ctx.hs.read_buf) ⋆
              SrvWorkMem ctx.hs hsBufBs_l ⋆ TrBufMem ctx.hs.transcript trBuf_l ⋆
              FeedOutAcc outPtr outCap totalOut outAcc ⋆ cell64 outLenPtr 0#64 ⋆ R)) m_l)
          clear hmL
          sym => fstep; fstep; fstep; fstep; fstep; fstep; ftactic =>
            rename_i mS0 hmS0 hDS0
            have hdomS0 := (sep_dom_eq_ro hDL hm_reg hmS0
              (dom_eq_reg_bytes (Int.toBytes_length 8 _))).2
            have hNRS0 : tlsBothNullReserved ro mS0 := tlsBothNullReserved_of_dom_eq hNRL hdomS0
            have hVtS0 : HsAeadVtablesRo ro mS0 ctx_l.hs :=
              ⟨fun h => ⟨hDS0, (hVtL.1 h).2⟩, fun h => ⟨hDS0, (hVtL.2 h).2⟩⟩
            have hmS0All : (Eq (ctx_l.At ctxPtr) ⋆ Eq (rbBs_l.At ctx.hs.read_buf) ⋆
                SrvWorkMem ctx.hs hsBufBs_l ⋆ TrBufMem ctx.hs.transcript trBuf_l ⋆
                FeedOutAcc outPtr outCap totalOut outAcc ⋆
                cell64 outLenPtr 0#64 ⋆ cell64 pStep 0#64 ⋆ R) mS0 := by
              change (cell64 pStep 0#64 ⋆ Eq m_reg) mS0 at hmS0
              have h1 := sep_eq_rem_elim_ff hFreg hmS0; fperm h1
            clear hm_reg hFreg hmS0
            by_cases hBig : 16704 < rbody
            · have hWrNone := srvCtxMatchesPure_wrAead_isNone hMatchL
              let ap32 : BitVec 32 := if ctx_l.hs.write_aead.ctx.aead = 0#64 then 1#32 else 0#32
              sym => fstep; ftactic =>
                refine wp_group1_fb (ts := [i32]) (fun p m' => p = (ap32, ()) ∧ m' = mS0)
                  (fun Jap hJap => ?_) ?_
                · by_cases ha0 : ctx_l.hs.write_aead.ctx.aead = 0#64
                  · sym => fsteps_nogrp; tactic => exact ⟨by simp [ap32, ha0], rfl⟩
                  · sym => fsteps_nogrp; tactic => exact ⟨by simp [ap32, ha0], rfl⟩
                rintro ⟨apv, ⟨⟩⟩ mA ⟨hapv, hmA⟩; injection hapv with hapv; subst hapv hmA
                sym => fstep; ftactic =>
                  refine feed_dst_group_wp (need := 64) hTotLeL (by decide)
                    (fun ho => (hOutCap ho).2.2) ?_
                  sym => fstep; fstep; fstep; ftactic =>
                    rw [hStep0]
                    refine feed_rbody_overflow_wp hFailEmit hEnv.1 hStepNN hOutCap hGe5 hSt5Ne
                      hBig hRbCapL hRbLenL hTkL hPresL hMatchL ?_ hOutLL hTotLeL hDS0 hVtS0 hNRS0
                      hLoopEq hSpec (fun ⟨rv, ⟨⟩⟩ mE ⟨m', hs, hq⟩ => hDone (rv, ()) mE
                        ⟨m', hs, by simp only [wpRoInd, vals, Arg.val]; exact hq⟩) hmS0All
                    dsimp only [ap32]; rw [← hWrNone]
                    by_cases ha0 : ctx_l.hs.write_aead.ctx.aead = 0#64 <;> simp [ha0]
            have hRbodyLe : rbody ≤ 16704 := by omega
            let rlen := 5 + rbody
            let rlenBv :=
              5#64 + BitVec.setWidth 64 (beU16 [rbBs_l.getD 3 0, rbBs_l.getD 4 0] 0)
            have h5AddNat : rlenBv.toNat = rlen := by
              dsimp only [rlenBv]; rw [BitVec.toNat_add, hBeEq,
                show (5#64 : BitVec 64).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega)]
            have hRlenBvEq : rlenBv = BitVec.ofNat 64 rlen := BitVec.eq_of_toNat_eq (by
              rw [h5AddNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rlen < 2 ^ 64)])
            by_cases hShort : stream.length < rlen
            · sym => fsteps_nogrp; tactic =>
                have hSh := srvFeedLoopPure_short (certDer := certDer)
                  (privSeed := c0ArrToByteList ctx.cred.priv_seed)
                  (hasOut := decide (outPtr ≠ 0#64)) (outCap := outCap.toNat) (outAcc := outAcc)
                  hGe5 hSt5Ne (by show ¬ rbody > 16704; omega) hShort
                rw [hLoopEq] at hSh
                exact feed_exit_of_stop hSh hRbCapL hPresL hRbLenL hTkL hOutLL hDS0 hVtS0
                  hMatchL (by dsimp only [FeedOutAcc] at hmS0All ⊢; framecalc using hmS0All)
            have hRle : rlen ≤ stream.length := by omega
            sym => fstep; fstep; fstep; fstep; fstep; fstep; ftactic =>
              refine feed_dst_group_wp (need := 16384) hTotLeL (by decide)
                (fun ho => (hOutCap ho).2.2) ?_
              sym => fsteps_nogrp; ftactic =>
                rw [wpRoInd]; dsimp only [vals, Arg.val]
                rw [hPresL.1, hStep0, show (5 : Val (Ty.bits 64)) + BitVec.setWidth 64
                    (beU16 [rbBs_l.getD 3 0, rbBs_l.getD 4 0] 0) = BitVec.ofNat 64 rlen from
                  hRlenBvEq]
                refine ⟨_, _, hStep _ _ _ _ (feed_step_spec_wrap hEnv hPresL hMatchL hPureL hSt5Ne
                  hVtS0 hNRS0 hRbCapL hStreamLe hTkL rfl rfl hRle hOutLL hTotLeL hStepNN hDS0
                  hmS0All fun ctx' hsBufBs' trBuf' mS hPresS hDS hVtS hMatchS hAddNat hTotS hNRS
                    hmS => ?_), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                let hasStepOut :=
                  decide (outPtr ≠ 0#64) && decide (outAcc.length + 16384 ≤ outCap.toNat)
                let stepRes := srvStepPure st_l certDer (c0ArrToByteList ctx.cred.priv_seed) 1#64
                  (stream.take rlen) hasStepOut
                let tot' := totalOut + BitVec.ofNat 64 stepRes.outBs.length
                let remLen := stream.length - rlen
                have hRbLenS : ctx'.hs.read_buf_len = BitVec.ofNat 64 stream.length :=
                  hPresS.1.2.2.1.trans hRbLenL
                have hSubRem : ctx'.hs.read_buf_len - rlenBv = BitVec.ofNat 64 remLen :=
                  BitVec.eq_of_toNat_eq (by
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                          rw [hRbLenS, h5AddNat, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : stream.length < 2 ^ 64)]; omega)),
                      hRbLenS, h5AddNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : stream.length < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : remLen < 2 ^ 64)])
                obtain ⟨m_rest, hmS_rb, hFrS⟩ := sep_eq_rem_intro_ff (by fperm hmS :
                  ((Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs_l.At ctx.hs.read_buf)) ⋆
                    (SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
                      FeedOutAcc outPtr outCap tot' (outAcc ++ stepRes.outBs) ⋆
                      cell64 outLenPtr 0#64 ⋆ cell64 pStep (BitVec.ofNat 64 stepRes.outBs.length) ⋆
                      R)) mS)
                have hmS_step : (Eq (ctx'.At ctxPtr) ⋆
                    Eq (rbBs_l.At ctx.hs.read_buf) ⋆ Eq m_rest) mS := by fperm hmS_rb
                clear hmS hmS_rb hmS0All
                sym => fstep; fstep; fstep; ftactic =>
                  let CompDone (mC : Mem 64) : Prop :=
                    ∃ rbBs' : List UInt8, rbBs'.length = ctx.hs.read_buf_cap.toNat ∧
                      rbBs'.take remLen = stream.drop rlen ∧ mC.inter ro.mem = ∅ ∧
                      (∀ k, k ∈ mS → k ∈ mC) ∧
                      (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs'.At ctx.hs.read_buf) ⋆ Eq m_rest) mC
                  refine wp_group1_fb (ts := []) (fun _ m' => CompDone m') (fun Jcomp hJcomp => ?_)
                    ?_
                  · by_cases hRem0 : remLen = 0
                    · have hSubZ : (ctx'.hs.read_buf_len - rlenBv).toNat = 0 := by
                        rw [hSubRem, hRem0]; rfl
                      sym => fsteps_nogrp; tactic =>
                        refine ⟨rbBs_l, hRbCapL, ?_, hDS, fun _ h => h, hmS_step⟩
                        rw [hRem0, List.take_zero]; exact (List.drop_eq_nil_iff.mpr (by omega)).symm
                    · have hRemPos : 0 < (ctx'.hs.read_buf_len - rlenBv).toNat := by
                        rw [hSubRem, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : remLen < 2 ^ 64)]; omega
                      sym => fstep; fstep; ftactic =>
                        have hCap' : ctx'.hs.read_buf_cap = ctx.hs.read_buf_cap :=
                          hPresS.1.2.1.trans hPresL.2.1
                        exact feed_compact_loop_wp (hPresS.1.1.trans hPresL.1)
                          (by rw [hCap']; exact hRbCapL) (by rw [hCap']; exact hRbCapMax)
                          hTkL (by omega) hRle rfl (by rw [hCap']; exact hStreamLe)
                          (by rw [← hRlenBvEq]; exact h5AddNat) (by rw [← hRlenBvEq]; exact hSubRem)
                          hDS hmS_step fun mC ⟨rbBs', hRL', hTK', hDC', hDom', hmC'⟩ =>
                            hJcomp () mC ⟨rbBs', by rw [← hCap']; exact hRL', hTK', hDC', hDom',
                              hmC'⟩
                  rintro ⟨⟩ mC ⟨rbBs', hRbLen', hTk', hDC, hdomSC, hmC⟩
                  have hmCAll := sep_eq_rem_elim_ff hFrS (by fperm hmC)
                  obtain ⟨_, hmC_ctx, hFrC⟩ := sep_eq_rem_intro_ff (by fperm hmCAll :
                    (Eq (ctx'.At ctxPtr) ⋆ (Eq (rbBs'.At ctx.hs.read_buf) ⋆
                      SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
                      FeedOutAcc outPtr outCap tot' (outAcc ++ stepRes.outBs) ⋆
                      cell64 outLenPtr 0#64 ⋆ cell64 pStep (BitVec.ofNat 64 stepRes.outBs.length) ⋆
                      R)) mC)
                  clear hmS_step hmC hmCAll
                  sym => fstep; fstep; ftactic =>
                    rename_i mU hmU hDU
                    have hdomCU := (sep_dom_eq_ro hDC hmC_ctx (by fperm hmU)
                      (dom_eq_bytes_bytes (by simp [SSL_SERVER_CTX.toBytes_length]))).2
                    have hmUAll := sep_eq_rem_elim_ff hFrC (by fperm hmU)
                    rw [← hRlenBvEq, hSubRem] at hmUAll; clear hmC_ctx hFrC hmU
                    refine feed_total_out_group_wp hTotS (by fperm hmUAll) ?_
                    have hUnfold := srvFeedLoopPure_step (certDer := certDer)
                      (privSeed := c0ArrToByteList ctx.cred.priv_seed)
                      (hasOut := decide (outPtr ≠ 0#64)) (outCap := outCap.toNat) (outAcc := outAcc)
                      hGe5 hSt5Ne (by show ¬ rbody > 16704; omega) hRle
                    rw [hLoopEq] at hUnfold; dsimp only at hUnfold
                    have hFitOut : outAcc.length + stepRes.outBs.length ≤ outCap.toNat := by
                      dsimp only [stepRes, hasStepOut]; omega
                    have hDropLen : (stream.drop rlen).length = remLen := by rw [List.length_drop]
                    by_cases hrcNeg : stepRes.rc.toInt < 0
                    · have hSlt : BitVec.slt stepRes.rc 0#32 = true := by simp [BitVec.slt, hrcNeg]
                      have hResEq : res0 = ⟨stepRes.rc, stepRes.st, stream.drop rlen,
                          outAcc ++ stepRes.outBs⟩ := by
                        rw [hUnfold, ite_eq_left hFitOut, ite_eq_left hrcNeg]
                      sym => fsteps_nogrp; tactic =>
                        rename_i mE hmE hDE
                        let ctx'' := ctx'.set_hs (ctx'.hs.set_read_buf_len (BitVec.ofNat 64 remLen))
                        have hVtE : HsAeadVtablesRo ro mE ctx''.hs :=
                          ⟨fun h => ⟨hDE, (hVtS.1 h).2⟩, fun h => ⟨hDE, (hVtS.2 h).2⟩⟩
                        simp only [wpRoInd, vals, Arg.val]; rw [hResEq] at hSpec
                        exact feed_pop_done (ctx' := ctx'') hRbLen' (hPresS.1.1.trans hPresL.1)
                          (hPresS.1.2.1.trans hPresL.2.1) (by rw [hDropLen]; rfl)
                          (by rw [hDropLen]; exact hTk')
                          (by rw [List.length_append, hOutLL, hAddNat]) hDE hVtE
                          (srvCtxMatchesPure_set_read_buf_len _ hMatchS) hSpec
                          (by dsimp only [FeedOutAcc] at hmE ⊢; framecalc using hmE)
                    · have hSltF : BitVec.slt stepRes.rc 0#32 = false := by
                        simp [BitVec.slt, hrcNeg]
                      have hLoopNext : srvFeedLoopPure certDer (c0ArrToByteList ctx.cred.priv_seed)
                          (decide (outPtr ≠ 0#64)) outCap.toNat (stream.drop rlen).length stepRes.st
                          (stream.drop rlen) (outAcc ++ stepRes.outBs) = res0 := by
                        rw [hUnfold, ite_eq_left hFitOut, ite_eq_right hrcNeg]
                      sym => fsteps_nogrp; tactic =>
                        exact hRec remLen (tot', ()) mU (by rw [hn]; omega)
                          (feed_step_cont_inv hStreamLe hRle rfl hRbLen' hTk' hPresL hPresS hMatchL
                            hPureL hSt5Ne hOutLL hOut0L hVtS hdomSC hdomCU hDU rfl rfl hMatchS
                            hAddNat hTotS hNRS hrcNeg hLoopNext (by fperm hmUAll))

public theorem bssl_tls13_server_feed_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "fsm_fail_emit" (fsmFailEmitSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU16 : Γ.Has "fsm_u16" (fsmU16Spec ro))
    (hStep : Γ.Has "bssl_tls13_server_step" (bsslTls13ServerStepSpec ro)) :
    ∀ xs m Q X, bsslTls13ServerFeedBytesSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_server_feed_bytes_body xs m Q X := by
  rintro ⟨ctxPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hSpec
  dsimp only [bsslTls13ServerFeedBytesSpec] at hSpec
  by_cases hNull : ctxPtr = 0#64 ∨ outLenPtr = 0#64
  · rw [ite_eq_left hNull] at hSpec; exact feed_null_wp ro Γ Ψ hNull hSpec
  rw [ite_eq_right hNull] at hSpec; rcases hSpec with ⟨ctx, ol0, R0, hm0, hRest⟩
  have hCtxNN : ctxPtr ≠ 0#64 := fun h => hNull (Or.inl h)
  have hLenNN : outLenPtr ≠ 0#64 := fun h => hNull (Or.inr h)
  by_cases hDead : ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32 ∨ ctx.hs.read_buf = 0#64 ∨
      ctx.hs.read_buf_cap.toNat < 5
  · rw [ite_eq_left hDead] at hRest; exact feed_dead_rb_wp ro Γ Ψ hCtxNN hLenNN hm0 hDead hRest
  rw [ite_eq_right hDead] at hRest
  have hd0 : ctx.hs.dead = 0#8 := Classical.not_not.mp (fun h => hDead (Or.inl h))
  have hNe255 : ctx.srv_state ≠ 255#32 := fun h => hDead (Or.inr (Or.inl h))
  have hRbNN : ctx.hs.read_buf ≠ 0#64 := fun h => hDead (Or.inr (Or.inr (Or.inl h)))
  have hRbCap5 : 5 ≤ ctx.hs.read_buf_cap.toNat :=
    Nat.le_of_not_lt (fun h => hDead (Or.inr (Or.inr (Or.inr h))))
  rcases hRest with ⟨st, rbBs, dataBs, certDer, hsBufBs, trBuf, R, ⟨hCtxV, hVtab, hNullRes,
    hStDead, hMatch, hMethRo, hEvpMd, hEvpAead, hHrrRo, hCertL1, hCertL2, hWcap, hHbCap⟩, hRbLen,
    hRbLe, hRbNoWrap, hRbCapMax, hDataLen, hHrrSid, hW16, hOutCap, hSt0, hSt1, hSt4, hBtBound, hm,
    hDataBr, hCertBr, hDisj, hSpec⟩
  by_cases hOv : ctx.hs.read_buf_cap.toNat - ctx.hs.read_buf_len.toNat < dataLen.toNat
  · rw [ite_eq_left hOv] at hSpec
    exact feed_overflow_pre_wp ro Γ Ψ hFailEmit hCtxNN hLenNN hd0 hNe255 hRbNN hRbCap5 hRbLe hOv
      hCtxV hVtab hNullRes hMatch (fun ho => ⟨(hOutCap ho).1, (hOutCap ho).2.1⟩) hDisj hm hSpec
  · rw [ite_eq_right hOv] at hSpec
    exact feed_main_wp ro Γ Ψ hFailEmit hMemcpy hU16 hStep hCtxNN hLenNN hd0 hNe255 hRbCap5 hRbLen
      hRbLe ⟨hCtxV, hMethRo, hEvpMd, hEvpAead, hHrrRo, hRbNN, hRbNoWrap, hRbCapMax, hDataLen,
        hCertL1, hCertL2, hWcap, hW16, hHbCap, hOutCap,
        fun m' hD' => bytesReadableDisj_mono_m hCertBr (fun _ => hD')⟩
      hVtab hNullRes hMatch ⟨hStDead, hMatch.1 ▸ hNe255, rfl, rfl, rfl, rfl, hHrrSid,
        fun h0 => ⟨(hSt0 h0).1, (hSt0 h0).2.1, (hSt0 h0).2.2.1, (hSt0 h0).2.2.2,
          fun c => hBtBound c (Or.inl (hSt0 h0).2.2.2)⟩,
        fun h1 => ⟨(hSt1 h1).1, (hSt1 h1).2.1, (hSt1 h1).2.2.1, (hSt1 h1).2.2.2,
          fun c hmd => by have := hBtBound c hmd; omega⟩, hSt4⟩
      hDataBr hm hDisj (by omega) rfl rfl hSpec

#assert_std3 bssl_tls13_server_feed_bytes_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

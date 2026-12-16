/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_app_recv_record` (`Proofs.Ssl.Tls13Both`)

Modular unified proof covering ALL branches of `bsslTls13AppRecvRecordSpec ro`:
- Dead / not-`DONE` (`-80`).
- Record-open errors (`app_recv_open_err_wp`).
- Inner `Alert (21)` with `abuf[4]` + `bssl_tls13_process_alert` (`app_recv_alert_wp`).
- Inner `ApplicationData (23)` with `hs_buf_len > 0` wipe, empty-record cap, and exact plaintext
  (`app_recv_appdata_wp`).
- Inner `Handshake (22)` for BOTH direct (`hs_buf == 0 ∨ hs_buf_cap == 0`) AND buffered reassembly
  with `completeHsMsgPrefixLen`, `p == 0`, `p > 16384`, shift loop, and `cw_handle_hs_ctrl`
  (`app_recv_handshake_wp`).
- Unknown inner `ctype` (`app_recv_other_ctype_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure Reassembly, Open-Outcome, Shift-Loop, & Stack-Framing Helpers -/

private theorem completeHsMsgPrefixAux_fuel_irrel (bs : List UInt8) :
    ∀ n p f1 f2, bs.length - p = n → n ≤ f1 → n ≤ f2 →
      completeHsMsgPrefixAux f1 bs p = completeHsMsgPrefixAux f2 bs p := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p f1 f2 hn hf1 hf2
    by_cases h4 : p + 4 ≤ bs.length
    · rcases f1 with _ | f1'; · omega
      rcases f2 with _ | f2'; · omega
      simp only [completeHsMsgPrefixAux, h4, ↓reduceIte]
      split
      · exact ih (bs.length - (p + 4 + cwReadU24Nat bs (p + 1))) (by omega) _ f1' f2' rfl
          (by omega) (by omega)
      · rfl
    · cases f1 <;> cases f2 <;> simp [completeHsMsgPrefixAux, h4]

private theorem completeHsMsgPrefixAux_le (bs : List UInt8) :
    ∀ f p, p ≤ bs.length → completeHsMsgPrefixAux f bs p ≤ bs.length := by
  intro f; induction f with
  | zero => intro p hp; exact hp
  | succ f ih =>
    intro p hp; simp only [completeHsMsgPrefixAux]
    split
    · split
      · exact ih _ ‹_›
      · exact hp
    · exact hp

private theorem shift_step_list (combined : List UInt8) (p i : Nat)
    (hp : 0 < p) (hfit : p + i < combined.length) :
    let cur := (combined.drop p).take i ++ combined.drop i
    cur.length = combined.length ∧
    cur[p + i]'(by simp [cur, List.length_take, List.length_drop]; omega) =
      combined[p + i]'hfit ∧
    cur.set i (combined[p + i]'hfit) =
      (combined.drop p).take (i + 1) ++ combined.drop (i + 1) := by
  dsimp only
  have htkL : ((combined.drop p).take i).length = i :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hcurL : ((combined.drop p).take i ++ combined.drop i).length = combined.length := by
    rw [List.length_append, htkL, List.length_drop]; omega
  refine ⟨hcurL, ?_, ?_⟩
  · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
  · rw [List.set_eq_take_append_cons_drop, ite_eq_left (by omega)]
    have htk : ((combined.drop p).take i ++ combined.drop i).take i = (combined.drop p).take i := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdr : ((combined.drop p).take i ++ combined.drop i).drop (i + 1) =
        combined.drop (i + 1) := by
      rw [List.drop_append, htkL, List.drop_of_length_le (by omega), List.nil_append,
        List.drop_drop]; congr 1; omega
    have hsucc : (combined.drop p).take (i + 1) =
        (combined.drop p).take i ++ [combined[p + i]'hfit] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega), List.getElem_drop]
    rw [htk, hdr, hsucc, List.append_assoc]; rfl

private theorem bytesReadable_of_sep_eq_l {ro : RoState} {m mL : Mem 64} {p sPtr : BitVec 64}
    {bs bsS : List UInt8} (hbr : BytesReadable ro m p bs)
    (hro : (bsS.At sPtr).inter ro.mem = ∅) (hm : (Eq m ⋆ Eq (bsS.At sPtr)) mL) :
    BytesReadable ro mL p bs := by
  rcases hbr with ⟨R, hR⟩ | ⟨hd, R_ro, hroM⟩
  · left; exact ⟨R ⋆ Eq (bsS.At sPtr), by have := sep_eq_m_elim hR hm; fperm this⟩
  · right; exact ⟨inter_ro_empty_of_sep_bytes hd hm hro, R_ro, hroM⟩

private theorem ct_pop_region {p : BitVec 64} {v : BitVec 8} {mBase mCur : Mem 64}
    (hm : (Eq mBase ⋆ Eq ((Int.toBytes 1 v.toInt).At p)) mCur) :
    (Eq mBase ⋆ region p 1) mCur :=
  sep_mono_r (fun _ h => ⟨Int.toBytes 1 v.toInt, Int.toBytes_length 1 _, h.symm⟩) hm

private theorem ct_ro_of_init {ro : RoState} {ctPtr : BitVec 64} {ctBs : List UInt8}
    (hl : ctBs.length = 1) (hro : (ctBs.At ctPtr).inter ro.mem = ∅) (v : BitVec 8) :
    ((Int.toBytes 1 v.toInt).At ctPtr).inter ro.mem = ∅ :=
  mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hro k (by simpa [mem_At_iff, hl, Int.toBytes_length] using hk)

private def RNull (ro : RoState) (hsPtr outPtPtr outLenPtr : BitVec 64) (outCap : Nat)
    (m1 : Mem 64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mr => R mr ∧
    (tlsBothNullReserved ro m1 →
      (0#64 : BitVec 64) ∈ ro.mem ∨
      (∃ k < 2752, 0#64 = hsPtr + BitVec.ofNat 64 k) ∨
      (∃ k < outCap, 0#64 = outPtPtr + BitVec.ofNat 64 k) ∨
      (∃ k < 8, 0#64 = outLenPtr + BitVec.ofNat 64 k) ∨
      (0#64 : BitVec 64) ∈ mr)

private theorem sep_to_RNull {ro : RoState} {hsPtr outPtPtr outLenPtr : BitVec 64} {outCap : Nat}
    {hs : SSL_HANDSHAKE} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm : (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m1) :
    (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
      RNull ro hsPtr outPtPtr outLenPtr outCap m1 R) m1 := by
  have h1 : ((Eq (hs.At hsPtr) ⋆ (region outPtPtr outCap ⋆ cell64 outLenPtr 0#64)) ⋆ R) m1 := by
    fperm hm
  rcases sep_iff.mp h1 with ⟨mL, mR, hu1, hd1, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨_, mOC, hu2, _, rfl, hmOC⟩
  rcases sep_iff.mp hmOC with ⟨_, _, hu3, _, ⟨bsO, hlO, rfl⟩, rfl⟩
  have hRNull : RNull ro hsPtr outPtPtr outLenPtr outCap m1 R mR := by
    refine ⟨hR, fun hnr => ?_⟩
    rcases hnr with hm0 | hro0
    · rw [← hu1] at hm0
      rcases ExtHashMap.mem_union_iff.mp hm0 with hL | hR0
      · rw [← hu2] at hL
        rcases ExtHashMap.mem_union_iff.mp hL with hHs | hOC
        · rw [mem_At_iff, SSL_HANDSHAKE.toBytes_length] at hHs; exact Or.inr (Or.inl hHs)
        · rw [← hu3] at hOC
          rcases ExtHashMap.mem_union_iff.mp hOC with hO | hC
          · rw [mem_At_iff, hlO] at hO; exact Or.inr (Or.inr (Or.inl hO))
          · rw [mem_At_iff, Int.toBytes_length] at hC; exact Or.inr (Or.inr (Or.inr (Or.inl hC)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hR0)))
    · exact Or.inl hro0
  have h2 : ((Eq (hs.At hsPtr) ⋆ (region outPtPtr outCap ⋆ cell64 outLenPtr 0#64)) ⋆
      RNull ro hsPtr outPtPtr outLenPtr outCap m1 R) m1 :=
    sep_iff.mpr ⟨mL, mR, hu1, hd1, hmL, hRNull⟩
  fperm h2

private theorem nullReserved_of_RNull {ro : RoState} {hsPtr outPtPtr outLenPtr : BitVec 64}
    {outCap : Nat} {hs1 : SSL_HANDSHAKE} {content : List UInt8} {lenV : BitVec 64}
    {P R : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hnr : tlsBothNullReserved ro m1) (hle : content.length ≤ outCap)
    (hm2 : (Eq (hs1.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆
      region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
      cell64 outLenPtr lenV ⋆ P ⋆ RNull ro hsPtr outPtPtr outLenPtr outCap m1 R) m2) :
    tlsBothNullReserved ro m2 := by
  have h1 : ((Eq (hs1.At hsPtr) ⋆ (Eq (content.At outPtPtr) ⋆
      (region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
        (cell64 outLenPtr lenV ⋆ P)))) ⋆ RNull ro hsPtr outPtPtr outLenPtr outCap m1 R) m2 := by
    fperm hm2
  rcases sep_iff.mp h1 with ⟨mL, mR, hu1, _, hmL, _, hnull⟩
  rcases sep_iff.mp hmL with ⟨_, mB, hu2, _, rfl, hmB⟩
  rcases sep_iff.mp hmB with ⟨_, mC, hu3, _, rfl, hmC⟩
  rcases sep_iff.mp hmC with ⟨_, mD, hu4, _, ⟨bsT, hlT, rfl⟩, hmD⟩
  rcases sep_iff.mp hmD with ⟨_, _, hu5, _, rfl, _⟩
  rcases hnull hnr with hro | hHs | ⟨k, hk, hkeq⟩ | hC | hRm
  · exact Or.inr hro
  · left; rw [← hu1]; apply ExtHashMap.mem_union_iff.mpr; left
    rw [← hu2]; apply ExtHashMap.mem_union_iff.mpr; left
    rw [mem_At_iff, SSL_HANDSHAKE.toBytes_length]; exact hHs
  · left; rw [← hu1]; apply ExtHashMap.mem_union_iff.mpr; left
    rw [← hu2]; apply ExtHashMap.mem_union_iff.mpr; right
    rw [← hu3]; apply ExtHashMap.mem_union_iff.mpr
    by_cases hkc : k < content.length
    · left; rw [mem_At_iff]; exact ⟨k, hkc, hkeq⟩
    · right; rw [← hu4]; apply ExtHashMap.mem_union_iff.mpr; left
      rw [mem_At_iff, hlT]
      refine ⟨k - content.length, by omega, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show content.length + (k - content.length) = k by
        omega]
      exact hkeq
  · left; rw [← hu1]; apply ExtHashMap.mem_union_iff.mpr; left
    rw [← hu2]; apply ExtHashMap.mem_union_iff.mpr; right
    rw [← hu3]; apply ExtHashMap.mem_union_iff.mpr; right
    rw [← hu4]; apply ExtHashMap.mem_union_iff.mpr; right
    rw [← hu5]; apply ExtHashMap.mem_union_iff.mpr; left
    rw [mem_At_iff, Int.toBytes_length]; exact hC
  · left; rw [← hu1]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hRm)

private theorem bv64_zext32_cwU24_lt' (bs : List UInt8) (off : Nat) :
    (BitVec.setWidth 64 (cwReadU24Bv (bs.getD off 0) (bs.getD (off + 1) 0)
      (bs.getD (off + 2) 0))).toNat = cwReadU24Nat bs off ∧
    cwReadU24Nat bs off < 2 ^ 24 := by
  have h1 : (BitVec.setWidth 64 (cwReadU24Bv (bs.getD off 0) (bs.getD (off + 1) 0)
      (bs.getD (off + 2) 0))).toNat = cwReadU24Nat bs off := by
    rw [bv_zext_toNat (by decide : 32 ≤ 64), cwReadU24Bv_toNat]; rfl
  have h2 : cwReadU24Nat bs off < 2 ^ 24 := by
    dsimp only [cwReadU24Nat]
    have ha := (bs.getD off 0).toBitVec.isLt
    have hb := (bs.getD (off + 1) 0).toBitVec.isLt
    have hc := (bs.getD (off + 2) 0).toBitVec.isLt
    dsimp only [UInt8.toNat] at ha hb hc ⊢; omega
  exact ⟨h1, h2⟩

private theorem bsslTls13ProcessAlertSpec_frame_stack {ro : RoState}
    {hsPtr alertPtr alertLen outRecPtr outRecLenPtr : BitVec 64} {allowPlain : BitVec 8}
    {p : BitVec 64} {bs : List UInt8} {m0 mAll : Mem 64} {Q : Post [i32]} {X : XPost}
    (hro : (bs.At p).inter ro.mem = ∅) (hall : (Eq m0 ⋆ Eq (bs.At p)) mAll)
    (hspec : bsslTls13ProcessAlertSpec ro
      (hsPtr, alertPtr, alertLen, outRecPtr, outRecLenPtr, allowPlain, ()) m0 Q X) :
    bsslTls13ProcessAlertSpec ro
      (hsPtr, alertPtr, alertLen, outRecPtr, outRecLenPtr, allowPlain, ()) mAll
      (fun r m' => ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) m' ∧ Q r m1) X := by
  dsimp only [bsslTls13ProcessAlertSpec, withZeroOutLen] at hspec ⊢
  have hInner : ∀ (m1 m1All : Mem 64), (Eq m1 ⋆ Eq (bs.At p)) m1All →
      (if hsPtr = 0#64 ∨ alertPtr = 0#64 then Q (-80#32, ()) m1
       else if alertLen ≠ 2#64 then
         bsslTls13FailEmitSpec ro (hsPtr, 50#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1 Q X
       else
         ∃ level desc : UInt8, BytesReadable ro m1 alertPtr [level, desc] ∧
           if level = 1 then
             if desc = sslAdCloseNotify then Q (0#32, ()) m1
             else if desc ≠ sslAdUserCanceled then
               bsslTls13FailEmitSpec ro
                 (hsPtr, 50#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1 Q X
             else
               ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m1 ∧
                 let cnt' : BitVec 8 := hs.warning_alert_count + 1#8
                 let hs1 := hs.set_warning_alert_count cnt'
                 ∀ m2, (Eq (hs1.At hsPtr) ⋆ R) m2 →
                   if 4 < cnt'.toNat then
                     bsslTls13FailEmitSpec ro
                       (hsPtr, 10#32, outRecPtr, outRecLenPtr, allowPlain, ()) m2 Q X
                   else Q (2#32, ()) m2
           else if level = 2 then
             ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m1 ∧
               let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
               let pad : BitVec 32 := if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
               let hs1 := hs.set_peer_alert_received peerAd
               ∀ m2, (Eq (hs1.At hsPtr) ⋆ R) m2 →
                 bsslTls13FailClosedSpec ro (hsPtr, pad, ()) m2 (fun () m3 => Q (-pad, ()) m3) X
           else
             bsslTls13FailEmitSpec ro
               (hsPtr, 47#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1 Q X) →
      (if hsPtr = 0#64 ∨ alertPtr = 0#64 then
         ∃ m1', (Eq m1' ⋆ Eq (bs.At p)) m1All ∧ Q (-80#32, ()) m1'
       else if alertLen ≠ 2#64 then
         bsslTls13FailEmitSpec ro (hsPtr, 50#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1All
           (fun r m' => ∃ m1', (Eq m1' ⋆ Eq (bs.At p)) m' ∧ Q r m1') X
       else
         ∃ level desc : UInt8, BytesReadable ro m1All alertPtr [level, desc] ∧
           if level = 1 then
             if desc = sslAdCloseNotify then
               ∃ m1', (Eq m1' ⋆ Eq (bs.At p)) m1All ∧ Q (0#32, ()) m1'
             else if desc ≠ sslAdUserCanceled then
               bsslTls13FailEmitSpec ro
                 (hsPtr, 50#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1All
                 (fun r m' => ∃ m1', (Eq m1' ⋆ Eq (bs.At p)) m' ∧ Q r m1') X
             else
               ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m1All ∧
                 let cnt' : BitVec 8 := hs.warning_alert_count + 1#8
                 let hs1 := hs.set_warning_alert_count cnt'
                 ∀ m2, (Eq (hs1.At hsPtr) ⋆ R) m2 →
                   if 4 < cnt'.toNat then
                     bsslTls13FailEmitSpec ro
                       (hsPtr, 10#32, outRecPtr, outRecLenPtr, allowPlain, ()) m2
                       (fun r m' => ∃ m1', (Eq m1' ⋆ Eq (bs.At p)) m' ∧ Q r m1') X
                   else ∃ m1', (Eq m1' ⋆ Eq (bs.At p)) m2 ∧ Q (2#32, ()) m1'
           else if level = 2 then
             ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m1All ∧
               let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
               let pad : BitVec 32 := if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
               let hs1 := hs.set_peer_alert_received peerAd
               ∀ m2, (Eq (hs1.At hsPtr) ⋆ R) m2 →
                 bsslTls13FailClosedSpec ro (hsPtr, pad, ()) m2
                   (fun () m3 => ∃ m1', (Eq m1' ⋆ Eq (bs.At p)) m3 ∧ Q (-pad, ()) m1') X
           else
             bsslTls13FailEmitSpec ro
               (hsPtr, 47#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1All
               (fun r m' => ∃ m1', (Eq m1' ⋆ Eq (bs.At p)) m' ∧ Q r m1') X) := by
    intro m1 m1All hall1 h
    by_cases hnull : hsPtr = 0#64 ∨ alertPtr = 0#64
    · rw [ite_eq_left hnull] at h ⊢; exact ⟨m1, hall1, h⟩
    · rw [ite_eq_right hnull] at h ⊢
      by_cases hl2 : alertLen ≠ 2#64
      · rw [ite_eq_left hl2] at h ⊢; exact bsslTls13FailEmitSpec_frame_stack hro hall1 h
      · rw [ite_eq_right hl2] at h ⊢
        rcases h with ⟨level, desc, hbr, hcases⟩
        refine ⟨level, desc, bytesReadable_of_sep_eq_l hbr hro hall1, ?_⟩
        by_cases hlv1 : level = 1
        · rw [ite_eq_left hlv1] at hcases ⊢
          by_cases hcn : desc = sslAdCloseNotify
          · rw [ite_eq_left hcn] at hcases ⊢; exact ⟨m1, hall1, hcases⟩
          · rw [ite_eq_right hcn] at hcases ⊢
            by_cases huc : desc ≠ sslAdUserCanceled
            · rw [ite_eq_left huc] at hcases ⊢
              exact bsslTls13FailEmitSpec_frame_stack hro hall1 hcases
            · rw [ite_eq_right huc] at hcases ⊢
              rcases hcases with ⟨hs, R, hm1, hcont⟩
              refine ⟨hs, R ⋆ Eq (bs.At p), by have := sep_eq_m_elim hm1 hall1; fperm this,
                fun m2 hm2 => ?_⟩
              have hsp2 : ((Eq ((hs.set_warning_alert_count
                  (hs.warning_alert_count + 1#8)).At hsPtr) ⋆ R) ⋆ Eq (bs.At p)) m2 := by
                fperm hm2
              rcases sep_iff.mp hsp2 with ⟨m20, _, hu2, hd2, hm20, rfl⟩
              have hall2 : (Eq m20 ⋆ Eq (bs.At p)) m2 := sep_iff.mpr ⟨m20, _, hu2, hd2, rfl, rfl⟩
              have h2 := hcont m20 hm20
              by_cases hovf : 4 < (hs.warning_alert_count + 1#8).toNat
              · rw [ite_eq_left hovf] at h2 ⊢
                exact bsslTls13FailEmitSpec_frame_stack hro hall2 h2
              · rw [ite_eq_right hovf] at h2 ⊢; exact ⟨m20, hall2, h2⟩
        · rw [ite_eq_right hlv1] at hcases ⊢
          by_cases hlv2 : level = 2
          · rw [ite_eq_left hlv2] at hcases ⊢
            rcases hcases with ⟨hs, R, hm1, hcont⟩
            refine ⟨hs, R ⋆ Eq (bs.At p), by have := sep_eq_m_elim hm1 hall1; fperm this,
              fun m2 hm2 => ?_⟩
            have hsp2 : ((Eq ((hs.set_peer_alert_received
                (if desc ≠ 0 then desc.toBitVec else 1#8)).At hsPtr) ⋆ R) ⋆ Eq (bs.At p)) m2 := by
              fperm hm2
            rcases sep_iff.mp hsp2 with ⟨m20, _, hu2, hd2, hm20, rfl⟩
            exact bsslTls13FailClosedSpec_frame_stack hro
              (sep_iff.mpr ⟨m20, _, hu2, hd2, rfl, rfl⟩) (hcont m20 hm20)
          · rw [ite_eq_right hlv2] at hcases ⊢
            exact bsslTls13FailEmitSpec_frame_stack hro hall1 hcases
  by_cases hol0 : outRecLenPtr = 0#64
  · rw [ite_eq_left hol0] at hspec ⊢; exact hInner m0 mAll hall hspec
  · rw [ite_eq_right hol0] at hspec ⊢
    rcases hspec with ⟨R_l, hm0, hcont⟩
    refine ⟨R_l ⋆ Eq (bs.At p), by have := sep_eq_m_elim hm0 hall; fperm this, fun m1 hm1 => ?_⟩
    have hsp1 : ((cell64 outRecLenPtr 0#64 ⋆ R_l) ⋆ Eq (bs.At p)) m1 := by fperm hm1
    rcases sep_iff.mp hsp1 with ⟨m10, _, hu1, hd1, hm10, rfl⟩
    exact hInner m10 m1 (sep_iff.mpr ⟨m10, _, hu1, hd1, rfl, rfl⟩) (hcont m10 hm10)

/-! ## 2. Shared Open-Record Success Helper -/

private theorem bv8_add1_trunc_r (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x + 1#32) = x + 1#8 := by
  bv_omega

private theorem fail_emit_change_X {ro : RoState} {a : Tup Val [i64, i32, i64, i64, i8]}
    {m : Mem 64} {Q : Post [i32]} {X X' : XPost} (h : bsslTls13FailEmitSpec ro a m Q X) :
    bsslTls13FailEmitSpec ro a m Q X' := by
  dsimp only [bsslTls13FailEmitSpec, bsslTls13FailClosedSpec] at h ⊢; exact h

private theorem process_alert_change_X {ro : RoState} {a : Tup Val [i64, i64, i64, i64, i64, i8]}
    {m : Mem 64} {Q : Post [i32]} {X X' : XPost} (h : bsslTls13ProcessAlertSpec ro a m Q X) :
    bsslTls13ProcessAlertSpec ro a m Q X' := by
  dsimp only [bsslTls13ProcessAlertSpec, withZeroOutLen, bsslTls13FailEmitSpec,
    bsslTls13FailClosedSpec] at h ⊢
  exact h

private theorem handle_hs_ctrl_change_X {ro : RoState} {a : Tup Val [i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i32]} {X X' : XPost} (h : cwHandleHsCtrlSpec ro a m Q X) :
    cwHandleHsCtrlSpec ro a m Q X' := by
  dsimp only [cwHandleHsCtrlSpec, bsslTls13SendKeyUpdateSpec, bsslTls13FailEmitSpec, cwFailSpec,
    bsslTls13RotateTrafficKeySpec, bsslTls13FailClosedSpec] at h ⊢
  exact h

private theorem region_len_lt_two_pow_64 {p q : BitVec 64} {n : Nat} {hs : SSL_HANDSHAKE}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (hs.At p) ⋆ region q n ⋆ R) m) :
    n < 2 ^ 64 := by
  exact Classical.byContradiction fun hge => by
    have hle : 2 ^ 64 ≤ n := Nat.le_of_not_lt hge
    rcases sep_iff.mp hm with ⟨m1, _, _, _, h1, _⟩
    rcases sep_iff.mp h1 with ⟨_, _, _, hd, rfl, ⟨bs, hbsL, hmQ⟩⟩
    have hp1 : p ∈ hs.toBytes.At p := by
      rw [mem_At_iff]; exact ⟨0, by rw [SSL_HANDSHAKE.toBytes_length]; decide, by simp⟩
    have hp2 : p ∈ bs.At q := by
      rw [mem_At_iff]
      refine ⟨(p - q).toNat, by omega, ?_⟩
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    exact mem_inter_empty_iff.mp hd p hp1 (hmQ ▸ hp2)

private theorem app_recv_open_ok_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {hsPtr recPtr recLen outPtPtr outLenPtr ctPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {b0 b1 b2 b3 b4 : UInt8} {rest content : List UInt8} {ctype : UInt8}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {outCap : Nat}
    {R R_open : Mem 64 → Prop} {m1 mCt : Mem 64} {Q' : Post [i32]} {X' : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hrecGe5 : ¬ (recLen.toNat < 5 ∨ recPtr = 0#64))
    (hrecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hbr1 : BytesReadable ro m1 recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest))
    (hwireEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hver : b1 = 0x03 ∧ b2 = 0x03)
    (hwireMax : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen))
    (hptrOk : hsPtr + 296#64 ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      hs.read_aead.ctx.aead ≠ 0#64 ∧ hs.read_aead.seq + 1#64 ≠ 0#64)
    (hctNe0 : ctPtr ≠ 0#64) (hwireGe16 : ¬ (b3.toNat * 256 + b4.toNat < 16))
    (hinv : SslAeadCtxInv ro hs.read_aead c keys (UInt64.ofBitVec hs.read_aead.seq))
    (hdisj1 : m1.inter ro.mem = ∅) (hvt : EvpAeadVtableRo ro hs.read_aead.ctx.aead)
    (hmOpen : (Eq (hs.At hsPtr) ⋆ Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆
      R_open) m1)
    (houtLe : content.length ≤ outCap)
    (hm1 : (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m1)
    (hctRo0 : ((Int.toBytes 1 (0#8).toInt).At ctPtr).inter ro.mem = ∅)
    (hmCt : (Eq m1 ⋆ bytes ctPtr (Int.toBytes 1 (0#8).toInt)) mCt)
    (hok : bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ctype)
    (hk : ∀ m2,
      (Eq ((hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))).At hsPtr) ⋆
        Eq (content.At outPtPtr) ⋆
        region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
        cell (t := i8) ctPtr ctype.toBitVec ⋆ R) m2 →
      wpRoInd ro Γ Ψ Q' X' (k (1#64, ())) m2) :
    wpRoInd ro Γ Ψ Q' X'
      (.call "bssl_tls_open_record" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        (Arg.var (hsPtr + 296#64), Arg.var recPtr, Arg.var recLen, Arg.var outPtPtr,
          Arg.var outLenPtr, Arg.var (ctPtr + BitVec.signExtend 64 (0 : BitVec 32)), ()) k) mCt
    := by
  have hdisjCt : mCt.inter ro.mem = ∅ := inter_ro_empty_of_sep_bytes hdisj1 hmCt hctRo0
  have hbrCt : BytesReadable ro mCt recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest) :=
    bytesReadable_of_sep_eq_l hbr1 hctRo0 hmCt
  refine wpRoInd_call_m hOpen ?_
  dsimp only [vals, Arg.val, bsslTlsOpenRecordSpec]
  rw [bv64_add_sext0, ite_eq_right hrecGe5]
  refine ⟨b0 :: b1 :: b2 :: b3 :: b4 :: rest, hrecL, hbrCt, ?_⟩
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by simp [hver.1, hver.2]),
    ite_eq_right hwireMax, ite_eq_right (by simp [hptrOk.1, hptrOk.2.1, hptrOk.2.2.1, hctNe0])]
  have hmOpenCt : (Eq (hs.At hsPtr) ⋆ Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆
      (R_open ⋆ Eq ((Int.toBytes 1 (0#8).toInt).At ctPtr))) mCt := by
    have := sep_eq_m_elim hmOpen hmCt; fperm this
  have hfRaOpen := sep_slice_focus hsPtr hs.toBytes 2752 296 608
    (Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆
      (R_open ⋆ Eq ((Int.toBytes 1 (0#8).toInt).At ctPtr))) mCt
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hmOpenCt)
  rw [SSL_HANDSHAKE.slice_read_aead] at hfRaOpen
  refine ⟨hs.read_aead, _,
    by simpa [show (BitVec.ofNat 64 296 : BitVec 64) = 296#64 from rfl] using hfRaOpen, ?_⟩
  rw [ite_eq_right (by simp [hptrOk.2.2.2.1, hptrOk.2.2.2.2]), ite_eq_right hwireGe16]
  refine ⟨c, keys, _, hinv, hdisjCt, hvt,
    by simpa [show (BitVec.ofNat 64 296 : BitVec 64) = 296#64 from rfl] using
      (by fperm hfRaOpen : (Eq (hs.read_aead.At (hsPtr + BitVec.ofNat 64 296)) ⋆
        Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ _) mCt), ?_⟩
  rw [hok]
  have hctLenLt := bsslOpenOutcome_ok_len_lt hok
  have houtCapLt : outCap < 2 ^ 64 := region_len_lt_two_pow_64 (by fperm hm1)
  have hspOut : region outPtPtr outCap =
      (region outPtPtr content.length ⋆
        region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)) := by
    conv => lhs; rw [show outCap = content.length + (outCap - content.length) by omega]
    exact region_split (by omega)
  have hmCt1 : (Eq (hs.At hsPtr) ⋆ region outPtPtr content.length ⋆
      region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
      region outLenPtr 8 ⋆ region ctPtr 1 ⋆ R) mCt := by
    have s1 := sep_eq_m_elim hm1 hmCt
    rw [hspOut] at s1
    have r1 := cell64_to_region_sep (by fperm s1 : (cell64 outLenPtr 0#64 ⋆ _) mCt)
    have r2 := eq_At_to_region_sep (p := ctPtr) (n := 1) (Int.toBytes_length 1 _) (by fperm r1)
    fperm r2
  have hfRa := sep_slice_focus hsPtr hs.toBytes 2752 296 608
    (region outPtPtr content.length ⋆
      region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
      region outLenPtr 8 ⋆ region ctPtr 1 ⋆ R) mCt
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hmCt1)
  rw [SSL_HANDSHAKE.slice_read_aead] at hfRa
  refine ⟨Eq ((hs.toBytes.drop (296 + 608)).At (hsPtr + 296#64 + 608#64)) ⋆
      Eq ((hs.toBytes.take 296).At hsPtr) ⋆
      region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆ R,
    by simpa [show (BitVec.ofNat 64 296 : BitVec 64) = 296#64 from rfl] using
      (by fperm hfRa : (Eq (hs.read_aead.At (hsPtr + BitVec.ofNat 64 296)) ⋆
        region outPtPtr content.length ⋆ region outLenPtr 8 ⋆ region ctPtr 1 ⋆ _) mCt),
    fun m2 hm2 => ?_⟩
  have hrHs := sep_slice_repack hsPtr hs.toBytes
    (hs.read_aead.set_seq (hs.read_aead.seq + 1#64)).toBytes
    (hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))).toBytes
    2752 296 608
    (Eq (content.At outPtPtr) ⋆
      region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
      cell (t := i8) ctPtr ctype.toBitVec ⋆ R) m2
    (SSL_HANDSHAKE.toBytes_length hs) (SSL_AEAD_CTX.toBytes_length _) (by decide) (by decide)
    (SSL_HANDSHAKE.set_read_aead_toBytes _ _)
    (by simpa [show (BitVec.ofNat 64 296 : BitVec 64) = 296#64 from rfl] using
      (by fperm hm2 : (Eq ((hs.read_aead.set_seq (hs.read_aead.seq + 1#64)).At
        (hsPtr + 296#64)) ⋆ _) m2))
  exact hk m2 (by fperm hrHs)

/-! ## 3. Branch A: `bssl_tls_open_record` Failure (`orc < 0`) -/

private theorem open_spec_change_X {ro : RoState} {a : Tup Val [i64, i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X X' : XPost} (h : bsslTlsOpenRecordSpec ro a m Q X) :
    bsslTlsOpenRecordSpec ro a m Q X' := h

private theorem app_recv_open_err_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    {hsPtr recPtr recLen outPtPtr outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {R0 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost} {al : UInt8}
    (hd0 : hs.dead = 0#8) (hst14 : hs.state = 14#32) (halPos : 0 < al.toNat)
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hopen : ∀ (ctPtr : BitVec 64) (ctBs : List UInt8) (mCtAll mCt : Mem 64),
      ctBs.length = 1 → (ctBs.At ctPtr).inter ro.mem = ∅ →
      (Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆ bytes ctPtr ctBs) mCtAll →
      (Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆ bytes ctPtr (Int.toBytes 1 (0#8).toInt)) mCt →
      bsslTlsOpenRecordSpec ro
        (hsPtr + 296#64, recPtr, recLen, outPtPtr, outLenPtr, ctPtr, ()) mCt
        (fun r m2 => r = (-BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat), ()) ∧ m2 = mCt) X)
    (hfemit : bsslTls13FailEmitSpec ro
      (hsPtr, BitVec.ofNat 32 al.toNat, outPtPtr, outLenPtr, 0#8, ())
      (Mem.storeInt m outLenPtr 8 (0#64).toInt) Q X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
  clear hm0
  unfold Func.wpRoInd bssl_tls13_app_recv_record_body
  sym => fsteps_nogrp; ftactic =>
    rename_i ctPtr ctBs _ hctL hctRo mCtAll hmCtAll _ _ _ _ mCt hmCt
    have hctRo0 := ct_ro_of_init hctL hctRo 0#8
    refine wpRoInd_call_post hOpen
      (open_spec_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1)
        (by dsimp only [vals, Arg.val]
            rw [bv64_add_sext0, show (296 : BitVec 64) = 296#64 from rfl]
            exact hopen ctPtr ctBs mCtAll mCt hctL hctRo hmCtAll hmCt))
      fun r m2 h => ?_
    rcases h with ⟨hr, hm2⟩
    subst hr; subst hm2
    have hneg : BitVec.slt (-BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat)) 0#64 = true := by
      have hal : al.toNat < 256 := al.toBitVec.isLt
      have h1 : (BitVec.ofNat 32 al.toNat).toNat = al.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat)).toNat = al.toNat := by
        rw [bv_zext_toNat (by decide : 32 ≤ 64), h1]
      have hnegNat : (-BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat)).toNat =
          2 ^ 64 - al.toNat := by
        rw [BitVec.toNat_neg, h2]; omega
      simp only [BitVec.slt, BitVec.toInt, hnegNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
        decide_eq_true_eq]
      omega
    have halEq : BitVec.setWidth 32 (-(-BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat))) =
        BitVec.ofNat 32 al.toNat := by
      rw [BitVec.neg_neg]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, bv_zext_toNat (by decide : 32 ≤ 64), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := al.toBitVec.isLt; dsimp [UInt8.toNat] at *; omega)]
    sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_call_post hEmit
        (fail_emit_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1)
          (by dsimp only [vals, Arg.val]; rw [halEq]
              exact bsslTls13FailEmitSpec_frame_stack hctRo0 hmCt hfemit))
        fun r m' h => ?_
      rcases h with ⟨mOut, hmOut, hQ'⟩
      sym => fsteps_nogrp; ftactic =>
        refine ⟨mOut, ct_pop_region hmOut, ?_⟩
        sym => fsteps_nogrp

/-! ## 4. Branch B: Inner `Alert (21)` -/

private theorem alert_build_process_spec {ro : RoState}
    {hsPtr outPtPtr outLenPtr ctPtr abPtr : BitVec 64} {hs1 : SSL_HANDSHAKE}
    {content abBs : List UInt8} {outCap : Nat} {R : Mem 64 → Prop} {mZ : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hhsNe : hsPtr ≠ 0#64) (habNe : abPtr ≠ 0#64) (holNe : outLenPtr ≠ 0#64)
    (hlenLt : content.length < 2 ^ 64) (habL : abBs.length = 4)
    (habTake : content.length = 2 → abBs.take 2 = content)
    (hctRo : ((Int.toBytes 1 ssl3RtAlert.toBitVec.toInt).At ctPtr).inter ro.mem = ∅)
    (habRo : (abBs.At abPtr).inter ro.mem = ∅)
    (hmZ : (Eq (hs1.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
      region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
      cell64 outLenPtr 0#64 ⋆ cell (t := i8) ctPtr ssl3RtAlert.toBitVec ⋆
      Eq (abBs.At abPtr) ⋆ R) mZ)
    (hpost : ∀ m2, (Eq (hs1.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
      region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
      cell64 outLenPtr 0#64 ⋆ R) m2 →
      if content.length ≠ 2 then
        bsslTls13FailEmitSpec ro (hsPtr, 50#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
      else
        let level := content.getD 0 0
        let desc := content.getD 1 0
        if level = 1 then
          if desc = sslAdCloseNotify then Q (0#32, ()) m2
          else if desc ≠ sslAdUserCanceled then
            bsslTls13FailEmitSpec ro (hsPtr, 50#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
          else
            let cnt' : BitVec 8 := hs1.warning_alert_count + 1#8
            let hs2 := hs1.set_warning_alert_count cnt'
            ∀ m3, (Eq (hs2.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
              region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
              cell64 outLenPtr 0#64 ⋆ R) m3 →
              if 4 < cnt'.toNat then
                bsslTls13FailEmitSpec ro (hsPtr, 10#32, outPtPtr, outLenPtr, 0#8, ()) m3 Q X
              else Q (2#32, ()) m3
        else if level = 2 then
          let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
          let pad : BitVec 32 := if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
          let hs2 := hs1.set_peer_alert_received peerAd
          ∀ m3, (Eq (hs2.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
            region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
            cell64 outLenPtr 0#64 ⋆ R) m3 →
            bsslTls13FailClosedSpec ro (hsPtr, pad, ()) m3 (fun () m4 => Q (-pad, ()) m4) X
        else
          bsslTls13FailEmitSpec ro (hsPtr, 47#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X) :
    bsslTls13ProcessAlertSpec ro
      (hsPtr, abPtr, BitVec.ofNat 64 content.length, outPtPtr, outLenPtr, 0#8, ()) mZ
      (fun r m' => ∃ m1, (Eq m1 ⋆ Eq ((Int.toBytes 1 ssl3RtAlert.toBitVec.toInt).At ctPtr)) m' ∧
        ∃ m2, (Eq m2 ⋆ Eq (abBs.At abPtr)) m1 ∧ Q r m2) X := by
  let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
  have hspCt : ((Eq (hs1.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
      outTail ⋆ cell64 outLenPtr 0#64 ⋆ Eq (abBs.At abPtr) ⋆ R) ⋆
      Eq ((Int.toBytes 1 ssl3RtAlert.toBitVec.toInt).At ctPtr)) mZ := by
    dsimp only [cell] at hmZ; fperm hmZ
  rcases sep_iff.mp hspCt with ⟨mNoCt, _, huC, hdC, hmNoCt, rfl⟩
  have hallC : (Eq mNoCt ⋆ Eq ((Int.toBytes 1 ssl3RtAlert.toBitVec.toInt).At ctPtr)) mZ :=
    sep_iff.mpr ⟨mNoCt, _, huC, hdC, rfl, rfl⟩
  have hpaNoCt : bsslTls13ProcessAlertSpec ro
      (hsPtr, abPtr, BitVec.ofNat 64 content.length, outPtPtr, outLenPtr, 0#8, ()) mNoCt
      (fun r mA => ∃ mB, (Eq mB ⋆ Eq (abBs.At abPtr)) mA ∧ Q r mB) X := by
    dsimp only [bsslTls13ProcessAlertSpec, withZeroOutLen]
    rw [ite_eq_right holNe]
    refine ⟨Eq (hs1.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆ outTail ⋆
        Eq (abBs.At abPtr) ⋆ R,
      cell64_to_region_sep (by fperm hmNoCt : (cell64 outLenPtr 0#64 ⋆ _) mNoCt),
      fun m1 hm1 => ?_⟩
    rw [ite_eq_right (by simp [hhsNe, habNe])]
    have hspAb : ((Eq (hs1.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
        outTail ⋆ cell64 outLenPtr 0#64 ⋆ R) ⋆ Eq (abBs.At abPtr)) m1 := by fperm hm1
    rcases sep_iff.mp hspAb with ⟨mBase, _, huA, hdA, hmBase, rfl⟩
    have hallA : (Eq mBase ⋆ Eq (abBs.At abPtr)) m1 := sep_iff.mpr ⟨mBase, _, huA, hdA, rfl, rfl⟩
    have hp := hpost mBase hmBase
    by_cases hl2 : content.length ≠ 2
    · rw [ite_eq_left hl2] at hp
      have hbvNe : BitVec.ofNat 64 content.length ≠ 2#64 := by
        intro h; apply hl2; have := congrArg BitVec.toNat h
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt] at this
      rw [ite_eq_left hbvNe]
      exact bsslTls13FailEmitSpec_frame_stack habRo hallA hp
    · rw [ite_eq_right hl2] at hp
      have hlEq2 : content.length = 2 := Classical.not_not.mp hl2
      rw [ite_eq_right (by simp [hlEq2])]
      have hbrAb : BytesReadable ro m1 abPtr [content.getD 0 0, content.getD 1 0] := by
        have htk := habTake hlEq2
        have hct2 : content = [content.getD 0 0, content.getD 1 0] := by
          rcases content with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlEq2 ⊢
        have hbr4 : BytesReadable ro m1 abPtr abBs := bytesReadable_of_sep (by fperm hm1)
        have hsub := bytesReadable_subslice hbr4 (off := 0) (n := 2) (by omega) (by omega)
        rw [BitVec.add_zero, List.drop_zero, htk] at hsub
        rwa [hct2] at hsub
      refine ⟨content.getD 0 0, content.getD 1 0, hbrAb, ?_⟩
      by_cases hlv1 : content.getD 0 0 = 1
      · rw [ite_eq_left hlv1] at hp ⊢
        by_cases hcn : content.getD 1 0 = sslAdCloseNotify
        · rw [ite_eq_left hcn] at hp ⊢; exact ⟨mBase, hallA, hp⟩
        · rw [ite_eq_right hcn] at hp ⊢
          by_cases huc : content.getD 1 0 ≠ sslAdUserCanceled
          · rw [ite_eq_left huc] at hp ⊢; exact bsslTls13FailEmitSpec_frame_stack habRo hallA hp
          · rw [ite_eq_right huc] at hp ⊢
            refine ⟨hs1, Eq ((List.replicate content.length 0).At outPtPtr) ⋆ outTail ⋆
              cell64 outLenPtr 0#64 ⋆ R ⋆ Eq (abBs.At abPtr), by fperm hm1, fun m3 hm3 => ?_⟩
            have hsp3 : ((Eq ((hs1.set_warning_alert_count
                (hs1.warning_alert_count + 1#8)).At hsPtr) ⋆
                Eq ((List.replicate content.length 0).At outPtPtr) ⋆ outTail ⋆
                cell64 outLenPtr 0#64 ⋆ R) ⋆ Eq (abBs.At abPtr)) m3 := by fperm hm3
            rcases sep_iff.mp hsp3 with ⟨m30, _, hu3, hd3, hm30, rfl⟩
            have hall3 : (Eq m30 ⋆ Eq (abBs.At abPtr)) m3 :=
              sep_iff.mpr ⟨m30, _, hu3, hd3, rfl, rfl⟩
            have h3 := hp m30 hm30
            by_cases hovf : 4 < (hs1.warning_alert_count + 1#8).toNat
            · rw [ite_eq_left hovf] at h3 ⊢; exact bsslTls13FailEmitSpec_frame_stack habRo hall3 h3
            · rw [ite_eq_right hovf] at h3 ⊢; exact ⟨m30, hall3, h3⟩
      · rw [ite_eq_right hlv1] at hp ⊢
        by_cases hlv2 : content.getD 0 0 = 2
        · rw [ite_eq_left hlv2] at hp ⊢
          refine ⟨hs1, Eq ((List.replicate content.length 0).At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ R ⋆ Eq (abBs.At abPtr), by fperm hm1, fun m3 hm3 => ?_⟩
          have hsp3 : ((Eq ((hs1.set_peer_alert_received
              (if content.getD 1 0 ≠ 0 then (content.getD 1 0).toBitVec else 1#8)).At hsPtr) ⋆
              Eq ((List.replicate content.length 0).At outPtPtr) ⋆ outTail ⋆
              cell64 outLenPtr 0#64 ⋆ R) ⋆ Eq (abBs.At abPtr)) m3 := by fperm hm3
          rcases sep_iff.mp hsp3 with ⟨m30, _, hu3, hd3, hm30, rfl⟩
          exact bsslTls13FailClosedSpec_frame_stack habRo
            (sep_iff.mpr ⟨m30, _, hu3, hd3, rfl, rfl⟩) (hp m30 hm30)
        · rw [ite_eq_right hlv2] at hp ⊢
          exact bsslTls13FailEmitSpec_frame_stack habRo hallA hp
  exact bsslTls13ProcessAlertSpec_frame_stack hctRo hallC hpaNoCt

private theorem app_recv_alert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    {hsPtr recPtr recLen outPtPtr outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {b0 b1 b2 b3 b4 : UInt8} {rest content : List UInt8}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {outCap : Nat}
    {R0 R R_open : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : hs.dead = 0#8) (hst14 : hs.state = 14#32)
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hrecGe5 : ¬ (recLen.toNat < 5 ∨ recPtr = 0#64))
    (hrecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hwireEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hver : b1 = 0x03 ∧ b2 = 0x03)
    (hwireMax : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen))
    (hptrOk : hsPtr + 296#64 ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      hs.read_aead.ctx.aead ≠ 0#64 ∧ hs.read_aead.seq + 1#64 ≠ 0#64)
    (hwireGe16 : ¬ (b3.toNat * 256 + b4.toNat < 16))
    (hinv : SslAeadCtxInv ro hs.read_aead c keys (UInt64.ofBitVec hs.read_aead.seq))
    (hvt : EvpAeadVtableRo ro hs.read_aead.ctx.aead)
    (hok : bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ssl3RtAlert)
    (houtLe : content.length ≤ outCap) (hhsNe : hsPtr ≠ 0#64)
    (hbr1 : BytesReadable ro (Mem.storeInt m outLenPtr 8 (0#64).toInt) recPtr
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest))
    (hnr1 : tlsBothNullReserved ro (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hdisj1 : (Mem.storeInt m outLenPtr 8 (0#64).toInt).inter ro.mem = ∅)
    (hmOpen : (Eq (hs.At hsPtr) ⋆ Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hm1' : (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hpost :
      let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
      let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
      ∀ m2, (Eq (hs1.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
        outTail ⋆ cell64 outLenPtr 0#64 ⋆ R) m2 →
        if content.length ≠ 2 then
          bsslTls13FailEmitSpec ro (hsPtr, 50#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
        else
          let level := content.getD 0 0
          let desc := content.getD 1 0
          if level = 1 then
            if desc = sslAdCloseNotify then Q (0#32, ()) m2
            else if desc ≠ sslAdUserCanceled then
              bsslTls13FailEmitSpec ro (hsPtr, 50#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
            else
              let cnt' : BitVec 8 := hs1.warning_alert_count + 1#8
              let hs2 := hs1.set_warning_alert_count cnt'
              ∀ m3, (Eq (hs2.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
                outTail ⋆ cell64 outLenPtr 0#64 ⋆ R) m3 →
                if 4 < cnt'.toNat then
                  bsslTls13FailEmitSpec ro (hsPtr, 10#32, outPtPtr, outLenPtr, 0#8, ()) m3 Q X
                else Q (2#32, ()) m3
          else if level = 2 then
            let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
            let pad : BitVec 32 := if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
            let hs2 := hs1.set_peer_alert_received peerAd
            ∀ m3, (Eq (hs2.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
              outTail ⋆ cell64 outLenPtr 0#64 ⋆ R) m3 →
              bsslTls13FailClosedSpec ro (hsPtr, pad, ()) m3 (fun () m4 => Q (-pad, ()) m4) X
          else
            bsslTls13FailEmitSpec ro (hsPtr, 47#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
  clear hm0
  have hposLen : 0 < content.length := bsslOpenOutcome_ok_alert_ne_empty hok (Or.inl rfl)
  have hlenLt := bsslOpenOutcome_ok_len_lt hok
  unfold Func.wpRoInd bssl_tls13_app_recv_record_body
  sym => fsteps_nogrp; ftactic =>
    rename_i ctPtr ctBs _ hctL hctRo _ hmCtAll _ _ _ _ _ _ _ _
    have hmCt := ‹(Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆
      bytes ctPtr (Int.toBytes 1 (0#8).toInt)) _›
    have hctNe0 : ctPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr1 hctRo hmCtAll
    have hctRo0 := ct_ro_of_init hctL hctRo 0#8
    have hctRo21 := ct_ro_of_init hctL hctRo ssl3RtAlert.toBitVec
    have hm1Null := sep_to_RNull (ro := ro) hm1'
    refine app_recv_open_ok_call hOpen hrecGe5 hrecL hbr1 hwireEq hver hwireMax hptrOk hctNe0
      hwireGe16 hinv hdisj1 hvt hmOpen houtLe hm1Null hctRo0 hmCt hok fun m2 hm2 => ?_
    have hnr2 : tlsBothNullReserved ro m2 := nullReserved_of_RNull hnr1 houtLe (by fperm hm2)
    have hm2Plain : (Eq ((hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))).At
        hsPtr) ⋆ Eq (content.At outPtPtr) ⋆
        region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
        cell (t := i8) ctPtr ssl3RtAlert.toBitVec ⋆ R) m2 := sep_mono_r (fun _ h => h.1) hm2
    clear hm1' hm1Null hmOpen hmCtAll hmCt hm2
    let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
    let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
    rw [show ssl3RtAlert.toBitVec = 21#8 from rfl] at hm2Plain
    have hposBv : 0#64 < BitVec.ofNat 64 content.length := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]; omega
    by_cases hle4 : content.length ≤ 4
    · have hle4Bv : ¬ (4#64 < BitVec.ofNat 64 content.length) := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]; omega
      sym => fsteps_nogrp; ftactic =>
        rename_i abPtr abBs _ habL habRo _ hmAbAll _ _ mAb hmAb _
        have habNe0 : abPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr2 habRo hmAbAll
        have habRo4 : ∀ bs4 : List UInt8, bs4.length = 4 → (bs4.At abPtr).inter ro.mem = ∅ :=
          fun bs4 hl4 => mem_inter_empty_iff.mpr fun k hk =>
            mem_inter_empty_iff.mp habRo k (by simpa [mem_At_iff, habL, hl4] using hk)
        have hmAb' : (Eq (hs1.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
            cell (t := i8) ctPtr ssl3RtAlert.toBitVec ⋆
            Eq ((Int.toBytes 4 (0#32).toInt).At abPtr) ⋆ R) mAb := by
          rw [show (21#8 : BitVec 8) = ssl3RtAlert.toBitVec from rfl] at hm2Plain
          have := sep_eq_m_elim hm2Plain hmAb; fperm this
        refine wpRoInd_call_m hMemcpy ?_
        dsimp only [vals, Arg.val, bsslMemcpyU8Spec]
        right; right
        have hspAb : Eq ((Int.toBytes 4 (0#32).toInt).At abPtr) =
            (Eq (((Int.toBytes 4 (0#32).toInt).take content.length).At abPtr) ⋆
              Eq (((Int.toBytes 4 (0#32).toInt).drop content.length).At
                (abPtr + BitVec.ofNat 64 content.length))) := by
          conv => lhs; rw [← List.take_append_drop content.length (Int.toBytes 4 (0#32).toInt)]
          rw [Mem.At_append_sep _ _ abPtr (by simp [Int.toBytes_length]; omega),
            List.length_take_of_le (by rw [Int.toBytes_length 4 (0#32).toInt]; exact hle4)]
        have hregAb : (region abPtr content.length ⋆
            (Eq (((Int.toBytes 4 (0#32).toInt).drop content.length).At
              (abPtr + BitVec.ofNat 64 content.length)) ⋆
              Eq (hs1.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
              cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
              cell (t := i8) ctPtr ssl3RtAlert.toBitVec ⋆ R)) mAb := by
          rw [hspAb] at hmAb'
          have r1 := eq_At_to_region_sep (p := abPtr) (n := content.length)
            (List.length_take_of_le (by rw [Int.toBytes_length 4 (0#32).toInt]; exact hle4))
            (by fperm hmAb')
          fperm r1
        refine ⟨content, _, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt],
          by rw [bv64_add_sext0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]; exact hregAb,
          Or.inl fun mr hmr =>
            ⟨Eq (((Int.toBytes 4 (0#32).toInt).drop content.length).At
                (abPtr + BitVec.ofNat 64 content.length)) ⋆
              Eq (hs1.At hsPtr) ⋆ outTail ⋆
              cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
              cell (t := i8) ctPtr ssl3RtAlert.toBitVec ⋆ R, by fperm hmr⟩,
          fun mC hmC => ?_⟩
        let abNew := content ++ (Int.toBytes 4 (0#32).toInt).drop content.length
        have habNewL : abNew.length = 4 := by
          simp only [abNew, List.length_append, List.length_drop, Int.toBytes_length]; omega
        have hmC' : (Eq (hs1.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
            cell (t := i8) ctPtr ssl3RtAlert.toBitVec ⋆ Eq (abNew.At abPtr) ⋆ R) mC := by
          rw [show Eq (abNew.At abPtr) = (Eq (content.At abPtr) ⋆
              Eq (((Int.toBytes 4 (0#32).toInt).drop content.length).At
                (abPtr + BitVec.ofNat 64 content.length))) from
            Mem.At_append_sep _ _ abPtr (by simp [Int.toBytes_length]; omega)]
          rw [bv64_add_sext0] at hmC; fperm hmC
        clear hmAb hmAb' hmC
        sym => fsteps_nogrp; ftactic =>
          refine wpRoInd_call_m hMemzero ?_
          dsimp only [vals, Arg.val, bsslMemzeroU8Spec]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
          refine ⟨_, eq_At_to_region_sep (p := outPtPtr) (n := content.length) rfl (by fperm hmC'),
            fun mZ0 hmZ0 => ?_⟩
          clear hmC'
          sym => fsteps_nogrp; ftactic =>
            rename_i mZ hmZ
            have hpa := alert_build_process_spec hhsNe habNe0 hptrOk.2.2.1 hlenLt habNewL
              (fun h2 => by simp [abNew, h2])
              hctRo21 (habRo4 abNew habNewL) (by fperm hmZ) hpost
            refine wpRoInd_call_post hAlert
              (process_alert_change_X
                (X' := fun f cs xs => (X f cs xs ⋆ region ctPtr 1) ⋆ region abPtr 4)
                (by dsimp only [vals, Arg.val]; rw [bv64_add_sext0]; exact hpa))
              fun r m' h => ?_
            rcases h with ⟨m1, hm1C, m2, hm2A, hQ'⟩
            have hcomb : ((Eq m2 ⋆ region ctPtr 1) ⋆ region abPtr 4) m' := by
              have h1 : (Eq m2 ⋆ Eq (abNew.At abPtr) ⋆
                  Eq ((Int.toBytes 1 ssl3RtAlert.toBitVec.toInt).At ctPtr)) m' := by
                have := sep_eq_m_elim hm2A hm1C; fperm this
              have h2 := eq_At_to_region_sep (p := abPtr) (n := 4) habNewL (by fperm h1)
              have h3 := eq_At_to_region_sep (p := ctPtr) (n := 1) (Int.toBytes_length 1 _)
                (by fperm h2)
              fperm h3
            rcases sep_iff.mp hcomb with ⟨mA, mAbR, huA, hdA, hmA, hAbR⟩
            sym => fsteps_nogrp; ftactic =>
              refine ⟨mA, sep_iff.mpr ⟨mA, mAbR, huA, hdA, rfl, hAbR⟩, ?_⟩
              sym => fsteps_nogrp; ftactic =>
                refine ⟨m2, hmA, ?_⟩
                sym => fsteps_nogrp
    · have hgt4Bv : 4#64 < BitVec.ofNat 64 content.length := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]; omega
      sym => fsteps_nogrp; ftactic =>
        rename_i abPtr abBs _ habL habRo _ hmAbAll _ _ mAb hmAb _ _ _ _
        have habNe0 : abPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr2 habRo hmAbAll
        have habRo4 : ∀ bs4 : List UInt8, bs4.length = 4 → (bs4.At abPtr).inter ro.mem = ∅ :=
          fun bs4 hl4 => mem_inter_empty_iff.mpr fun k hk =>
            mem_inter_empty_iff.mp habRo k (by simpa [mem_At_iff, habL, hl4] using hk)
        have hmAb' : (Eq (hs1.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
            cell (t := i8) ctPtr ssl3RtAlert.toBitVec ⋆
            Eq ((Int.toBytes 4 (0#32).toInt).At abPtr) ⋆ R) mAb := by
          rw [show (21#8 : BitVec 8) = ssl3RtAlert.toBitVec from rfl] at hm2Plain
          have := sep_eq_m_elim hm2Plain hmAb; fperm this
        refine wpRoInd_call_m hMemzero ?_
        dsimp only [vals, Arg.val, bsslMemzeroU8Spec]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
        refine ⟨_, eq_At_to_region_sep (p := outPtPtr) (n := content.length) rfl (by fperm hmAb'),
          fun mZ0 hmZ0 => ?_⟩
        clear hmAb hmAb'
        sym => fsteps_nogrp; ftactic =>
          rename_i mZ hmZ
          have hpa := alert_build_process_spec hhsNe habNe0 hptrOk.2.2.1 hlenLt
            (Int.toBytes_length 4 _) (fun h2 => by omega)
            hctRo21 (habRo4 _ (Int.toBytes_length 4 _)) (by fperm hmZ) hpost
          refine wpRoInd_call_post hAlert
            (process_alert_change_X
              (X' := fun f cs xs => (X f cs xs ⋆ region ctPtr 1) ⋆ region abPtr 4)
              (by dsimp only [vals, Arg.val]; rw [bv64_add_sext0]; exact hpa))
            fun r m' h => ?_
          rcases h with ⟨m1, hm1C, m2, hm2A, hQ'⟩
          have hcomb : ((Eq m2 ⋆ region ctPtr 1) ⋆ region abPtr 4) m' := by
            have h1 : (Eq m2 ⋆ Eq ((Int.toBytes 4 (0#32).toInt).At abPtr) ⋆
                Eq ((Int.toBytes 1 ssl3RtAlert.toBitVec.toInt).At ctPtr)) m' := by
              have := sep_eq_m_elim hm2A hm1C; fperm this
            have h2 := eq_At_to_region_sep (p := abPtr) (n := 4) (Int.toBytes_length 4 _)
              (by fperm h1)
            have h3 := eq_At_to_region_sep (p := ctPtr) (n := 1) (Int.toBytes_length 1 _)
              (by fperm h2)
            fperm h3
          rcases sep_iff.mp hcomb with ⟨mA, mAbR, huA, hdA, hmA, hAbR⟩
          sym => fsteps_nogrp; ftactic =>
            refine ⟨mA, sep_iff.mpr ⟨mA, mAbR, huA, hdA, rfl, hAbR⟩, ?_⟩
            sym => fsteps_nogrp; ftactic =>
              refine ⟨m2, hmA, ?_⟩
              sym => fsteps_nogrp

/-! ## 5. Branch C: Inner `ApplicationData (23)` -/

private theorem app_recv_appdata_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {hsPtr recPtr recLen outPtPtr outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {b0 b1 b2 b3 b4 : UInt8} {rest content : List UInt8}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {outCap : Nat}
    {R0 R R_open : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : hs.dead = 0#8) (hst14 : hs.state = 14#32)
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hrecGe5 : ¬ (recLen.toNat < 5 ∨ recPtr = 0#64))
    (hrecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hwireEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hver : b1 = 0x03 ∧ b2 = 0x03)
    (hwireMax : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen))
    (hptrOk : hsPtr + 296#64 ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      hs.read_aead.ctx.aead ≠ 0#64 ∧ hs.read_aead.seq + 1#64 ≠ 0#64)
    (hwireGe16 : ¬ (b3.toNat * 256 + b4.toNat < 16))
    (hinv : SslAeadCtxInv ro hs.read_aead c keys (UInt64.ofBitVec hs.read_aead.seq))
    (hvt : EvpAeadVtableRo ro hs.read_aead.ctx.aead)
    (hok : bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ssl3RtApplicationData)
    (houtLe : content.length ≤ outCap)
    (hbr1 : BytesReadable ro (Mem.storeInt m outLenPtr 8 (0#64).toInt) recPtr
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest))
    (hnr1 : tlsBothNullReserved ro (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hdisj1 : (Mem.storeInt m outLenPtr 8 (0#64).toInt).inter ro.mem = ∅)
    (hmOpen : (Eq (hs.At hsPtr) ⋆ Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hm1' : (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hpost :
      let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
      let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
      if hs.hs_buf_len ≠ 0#64 then
        ∀ m2, (Eq (hs1.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆ outTail ⋆
          cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆ R) m2 →
          bsslTls13FailEmitSpec ro (hsPtr, 10#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
      else if content.isEmpty then
        let cnt' : BitVec 8 := hs1.empty_record_count + 1#8
        let hs2 := hs1.set_empty_record_count cnt'
        ∀ m2, (Eq (hs2.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m2 →
          if 32 < cnt'.toNat then
            bsslTls13FailEmitSpec ro (hsPtr, 10#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
          else Q (1#32, ()) m2
      else
        let hs2 := ((hs1.set_empty_record_count 0#8).set_warning_alert_count
          0#8).set_key_update_count 0#32
        ∀ m2, (Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
          cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆ R) m2 → Q (1#32, ()) m2) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
  clear hm0
  have hlenLt := bsslOpenOutcome_ok_len_lt hok
  unfold Func.wpRoInd bssl_tls13_app_recv_record_body
  sym => fsteps_nogrp; ftactic =>
    rename_i ctPtr ctBs _ hctL hctRo _ hmCtAll _ _ _ _ _ _ _ _
    have hmCt := ‹(Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆
      bytes ctPtr (Int.toBytes 1 (0#8).toInt)) _›
    have hctNe0 : ctPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr1 hctRo hmCtAll
    have hctRo0 := ct_ro_of_init hctL hctRo 0#8
    have hctRo23 := ct_ro_of_init hctL hctRo ssl3RtApplicationData.toBitVec
    refine app_recv_open_ok_call hOpen hrecGe5 hrecL hbr1 hwireEq hver hwireMax hptrOk hctNe0
      hwireGe16 hinv hdisj1 hvt hmOpen houtLe hm1' hctRo0 hmCt hok fun m2 hm2 => ?_
    clear hm1' hmOpen hmCtAll hmCt
    let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
    let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
    rw [show ssl3RtApplicationData.toBitVec = 23#8 from rfl] at hm2
    by_cases hbufNz : hs.hs_buf_len ≠ 0#64
    · rw [ite_eq_left hbufNz] at hpost
      have hgt0 : 0#64 < hs1.hs_buf_len := by
        rw [BitVec.lt_def, show (0#64 : BitVec 64).toNat = 0 from rfl]
        have : hs.hs_buf_len.toNat ≠ 0 := fun h => hbufNz (BitVec.eq_of_toNat_eq h)
        change 0 < hs.hs_buf_len.toNat; omega
      sym => fsteps_nogrp; ftactic =>
        refine wpRoInd_call_m hMemzero ?_
        dsimp only [vals, Arg.val, bsslMemzeroU8Spec]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
        refine ⟨_, eq_At_to_region_sep (p := outPtPtr) (n := content.length) rfl (by fperm hm2),
          fun mZ hmZ => ?_⟩
        have hsp : ((Eq (hs1.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At outPtPtr) ⋆
            outTail ⋆ cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆ R) ⋆
            Eq ((Int.toBytes 1 ssl3RtApplicationData.toBitVec.toInt).At ctPtr)) mZ := by
          dsimp only [cell] at hmZ; fperm hmZ
        rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
        sym => fsteps_nogrp; ftactic =>
          have hfe := bsslTls13FailEmitSpec_frame_stack hctRo23
            (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩) (hpost mBase hmBase)
          refine wpRoInd_call_post hEmit
            (fail_emit_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1) hfe)
            fun r m' h => ?_
          rcases h with ⟨mOut, hmOut, hQ'⟩
          sym => fsteps_nogrp; ftactic =>
            refine ⟨mOut, ct_pop_region hmOut, ?_⟩; sym => fsteps_nogrp
    · rw [ite_eq_right hbufNz] at hpost
      have hbuf0 : hs1.hs_buf_len = 0#64 := Classical.not_not.mp hbufNz
      by_cases hempty : content.isEmpty
      · rw [ite_eq_left hempty] at hpost
        have hlen0 : content.length = 0 := by cases content <;> simp at hempty ⊢
        have hnil : content = [] := List.eq_nil_of_length_eq_zero hlen0
        have hm2Reg : (Eq (hs1.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
            cell (t := i8) ctPtr 23#8 ⋆ R) m2 := by
          rw [hnil] at hm2
          have h1 : Eq (([] : List UInt8).At outPtPtr) = emp := by
            funext mx; apply propext; rw [emp_iff, list_At_nil_eq_empty]; exact eq_comm
          simpa [h1, sep_emp, BitVec.add_zero] using (by fperm hm2 : (Eq (hs1.At hsPtr) ⋆
            Eq (([] : List UInt8).At outPtPtr) ⋆ region (outPtPtr + 0#64) outCap ⋆
            cell64 outLenPtr 0#64 ⋆ cell (t := i8) ctPtr 23#8 ⋆ R) m2)
        clear hm2
        have hadd : (hs1.empty_record_count + 1#8).toNat =
            (hs1.empty_record_count.toNat + 1) % 256 := by
          rw [BitVec.toNat_add]; rfl
        have h32 : (32 : BitVec 32).toNat = 32 := rfl
        by_cases hovf : 32 < (hs1.empty_record_count + 1#8).toNat
        · sym => fsteps_nogrp; all_goals ftactic =>
            first
            | (rename_i m3 hm3
               rw [bv8_add1_trunc_r] at hm3
               have hsp : ((Eq ((hs1.set_empty_record_count
                   (hs1.empty_record_count + 1#8)).At hsPtr) ⋆
                   region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) ⋆
                   Eq ((Int.toBytes 1 ssl3RtApplicationData.toBitVec.toInt).At ctPtr)) m3 := by
                 dsimp only [cell] at hm3; fperm hm3
               rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
               have hp3 := hpost mBase hmBase; rw [ite_eq_left hovf] at hp3
               have hfe := bsslTls13FailEmitSpec_frame_stack hctRo23
                 (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩) hp3
               refine wpRoInd_call_post hEmit
                 (fail_emit_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1) hfe)
                 fun r m' h => ?_
               rcases h with ⟨mOut, hmOut, hQ'⟩
               sym => fsteps_nogrp; ftactic =>
                 refine ⟨mOut, ct_pop_region hmOut, ?_⟩; sym => fsteps_nogrp)
            | (exfalso; omega)
        · sym => fsteps_nogrp; all_goals ftactic =>
            first
            | (exfalso; omega)
            | (rename_i m3 hm3
               rw [bv8_add1_trunc_r] at hm3
               have hsp : ((Eq ((hs1.set_empty_record_count
                   (hs1.empty_record_count + 1#8)).At hsPtr) ⋆
                   region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) ⋆
                   Eq ((Int.toBytes 1 ssl3RtApplicationData.toBitVec.toInt).At ctPtr)) m3 := by
                 dsimp only [cell] at hm3; fperm hm3
               rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
               have hp3 := hpost mBase hmBase; rw [ite_eq_right hovf] at hp3
               refine ⟨mBase, ct_pop_region (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩), ?_⟩
               sym => fsteps_nogrp)
      · rw [ite_eq_right hempty] at hpost
        have hlenNe0 : BitVec.ofNat 64 content.length ≠ 0#64 := by
          intro h; apply hempty
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt] at ht
          cases content <;> simp at ht ⊢
        sym => fsteps_nogrp; ftactic =>
          rename_i m3 hm3
          obtain ⟨mBase, hmPop, hmBase⟩ := stackalloc_reclaim
            (cell8_to_region_sep (by fperm hm3 : (cell (t := i8) ctPtr 23#8 ⋆ _) m3))
          refine ⟨mBase, hmPop, ?_⟩
          sym => fsteps_nogrp; tactic => fperm hmBase

/-! ## 6. Branch D: Inner `Handshake (22)` (Buffered Reassembly & Direct Dispatch) -/

set_option maxHeartbeats 600000 in
private theorem app_recv_handshake_buf_early_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    {hsPtr recPtr recLen outPtPtr outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {b0 b1 b2 b3 b4 : UInt8} {rest content hsBufPfx : List UInt8}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {outCap : Nat}
    {R0 R_open R_hb : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : hs.dead = 0#8) (hst14 : hs.state = 14#32)
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hrecGe5 : ¬ (recLen.toNat < 5 ∨ recPtr = 0#64))
    (hrecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hwireEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hver : b1 = 0x03 ∧ b2 = 0x03)
    (hwireMax : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen))
    (hptrOk : hsPtr + 296#64 ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      hs.read_aead.ctx.aead ≠ 0#64 ∧ hs.read_aead.seq + 1#64 ≠ 0#64)
    (hwireGe16 : ¬ (b3.toNat * 256 + b4.toNat < 16))
    (hinv : SslAeadCtxInv ro hs.read_aead c keys (UInt64.ofBitVec hs.read_aead.seq))
    (hvt : EvpAeadVtableRo ro hs.read_aead.ctx.aead)
    (hok : bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ssl3RtHandshake)
    (houtLe : content.length ≤ outCap)
    (hhbNe : hs.hs_buf ≠ 0#64) (hcapNe : hs.hs_buf_cap ≠ 0#64)
    (hbr1 : BytesReadable ro (Mem.storeInt m outLenPtr 8 (0#64).toInt) recPtr
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest))
    (hnr1 : tlsBothNullReserved ro (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hdisj1 : (Mem.storeInt m outLenPtr 8 (0#64).toInt).inter ro.mem = ∅)
    (hmOpen : (Eq (hs.At hsPtr) ⋆ Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hpfxL : hsBufPfx.length = hs.hs_buf_len.toNat)
    (hlenLeCap : hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat)
    (hcapMax : hs.hs_buf_cap.toNat + 2 ^ 24 + 4 < 2 ^ 64)
    (hm1Hb : (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
      Eq (hsBufPfx.At hs.hs_buf) ⋆
      region (hs.hs_buf + hs.hs_buf_len) (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆
      R_hb) (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hearly : hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < content.length ∨
      completeHsMsgPrefixLen (hsBufPfx ++ content) = 0 ∨
      16384 < completeHsMsgPrefixLen (hsBufPfx ++ content))
    (hbufBody :
      let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
      let hs2 := (hs1.set_empty_record_count 0#8).set_warning_alert_count 0#8
      let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
      if hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < content.length then
        ∀ m2, (Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
          cell64 outLenPtr 0#64 ⋆ Eq (hsBufPfx.At hs.hs_buf) ⋆
          region (hs.hs_buf + hs.hs_buf_len) (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆
          R_hb) m2 →
          bsslTls13FailEmitSpec ro (hsPtr, 47#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
      else
        let combined := hsBufPfx ++ content
        let p := completeHsMsgPrefixLen combined
        let hsBufFree := hs.hs_buf_cap.toNat - combined.length
        if p = 0 then
          let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 combined.length)
          ∀ m2, (Eq (hs3.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
            region (hs.hs_buf + BitVec.ofNat 64 combined.length) hsBufFree ⋆ R_hb) m2 →
            Q (2#32, ()) m2
        else if 16384 < p then
          let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 combined.length)
          ∀ m2, (Eq (hs3.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
            region (hs.hs_buf + BitVec.ofNat 64 combined.length) hsBufFree ⋆ R_hb) m2 →
            bsslTls13FailEmitSpec ro (hsPtr, 47#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
        else True) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
  clear hm0
  have hlenLt := bsslOpenOutcome_ok_len_lt hok
  unfold Func.wpRoInd bssl_tls13_app_recv_record_body
  sym => fsteps_nogrp; ftactic =>
    rename_i ctPtr ctBs _ hctL hctRo _ hmCtAll _ _ _ _ _ _ _ _
    have hmCt := ‹(Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆
      bytes ctPtr (Int.toBytes 1 (0#8).toInt)) _›
    have hctNe0 : ctPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr1 hctRo hmCtAll
    have hctRo0 := ct_ro_of_init hctL hctRo 0#8
    have hctRo22 := ct_ro_of_init hctL hctRo ssl3RtHandshake.toBitVec
    let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
    let hs2 := (hs1.set_empty_record_count 0#8).set_warning_alert_count 0#8
    let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
    refine app_recv_open_ok_call hOpen hrecGe5 hrecL hbr1 hwireEq hver hwireMax hptrOk hctNe0
      hwireGe16 hinv hdisj1 hvt hmOpen houtLe
      (R := Eq (hsBufPfx.At hs.hs_buf) ⋆
        region (hs.hs_buf + hs.hs_buf_len) (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆ R_hb)
      (by fperm hm1Hb) hctRo0 hmCt hok fun m2 hm2 => ?_
    clear hm1Hb hmOpen hmCtAll hmCt
    rw [show ssl3RtHandshake.toBitVec = 22#8 from rfl] at hm2
    have hcapPos : 0#64 < hs2.hs_buf_cap := by
      rw [BitVec.lt_def, show (0#64 : BitVec 64).toNat = 0 from rfl]
      have : hs.hs_buf_cap.toNat ≠ 0 := fun h => hcapNe (BitVec.eq_of_toNat_eq h)
      change 0 < hs.hs_buf_cap.toNat; omega
    have hsubNat : (hs2.hs_buf_cap - hs2.hs_buf_len).toNat =
        hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat := by
      change (hs.hs_buf_cap - hs.hs_buf_len).toNat = _
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hlenLeCap)]
    by_cases hovf : hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < content.length
    · rw [ite_eq_left hovf] at hbufBody
      have hovfBv : hs2.hs_buf_cap - hs2.hs_buf_len < BitVec.ofNat 64 content.length := by
        rw [BitVec.lt_def, hsubNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]; exact hovf
      sym => fsteps_nogrp; ftactic =>
        rename_i m3 hm3 _ _
        have hsp : ((Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ Eq (hsBufPfx.At hs.hs_buf) ⋆
            region (hs.hs_buf + hs.hs_buf_len) (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆
            R_hb) ⋆ Eq ((Int.toBytes 1 ssl3RtHandshake.toBitVec.toInt).At ctPtr)) m3 := by
          dsimp only [cell] at hm3; fperm hm3
        rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
        have hfe := bsslTls13FailEmitSpec_frame_stack hctRo22
          (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩) (hbufBody mBase hmBase)
        refine wpRoInd_call_post hEmit
          (fail_emit_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1) hfe)
          fun r m' h => ?_
        rcases h with ⟨mOut, hmOut, hQ'⟩
        sym => fsteps_nogrp; ftactic =>
          refine ⟨mOut, ct_pop_region hmOut, ?_⟩; sym => fsteps_nogrp
    · rw [ite_eq_right hovf] at hbufBody
      have hearly' : completeHsMsgPrefixLen (hsBufPfx ++ content) = 0 ∨
          16384 < completeHsMsgPrefixLen (hsBufPfx ++ content) :=
        hearly.resolve_left hovf
      have hfitBv : ¬ (hs2.hs_buf_cap - hs2.hs_buf_len < BitVec.ofNat 64 content.length) := by
        rw [BitVec.lt_def, hsubNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]; exact hovf
      let combined := hsBufPfx ++ content
      have hcombL : combined.length = hs.hs_buf_len.toNat + content.length := by
        simp [combined, hpfxL]
      have hcombLeCap : combined.length ≤ hs.hs_buf_cap.toNat := by omega
      sym => fsteps_nogrp; ftactic =>
        rename_i m3 hm3 _ _
        refine wpRoInd_call_m hMemcpy ?_
        dsimp only [vals, Arg.val, bsslMemcpyU8Spec]
        right; right
        have hspFree : region (hs.hs_buf + hs.hs_buf_len)
            (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) =
            (region (hs.hs_buf + hs.hs_buf_len) content.length ⋆
              region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                (hs.hs_buf_cap.toNat - combined.length)) := by
          have h1 := region_split (a := hs.hs_buf + hs.hs_buf_len) (n1 := content.length)
            (n2 := hs.hs_buf_cap.toNat - combined.length) (by omega)
          rw [show content.length + (hs.hs_buf_cap.toNat - combined.length) =
              hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat by omega] at h1
          have hadd : hs.hs_buf + hs.hs_buf_len + BitVec.ofNat 64 content.length =
              hs.hs_buf + BitVec.ofNat 64 combined.length := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hlenLt, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
          rwa [hadd] at h1
        have hm3' : (region (hs.hs_buf + hs.hs_buf_len) content.length ⋆
            (region (hs.hs_buf + BitVec.ofNat 64 combined.length)
              (hs.hs_buf_cap.toNat - combined.length) ⋆
              Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
              cell64 outLenPtr 0#64 ⋆ Eq (hsBufPfx.At hs.hs_buf) ⋆
              cell (t := i8) ctPtr 22#8 ⋆ R_hb)) m3 := by
          rw [hspFree] at hm3; fperm hm3
        refine ⟨content, _, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt],
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]; exact hm3',
          Or.inl fun mr hmr =>
            ⟨region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                (hs.hs_buf_cap.toNat - combined.length) ⋆
              Eq (hs2.At hsPtr) ⋆ outTail ⋆ cell64 outLenPtr 0#64 ⋆
              Eq (hsBufPfx.At hs.hs_buf) ⋆ cell (t := i8) ctPtr 22#8 ⋆ R_hb,
              by fperm hmr⟩,
          fun m4 hm4 => ?_⟩
        have hcombAt : Eq (combined.At hs.hs_buf) =
            (Eq (hsBufPfx.At hs.hs_buf) ⋆ Eq (content.At (hs.hs_buf + hs.hs_buf_len))) := by
          have h := Mem.At_append_sep hsBufPfx content hs.hs_buf (by omega)
          rw [hpfxL, show BitVec.ofNat 64 hs.hs_buf_len.toNat = hs.hs_buf_len from
            BitVec.eq_of_toNat_eq (by simp)] at h
          exact h
        have hm4' : (Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
            region (hs.hs_buf + BitVec.ofNat 64 combined.length)
              (hs.hs_buf_cap.toNat - combined.length) ⋆
            cell (t := i8) ctPtr 22#8 ⋆ R_hb) m4 := by
          rw [hcombAt]; fperm hm4
        clear hm2 hm3 hm3' hm4
        have hcombBv : hs2.hs_buf_len + BitVec.ofNat 64 content.length =
            BitVec.ofNat 64 combined.length := by
          change hs.hs_buf_len + BitVec.ofNat 64 content.length = BitVec.ofNat 64 combined.length
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlenLt, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
        sym => fsteps_nogrp; ftactic =>
          rename_i m5 hm5
          let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 combined.length)
          have hhs3Len : hs3.hs_buf_len.toNat = combined.length := by
            change (BitVec.ofNat 64 combined.length).toNat = combined.length
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hm5' : (Eq (hs3.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
              cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
              region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                (hs.hs_buf_cap.toNat - combined.length) ⋆
              cell (t := i8) ctPtr 22#8 ⋆ R_hb) m5 := by
            rw [hcombBv] at hm5; fperm hm5
          clear hm4' hm5
          let pRes := completeHsMsgPrefixLen combined
          have hpResDef : pRes = completeHsMsgPrefixLen (hsBufPfx ++ content) := rfl
          have hpResLe : pRes ≤ combined.length :=
            completeHsMsgPrefixAux_le combined combined.length 0 (Nat.zero_le _)
          have hDoneScan : ∀ pBv : BitVec 64, pBv.toNat = pRes → J (pBv, ()) m5 := by
            intro pBv hpEq
            refine hJ (pBv, ()) m5 ?_
            have hpBvEq : pBv = BitVec.ofNat 64 pRes := BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hpEq)
            rcases hearly' with hp0 | hpBig
            · rw [ite_eq_left hp0] at hbufBody
              have hp0' : pRes = 0 := hp0
              have hpZ : pBv = 0#64 := by rw [hpBvEq, hp0']
              obtain ⟨mBase, hmPop, hmBase⟩ := stackalloc_reclaim
                (cell8_to_region_sep (by fperm hm5' : (cell (t := i8) ctPtr 22#8 ⋆ _) m5))
              have hQ2 := hbufBody mBase (by fperm hmBase)
              sym => fsteps_nogrp; ftactic =>
                refine ⟨mBase, hmPop, ?_⟩
                first | exact hQ2 | (sym => fsteps_nogrp; tactic => exact hQ2)
            · have hpBig' : 16384 < pRes := hpBig
              have hp0 : completeHsMsgPrefixLen (hsBufPfx ++ content) ≠ 0 := by omega
              rw [ite_eq_right hp0, ite_eq_left hpBig] at hbufBody
              have hpNz : pBv ≠ 0#64 := fun h => hp0 (by
                have := congrArg BitVec.toNat h; simp at this; omega)
              have hpBigBv : 16384#64 < pBv := by
                rw [BitVec.lt_def, show (16384#64 : BitVec 64).toNat = 16384 from rfl]; omega
              have hsp : ((Eq (hs3.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
                  cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
                  region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                    (hs.hs_buf_cap.toNat - combined.length) ⋆ R_hb) ⋆
                  Eq ((Int.toBytes 1 ssl3RtHandshake.toBitVec.toInt).At ctPtr)) m5 := by
                dsimp only [cell] at hm5'; fperm hm5'
              rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
              sym => fsteps_nogrp; ftactic =>
                have hfe := bsslTls13FailEmitSpec_frame_stack hctRo22
                  (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩) (hbufBody mBase hmBase)
                refine wpRoInd_call_post hEmit
                  (fail_emit_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1) hfe)
                  fun r m' h => ?_
                rcases h with ⟨mOut, hmOut, hQ'⟩
                sym => fsteps_nogrp; ftactic =>
                  refine ⟨mOut, ct_pop_region hmOut, ?_⟩
                  sym => fsteps_nogrp
          clear hJ
          let InvScan : Tup Val [i64] → Mem 64 → Prop := fun (pBv, ()) mS =>
            pBv.toNat ≤ combined.length ∧ mS = m5 ∧
            completeHsMsgPrefixAux (combined.length - pBv.toNat) combined pBv.toNat = pRes
          refine wpRoInd_loop_inv InvScan (fun (pBv, ()) _ => combined.length - pBv.toNat)
            (fun Jscan hJscan => ?_) (fun Jscan (pBv, ()) mS hInvS hIHS => ?_)
          · sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, rfl, rfl⟩
          · rcases hInvS with ⟨hpLe, rfl, hpAux⟩
            dsimp only [Blocks.get_here]
            have hbr5 : BytesReadable ro m5 hs.hs_buf combined :=
              bytesReadable_of_sep (by fperm hm5')
            have h4' : (4 : BitVec 64).toNat = 4 := rfl
            by_cases h4 : pBv.toNat + 4 ≤ combined.length
            · have hfuel : combined.length - pBv.toNat =
                  (combined.length - pBv.toNat - 1) + 1 := by omega
              rw [hfuel] at hpAux
              simp only [completeHsMsgPrefixAux, h4, ↓reduceIte] at hpAux
              have hp1Bv : hs3.hs_buf + pBv + (1 : BitVec 64) =
                  hs.hs_buf + BitVec.ofNat 64 (pBv.toNat + 1) := by
                change hs.hs_buf + pBv + 1#64 = _; rw [BitVec.add_assoc]; rfl
              sym => fsteps_nogrp; ftactic =>
                refine call_cw_read_u24 hU24 hbr5 (off := pBv.toNat + 1) (by omega) (by omega)
                  (by dsimp only [Arg.val]; exact hp1Bv) ?_
                obtain ⟨hmlNat, hmlLt⟩ := bv64_zext32_cwU24_lt' combined (pBv.toNat + 1)
                have hmlBvNat : (cwReadU24Bv (combined.getD (pBv.toNat + 1) 0)
                    (combined.getD (pBv.toNat + 1 + 1) 0)
                    (combined.getD (pBv.toNat + 1 + 2) 0)).toNat =
                    cwReadU24Nat combined (pBv.toNat + 1) := cwReadU24Bv_toNat _ _ _
                have hpNextNat : (pBv + (4 : BitVec 64) + BitVec.setWidth 64
                    (cwReadU24Bv (combined.getD (pBv.toNat + 1) 0)
                      (combined.getD (pBv.toNat + 1 + 1) 0)
                      (combined.getD (pBv.toNat + 1 + 2) 0))).toNat =
                    pBv.toNat + 4 + cwReadU24Nat combined (pBv.toNat + 1) := by
                  rw [BitVec.toNat_add, BitVec.toNat_add,
                    show (4 : BitVec 64).toNat = 4 from rfl, hmlNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                by_cases hfit : pBv.toNat + 4 + cwReadU24Nat combined (pBv.toNat + 1) ≤
                    combined.length
                · rw [ite_eq_left hfit] at hpAux
                  have hfitBv : ¬ (hs3.hs_buf_len <
                      pBv + (4 : BitVec 64) + BitVec.setWidth 64
                        (cwReadU24Bv (combined.getD (pBv.toNat + 1) 0)
                          (combined.getD (pBv.toNat + 1 + 1) 0)
                          (combined.getD (pBv.toNat + 1 + 2) 0))) := by
                    rw [BitVec.lt_def, hpNextNat, hhs3Len]; omega
                  sym =>
                    fsteps_nogrp
                    · tactic => omega
                    · tactic =>
                        refine ⟨by omega, rfl, ?_⟩
                        rw [hpNextNat,
                          completeHsMsgPrefixAux_fuel_irrel combined
                            (combined.length -
                              (pBv.toNat + 4 + cwReadU24Nat combined (pBv.toNat + 1))) _ _
                            (combined.length - pBv.toNat - 1) rfl (Nat.le_refl _) (by omega)]
                        exact hpAux
                · rw [ite_eq_right hfit] at hpAux
                  have hfitGt : hs3.hs_buf_len <
                      pBv + (4 : BitVec 64) + BitVec.setWidth 64
                        (cwReadU24Bv (combined.getD (pBv.toNat + 1) 0)
                          (combined.getD (pBv.toNat + 1 + 1) 0)
                          (combined.getD (pBv.toNat + 1 + 2) 0)) := by
                    rw [BitVec.lt_def, hpNextNat, hhs3Len]; omega
                  sym => fsteps_nogrp; tactic => exact hpAux
            · have hpEnd : pBv.toNat = pRes := by
                rw [← hpAux]
                cases hdiff : combined.length - pBv.toNat with
                | zero => rfl
                | succ _ => simp [completeHsMsgPrefixAux, h4]
              have h4F : ¬ (pBv + (4 : BitVec 64) ≤ hs3.hs_buf_len) := by
                rw [BitVec.le_def, BitVec.toNat_add, h4', hhs3Len,
                  Nat.mod_eq_of_lt (by omega)]
                omega
              sym => fsteps_nogrp; tactic => exact hpEnd

private theorem app_recv_hs_buf_split_free {hsBuf hsBufLen : BitVec 64}
    {hsBufPfx content : List UInt8} {cap : Nat}
    (hpfxL : hsBufPfx.length = hsBufLen.toNat)
    (hlenLt : content.length < 2 ^ 64)
    (hcombLe : (hsBufPfx ++ content).length ≤ cap) (hcapLt : cap < 2 ^ 64) :
    region (hsBuf + hsBufLen) (cap - hsBufLen.toNat) =
      (region (hsBuf + hsBufLen) content.length ⋆
        region (hsBuf + BitVec.ofNat 64 (hsBufPfx ++ content).length)
          (cap - (hsBufPfx ++ content).length)) ∧
    Eq ((hsBufPfx ++ content).At hsBuf) =
      (Eq (hsBufPfx.At hsBuf) ⋆ Eq (content.At (hsBuf + hsBufLen))) := by
  have hcombL : (hsBufPfx ++ content).length = hsBufLen.toNat + content.length := by
    simp [hpfxL]
  refine ⟨?_, ?_⟩
  · have h1 := region_split (a := hsBuf + hsBufLen) (n1 := content.length)
      (n2 := cap - (hsBufPfx ++ content).length) (by omega)
    rw [show content.length + (cap - (hsBufPfx ++ content).length) = cap - hsBufLen.toNat by omega]
      at h1
    have hadd : hsBuf + hsBufLen + BitVec.ofNat 64 content.length =
        hsBuf + BitVec.ofNat 64 (hsBufPfx ++ content).length := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlenLt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rwa [hadd] at h1
  · have h := Mem.At_append_sep hsBufPfx content hsBuf (by omega)
    rw [hpfxL, show BitVec.ofNat 64 hsBufLen.toNat = hsBufLen from BitVec.eq_of_toNat_eq (by simp)]
      at h
    exact h

private theorem app_recv_hs_buf_repack_rem0 {hsBuf : BitVec 64} {combined : List UInt8}
    {cap pRes : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hcombLe : combined.length ≤ cap) (hcapLt : cap < 2 ^ 64) (hpFull : pRes = combined.length)
    (hm : (Eq (combined.At hsBuf) ⋆
      region (hsBuf + BitVec.ofNat 64 combined.length) (cap - combined.length) ⋆ P) m) :
    (Eq ((combined.drop pRes).At hsBuf) ⋆
      region (hsBuf + BitVec.ofNat 64 0) (cap - 0) ⋆ P) m := by
  have hdropNil : combined.drop pRes = [] := List.drop_of_length_le (by omega)
  have hregC : region hsBuf cap =
      (region hsBuf combined.length ⋆
        region (hsBuf + BitVec.ofNat 64 combined.length) (cap - combined.length)) := by
    conv => lhs; rw [show cap = combined.length + (cap - combined.length) by omega]
    exact region_split (by omega)
  rw [hdropNil]
  have hemp : Eq (([] : List UInt8).At hsBuf) = emp := by
    funext mx; apply propext; rw [emp_iff, list_At_nil_eq_empty]; exact eq_comm
  rw [hemp, BitVec.add_zero, Nat.sub_zero, hregC]
  have r1 := eq_At_to_region_sep (p := hsBuf) (n := combined.length) rfl (by fperm hm)
  fperm r1

private theorem app_recv_hs_buf_repack_shift {hsBuf : BitVec 64} {combined : List UInt8}
    {cap pRes remN : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hrem : remN = combined.length - pRes) (hpLe : pRes ≤ combined.length)
    (hcombLe : combined.length ≤ cap) (hcapLt : cap < 2 ^ 64)
    (hm : (Eq (((combined.drop pRes).take remN ++ combined.drop remN).At hsBuf) ⋆
      region (hsBuf + BitVec.ofNat 64 combined.length) (cap - combined.length) ⋆ P) m) :
    (Eq ((combined.drop pRes).At hsBuf) ⋆
      region (hsBuf + BitVec.ofNat 64 remN) (cap - remN) ⋆ P) m := by
  have hcurFin : (combined.drop pRes).take remN ++ combined.drop remN =
      combined.drop pRes ++ combined.drop remN := by
    rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
  rw [hcurFin] at hm
  have hspComb : Eq ((combined.drop pRes ++ combined.drop remN).At hsBuf) =
      (Eq ((combined.drop pRes).At hsBuf) ⋆
        Eq ((combined.drop remN).At (hsBuf + BitVec.ofNat 64 remN))) := by
    have h := Mem.At_append_sep (combined.drop pRes) (combined.drop remN)
      hsBuf (by simp [List.length_drop]; omega)
    rw [List.length_drop, ← hrem] at h; exact h
  have hregTail : region (hsBuf + BitVec.ofNat 64 remN) (cap - remN) =
      (region (hsBuf + BitVec.ofNat 64 remN) pRes ⋆
        region (hsBuf + BitVec.ofNat 64 combined.length) (cap - combined.length)) := by
    have h1 := region_split (a := hsBuf + BitVec.ofNat 64 remN)
      (n1 := pRes) (n2 := cap - combined.length) (by omega)
    rw [show pRes + (cap - combined.length) = cap - remN by omega, BitVec.add_assoc,
      ← BitVec.ofNat_add, show remN + pRes = combined.length by omega] at h1
    exact h1
  rw [hspComb] at hm
  have r1 := eq_At_to_region_sep (p := hsBuf + BitVec.ofNat 64 remN)
    (bs := combined.drop remN) (n := pRes) (by rw [List.length_drop]; omega) (by fperm hm)
  rw [hregTail]; fperm r1

set_option maxHeartbeats 600000 in
private theorem app_recv_handshake_buf_ctrl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    (hCtrl : Γ.Has "cw_handle_hs_ctrl" (cwHandleHsCtrlSpec ro))
    {hsPtr recPtr recLen outPtPtr outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {b0 b1 b2 b3 b4 : UInt8} {rest content hsBufPfx : List UInt8}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {outCap : Nat}
    {R0 R_open R_hb : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : hs.dead = 0#8) (hst14 : hs.state = 14#32)
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hrecGe5 : ¬ (recLen.toNat < 5 ∨ recPtr = 0#64))
    (hrecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hwireEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hver : b1 = 0x03 ∧ b2 = 0x03)
    (hwireMax : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen))
    (hptrOk : hsPtr + 296#64 ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      hs.read_aead.ctx.aead ≠ 0#64 ∧ hs.read_aead.seq + 1#64 ≠ 0#64)
    (hwireGe16 : ¬ (b3.toNat * 256 + b4.toNat < 16))
    (hinv : SslAeadCtxInv ro hs.read_aead c keys (UInt64.ofBitVec hs.read_aead.seq))
    (hvt : EvpAeadVtableRo ro hs.read_aead.ctx.aead)
    (hok : bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ssl3RtHandshake)
    (houtLe : content.length ≤ outCap)
    (hhbNe : hs.hs_buf ≠ 0#64) (hcapNe : hs.hs_buf_cap ≠ 0#64)
    (hbr1 : BytesReadable ro (Mem.storeInt m outLenPtr 8 (0#64).toInt) recPtr
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest))
    (hnr1 : tlsBothNullReserved ro (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hdisj1 : (Mem.storeInt m outLenPtr 8 (0#64).toInt).inter ro.mem = ∅)
    (hmOpen : (Eq (hs.At hsPtr) ⋆ Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hpfxL : hsBufPfx.length = hs.hs_buf_len.toNat)
    (hlenLeCap : hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat)
    (hcapMax : hs.hs_buf_cap.toNat + 2 ^ 24 + 4 < 2 ^ 64)
    (hm1Hb : (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
      Eq (hsBufPfx.At hs.hs_buf) ⋆
      region (hs.hs_buf + hs.hs_buf_len) (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆
      R_hb) (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hovf : ¬ (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < content.length))
    (hp0 : completeHsMsgPrefixLen (hsBufPfx ++ content) ≠ 0)
    (hpBig : ¬ (16384 < completeHsMsgPrefixLen (hsBufPfx ++ content)))
    (hpLeOut : completeHsMsgPrefixLen (hsBufPfx ++ content) ≤ outCap)
    (hbufCtrl :
      let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
      let hs2 := (hs1.set_empty_record_count 0#8).set_warning_alert_count 0#8
      let combined := hsBufPfx ++ content
      let p := completeHsMsgPrefixLen combined
      let remBs := combined.drop p
      let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 remBs.length)
      ∀ m2, (Eq (hs3.At hsPtr) ⋆ Eq ((combined.take p).At outPtPtr) ⋆
        region (outPtPtr + BitVec.ofNat 64 p) (outCap - p) ⋆
        cell64 outLenPtr 0#64 ⋆ Eq (remBs.At hs.hs_buf) ⋆
        region (hs.hs_buf + BitVec.ofNat 64 remBs.length)
          (hs.hs_buf_cap.toNat - remBs.length) ⋆ R_hb) m2 →
        cwHandleHsCtrlSpec ro (hsPtr, outPtPtr, BitVec.ofNat 64 p, outLenPtr, ()) m2 Q X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
  clear hm0
  have hlenLt := bsslOpenOutcome_ok_len_lt hok
  unfold Func.wpRoInd bssl_tls13_app_recv_record_body
  sym => fsteps_nogrp; ftactic =>
    rename_i ctPtr ctBs _ hctL hctRo _ hmCtAll _ _ _ _ _ _ _ _
    have hmCt := ‹(Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆
      bytes ctPtr (Int.toBytes 1 (0#8).toInt)) _›
    have hctNe0 : ctPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr1 hctRo hmCtAll
    have hctRo0 := ct_ro_of_init hctL hctRo 0#8
    have hctRo22 := ct_ro_of_init hctL hctRo ssl3RtHandshake.toBitVec
    let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
    let hs2 := (hs1.set_empty_record_count 0#8).set_warning_alert_count 0#8
    let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
    refine app_recv_open_ok_call hOpen hrecGe5 hrecL hbr1 hwireEq hver hwireMax hptrOk hctNe0
      hwireGe16 hinv hdisj1 hvt hmOpen houtLe
      (R := Eq (hsBufPfx.At hs.hs_buf) ⋆
        region (hs.hs_buf + hs.hs_buf_len) (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆ R_hb)
      (by fperm hm1Hb) hctRo0 hmCt hok fun m2 hm2 => ?_
    have houtCapLt : outCap < 2 ^ 64 := region_len_lt_two_pow_64 (by fperm hm1Hb)
    clear hm1Hb hmOpen hmCtAll hmCt
    rw [show ssl3RtHandshake.toBitVec = 22#8 from rfl] at hm2
    have hcapPos : 0#64 < hs2.hs_buf_cap := by
      rw [BitVec.lt_def, show (0#64 : BitVec 64).toNat = 0 from rfl]
      have : hs.hs_buf_cap.toNat ≠ 0 := fun h => hcapNe (BitVec.eq_of_toNat_eq h)
      change 0 < hs.hs_buf_cap.toNat; omega
    have hsubNat : (hs2.hs_buf_cap - hs2.hs_buf_len).toNat =
        hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat := by
      change (hs.hs_buf_cap - hs.hs_buf_len).toNat = _
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hlenLeCap)]
    have hfitBv : ¬ (hs2.hs_buf_cap - hs2.hs_buf_len < BitVec.ofNat 64 content.length) := by
      rw [BitVec.lt_def, hsubNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]; exact hovf
    let combined := hsBufPfx ++ content
    have hcombL : combined.length = hs.hs_buf_len.toNat + content.length := by
      simp [combined, hpfxL]
    have hcombLeCap : combined.length ≤ hs.hs_buf_cap.toNat := by omega
    sym => fsteps_nogrp; ftactic =>
      rename_i m3 hm3 _ _
      refine wpRoInd_call_m hMemcpy ?_
      dsimp only [vals, Arg.val, bsslMemcpyU8Spec]
      right; right
      obtain ⟨hspFree, hcombAt⟩ :=
        app_recv_hs_buf_split_free hpfxL hlenLt hcombLeCap (by omega)
      have hm3' : (region (hs.hs_buf + hs.hs_buf_len) content.length ⋆
          (region (hs.hs_buf + BitVec.ofNat 64 combined.length)
            (hs.hs_buf_cap.toNat - combined.length) ⋆
            Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ Eq (hsBufPfx.At hs.hs_buf) ⋆
            cell (t := i8) ctPtr 22#8 ⋆ R_hb)) m3 := by
        rw [hspFree] at hm3; fperm hm3
      refine ⟨content, _, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt],
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]; exact hm3',
        Or.inl fun mr hmr =>
          ⟨region (hs.hs_buf + BitVec.ofNat 64 combined.length)
              (hs.hs_buf_cap.toNat - combined.length) ⋆
            Eq (hs2.At hsPtr) ⋆ outTail ⋆ cell64 outLenPtr 0#64 ⋆
            Eq (hsBufPfx.At hs.hs_buf) ⋆ cell (t := i8) ctPtr 22#8 ⋆ R_hb,
            by fperm hmr⟩,
        fun m4 hm4 => ?_⟩
      have hm4' : (Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
          cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
          region (hs.hs_buf + BitVec.ofNat 64 combined.length)
            (hs.hs_buf_cap.toNat - combined.length) ⋆
          cell (t := i8) ctPtr 22#8 ⋆ R_hb) m4 := by
        rw [hcombAt]; fperm hm4
      clear hm2 hm3 hm3' hm4
      have hcombBv : hs2.hs_buf_len + BitVec.ofNat 64 content.length =
          BitVec.ofNat 64 combined.length := by
        change hs.hs_buf_len + BitVec.ofNat 64 content.length = BitVec.ofNat 64 combined.length
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlenLt, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      sym => fsteps_nogrp; ftactic =>
        rename_i m5 hm5
        let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 combined.length)
        have hhs3Len : hs3.hs_buf_len.toNat = combined.length := by
          change (BitVec.ofNat 64 combined.length).toNat = combined.length
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hbufEq : hs3.hs_buf = hs.hs_buf := rfl
        have hm5' : (Eq (hs3.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
            region (hs.hs_buf + BitVec.ofNat 64 combined.length)
              (hs.hs_buf_cap.toNat - combined.length) ⋆
            cell (t := i8) ctPtr 22#8 ⋆ R_hb) m5 := by
          rw [hcombBv] at hm5; fperm hm5
        clear hm4' hm5
        let pRes := completeHsMsgPrefixLen combined
        have hp0' : pRes ≠ 0 := hp0
        have hpBig' : ¬ (16384 < pRes) := hpBig
        have hpLeOut' : pRes ≤ outCap := hpLeOut
        have hpResLe : pRes ≤ combined.length :=
          completeHsMsgPrefixAux_le combined combined.length 0 (Nat.zero_le _)
        have hDoneScan : ∀ pBv : BitVec 64, pBv.toNat = pRes → J (pBv, ()) m5 := by
          intro pBv hpEq
          refine hJ (pBv, ()) m5 ?_
          have hpBvEq : pBv = BitVec.ofNat 64 pRes := BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hpEq)
          have hpNz : pBv ≠ 0#64 := fun h => hp0' (by
            have := congrArg BitVec.toNat h; simp at this; omega)
          have hpLe16k : ¬ (16384#64 < pBv) := by
            rw [BitVec.lt_def, show (16384#64 : BitVec 64).toNat = 16384 from rfl]; omega
          sym => fsteps_nogrp; ftactic =>
            refine wpRoInd_call_m hMemcpy ?_
            dsimp only [vals, Arg.val, bsslMemcpyU8Spec]
            right; right
            have houtReg : (region outPtPtr outCap ⋆
                (Eq (hs3.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
                  region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                    (hs.hs_buf_cap.toNat - combined.length) ⋆
                  cell (t := i8) ctPtr 22#8 ⋆ R_hb)) m5 := by
              have hsp : region outPtPtr outCap =
                  (region outPtPtr content.length ⋆ outTail) := by
                conv =>
                  lhs
                  rw [show outCap = content.length + (outCap - content.length) by omega]
                exact region_split (by omega)
              rw [hsp]
              have r1 := eq_At_to_region_sep (p := outPtPtr) (n := content.length) rfl
                (by fperm hm5')
              fperm r1
            have hspOutP : region outPtPtr outCap =
                (region outPtPtr pRes ⋆
                  region (outPtPtr + BitVec.ofNat 64 pRes) (outCap - pRes)) := by
              conv =>
                lhs
                rw [show outCap = pRes + (outCap - pRes) by omega]
              exact region_split (by omega)
            rw [hspOutP] at houtReg
            refine ⟨combined.take pRes, _,
              by rw [hpEq, List.length_take_of_le hpResLe],
              by rw [hpEq]; fperm houtReg,
              Or.inl fun mr hmr => by
                have h1 : (Eq (combined.At hs.hs_buf) ⋆
                    (region (outPtPtr + BitVec.ofNat 64 pRes) (outCap - pRes) ⋆ Eq (hs3.At hsPtr) ⋆
                      cell64 outLenPtr 0#64 ⋆
                      region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                        (hs.hs_buf_cap.toNat - combined.length) ⋆
                      cell (t := i8) ctPtr 22#8 ⋆ R_hb)) mr := by fperm hmr
                have hf := sep_slice_focus hs.hs_buf combined combined.length 0 pRes _ mr
                  rfl (by rw [Nat.zero_add]; exact hpResLe) (by omega) h1
                rw [hbufEq]
                exact ⟨_, by simpa [BitVec.add_zero] using hf⟩,
              fun m6 hm6 => ?_⟩
            let remN := combined.length - pRes
            have hremNat : (hs3.hs_buf_len - pBv).toNat = remN := by
              change (BitVec.ofNat 64 combined.length - pBv).toNat = remN
              rw [BitVec.toNat_sub_of_le (by
                rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            have hremBv : hs3.hs_buf_len - pBv = BitVec.ofNat 64 remN :=
              BitVec.eq_of_toNat_eq (by
                rw [hremNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            have hremL : (combined.drop pRes).length = remN := by rw [List.length_drop]
            by_cases hrem0 : remN = 0
            · have hremZ : hs3.hs_buf_len - pBv = 0#64 := BitVec.eq_of_toNat_eq (by
                rw [hremNat, hrem0]; rfl)
              have hm6S : (Eq (hs3.At hsPtr) ⋆ Eq ((combined.take pRes).At outPtPtr) ⋆
                  region (outPtPtr + BitVec.ofNat 64 pRes) (outCap - pRes) ⋆
                  cell64 outLenPtr 0#64 ⋆ Eq ((combined.drop pRes).At hs.hs_buf) ⋆
                  region (hs.hs_buf + BitVec.ofNat 64 remN) (hs.hs_buf_cap.toNat - remN) ⋆
                  cell (t := i8) ctPtr 22#8 ⋆ R_hb) m6 := by
                rw [hrem0]
                have r := app_recv_hs_buf_repack_rem0 (pRes := pRes) hcombLeCap (by omega)
                  (by omega) (by fperm hm6)
                fperm r
              clear hm6
              sym => fsteps_nogrp; ftactic =>
                rename_i m7 hm7
                rw [hremBv] at hm7
                have hhs3Eq : hs3.set_hs_buf_len (BitVec.ofNat 64 remN) =
                    hs2.set_hs_buf_len (BitVec.ofNat 64 (combined.drop pRes).length) := by
                  rw [hremL]; rfl
                rw [hhs3Eq, ← hremL] at hm7
                have hsp : ((Eq ((hs2.set_hs_buf_len
                    (BitVec.ofNat 64 (combined.drop pRes).length)).At hsPtr) ⋆
                    Eq ((combined.take pRes).At outPtPtr) ⋆
                    region (outPtPtr + BitVec.ofNat 64 pRes) (outCap - pRes) ⋆
                    cell64 outLenPtr 0#64 ⋆ Eq ((combined.drop pRes).At hs.hs_buf) ⋆
                    region (hs.hs_buf + BitVec.ofNat 64 (combined.drop pRes).length)
                      (hs.hs_buf_cap.toNat - (combined.drop pRes).length) ⋆ R_hb) ⋆
                    Eq ((Int.toBytes 1 ssl3RtHandshake.toBitVec.toInt).At ctPtr)) m7 := by
                  dsimp only [cell] at hm7; fperm hm7
                rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
                have hcf := cwHandleHsCtrlSpec_frame_stack hctRo22
                  (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩) (hbufCtrl mBase hmBase)
                refine wpRoInd_call_post hCtrl
                  (handle_hs_ctrl_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1)
                    (by dsimp only [vals, Arg.val]; rw [hpBvEq]; exact hcf))
                  fun r m' h => ?_
                rcases h with ⟨mOut, hmOut, hQ'⟩
                sym => fsteps_nogrp; ftactic =>
                  refine ⟨mOut, ct_pop_region hmOut, ?_⟩; sym => fsteps_nogrp
            · have hremPos : 0#64 < hs3.hs_buf_len - pBv := by
                rw [BitVec.lt_def, hremNat, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
              let PShift : Mem 64 → Prop :=
                Eq (hs3.At hsPtr) ⋆ Eq ((combined.take pRes).At outPtPtr) ⋆
                region (outPtPtr + BitVec.ofNat 64 pRes) (outCap - pRes) ⋆
                cell64 outLenPtr 0#64 ⋆
                region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                  (hs.hs_buf_cap.toNat - combined.length) ⋆
                cell (t := i8) ctPtr 22#8 ⋆ R_hb
              sym => fsteps_nogrp; ftactic =>
                let InvSh : Tup Val [i64] → Mem 64 → Prop := fun (iBv, ()) mI =>
                  iBv.toNat ≤ remN ∧
                  (Eq (hs3.toBytes.At hsPtr) ⋆
                    Eq (((combined.drop pRes).take iBv.toNat ++
                      combined.drop iBv.toNat).At hs.hs_buf) ⋆
                    Eq ((combined.take pRes).At outPtPtr) ⋆
                    region (outPtPtr + BitVec.ofNat 64 pRes) (outCap - pRes) ⋆
                    cell64 outLenPtr 0#64 ⋆
                    region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                      (hs.hs_buf_cap.toNat - combined.length) ⋆
                    cell (t := i8) ctPtr 22#8 ⋆ R_hb) mI
                refine wpRoInd_loop_inv InvSh (fun (iBv, ()) _ => remN - iBv.toNat)
                  (fun Jsh hJsh => ?_) (fun Jsh (iBv, ()) mI hInvI hIHI => ?_)
                · sym => fsteps_nogrp; tactic =>
                    exact ⟨Nat.zero_le _, by simpa using (by fperm hm6)⟩
                · rcases hInvI with ⟨hiLe, hmI⟩
                  dsimp only [Blocks.get_here]
                  by_cases hilt : iBv.toNat < remN
                  · obtain ⟨hcurL, hget, hset⟩ :=
                      shift_step_list combined pRes iBv.toNat (by omega) (by omega)
                    let cur := (combined.drop pRes).take iBv.toNat ++ combined.drop iBv.toNat
                    have hbrI : BytesReadable ro mI hs.hs_buf cur :=
                      bytesReadable_of_sep (by fperm hmI)
                    have hload := load_byte_of_bytesReadable hbrI
                      (off := pRes + iBv.toNat) (by rw [hcurL]; omega) (by rw [hcurL]; omega)
                    have hpiBv : pBv + iBv = BitVec.ofNat 64 (pRes + iBv.toNat) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_add, hpEq, BitVec.toNat_ofNat]
                    have hst := store_byte_off hs.hs_buf cur combined.length iBv.toNat
                      (combined[pRes + iBv.toNat]'(by omega)).toBitVec PShift mI
                      hcurL (by omega) (by omega) (by dsimp only [PShift]; fperm hmI)
                    have hiBvEq : BitVec.ofNat 64 iBv.toNat = iBv := by
                      apply BitVec.eq_of_toNat_eq; simp
                    rw [hiBvEq] at hst
                    have hiInc : (iBv + (1 : BitVec 64)).toNat = iBv.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    sym =>
                      fsteps_nogrp
                      · tactic => omega
                      · tactic =>
                          rename_i ld mNext pkNext hpkNext _ hmNext
                          refine ⟨by omega, ?_⟩
                          have hpkEq : pkNext = (combined.drop pRes).take (iBv.toNat + 1) ++
                              combined.drop (iBv.toNat + 1) := by
                            have hpiNat : (pBv + iBv).toNat = pRes + iBv.toNat := by
                              rw [hpiBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            have htk1 : (cur.drop (pBv + iBv).toNat).take 1 =
                                [combined[pRes + iBv.toNat]'(by omega)] := by
                              rw [hpiNat, List.drop_eq_getElem_cons (by rw [hcurL]; omega),
                                List.take_succ_cons, List.take_zero, hget]
                            have hldBytes : Int.toBytes 1 ld.toInt =
                                [combined[pRes + iBv.toNat]'(by omega)] := by
                              dsimp only [ld]; rw [htk1]
                              exact FC.toBytes_ofInt_ofBytes 8 1 rfl rfl
                            rw [hpkNext, ← hset, List.set_eq_take_append_cons_drop,
                              ite_eq_left (by rw [hcurL]; omega), hldBytes]
                            simp only [List.singleton_append, List.append_assoc]
                          rw [hiInc, ← hpkEq]; fperm hmNext
                  · have hiEq : iBv.toNat = remN := by omega
                    rw [hiEq] at hmI
                    have hmFin : (Eq (hs3.At hsPtr) ⋆ Eq ((combined.take pRes).At outPtPtr) ⋆
                        region (outPtPtr + BitVec.ofNat 64 pRes) (outCap - pRes) ⋆
                        cell64 outLenPtr 0#64 ⋆ Eq ((combined.drop pRes).At hs.hs_buf) ⋆
                        region (hs.hs_buf + BitVec.ofNat 64 remN) (hs.hs_buf_cap.toNat - remN) ⋆
                        cell (t := i8) ctPtr 22#8 ⋆ R_hb) mI := by
                      have r := app_recv_hs_buf_repack_shift rfl hpResLe hcombLeCap (by omega)
                        (by fperm hmI)
                      fperm r
                    clear hmI
                    sym => fsteps_nogrp; ftactic =>
                      rename_i m7 hm7
                      rw [hremBv] at hm7
                      have hhs3Eq : hs3.set_hs_buf_len (BitVec.ofNat 64 remN) =
                          hs2.set_hs_buf_len (BitVec.ofNat 64 (combined.drop pRes).length) := by
                        rw [hremL]; rfl
                      rw [hhs3Eq, ← hremL] at hm7
                      have hsp : ((Eq ((hs2.set_hs_buf_len
                          (BitVec.ofNat 64 (combined.drop pRes).length)).At hsPtr) ⋆
                          Eq ((combined.take pRes).At outPtPtr) ⋆
                          region (outPtPtr + BitVec.ofNat 64 pRes) (outCap - pRes) ⋆
                          cell64 outLenPtr 0#64 ⋆ Eq ((combined.drop pRes).At hs.hs_buf) ⋆
                          region (hs.hs_buf + BitVec.ofNat 64 (combined.drop pRes).length)
                            (hs.hs_buf_cap.toNat - (combined.drop pRes).length) ⋆ R_hb) ⋆
                          Eq ((Int.toBytes 1 ssl3RtHandshake.toBitVec.toInt).At ctPtr)) m7 := by
                        dsimp only [cell] at hm7; fperm hm7
                      rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
                      have hcf := cwHandleHsCtrlSpec_frame_stack hctRo22
                        (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩) (hbufCtrl mBase hmBase)
                      refine wpRoInd_call_post hCtrl
                        (handle_hs_ctrl_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1)
                          (by dsimp only [vals, Arg.val]; rw [hpBvEq]; exact hcf))
                        fun r m' h => ?_
                      rcases h with ⟨mOut, hmOut, hQ'⟩
                      sym => fsteps_nogrp; ftactic =>
                        refine ⟨mOut, ct_pop_region hmOut, ?_⟩; sym => fsteps_nogrp
        clear hJ
        let InvScan : Tup Val [i64] → Mem 64 → Prop := fun (pBv, ()) mS =>
          pBv.toNat ≤ combined.length ∧ mS = m5 ∧
          completeHsMsgPrefixAux (combined.length - pBv.toNat) combined pBv.toNat = pRes
        refine wpRoInd_loop_inv InvScan (fun (pBv, ()) _ => combined.length - pBv.toNat)
          (fun Jscan hJscan => ?_) (fun Jscan (pBv, ()) mS hInvS hIHS => ?_)
        · sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, rfl, rfl⟩
        · rcases hInvS with ⟨hpLe, rfl, hpAux⟩
          dsimp only [Blocks.get_here]
          have hbr5 : BytesReadable ro m5 hs.hs_buf combined :=
            bytesReadable_of_sep (by fperm hm5')
          have h4' : (4 : BitVec 64).toNat = 4 := rfl
          by_cases h4 : pBv.toNat + 4 ≤ combined.length
          · have hfuel : combined.length - pBv.toNat =
                (combined.length - pBv.toNat - 1) + 1 := by omega
            rw [hfuel] at hpAux
            simp only [completeHsMsgPrefixAux, h4, ↓reduceIte] at hpAux
            have hp1Bv : hs3.hs_buf + pBv + (1 : BitVec 64) =
                hs.hs_buf + BitVec.ofNat 64 (pBv.toNat + 1) := by
              change hs.hs_buf + pBv + 1#64 = _; rw [BitVec.add_assoc]; rfl
            sym => fsteps_nogrp; ftactic =>
              refine call_cw_read_u24 hU24 hbr5 (off := pBv.toNat + 1) (by omega) (by omega)
                (by dsimp only [Arg.val]; exact hp1Bv) ?_
              obtain ⟨hmlNat, hmlLt⟩ := bv64_zext32_cwU24_lt' combined (pBv.toNat + 1)
              have hmlBvNat : (cwReadU24Bv (combined.getD (pBv.toNat + 1) 0)
                  (combined.getD (pBv.toNat + 1 + 1) 0)
                  (combined.getD (pBv.toNat + 1 + 2) 0)).toNat =
                  cwReadU24Nat combined (pBv.toNat + 1) := cwReadU24Bv_toNat _ _ _
              have hpNextNat : (pBv + (4 : BitVec 64) + BitVec.setWidth 64
                  (cwReadU24Bv (combined.getD (pBv.toNat + 1) 0)
                    (combined.getD (pBv.toNat + 1 + 1) 0)
                    (combined.getD (pBv.toNat + 1 + 2) 0))).toNat =
                  pBv.toNat + 4 + cwReadU24Nat combined (pBv.toNat + 1) := by
                rw [BitVec.toNat_add, BitVec.toNat_add,
                  show (4 : BitVec 64).toNat = 4 from rfl, hmlNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              by_cases hfit : pBv.toNat + 4 + cwReadU24Nat combined (pBv.toNat + 1) ≤
                  combined.length
              · rw [ite_eq_left hfit] at hpAux
                have hfitBv : ¬ (hs3.hs_buf_len <
                    pBv + (4 : BitVec 64) + BitVec.setWidth 64
                      (cwReadU24Bv (combined.getD (pBv.toNat + 1) 0)
                        (combined.getD (pBv.toNat + 1 + 1) 0)
                        (combined.getD (pBv.toNat + 1 + 2) 0))) := by
                  rw [BitVec.lt_def, hpNextNat, hhs3Len]; omega
                sym =>
                  fsteps_nogrp
                  · tactic => omega
                  · tactic =>
                      refine ⟨by omega, rfl, ?_⟩
                      rw [hpNextNat,
                        completeHsMsgPrefixAux_fuel_irrel combined
                          (combined.length -
                            (pBv.toNat + 4 + cwReadU24Nat combined (pBv.toNat + 1))) _ _
                          (combined.length - pBv.toNat - 1) rfl (Nat.le_refl _) (by omega)]
                      exact hpAux
              · rw [ite_eq_right hfit] at hpAux
                have hfitGt : hs3.hs_buf_len <
                    pBv + (4 : BitVec 64) + BitVec.setWidth 64
                      (cwReadU24Bv (combined.getD (pBv.toNat + 1) 0)
                        (combined.getD (pBv.toNat + 1 + 1) 0)
                        (combined.getD (pBv.toNat + 1 + 2) 0)) := by
                  rw [BitVec.lt_def, hpNextNat, hhs3Len]; omega
                sym => fsteps_nogrp; tactic => exact hpAux
          · have hpEnd : pBv.toNat = pRes := by
              rw [← hpAux]
              cases hdiff : combined.length - pBv.toNat with
              | zero => rfl
              | succ _ => simp [completeHsMsgPrefixAux, h4]
            have h4F : ¬ (pBv + (4 : BitVec 64) ≤ hs3.hs_buf_len) := by
              rw [BitVec.le_def, BitVec.toNat_add, h4', hhs3Len,
                Nat.mod_eq_of_lt (by omega)]
              omega
            sym => fsteps_nogrp; tactic => exact hpEnd

private theorem app_recv_handshake_buffered_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    (hCtrl : Γ.Has "cw_handle_hs_ctrl" (cwHandleHsCtrlSpec ro))
    {hsPtr recPtr recLen outPtPtr outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {b0 b1 b2 b3 b4 : UInt8} {rest content : List UInt8}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {outCap : Nat}
    {R0 R_open : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : hs.dead = 0#8) (hst14 : hs.state = 14#32)
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hrecGe5 : ¬ (recLen.toNat < 5 ∨ recPtr = 0#64))
    (hrecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hwireEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hver : b1 = 0x03 ∧ b2 = 0x03)
    (hwireMax : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen))
    (hptrOk : hsPtr + 296#64 ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      hs.read_aead.ctx.aead ≠ 0#64 ∧ hs.read_aead.seq + 1#64 ≠ 0#64)
    (hwireGe16 : ¬ (b3.toNat * 256 + b4.toNat < 16))
    (hinv : SslAeadCtxInv ro hs.read_aead c keys (UInt64.ofBitVec hs.read_aead.seq))
    (hvt : EvpAeadVtableRo ro hs.read_aead.ctx.aead)
    (hok : bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ssl3RtHandshake)
    (houtLe : content.length ≤ outCap)
    (hhbNe : hs.hs_buf ≠ 0#64) (hcapNe : hs.hs_buf_cap ≠ 0#64)
    (hbr1 : BytesReadable ro (Mem.storeInt m outLenPtr 8 (0#64).toInt) recPtr
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest))
    (hnr1 : tlsBothNullReserved ro (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hdisj1 : (Mem.storeInt m outLenPtr 8 (0#64).toInt).inter ro.mem = ∅)
    (hmOpen : (Eq (hs.At hsPtr) ⋆ Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hpost :
      let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
      let hs2 := (hs1.set_empty_record_count 0#8).set_warning_alert_count 0#8
      let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
      ∃ (hsBufPfx : List UInt8) (R_hb : Mem 64 → Prop),
        hsBufPfx.length = hs.hs_buf_len.toNat ∧
        hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat ∧
        hs.hs_buf_cap.toNat + 2 ^ 24 + 4 < 2 ^ 64 ∧
        (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
          Eq (hsBufPfx.At hs.hs_buf) ⋆
          region (hs.hs_buf + hs.hs_buf_len) (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆
          R_hb) (Mem.storeInt m outLenPtr 8 (0#64).toInt) ∧
        if hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < content.length then
          ∀ m2, (Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ Eq (hsBufPfx.At hs.hs_buf) ⋆
            region (hs.hs_buf + hs.hs_buf_len) (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆
            R_hb) m2 →
            bsslTls13FailEmitSpec ro (hsPtr, 47#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
        else
          let combined := hsBufPfx ++ content
          let p := completeHsMsgPrefixLen combined
          let hsBufFree := hs.hs_buf_cap.toNat - combined.length
          if p = 0 then
            let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 combined.length)
            ∀ m2, (Eq (hs3.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
              cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
              region (hs.hs_buf + BitVec.ofNat 64 combined.length) hsBufFree ⋆ R_hb) m2 →
              Q (2#32, ()) m2
          else if 16384 < p then
            let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 combined.length)
            ∀ m2, (Eq (hs3.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
              cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
              region (hs.hs_buf + BitVec.ofNat 64 combined.length) hsBufFree ⋆ R_hb) m2 →
              bsslTls13FailEmitSpec ro (hsPtr, 47#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
          else
            p ≤ outCap ∧
            let remBs := combined.drop p
            let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 remBs.length)
            ∀ m2, (Eq (hs3.At hsPtr) ⋆ Eq ((combined.take p).At outPtPtr) ⋆
              region (outPtPtr + BitVec.ofNat 64 p) (outCap - p) ⋆
              cell64 outLenPtr 0#64 ⋆ Eq (remBs.At hs.hs_buf) ⋆
              region (hs.hs_buf + BitVec.ofNat 64 remBs.length)
                (hs.hs_buf_cap.toNat - remBs.length) ⋆ R_hb) m2 →
              cwHandleHsCtrlSpec ro (hsPtr, outPtPtr, BitVec.ofNat 64 p, outLenPtr, ()) m2 Q X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  rcases hpost with ⟨hsBufPfx, R_hb, hpfxL, hlenLeCap, hcapMax, hm1Hb, hbufBody⟩
  by_cases hearly : hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < content.length ∨
      completeHsMsgPrefixLen (hsBufPfx ++ content) = 0 ∨
      16384 < completeHsMsgPrefixLen (hsBufPfx ++ content)
  · refine app_recv_handshake_buf_early_wp ro Γ Ψ hOpen hEmit hMemcpy hU24 hd0 hst14 hm0 hrecGe5
      hrecL hwireEq hver hwireMax hptrOk hwireGe16 hinv hvt hok houtLe hhbNe hcapNe hbr1 hnr1
      hdisj1 hmOpen hpfxL hlenLeCap hcapMax hm1Hb hearly ?_
    rcases hearly with h1 | h2 | h3
    · rw [ite_eq_left h1] at hbufBody ⊢; exact hbufBody
    · by_cases h1 : hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < content.length
      · rw [ite_eq_left h1] at hbufBody ⊢; exact hbufBody
      · rw [ite_eq_right h1] at hbufBody ⊢; rw [ite_eq_left h2] at hbufBody ⊢; exact hbufBody
    · by_cases h1 : hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < content.length
      · rw [ite_eq_left h1] at hbufBody ⊢; exact hbufBody
      · rw [ite_eq_right h1] at hbufBody ⊢
        by_cases h2 : completeHsMsgPrefixLen (hsBufPfx ++ content) = 0
        · rw [ite_eq_left h2] at hbufBody ⊢; exact hbufBody
        · rw [ite_eq_right h2, ite_eq_left h3] at hbufBody ⊢; exact hbufBody
  · simp only [not_or] at hearly
    obtain ⟨hovf, hp0, hpBig⟩ := hearly
    rw [ite_eq_right hovf, ite_eq_right hp0, ite_eq_right hpBig] at hbufBody
    exact app_recv_handshake_buf_ctrl_wp ro Γ Ψ hOpen hMemcpy hU24 hCtrl hd0 hst14 hm0 hrecGe5
      hrecL hwireEq hver hwireMax hptrOk hwireGe16 hinv hvt hok houtLe hhbNe hcapNe hbr1 hnr1
      hdisj1 hmOpen hpfxL hlenLeCap hcapMax hm1Hb hovf hp0 hpBig hbufBody.1 hbufBody.2

private theorem app_recv_handshake_direct_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hCtrl : Γ.Has "cw_handle_hs_ctrl" (cwHandleHsCtrlSpec ro))
    {hsPtr recPtr recLen outPtPtr outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {b0 b1 b2 b3 b4 : UInt8} {rest content : List UInt8}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {outCap : Nat}
    {R0 R R_open : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : hs.dead = 0#8) (hst14 : hs.state = 14#32)
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hrecGe5 : ¬ (recLen.toNat < 5 ∨ recPtr = 0#64))
    (hrecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hwireEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hver : b1 = 0x03 ∧ b2 = 0x03)
    (hwireMax : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen))
    (hptrOk : hsPtr + 296#64 ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      hs.read_aead.ctx.aead ≠ 0#64 ∧ hs.read_aead.seq + 1#64 ≠ 0#64)
    (hwireGe16 : ¬ (b3.toNat * 256 + b4.toNat < 16))
    (hinv : SslAeadCtxInv ro hs.read_aead c keys (UInt64.ofBitVec hs.read_aead.seq))
    (hvt : EvpAeadVtableRo ro hs.read_aead.ctx.aead)
    (hok : bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ssl3RtHandshake)
    (houtLe : content.length ≤ outCap)
    (hbuf : ¬ (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64))
    (hbr1 : BytesReadable ro (Mem.storeInt m outLenPtr 8 (0#64).toInt) recPtr
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest))
    (hnr1 : tlsBothNullReserved ro (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hdisj1 : (Mem.storeInt m outLenPtr 8 (0#64).toInt).inter ro.mem = ∅)
    (hmOpen : (Eq (hs.At hsPtr) ⋆ Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hm1' : (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hpost :
      let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
      let hs2 := (hs1.set_empty_record_count 0#8).set_warning_alert_count 0#8
      let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
      ∀ m2, (Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
        cell64 outLenPtr 0#64 ⋆ R) m2 →
        cwHandleHsCtrlSpec ro
          (hsPtr, outPtPtr, BitVec.ofNat 64 content.length, outLenPtr, ()) m2 Q X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
  clear hm0
  unfold Func.wpRoInd bssl_tls13_app_recv_record_body
  sym => fsteps_nogrp; ftactic =>
    rename_i ctPtr ctBs _ hctL hctRo _ hmCtAll _ _ _ _ _ _ _ _
    have hmCt := ‹(Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆
      bytes ctPtr (Int.toBytes 1 (0#8).toInt)) _›
    have hctNe0 : ctPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr1 hctRo hmCtAll
    have hctRo0 := ct_ro_of_init hctL hctRo 0#8
    have hctRo22 := ct_ro_of_init hctL hctRo ssl3RtHandshake.toBitVec
    let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
    let hs2 := (hs1.set_empty_record_count 0#8).set_warning_alert_count 0#8
    let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
    refine app_recv_open_ok_call hOpen hrecGe5 hrecL hbr1 hwireEq hver hwireMax hptrOk hctNe0
      hwireGe16 hinv hdisj1 hvt hmOpen houtLe hm1' hctRo0 hmCt hok fun m2 hm2 => ?_
    clear hm1' hmOpen hmCtAll hmCt
    rw [show ssl3RtHandshake.toBitVec = 22#8 from rfl] at hm2
    by_cases hhb0 : hs.hs_buf = 0#64
    · sym => fsteps_nogrp; ftactic =>
        rename_i m3 hm3
        have hsp : ((Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ R) ⋆
            Eq ((Int.toBytes 1 ssl3RtHandshake.toBitVec.toInt).At ctPtr)) m3 := by
          dsimp only [cell] at hm3; fperm hm3
        rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
        have hcf := cwHandleHsCtrlSpec_frame_stack hctRo22
          (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩) (hpost mBase hmBase)
        refine wpRoInd_call_post hCtrl
          (handle_hs_ctrl_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1) hcf)
          fun r m' h => ?_
        rcases h with ⟨mOut, hmOut, hQ'⟩
        sym => fsteps_nogrp; ftactic =>
          refine ⟨mOut, ct_pop_region hmOut, ?_⟩; sym => fsteps_nogrp
    · have hcap0 : hs.hs_buf_cap = 0#64 := Classical.not_not.mp fun h => hbuf ⟨hhb0, h⟩
      sym => fsteps_nogrp; ftactic =>
        rename_i m3 hm3 _
        have hsp : ((Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
            cell64 outLenPtr 0#64 ⋆ R) ⋆
            Eq ((Int.toBytes 1 ssl3RtHandshake.toBitVec.toInt).At ctPtr)) m3 := by
          dsimp only [cell] at hm3; fperm hm3
        rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
        have hcf := cwHandleHsCtrlSpec_frame_stack hctRo22
          (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩) (hpost mBase hmBase)
        refine wpRoInd_call_post hCtrl
          (handle_hs_ctrl_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1) hcf)
          fun r m' h => ?_
        rcases h with ⟨mOut, hmOut, hQ'⟩
        sym => fsteps_nogrp; ftactic =>
          refine ⟨mOut, ct_pop_region hmOut, ?_⟩; sym => fsteps_nogrp

/-! ## 7. Branch E: Other Inner `ctype ∉ {21, 22, 23}` -/

private theorem app_recv_other_ctype_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    {hsPtr recPtr recLen outPtPtr outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {b0 b1 b2 b3 b4 : UInt8} {rest content : List UInt8} {ctype : UInt8}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {outCap : Nat}
    {R0 R R_open : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : hs.dead = 0#8) (hst14 : hs.state = 14#32)
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hrecGe5 : ¬ (recLen.toNat < 5 ∨ recPtr = 0#64))
    (hrecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hwireEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hver : b1 = 0x03 ∧ b2 = 0x03)
    (hwireMax : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen))
    (hptrOk : hsPtr + 296#64 ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      hs.read_aead.ctx.aead ≠ 0#64 ∧ hs.read_aead.seq + 1#64 ≠ 0#64)
    (hwireGe16 : ¬ (b3.toNat * 256 + b4.toNat < 16))
    (hinv : SslAeadCtxInv ro hs.read_aead c keys (UInt64.ofBitVec hs.read_aead.seq))
    (hvt : EvpAeadVtableRo ro hs.read_aead.ctx.aead)
    (hok : bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ctype)
    (houtLe : content.length ≤ outCap)
    (hct21 : ctype ≠ ssl3RtAlert) (hct23 : ctype ≠ ssl3RtApplicationData)
    (hct22 : ctype ≠ ssl3RtHandshake)
    (hbr1 : BytesReadable ro (Mem.storeInt m outLenPtr 8 (0#64).toInt) recPtr
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest))
    (hnr1 : tlsBothNullReserved ro (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hdisj1 : (Mem.storeInt m outLenPtr 8 (0#64).toInt).inter ro.mem = ∅)
    (hmOpen : (Eq (hs.At hsPtr) ⋆ Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hm1' : (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)
      (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hpost :
      let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
      let outTail := region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length)
      ∀ m2, (Eq (hs1.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
        cell64 outLenPtr 0#64 ⋆ R) m2 →
        bsslTls13FailEmitSpec ro (hsPtr, 10#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
  clear hm0
  have hne32 : ∀ v : UInt8, ctype ≠ v →
      BitVec.setWidth 32 ctype.toBitVec ≠ BitVec.setWidth 32 v.toBitVec := by
    intro v hne heq; apply hne; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat heq
    rwa [bv_zext_toNat (by decide : 8 ≤ 32), bv_zext_toNat (by decide : 8 ≤ 32)] at this
  have h21 : BitVec.setWidth 32 ctype.toBitVec ≠ 21#32 := hne32 ssl3RtAlert hct21
  have h23 : BitVec.setWidth 32 ctype.toBitVec ≠ 23#32 := hne32 ssl3RtApplicationData hct23
  have h22 : BitVec.setWidth 32 ctype.toBitVec ≠ 22#32 := hne32 ssl3RtHandshake hct22
  unfold Func.wpRoInd bssl_tls13_app_recv_record_body
  sym => fsteps_nogrp; ftactic =>
    rename_i ctPtr ctBs _ hctL hctRo _ hmCtAll _ _ _ _ _ _ _ _
    have hmCt := ‹(Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆
      bytes ctPtr (Int.toBytes 1 (0#8).toInt)) _›
    have hctNe0 : ctPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr1 hctRo hmCtAll
    have hctRo0 := ct_ro_of_init hctL hctRo 0#8
    have hctRoV := ct_ro_of_init hctL hctRo ctype.toBitVec
    refine app_recv_open_ok_call hOpen hrecGe5 hrecL hbr1 hwireEq hver hwireMax hptrOk hctNe0
      hwireGe16 hinv hdisj1 hvt hmOpen houtLe hm1' hctRo0 hmCt hok fun m2 hm2 => ?_
    clear hm1' hmOpen hmCtAll hmCt
    sym => fsteps_nogrp; ftactic =>
      rename_i m3 hm3
      have hsp : ((Eq ((hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))).At
          hsPtr) ⋆ Eq (content.At outPtPtr) ⋆
          region (outPtPtr + BitVec.ofNat 64 content.length) (outCap - content.length) ⋆
          cell64 outLenPtr 0#64 ⋆ R) ⋆
          Eq ((Int.toBytes 1 ctype.toBitVec.toInt).At ctPtr)) m3 := by
        dsimp only [cell] at hm3; fperm hm3
      rcases sep_iff.mp hsp with ⟨mBase, _, hu, hd, hmBase, rfl⟩
      have hfe := bsslTls13FailEmitSpec_frame_stack hctRoV
        (sep_iff.mpr ⟨mBase, _, hu, hd, rfl, rfl⟩) (hpost mBase hmBase)
      refine wpRoInd_call_post hEmit
        (fail_emit_change_X (X' := fun f cs xs => X f cs xs ⋆ region ctPtr 1) hfe)
        fun r m' h => ?_
      rcases h with ⟨mOut, hmOut, hQ'⟩
      sym => fsteps_nogrp; ftactic =>
        refine ⟨mOut, ct_pop_region hmOut, ?_⟩; sym => fsteps_nogrp

/-! ## 8. Top-Level Unified WP Theorem -/

/-- Unified WP soundness proof of `bssl_tls13_app_recv_record` against
`bsslTls13AppRecvRecordSpec ro`. -/
public theorem bssl_tls13_app_recv_record_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    (hU24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    (hCtrl : Γ.Has "cw_handle_hs_ctrl" (cwHandleHsCtrlSpec ro)) :
    ∀ a m Q X, bsslTls13AppRecvRecordSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body a m Q X := by
  rintro ⟨hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, R0, hm0, hcont⟩
  by_cases hdead : hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32
  · obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
    clear hm0
    unfold Func.wpRoInd bssl_tls13_app_recv_record_body
    rcases hdead with hd | hst
    · have := (bv8_zext32_ne_zero _).mpr hd
      sym => fsteps_nogrp; tactic =>
        have h1 := hcont _ (by fperm ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›)
        rw [ite_eq_left (Or.inl hd)] at h1; exact h1
    · sym => fsteps_nogrp; all_goals tactic =>
        have h1 := hcont _ (by fperm ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›)
        rw [ite_eq_left (Or.inr hst)] at h1; exact h1
  · simp only [not_or, Classical.not_not] at hdead; obtain ⟨hd0, hst14⟩ := hdead
    obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
    let m1 := Mem.storeInt m outLenPtr 8 (0#64).toInt
    have hm1 : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 := by
      obtain ⟨_, hst⟩ := store_cell64 0#64 hc0
      change (cell64 outLenPtr 0#64 ⋆ (Eq (hs.At hsPtr) ⋆ R0)) m1 at hst
      fperm hst
    have h1 := hcont m1 hm1
    rw [ite_eq_right (by simp [hd0, hst14])] at h1
    by_cases hshort : recLen.toNat < 5 ∨ recPtr = 0#64
    · rw [ite_eq_left hshort] at h1
      refine app_recv_open_err_wp ro Γ Ψ hOpen hEmit (al := 50) hd0 hst14 (by decide) hm0
        (fun ctPtr _ _ mCt _ _ _ _ => ?_) h1
      dsimp only [bsslTlsOpenRecordSpec]; rw [ite_eq_left hshort]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hshort] at h1
      rcases h1 with ⟨recBs, hrecL, hbr1, hmat⟩
      rcases recBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
      all_goals (try exact False.elim hmat)
      dsimp only at hmat
      let wireLen := b3.toNat * 256 + b4.toNat
      by_cases h5w : 5 + wireLen ≠ recLen.toNat
      · rw [ite_eq_left h5w] at hmat
        refine app_recv_open_err_wp ro Γ Ψ hOpen hEmit (al := 50) hd0 hst14 (by decide) hm0
          (fun ctPtr ctBs _ mCt hctL hctRo _ hmCt => ?_) hmat
        dsimp only [bsslTlsOpenRecordSpec]; rw [ite_eq_right hshort]
        refine ⟨b0 :: b1 :: b2 :: b3 :: b4 :: rest, hrecL,
          bytesReadable_of_sep_eq_l hbr1 (ct_ro_of_init hctL hctRo 0#8) hmCt, ?_⟩
        dsimp only; rw [ite_eq_left h5w]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right h5w] at hmat
        have hwireEq : 5 + wireLen = recLen.toNat := Classical.not_not.mp h5w
        by_cases hver : b1 ≠ 0x03 ∨ b2 ≠ 0x03
        · rw [ite_eq_left hver] at hmat
          refine app_recv_open_err_wp ro Γ Ψ hOpen hEmit (al := 70) hd0 hst14 (by decide) hm0
            (fun ctPtr ctBs _ mCt hctL hctRo _ hmCt => ?_) hmat
          dsimp only [bsslTlsOpenRecordSpec]; rw [ite_eq_right hshort]
          refine ⟨b0 :: b1 :: b2 :: b3 :: b4 :: rest, hrecL,
            bytesReadable_of_sep_eq_l hbr1 (ct_ro_of_init hctL hctRo 0#8) hmCt, ?_⟩
          dsimp only; rw [ite_eq_right h5w, ite_eq_left hver]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hver] at hmat
          simp only [not_or, Classical.not_not] at hver
          by_cases hmaxW : wireLen > bsslMaxEncryptedLen
          · rw [ite_eq_left hmaxW] at hmat
            refine app_recv_open_err_wp ro Γ Ψ hOpen hEmit (al := 22) hd0 hst14 (by decide) hm0
              (fun ctPtr ctBs _ mCt hctL hctRo _ hmCt => ?_) hmat
            dsimp only [bsslTlsOpenRecordSpec]; rw [ite_eq_right hshort]
            refine ⟨b0 :: b1 :: b2 :: b3 :: b4 :: rest, hrecL,
              bytesReadable_of_sep_eq_l hbr1 (ct_ro_of_init hctL hctRo 0#8) hmCt, ?_⟩
            dsimp only
            rw [ite_eq_right h5w, ite_eq_right (by simp [hver.1, hver.2]), ite_eq_left hmaxW]
            exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hmaxW] at hmat
            by_cases h80 : hsPtr + 296#64 = 0#64 ∨ outPtPtr = 0#64 ∨ outLenPtr = 0#64 ∨
                hs.read_aead.ctx.aead = 0#64 ∨ hs.read_aead.seq + 1#64 = 0#64
            · rw [ite_eq_left h80] at hmat
              refine app_recv_open_err_wp ro Γ Ψ hOpen hEmit (al := 80) hd0 hst14 (by decide) hm0
                (fun ctPtr ctBs _ mCt hctL hctRo _ hmCt => ?_) hmat
              dsimp only [bsslTlsOpenRecordSpec]; rw [ite_eq_right hshort]
              refine ⟨b0 :: b1 :: b2 :: b3 :: b4 :: rest, hrecL,
                bytesReadable_of_sep_eq_l hbr1 (ct_ro_of_init hctL hctRo 0#8) hmCt, ?_⟩
              dsimp only
              rw [ite_eq_right h5w, ite_eq_right (by simp [hver.1, hver.2]), ite_eq_right hmaxW]
              by_cases hnull : hsPtr + 296#64 = 0#64 ∨ outPtPtr = 0#64 ∨ outLenPtr = 0#64 ∨
                  ctPtr = 0#64
              · rw [ite_eq_left hnull]; exact ⟨rfl, rfl⟩
              · rw [ite_eq_right hnull]
                have hbad2 : hs.read_aead.ctx.aead = 0#64 ∨ hs.read_aead.seq + 1#64 = 0#64 := by
                  simp only [not_or] at hnull
                  rcases h80 with h | h | h | h | h
                  · exact absurd h hnull.1
                  · exact absurd h hnull.2.1
                  · exact absurd h hnull.2.2.1
                  · exact Or.inl h
                  · exact Or.inr h
                have hfRa := sep_slice_focus hsPtr hs.toBytes 2752 296 608
                  (cell64 outLenPtr 0#64 ⋆ R0 ⋆ Eq ((Int.toBytes 1 (0#8).toInt).At ctPtr)) mCt
                  (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
                  (by have := sep_eq_m_elim hm1 hmCt; fperm this)
                rw [SSL_HANDSHAKE.slice_read_aead] at hfRa
                refine ⟨hs.read_aead, _,
                  by simpa [show (BitVec.ofNat 64 296 : BitVec 64) = 296#64 from rfl] using hfRa,
                  ?_⟩
                rw [ite_eq_left hbad2]; exact ⟨rfl, rfl⟩
            · rw [ite_eq_right h80] at hmat
              simp only [not_or] at h80
              obtain ⟨hnr1, h16⟩ := hmat
              by_cases hlt16 : wireLen < 16
              · rw [ite_eq_left hlt16] at h16
                refine app_recv_open_err_wp ro Γ Ψ hOpen hEmit (al := 20) hd0 hst14 (by decide)
                  hm0 (fun ctPtr ctBs mCtAll mCt hctL hctRo hmCtAll hmCt => ?_) h16
                have hctNe0 := stackalloc_ptr_ne_zero (by omega) hnr1 hctRo hmCtAll
                dsimp only [bsslTlsOpenRecordSpec]; rw [ite_eq_right hshort]
                refine ⟨b0 :: b1 :: b2 :: b3 :: b4 :: rest, hrecL,
                  bytesReadable_of_sep_eq_l hbr1 (ct_ro_of_init hctL hctRo 0#8) hmCt, ?_⟩
                dsimp only
                rw [ite_eq_right h5w, ite_eq_right (by simp [hver.1, hver.2]), ite_eq_right hmaxW,
                  ite_eq_right (by simp [h80.1, h80.2.1, h80.2.2.1, hctNe0])]
                have hfRa := sep_slice_focus hsPtr hs.toBytes 2752 296 608
                  (cell64 outLenPtr 0#64 ⋆ R0 ⋆ Eq ((Int.toBytes 1 (0#8).toInt).At ctPtr)) mCt
                  (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
                  (by have := sep_eq_m_elim hm1 hmCt; fperm this)
                rw [SSL_HANDSHAKE.slice_read_aead] at hfRa
                refine ⟨hs.read_aead, _,
                  by simpa [show (BitVec.ofNat 64 296 : BitVec 64) = 296#64 from rfl] using hfRa,
                  ?_⟩
                rw [ite_eq_right (by simp [h80.2.2.2.1, h80.2.2.2.2]), ite_eq_left hlt16]
                exact ⟨rfl, rfl⟩
              · rw [ite_eq_right hlt16] at h16
                rcases h16 with ⟨c, keys, R_open, hinv, hdisj1, hvt, hmOpen, hopenMatch⟩
                cases hout : bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
                    (b0 :: b1 :: b2 :: b3 :: b4 :: rest) with
                | err al =>
                  rw [hout] at hopenMatch
                  refine app_recv_open_err_wp ro Γ Ψ hOpen hEmit (al := al) hd0 hst14
                    (bsslOpenOutcome_err_pos hout) hm0
                    (fun ctPtr ctBs mCtAll mCt hctL hctRo hmCtAll hmCt => ?_) hopenMatch
                  have hctNe0 := stackalloc_ptr_ne_zero (by omega) hnr1 hctRo hmCtAll
                  have hctRo0 := ct_ro_of_init hctL hctRo 0#8
                  dsimp only [bsslTlsOpenRecordSpec]; rw [ite_eq_right hshort]
                  refine ⟨b0 :: b1 :: b2 :: b3 :: b4 :: rest, hrecL,
                    bytesReadable_of_sep_eq_l hbr1 hctRo0 hmCt, ?_⟩
                  dsimp only
                  rw [ite_eq_right h5w, ite_eq_right (by simp [hver.1, hver.2]), ite_eq_right hmaxW,
                    ite_eq_right (by simp [h80.1, h80.2.1, h80.2.2.1, hctNe0])]
                  have hmOpenCt : (Eq (hs.At hsPtr) ⋆
                      Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆
                      (R_open ⋆ Eq ((Int.toBytes 1 (0#8).toInt).At ctPtr))) mCt := by
                    have := sep_eq_m_elim hmOpen hmCt; fperm this
                  have hfRa := sep_slice_focus hsPtr hs.toBytes 2752 296 608
                    (Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆
                      (R_open ⋆ Eq ((Int.toBytes 1 (0#8).toInt).At ctPtr))) mCt
                    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hmOpenCt)
                  rw [SSL_HANDSHAKE.slice_read_aead] at hfRa
                  refine ⟨hs.read_aead, _,
                    by simpa [show (BitVec.ofNat 64 296 : BitVec 64) = 296#64 from rfl] using hfRa,
                    ?_⟩
                  rw [ite_eq_right (by simp [h80.2.2.2.1, h80.2.2.2.2]), ite_eq_right hlt16]
                  refine ⟨c, keys, _, hinv, inter_ro_empty_of_sep_bytes hdisj1 hmCt hctRo0, hvt,
                    by simpa [show (BitVec.ofNat 64 296 : BitVec 64) = 296#64 from rfl] using
                      (by fperm hfRa : (Eq (hs.read_aead.At (hsPtr + BitVec.ofNat 64 296)) ⋆
                        Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ _) mCt), ?_⟩
                  rw [hout]; exact ⟨rfl, rfl⟩
                | ok content ctype =>
                  rw [hout] at hopenMatch
                  rcases hopenMatch with ⟨outCap, R, houtLe, hm1', hctCases⟩
                  by_cases hct21 : ctype = ssl3RtAlert
                  · rw [ite_eq_left hct21] at hctCases; subst hct21
                    exact app_recv_alert_wp ro Γ Ψ hOpen hMemcpy hMemzero hAlert hd0 hst14 hm0
                      hshort hrecL hwireEq hver hmaxW h80 hlt16 hinv hvt hout houtLe hctCases.1
                      hbr1 hnr1 hdisj1 hmOpen hm1' hctCases.2
                  · rw [ite_eq_right hct21] at hctCases
                    by_cases hct23 : ctype = ssl3RtApplicationData
                    · rw [ite_eq_left hct23] at hctCases; subst hct23
                      exact app_recv_appdata_wp ro Γ Ψ hOpen hEmit hMemzero hd0 hst14 hm0
                        hshort hrecL hwireEq hver hmaxW h80 hlt16 hinv hvt hout houtLe
                        hbr1 hnr1 hdisj1 hmOpen hm1' hctCases
                    · rw [ite_eq_right hct23] at hctCases
                      by_cases hct22 : ctype = ssl3RtHandshake
                      · rw [ite_eq_left hct22] at hctCases; subst hct22
                        by_cases hbuf : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64
                        · rw [ite_eq_left hbuf] at hctCases
                          exact app_recv_handshake_buffered_wp ro Γ Ψ hOpen hEmit hMemcpy hU24
                            hCtrl hd0 hst14 hm0 hshort hrecL hwireEq hver hmaxW h80 hlt16 hinv hvt
                            hout houtLe hbuf.1 hbuf.2 hbr1 hnr1 hdisj1 hmOpen hctCases
                        · rw [ite_eq_right hbuf] at hctCases
                          exact app_recv_handshake_direct_wp ro Γ Ψ hOpen hCtrl hd0 hst14 hm0
                            hshort hrecL hwireEq hver hmaxW h80 hlt16 hinv hvt hout houtLe hbuf
                            hbr1 hnr1 hdisj1 hmOpen hm1' hctCases
                      · rw [ite_eq_right hct22] at hctCases
                        exact app_recv_other_ctype_wp ro Γ Ψ hOpen hEmit hd0 hst14 hm0
                          hshort hrecL hwireEq hver hmaxW h80 hlt16 hinv hvt hout houtLe
                          hct21 hct23 hct22 hbr1 hnr1 hdisj1 hmOpen hm1' hctCases

#assert_std3 bssl_tls13_app_recv_record_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

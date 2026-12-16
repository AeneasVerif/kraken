/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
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
# FrameCalc V2.9 WP Proof of `cw_handle_hs_ctrl` (`Proofs.Ssl.Tls13Both`)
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
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem evalHsCtrlAux_fuel_irrel (isSrv : Bool) (buf : List UInt8) :
    ∀ n pos kuC kuD ack f1 f2, buf.length - pos = n → n ≤ f1 → n ≤ f2 →
      evalHsCtrlAux f1 isSrv buf pos kuC kuD ack = evalHsCtrlAux f2 isSrv buf pos kuC kuD ack := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos kuC kuD ack f1 f2 hn hf1 hf2
    by_cases hge : pos ≥ buf.length
    · cases f1 <;> cases f2 <;> simp [evalHsCtrlAux, hge]
    · rcases f1 with _ | f1'; · omega
      rcases f2 with _ | f2'; · omega
      simp only [evalHsCtrlAux, hge, ↓reduceIte]
      split; · rfl
      split; · rfl
      split
      · split; · rfl
        split; · rfl
        split; · rfl
        exact ih (buf.length - (pos + 4 + cwReadU24Nat buf (pos + 1))) (by omega) _ _ _ _ f1' f2'
          rfl (by omega) (by omega)
      · split
        · split; · rfl
          split; · rfl
          exact ih (buf.length - (pos + 4 + cwReadU24Nat buf (pos + 1))) (by omega) _ _ _ _ f1' f2'
            rfl (by omega) (by omega)
        · rfl

private theorem evalHsCtrlAux_kuDone_le :
    ∀ f isSrv buf pos kuC kuD ack,
      (∀ kuF a, evalHsCtrlAux f isSrv buf pos kuC kuD ack = .ok kuF a → kuD ≤ kuF) ∧
      (∀ kuF al, evalHsCtrlAux f isSrv buf pos kuC kuD ack = .err kuF al → kuD ≤ kuF) := by
  intro f; induction f with
  | zero =>
    intro isSrv buf pos kuC kuD ack
    simp only [evalHsCtrlAux]
    split
    · exact ⟨fun _ _ h => by injection h with h1; omega, fun _ _ h => by contradiction⟩
    · exact ⟨fun _ _ h => by contradiction, fun _ _ h => by injection h with h1; omega⟩
  | succ f ih =>
    intro isSrv buf pos kuC kuD ack
    simp only [evalHsCtrlAux]
    split
    · exact ⟨fun _ _ h => by injection h with h1; omega, fun _ _ h => by contradiction⟩
    · split
      · exact ⟨fun _ _ h => by contradiction, fun _ _ h => by injection h with h1; omega⟩
      · split
        · exact ⟨fun _ _ h => by contradiction, fun _ _ h => by injection h with h1; omega⟩
        · split
          · split
            · exact ⟨fun _ _ h => by contradiction, fun _ _ h => by injection h with h1; omega⟩
            · split
              · exact ⟨fun _ _ h => by contradiction, fun _ _ h => by injection h with h1; omega⟩
              · split
                · exact ⟨fun _ _ h => by contradiction, fun _ _ h => by injection h with h1; omega⟩
                · obtain ⟨h1, h2⟩ := ih isSrv buf (pos + 4 + cwReadU24Nat buf (pos + 1))
                    (kuC + 1) (kuD + 1) (ack || buf.getD (pos + 4) 0 == 1)
                  exact ⟨fun kuF a h => Nat.le_trans (Nat.le_succ _) (h1 kuF a h),
                    fun kuF al h => Nat.le_trans (Nat.le_succ _) (h2 kuF al h)⟩
          · split
            · split
              · exact ⟨fun _ _ h => by contradiction, fun _ _ h => by injection h with h1; omega⟩
              · split
                · exact ⟨fun _ _ h => by contradiction, fun _ _ h => by injection h with h1; omega⟩
                · exact ih isSrv buf (pos + 4 + cwReadU24Nat buf (pos + 1)) kuC kuD ack
            · exact ⟨fun _ _ h => by contradiction, fun _ _ h => by injection h with h1; omega⟩

private theorem rotateTrafficSecretN_succ (h : Tls13Hash) (n : Nat) (sec : List UInt8) :
    rotateTrafficSecretN h (n + 1) sec =
      Spec.rotateTrafficSecret h (rotateTrafficSecretN h n sec) := by
  induction n generalizing sec with
  | zero => rfl
  | succ k ih =>
    change rotateTrafficSecretN h (k + 1) (Spec.rotateTrafficSecret h sec) = _
    rw [ih]
    rfl

private theorem c0ArrToBytes_fromBytes_u8_n (n : Nat) (bs : List UInt8) (hl : bs.length = n) :
    c0ArrToByteList (c0ArrFromBytes (c0ScalarFromBytes 8) 1 n bs) = bs := by
  dsimp only [c0ArrToByteList]
  refine c0ArrToBytes_fromBytes 1 n (c0ScalarToBytes 1 8) (c0ScalarFromBytes 8)
    (fun x => by simp [c0ScalarToBytes, toBytes_1_bv8]) ?_ bs (by omega)
  intro b hb
  rcases b with _ | ⟨x, _ | _⟩ <;> simp at hb
  simp only [c0ScalarToBytes, c0ScalarFromBytes, toBytes_1_bv8]
  have h1 : (BitVec.ofInt 8 (Int.ofBytes [x])).toNat = x.toNat := by
    have hlt := x.toBitVec.isLt
    rw [show Int.ofBytes [x] = (x.toNat : Int) by simp [Int.ofBytes], BitVec.toNat_ofInt]
    dsimp only [UInt8.toNat] at hlt ⊢; omega
  rw [h1, UInt8.ofNat_toNat]

private theorem c0ArrSetPrefix_take {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8)
    (hle : bs.length ≤ n) :
    (c0ArrToByteList (c0ArrSetPrefix xs bs)).take bs.length = bs := by
  unfold c0ArrSetPrefix
  have hlen : (bs ++ (c0ArrToByteList xs).drop bs.length).length = n := by
    rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega
  rw [c0ArrToBytes_fromBytes_u8_n n _ hlen, List.take_append_of_le_length (Nat.le_refl _),
    List.take_of_length_le (Nat.le_refl _)]

private theorem c0ArrSetPrefix_idem {n : Nat} (xs : C0Arr (BitVec 8) n) (s1 s2 : List UInt8)
    (h1 : s1.length ≤ n) (heq : s1.length = s2.length) :
    c0ArrSetPrefix (c0ArrSetPrefix xs s1) s2 = c0ArrSetPrefix xs s2 := by
  unfold c0ArrSetPrefix
  have hlen1 : (s1 ++ (c0ArrToByteList xs).drop s1.length).length = n := by
    rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega
  rw [c0ArrToBytes_fromBytes_u8_n n _ hlen1, ← heq, List.drop_append,
    List.drop_of_length_le (Nat.le_refl _), List.nil_append, Nat.sub_self, List.drop_zero]

private theorem bv64_zext32_cwU24_lt (bs : List UInt8) (off : Nat) :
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

private theorem rotateTrafficSecret_length (h : Tls13Hash) (sec : List UInt8) :
    (Spec.rotateTrafficSecret h sec).length = h.digestLen :=
  hkdfExpandLabel_length h sec labelTrafficUpd [] h.digestLen (by cases h <;> decide)

private theorem rotateTrafficSecretN_length (h : Tls13Hash) (n : Nat) (sec : List UInt8)
    (hs : sec.length = h.digestLen) : (rotateTrafficSecretN h n sec).length = h.digestLen := by
  induction n with
  | zero => exact hs
  | succ k _ => rw [rotateTrafficSecretN_succ]; exact rotateTrafficSecret_length h _

private theorem digestLen_le_48 (h : Tls13Hash) : h.digestLen ≤ 48 := by
  cases h <;> decide

private theorem hs_rot_fields_eq (hs : SSL_HANDSHAKE) (sec : C0Arr (BitVec 8) 48)
    (actx : SSL_AEAD_CTX) (ku : BitVec 32) :
    let h := ((hs.set_read_traffic_secret sec).set_read_aead actx).set_key_update_count ku
    h.dead = hs.dead ∧ h.state = hs.state ∧ h.is_server = hs.is_server ∧
    h.cipher_id = hs.cipher_id ∧ h.hash_len = hs.hash_len ∧ h.key_len = hs.key_len ∧
    h.method = hs.method ∧ h.key_update_count = ku ∧ h.read_traffic_secret = sec ∧
    h.read_aead = actx :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def HsCtrlRotEnv (ro : RoState) (hs : SSL_HANDSHAKE) (m : Mem 64)
    (kuDone : Nat) (hsL : SSL_HANDSHAKE) : Prop :=
  ∃ (c : Tls13Cipher) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop)
    (rdActxL : SSL_AEAD_CTX),
    cipherIdToCipher? hs.cipher_id = some c ∧
    hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
    hs.key_len = BitVec.ofNat 8 c.keyLen ∧
    hs.method ≠ 0#64 ∧ m.inter ro.mem = ∅ ∧
    (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧ EvpAeadCipherRo ro c ∧
    let rdSecL := rotateTrafficSecretN c.hash kuDone
      ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)
    SslAeadCtxInv ro rdActxL c (Tls13.deriveTrafficKeys c rdSecL) 0 ∧
    rdActxL.ctx._pad0 = hs.read_aead.ctx._pad0 ∧
    rdActxL._pad0 = 0#32 ∧
    hsL = ((hs.set_read_traffic_secret
      (c0ArrSetPrefix hs.read_traffic_secret rdSecL)).set_read_aead
        rdActxL).set_key_update_count (hs.key_update_count + BitVec.ofNat 32 kuDone)

private theorem cw_hs_ctrl_dom_ro {ro : RoState} {hsPtr bufPtr plen : BitVec 64}
    {hs hs' : SSL_HANDSHAKE} {bufBs : List UInt8} {extraCap : Nat} {R : Mem 64 → Prop}
    {m mL : Mem 64}
    (hm0 : (Eq (hs.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆ region (bufPtr + plen) extraCap ⋆ R) m)
    (hdisj : m.inter ro.mem = ∅)
    (hmL : (Eq (hs'.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆ region (bufPtr + plen) extraCap ⋆
      fun mr => R mr ∧ (m.inter ro.mem = ∅ → mr.inter ro.mem = ∅)) mL) :
    mL.inter ro.mem = ∅ := by
  rcases sep_iff.mp hm0 with ⟨m0abc, _, hu0, _, h0abc, _⟩
  rcases sep_iff.mp h0abc with ⟨m0ab, m0c, hu01, _, h0ab, ⟨bs0c, hl0c, rfl⟩⟩
  rcases sep_iff.mp h0ab with ⟨_, _, hu02, _, rfl, rfl⟩
  rcases sep_iff.mp hmL with ⟨mLabc, mLR, huL, _, hLabc, _, hdLR⟩
  rcases sep_iff.mp hLabc with ⟨mLab, mLc, huL1, _, hLab, ⟨bsLc, hlLc, rfl⟩⟩
  rcases sep_iff.mp hLab with ⟨_, _, huL2, _, rfl, rfl⟩
  refine mem_inter_empty_iff.mpr fun k hk => ?_
  rw [← huL] at hk
  rcases ExtHashMap.mem_union_iff.mp hk with hLabck | hLRk
  · refine mem_inter_empty_iff.mp hdisj k (hu0 ▸ ExtHashMap.mem_union_iff.mpr (Or.inl ?_))
    rw [← huL1] at hLabck; rw [← hu01]
    rcases ExtHashMap.mem_union_iff.mp hLabck with hLabk | hLck
    · apply ExtHashMap.mem_union_iff.mpr; left
      rw [← huL2] at hLabk; rw [← hu02]
      rcases ExtHashMap.mem_union_iff.mp hLabk with hHsk | hBk
      · apply ExtHashMap.mem_union_iff.mpr; left
        simpa [mem_At_iff, SSL_HANDSHAKE.toBytes_length] using hHsk
      · exact ExtHashMap.mem_union_iff.mpr (Or.inr hBk)
    · apply ExtHashMap.mem_union_iff.mpr; right
      simpa [mem_At_iff, hl0c, hlLc] using hLck
  · exact mem_inter_empty_iff.mp (hdLR hdisj) k hLRk

private theorem cw_hs_ctrl_rot_fields {ro : RoState} {hs hsL : SSL_HANDSHAKE} {m : Mem 64}
    {kuDone : Nat} {c : Tls13Cipher} (hcid : cipherIdToCipher? hs.cipher_id = some c)
    (hzero : kuDone = 0 → hsL = hs ∧ m = m)
    (hrotEnv : 0 < kuDone → HsCtrlRotEnv ro hs m kuDone hsL) :
    hsL.cipher_id = hs.cipher_id ∧ hsL.hash_len = hs.hash_len ∧
    hsL.key_len = hs.key_len ∧ hsL.method = hs.method ∧
    hsL.read_aead.ctx._pad0 = hs.read_aead.ctx._pad0 ∧
    (c0ArrToByteList hsL.read_traffic_secret).take c.hash.digestLen =
      rotateTrafficSecretN c.hash kuDone
        ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen) ∧
    (∀ s2 : List UInt8, s2.length = c.hash.digestLen →
      c0ArrSetPrefix hsL.read_traffic_secret s2 =
        c0ArrSetPrefix hs.read_traffic_secret s2) := by
  by_cases hk0 : kuDone = 0
  · obtain ⟨rfl, _⟩ := hzero hk0
    refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [hk0, rotateTrafficSecretN], fun _ _ => rfl⟩
  · rcases hrotEnv (by omega) with ⟨c2, _, _, rdActxL, hcid2, _, _, _, _, _, _, _, hp0, _, rfl⟩
    have hcEq : c2 = c := Option.some.inj (hcid2.symm.trans hcid)
    subst c2
    let secL := rotateTrafficSecretN c.hash kuDone
      ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)
    have hsecL : secL.length = c.hash.digestLen :=
      rotateTrafficSecretN_length c.hash kuDone _
        (List.length_take_of_le (by rw [c0ArrToByteList_length]; exact digestLen_le_48 c.hash))
    refine ⟨rfl, rfl, rfl, rfl, hp0, ?_, fun s2 hs2 => ?_⟩
    · change (c0ArrToByteList (c0ArrSetPrefix hs.read_traffic_secret secL)).take
        c.hash.digestLen = secL
      rw [← hsecL, c0ArrSetPrefix_take _ _ (by rw [hsecL]; exact digestLen_le_48 c.hash)]
    · exact c0ArrSetPrefix_idem hs.read_traffic_secret _ s2
        (by rw [hsecL]; exact digestLen_le_48 c.hash) (by rw [hsecL]; omega)

private theorem cw_hs_ctrl_post_eq {ro : RoState} {hs hsL : SSL_HANDSHAKE} {m : Mem 64}
    {kuDone : Nat} {c : Tls13Cipher} {actx' : SSL_AEAD_CTX}
    (hkuEq : hsL.key_update_count = hs.key_update_count + BitVec.ofNat 32 kuDone)
    (hzero : kuDone = 0 → hsL = hs ∧ m = m)
    (hrotEnv : 0 < kuDone → HsCtrlRotEnv ro hs m kuDone hsL)
    (hsecEq : Spec.rotateTrafficSecret c.hash
      ((c0ArrToByteList hsL.read_traffic_secret).take c.hash.digestLen) =
      rotateTrafficSecretN c.hash (kuDone + 1)
        ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen))
    (hset : ∀ s2 : List UInt8, s2.length = c.hash.digestLen →
      c0ArrSetPrefix hsL.read_traffic_secret s2 = c0ArrSetPrefix hs.read_traffic_secret s2) :
    (((hsL.set_key_update_count 0#32).set_read_traffic_secret
      (c0ArrSetPrefix hsL.read_traffic_secret
        (Spec.rotateTrafficSecret c.hash
          ((c0ArrToByteList hsL.read_traffic_secret).take c.hash.digestLen)))).set_read_aead
      actx').set_key_update_count (hsL.key_update_count + 1#32) =
    ((hs.set_read_traffic_secret
      (c0ArrSetPrefix hs.read_traffic_secret
        (rotateTrafficSecretN c.hash (kuDone + 1)
          ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)))).set_read_aead
      actx').set_key_update_count (hs.key_update_count + BitVec.ofNat 32 (kuDone + 1)) := by
  have h1 : c0ArrSetPrefix hsL.read_traffic_secret
      (Spec.rotateTrafficSecret c.hash
        ((c0ArrToByteList hsL.read_traffic_secret).take c.hash.digestLen)) =
      c0ArrSetPrefix hs.read_traffic_secret
        (rotateTrafficSecretN c.hash (kuDone + 1)
          ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)) := by
    rw [hsecEq]
    exact hset _ (rotateTrafficSecretN_length c.hash (kuDone + 1) _
      (List.length_take_of_le (by rw [c0ArrToByteList_length]; exact digestLen_le_48 c.hash)))
  have hkuAdd : hsL.key_update_count + 1#32 =
      hs.key_update_count + BitVec.ofNat 32 (kuDone + 1) := by
    rw [hkuEq, BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases hk0 : kuDone = 0
  · obtain ⟨rfl, _⟩ := hzero hk0; rw [h1, hkuAdd]; rfl
  · rcases hrotEnv (by omega) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    rw [h1, hkuAdd]; rfl

private theorem cw_hs_ctrl_extract_rot {ro : RoState}
    {hsPtr bufPtr plen outReplyLenPtr : BitVec 64} {hs : SSL_HANDSHAKE} {bufBs : List UInt8}
    {extraCap : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {kuDone : Nat}
    (hout :
      match evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs with
      | .err kuCount alert =>
        (kuCount = 0 →
          bsslTls13FailEmitSpec ro (hsPtr, BitVec.ofNat 32 alert.toNat, bufPtr,
            outReplyLenPtr, 0#8, ()) m Q X) ∧
        (0 < kuCount →
          ∃ (c : Tls13Cipher) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
            cipherIdToCipher? hs.cipher_id = some c ∧
            hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
            hs.key_len = BitVec.ofNat 8 c.keyLen ∧
            hs.method ≠ 0#64 ∧ m.inter ro.mem = ∅ ∧
            (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧ EvpAeadCipherRo ro c ∧
            let rdSec := rotateTrafficSecretN c.hash kuCount
              ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)
            ∀ (rdActx' : SSL_AEAD_CTX) (mMid : Mem 64),
              SslAeadCtxInv ro rdActx' c (Tls13.deriveTrafficKeys c rdSec) 0 →
              rdActx'.ctx._pad0 = hs.read_aead.ctx._pad0 → rdActx'._pad0 = 0#32 →
              let hsMid := ((hs.set_read_traffic_secret
                (c0ArrSetPrefix hs.read_traffic_secret rdSec)).set_read_aead
                  rdActx').set_key_update_count
                    (hs.key_update_count + BitVec.ofNat 32 kuCount)
              (Eq (hsMid.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆
                region (bufPtr + plen) extraCap ⋆ R) mMid →
              bsslTls13FailEmitSpec ro (hsPtr, BitVec.ofNat 32 alert.toNat, bufPtr,
                outReplyLenPtr, 0#8, ()) mMid Q X)
      | .ok kuCount needAck =>
        let finish := fun (mF : Mem 64) =>
          if needAck then
            bsslTls13SendKeyUpdateSpec ro (hsPtr, 0#8, bufPtr, outReplyLenPtr, ()) mF
              (fun (krc, ()) m2 => Q (if krc = 1#32 then 2#32 else krc, ()) m2) X
          else Q (2#32, ()) mF
        if kuCount = 0 then finish m
        else
          ∃ (c : Tls13Cipher) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
            cipherIdToCipher? hs.cipher_id = some c ∧
            hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
            hs.key_len = BitVec.ofNat 8 c.keyLen ∧
            hs.method ≠ 0#64 ∧ m.inter ro.mem = ∅ ∧
            (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧ EvpAeadCipherRo ro c ∧
            let rdSec := rotateTrafficSecretN c.hash kuCount
              ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)
            ∀ (rdActx' : SSL_AEAD_CTX) (mMid : Mem 64),
              SslAeadCtxInv ro rdActx' c (Tls13.deriveTrafficKeys c rdSec) 0 →
              rdActx'.ctx._pad0 = hs.read_aead.ctx._pad0 → rdActx'._pad0 = 0#32 →
              let hsMid := ((hs.set_read_traffic_secret
                (c0ArrSetPrefix hs.read_traffic_secret rdSec)).set_read_aead
                  rdActx').set_key_update_count
                    (hs.key_update_count + BitVec.ofNat 32 kuCount)
              (Eq (hsMid.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆
                region (bufPtr + plen) extraCap ⋆ R) mMid →
              finish mMid)
    (hok : ∀ kuF a, evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs = .ok kuF a →
      kuDone + 1 ≤ kuF)
    (herr : ∀ kuF al, evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs =
      .err kuF al → kuDone + 1 ≤ kuF) :
    ∃ (c : Tls13Cipher) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
      cipherIdToCipher? hs.cipher_id = some c ∧
      hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
      hs.key_len = BitVec.ofNat 8 c.keyLen ∧
      hs.method ≠ 0#64 ∧ m.inter ro.mem = ∅ ∧
      (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧ EvpAeadCipherRo ro c := by
  cases hev : evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs with
  | err kuF al =>
    rw [hev] at hout
    have hpos : 0 < kuF := Nat.lt_of_lt_of_le (Nat.zero_lt_succ kuDone) (herr kuF al hev)
    rcases hout.2 hpos with ⟨c, meth, R_ro, h1, h2, h3, h4, h5, h6, h7, _⟩
    exact ⟨c, meth, R_ro, h1, h2, h3, h4, h5, h6, h7⟩
  | ok kuF ack =>
    rw [hev] at hout; dsimp only at hout
    have hpos : kuF ≠ 0 := by have := hok kuF ack hev; omega
    rw [ite_eq_right hpos] at hout
    rcases hout with ⟨c, meth, R_ro, h1, h2, h3, h4, h5, h6, h7, _⟩
    exact ⟨c, meth, R_ro, h1, h2, h3, h4, h5, h6, h7⟩

private theorem cw_hs_ctrl_ku_eval (hs : SSL_HANDSHAKE) (bufBs : List UInt8)
    (plen pos : BitVec 64) (kuDone : Nat) (needAck : BitVec 8) (ackB : Bool)
    (hbufL : bufBs.length = plen.toNat) (hfit : pos.toNat + 4 + cwReadU24Nat bufBs (pos.toNat + 1) ≤
      plen.toNat)
    (hnextNat : (pos + 4 + BitVec.setWidth 64
      (cwReadU24Bv (bufBs.getD (pos.toNat + 1) 0)
        (bufBs.getD (pos.toNat + 1 + 1) 0)
        (bufBs.getD (pos.toNat + 1 + 2) 0))).toNat =
      pos.toNat + 4 + cwReadU24Nat bufBs (pos.toNat + 1))
    (hevalEq : evalHsCtrlAux (plen.toNat - pos.toNat - 1) (hs.is_server ≠ 0#8) bufBs
      (pos.toNat + 4 + cwReadU24Nat bufBs (pos.toNat + 1))
      (hs.key_update_count.toNat + kuDone + 1) (kuDone + 1)
      (decide (needAck ≠ 0#8) || (bufBs.getD (pos.toNat + 4) 0 == 1)) =
      evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs)
    (hackB : (decide (needAck ≠ 0#8) || (bufBs[pos.toNat + 4]?.getD 0 == 1)) = ackB) :
    evalHsCtrlAux (plen.toNat - (pos + 4 + BitVec.setWidth 64
      (cwReadU24Bv (bufBs.getD (pos.toNat + 1) 0)
        (bufBs.getD (pos.toNat + 1 + 1) 0)
        (bufBs.getD (pos.toNat + 1 + 2) 0))).toNat)
      (hs.is_server ≠ 0#8) bufBs
      (pos + 4 + BitVec.setWidth 64
        (cwReadU24Bv (bufBs.getD (pos.toNat + 1) 0)
          (bufBs.getD (pos.toNat + 1 + 1) 0)
          (bufBs.getD (pos.toNat + 1 + 2) 0))).toNat
      (hs.key_update_count.toNat + (kuDone + 1)) (kuDone + 1) ackB =
      evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs := by
  rw [hnextNat,
    evalHsCtrlAux_fuel_irrel (hs.is_server ≠ 0#8) bufBs
      (bufBs.length - (pos.toNat + 4 + cwReadU24Nat bufBs (pos.toNat + 1)))
      (pos.toNat + 4 + cwReadU24Nat bufBs (pos.toNat + 1)) _ _ _
      (plen.toNat - (pos.toNat + 4 + cwReadU24Nat bufBs (pos.toNat + 1)))
      (plen.toNat - pos.toNat - 1) rfl (by omega) (by omega)]
  rw [← hackB, ← Nat.add_assoc]; exact hevalEq

private theorem cw_hs_ctrl_byte_load_eq (bufBs : List UInt8) (pos : BitVec 64)
    (h4 : pos.toNat + 4 < bufBs.length) (hmax : bufBs.length < 2 ^ 64) :
    BitVec.ofInt 8 (Int.ofBytes ((bufBs.drop (pos + 4#64).toNat).take 1)) =
      (bufBs.getD (pos.toNat + 4) 0).toBitVec := by
  have hp4Nat : (pos + 4#64).toNat = pos.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  have htk : (bufBs.drop (pos + 4#64).toNat).take 1 = [bufBs.getD (pos.toNat + 4) 0] := by
    rw [hp4Nat, List.drop_eq_getElem_cons h4, List.take_succ_cons, List.take_zero]
    dsimp only [List.getD]; rw [List.getElem?_eq_getElem h4]; rfl
  rw [htk]; exact FC.ofInt_ofBytes_singleton _

set_option maxHeartbeats 600000 in
/-- Unified WP soundness proof of `cw_handle_hs_ctrl` against `cwHandleHsCtrlSpec ro`. -/
public theorem cw_handle_hs_ctrl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hU24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    (hRot : Γ.Has "bssl_tls13_rotate_traffic_key" (bsslTls13RotateTrafficKeySpec ro))
    (hValNst : Γ.Has "cw_validate_nst" (cwValidateNstSpec ro))
    (hSendKu : Γ.Has "bssl_tls13_send_key_update" (bsslTls13SendKeyUpdateSpec ro)) :
    ∀ a m Q X, cwHandleHsCtrlSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ cw_handle_hs_ctrl_body a m Q X := by
  rintro ⟨hsPtr, bufPtr, plen, outReplyLenPtr, ⟨⟩⟩ m Q X
    ⟨hs, bufBs, extraCap, R, hv, hd0, hst14, hkuMax, hplenMax, hbufL, hm0, hout⟩
  have hmax : bufBs.length < 2 ^ 64 := by omega
  let RRo : Mem 64 → Prop := fun mr => R mr ∧ (m.inter ro.mem = ∅ → mr.inter ro.mem = ∅)
  have hm0Ro : (Eq (hs.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆
      region (bufPtr + plen) extraCap ⋆ RRo) m := by
    rcases sep_iff.mp hm0 with ⟨mL, mR, hu, hd, hL, hR⟩
    have hdisjR : m.inter ro.mem = ∅ → mR.inter ro.mem = ∅ := fun hdisj =>
      mem_inter_empty_iff.mpr fun k hk =>
        mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
    exact sep_iff.mpr ⟨mL, mR, hu, hd, hL, hR, hdisjR⟩
  let InvCtrl : Tup Val [i64, i8] → Mem 64 → Prop := fun (pos, needAck, ()) mL =>
    ∃ (kuDone : Nat) (hsL : SSL_HANDSHAKE),
      pos.toNat ≤ plen.toNat ∧
      hsL.dead = 0#8 ∧ hsL.state = 14#32 ∧ hsL.is_server = hs.is_server ∧
      hsL.key_update_count = hs.key_update_count + BitVec.ofNat 32 kuDone ∧
      (kuDone = 0 ∨ hs.key_update_count.toNat + kuDone ≤ 32) ∧
      (kuDone = 0 → hsL = hs ∧ mL = m) ∧
      (0 < kuDone → HsCtrlRotEnv ro hs m kuDone hsL) ∧
      (Eq (hsL.toBytes.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆
        region (bufPtr + plen) extraCap ⋆ RRo) mL ∧
      evalHsCtrlAux (plen.toNat - pos.toNat) (hs.is_server ≠ 0#8) bufBs pos.toNat
        (hs.key_update_count.toNat + kuDone) kuDone (needAck ≠ 0#8) =
        evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs
  unfold Func.wpRoInd cw_handle_hs_ctrl_body
  refine wpRoInd_loop_inv InvCtrl (fun (pos, _, ()) _ => plen.toNat - pos.toNat)
    (fun J hJ => ?_) (fun J (pos, needAck, ()) mL hInv hIH => ?_)
  · sym => fsteps_nogrp; tactic =>
      refine ⟨0, hs, Nat.zero_le _, hd0, hst14, rfl, by simp, Or.inl rfl, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd h (Nat.lt_irrefl 0), hm0Ro, ?_⟩
      simp [evalHsCtrl, hbufL]
  · rcases hInv with ⟨kuDone, hsL, hposLe, hdL, hstL, hisL, hkuEq, hkuBound, hzero, hrotEnv,
      hmL, hevalEq⟩
    dsimp only [Blocks.get_here]
    have hmLPlain : (Eq (hsL.toBytes.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆
        region (bufPtr + plen) extraCap ⋆ R) mL := sep_mono_r (fun _ h => h.1) hmL
    have hkuNat : hsL.key_update_count.toNat = hs.key_update_count.toNat + kuDone := by
      rw [hkuEq, BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases hkuBound with rfl | hle
      · simp [Nat.mod_eq_of_lt hs.key_update_count.isLt]
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hFailHere : ∀ (al : UInt8),
        evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs = .err kuDone al →
        bsslTls13FailEmitSpec ro
          (hsPtr, BitVec.ofNat 32 al.toNat, bufPtr, outReplyLenPtr, 0#8, ()) mL Q X := by
      intro al hev
      rw [hev] at hout
      by_cases hk0 : kuDone = 0
      · obtain ⟨_, rfl⟩ := hzero hk0; exact hout.1 hk0
      · have hpos : 0 < kuDone := by omega
        rcases hout.2 hpos with ⟨c, _, _, hcid, _, _, _, _, _, _, hmid⟩
        rcases hrotEnv hpos with ⟨c2, _, _, rdActxL, hcid2, _, _, _, _, _, _, hinv, hp0, hp1, rfl⟩
        have hcEq : c2 = c := Option.some.inj (hcid2.symm.trans hcid)
        subst hcEq
        exact hmid rdActxL mL hinv hp0 hp1 hmLPlain
    by_cases hlt : pos.toNat < plen.toNat
    · have hfuel : plen.toNat - pos.toNat = (plen.toNat - pos.toNat - 1) + 1 := by omega
      rw [hfuel] at hevalEq
      simp only [evalHsCtrlAux, show ¬ (pos.toNat ≥ bufBs.length) by omega, ↓reduceIte] at hevalEq
      by_cases h4 : pos.toNat + 4 > plen.toNat
      · rw [ite_eq_left (by omega : pos.toNat + 4 > bufBs.length)] at hevalEq
        have hf50 := hFailHere sslAdDecodeError hevalEq.symm
        have hltBv : plen.toNat < (pos + 4#64).toNat := by
          rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        sym => fsteps_nogrp; all_goals ftactic =>
          first
          | exact wpRoInd_call_post hEmit hf50 fun r m' hr => hr
          | omega
      · rw [ite_eq_right (by omega : ¬ pos.toNat + 4 > bufBs.length)] at hevalEq
        have hbrL : BytesReadable ro mL bufPtr bufBs := bytesReadable_of_sep (by fperm hmLPlain)
        have hmtLoad : loadVal (roLoadMem ro.mem mL) i8 (bufPtr + pos) =
            some (bufBs.getD pos.toNat 0).toBitVec := by
          have hp : pos.toNat < bufBs.length := by omega
          have h := load_byte_of_bytesReadable hbrL hp hmax
          have hpBv : BitVec.ofNat 64 pos.toNat = pos := by apply BitVec.eq_of_toNat_eq; simp
          simpa [hpBv, List.getD, List.getElem?_eq_getElem hp] using h
        have hp1Bv : bufPtr + pos + 1#64 = bufPtr + BitVec.ofNat 64 (pos.toNat + 1) := by
          rw [BitVec.add_assoc]; rfl
        sym => fsteps_nogrp; ftactic =>
          refine ⟨(bufBs.getD pos.toNat 0).toBitVec, by simpa using hmtLoad, ?_⟩
          sym => fsteps_nogrp; ftactic =>
            refine call_cw_read_u24 hU24 hbrL (off := pos.toNat + 1) (by omega) hmax
              (by simp [Arg.val, hp1Bv]) ?_
            obtain ⟨hmlNat, hmlLt⟩ := bv64_zext32_cwU24_lt bufBs (pos.toNat + 1)
            let mt := bufBs.getD pos.toNat 0
            let ml := cwReadU24Nat bufBs (pos.toNat + 1)
            have h4' : (4 : BitVec 64).toNat = 4 := rfl
            have hmlBvNat : (cwReadU24Bv (bufBs.getD (pos.toNat + 1) 0)
                (bufBs.getD (pos.toNat + 1 + 1) 0) (bufBs.getD (pos.toNat + 1 + 2) 0)).toNat =
                ml := cwReadU24Bv_toNat _ _ _
            have hnextNat : (pos + (4 : BitVec 64) + BitVec.setWidth 64
                (cwReadU24Bv (bufBs.getD (pos.toNat + 1) 0) (bufBs.getD (pos.toNat + 1 + 1) 0)
                  (bufBs.getD (pos.toNat + 1 + 2) 0))).toNat = pos.toNat + 4 + ml := by
              rw [BitVec.toNat_add, BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl,
                hmlNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            by_cases hmlOob : pos.toNat + 4 + ml > plen.toNat
            · rw [ite_eq_left (by omega : pos.toNat + 4 + ml > bufBs.length)] at hevalEq
              have hf50 := hFailHere sslAdDecodeError hevalEq.symm
              sym => fsteps_nogrp; all_goals ftactic =>
                first
                | exact wpRoInd_call_post hEmit hf50 fun r m' hr => hr
                | omega
            · rw [ite_eq_right (by omega : ¬ pos.toNat + 4 + ml > bufBs.length)] at hevalEq
              have hmlFitBv : ¬ (plen < pos + (4 : BitVec 64) + BitVec.setWidth 64
                  (cwReadU24Bv (bufBs.getD (pos.toNat + 1) 0) (bufBs.getD (pos.toNat + 1 + 1) 0)
                    (bufBs.getD (pos.toNat + 1 + 2) 0))) := by
                rw [BitVec.lt_def, hnextNat]; omega
              by_cases hmt24 : mt = tls3MtKeyUpdate
              · rw [ite_eq_left (beq_iff_eq.mpr hmt24)] at hevalEq
                have hmtBv : mt.toBitVec = 24#8 := by rw [hmt24]; rfl
                have hloadKu : loadVal (roLoadMem ro.mem mL) i32 (hsPtr + BitVec.ofInt 64 24) =
                    some hsL.key_update_count :=
                  loadVal_bits_mem_off ro hsPtr hsL.toBytes 2752 24 32 hsL.key_update_count _ mL
                    (SSL_HANDSHAKE.toBytes_length hsL) (by decide) (by decide)
                    (SSL_HANDSHAKE.slice_key_update_count hsL) (by fperm hmL)
                have hnextKuNat : (hsL.key_update_count + 1#32).toNat =
                    hs.key_update_count.toNat + kuDone + 1 := by
                  rw [BitVec.toNat_add, hkuNat, show (1#32 : BitVec 32).toNat = 1 from rfl]
                  rcases hkuBound with rfl | hle
                  · rw [Nat.mod_eq_of_lt (by omega)]
                  · rw [Nat.mod_eq_of_lt (by omega)]
                sym => fsteps_nogrp; ftactic =>
                  refine ⟨hsL.key_update_count, by simpa using hloadKu, ?_⟩
                  by_cases hcap : hs.key_update_count.toNat + kuDone + 1 > tls13MaxKeyUpdates
                  · rw [ite_eq_left hcap] at hevalEq
                    have hf10 := hFailHere sslAdUnexpectedMessage hevalEq.symm
                    have hkuGt32 : 32#32 < hsL.key_update_count + 1#32 := by
                      rw [BitVec.lt_def, hnextKuNat, show (32#32 : BitVec 32).toNat = 32 from rfl]
                      dsimp only [tls13MaxKeyUpdates] at hcap; omega
                    sym => fsteps_nogrp; all_goals ftactic =>
                      first
                      | exact wpRoInd_call_post hEmit hf10 fun r m' hr => hr
                      | (dsimp only [tls13MaxKeyUpdates] at hcap; omega)
                  · rw [ite_eq_right hcap] at hevalEq
                    have hkuLe32 : ¬ (32#32 < hsL.key_update_count + 1#32) := by
                      rw [BitVec.lt_def, hnextKuNat, show (32#32 : BitVec 32).toNat = 32 from rfl]
                      dsimp only [tls13MaxKeyUpdates] at hcap; omega
                    by_cases hml1 : ml ≠ 1
                    · rw [ite_eq_left (bne_iff_ne.mpr hml1)] at hevalEq
                      have hf50 := hFailHere sslAdDecodeError hevalEq.symm
                      have hmlNe1 : BitVec.setWidth 64 (cwReadU24Bv (bufBs.getD (pos.toNat + 1) 0)
                          (bufBs.getD (pos.toNat + 1 + 1) 0)
                          (bufBs.getD (pos.toNat + 1 + 2) 0)) ≠ 1#64 := by
                        intro h; apply hml1; have := congrArg BitVec.toNat h
                        rwa [hmlNat] at this
                      sym => fsteps_nogrp; all_goals ftactic =>
                        first
                        | exact wpRoInd_call_post hEmit hf50 fun r m' hr => hr
                        | (dsimp only [tls13MaxKeyUpdates] at hcap; omega)
                    · have hmlEq1 : ml = 1 := Classical.not_not.mp hml1
                      rw [ite_eq_right (show ¬ (ml != 1) = true from by simp [hmlEq1])] at hevalEq
                      have hmlBv1 : BitVec.setWidth 64 (cwReadU24Bv (bufBs.getD (pos.toNat + 1) 0)
                          (bufBs.getD (pos.toNat + 1 + 1) 0)
                          (bufBs.getD (pos.toNat + 1 + 2) 0)) = 1#64 := by
                        apply BitVec.eq_of_toNat_eq; dsimp only [ml] at hmlEq1; rw [hmlNat, hmlEq1]
                        rfl
                      let req := bufBs.getD (pos.toNat + 4) 0
                      have hreqLoad : loadVal (roLoadMem ro.mem mL) i8 (bufPtr + (pos + 4#64)) =
                          some req.toBitVec := by
                        have hp4 : pos.toNat + 4 < bufBs.length := by omega
                        have h := load_byte_of_bytesReadable hbrL hp4 hmax
                        have hp4Bv : pos + 4#64 = BitVec.ofNat 64 (pos.toNat + 4) := rfl
                        simpa [req, hp4Bv, List.getD, List.getElem?_eq_getElem hp4] using h
                      by_cases hreqBad : req.toNat > 1
                      · rw [ite_eq_left hreqBad] at hevalEq
                        have hf47 := hFailHere sslAdIllegalParameter hevalEq.symm
                        have hlt32 : 1#32 < BitVec.setWidth 32 req.toBitVec := by
                          rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
                          change 1 < req.toNat; exact hreqBad
                        sym => fsteps_nogrp; ftactic =>
                          refine ⟨req.toBitVec, by simpa using hreqLoad, ?_⟩
                          sym => fsteps_nogrp; ftactic =>
                            exact wpRoInd_call_post hEmit hf47 fun r m' hr => hr
                      · rw [ite_eq_right hreqBad] at hevalEq
                        have hle32 : ¬ (1#32 < BitVec.setWidth 32 req.toBitVec) := by
                          rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
                          change ¬ (1 < req.toNat); exact hreqBad
                        sym => fsteps_nogrp; ftactic =>
                          refine ⟨req.toBitVec, by simpa using hreqLoad, ?_⟩
                          obtain ⟨hokLe, herrLe⟩ := evalHsCtrlAux_kuDone_le
                            (plen.toNat - pos.toNat - 1) (hs.is_server ≠ 0#8) bufBs
                            (pos.toNat + 4 + ml) (hs.key_update_count.toNat + kuDone + 1)
                            (kuDone + 1) (decide (needAck ≠ 0#8) || req == 1)
                          obtain ⟨c, meth, R_ro, hcid, hhl, hkl, hmethNe, hdisj0, hmethRo,
                              haeadRo⟩ :=
                            cw_hs_ctrl_extract_rot (kuDone := kuDone) hout
                              (fun kuF a h => hokLe kuF a (hevalEq.trans h))
                              (fun kuF al h => herrLe kuF al (hevalEq.trans h))
                          have hhsLFields := cw_hs_ctrl_rot_fields hcid
                            (fun h => ⟨(hzero h).1, rfl⟩) hrotEnv
                          have hdisjL : mL.inter ro.mem = ∅ :=
                            cw_hs_ctrl_dom_ro hm0 hdisj0 hmL
                          clear hmLPlain
                          sym => fsteps_nogrp; ftactic =>
                            rename_i mPre hmPre hdisjPre
                            refine wpRoInd_call_m hRot ?_
                            dsimp only [vals, Arg.val, bsslTls13RotateTrafficKeySpec]
                            rw [ite_eq_right hv.1]
                            refine ⟨hsL.set_key_update_count 0#32,
                              Eq (bufBs.At bufPtr) ⋆ region (bufPtr + plen) extraCap ⋆ RRo,
                              hv, by fperm hmPre, ?_⟩
                            have hhl3248 : hs.hash_len = 32#8 ∨ hs.hash_len = 48#8 := by
                              rw [hhl]; cases c.hash <;> simp [Tls13Hash.digestLen]
                            have hklNat : hs.key_len.toNat = c.keyLen := by
                              rw [hkl, BitVec.toNat_ofNat]
                              cases c <;> decide
                            rw [ite_eq_right (by
                                change ¬ hsL.method = 0#64
                                rw [hhsLFields.2.2.2.1]; exact hmethNe),
                              ite_eq_right (by
                                change ¬ ((1 : BitVec 32) ≠ 0#32 ∧ 32 ≤ (0#32 : BitVec 32).toNat)
                                decide),
                              ite_eq_right (by
                                change ¬ (hsL.hash_len ≠ 32#8 ∧ hsL.hash_len ≠ 48#8)
                                rcases hhl3248 with h | h <;> simp [hhsLFields.2.1, h]),
                              show cipherIdToCipher? (hsL.set_key_update_count 0#32).cipher_id =
                                some c from by
                                  change cipherIdToCipher? hsL.cipher_id = some c
                                  rw [hhsLFields.1]; exact hcid]
                            refine ⟨hdisjPre,
                              by change hsL.hash_len = _; rw [hhsLFields.2.1]; exact hhl,
                              meth, R_ro,
                              by change (Eq (meth.At hsL.method) ⋆ R_ro) ro.mem
                                 rw [hhsLFields.2.2.2.1]; exact hmethRo, ?_⟩
                            rw [ite_eq_left (by
                              change hsL.key_len.toNat = c.keyLen
                              rw [hhsLFields.2.2.1]; exact hklNat)]
                            refine ⟨haeadRo, fun actx' mPost hinvP hp0P hp1P hmPost => ?_⟩
                            have hsecEq : Spec.rotateTrafficSecret c.hash
                                ((c0ArrToByteList (hsL.set_key_update_count
                                  0#32).read_traffic_secret).take c.hash.digestLen) =
                                rotateTrafficSecretN c.hash (kuDone + 1)
                                  ((c0ArrToByteList hs.read_traffic_secret).take
                                    c.hash.digestLen) := by
                              rw [rotateTrafficSecretN_succ, ← hhsLFields.2.2.2.2.2.1]; rfl
                            have hhsPostEq := cw_hs_ctrl_post_eq (actx' := actx') hkuEq
                              (fun h => ⟨(hzero h).1, rfl⟩) hrotEnv hsecEq
                              hhsLFields.2.2.2.2.2.2
                            let hsPost := ((hs.set_read_traffic_secret
                              (c0ArrSetPrefix hs.read_traffic_secret
                                (rotateTrafficSecretN c.hash (kuDone + 1)
                                  ((c0ArrToByteList hs.read_traffic_secret).take
                                    c.hash.digestLen)))).set_read_aead
                              actx').set_key_update_count
                              (hs.key_update_count + BitVec.ofNat 32 (kuDone + 1))
                            have hRotInv : HsCtrlRotEnv ro hs m (kuDone + 1) hsPost :=
                              ⟨c, meth, R_ro, actx', hcid, hhl, hkl, hmethNe, hdisj0, hmethRo,
                                haeadRo, by simpa [hsecEq] using hinvP,
                                hp0P.trans hhsLFields.2.2.2.2.1, hp1P, rfl⟩
                            have hldEq : BitVec.ofInt 8 (Int.ofBytes
                                ((bufBs.drop (pos + 4#64).toNat).take 1)) = req.toBitVec :=
                              cw_hs_ctrl_byte_load_eq bufBs pos (by omega) hmax
                            clear hmL hmPre
                            have hKuMem : ∀ (mP2 : Mem 64),
                                (Eq (((((hsL.set_key_update_count 0#32).set_read_traffic_secret
                                  (c0ArrSetPrefix hsL.read_traffic_secret
                                    (Spec.rotateTrafficSecret c.hash
                                      ((c0ArrToByteList hsL.read_traffic_secret).take
                                        c.hash.digestLen)))).set_read_aead
                                  actx').set_key_update_count
                                  (hsL.key_update_count + 1#32)).toBytes.At hsPtr) ⋆
                                  (Eq (bufBs.At bufPtr) ⋆
                                    (region (bufPtr + plen) extraCap ⋆ RRo))) mP2 →
                                (Eq (hsPost.toBytes.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆
                                  region (bufPtr + plen) extraCap ⋆ RRo) mP2 := by
                              intro mP2 h; rw [hhsPostEq] at h; fperm h
                            have hKuEval := cw_hs_ctrl_ku_eval hs bufBs plen pos kuDone needAck
                              (hbufL := hbufL) (hfit := by omega) (hnextNat := hnextNat)
                              (hevalEq := hevalEq)
                            by_cases hreq1 : req = 1
                            · have hld1 : BitVec.ofInt 8 (Int.ofBytes
                                  ((bufBs.drop (pos + 4#64).toNat).take 1)) = 1#8 := by
                                rw [hldEq, hreq1]; rfl
                              have hld32 : BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes
                                  ((bufBs.drop (pos + 4#64).toNat).take 1))) = 1#32 := by
                                rw [hld1]; rfl
                              sym => fsteps_nogrp; all_goals tactic =>
                                first
                                | omega
                                | (exfalso
                                   first | exact ‹¬ _ = 1#32› hld32 | exact ‹¬ _ = 1#8› hld1)
                                | (rename_i mP2 hmP2 _ _
                                   rw [ite_eq_left (by decide : ¬ (1 : BitVec 32) = 0#32),
                                     ite_eq_left (by decide : ¬ (1 : BitVec 32) = 0#32)] at hmP2
                                   exact ⟨kuDone + 1, hsPost, by omega, hd0, hst14, rfl, rfl,
                                     Or.inr (by dsimp only [tls13MaxKeyUpdates] at hcap; omega),
                                     fun h => absurd h (Nat.succ_ne_zero _), fun _ => hRotInv,
                                     hKuMem mP2 hmP2,
                                     hKuEval _ (by
                                       have hb : (bufBs[pos.toNat + 4]?.getD 0 == 1) = true := by
                                         change (req == 1) = true; simp [hreq1]
                                       simp [hb])⟩)
                            · have hldNe8 : BitVec.ofInt 8 (Int.ofBytes
                                  ((bufBs.drop (pos + 4#64).toNat).take 1)) ≠ 1#8 := by
                                rw [hldEq]; intro h; exact hreq1 (UInt8.eq_of_toBitVec_eq h)
                              have hldNe1 : BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes
                                  ((bufBs.drop (pos + 4#64).toNat).take 1))) ≠ 1#32 := by
                                rw [hldEq]; intro h; apply hreq1; apply UInt8.eq_of_toBitVec_eq
                                apply BitVec.eq_of_toNat_eq
                                have := congrArg BitVec.toNat h
                                rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this
                              sym => fsteps_nogrp; all_goals tactic =>
                                first
                                | omega
                                | (exfalso
                                   first | exact hldNe1 ‹_ = 1#32› | exact hldNe8 ‹_ = 1#8›)
                                | (rename_i mP2 hmP2 _ _
                                   rw [ite_eq_left (by decide : ¬ (1 : BitVec 32) = 0#32),
                                     ite_eq_left (by decide : ¬ (1 : BitVec 32) = 0#32)] at hmP2
                                   exact ⟨kuDone + 1, hsPost, by omega, hd0, hst14, rfl, rfl,
                                     Or.inr (by dsimp only [tls13MaxKeyUpdates] at hcap; omega),
                                     fun h => absurd h (Nat.succ_ne_zero _), fun _ => hRotInv,
                                     hKuMem mP2 hmP2,
                                     hKuEval _ (by
                                       have hb : (bufBs[pos.toNat + 4]?.getD 0 == 1) = false := by
                                         change (req == 1) = false; simp [hreq1]
                                       simp [hb])⟩)
              · rw [ite_eq_right
                    (show ¬ (mt == tls3MtKeyUpdate) = true from by simp [hmt24])] at hevalEq
                have hmtNe24 : BitVec.setWidth 32 mt.toBitVec ≠ 24#32 := by
                  intro h; apply hmt24; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  have := congrArg BitVec.toNat h
                  rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this
                by_cases hmt4 : mt = tls3MtNewSessionTicket
                · rw [ite_eq_left (beq_iff_eq.mpr hmt4)] at hevalEq
                  have hmt4Bv : mt.toBitVec = 4#8 := by rw [hmt4]; rfl
                  have hloadSrv : loadVal (roLoadMem ro.mem mL) i8 (hsPtr + BitVec.ofInt 64 2448) =
                      some hsL.is_server :=
                    loadVal_bits_mem_off ro hsPtr hsL.toBytes 2752 2448 8 hsL.is_server _ mL
                      (SSL_HANDSHAKE.toBytes_length hsL) (by decide) (by decide)
                      (SSL_HANDSHAKE.slice_is_server hsL) (by fperm hmL)
                  sym => fsteps_nogrp; ftactic =>
                    refine ⟨hsL.is_server, by simpa using hloadSrv, ?_⟩
                    by_cases hsrv : hs.is_server ≠ 0#8
                    · rw [ite_eq_left
                        (by simp [hsrv] : decide (hs.is_server ≠ 0#8) = true)] at hevalEq
                      have hf10 := hFailHere sslAdUnexpectedMessage hevalEq.symm
                      have hsrvL : BitVec.setWidth 32 hsL.is_server ≠ 0#32 :=
                        (bv8_zext32_ne_zero _).mpr (hisL.symm ▸ hsrv)
                      sym => fsteps_nogrp; ftactic =>
                        exact wpRoInd_call_post hEmit hf10 fun r m' hr => hr
                    · rw [ite_eq_right
                        (by simp [hsrv] : ¬ decide (hs.is_server ≠ 0#8) = true)] at hevalEq
                      have hcli : hs.is_server = 0#8 := Classical.not_not.mp hsrv
                      have hcliL : hsL.is_server = 0#8 := hisL.trans hcli
                      have hp4Bv : bufPtr + pos + (4 : BitVec 64) =
                          bufPtr + BitVec.ofNat 64 (pos.toNat + 4) := by
                        rw [BitVec.add_assoc]; rfl
                      let nstBs := (bufBs.drop (pos.toNat + 4)).take ml
                      have hnstL : nstBs.length = ml :=
                        List.length_take_of_le (by rw [List.length_drop]; omega)
                      sym => fsteps_nogrp; ftactic =>
                        refine wpRoInd_call_post hValNst
                          (P := fun r m' => r = (if validateNstPure nstBs then 1#32 else 0#32, ()) ∧
                            m' = mL) ?_ fun r m' h => ?_
                        · dsimp only [vals, Arg.val, cwValidateNstSpec]
                          by_cases h13 : ml < 13
                          · rw [ite_eq_left (by rwa [hmlNat])]
                            have hvalF : validateNstPure nstBs = false := by
                              unfold validateNstPure; rw [hnstL, ite_eq_left h13]
                            simp [hvalF]
                          · rw [ite_eq_right (by rwa [hmlNat])]
                            refine ⟨nstBs, by rw [hnstL, hmlNat], ?_, rfl, rfl⟩
                            rw [hp4Bv]
                            exact bytesReadable_subslice hbrL (by omega) hmax
                        · rcases h with ⟨rfl, rfl⟩
                          by_cases hval : validateNstPure nstBs = true
                          · have hval' : validateNstPure ((bufBs.drop (pos.toNat + 4)).take
                                (cwReadU24Nat bufBs (pos.toNat + 1))) = true := hval
                            rw [ite_eq_right (by simp [hval'])] at hevalEq
                            simp only [hval, ↓reduceIte]
                            sym =>
                              fsteps_nogrp
                              · tactic => omega
                              · tactic =>
                                  refine ⟨kuDone, hsL, by omega, hdL, hstL, hisL, hkuEq, hkuBound,
                                    hzero, hrotEnv, hmL, ?_⟩
                                  rw [hnextNat,
                                    evalHsCtrlAux_fuel_irrel (hs.is_server ≠ 0#8) bufBs
                                      (bufBs.length - (pos.toNat + 4 + ml)) (pos.toNat + 4 + ml)
                                      _ _ _ (plen.toNat - (pos.toNat + 4 + ml))
                                      (plen.toNat - pos.toNat - 1) rfl (by omega) (by omega)]
                                  exact hevalEq
                          · simp only [Bool.not_eq_true] at hval
                            have hval' : validateNstPure ((bufBs.drop (pos.toNat + 4)).take
                                (cwReadU24Nat bufBs (pos.toNat + 1))) = false := hval
                            rw [ite_eq_left (by simp [hval'])] at hevalEq
                            simp only [hval, Bool.false_eq_true, ↓reduceIte]
                            have hf50 := hFailHere sslAdDecodeError hevalEq.symm
                            sym => fsteps_nogrp; ftactic =>
                              exact wpRoInd_call_post hEmit hf50 fun r m' hr => hr
                · rw [ite_eq_right
                      (show ¬ (mt == tls3MtNewSessionTicket) = true from by simp [hmt4])]
                    at hevalEq
                  have hf10 := hFailHere sslAdUnexpectedMessage hevalEq.symm
                  have hmtNe4 : BitVec.setWidth 32 mt.toBitVec ≠ 4#32 := by
                    intro h; apply hmt4; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    have := congrArg BitVec.toNat h
                    rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this
                  sym => fsteps_nogrp; ftactic =>
                    exact wpRoInd_call_post hEmit hf10 fun r m' hr => hr
    · have hpEq : pos.toNat = plen.toNat := by omega
      rw [hpEq, Nat.sub_self] at hevalEq
      simp only [evalHsCtrlAux, show plen.toNat ≥ bufBs.length by omega, ↓reduceIte] at hevalEq
      have hevOk : evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs =
          .ok kuDone (needAck ≠ 0#8) := hevalEq.symm
      rw [hevOk] at hout
      dsimp only at hout
      have hpostHere :
          if decide (needAck ≠ 0#8) = true then
            bsslTls13SendKeyUpdateSpec ro (hsPtr, 0#8, bufPtr, outReplyLenPtr, ()) mL
              (fun (krc, ()) mF => Q (if krc = 1#32 then 2#32 else krc, ()) mF) X
          else Q (2#32, ()) mL := by
        by_cases hk0 : kuDone = 0
        · rw [ite_eq_left hk0] at hout; obtain ⟨_, rfl⟩ := hzero hk0; exact hout
        · rw [ite_eq_right hk0] at hout
          rcases hout with ⟨c, _, _, hcid, _, _, _, _, _, _, hmid⟩
          rcases hrotEnv (by omega) with ⟨c2, _, _, rdActxL, hcid2, _, _, _, _, _, _, hinv, hp0,
            hp1, rfl⟩
          have hcEq : c2 = c := Option.some.inj (hcid2.symm.trans hcid)
          subst hcEq
          exact hmid rdActxL mL hinv hp0 hp1 hmLPlain
      by_cases hack : needAck = 0#8
      · subst hack; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte] at hpostHere
        sym => fsteps_nogrp
      · simp only [ne_eq, hack, not_false_eq_true, decide_true, ↓reduceIte] at hpostHere
        have := (bv8_zext32_ne_zero _).mpr hack
        sym => fsteps_nogrp; ftactic =>
          refine wpRoInd_call_post hSendKu hpostHere fun r mF hmF => ?_
          rcases r with ⟨krc, ⟨⟩⟩
          by_cases hk1 : krc = 1#32
          · subst hk1; simp only [↓reduceIte] at hmF; sym => fsteps_nogrp
          · simp only [hk1, ↓reduceIte] at hmF; sym => fsteps_nogrp

#assert_std3 cw_handle_hs_ctrl_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

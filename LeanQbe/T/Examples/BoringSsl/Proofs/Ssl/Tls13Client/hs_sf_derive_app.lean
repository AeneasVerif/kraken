/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `hs_sf_derive_app`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "step_ops" : tactic =>
  `(tactic| (repeat (rw [wpRoInd_let]; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1,
    lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, i8, i16, i32, i64])))

private theorem sf_zero_evd {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE} {R_ext : Mem 64 → Prop}
    {m : Mem 64} (hm_ext : (Eq (hs.At hsPtr) ⋆ R_ext) m) :
    (region (hsPtr + 1992#64) 48 ⋆ hsFieldFrame hs hsPtr 1992 48 R_ext) m ∧
    ∀ m1, (Eq ((List.replicate 48 (0 : UInt8)).At (hsPtr + 1992#64)) ⋆
        hsFieldFrame hs hsPtr 1992 48 R_ext) m1 →
      (Eq ((hs.set_expected_verify_data (c0ArrZero 48)).At hsPtr) ⋆ R_ext) m1 := by
  refine ⟨bytes_At_to_region (c0ArrToByteList_length hs.expected_verify_data)
    (hs_focus_field (off := 1992) (n := 48) (by decide)
      (SSL_HANDSHAKE.slice_expected_verify_data hs) hm_ext), fun m1 hm1 => ?_⟩
  have hset : hs.toBytes.take 1992 ++ List.replicate 48 0 ++ hs.toBytes.drop (1992 + 48) =
      (hs.set_expected_verify_data (c0ArrZero 48)).toBytes := by
    rw [← c0ArrToBytes_c0ArrZero 48]
    exact SSL_HANDSHAKE.set_expected_verify_data_toBytes hs (c0ArrZero 48)
  exact hs_repack_field List.length_replicate (by decide) hset hm1

private theorem sf_evd_zero_br {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {c : Tls13Cipher} {R_ext : Mem 64 → Prop} {m1 : Mem 64}
    (hm1 : (Eq ((hs.set_expected_verify_data (c0ArrZero 48)).At hsPtr) ⋆ R_ext) m1) :
    BytesReadable ro m1 (hsPtr + 1992#64) (List.replicate c.hash.digestLen 0) := by
  let hsZ := hs.set_expected_verify_data (c0ArrZero 48)
  have hbr0 := hs_bytesReadable_field (ro := ro) (off := 1992) (n := 48) (by decide)
    (SSL_HANDSHAKE.slice_expected_verify_data hsZ) hm1
  have hbr1 := bytesReadable_slice (off := 0) (n := c.hash.digestLen)
    (by rw [c0ArrToBytes_bits_length 1 8 48]; cases c <;> decide)
    (by rw [c0ArrToBytes_bits_length 1 8 48]; decide) hbr0
  have htk : (c0ArrToByteList (c0ArrZero 48)).take c.hash.digestLen =
      List.replicate c.hash.digestLen 0 := by
    change (c0ArrToBytes (c0ScalarToBytes 1 8) (c0ArrZero 48)).take c.hash.digestLen = _
    rw [c0ArrToBytes_c0ArrZero, List.take_replicate, Nat.min_eq_left (by cases c <;> decide)]
  rw [show c0ArrToBytes (c0ScalarToBytes 1 8) hsZ.expected_verify_data =
      c0ArrToByteList (c0ArrZero 48) from rfl, BitVec.add_zero, List.drop_zero, htk] at hbr1
  exact hbr1

private theorem sf_fin_mac_disj_ro {ro : RoState} {hsPtr pMac pFL : BitVec 64}
    {hs4 : SSL_HANDSHAKE} {hlen : Nat} {cliMac : List UInt8} {m5 m6 m5_rest : Mem 64}
    (hcliMacL : cliMac.length = hlen) (hdisj5 : m5.inter ro.mem = ∅)
    (hreg6 : ((Eq (hs4.At hsPtr) ⋆ region pMac hlen ⋆ region pFL 8) ⋆ Eq m5_rest) m5)
    (hmac6 : ((Eq (hs4.At hsPtr) ⋆ Eq (cliMac.At pMac) ⋆ cell64 pFL (BitVec.ofNat 64 hlen)) ⋆
      Eq m5_rest) m6) : m6.inter ro.mem = ∅ := by
  obtain ⟨m5a, _, hu5, hd5, h5a, rfl⟩ := sep_iff.mp hreg6
  obtain ⟨m6a, _, hu6, hd6, h6a, rfl⟩ := sep_iff.mp hmac6
  obtain ⟨h5a_d, hrem_d⟩ := sep_inter_ro_split hdisj5
    (sep_iff.mpr ⟨m5a, m5_rest, hu5, hd5, rfl, rfl⟩)
  obtain ⟨m5ab, m5c, hu5a, hd5a, h5ab, ⟨b5c, hb5cL, rfl⟩⟩ := sep_iff.mp h5a
  obtain ⟨_, m5b, hu5ab, hd5ab, rfl, ⟨b5b, hb5bL, rfl⟩⟩ := sep_iff.mp h5ab
  obtain ⟨h5ab_d, h5c_d⟩ := sep_inter_ro_split h5a_d
    (sep_iff.mpr ⟨m5ab, b5c.At pFL, hu5a, hd5a, rfl, rfl⟩)
  obtain ⟨h5hs_d, h5b_d⟩ := sep_inter_ro_split h5ab_d
    (sep_iff.mpr ⟨hs4.At hsPtr, b5b.At _, hu5ab, hd5ab, rfl, rfl⟩)
  obtain ⟨m6ab, m6c, hu6a, hd6a, h6ab, h6c⟩ := sep_iff.mp h6a
  obtain ⟨_, m6b, hu6ab, hd6ab, rfl, rfl⟩ := sep_iff.mp h6ab
  have h6b_d : (cliMac.At pMac).inter ro.mem = ∅ :=
    bytes_inter_ro_same_len h5b_d (by rw [hb5bL, hcliMacL])
  have h6c_d : m6c.inter ro.mem = ∅ := by
    rw [← h6c]; exact bytes_inter_ro_same_len h5c_d (by rw [hb5cL, Int.toBytes_length])
  have h6ab_d := sep_inter_ro_empty h5hs_d h6b_d
    (sep_iff.mpr ⟨hs4.At hsPtr, cliMac.At _, hu6ab, hd6ab, rfl, rfl⟩)
  have h6a_d := sep_inter_ro_empty h6ab_d h6c_d
    (sep_iff.mpr ⟨m6ab, m6c, hu6a, hd6a, rfl, rfl⟩)
  exact sep_inter_ro_empty h6a_d hrem_d (sep_iff.mpr ⟨m6a, m5_rest, hu6, hd6, rfl, rfl⟩)

private theorem sf_evd_copy_disj_ro {ro : RoState} {pDst : BitVec 64} {hlen : Nat}
    {cliMac : List UInt8} {m7 m8 m7_rem : Mem 64}
    (hcliMacL : cliMac.length = hlen) (hdisj7 : m7.inter ro.mem = ∅)
    (hm7 : (region pDst hlen ⋆ Eq m7_rem) m7) (hm8 : (Eq (cliMac.At pDst) ⋆ Eq m7_rem) m8) :
    m8.inter ro.mem = ∅ := by
  obtain ⟨m7a, _, hu7, hd7, ⟨b7a, hb7aL, rfl⟩, rfl⟩ := sep_iff.mp hm7
  obtain ⟨m8a, _, hu8, hd8, rfl, rfl⟩ := sep_iff.mp hm8
  obtain ⟨h7a_d, hrem_d⟩ := sep_inter_ro_split hdisj7
    (sep_iff.mpr ⟨b7a.At _, m7_rem, hu7, hd7, rfl, rfl⟩)
  exact sep_inter_ro_empty (bytes_inter_ro_same_len h7a_d (by rw [hb7aL, hcliMacL]))
    hrem_d (sep_iff.mpr ⟨cliMac.At _, m7_rem, hu8, hd8, rfl, rfl⟩)

private theorem sf_store_empty_cert_8 {ro : RoState} {outPtr : BitVec 64} {bs8 : List UInt8}
    {P : Mem 64 → Prop} {m3 : Mem 64} (hbs8L : bs8.length = 8) (hdisj3 : m3.inter ro.mem = ∅)
    (hm3_8 : (Eq (bs8.At outPtr) ⋆ P) m3) :
    let m3b := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
      (storeMem (storeMem m3 i8 (outPtr + 0#64) 11#8) i8 (outPtr + 1#64) 0#8)
      i8 (outPtr + 2#64) 0#8) i8 (outPtr + 3#64) 4#8) i8 (outPtr + 4#64) 0#8)
      i8 (outPtr + 5#64) 0#8) i8 (outPtr + 6#64) 0#8) i8 (outPtr + 7#64) 0#8
    storeOk m3 i8 (outPtr + 0#64) ∧
    storeOk (storeMem m3 i8 (outPtr + 0#64) 11#8) i8 (outPtr + 1#64) ∧
    storeOk (storeMem (storeMem m3 i8 (outPtr + 0#64) 11#8) i8 (outPtr + 1#64) 0#8)
      i8 (outPtr + 2#64) ∧
    storeOk (storeMem (storeMem (storeMem m3 i8 (outPtr + 0#64) 11#8) i8 (outPtr + 1#64) 0#8)
      i8 (outPtr + 2#64) 0#8) i8 (outPtr + 3#64) ∧
    storeOk (storeMem (storeMem (storeMem (storeMem m3 i8 (outPtr + 0#64) 11#8)
      i8 (outPtr + 1#64) 0#8) i8 (outPtr + 2#64) 0#8) i8 (outPtr + 3#64) 4#8) i8 (outPtr + 4#64) ∧
    storeOk (storeMem (storeMem (storeMem (storeMem (storeMem m3 i8 (outPtr + 0#64) 11#8)
      i8 (outPtr + 1#64) 0#8) i8 (outPtr + 2#64) 0#8) i8 (outPtr + 3#64) 4#8)
      i8 (outPtr + 4#64) 0#8) i8 (outPtr + 5#64) ∧
    storeOk (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m3 i8 (outPtr + 0#64) 11#8)
      i8 (outPtr + 1#64) 0#8) i8 (outPtr + 2#64) 0#8) i8 (outPtr + 3#64) 4#8)
      i8 (outPtr + 4#64) 0#8) i8 (outPtr + 5#64) 0#8) i8 (outPtr + 6#64) ∧
    storeOk (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
      (storeMem m3 i8 (outPtr + 0#64) 11#8) i8 (outPtr + 1#64) 0#8) i8 (outPtr + 2#64) 0#8)
      i8 (outPtr + 3#64) 4#8) i8 (outPtr + 4#64) 0#8) i8 (outPtr + 5#64) 0#8)
      i8 (outPtr + 6#64) 0#8) i8 (outPtr + 7#64) ∧
    m3b.inter ro.mem = ∅ ∧ (Eq (emptyClientCertMsg.At outPtr) ⋆ P) m3b := by
  obtain ⟨m_out_rem, hm3_eq8, hm3_R8⟩ := sep_eq_rem_intro hm3_8
  have hst0 := store_byte_off outPtr bs8 8 0 11#8 (Eq m_out_rem) m3 hbs8L (by decide) (by decide)
    hm3_eq8
  have hst1 := store_byte_off outPtr _ 8 1 0#8 (Eq m_out_rem) _ (by simp [hbs8L]) (by decide)
    (by decide) hst0.2
  have hst2 := store_byte_off outPtr _ 8 2 0#8 (Eq m_out_rem) _ (by simp [hbs8L]) (by decide)
    (by decide) hst1.2
  have hst3 := store_byte_off outPtr _ 8 3 4#8 (Eq m_out_rem) _ (by simp [hbs8L]) (by decide)
    (by decide) hst2.2
  have hst4 := store_byte_off outPtr _ 8 4 0#8 (Eq m_out_rem) _ (by simp [hbs8L]) (by decide)
    (by decide) hst3.2
  have hst5 := store_byte_off outPtr _ 8 5 0#8 (Eq m_out_rem) _ (by simp [hbs8L]) (by decide)
    (by decide) hst4.2
  have hst6 := store_byte_off outPtr _ 8 6 0#8 (Eq m_out_rem) _ (by simp [hbs8L]) (by decide)
    (by decide) hst5.2
  have hst7 := store_byte_off outPtr _ 8 7 0#8 (Eq m_out_rem) _ (by simp [hbs8L]) (by decide)
    (by decide) hst6.2
  have hlist8 : ((((((((bs8.set 0 11).set 1 0).set 2 0).set 3 4).set 4 0).set 5 0).set 6 0).set
      7 0) = emptyClientCertMsg := by
    rcases bs8 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ |
      ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hbs8L
    · rename_i t; cases t <;> simp at hbs8L; rfl
  refine ⟨hst0.1, hst1.1, hst2.1, hst3.1, hst4.1, hst5.1, hst6.1, hst7.1, ?_, ?_⟩
  · exact FC.Head.storeMem_roDisj_of (FC.Head.storeMem_roDisj_of (FC.Head.storeMem_roDisj_of
      (FC.Head.storeMem_roDisj_of (FC.Head.storeMem_roDisj_of (FC.Head.storeMem_roDisj_of
      (FC.Head.storeMem_roDisj_of (FC.Head.storeMem_roDisj_of hdisj3 _ hst0.1) _ hst1.1)
      _ hst2.1) _ hst3.1) _ hst4.1) _ hst5.1) _ hst6.1) _ hst7.1
  · have h := sep_eq_rem_elim hst7.2 hm3_R8
    rw [show UInt8.ofNat (11#8).toNat = 11 from rfl, show UInt8.ofNat (0#8).toNat = 0 from rfl,
      show UInt8.ofNat (4#8).toNat = 4 from rfl, hlist8] at h
    exact h

private theorem sf_store_fin_hdr_4 {ro : RoState} {pHdr pFL : BitVec 64} {c : Tls13Cipher}
    {bs4 : List UInt8} {P : Mem 64 → Prop} {m6 : Mem 64}
    (hbs4L : bs4.length = 4) (hdisj6 : m6.inter ro.mem = ∅)
    (hm6_4 : (Eq (bs4.At pHdr) ⋆ (cell64 pFL (BitVec.ofNat 64 c.hash.digestLen) ⋆ P)) m6) :
    let hlen := c.hash.digestLen
    let b3 := BitVec.setWidth 8 (BitVec.ofNat 64 hlen &&& 255#64)
    let m6_1 := storeMem m6 i8 pHdr 20#8
    let m6_2 := storeMem m6_1 i8 (pHdr + 1#64) 0#8
    let m6_3 := storeMem m6_2 i8 (pHdr + 2#64) 0#8
    let m7 := storeMem m6_3 i8 (pHdr + 3#64) b3
    storeOk m6 i8 pHdr ∧ storeOk m6_1 i8 (pHdr + 1#64) ∧ storeOk m6_2 i8 (pHdr + 2#64) ∧
    loadVal (roLoadMem ro.mem m6_3) i64 pFL = some (BitVec.ofNat 64 hlen) ∧
    storeOk m6_3 i8 (pHdr + 3#64) ∧
    loadVal (roLoadMem ro.mem m7) i64 pFL = some (BitVec.ofNat 64 hlen) ∧
    m7.inter ro.mem = ∅ ∧
    (Eq (([20, 0, 0, UInt8.ofNat hlen] : List UInt8).At pHdr) ⋆
      cell64 pFL (BitVec.ofNat 64 hlen) ⋆ P) m7 := by
  intro hlen b3 m6_1 m6_2 m6_3 m7
  obtain ⟨m6_rem, hm6_eq4, hm6_R4⟩ := sep_eq_rem_intro hm6_4
  have hpz : pHdr + BitVec.ofNat 64 0 = pHdr := BitVec.add_zero pHdr
  have hst0 := store_byte_off pHdr bs4 4 0 20#8 (Eq m6_rem) m6 hbs4L (by decide) (by decide) hm6_eq4
  rw [hpz] at hst0
  have hst1 := store_byte_off pHdr _ 4 1 0#8 (Eq m6_rem) m6_1 (by simp [hbs4L]) (by decide)
    (by decide) hst0.2
  have hst2 := store_byte_off pHdr _ 4 2 0#8 (Eq m6_rem) m6_2 (by simp [hbs4L]) (by decide)
    (by decide) hst1.2
  have hst3 := store_byte_off pHdr _ 4 3 b3 (Eq m6_rem) m6_3 (by simp [hbs4L]) (by decide)
    (by decide) hst2.2
  have hbyteHlen : UInt8.ofNat b3.toNat = UInt8.ofNat hlen := by cases c <;> decide
  have hhdr4 : (((bs4.set 0 20).set 1 0).set 2 0).set 3 (UInt8.ofNat hlen) =
      [20, 0, 0, UInt8.ofNat hlen] := by
    rcases bs4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp at hbs4L; rfl
  have hm7_raw : (Eq (([20, 0, 0, UInt8.ofNat hlen] : List UInt8).At pHdr) ⋆
      cell64 pFL (BitVec.ofNat 64 hlen) ⋆ P) m7 := by
    have h := sep_eq_rem_elim hst3.2 hm6_R4
    rw [show UInt8.ofNat (20#8).toNat = 20 from rfl, show UInt8.ofNat (0#8).toNat = 0 from rfl,
      hbyteHlen, hhdr4] at h
    fperm h
  have hld3 : loadVal (roLoadMem ro.mem m6_3) i64 pFL = some (BitVec.ofNat 64 hlen) :=
    loadVal_cell64_ro (by have h := sep_eq_rem_elim hst2.2 hm6_R4; fperm h)
  have hd1 : m6_1.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hdisj6 20#8 hst0.1
  have hd2 : m6_2.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hd1 0#8 hst1.1
  have hd3 : m6_3.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hd2 0#8 hst2.1
  have hdisj7 : m7.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of (t := i8) hd3 b3 hst3.1
  exact ⟨hst0.1, hst1.1, hst2.1, hld3, hst3.1, loadVal_cell64_ro (by fperm hm7_raw), hdisj7,
    hm7_raw⟩

private theorem sf_store_outlen_pop {ro : RoState} {hsPtr outPtr outLenPtr pFL : BitVec 64}
    {hs hs9 : SSL_HANDSHAKE} {bt2 : BufferedTranscript} {cid? : Option Tls13Cipher}
    {c : Tls13Cipher} {cliMac : List UInt8} {R : Mem 64 → Prop} {m9 : Mem 64}
    (hcliMacL : cliMac.length = c.hash.digestLen)
    (hm9_wt : (HsWithTranscriptMem ro hsPtr hs9 bt2 cid? ⋆
      (Eq (([20, 0, 0, UInt8.ofNat c.hash.digestLen] ++ cliMac).At
          (outPtr + BitVec.ofNat 64 (if hs.cert_request_seen ≠ 0#8 then 8 else 0))) ⋆
        cell64 pFL (BitVec.ofNat 64 c.hash.digestLen) ⋆
        Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr) ⋆
        region outLenPtr 8 ⋆ R)) m9) :
    let hlen := c.hash.digestLen
    let finOff : Nat := if hs.cert_request_seen ≠ 0#8 then 8 else 0
    let totalOut : Nat := finOff + 4 + hlen
    let cliFinMsg : List UInt8 := [20, 0, 0, UInt8.ofNat hlen] ++ cliMac
    let m10 := storeMem m9 i64 outLenPtr (BitVec.ofNat 64 finOff + 4#64 + BitVec.ofNat 64 hlen)
    loadVal (roLoadMem ro.mem m9) i64 pFL = some (BitVec.ofNat 64 hlen) ∧
    storeOk m9 i64 outLenPtr ∧
    ∃ mf, (Eq mf ⋆ region pFL 8) m10 ∧
      (HsWithTranscriptMem ro hsPtr hs9 bt2 cid? ⋆
        Eq (((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []) ++ cliFinMsg).At
          outPtr) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 totalOut) ⋆ R) mf := by
  intro hlen finOff totalOut cliFinMsg m10
  obtain ⟨bsOL, hbsOLL, hm9_ol⟩ := region_to_eq_At
    (by fperm hm9_wt : (region outLenPtr 8 ⋆ _) m9)
  have hm9_cell : (cell (t := i64) outLenPtr (BitVec.ofInt 64 (Int.ofBytes bsOL)) ⋆ _) m9 :=
    sep_mono (fun _ h => by
      rw [cell_i64_eq]; unfold cell64
      rw [toBytes_ofInt_ofBytes 64 8 rfl hbsOLL]; exact h) hm9_ol
  obtain ⟨hstOL, hm10⟩ := store_cell (t := i64)
    (BitVec.ofNat 64 finOff + 4#64 + BitVec.ofNat 64 hlen) (by decide) hm9_cell
  have htotBv : BitVec.ofNat 64 finOff + 4#64 + BitVec.ofNat 64 hlen =
      BitVec.ofNat 64 totalOut := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      bv64_ofNat_add_ofNat, bv64_ofNat_add_ofNat]
  rw [cell_i64_eq] at hm10
  have hm10_reg : (region pFL 8 ⋆ (HsWithTranscriptMem ro hsPtr hs9 bt2 cid? ⋆
      Eq (((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []) ++ cliFinMsg).At
        outPtr) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 totalOut) ⋆ R)) m10 := by
    have hm10' : (cell64 outLenPtr (BitVec.ofNat 64 totalOut) ⋆
        (HsWithTranscriptMem ro hsPtr hs9 bt2 cid? ⋆
          (Eq (cliFinMsg.At (outPtr + BitVec.ofNat 64 finOff)) ⋆
            (cell64 pFL (BitVec.ofNat 64 hlen) ⋆
              (Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr) ⋆
                R))))) m10 := by
      have hcell : cell64 outLenPtr (BitVec.ofNat 64 finOff + 4#64 + BitVec.ofNat 64 hlen) =
          cell64 outLenPtr (BitVec.ofNat 64 totalOut) := by rw [htotBv]
      rw [← hcell]; exact hm10
    have h1 := cell64_to_region_8
      (by fperm hm10' : (cell64 pFL (BitVec.ofNat 64 hlen) ⋆
        (cell64 outLenPtr (BitVec.ofNat 64 totalOut) ⋆
          HsWithTranscriptMem ro hsPtr hs9 bt2 cid? ⋆
          Eq (cliFinMsg.At (outPtr + BitVec.ofNat 64 finOff)) ⋆
          Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr) ⋆ R)) m10)
    have hlenPfx :
        (if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).length = finOff := by
      dsimp only [finOff]; split <;> rfl
    have hcat : Eq (((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []) ++
        cliFinMsg).At outPtr) =
        (Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr) ⋆
          Eq (cliFinMsg.At (outPtr + BitVec.ofNat 64 finOff))) := by
      rw [Mem.At_append_sep _ _ outPtr (by
        rw [hlenPfx]; simp [cliFinMsg, hcliMacL]
        dsimp only [finOff]; split <;> cases c <;> decide), hlenPfx]
    rw [hcat]; fperm h1
  obtain ⟨mf, hmf, hm10_fin⟩ := pop_stack_1 hm10_reg
  exact ⟨loadVal_cell64_ro (by fperm hm9_wt), hstOL, mf, hmf, hm10_fin⟩

/-- `hs_sf_derive_app(hs, out, out_len)` advances the key schedule by `0^hlen`, derives
application secrets, optionally emits empty client `Certificate`, computes & emits ClientFinished,
saves `cliMac` in `expected_verify_data`, and updates the transcript. -/
public theorem hs_sf_derive_app_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAdv : Γ.Has "bssl_tls13_advance_key_schedule" (bsslTls13AdvanceKeyScheduleSpec ro))
    (hDerApp : Γ.Has "bssl_tls13_derive_application_secrets"
      (bsslTls13DeriveApplicationSecretsSpec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hFinMac : Γ.Has "bssl_tls13_finished_mac" (bsslTls13FinishedMacSpec ro))
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, hsSfDeriveAppSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_sf_derive_app_body xs m Q X := by
  rintro ⟨hsPtr, outPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, bt, cid?, R, hv, hdisj, hrest⟩
  unfold Func.wpRoInd hs_sf_derive_app_body
  let hsZ := hs.set_expected_verify_data (c0ArrZero 48)
  cases hcip : cipherIdToCipher? hs.cipher_id with
  | none =>
    rw [hcip] at hrest
    rcases hrest with ⟨hm, hQ0⟩
    obtain ⟨_, R1, hm_hs, hrepack, _⟩ := hsWithTranscriptMem_to_hs hm
    sym =>
      fsteps_nogrp
      ftactic =>
        obtain ⟨m_rem, hm_eq, hRm⟩ := sep_eq_rem_intro hm_hs
        obtain ⟨hreg, hrepZ⟩ := sf_zero_evd hm_eq
        refine wpRoInd_call_m hZero ?_
        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
        refine ⟨hsFieldFrame hs hsPtr 1992 48 (Eq m_rem), hreg, fun m1 hm1 => ?_⟩
        have hm1_hs : (Eq (hsZ.At hsPtr) ⋆ Eq m_rem) m1 := hrepZ m1 hm1
        have hdisj1 : m1.inter ro.mem = ∅ := hs_replace_disj_ro hdisj hm_eq hm1_hs
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wpRoInd_call_m hAdv ⟨hsZ, Eq m_rem, hv, hdisj1, hm1_hs, ?_⟩
            rw [show cipherIdToCipher? hsZ.cipher_id = none from hcip]
            exact wpRoInd_if_zero_ret80
              (fun _ => hQ0 m1 (hrepack hsZ m1 rfl (sep_eq_rem_elim hm1_hs hRm)))
              (fun h => absurd rfl h)
  | some c =>
    rw [hcip] at hrest
    let h := c.hash
    let hlen := h.digestLen
    let finOff : Nat := if hs.cert_request_seen ≠ 0#8 then 8 else 0
    let totalOut : Nat := finOff + 4 + hlen
    rcases hrest with ⟨hhl, hm, hrest⟩
    obtain ⟨htr0, R1, hm_hs, hrepack, _⟩ := hsWithTranscriptMem_to_hs
      (by fperm hm : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆
        (region outPtr totalOut ⋆ region outLenPtr 8 ⋆ R)) m)
    have hlenTo : (BitVec.setWidth 64 hs.hash_len).toNat = hlen := by
      rw [bv8_zext64_toNat, hhl, BitVec.toNat_ofNat]; cases c <;> decide
    have hlenMax : (BitVec.setWidth 64 hs.hash_len).toNat < maxHashMsgBytes h := by
      rw [hlenTo]; cases c <;> decide
    let ksMaster := Spec.ksAdvance (hsToKsState c hsZ) (List.replicate hlen 0)
    let hsAdv := hsZ.set_secret (c0ArrSetPrefix hsZ.secret ksMaster.secret)
    sym =>
      fsteps_nogrp
      ftactic =>
        obtain ⟨m_rem, hm_eq, hRm⟩ := sep_eq_rem_intro hm_hs
        obtain ⟨hreg, hrepZ⟩ := sf_zero_evd hm_eq
        refine wpRoInd_call_m hZero ?_
        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
        refine ⟨hsFieldFrame hs hsPtr 1992 48 (Eq m_rem), hreg, fun m1 hm1 => ?_⟩
        have hm1_hs : (Eq (hsZ.At hsPtr) ⋆ Eq m_rem) m1 := hrepZ m1 hm1
        have hdisj1 : m1.inter ro.mem = ∅ := hs_replace_disj_ro hdisj hm_eq hm1_hs
        have hbrZ := sf_evd_zero_br (ro := ro) (c := c) hm1_hs
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wpRoInd_call_m hAdv ?_
            dsimp only [bsslTls13AdvanceKeyScheduleSpec, vals, Arg.val]
            rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
            refine ⟨hsZ, Eq m_rem, hv, hdisj1, hm1_hs, ?_⟩
            rw [show cipherIdToCipher? hsZ.cipher_id = some c from hcip]
            refine ⟨by exact hhl, ?_⟩
            rw [ite_eq_left hlenMax]
            refine ⟨List.replicate hlen 0, by rw [List.length_replicate, hlenTo], hbrZ,
              fun m2 hm2 => ?_⟩
            have hdisj2 : m2.inter ro.mem = ∅ := hs_replace_disj_ro hdisj1 hm1_hs hm2
            refine wpRoInd_if_zero_ret80 (fun h => absurd h (by decide)) (fun _ => ?_)
            cases hgh : bt.getHash with
            | none =>
              rw [hgh] at hrest
              refine wpRoInd_call_m hDerApp ⟨hsAdv, bt, cid?, Eq m_rem, hv, hdisj2, hm2, htr0, ?_⟩
              rw [hgh]
              exact wpRoInd_if_zero_ret80
                (fun _ => hrest m2 (by
                  have h := hrepack hsAdv m2 rfl (sep_eq_rem_elim hm2 hRm); fperm h))
                (fun h => absurd rfl h)
            | some th =>
              rw [hgh] at hrest
              rcases hrest with ⟨hmd, hmax, hQok⟩
              have herrF : bt.err = false := by
                unfold BufferedTranscript.getHash at hgh
                cases he : bt.err <;> simp [he] at hgh; rfl
              have hksAdvEq : hsToKsState c hsAdv = ksMaster := by
                unfold hsToKsState
                have hsecL : ksMaster.secret.length = hlen :=
                  Tls13Hash.hkdfExtract_length c.hash _ _
                have htk := c0ArrToByteList_setPrefix_take hsZ.secret ksMaster.secret
                  (by rw [hsecL]; cases c <;> decide)
                rw [hsecL] at htk
                simp only [hsAdv, SSL_HANDSHAKE.set_secret]; rw [htk]; rfl
              let ksApp := Spec.ksDeriveApplication ksMaster th
              let hsApp1 := hsAdv.set_client_traffic_secret_0
                (c0ArrSetPrefix hsAdv.client_traffic_secret_0 ksApp.clientTrafficSecret0)
              let hsApp2 := hsApp1.set_server_traffic_secret_0
                (c0ArrSetPrefix hsAdv.server_traffic_secret_0 ksApp.serverTrafficSecret0)
              let hsApp := hsApp2.set_exporter_secret
                (c0ArrSetPrefix hsAdv.exporter_secret ksApp.exporterSecret)
              refine wpRoInd_call_m hDerApp ⟨hsAdv, bt, cid?, Eq m_rem, hv, hdisj2, hm2, htr0, ?_⟩
              rw [hgh, show cipherIdToCipher? hsAdv.cipher_id = some c from hcip]
              refine ⟨hmd, fun m3 hm3 => ?_⟩
              have hm3' : (Eq (hsApp.At hsPtr) ⋆ Eq m_rem) m3 := by
                rw [hksAdvEq] at hm3; exact hm3
              have hdisj3 : m3.inter ro.mem = ∅ := hs_replace_disj_ro hdisj2 hm2 hm3'
              have hm3_wt : (HsWithTranscriptMem ro hsPtr hsApp bt cid? ⋆
                  region outPtr totalOut ⋆ region outLenPtr 8 ⋆ R) m3 := by
                have h0 := hrepack hsApp m3 rfl (sep_eq_rem_elim hm3' hRm); fperm h0
              refine wpRoInd_if_zero_ret80 (fun h => absurd h (by decide)) (fun _ => ?_)
              let bt1 := if hs.cert_request_seen ≠ 0#8 then (bt.update emptyClientCertMsg).2 else bt
              have hbt1_md : bt1.md? = some h := by
                dsimp only [bt1]; split
                · unfold BufferedTranscript.update; rw [ite_eq_right (by simp [herrF]), hmd]
                · exact hmd
              have hbt1_err : bt1.err = false := by
                dsimp only [bt1]; split
                · unfold BufferedTranscript.update; rw [ite_eq_right (by simp [herrF]), hmd]
                  exact herrF
                · exact herrF
              have hbt1_gh : bt1.getHash = some (h.hash bt1.hashedMsgs) := by
                unfold BufferedTranscript.getHash; rw [hbt1_err, hbt1_md]; rfl
              have hbt1_len : bt1.hashedMsgs.length = bt.hashedMsgs.length + finOff := by
                dsimp only [bt1, finOff]; split
                · unfold BufferedTranscript.update; rw [ite_eq_right (by simp [herrF]), hmd]
                  simp [emptyClientCertMsg]
                · omega
              refine wpRoInd_group1 (fun (fo, ()) m4 =>
                  fo = BitVec.ofNat 64 finOff ∧ m4.inter ro.mem = ∅ ∧
                  ∃ hs4 : SSL_HANDSHAKE,
                    hs4 = hsApp.set_transcript hs4.transcript ∧
                    (HsWithTranscriptMem ro hsPtr hs4 bt1 cid? ⋆
                      Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr)
                      ⋆ region (outPtr + BitVec.ofNat 64 finOff) (4 + hlen) ⋆
                      region outLenPtr 8 ⋆ R) m4) ?_ ?_
              · intro Jfo hJfo
                clear hm3
                generalize hhsAppEq : hsApp = hsAppv at hm3'
                have hcrEq : hsAppv.cert_request_seen = hs.cert_request_seen := by
                  rw [← hhsAppEq]; rfl
                by_cases hcr : hs.cert_request_seen ≠ 0#8
                · have hfo8 : finOff = 8 := by simp [finOff, hcr]
                  have hregSp : region outPtr totalOut =
                      (region outPtr 8 ⋆ region (outPtr + 8#64) (4 + hlen)) := by
                    rw [show totalOut = 8 + (4 + hlen) by simp [totalOut, hfo8, Nat.add_assoc]]
                    exact region_split (a := outPtr) (n1 := 8) (n2 := 4 + hlen)
                      (by cases c <;> decide)
                  have hm3_wt' := hm3_wt; rw [hregSp] at hm3_wt'
                  obtain ⟨bs8, hbs8L, hm3_8⟩ := region_to_eq_At (by
                    fperm hm3_wt' : (region outPtr 8 ⋆
                      (HsWithTranscriptMem ro hsPtr hsApp bt cid? ⋆
                        region (outPtr + 8#64) (4 + hlen) ⋆ region outLenPtr 8 ⋆ R)) m3)
                  have hcrv : hsAppv.cert_request_seen ≠ 0#8 := by rwa [hcrEq]
                  sym =>
                    fstep; fstep; fstep; fstep; fstep
                    all_goals (try (tactic => exfalso; apply hcrv; bv_omega))
                    ftactic =>
                      obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hdisj3b, hm3b0⟩ :=
                        sf_store_empty_cert_8 hbs8L hdisj3 hm3_8
                      dsimp only [wpRoInd, Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, lift2, i32]
                      refine ⟨by simpa using hs0, by simpa using hs1, by simpa using hs2,
                        by simpa using hs3, by simpa using hs4, by simpa using hs5,
                        by simpa using hs6, by simpa using hs7, ?_⟩
                      have htrF3b := hsWithTranscriptMem_focus_tr
                        (by fperm hm3b0 : (HsWithTranscriptMem ro hsPtr hsApp bt cid? ⋆
                          (Eq (emptyClientCertMsg.At outPtr) ⋆ region (outPtr + 8#64) (4 + hlen) ⋆
                            region outLenPtr 8 ⋆ R)) _)
                      simp only [hmd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
                        emp_sep] at htrF3b
                      obtain ⟨m3b_rem, hm3b_eq, hm3b_R⟩ := sep_eq_rem_intro htrF3b
                      refine ⟨_, X, hTrUpd _ _ _ _ ?_, fun r m' hr => hr, fun _ _ _ _ hx => hx⟩
                      dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
                      rw [show (48 : BitVec 64) = 48#64 from rfl]
                      refine ⟨bt, cid?, hsApp.transcript.buffer, Eq m3b_rem, ?_⟩
                      rw [ite_eq_right (by simp [herrF]), hmd]
                      refine ⟨emptyClientCertMsg, rfl, by simp [emptyClientCertMsg]; omega,
                        hdisj3b, hm3b_eq, ?_, fun m4 hm4 => ?_⟩
                      · refine fun _ heq => ?_; subst heq
                        unfold hsFieldFrame at hm3b_R; exact ⟨_, by fperm hm3b_R⟩
                      have hdisj4 : m4.inter ro.mem = ∅ := tr_replace_disj_ro hdisj3b hm3b_eq hm4
                      refine ⟨fun ht => (by
                        dsimp only [liftCmp, CmpOp.evalBits, CmpOp.evalBool] at ht; cases ht),
                        fun _ => ?_⟩
                      have hbt1Eq : bt1 = (bt.update emptyClientCertMsg).2 := by simp [bt1, hcr]
                      obtain ⟨hs4, _, hhs4, hm4_wt⟩ := hsWithTranscriptMem_repack_tr
                        (bt' := bt1) (cid'? := cid?)
                        (by simp only [hbt1_md, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
                              emp_sep]
                            rw [hbt1Eq]; exact sep_eq_rem_elim hm4 hm3b_R)
                      refine hJfo (8#64, ()) m4 ⟨by simp [hfo8], hdisj4, hs4, hhs4, ?_⟩
                      simp only [hcr, hfo8]; fperm hm4_wt
                · have hcr0 : hs.cert_request_seen = 0#8 := Classical.byContradiction hcr
                  have hcr0v : hsAppv.cert_request_seen = 0#8 := by rw [hcrEq, hcr0]
                  have hfo0 : finOff = 0 := by simp [finOff, hcr]
                  sym =>
                    fsteps_nogrp
                    all_goals tactic =>
                      first
                      | (refine ⟨by simp [hfo0], hdisj3, hsApp, rfl, ?_⟩
                         simp only [hcr, ↓reduceIte, hfo0, BitVec.add_zero]
                         have he : Eq (([] : List UInt8).At outPtr) = emp := FC.bytes_nil outPtr
                         rw [he, sep_emp, show bt1 = bt by simp [bt1, hcr]]
                         have htot : totalOut = 4 + hlen := by simp [totalOut, hfo0]
                         rw [htot] at hm3_wt; fperm hm3_wt)
                      | (exfalso
                         have hne : BitVec.setWidth 32 hsAppv.cert_request_seen ≠ 0 := ‹_›
                         rw [hcr0v] at hne; exact hne rfl)
              · rintro _ ⟨fo, ⟨⟩⟩ m4 ⟨rfl, hdisj4, hs4, hhs4, hm4⟩
                refine ⟨⟨by decide, by decide, by decide⟩,
                  fun pFL bsFL _ hbsFLL hFLRo ma hma done hdone => ?_⟩
                have hdisj_a : ma.inter ro.mem = ∅ :=
                  sep_inter_ro_empty hdisj4 hFLRo (by simpa [bytes] using hma)
                have hma_cell : (cell (t := i64) pFL (BitVec.ofInt 64 (Int.ofBytes bsFL)) ⋆
                    Eq m4) ma := by
                  have h0 : (Eq (bsFL.At pFL) ⋆ Eq m4) ma := by dsimp only [bytes] at hma; fperm hma
                  exact sep_mono (fun _ h => by
                    rw [cell_i64_eq]; unfold cell64
                    rw [toBytes_ofInt_ofBytes 64 8 rfl hbsFLL]; exact h) h0
                obtain ⟨hstFL, hm_s⟩ := store_cell (t := i64) 0#64 (by decide) hma_cell
                let m5 := storeMem ma i64 pFL 0#64
                have hdisj5 : m5.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hdisj_a 0#64 hstFL
                have hreg4h := region_split (a := outPtr + BitVec.ofNat 64 finOff) (n1 := 4)
                  (n2 := hlen) (by cases c <;> decide)
                have hm5_sep : (HsWithTranscriptMem ro hsPtr hs4 bt1 cid? ⋆
                    region (outPtr + BitVec.ofNat 64 finOff) 4 ⋆
                    region (outPtr + BitVec.ofNat 64 finOff + 4#64) hlen ⋆
                    region pFL 8 ⋆
                    Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr) ⋆
                    region outLenPtr 8 ⋆ R) m5 := by
                  rw [cell_i64_eq] at hm_s
                  obtain ⟨a, b, hu, hd, ha, rfl⟩ := sep_iff.mp (cell64_to_region_8 hm_s)
                  rw [hreg4h] at hm4
                  have hcomb : (region pFL 8 ⋆ _) m5 := sep_iff.mpr ⟨a, m4, hu, hd, ha, hm4⟩
                  fperm hcomb
                obtain ⟨htr4, _, _, _, _⟩ := hsWithTranscriptMem_to_hs
                  (by fperm hm5_sep : (HsWithTranscriptMem ro hsPtr hs4 bt1 cid? ⋆ _) m5)
                have hhs4_base : hs4.cipher_id = hs.cipher_id ∧ hs4.hash_len = hs.hash_len ∧
                    hs4.client_handshake_secret = hs.client_handshake_secret := by
                  rw [hhs4]; exact ⟨rfl, rfl, rfl⟩
                have hksMacEq : Spec.ksFinishedMac (hsToKsState c hs4) false
                    (h.hash bt1.hashedMsgs) =
                    Spec.ksFinishedMac ksApp false (h.hash bt1.hashedMsgs) := by
                  unfold Spec.ksFinishedMac
                  dsimp only [hsToKsState, ksApp, Spec.ksDeriveApplication, ksMaster,
                    Spec.ksAdvance]
                  rw [hhs4_base.2.2]; rfl
                let cliMac := Spec.ksFinishedMac ksApp false (h.hash bt1.hashedMsgs)
                have hcliMacL : cliMac.length = hlen := Tls13Hash.hmac_length c.hash _ _
                refine ⟨hstFL, ?_⟩
                step_ops
                have hstFL2 : storeOk m5 i64 pFL := (store_cell (t := i64) 0#64 (by decide) hm_s).1
                have hm5_idem : storeMem m5 i64 pFL 0#64 = m5 := by
                  have h1 := (store_cell (t := i64) 0#64 (by decide) hm_s).2
                  obtain ⟨a1, _, hu1, _, ha1, rfl⟩ := sep_iff.mp hm_s
                  obtain ⟨a2, _, hu2, _, ha2, rfl⟩ := sep_iff.mp h1
                  rw [cell_i64_eq] at ha1 ha2; unfold cell64 at ha1 ha2
                  rw [← ha1] at hu1; rw [← ha2] at hu2; exact hu2.symm.trans hu1
                rw [show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 by decide, BitVec.add_zero]
                refine ⟨hstFL2, ?_⟩
                change wpRoInd ro Γ Ψ _ _ _ (storeMem m5 i64 pFL 0#64)
                rw [hm5_idem]
                step_ops
                obtain ⟨m5_hs_only, hm5_hs_eq⟩ : ∃ R5, (Eq (hs4.At hsPtr) ⋆
                    region (outPtr + BitVec.ofNat 64 finOff + 4#64) hlen ⋆ region pFL 8 ⋆ R5) m5 ∧
                    R5 = (region (outPtr + BitVec.ofNat 64 finOff) 4 ⋆
                      Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr)
                      ⋆ region outLenPtr 8 ⋆ R) := by
                  refine ⟨_, ?_, rfl⟩
                  obtain ⟨a, b, hu, hd, ⟨_, hb⟩, hR⟩ := sep_iff.mp
                    (by fperm hm5_sep : (HsWithTranscriptMem ro hsPtr hs4 bt1 cid? ⋆ _) m5)
                  rw [hbt1_md] at hb
                  have h0 : (Eq (hs4.At hsPtr) ⋆ _) m5 := sep_iff.mpr ⟨a, b, hu, hd, hb, hR⟩
                  fperm h0
                obtain ⟨m5_rest, hm5_rem_eq, hm5_rem_R⟩ := sep_eq_rem_intro
                  (by fperm hm5_hs_eq.1 : ((Eq (hs4.At hsPtr) ⋆
                    region (outPtr + BitVec.ofNat 64 finOff + 4#64) hlen ⋆ region pFL 8) ⋆
                    m5_hs_only) m5)
                refine wpRoInd_call_m hFinMac ?_
                dsimp only [bsslTls13FinishedMacSpec, vals, Arg.val]
                rw [show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 by decide, BitVec.add_zero]
                refine ⟨hs4, bt1, cid?,
                  region (outPtr + BitVec.ofNat 64 finOff + 4#64) hlen ⋆ region pFL 8 ⋆ Eq m5_rest,
                  hv, hdisj5, by fperm hm5_rem_eq, htr4, ?_⟩
                rw [show cipherIdToCipher? hs4.cipher_id = some c from hhs4_base.1.symm ▸ hcip]
                refine ⟨hhs4_base.2.1.symm ▸ hhl, ?_⟩
                rw [hbt1_gh]
                refine ⟨hbt1_md, Eq m5_rest, by fperm hm5_rem_eq, fun m6 hm6 => ?_⟩
                have hmac6 : ((Eq (hs4.At hsPtr) ⋆
                    Eq (cliMac.At (outPtr + BitVec.ofNat 64 finOff + 4#64)) ⋆
                    cell64 pFL (BitVec.ofNat 64 hlen)) ⋆ Eq m5_rest) m6 := by
                  rw [show decide ((0 : BitVec 32) ≠ 0#32) = false by decide, hksMacEq] at hm6
                  change (Eq (hs4.At hsPtr) ⋆
                    Eq (cliMac.At (outPtr + BitVec.ofNat 64 finOff + 4#64)) ⋆
                    cell64 pFL (BitVec.ofNat 64 hlen) ⋆ Eq m5_rest) m6 at hm6
                  fperm hm6
                have hdisj6 : m6.inter ro.mem = ∅ :=
                  sf_fin_mac_disj_ro hcliMacL hdisj5 hm5_rem_eq hmac6
                step_ops; rw [wpRoInd_jnz]
                refine ⟨fun ht => (by cases ht), fun _ => ?_⟩
                have hm6_full : (Eq (hs4.At hsPtr) ⋆
                    Eq (cliMac.At (outPtr + BitVec.ofNat 64 finOff + 4#64)) ⋆
                    cell64 pFL (BitVec.ofNat 64 hlen) ⋆
                    region (outPtr + BitVec.ofNat 64 finOff) 4 ⋆
                    Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr) ⋆
                    region outLenPtr 8 ⋆ R) m6 := by
                  have h0 := sep_eq_rem_elim hmac6 hm5_rem_R
                  rw [hm5_hs_eq.2] at h0; fperm h0
                obtain ⟨bs4, hbs4L, hm6_4⟩ := region_to_eq_At
                  (by fperm hm6_full : (region (outPtr + BitVec.ofNat 64 finOff) 4 ⋆
                    (cell64 pFL (BitVec.ofNat 64 hlen) ⋆ _)) m6)
                obtain ⟨hsH0, hsH1, hsH2, hldFL, hsH3, hldFL7, hdisj7, hm7_raw⟩ :=
                  sf_store_fin_hdr_4 (ro := ro) (c := c) hbs4L hdisj6 hm6_4
                let cliFinMsg : List UInt8 := [20, 0, 0, UInt8.ofNat hlen] ++ cliMac
                dsimp only [wpRoInd, Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
                simp only [← BitVec.add_assoc,
                  show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 by decide,
                  BitVec.add_zero,
                  show BitVec.setWidth 8 (20 : BitVec 32) = 20#8 by decide,
                  show BitVec.setWidth 8 (0 : BitVec 32) = 0#8 by decide,
                  show BitVec.setWidth 64 (255 : BitVec 32) = 255#64 by decide]
                refine ⟨hsH0, hsH1, hsH2, _, hldFL, hsH3, _, hldFL7, ?_⟩
                have hfEvd := hs_focus_prefix (hs := hs4) (off := 1992) (n := 48) (k := hlen)
                  (by cases c <;> decide) (by decide) (SSL_HANDSHAKE.slice_expected_verify_data hs4)
                  (by fperm hm7_raw : (Eq (hs4.At hsPtr) ⋆ _) _)
                obtain ⟨m7_rem_evd, hm7_evd_eq, hm7_evd_R⟩ := sep_eq_rem_intro hfEvd
                refine ⟨_, fun g cs xs => X g cs xs ⋆ region pFL 8,
                  hCopy _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
                refine Or.inr (Or.inr ⟨cliMac, Eq m7_rem_evd,
                  by rw [hcliMacL, bv64_ofNat_toNat (by cases c <;> decide)],
                  by rw [bv64_ofNat_toNat (by cases c <;> decide)]; exact hm7_evd_eq,
                  Or.inl fun _ heq => by
                    subst heq; unfold hsFieldFrame at hm7_evd_R; exact ⟨_, by fperm hm7_evd_R⟩,
                  fun m8 hm8 => ?_⟩)
                have hdisj8 : m8.inter ro.mem = ∅ :=
                  sf_evd_copy_disj_ro hcliMacL hdisj7 hm7_evd_eq hm8
                let hs8 := hs4.set_expected_verify_data
                  (c0ArrSetPrefix hs4.expected_verify_data cliMac)
                have hm8_full : (Eq (hs8.At hsPtr) ⋆
                    Eq (cliFinMsg.At (outPtr + BitVec.ofNat 64 finOff)) ⋆
                    cell64 pFL (BitVec.ofNat 64 hlen) ⋆
                    Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr) ⋆
                    region outLenPtr 8 ⋆ R) m8 := by
                  have h := hs_repack_prefix hcliMacL (by cases c <;> decide) (by decide)
                    (SSL_HANDSHAKE.set_expected_verify_data_toBytes hs4 _)
                    (sep_eq_rem_elim hm8 hm7_evd_R)
                  have hmerge : Eq (cliFinMsg.At (outPtr + BitVec.ofNat 64 finOff)) =
                      (Eq (([20, 0, 0, UInt8.ofNat hlen] : List UInt8).At
                        (outPtr + BitVec.ofNat 64 finOff)) ⋆
                        Eq (cliMac.At (outPtr + BitVec.ofNat 64 finOff + 4#64))) := by
                    rw [Mem.At_append_sep _ _ _ (by simp [hcliMacL]; cases c <;> decide)]; rfl
                  rw [hmerge]; fperm h
                refine ⟨_, loadVal_cell64_ro (by fperm hm8_full), ?_⟩
                have hm8_wt : (HsWithTranscriptMem ro hsPtr hs8 bt1 cid? ⋆
                    (Eq (cliFinMsg.At (outPtr + BitVec.ofNat 64 finOff)) ⋆
                      cell64 pFL (BitVec.ofNat 64 hlen) ⋆
                      Eq ((if hs.cert_request_seen ≠ 0#8 then emptyClientCertMsg else []).At outPtr)
                      ⋆ region outLenPtr 8 ⋆ R)) m8 := by
                  obtain ⟨a, b, hu, hd, rfl, hR⟩ := sep_iff.mp
                    (by fperm hm8_full : (Eq (hs8.At hsPtr) ⋆ _) m8)
                  exact sep_iff.mpr ⟨hs8.At hsPtr, b, hu, hd, ⟨htr4, by rw [hbt1_md]⟩, by fperm hR⟩
                have htrF8 := hsWithTranscriptMem_focus_tr hm8_wt
                simp only [hbt1_md, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
                  emp_sep] at htrF8
                obtain ⟨m8_rem, hm8_tr_eq, hm8_tr_R⟩ := sep_eq_rem_intro htrF8
                have hfbFin : TrFrameBytesReadable ro m8 (Eq m8_rem)
                    (outPtr + BitVec.ofNat 64 finOff) cliFinMsg := by
                  refine fun _ heq => ?_; subst heq
                  unfold hsFieldFrame at hm8_tr_R; exact ⟨_, by fperm hm8_tr_R⟩
                have h4hTo : (4#64 + BitVec.ofNat 64 hlen).toNat = 4 + hlen := by
                  rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
                    bv64_ofNat_toNat (by cases c <;> decide),
                    Nat.mod_eq_of_lt (by cases c <;> decide)]
                refine ⟨_, fun g cs xs => X g cs xs ⋆ region pFL 8,
                  hTrUpd _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
                rw [show (48 : BitVec 64) = 48#64 from rfl]
                refine ⟨bt1, cid?, hs8.transcript.buffer, Eq m8_rem, ?_⟩
                rw [ite_eq_right (by simp [hbt1_err]), hbt1_md]
                refine ⟨cliFinMsg, by simp [cliFinMsg, hcliMacL, h4hTo]; omega,
                  by simp [cliFinMsg, hcliMacL, hbt1_len, h, hlen]; omega, hdisj8, hm8_tr_eq,
                  hfbFin, fun m9 hm9 => ?_⟩
                dsimp only [liftCmp, CmpOp.evalBits, CmpOp.evalBool]
                refine ⟨fun ht => (by cases ht), fun _ => ?_⟩
                let bt2 := (bt1.update cliFinMsg).2
                have hbt2_md : bt2.md? = some h := by
                  unfold bt2 BufferedTranscript.update
                  rw [ite_eq_right (by simp [hbt1_err]), hbt1_md]
                obtain ⟨hs9, _, hhs9, hm9_wt⟩ := hsWithTranscriptMem_repack_tr
                  (bt' := bt2) (cid'? := cid?)
                  (by simp only [hbt2_md, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
                        emp_sep]; exact sep_eq_rem_elim hm9 hm8_tr_R)
                obtain ⟨hldFL9, hstOL, mf, hmf, hm10_fin⟩ :=
                  sf_store_outlen_pop (ro := ro) (c := c) hcliMacL hm9_wt
                refine ⟨_, hldFL9, hstOL, hdone (1#32, ()) _ ⟨mf, hmf, ?_⟩⟩
                have hhs9Eq : hs9 = { hsAdv with
                    transcript := hs9.transcript
                    client_traffic_secret_0 :=
                      c0ArrSetPrefix hsAdv.client_traffic_secret_0 ksApp.clientTrafficSecret0
                    server_traffic_secret_0 :=
                      c0ArrSetPrefix hsAdv.server_traffic_secret_0 ksApp.serverTrafficSecret0
                    exporter_secret := c0ArrSetPrefix hsAdv.exporter_secret ksApp.exporterSecret
                    expected_verify_data := c0ArrSetPrefix hsAdv.expected_verify_data cliMac } := by
                  rw [hhs9]; dsimp only [hs8]; rw [hhs4]; rfl
                exact hQok hs9 mf hhs9Eq hm10_fin

#assert_std3 hs_sf_derive_app_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

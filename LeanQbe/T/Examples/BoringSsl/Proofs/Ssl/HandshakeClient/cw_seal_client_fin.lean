/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `cw_seal_client_fin`

Proves exact client Finished sealing, conditional compat-CCS emission, handshake-to-application
`set_write_state` transitions, `pt_buf` zeroization, 5-buffer ephemeral secret wipe, and
fail-closed error handling against `cwSealClientFinSpec ro`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers (Disjointness, Cipher Props, Aliasing, Wipe Equality) -/

private theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  constructor
  · intro h k hka hkb
    have hk := congrArg (·[k]?) h
    have h1 : (a.inter b)[k]? = a[k]? := by
      change (a ∩ b)[k]? = a[k]?; simp [Std.ExtHashMap.getElem?_inter, hkb]
    rw [h1, Std.ExtHashMap.getElem?_empty] at hk
    have := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hka; simp [hk] at this
  · intro h
    apply Std.ExtHashMap.ext_getElem?; intro k
    change (a ∩ b)[k]? = (∅ : Mem 64)[k]?
    rw [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty]
    by_cases hkb : k ∈ b
    · simp only [hkb, ↓reduceIte]
      exact Std.ExtHashMap.getElem?_eq_none (fun hka => h k hka hkb)
    · simp [hkb]

private theorem union_inter_empty_iff {x y roM : Mem 64} :
    (x.union y).inter roM = ∅ ↔ x.inter roM = ∅ ∧ y.inter roM = ∅ := by
  simp only [mem_inter_empty_iff]
  have hmem : ∀ {k}, k ∈ x.union y ↔ k ∈ x ∨ k ∈ y := fun {k} => by
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact ⟨fun h => ⟨fun k hx => h k (hmem.mpr (Or.inl hx)), fun k hy => h k (hmem.mpr (Or.inr hy))⟩,
    fun ⟨hx, hy⟩ k hxy => (hmem.mp hxy).elim (hx k) (hy k)⟩

private theorem mem_At_inter_empty_of_same_len {ro : RoState} {p : BitVec 64}
    {bs1 bs2 : List UInt8} (hL : bs1.length = bs2.length)
    (h1 : (bs1.At p).inter ro.mem = ∅) : (bs2.At p).inter ro.mem = ∅ := by
  rw [mem_inter_empty_iff] at h1 ⊢
  intro k hk2; exact h1 k (by simpa [mem_At_iff, hL] using hk2)

private theorem sep_inter_empty_1 {ro : RoState} {p : BitVec 64}
    {a1 a2 : List UInt8} {mR m m' : Mem 64} (ha : a1.length = a2.length)
    (hd : m.inter ro.mem = ∅) (hm : (Eq (a1.At p) ⋆ Eq mR) m) (hm' : (Eq (a2.At p) ⋆ Eq mR) m') :
    m'.inter ro.mem = ∅ := by
  obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp hm
  obtain ⟨_, _, hu', _, rfl, rfl⟩ := sep_iff.mp hm'
  rw [← hu, union_inter_empty_iff] at hd
  rw [← hu', union_inter_empty_iff]
  exact ⟨mem_At_inter_empty_of_same_len ha hd.1, hd.2⟩

private theorem sep_inter_empty_3 {ro : RoState} {p1 p2 p3 : BitVec 64}
    {a1 a2 b1 b2 c1 c2 : List UInt8} {mR m m' : Mem 64}
    (ha : a1.length = a2.length) (hb : b1.length = b2.length) (hc : c1.length = c2.length)
    (hd : m.inter ro.mem = ∅)
    (hm : (Eq (a1.At p1) ⋆ Eq (b1.At p2) ⋆ Eq (c1.At p3) ⋆ Eq mR) m)
    (hm' : (Eq (a2.At p1) ⋆ Eq (b2.At p2) ⋆ Eq (c2.At p3) ⋆ Eq mR) m') :
    m'.inter ro.mem = ∅ := by
  obtain ⟨m123, _, hu, _, h123, rfl⟩ := sep_iff.mp hm
  obtain ⟨m12, _, hu123, _, h12, rfl⟩ := sep_iff.mp h123
  obtain ⟨_, _, hu12, _, rfl, rfl⟩ := sep_iff.mp h12
  rw [← hu, union_inter_empty_iff, ← hu123, union_inter_empty_iff,
    ← hu12, union_inter_empty_iff] at hd
  obtain ⟨m123', _, hu', _, h123', rfl⟩ := sep_iff.mp hm'
  obtain ⟨m12', _, hu123', _, h12', rfl⟩ := sep_iff.mp h123'
  obtain ⟨_, _, hu12', _, rfl, rfl⟩ := sep_iff.mp h12'
  rw [← hu', union_inter_empty_iff, ← hu123', union_inter_empty_iff, ← hu12', union_inter_empty_iff]
  exact ⟨⟨⟨mem_At_inter_empty_of_same_len ha hd.1.1.1,
    mem_At_inter_empty_of_same_len hb hd.1.1.2⟩,
    mem_At_inter_empty_of_same_len hc hd.1.2⟩, hd.2⟩

private theorem sep_nullReserved_3 {ro : RoState} {p1 p2 p3 : BitVec 64}
    {a1 a2 b1 b2 c1 c2 : List UInt8} {mR m m' : Mem 64}
    (ha : a1.length = a2.length) (hb : b1.length = b2.length) (hc : c1.length = c2.length)
    (hnr : tlsBothNullReserved ro m)
    (hm : (Eq (a1.At p1) ⋆ Eq (b1.At p2) ⋆ Eq (c1.At p3) ⋆ Eq mR) m)
    (hm' : (Eq (a2.At p1) ⋆ Eq (b2.At p2) ⋆ Eq (c2.At p3) ⋆ Eq mR) m') :
    tlsBothNullReserved ro m' := by
  rcases hnr with hm0 | hro0
  · left
    obtain ⟨m123, _, hu, _, h123, rfl⟩ := sep_iff.mp hm
    obtain ⟨m12, _, hu123, _, h12, rfl⟩ := sep_iff.mp h123
    obtain ⟨_, _, hu12, _, rfl, rfl⟩ := sep_iff.mp h12
    obtain ⟨m123', _, hu', _, h123', rfl⟩ := sep_iff.mp hm'
    obtain ⟨m12', _, hu123', _, h12', rfl⟩ := sep_iff.mp h123'
    obtain ⟨_, _, hu12', _, rfl, rfl⟩ := sep_iff.mp h12'
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      ← hu123, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      ← hu12, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hm0
    rw [← hu', Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      ← hu123', Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      ← hu12', Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases hm0 with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl (by simpa [mem_At_iff, ha] using h1)))
    · exact Or.inl (Or.inl (Or.inr (by simpa [mem_At_iff, hb] using h2)))
    · exact Or.inl (Or.inr (by simpa [mem_At_iff, hc] using h3))
    · exact Or.inr h4
  · exact Or.inr hro0

private theorem stackalloc_ptr_ne_zero_fin {ro : RoState} {m mAll : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hPos : 0 < bs.length) (hNR : tlsBothNullReserved ro m)
    (hRo : (bs.At p).inter ro.mem = ∅) (hAll : (Eq m ⋆ bytes p bs) mAll) : p ≠ 0#64 := by
  intro hz; subst hz
  have h0in : (0#64 : BitVec 64) ∈ bs.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, hPos, by simp⟩
  rcases hNR with hm0 | hro0
  · obtain ⟨_, _, _, hd, rfl, rfl⟩ := sep_iff.mp hAll
    have := congrArg (·[0#64]?) hd
    have h1 : (m.inter (bs.At 0#64))[0#64]? = m[0#64]? := by
      change (m ∩ bs.At 0#64)[0#64]? = m[0#64]?; simp [Std.ExtHashMap.getElem?_inter, h0in]
    rw [h1, Std.ExtHashMap.getElem?_empty] at this
    have hsome := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hm0
    rw [this] at hsome; simp at hsome
  · exact (mem_inter_empty_iff.mp hRo) 0#64 h0in hro0

private theorem hs_ptr_off_ne_zero {hsPtr : BitVec 64} {off : Nat}
    (hV : HsPtrValid hsPtr) (hOff : off < 2752) : hsPtr + BitVec.ofNat 64 off ≠ 0#64 := by
  intro hz; have h1 := congrArg BitVec.toNat hz; have h2 := hV.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : hsPtr.toNat + off < 2 ^ 64)] at h1
  have hnn : hsPtr.toNat ≠ 0 := fun h0 => hV.1 (BitVec.eq_of_toNat_eq h0)
  simp at h1; omega

private theorem hs_recBuffersAlias_false_disj {hsPtr : BitVec 64} {o1 n1 o2 n2 : Nat}
    (hV : HsPtrValid hsPtr) (h1 : o1 + n1 ≤ 2752) (h2 : o2 + n2 ≤ 2752)
    (hdisj : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) :
    recBuffersAlias (hsPtr + BitVec.ofNat 64 o1) (BitVec.ofNat 64 n1)
      (hsPtr + BitVec.ofNat 64 o2) (BitVec.ofNat 64 n2) = false := by
  have hV2 := hV.2
  have ha1 : (hsPtr + BitVec.ofNat 64 o1).toNat = hsPtr.toNat + o1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have ha2 : (hsPtr + BitVec.ofNat 64 o2).toNat = hsPtr.toNat + o2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hn1 : (BitVec.ofNat 64 n1).toNat = n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn2 : (BitVec.ofNat 64 n2).toNat = n2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold recBuffersAlias
  by_cases h0 : (BitVec.ofNat 64 n1 == 0#64 || BitVec.ofNat 64 n2 == 0#64) = true
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hn1Pos : 0 < n1 :=
      Classical.byContradiction fun hz => h0 (by simp [show n1 = 0 by omega])
    have hn2Pos : 0 < n2 :=
      Classical.byContradiction fun hz => h0 (by simp [show n2 = 0 by omega])
    have hne : (hsPtr + BitVec.ofNat 64 o1 == hsPtr + BitVec.ofNat 64 o2) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [ha1, ha2] at this; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : (hsPtr + BitVec.ofNat 64 o1).ult (hsPtr + BitVec.ofNat 64 o2) = true
    · rw [ite_eq_left hlt]
      have hlt' : hsPtr.toNat + o1 < hsPtr.toNat + o2 := by
        simp only [BitVec.ult, decide_eq_true_eq, ha1, ha2] at hlt; exact hlt
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha1, ha2]; omega), ha1, ha2, hn1]; omega
    · rw [ite_eq_right hlt]
      have hge' : hsPtr.toNat + o2 ≤ hsPtr.toNat + o1 := by
        simp only [BitVec.ult, decide_eq_true_eq, ha1, ha2] at hlt; omega
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha1, ha2]; omega), ha1, ha2, hn2]; omega

private theorem cipher_props {cid : BitVec 16} {c : Tls13Cipher}
    (hc : cipherFromId? (UInt16.ofBitVec cid) = some c) :
    (if cid = 0x1302#16 then 48 else 32) = c.hash.digestLen ∧
    (c.keyLen = 16 ∨ c.keyLen = 32) ∧
    (c.hash.digestLen = 32 ∨ c.hash.digestLen = 48) := by
  unfold cipherFromId? tlsCipherAes128GcmSha256 tlsCipherAes256GcmSha384
    tlsCipherChaCha20Poly1305Sha256 at hc
  simp only [beq_iff_eq] at hc
  by_cases h1 : UInt16.ofBitVec cid = 0x1301
  · rw [ite_eq_left h1] at hc; injection hc with hc; subst hc
    have hne : cid ≠ 0x1302#16 := fun h => by subst h; cases h1
    simp [hne, Tls13Cipher.hash, Tls13Cipher.keyLen, Tls13Hash.digestLen]
  · rw [ite_eq_right h1] at hc
    by_cases h2 : UInt16.ofBitVec cid = 0x1302
    · rw [ite_eq_left h2] at hc; injection hc with hc; subst hc
      have heq : cid = 0x1302#16 := congrArg UInt16.toBitVec h2
      simp [heq, Tls13Cipher.hash, Tls13Cipher.keyLen, Tls13Hash.digestLen]
    · rw [ite_eq_right h2] at hc
      by_cases h3 : UInt16.ofBitVec cid = 0x1303
      · rw [ite_eq_left h3] at hc; injection hc with hc; subst hc
        have hne : cid ≠ 0x1302#16 := fun h => by subst h; cases h3
        simp [hne, Tls13Cipher.hash, Tls13Cipher.keyLen, Tls13Hash.digestLen]
      · rw [ite_eq_right h3] at hc; cases hc

private theorem tls13RecordSeal_fin_props (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (finBs : List UInt8) (hLe : finBs.length ≤ 64) :
    tlsRecordSealBssl c keys 0 finBs 22 0 =
      .ok (tls13RecordSeal c keys 0 finBs ssl3RtHandshake 0) ∧
    (tls13RecordSeal c keys 0 finBs ssl3RtHandshake 0).length = finBs.length + 22 := by
  constructor
  · unfold tlsRecordSealBssl; simp [tls13MaxInnerPlainLen, ssl3RtHandshake]; omega
  · unfold tls13RecordSeal
    rw [List.length_append, tls13RecordAad_length, tls13AeadSeal_length,
      tls13PackInnerPlaintext_length]; omega

private theorem evpAeadVtableRo_of_inv {ro : RoState} {actx : SSL_AEAD_CTX}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq : UInt64}
    (hRo : EvpAeadCipherRo ro c) (hInv : SslAeadCtxInv ro actx c keys seq) :
    EvpAeadVtableRo ro actx.ctx.aead := by
  rcases hRo with ⟨p, hp, _, hvt⟩
  have heq : p = actx.ctx.aead := Option.some.inj (hp.symm.trans hInv.2.2.1)
  exact heq ▸ hvt

private theorem hsFailClosed_after_set_write (hsCcs : SSL_HANDSHAKE) (actxHs : SSL_AEAD_CTX)
    (hsSec : List UInt8) (alert : BitVec 32)
    (hpad : actxHs.ctx._pad0 = hsCcs.write_aead.ctx._pad0) :
    Spec.Ssl.Tls13Enc.hsFailClosed ((hsCcs.set_write_aead actxHs).set_write_traffic_secret
      (Spec.Ssl.HandshakeClient.c0ArrSetPrefix hsCcs.write_traffic_secret hsSec)) alert =
      Spec.Ssl.Tls13Enc.hsFailClosed hsCcs alert := by
  simp only [Spec.Ssl.Tls13Enc.hsFailClosed, SSL_HANDSHAKE.set_write_aead,
    SSL_HANDSHAKE.set_write_traffic_secret, zeroSslAeadCtx, hpad]

private theorem hsTrWipe_split_of_le {hs : SSL_HANDSHAKE} {trBuf : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hle : hs.transcript.buffer ≠ 0#64 → hs.transcript.buffer_len.toNat ≤ trBuf.length)
    (hmax : trBuf.length < 2 ^ 64) (hm : (TrBufMem hs.transcript trBuf ⋆ R) m) :
    (HsTrWipePre hs ⋆
      (if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + hs.transcript.buffer_len))
       else TrBufMem hs.transcript trBuf) ⋆ R) m := by
  by_cases hcond : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rw [HsTrWipePre, ite_eq_left hcond, ite_eq_left hcond]
    simp only [TrBufMem, hcond.1, ↓reduceIte] at hm
    have hle' := hle hcond.1
    have htkL : (trBuf.take hs.transcript.buffer_len.toNat).length =
        hs.transcript.buffer_len.toNat := List.length_take_of_le hle'
    have hsp := Mem.At_append_sep (trBuf.take hs.transcript.buffer_len.toNat)
      (trBuf.drop hs.transcript.buffer_len.toNat) hs.transcript.buffer
      (by simp [htkL, List.length_drop]; omega)
    rw [List.take_append_drop, htkL,
      show BitVec.ofNat 64 hs.transcript.buffer_len.toNat = hs.transcript.buffer_len from
        by apply BitVec.eq_of_toNat_eq; simp] at hsp
    rw [hsp] at hm
    have hm1 := sep_mono (P' := region hs.transcript.buffer hs.transcript.buffer_len.toNat)
      (fun _ hx => ⟨trBuf.take hs.transcript.buffer_len.toNat, htkL, hx.symm⟩)
      (by fperm hm : (Eq ((trBuf.take hs.transcript.buffer_len.toNat).At
        hs.transcript.buffer) ⋆ _) m)
    fperm hm1
  · rw [HsTrWipePre, ite_eq_right hcond, ite_eq_right hcond, emp_sep]; exact hm

/-! ## 2. Reusable Call Combinators (`set_write_state`, `hs_zero_arr`, CCS store) -/

private theorem wpRoInd_set_write_state_hs {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {meth : SSL_PROTOCOL_METHOD} {R_ro : Mem 64 → Prop} {c : Tls13Cipher}
    {secOff : Nat} {secArr : C0Arr (BitVec 8) 48} {F : Mem 64 → Prop} {m : Mem 64}
    {a_fn a_hs a_sec a_len : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hSetWr : MethodSetWriteOk ro Ψ)
    (hMethRo : (Eq (meth.At hs.method) ⋆ R_ro) ro.mem)
    (hPtrValid : HsPtrValid hsPtr) (hDisj : m.inter ro.mem = ∅) (hAeadRo : EvpAeadCipherRo ro c)
    (hCip : cipherFromId? (UInt16.ofBitVec hs.cipher_id) = some c)
    (_hHashL : hs.hash_len = BitVec.ofNat 8 c.hash.digestLen)
    (hKeyL : hs.key_len = BitVec.ofNat 8 c.keyLen)
    (hSecOff : secOff + 48 ≤ 2752)
    (hDisjAead : secOff + 48 ≤ 904 ∨ 904 + 608 ≤ secOff)
    (hDisjWr : secOff + 48 ≤ 1944 ∨ 1944 + 48 ≤ secOff)
    (hSecSl : (hs.toBytes.drop secOff).take 48 = c0ArrToByteList secArr)
    (hfn : Arg.val a_fn = meth.set_write_state) (hhs : Arg.val a_hs = hsPtr)
    (hsec : Arg.val a_sec = hsPtr + BitVec.ofNat 64 secOff)
    (hlen : Arg.val a_len = BitVec.ofNat 64 c.hash.digestLen)
    (hm : (Eq (hs.At hsPtr) ⋆ F) m)
    (hk : let secBs := (c0ArrToByteList secArr).take c.hash.digestLen
      let keys := deriveTrafficKeys c secBs
      ∀ (actx' : SSL_AEAD_CTX) (m' : Mem 64),
        SslAeadCtxInv ro actx' c keys 0 →
        actx'.ctx._pad0 = hs.write_aead.ctx._pad0 →
        actx'._pad0 = 0#32 →
        let hs' := (hs.set_write_aead actx').set_write_traffic_secret
          (Spec.Ssl.HandshakeClient.c0ArrSetPrefix hs.write_traffic_secret secBs)
        (Eq (hs'.At hsPtr) ⋆ F) m' → wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.callInd a_fn (as := [i64, i64, i64]) (bs := [i32])
      (a_hs, a_sec, a_len, ()) k) m := by
  obtain ⟨hHlenIf, hKL, hDL⟩ := cipher_props hCip
  have hSecNN : hsPtr + BitVec.ofNat 64 secOff ≠ 0#64 := hs_ptr_off_ne_zero hPtrValid (by omega)
  have hDLle : c.hash.digestLen ≤ 48 := by omega
  have hLenNat : (BitVec.ofNat 64 c.hash.digestLen).toNat = c.hash.digestLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hKLNe : ¬ (hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8) := by
    rw [hKeyL]; rcases hKL with h | h <;> simp [h]
  have hKLNat : hs.key_len.toNat = c.keyLen := by
    rw [hKeyL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let secBs := (c0ArrToByteList secArr).take c.hash.digestLen
  have hSecBsL : secBs.length = c.hash.digestLen := by
    rw [List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hDLle)]
  have hSecSlice : (hs.toBytes.drop secOff).take c.hash.digestLen = secBs := by
    have h1 := congrArg (List.take c.hash.digestLen) hSecSl
    rwa [List.take_take, Nat.min_eq_left hDLle] at h1
  have hReadSec : BytesReadable ro m (hsPtr + BitVec.ofNat 64 secOff) secBs := by
    have hsp := sep_slice_focus hsPtr hs.toBytes 2752 secOff c.hash.digestLen F m
      (SSL_HANDSHAKE.toBytes_length hs) (by omega) (by decide) hm
    rw [hSecSlice] at hsp
    exact Or.inl ⟨_, hsp⟩
  refine FC.Head.head_wpRoInd_callInd hfn
    (vs := (hsPtr, hsPtr + BitVec.ofNat 64 secOff, BitVec.ofNat 64 c.hash.digestLen, ()))
    (by simp [vals, hhs, hsec, hlen])
    (hSetWr hs.method meth R_ro hMethRo _ m _ X ?_)
  unfold bsslTls13SetWriteStateSpec bsslTls13SetTrafficKeySpec; dsimp only
  rw [ite_eq_right (by simp [hPtrValid.1, hSecNN])]
  refine ⟨hs, F, hPtrValid, hm, ?_⟩
  rw [ite_eq_right (by simp [hLenNat, hHlenIf]), ite_eq_right hKLNe]
  have hCip' : cipherIdToCipher? hs.cipher_id = some c := hCip
  rw [hCip']; dsimp only
  refine ⟨hDisj, hAeadRo, secBs, hSecBsL, hReadSec, ?_, ?_, ?_⟩
  · simpa using hs_recBuffersAlias_false_disj hPtrValid (by omega) (by decide)
      (by rcases hDisjAead with h | h <;> omega)
  · right; simpa using hs_recBuffersAlias_false_disj hPtrValid (by omega) (by omega)
      (by rcases hDisjWr with h | h <;> omega)
  · rw [ite_eq_right (by simp [hKLNat])]
    intro actx' m' hInv hpad0 hpad1 hm'
    exact hk actx' m' hInv hpad0 hpad1 hm'

private theorem c0ArrToByteList_c0ArrZero (n : Nat) :
    List.replicate n (0 : UInt8) = c0ArrToByteList (c0ArrZero n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [c0ArrZero, bytesToC0Arr, c0ArrToByteList, c0ArrToBytes, c0ScalarToBytes,
      List.replicate_succ, List.map_cons, List.flatMap_cons] at ih ⊢
    change 0 :: List.replicate k 0 = (0 :: []) ++ _
    exact congrArg (0 :: ·) ih

private theorem wpRoInd_hs_zero_arr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr : BitVec 64} {hs hs' : SSL_HANDSHAKE} {off cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {a_dst a_n : Arg Val i64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hFit : off + cap ≤ 2752)
    (hToB : hs.toBytes.take off ++ c0ArrToBytes (c0ScalarToBytes 1 8) (c0ArrZero cap) ++
      hs.toBytes.drop (off + cap) = hs'.toBytes)
    (hdst : Arg.val a_dst = hsPtr + BitVec.ofNat 64 off)
    (hn : Arg.val a_n = BitVec.ofNat 64 cap)
    (hm : (Eq (hs.At hsPtr) ⋆ F) m)
    (hk : ∀ m', (Eq (hs'.At hsPtr) ⋆ F) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
      (a_dst, a_n, ()) k) m := by
  have hCapNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hFoc := hs_arr_prefix_focus hsPtr hs off cap cap F m hFit (Nat.le_refl cap) hm
  have hZeroEq := c0ArrToByteList_c0ArrZero cap
  refine FC.Head.head_wpRoInd_call (vs := (hsPtr + BitVec.ofNat 64 off, BitVec.ofNat 64 cap, ()))
    (by simp [vals, hdst, hn])
    (hMemzero _ m _ X ⟨_, by rw [hCapNat]; fperm hFoc, fun m' hm' => ?_⟩)
  rw [hCapNat, hZeroEq] at hm'
  exact hk m' (hs_sub_unfocus hsPtr hs hs' off cap (c0ArrToByteList (c0ArrZero cap)) F m'
    hFit (c0ArrToByteList_length (c0ArrZero cap)) hToB (by fperm hm'))

private theorem ccs6_write_eq (bs : List UInt8) (hL : bs.length = 6) :
    let p1 := Int.toBytes 1 (20#8 : BitVec 8).toInt ++ bs.drop 1
    let p2 := p1.take 1 ++ Int.toBytes 1 (3#8 : BitVec 8).toInt ++ p1.drop (1 + 1)
    let p3 := p2.take 2 ++ Int.toBytes 1 (3#8 : BitVec 8).toInt ++ p2.drop (2 + 1)
    let p4 := p3.take 3 ++ Int.toBytes 1 (0#8 : BitVec 8).toInt ++ p3.drop (3 + 1)
    let p5 := p4.take 4 ++ Int.toBytes 1 (1#8 : BitVec 8).toInt ++ p4.drop (4 + 1)
    p5.take 5 ++ Int.toBytes 1 (1#8 : BitVec 8).toInt ++ p5.drop (5 + 1) = ccsRecordBytes := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hL)
  rfl

/-! ## 3. Main `cw_seal_client_fin_wp` Proof -/

local macro "ro_nogrp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group)); fstep))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Canonical WP proof for `cw_seal_client_fin` against `cwSealClientFinSpec ro`. -/
public theorem cw_seal_client_fin_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro))
    (hSetWr : MethodSetWriteOk ro Ψ) :
    ∀ a m Q X, cwSealClientFinSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ cw_seal_client_fin_body a m Q X := by
  rintro ⟨hsPtr, ptBufPtr, outPtr, outLenPtr, finLen, ⟨⟩⟩ m Q X hspec
  rcases hspec with ⟨hs, bt, c, finBs, trBuf, ptCap, outCap, oldOutLen, R,
    hPtrValid, hNullRes0, hPtNN, hOutNN, hOut6NN, hMethRo, hAeadRo, _, hCip, hHashL, hKeyL, hFinL,
    hFin64, hFinPt, hPtMax, hOutMax, hWireCap, _, _, _, hm, hDisj0, hQ⟩
  dsimp only at hWireCap hQ
  rcases hMethRo with ⟨meth, R_ro, hMethNN, hMethMem⟩
  let ccsOff : Nat := if hs.ccs_sent = 0#8 then 6 else 0
  let ccsPrefix : List UInt8 := if hs.ccs_sent = 0#8 then ccsRecordBytes else []
  let hsCcs : SSL_HANDSHAKE := if hs.ccs_sent = 0#8 then hs.set_ccs_sent 1#8 else hs
  let hsSec := (c0ArrToByteList hs.client_handshake_secret).take c.hash.digestLen
  let appSec := (c0ArrToByteList hs.client_traffic_secret_0).take c.hash.digestLen
  let hsKeys := deriveTrafficKeys c hsSec
  let appKeys := deriveTrafficKeys c appSec
  let sealedFin := tls13RecordSeal c hsKeys 0 finBs ssl3RtHandshake 0
  let wireOut := ccsPrefix ++ sealedFin
  have ⟨hSealOk, hSealedL⟩ := tls13RecordSeal_fin_props c hsKeys finBs hFin64
  have hCcsL : ccsPrefix.length = ccsOff := by dsimp only [ccsPrefix, ccsOff]; split <;> rfl
  have hWireL : wireOut.length = ccsOff + (finBs.length + 22) := by
    rw [List.length_append, hCcsL, hSealedL]
  have hWireLe : wireOut.length ≤ outCap := hWireCap
  have hFinLenEq : BitVec.ofNat 64 finBs.length = finLen := by
    rw [hFinL, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ⟨pt0Bs, hpt0L, out0Tail, hout0L, mRest0, hRest0, hmPin0⟩ :
      ∃ (pt0Bs : List UInt8), pt0Bs.length = finBs.length ∧
        ∃ (out0Tail : List UInt8), out0Tail.length = outCap - finBs.length ∧
          ∃ (mRest0 : Mem 64),
            (TrBufMem hs.transcript trBuf ⋆ region (ptBufPtr + finLen) (ptCap - finBs.length) ⋆
              cell64 outLenPtr oldOutLen ⋆ R) mRest0 ∧
            (Eq (hs.At hsPtr) ⋆ Eq (pt0Bs.At ptBufPtr) ⋆
              Eq ((finBs ++ out0Tail).At outPtr) ⋆ Eq mRest0) m := by
    have hspPt := region_split_at ptBufPtr ptCap finBs.length hFinPt (by omega)
    rw [hspPt, hFinLenEq] at hm
    obtain ⟨pt0Bs, hpt0L, hm1⟩ := region_sep_elim
      (by fperm hm : (region ptBufPtr finBs.length ⋆ _) m)
    obtain ⟨out0Tail, hout0L, hm2⟩ := region_sep_elim
      (by rw [← hFinL] at hm1; fperm hm1 : (region (outPtr + finLen) (outCap - finBs.length) ⋆ _) m)
    have hcat := Mem.At_append_sep finBs out0Tail outPtr (by rw [hout0L]; omega)
    rw [hFinLenEq] at hcat
    have hm3 : ((Eq (hs.At hsPtr) ⋆ Eq (pt0Bs.At ptBufPtr) ⋆ Eq ((finBs ++ out0Tail).At outPtr)) ⋆
        (TrBufMem hs.transcript trBuf ⋆ region (ptBufPtr + finLen) (ptCap - finBs.length) ⋆
          cell64 outLenPtr oldOutLen ⋆ R)) m := by rw [hcat]; fperm hm2
    obtain ⟨mA, mRest0, hu, hd, hA, hRest0⟩ := sep_iff.mp hm3
    exact ⟨pt0Bs, hpt0L, out0Tail, hout0L, mRest0, hRest0,
      sep_iff.mpr ⟨mA, mRest0, hu, hd, hA, rfl⟩⟩
  clear hm
  unfold Func.wpRoInd cw_seal_client_fin_body
  have hOutCat0 : (Eq (finBs.At outPtr) ⋆ Eq (out0Tail.At (outPtr + finLen))) =
      Eq ((finBs ++ out0Tail).At outPtr) := by
    have hcat := Mem.At_append_sep finBs out0Tail outPtr (by rw [hout0L]; omega)
    rw [hFinLenEq] at hcat; exact hcat.symm
  refine FC.Head.head_wpRoInd_call (vs := (ptBufPtr, outPtr, finLen, ())) (by simp [vals, Arg.val])
    (hMemcpy _ m _ X (Or.inr (Or.inr ⟨finBs,
      Eq (hs.At hsPtr) ⋆ Eq ((finBs ++ out0Tail).At outPtr) ⋆ Eq mRest0, hFinL, (by
        rw [← hFinL]
        exact sep_mono (P := Eq (pt0Bs.At ptBufPtr)) (P' := region ptBufPtr finBs.length)
          (fun _ hx => ⟨pt0Bs, hpt0L, hx.symm⟩) (by fperm hmPin0)),
      Or.inl (fun mr hmr =>
        ⟨Eq (hs.At hsPtr) ⋆ Eq (out0Tail.At (outPtr + finLen)) ⋆ Eq mRest0,
          by rw [← hOutCat0] at hmr; fperm hmr⟩), fun m1 hm1 => ?_⟩)))
  have hDisj1 : m1.inter ro.mem = ∅ :=
    sep_inter_empty_3 rfl hpt0L rfl hDisj0 hmPin0 (by fperm hm1)
  have hm1Out : (Eq (hs.At hsPtr) ⋆ Eq (finBs.At ptBufPtr) ⋆
      region outPtr outCap ⋆ Eq mRest0) m1 := by
    have h1 : (region outPtr outCap ⋆ (Eq (hs.At hsPtr) ⋆ Eq (finBs.At ptBufPtr) ⋆ Eq mRest0)) m1 :=
      sep_mono (P := Eq ((finBs ++ out0Tail).At outPtr)) (P' := region outPtr outCap)
        (fun _ hx => ⟨finBs ++ out0Tail, by rw [List.length_append, hout0L]; omega, hx.symm⟩)
        (by fperm hm1)
    fperm h1
  clear hm1
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (vOff, ()) m2 =>
    vOff = BitVec.ofNat 64 ccsOff ∧
    m2.inter ro.mem = ∅ ∧
    (Eq (hsCcs.At hsPtr) ⋆ Eq (finBs.At ptBufPtr) ⋆
      Eq (ccsPrefix.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff) ⋆
      Eq mRest0) m2) ?_ ?_
  · intro _ _
    by_cases hCcs0 : hs.ccs_sent = 0#8
    · have hOff6 : ccsOff = 6 := ite_eq_left hCcs0
      have hPre6 : ccsPrefix = ccsRecordBytes := ite_eq_left hCcs0
      have hHsC : hsCcs = hs.set_ccs_sent 1#8 := ite_eq_left hCcs0
      have hsp6 := region_split_at outPtr outCap 6 (by omega) (by omega)
      rw [hsp6] at hm1Out
      obtain ⟨ccs0Bs, hccs0L, hm1Sp⟩ := region_sep_elim
        (by fperm hm1Out : (region outPtr 6 ⋆ _) m1)
      clear hm1Out
      sym => fsteps; tactic =>
        rename_i m2 hm2 hDisj2
        have hm2' : (Eq (hsCcs.At hsPtr) ⋆ Eq (finBs.At ptBufPtr) ⋆
            Eq (ccsPrefix.At outPtr) ⋆
            region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff) ⋆
            Eq mRest0) m2 := by
          rw [hHsC, hPre6, hOff6]
          fold_pk at hm2; fold_pk at hm2; fold_pk at hm2
          fold_pk at hm2; fold_pk at hm2; fold_pk at hm2
          have h6 := ccs6_write_eq ccs0Bs hccs0L
          dsimp only at h6
          rw [h6] at hm2; framecalc
        exact ⟨by rw [hOff6]; rfl, hDisj2, hm2'⟩
    · have hOff0 : ccsOff = 0 := ite_eq_right hCcs0
      have hPre0 : ccsPrefix = [] := ite_eq_right hCcs0
      have hHsC : hsCcs = hs := ite_eq_right hCcs0
      have := (bv8_zext32_ne_zero _).mpr hCcs0
      sym => fsteps; tactic =>
        refine ⟨by rw [hOff0]; rfl, hDisj1, ?_⟩
        rw [hHsC, hPre0, hOff0, list_At_nil_eq_empty, eq_empty_eq_emp, BitVec.add_zero,
          Nat.sub_zero]; fperm hm1Out
  rintro ⟨_, ⟨⟩⟩ m2 ⟨rfl, hDisj2, hm2⟩
  clear hm1Out
  have hCcsFields : hsCcs.method = hs.method ∧ hsCcs.cipher_id = hs.cipher_id ∧
      hsCcs.hash_len = hs.hash_len ∧ hsCcs.key_len = hs.key_len ∧
      hsCcs.client_handshake_secret = hs.client_handshake_secret ∧
      hsCcs.client_traffic_secret_0 = hs.client_traffic_secret_0 ∧
      hsCcs.write_traffic_secret = hs.write_traffic_secret ∧
      hsCcs.write_aead = hs.write_aead := by
    dsimp only [hsCcs]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hHlenNat := (cipher_props hCip).2.2
  have hHlenZext : BitVec.setWidth 64 hsCcs.hash_len = BitVec.ofNat 64 c.hash.digestLen := by
    rw [hCcsFields.2.2.1, hHashL, bv_zext8_eq_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  sym => fsteps; ftactic =>
  refine wpRoInd_set_write_state_hs (secOff := 1608) (secArr := hsCcs.client_handshake_secret)
    hSetWr (hCcsFields.1.symm ▸ hMethMem) hPtrValid hDisj2 hAeadRo
    (hCcsFields.2.1.symm ▸ hCip) (hCcsFields.2.2.1.trans hHashL) (hCcsFields.2.2.2.1.trans hKeyL)
    (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    (SSL_HANDSHAKE.slice_client_handshake_secret hsCcs) rfl rfl
    (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero])
    (by simp [Arg.val, hHlenZext]) (by fperm hm2) fun actxHs m3 hInvHs hpad0 hpad1 hm3 => ?_
  rw [hCcsFields.2.2.2.2.1] at hInvHs hm3
  rw [hCcsFields.2.2.2.2.2.2.1] at hm3
  let hs1 := (hsCcs.set_write_aead actxHs).set_write_traffic_secret
    (Spec.Ssl.HandshakeClient.c0ArrSetPrefix hsCcs.write_traffic_secret hsSec)
  have hm3' : (Eq (hs1.At hsPtr) ⋆ Eq (finBs.At ptBufPtr) ⋆
      Eq (ccsPrefix.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff) ⋆
      Eq mRest0) m3 := by
    dsimp only [hs1]; rw [hCcsFields.2.2.2.2.2.2.1]; fperm hm3
  have ⟨hDisj3, hNR3⟩ : m3.inter ro.mem = ∅ ∧ tlsBothNullReserved ro m3 := by
    obtain ⟨tBs, htL, hm3Flat⟩ := region_sep_elim
      (by fperm hm3' : (region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff) ⋆ _) m3)
    have hcat := Mem.At_append_sep ccsPrefix tBs outPtr (by rw [hCcsL, htL]; omega)
    rw [hCcsL] at hcat
    exact ⟨sep_inter_empty_3 (a2 := hs1.toBytes) (b2 := finBs) (c2 := ccsPrefix ++ tBs)
        (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length]) hpt0L
        (by rw [List.length_append, List.length_append, hout0L, hCcsL, htL]; omega)
        hDisj0 hmPin0 (by rw [hcat]; fperm hm3Flat),
      sep_nullReserved_3 (a2 := hs1.toBytes) (b2 := finBs) (c2 := ccsPrefix ++ tBs)
        (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length]) hpt0L
        (by rw [List.length_append, List.length_append, hout0L, hCcsL, htL]; omega)
        hNullRes0 hmPin0 (by rw [hcat]; fperm hm3Flat)⟩
  clear hm2 hm3
  sym => ro_nogrp; ftactic =>
  rename_i sealedLenPtr slBs _ hslBsL hSlDisj _ hAllSl done hdone _ _ _ mA0 hmA0 hDisjA0
  have hmA0Cell : (Eq (hs1.At hsPtr) ⋆ Eq (finBs.At ptBufPtr) ⋆
      Eq (ccsPrefix.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff) ⋆
      cell64 sealedLenPtr 0#64 ⋆ Eq mRest0) mA0 := by
    obtain ⟨_, mSl0, hu0, hd0, rfl, hSl0⟩ := sep_iff.mp hmA0
    dsimp only [bytes] at hSl0
    have hSl0' : cell64 sealedLenPtr 0#64 mSl0 := hSl0
    fperm (sep_iff.mpr ⟨m3, mSl0, hu0, hd0, hm3', hSl0'⟩)
  have hOutOffNN : outPtr + BitVec.ofNat 64 ccsOff ≠ 0#64 := by
    dsimp only [ccsOff]; split
    · exact hOut6NN
    · simpa [BitVec.add_zero] using hOutNN
  have hSlNN : sealedLenPtr ≠ 0#64 :=
    stackalloc_ptr_ne_zero_fin (by omega) hNR3 hSlDisj hAllSl
  have hPtOk : ¬ (ptBufPtr = 0#64 ∧ finLen ≠ 0#64) := fun h => hPtNN h.1
  have hWaNN : hsPtr + 904#64 ≠ 0#64 := hs_ptr_off_ne_zero hPtrValid (by decide)
  have hTotalEq : 5 + (finLen.toNat + 1 + (22#64 >>> 8).toNat) + 16 = finBs.length + 22 := by
    have : (22#64 >>> 8).toNat = 0 := by decide
    omega
  have hWaFocus := hs_sub_focus hsPtr hs1 904 608 actxHs.toBytes
    (Eq (finBs.At ptBufPtr) ⋆ Eq (ccsPrefix.At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff) ⋆
      cell64 sealedLenPtr 0#64 ⋆ Eq mRest0) mA0 (by decide)
    ((SSL_HANDSHAKE.slice_write_aead hs1).trans rfl) (by fperm hmA0Cell)
  have hOutSplit := region_split_at (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff)
    (finBs.length + 22) (by omega) (by omega)
  have hmSealPre : (Eq (actxHs.At (hsPtr + 904#64)) ⋆
      region (outPtr + BitVec.ofNat 64 ccsOff) (finBs.length + 22) ⋆
      region sealedLenPtr 8 ⋆
      (Eq (finBs.At ptBufPtr) ⋆
        region (outPtr + BitVec.ofNat 64 ccsOff + BitVec.ofNat 64 (finBs.length + 22))
          (outCap - ccsOff - (finBs.length + 22)) ⋆
        Eq (ccsPrefix.At outPtr) ⋆
        Eq ((hs1.toBytes.drop 1512).At (hsPtr + 904#64 + 608#64)) ⋆
        Eq ((hs1.toBytes.take 904).At hsPtr) ⋆ Eq mRest0)) mA0 := by
    rw [hOutSplit] at hWaFocus
    have hSlReg : (region sealedLenPtr 8 ⋆ _) mA0 := sep_mono (P' := region sealedLenPtr 8)
      (fun _ hx => ⟨Int.toBytes 8 (0#64 : BitVec 64).toInt, Int.toBytes_length _ _, hx.symm⟩)
      (by fperm hWaFocus : (cell64 sealedLenPtr 0#64 ⋆ _) mA0)
    fperm hSlReg
  have hNoAlias : recBuffersAlias ptBufPtr finLen (outPtr + BitVec.ofNat 64 ccsOff)
      (BitVec.ofNat 64 (finBs.length + 22)) = false := by
    rw [← hFinLenEq]
    have hmRegs : (region ptBufPtr finBs.length ⋆
        region (outPtr + BitVec.ofNat 64 ccsOff) (finBs.length + 22) ⋆
        (Eq (actxHs.At (hsPtr + 904#64)) ⋆ region sealedLenPtr 8 ⋆
          region (outPtr + BitVec.ofNat 64 ccsOff + BitVec.ofNat 64 (finBs.length + 22))
            (outCap - ccsOff - (finBs.length + 22)) ⋆
          Eq (ccsPrefix.At outPtr) ⋆
          Eq ((hs1.toBytes.drop 1512).At (hsPtr + 904#64 + 608#64)) ⋆
          Eq ((hs1.toBytes.take 904).At hsPtr) ⋆ Eq mRest0)) mA0 := by
      have h1 := sep_mono (P := Eq (finBs.At ptBufPtr)) (P' := region ptBufPtr finBs.length)
        (fun _ hx => ⟨finBs, rfl, hx.symm⟩) (by fperm hmSealPre)
      fperm h1
    exact recBuffersAlias_false_of_sep (a := ptBufPtr) (b := outPtr + BitVec.ofNat 64 ccsOff)
      (na := finBs.length) (nb := finBs.length + 22) (by omega) (by omega) hmRegs
  refine FC.Head.head_wpRoInd_call
    (vs := (hsPtr + 904#64, 22#64, ptBufPtr, finLen, outPtr + BitVec.ofNat 64 ccsOff,
      sealedLenPtr, ()))
    (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
    (hSeal _ mA0 _ _ ?_)
  unfold bsslTlsSealRecordSpec; dsimp only
  rw [ite_eq_right (by simp [hWaNN, hOutOffNN, hSlNN, hPtOk])]
  refine ⟨actxHs, _, by fperm hmSealPre, ?_⟩
  have hSeq0 : actxHs.seq = 0#64 := by
    have h1 := hInvHs.2.2.2.2.2.2.2.2.2.2.1
    simpa using h1
  rw [ite_eq_right (by simp [hSeq0, hInvHs.2.2.2.1]),
    ite_eq_right (by rw [← hFinL]; simp; omega),
    show 5 + (finLen.toNat + 1 + (22#64 >>> 8).toNat) + 16 = finBs.length + 22 from hTotalEq,
    ite_eq_right (by rw [hNoAlias]; decide)]
  refine ⟨c, hsKeys, finBs, _, ?_, hDisjA0, evpAeadVtableRo_of_inv hAeadRo hInvHs, hFinL,
    hmSealPre, Or.inl (fun mr hmr =>
      ⟨region (outPtr + BitVec.ofNat 64 ccsOff + BitVec.ofNat 64 (finBs.length + 22))
          (outCap - ccsOff - (finBs.length + 22)) ⋆
        Eq (ccsPrefix.At outPtr) ⋆
        Eq ((hs1.toBytes.drop 1512).At (hsPtr + 904#64 + 608#64)) ⋆
        Eq ((hs1.toBytes.take 904).At hsPtr) ⋆ Eq mRest0, by fperm hmr⟩), ?_⟩
  · rw [hSeq0]; exact hInvHs
  rw [hSeq0, show tlsRecordSealBssl c hsKeys (UInt64.ofBitVec 0#64) finBs
      (UInt8.ofBitVec (BitVec.setWidth 8 (22#64 &&& 255#64))) (22#64 >>> 8).toNat =
      .ok sealedFin from hSealOk]
  intro m4 hm4
  let hs2 := hs1.set_write_aead (actxHs.set_seq (0#64 + 1#64))
  have hm4Hs : (Eq (hs2.At hsPtr) ⋆ Eq (finBs.At ptBufPtr) ⋆
      Eq (wireOut.At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 wireOut.length) (outCap - wireOut.length) ⋆
      cell64 sealedLenPtr (BitVec.ofNat 64 (finBs.length + 22)) ⋆ Eq mRest0) m4 := by
    have hunf := hs_sub_unfocus hsPtr hs1 hs2 904 608 (actxHs.set_seq (0#64 + 1#64)).toBytes
      _ m4 (by decide) (SSL_AEAD_CTX.toBytes_length _)
      (SSL_HANDSHAKE.set_write_aead_toBytes hs1 _) (by fperm hm4)
    have hcatW := Mem.At_append_sep ccsPrefix sealedFin outPtr (by rw [hCcsL, hSealedL]; omega)
    rw [hCcsL] at hcatW
    have hAddW : outPtr + BitVec.ofNat 64 ccsOff + BitVec.ofNat 64 (finBs.length + 22) =
        outPtr + BitVec.ofNat 64 wireOut.length := by
      rw [BitVec.add_assoc, bv64_ofNat_add_eq (by omega), hWireL]
    have hSubW : outCap - ccsOff - (finBs.length + 22) = outCap - wireOut.length := by omega
    rw [hcatW, ← hAddW, ← hSubW]; fperm hunf
  refine FC.Head.head_wpRoInd_call (vs := (ptBufPtr, finLen, ())) (by simp [vals, Arg.val])
    (hMemzero _ m4 _ _ ⟨_, (by
      rw [← hFinL]
      exact sep_mono (P := Eq (finBs.At ptBufPtr)) (P' := region ptBufPtr finBs.length)
        (fun _ hx => ⟨finBs, rfl, hx.symm⟩) (by fperm hm4Hs)), fun m5 hm5 => ?_⟩)
  rw [← hFinL] at hm5
  have hm5Unpin : (Eq (hs2.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      Eq ((List.replicate finBs.length 0).At ptBufPtr) ⋆
      region (ptBufPtr + finLen) (ptCap - finBs.length) ⋆
      Eq (wireOut.At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 wireOut.length) (outCap - wireOut.length) ⋆
      cell64 outLenPtr oldOutLen ⋆
      cell64 sealedLenPtr (BitVec.ofNat 64 (finBs.length + 22)) ⋆ R) m5 := by
    obtain ⟨mL, _, hu, hd, hL, rfl⟩ := sep_iff.mp (by fperm hm5 : (_ ⋆ Eq mRest0) m5)
    fperm (sep_iff.mpr ⟨mL, mRest0, hu, hd, hL, hRest0⟩)
  have hWireAdd : BitVec.ofNat 64 ccsOff + BitVec.ofNat 64 (finBs.length + 22) =
      BitVec.ofNat 64 wireOut.length := by
    rw [bv64_ofNat_add_eq (by omega), hWireL]
  have hHs2F : hs2.method = hs.method ∧ hs2.cipher_id = hs.cipher_id ∧
      hs2.hash_len = hs.hash_len ∧ hs2.key_len = hs.key_len ∧
      hs2.client_traffic_secret_0 = hs.client_traffic_secret_0 := by
    dsimp only [hs2, hs1]; exact ⟨hCcsFields.1, hCcsFields.2.1, hCcsFields.2.2.1,
      hCcsFields.2.2.2.1, hCcsFields.2.2.2.2.2.1⟩
  have hDisj5 : m5.inter ro.mem = ∅ := by
    obtain ⟨tBs, htL, hmFlat⟩ := region_sep_elim
      (by fperm hm5 : (region (outPtr + BitVec.ofNat 64 wireOut.length)
        (outCap - wireOut.length) ⋆ _) m5)
    obtain ⟨mCore, mSl, hu, hd, hCore, hSl⟩ := sep_iff.mp
      (by fperm hmFlat : ((Eq (hs2.At hsPtr) ⋆ Eq ((List.replicate finBs.length 0).At ptBufPtr) ⋆
        Eq (wireOut.At outPtr) ⋆ Eq (tBs.At (outPtr + BitVec.ofNat 64 wireOut.length)) ⋆
        Eq mRest0) ⋆ cell64 sealedLenPtr (BitVec.ofNat 64 (finBs.length + 22))) m5)
    have hcat := Mem.At_append_sep wireOut tBs outPtr (by rw [htL]; omega)
    have hdCore := sep_inter_empty_3 (a2 := hs2.toBytes)
      (b2 := List.replicate finBs.length 0) (c2 := wireOut ++ tBs)
      (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length]) (by simp [hpt0L])
      (by rw [List.length_append, List.length_append, hout0L, htL]; omega)
      hDisj0 hmPin0 (by rw [hcat]; fperm hCore)
    have hdSl : mSl.inter ro.mem = ∅ := by
      have : mSl = (Int.toBytes 8 (BitVec.ofNat 64 (finBs.length + 22)).toInt).At sealedLenPtr :=
        hSl.symm
      rw [this]; exact mem_At_inter_empty_of_same_len (by rw [hslBsL, Int.toBytes_length]) hSlDisj
    rw [← hu, union_inter_empty_iff]; exact ⟨hdCore, hdSl⟩
  have hNotNeg1 : ¬ (BitVec.slt 1#64 0#64) := by decide
  clear hm4 hm4Hs hm5 hmA0 hmA0Cell hmSealPre hWaFocus
  sym => fsteps; ftactic =>
  rename_i m6 hm6 hDisj6
  refine wpRoInd_set_write_state_hs (secOff := 1704) (secArr := hs2.client_traffic_secret_0)
    hSetWr (hHs2F.1.symm ▸ hMethMem) hPtrValid hDisj6 hAeadRo
    (hHs2F.2.1.symm ▸ hCip) (hHs2F.2.2.1.trans hHashL) (hHs2F.2.2.2.1.trans hKeyL)
    (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    (SSL_HANDSHAKE.slice_client_traffic_secret_0 hs2) rfl rfl
    (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero])
    (by simp [Arg.val, hHlenZext]) (by fperm hm6) fun actxApp m7 hInvApp _ _ hm7 => ?_
  rw [hHs2F.2.2.2.2] at hInvApp hm7
  obtain ⟨hs3, hHs3Eq⟩ : ∃ x : SSL_HANDSHAKE,
      x = (hs2.set_write_aead actxApp).set_write_traffic_secret
        (Spec.Ssl.HandshakeClient.c0ArrSetPrefix hs2.write_traffic_secret appSec) := ⟨_, rfl⟩
  rw [← hHs3Eq] at hm7
  clear hm6 hm5Unpin
  sym => fsteps; ftactic =>
  refine wpRoInd_hs_zero_arr (hsPtr := hsPtr) (hs := hs3) (hs' := hs3.set_secret (c0ArrZero 48))
    (off := 1512) (cap := 48) hMemzero (by decide)
    (SSL_HANDSHAKE.set_secret_toBytes hs3 (c0ArrZero 48))
    (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl (by fperm hm7) fun m8 hm8 => ?_
  obtain ⟨hs4, hHs4Eq⟩ : ∃ x : SSL_HANDSHAKE, x = hs3.set_secret (c0ArrZero 48) := ⟨_, rfl⟩
  rw [← hHs4Eq] at hm8; clear hm7
  sym => fsteps; ftactic =>
  refine wpRoInd_hs_zero_arr (hs := hs4) (hs' := hs4.set_client_handshake_secret (c0ArrZero 48))
    (off := 1608) (cap := 48) hMemzero (by decide)
    (SSL_HANDSHAKE.set_client_handshake_secret_toBytes hs4 (c0ArrZero 48))
    (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl hm8 fun m9 hm9 => ?_
  obtain ⟨hs5, hHs5Eq⟩ : ∃ x : SSL_HANDSHAKE,
      x = hs4.set_client_handshake_secret (c0ArrZero 48) := ⟨_, rfl⟩
  rw [← hHs5Eq] at hm9; clear hm8
  sym => fsteps; ftactic =>
  refine wpRoInd_hs_zero_arr (hs := hs5) (hs' := hs5.set_server_handshake_secret (c0ArrZero 48))
    (off := 1656) (cap := 48) hMemzero (by decide)
    (SSL_HANDSHAKE.set_server_handshake_secret_toBytes hs5 (c0ArrZero 48))
    (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl hm9 fun m10 hm10 => ?_
  obtain ⟨hs6, hHs6Eq⟩ : ∃ x : SSL_HANDSHAKE,
      x = hs5.set_server_handshake_secret (c0ArrZero 48) := ⟨_, rfl⟩
  rw [← hHs6Eq] at hm10; clear hm9
  sym => fsteps; ftactic =>
  refine wpRoInd_hs_zero_arr (hs := hs6) (hs' := hs6.set_ecdhe_private (c0ArrZero 32))
    (off := 2104) (cap := 32) hMemzero (by decide)
    (SSL_HANDSHAKE.set_ecdhe_private_toBytes hs6 (c0ArrZero 32))
    (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl hm10 fun m11 hm11 => ?_
  obtain ⟨hs7, hHs7Eq⟩ : ∃ x : SSL_HANDSHAKE, x = hs6.set_ecdhe_private (c0ArrZero 32) := ⟨_, rfl⟩
  rw [← hHs7Eq] at hm11; clear hm10
  sym => fsteps; ftactic =>
  refine wpRoInd_hs_zero_arr (hs := hs7) (hs' := hs7.set_ecdhe_shared (c0ArrZero 32))
    (off := 2168) (cap := 32) hMemzero (by decide)
    (SSL_HANDSHAKE.set_ecdhe_shared_toBytes hs7 (c0ArrZero 32))
    (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl hm11 fun m12 hm12 => ?_
  obtain ⟨hs8, hHs8Eq⟩ : ∃ x : SSL_HANDSHAKE, x = hs7.set_ecdhe_shared (c0ArrZero 32) := ⟨_, rfl⟩
  rw [← hHs8Eq] at hm12; clear hm11
  sym => fsteps; tactic =>
    rename_i m13 hm13
    obtain ⟨mF, hEx⟩ := stackalloc_exit_cell64 (p := sealedLenPtr)
      (v := BitVec.ofNat 64 (finBs.length + 22)) (by fperm hm13)
    refine ⟨mF, hEx.1, ?_⟩
    sym => fsteps; tactic =>
      let hsFin := hs8.set_in_handshake 0#8
      have hFinWr : hsFin.write_aead = actxApp := by
        dsimp only [hsFin]; rw [hHs8Eq, hHs7Eq, hHs6Eq, hHs5Eq, hHs4Eq, hHs3Eq]; rfl
      have hAppSeq0 : actxApp.seq = 0#64 := by simpa using hInvApp.2.2.2.2.2.2.2.2.2.2.1
      have hSecLen : hsSec.length = c.hash.digestLen := by
        dsimp only [hsSec]; rw [List.length_take, c0ArrToByteList_length]; omega
      have hAppLen : appSec.length = c.hash.digestLen := by
        dsimp only [appSec]; rw [List.length_take, c0ArrToByteList_length]; omega
      have hWrSecEq : Spec.Ssl.HandshakeClient.c0ArrSetPrefix hs2.write_traffic_secret appSec =
          Spec.Ssl.HandshakeClient.c0ArrSetPrefix hs.write_traffic_secret appSec := by
        have h1 : hs2.write_traffic_secret =
            Spec.Ssl.HandshakeClient.c0ArrSetPrefix hs.write_traffic_secret hsSec := by
          dsimp only [hs2, hs1]; rw [hCcsFields.2.2.2.2.2.2.1]; rfl
        rw [h1]
        exact c0ArrSetPrefix_overwrite hs.write_traffic_secret hsSec appSec
          (by omega) (by omega)
      have hFinEq : hsFin = hsWipeEphemeralFin
          ((hsCcs.set_write_aead hsFin.write_aead).set_write_traffic_secret
            (Spec.Ssl.HandshakeClient.c0ArrSetPrefix hs.write_traffic_secret appSec)) := by
        dsimp only [hsFin]
        rw [hHs8Eq, hHs7Eq, hHs6Eq, hHs5Eq, hHs4Eq, hHs3Eq]
        dsimp only [hs2, hs1, hsWipeEphemeralFin]
        rw [hWrSecEq]; rfl
      refine hQ hsFin mF ?_ (by rw [hFinWr]; exact hAppSeq0) hFinEq ?_
      · rw [hFinWr]
        refine ⟨by rw [hAppSeq0]; exact hInvApp, evpAeadVtableRo_of_inv hAeadRo hInvApp⟩
      · rw [hWireAdd] at hEx
        fperm hEx.2

#assert_std3 cw_seal_client_fin_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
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
# Shared Helpers for Server FSM ClientHello & Init Proofs
(`Proofs.Ssl.Tls13Server.FsmChHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Domain, `.rodata` Disjointness, & Null-Address Reservation -/

public theorem bv64_add_ofNat_srv (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem mem_inter_ro_of_same_dom_srv {ro : RoState} {m1 m2 : Mem 64}
    (hdom : ∀ k, k ∈ m1 ↔ k ∈ m2) (h1 : m1.inter ro.mem = ∅) : m2.inter ro.mem = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  have e := congrArg (fun x => x[k]?) h1
  change (m2 ∩ ro.mem)[k]? = (∅ : Mem 64)[k]?
  change (m1 ∩ ro.mem)[k]? = (∅ : Mem 64)[k]? at e
  simp only [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty] at e ⊢
  cases h2 : m2[k]? with
  | none => simp
  | some v =>
    have hm1 : k ∈ m1 := (hdom k).mpr (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h2]))
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hm1)
    rw [hv1] at e
    by_cases hkr : k ∈ ro.mem
    · simp [hkr] at e
    · simp [hkr]

public theorem at_same_dom_of_len_srv {p : BitVec 64} {a b : List UInt8}
    (hl : a.length = b.length) : ∀ k, k ∈ a.At p ↔ k ∈ b.At p := by
  intro k; simp only [mem_At_iff, hl]

public theorem region_same_dom_srv {p : BitVec 64} {n : Nat} {m1 m2 : Mem 64}
    (h1 : region p n m1) (h2 : region p n m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  obtain ⟨bs1, hl1, rfl⟩ := h1; obtain ⟨bs2, hl2, rfl⟩ := h2
  exact at_same_dom_of_len_srv (hl1.trans hl2.symm)

public theorem sep_same_dom_srv {A1 A2 B1 B2 : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hA : ∀ ma1 ma2, A1 ma1 → A2 ma2 → ∀ k, k ∈ ma1 ↔ k ∈ ma2)
    (hB : ∀ mb1 mb2, B1 mb1 → B2 mb2 → ∀ k, k ∈ mb1 ↔ k ∈ mb2)
    (hm1 : (A1 ⋆ B1) m1) (hm2 : (A2 ⋆ B2) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hm1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hm2
  intro k
  rw [← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, hA a1 a2 ha1 ha2 k, hB b1 b2 hb1 hb2 k]

public theorem eq_same_dom_srv {m0 : Mem 64} :
    ∀ ma1 ma2 : Mem 64, Eq m0 ma1 → Eq m0 ma2 → ∀ k, k ∈ ma1 ↔ k ∈ ma2 := by
  intro ma1 ma2 h1 h2 k; subst h1; subst h2; rfl

public theorem trBufMem_same_dom_srv {tr1 tr2 : SSL_TRANSCRIPT} {tb1 tb2 : List UInt8}
    (hbuf : tr1.buffer = tr2.buffer) (hlen : tr1.buffer ≠ 0#64 → tb1.length = tb2.length) :
    ∀ m1 m2, TrBufMem tr1 tb1 m1 → TrBufMem tr2 tb2 m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  intro m1 m2 h1 h2 k
  unfold TrBufMem at h1 h2; rw [← hbuf] at h2
  by_cases hb : tr1.buffer = 0#64
  · rw [ite_eq_left hb] at h1 h2
    have hm1 := emp_iff.mp h1; have hm2 := emp_iff.mp h2; subst hm1; subst hm2; rfl
  · rw [ite_eq_right hb] at h1 h2; subst h1; subst h2
    exact at_same_dom_of_len_srv (hlen hb) k

public theorem nullReserved_of_same_dom_srv {ro : RoState} {m1 m2 : Mem 64}
    (hdom : ∀ k, k ∈ m1 ↔ k ∈ m2) (hn : tlsBothNullReserved ro m1) :
    tlsBothNullReserved ro m2 :=
  hn.elim (fun h0 => Or.inl ((hdom 0#64).mp h0)) Or.inr

public theorem nullReserved_of_sep_eq_srv {ro : RoState} {m0 m1 : Mem 64} {A : Mem 64 → Prop}
    (hn : tlsBothNullReserved ro m0) (hm : (Eq m0 ⋆ A) m1) : tlsBothNullReserved ro m1 := by
  rcases hn with h0 | hro
  · left
    obtain ⟨ma, mb, hu, _, rfl, _⟩ := sep_iff.mp hm
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl h0
  · exact Or.inr hro

public theorem nullReserved_of_store_srv {ro : RoState} {m : Mem 64} {t : Ty} {a : BitVec 64}
    {v : Val t} (hn : tlsBothNullReserved ro m) :
    tlsBothNullReserved ro (storeMem m t a v) := by
  rcases hn with h0 | hro
  · left
    dsimp only [storeMem]
    rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl h0
  · exact Or.inr hro

public theorem stackalloc_ne_null_srv {ro : RoState} {m m_all : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hn : tlsBothNullReserved ro m) (hro : (bs.At p).inter ro.mem = ∅)
    (hmall : (Eq m ⋆ bytes p bs) m_all) (hpos : 0 < bs.length) : p ≠ 0#64 := by
  intro hp; subst hp
  have hmem : (0#64 : BitVec 64) ∈ bs.At 0#64 := (mem_At_iff bs 0#64 0#64).mpr ⟨0, hpos, by simp⟩
  rcases hn with hm0 | hro0
  · obtain ⟨m1, m2, _, hd, rfl, h2⟩ := sep_iff.mp hmall
    have hm2 : (0#64 : BitVec 64) ∈ m2 := h2 ▸ hmem
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd 0#64
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨hm0, hm2⟩
  · have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hro 0#64
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨hmem, hro0⟩

public theorem hsAeadVtablesRo_of_same_aead {ro : RoState} {m m' : Mem 64}
    {hs hs' : SSL_HANDSHAKE} (hv : HsAeadVtablesRo ro m hs)
    (hr : hs'.read_aead = hs.read_aead) (hw : hs'.write_aead = hs.write_aead)
    (hd : m'.inter ro.mem = ∅) : HsAeadVtablesRo ro m' hs' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hr] at h ⊢; exact ⟨hd, (hv.1 h).2⟩
  · rw [hw] at h ⊢; exact ⟨hd, (hv.2 h).2⟩

public theorem bytesReadableDisj_mono_m {ro : RoState} {R : Mem 64 → Prop} {m m' : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hd : BytesReadableDisj ro R m p bs)
    (hdisj : m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) :
    BytesReadableDisj ro R m' p bs :=
  hd.elim Or.inl fun ⟨h1, h2⟩ => Or.inr ⟨hdisj h1, h2⟩

public theorem bytesReadableDisj_of_eq_frame {ro : RoState} {R : Mem 64 → Prop} {m mR : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hmR : R mR) (hd : BytesReadableDisj ro R m p bs) :
    BytesReadableDisj ro (Eq mR) m p bs := by
  rcases hd with hR | hro
  · left; intro mr hmr; subst hmr; exact hR mR hmR
  · exact Or.inr hro

public theorem trFrame_to_bytesReadableDisj_fch {ro : RoState} {R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hd : TrFrameBytesReadable ro m R p bs) :
    BytesReadableDisj ro R m p bs := Or.inl hd

public theorem trFrame_of_eq_frame_fch {ro : RoState} {R : Mem 64 → Prop} {m mR : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hmR : R mR) (hd : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m (Eq mR) p bs := fun mr hmr => by
  subst hmr; exact hd mR hmR

public theorem trFrame_weaken_frame_fch {ro : RoState} {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hd : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m (P ⋆ R) p bs := fun mr hmr => by
  obtain ⟨m1, m2, hu, hd2, _, h2⟩ := sep_iff.mp hmr
  obtain ⟨R', hR'⟩ := hd m2 h2
  exact ⟨Eq m1 ⋆ R', by
    have hcomb := sep_iff.mpr ⟨m1, m2, hu, hd2, rfl, hR'⟩
    fperm hcomb⟩

public theorem trFrame_slice_fch {ro : RoState} {R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} {off n : Nat}
    (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hd : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m R (p + BitVec.ofNat 64 off) ((bs.drop off).take n) :=
  fun mr hmr => by
    obtain ⟨R', hR'⟩ := hd mr hmr
    have hsp := sep_slice_focus p bs bs.length off n R' mr rfl (by omega) (by omega) hR'
    exact ⟨_, hsp⟩

public theorem bytesReadableDisj_to_x509Frame {ro : RoState} {R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hd : BytesReadableDisj ro R m p bs) :
    X509FrameBytesReadable ro m R p bs := hd

/-! ## 2. `SSL_SERVER_CTX` / `SSL_HANDSHAKE` / `SSL_TRANSCRIPT` Split & Repack Helpers -/

public theorem ctx_split_hs_fch (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) :
    Eq (ctx.At ctxPtr) =
      (Eq (ctx.hs.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) := by
  change bytes ctxPtr ctx.toBytes = _
  rw [bytes_split_n ctxPtr ctx.toBytes 2752 (by simp [SSL_SERVER_CTX.toBytes_length])
    (by simp [SSL_SERVER_CTX.toBytes_length])]
  have hhs : ctx.toBytes.take 2752 = ctx.hs.toBytes := by simpa using SSL_SERVER_CTX.slice_hs ctx
  rw [hhs]; rfl

public theorem ctx_repack_hs_fch (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) (hs' : SSL_HANDSHAKE) :
    (Eq (hs'.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) =
      Eq ((ctx.set_hs hs').At ctxPtr) := by
  rw [ctx_split_hs_fch ctxPtr (ctx.set_hs hs')]
  have h1 : (ctx.set_hs hs').hs = hs' := rfl
  have h2 : (ctx.set_hs hs').toBytes.drop 2752 = ctx.toBytes.drop 2752 := by
    rw [← SSL_SERVER_CTX.set_hs_toBytes]; simp [SSL_HANDSHAKE.toBytes_length]
  rw [h1, h2]

public theorem ctx_split_tr_fch (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (ctx.At ctxPtr) ⋆ F) m) :
    (Eq (ctx.hs.transcript.At (ctxPtr + 48#64)) ⋆
      Eq ((ctx.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
      Eq ((ctx.hs.toBytes.take 48).At ctxPtr) ⋆
      Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ F) m := by
  rw [ctx_split_hs_fch ctxPtr ctx] at hm
  have hf := sep_slice_focus ctxPtr ctx.hs.toBytes 2752 48 248
    (Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ F) m
    (SSL_HANDSHAKE.toBytes_length ctx.hs) (by decide) (by decide) (by fperm hm)
  rw [SSL_HANDSHAKE.slice_transcript ctx.hs] at hf
  have hadd : (ctxPtr + BitVec.ofNat 64 48) + BitVec.ofNat 64 248 = ctxPtr + 296#64 := by
    rw [bv64_add_ofNat_srv]
  rw [hadd] at hf
  fperm hf

public theorem ctx_repack_tr_fch (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) (tr' : SSL_TRANSCRIPT)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (tr'.At (ctxPtr + 48#64)) ⋆
      Eq ((ctx.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
      Eq ((ctx.hs.toBytes.take 48).At ctxPtr) ⋆
      Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ F) m) :
    (Eq ((ctx.set_hs (ctx.hs.set_transcript tr')).At ctxPtr) ⋆ F) m := by
  have hrep := sep_slice_repack ctxPtr ctx.hs.toBytes tr'.toBytes
    (ctx.hs.set_transcript tr').toBytes 2752 48 248
    (Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ F) m
    (SSL_HANDSHAKE.toBytes_length ctx.hs) (SSL_TRANSCRIPT.toBytes_length tr')
    (by decide) (by decide)
    (by rw [← SSL_HANDSHAKE.set_transcript_toBytes])
    (by
      have hadd : (ctxPtr + BitVec.ofNat 64 48) + BitVec.ofNat 64 248 = ctxPtr + 296#64 := by
        rw [bv64_add_ofNat_srv]
      rw [hadd]; fperm hm)
  have h1 : ((Eq ((ctx.hs.set_transcript tr').At ctxPtr) ⋆
      Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) ⋆ F) m := by fperm hrep
  rw [ctx_repack_hs_fch] at h1; exact h1

public theorem ctx_split_legacy_sid (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    (k : Nat) (hk : k ≤ 32) {F : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (ctx.At ctxPtr) ⋆ F) m) :
    (Eq (((c0ArrToByteList ctx.hs.legacy_session_id).take k).At (ctxPtr + 2280#64)) ⋆
      Eq ((ctx.hs.toBytes.drop (2280 + k)).At (ctxPtr + BitVec.ofNat 64 (2280 + k))) ⋆
      Eq ((ctx.hs.toBytes.take 2280).At ctxPtr) ⋆
      Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ F) m := by
  rw [ctx_split_hs_fch ctxPtr ctx] at hm
  have hf := sep_slice_focus ctxPtr ctx.hs.toBytes 2752 2280 k
    (Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ F) m
    (SSL_HANDSHAKE.toBytes_length ctx.hs) (by omega) (by decide) (by fperm hm)
  have htk : (ctx.hs.toBytes.drop 2280).take k =
      (c0ArrToByteList ctx.hs.legacy_session_id).take k := by
    have h2 : List.take k (List.drop 2280 ctx.hs.toBytes) =
        List.take k (List.take 32 (List.drop 2280 ctx.hs.toBytes)) := by
      rw [List.take_take, Nat.min_eq_left hk]
    rw [h2, SSL_HANDSHAKE.slice_legacy_session_id ctx.hs]; rfl
  rw [htk, bv64_add_ofNat_srv] at hf
  fperm hf

public theorem ctx_repack_legacy_sid (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    (sid : List UInt8) (hk : sid.length ≤ 32) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (sid.At (ctxPtr + 2280#64)) ⋆
      Eq ((ctx.hs.toBytes.drop (2280 + sid.length)).At
        (ctxPtr + BitVec.ofNat 64 (2280 + sid.length))) ⋆
      Eq ((ctx.hs.toBytes.take 2280).At ctxPtr) ⋆
      Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ F) m) :
    (Eq ((ctx.set_hs (ctx.hs.set_legacy_session_id
      (c0ArrSetPrefix ctx.hs.legacy_session_id sid))).At ctxPtr) ⋆ F) m := by
  let arr := c0ArrSetPrefix ctx.hs.legacy_session_id sid
  have harrL : (sid ++ (c0ArrToByteList ctx.hs.legacy_session_id).drop sid.length).length = 32 := by
    rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega
  have harrB : c0ArrToByteList arr =
      sid ++ (c0ArrToByteList ctx.hs.legacy_session_id).drop sid.length :=
    c0ArrToByteList_fromBytes 32 _ harrL
  have hset : (ctx.hs.set_legacy_session_id arr).toBytes =
      ctx.hs.toBytes.take 2280 ++ sid ++ ctx.hs.toBytes.drop (2280 + sid.length) := by
    rw [← SSL_HANDSHAKE.set_legacy_session_id_toBytes]
    change ctx.hs.toBytes.take 2280 ++ c0ArrToByteList arr ++ ctx.hs.toBytes.drop 2312 = _
    rw [harrB]
    have hsl := SSL_HANDSHAKE.slice_legacy_session_id ctx.hs
    have hdrop : ctx.hs.toBytes.drop (2280 + sid.length) =
        (c0ArrToByteList ctx.hs.legacy_session_id).drop sid.length ++
        ctx.hs.toBytes.drop 2312 := by
      have h32 : (ctx.hs.toBytes.drop 2280).take 32 =
          c0ArrToByteList ctx.hs.legacy_session_id := hsl
      rw [← h32, ← List.drop_drop, List.drop_take, List.drop_drop]
      have hsplit := (List.take_append_drop (32 - sid.length)
        (ctx.hs.toBytes.drop (2280 + sid.length))).symm
      rw [List.drop_drop, show 2280 + sid.length + (32 - sid.length) = 2312 by omega] at hsplit
      exact hsplit
    rw [hdrop, ← List.append_assoc, ← List.append_assoc]
  have hrep := sep_slice_repack ctxPtr ctx.hs.toBytes sid
    (ctx.hs.set_legacy_session_id arr).toBytes 2752 2280 sid.length
    (Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ F) m
    (SSL_HANDSHAKE.toBytes_length ctx.hs) rfl (by omega) (by decide) hset.symm
    (by
      have hadd : (ctxPtr + BitVec.ofNat 64 2280) + BitVec.ofNat 64 sid.length =
          ctxPtr + BitVec.ofNat 64 (2280 + sid.length) := bv64_add_ofNat_srv ctxPtr 2280 sid.length
      rw [hadd]; fperm hm)
  have h1 : ((Eq ((ctx.hs.set_legacy_session_id arr).At ctxPtr) ⋆
      Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) ⋆ F) m := by fperm hrep
  rw [ctx_repack_hs_fch] at h1; exact h1

public theorem hsZeroFrom_eq_hsZeroPreservingTranscript (hs : SSL_HANDSHAKE) :
    hsZeroFrom hs = hsZeroPreservingTranscript hs := by
  cases hs with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ra wa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases ra with | mk _ _ _ _ _ _ _ rctx _ _ =>
      cases rctx
      cases wa with | mk _ _ _ _ _ _ _ wctx _ _ =>
        cases wctx
        rfl

public theorem srvCtxBufPreserved_refl (ctx : SSL_SERVER_CTX) : SrvCtxBufPreserved ctx ctx :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

public theorem srvCtxBufPreserved_trans {c3 c2 c1 : SSL_SERVER_CTX}
    (h32 : SrvCtxBufPreserved c3 c2) (h21 : SrvCtxBufPreserved c2 c1) :
    SrvCtxBufPreserved c3 c1 :=
  ⟨⟨h32.1.1.trans h21.1.1, h32.1.2.1.trans h21.1.2.1, h32.1.2.2.1.trans h21.1.2.2.1,
    h32.1.2.2.2.1.trans h21.1.2.2.2.1, h32.1.2.2.2.2.1.trans h21.1.2.2.2.2.1,
    h32.1.2.2.2.2.2.1.trans h21.1.2.2.2.2.2.1, h32.1.2.2.2.2.2.2.1.trans h21.1.2.2.2.2.2.2.1,
    h32.1.2.2.2.2.2.2.2.1.trans h21.1.2.2.2.2.2.2.2.1,
    h32.1.2.2.2.2.2.2.2.2.1.trans h21.1.2.2.2.2.2.2.2.2.1,
    h32.1.2.2.2.2.2.2.2.2.2.trans h21.1.2.2.2.2.2.2.2.2.2⟩,
   h32.2.trans h21.2⟩

public theorem srvCtxFailClosed_bufPreserved (ctx : SSL_SERVER_CTX) (alert : BitVec 32) :
    SrvCtxBufPreserved (srvCtxFailClosed ctx alert) ctx ∧
    (srvCtxFailClosed ctx alert).hs.hs_buf_len = ctx.hs.hs_buf_len := by
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩

public theorem srvFailEmitBytes_eq_pure {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {hsBufBs trBuf : List UInt8} {st : SrvPureState} (alert : BitVec 32) (allowPlain : Bool)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    srvFailEmitBytes hs alert allowPlain (st.wrAead?.map fun (c, k, _) => (c, k)) =
      srvFailEmitBytesPure st alert allowPlain := by
  have hIsSrv := hM.2.2.2.2.1
  have hInHs := hM.2.2.2.1
  have hCcs := hM.2.2.2.2.2.2.2.1
  have hWrSt := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWrSeq := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold srvFailEmitBytes srvFailEmitBytesPure
  cases hwr : st.wrAead? with
  | none =>
    rw [hwr] at hWrSt
    have ha0 : hs.write_aead.ctx.aead = 0#64 := hWrSt
    simp [ha0]
  | some p =>
    rcases p with ⟨c, wrKeys, seq⟩
    rw [hwr] at hWrSt hWrSeq
    have hann : hs.write_aead.ctx.aead ≠ 0#64 := hWrSt.1.2.2.2.1
    have hseq : hs.write_aead.seq = seq := hWrSeq c wrKeys seq rfl
    rw [ite_eq_left hann, hseq]
    simp only [Option.map_some]
    by_cases hsat : seq = 0xffffffffffffffff#64
    · rw [ite_eq_left hsat]
      have hsatU : UInt64.ofBitVec seq = 0xffffffffffffffff := by subst hsat; rfl
      simp [tlsRecordSealBssl, hsatU]
    · rw [ite_eq_right hsat]
      have hccsIff : (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8) ↔
          ((!st.isServer) = true ∧ (!st.ccsSent) = true ∧ st.inHandshake = true) := by
        rw [← hIsSrv, ← hCcs, ← hInHs]; simp
      simp only [hccsIff]

public theorem srvOutSliceMem_of_failEmitOutMem {ro : RoState} {hsPtr outPtr outLenPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    {alert : BitVec 32} {allowPlain : Bool} {outCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hLenNN : outLenPtr ≠ 0#64)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st)
    (hm : (SrvFailEmitOutMem hs alert allowPlain (st.wrAead?.map fun (c, k, _) => (c, k))
      outPtr outLenPtr outCap 0#64 ⋆ F) m) :
    (SrvOutSliceMem outPtr outLenPtr outCap
      (if outPtr ≠ 0#64 then srvFailEmitBytesPure st alert allowPlain else []) ⋆ F) m := by
  unfold SrvFailEmitOutMem at hm
  unfold SrvOutSliceMem
  by_cases hOut0 : outPtr = 0#64
  · simp only [hOut0, true_or, ↓reduceIte, hLenNN] at hm ⊢
    simpa [hOut0] using hm
  · have hNotOr : ¬ (outPtr = 0#64 ∨ outLenPtr = 0#64) := by
      intro h; rcases h with h | h <;> contradiction
    rw [ite_eq_right hNotOr] at hm
    rw [ite_eq_right hOut0, ite_eq_left hOut0]
    rw [← srvFailEmitBytes_eq_pure alert allowPlain hM]
    by_cases hSat : hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.write_aead.seq = 0xffffffffffffffff#64
    · rw [ite_eq_left hSat] at hm
      have hbsNil : srvFailEmitBytes hs alert allowPlain
          (st.wrAead?.map fun (c, k, _) => (c, k)) = [] := by
        rw [srvFailEmitBytes_eq_pure alert allowPlain hM]
        have hWrSt := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hWrSeq :=
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        unfold srvFailEmitBytesPure
        cases hwr : st.wrAead? with
        | none => rw [hwr] at hWrSt; exact absurd hWrSt hSat.1
        | some p =>
          rcases p with ⟨c, wrKeys, seq⟩
          rw [hwr] at hWrSeq
          have hsEq : seq = 0xffffffffffffffff#64 := (hWrSeq c wrKeys seq rfl).symm.trans hSat.2
          simp [hsEq]
      rw [hbsNil, List.length_nil,
        show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr]
      simp only [BitVec.add_zero, Nat.sub_zero, emp_sep]; fperm hm
    · rw [ite_eq_right hSat] at hm; fperm hm

public theorem emitShRecBytes_hrr_len (grp cipher : BitVec 16)
    (sid rand32 pubX pubP : List UInt8) (hr : rand32.length = 32) :
    (emitShRecBytes grp cipher true sid rand32 pubX pubP).length = 61 + sid.length := by
  unfold emitShRecBytes
  simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil,
    u16BeBytes_length, u24BeBytes_length, hr]
  omega

public theorem extractEd25519CertFull_pub32_length {certDer : List UInt8}
    {m d : Nat} {ext : ExtractedEd25519Cert}
    (h : extractEd25519CertFull certDer m d = some ext) : ext.pub32.length = 32 := by
  unfold extractEd25519CertFull at h
  dsimp only at h
  repeat (first | (split at h <;> try contradiction))
  injection h with heq; subst heq
  rename_i hpk _
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hpk
  simp only [List.length_drop, hpk.1]

/-! ## 3. `TranscriptStructMem` → Concrete `SSL_TRANSCRIPT` Extraction -/

private theorem transcriptHdrMem_to_bytes_fch {trPtr mdPtr : BitVec 64} {act err : BitVec 32}
    {blen bcap bufPtr : BitVec 64} {m : Mem 64}
    (hm : TranscriptHdrMem trPtr mdPtr act err blen bcap bufPtr m) :
    ∃ bs : List UInt8, bs.length = 40 ∧ m = bs.At trPtr ∧
      (bs.drop 16).take 8 = Int.toBytes 8 blen.toInt ∧
      (bs.drop 24).take 8 = Int.toBytes 8 bcap.toInt ∧
      (bs.drop 32).take 8 = Int.toBytes 8 bufPtr.toInt := by
  unfold TranscriptHdrMem at hm
  rw [cell_i32_eq_bytes, cell_i32_eq_bytes] at hm
  dsimp only [bytes, cell64] at hm
  let b0 := Int.toBytes 8 mdPtr.toInt
  let b1 := Int.toBytes 4 act.toInt
  let b2 := Int.toBytes 4 err.toInt
  let b3 := Int.toBytes 8 blen.toInt
  let b4 := Int.toBytes 8 bcap.toInt
  let b5 := Int.toBytes 8 bufPtr.toInt
  have hl0 : b0.length = 8 := Int.toBytes_length 8 _
  have hl1 : b1.length = 4 := Int.toBytes_length 4 _
  have hl2 : b2.length = 4 := Int.toBytes_length 4 _
  have hl3 : b3.length = 8 := Int.toBytes_length 8 _
  have hl4 : b4.length = 8 := Int.toBytes_length 8 _
  have hl5 : b5.length = 8 := Int.toBytes_length 8 _
  let bs := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5
  have hbsL : bs.length = 40 := by
    simp only [bs, List.length_append, hl0, hl1, hl2, hl3, hl4, hl5]
  have hAt : Eq (bs.At trPtr) m := by
    have h45 : Eq ((b4 ++ b5).At (trPtr + 24#64)) =
        (Eq (b4.At (trPtr + 24#64)) ⋆ Eq (b5.At (trPtr + 32#64))) := by
      rw [Mem.At_append_sep b4 b5 (trPtr + 24#64) (by omega), hl4, bv64_add_ofNat_srv]
    have h345 : Eq ((b3 ++ (b4 ++ b5)).At (trPtr + 16#64)) =
        (Eq (b3.At (trPtr + 16#64)) ⋆ Eq ((b4 ++ b5).At (trPtr + 24#64))) := by
      rw [Mem.At_append_sep b3 (b4 ++ b5) (trPtr + 16#64) (by simp [hl3, hl4, hl5]), hl3,
        bv64_add_ofNat_srv]
    have h2345 : Eq ((b2 ++ (b3 ++ (b4 ++ b5))).At (trPtr + 12#64)) =
        (Eq (b2.At (trPtr + 12#64)) ⋆ Eq ((b3 ++ (b4 ++ b5)).At (trPtr + 16#64))) := by
      rw [Mem.At_append_sep b2 _ (trPtr + 12#64) (by simp [hl2, hl3, hl4, hl5]), hl2,
        bv64_add_ofNat_srv]
    have h12345 : Eq ((b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))).At (trPtr + 8#64)) =
        (Eq (b1.At (trPtr + 8#64)) ⋆ Eq ((b2 ++ (b3 ++ (b4 ++ b5))).At (trPtr + 12#64))) := by
      rw [Mem.At_append_sep b1 _ (trPtr + 8#64) (by simp [hl1, hl2, hl3, hl4, hl5]), hl1,
        bv64_add_ofNat_srv]
    have h012345 : Eq ((b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5))))).At trPtr) =
        (Eq (b0.At trPtr) ⋆ Eq ((b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))).At (trPtr + 8#64))) := by
      rw [Mem.At_append_sep b0 _ trPtr (by simp [hl0, hl1, hl2, hl3, hl4, hl5]), hl0]
    have hassoc : bs = b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))) := by simp [bs]
    rw [hassoc, h012345, h12345, h2345, h345, h45]
    fperm hm
  have hd16 : (bs.drop 16).take 8 = b3 := by
    have hpre : (b0 ++ b1 ++ b2).length = 16 := by simp [hl0, hl1, hl2]
    have heq : bs = (b0 ++ b1 ++ b2) ++ (b3 ++ (b4 ++ b5)) := by simp [bs]
    rw [heq, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd24 : (bs.drop 24).take 8 = b4 := by
    have hpre : (b0 ++ b1 ++ b2 ++ b3).length = 24 := by simp [hl0, hl1, hl2, hl3]
    have heq : bs = (b0 ++ b1 ++ b2 ++ b3) ++ (b4 ++ b5) := by simp [bs]
    rw [heq, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd32 : (bs.drop 32).take 8 = b5 := by
    have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = 32 := by simp [hl0, hl1, hl2, hl3, hl4]
    change ((b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5).drop 32).take 8 = b5
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.take_of_length_le (by omega)]
  exact ⟨bs, hbsL, hAt.symm, hd16, hd24, hd32⟩

private theorem array_i32_to_bytes_fch {p : BitVec 64} {xs : List (BitVec 32)} {m : Mem 64}
    (hlen : 4 * xs.length ≤ 2 ^ 64) (hm : array (t := i32) p xs m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ m = bs.At p := by
  induction xs generalizing p m with
  | nil =>
    have h0 : ([] : List UInt8).At p = ∅ :=
      (eq_empty_eq_emp ▸
        (congrFun (region_zero (a := p)) (([] : List UInt8).At p)).mp ⟨[], rfl, rfl⟩).symm
    exact ⟨[], rfl, by rw [h0]; exact emp_iff.mp hm⟩
  | cons x tl ih =>
    simp only [array] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨bs2, hl2, rfl⟩ := ih (by simp at hlen; omega) h2
    rw [cell_i32_eq_bytes] at h1; dsimp only [bytes] at h1
    have h1' : m1 = (Int.toBytes 4 x.toInt).At p := h1.symm
    have htot : (Int.toBytes 4 x.toInt).length + bs2.length ≤ 2 ^ 64 := by
      rw [Int.toBytes_length, hl2]; simp at hlen; omega
    have hsep : (Eq ((Int.toBytes 4 x.toInt).At p) ⋆ Eq (bs2.At (p + 4#64))) m :=
      sep_iff.mpr ⟨m1, bs2.At (p + 4#64), hu, hd, h1'.symm, rfl⟩
    rw [← show Eq (((Int.toBytes 4 x.toInt) ++ bs2).At p) =
      (Eq ((Int.toBytes 4 x.toInt).At p) ⋆ Eq (bs2.At (p + 4#64))) by
        rw [Mem.At_append_sep _ _ p htot, Int.toBytes_length]] at hsep
    exact ⟨Int.toBytes 4 x.toInt ++ bs2,
      by rw [List.length_append, Int.toBytes_length, hl2]; simp; omega, hsep.symm⟩

private theorem array64_to_bytes_fch {p : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    (hlen : 8 * xs.length ≤ 2 ^ 64) (hm : array64 p xs m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ m = bs.At p := by
  induction xs generalizing p m with
  | nil =>
    have h0 : ([] : List UInt8).At p = ∅ :=
      (eq_empty_eq_emp ▸
        (congrFun (region_zero (a := p)) (([] : List UInt8).At p)).mp ⟨[], rfl, rfl⟩).symm
    exact ⟨[], rfl, by rw [h0]; exact emp_iff.mp hm⟩
  | cons x tl ih =>
    simp only [array64] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨bs2, hl2, rfl⟩ := ih (by simp at hlen; omega) h2
    have h1' : m1 = (Int.toBytes 8 x.toInt).At p := h1.symm
    have htot : (Int.toBytes 8 x.toInt).length + bs2.length ≤ 2 ^ 64 := by
      rw [Int.toBytes_length, hl2]; simp at hlen; omega
    have hsep : (Eq ((Int.toBytes 8 x.toInt).At p) ⋆ Eq (bs2.At (p + 8#64))) m :=
      sep_iff.mpr ⟨m1, bs2.At (p + 8#64), hu, hd, h1'.symm, rfl⟩
    rw [← show Eq (((Int.toBytes 8 x.toInt) ++ bs2).At p) =
      (Eq ((Int.toBytes 8 x.toInt).At p) ⋆ Eq (bs2.At (p + 8#64))) by
        rw [Mem.At_append_sep _ _ p htot, Int.toBytes_length]] at hsep
    exact ⟨Int.toBytes 8 x.toInt ++ bs2,
      by rw [List.length_append, Int.toBytes_length, hl2]; simp; omega, hsep.symm⟩

private theorem sha256Words_len_fch (st : HmacHkdf.State) : st.toWords.length = 8 := rfl

private theorem sha384List_len_fch (st : Sha384.Spec.State512) : st.toList.length = 8 := rfl

private theorem hashCtxMem_to_bytes_fch {h : Tls13Hash} {acc : List UInt8} {p : BitVec 64}
    {m : Mem 64} (hm : HashCtxMem h acc p m) :
    ∃ bs : List UInt8, bs.length = 208 ∧ m = bs.At p := by
  cases h with
  | sha256 =>
    unfold HashCtxMem Sha256CtxMem at hm
    have hr : acc.length % 64 < 64 := Nat.mod_lt _ (by decide)
    have htailL : (HmacHkdf.sha256Tail acc).length = acc.length % 64 := by
      unfold HmacHkdf.sha256Tail; rw [List.length_drop]; omega
    have hm_r : (array (t := i32) p (HmacHkdf.sha256Chain acc).toWords ⋆
        (cell (t := i32) (p + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
        (cell (t := i32) (p + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
        (Eq ((HmacHkdf.sha256Tail acc).At (p + 40#64)) ⋆
        (region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆
        (cell (t := i32) (p + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
        (cell (t := i32) (p + 108#64) 32#32 ⋆ region (p + 112#64) 96))))))) m := by
      fperm hm
    obtain ⟨ma, m1, hua, hda, hma, hm1⟩ := sep_iff.mp hm_r
    obtain ⟨ba, hbaL, rfl⟩ := array_i32_to_bytes_fch
      (by rw [sha256Words_len_fch]; decide) hma
    have hba32 : ba.length = 32 := by rw [sha256Words_len_fch] at hbaL; exact hbaL
    obtain ⟨mb, m2, hub, hdb, hmb, hm2⟩ := sep_iff.mp hm1
    obtain ⟨mc, m3, huc, hdc, hmc, hm3⟩ := sep_iff.mp hm2
    obtain ⟨md, m4, hud, hdd, hmd, hm4⟩ := sep_iff.mp hm3
    obtain ⟨me, m5, hue, hde, ⟨be, hbeL, rfl⟩, hm5⟩ := sep_iff.mp hm4
    obtain ⟨mf, m6, huf, hdf, hmf, hm6⟩ := sep_iff.mp hm5
    obtain ⟨mg, m7, hug, hdg, hmg, ⟨breg, hbregL, rfl⟩⟩ := sep_iff.mp hm6
    rw [cell_i32_eq_bytes] at hmb hmc hmf hmg; dsimp only [bytes] at hmb hmc hmf hmg
    let bb := Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8)).toInt
    let bc := Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)).toInt
    let bd := HmacHkdf.sha256Tail acc
    let bf := Int.toBytes 4 (BitVec.ofNat 32 (acc.length % 64)).toInt
    let bg := Int.toBytes 4 (32#32 : BitVec 32).toInt
    have hbdL : bd.length = acc.length % 64 := htailL
    let bs := ba ++ bb ++ bc ++ bd ++ be ++ bf ++ bg ++ breg
    have hbsL : bs.length = 208 := by
      simp only [bs, bb, bc, bf, bg, List.length_append, Int.toBytes_length,
        hba32, hbdL, hbeL, hbregL]; omega
    have hcat : Eq (bs.At p) m := by
      have hm_all : (Eq (ba.At p) ⋆ Eq (bb.At (p + 32#64)) ⋆ Eq (bc.At (p + 36#64)) ⋆
          Eq (bd.At (p + 40#64)) ⋆ Eq (be.At (p + 40#64 + BitVec.ofNat 64 (acc.length % 64))) ⋆
          Eq (bf.At (p + 104#64)) ⋆ Eq (bg.At (p + 108#64)) ⋆ Eq (breg.At (p + 112#64))) m := by
        have h6 : (Eq (bg.At (p + 108#64)) ⋆ Eq (breg.At (p + 112#64))) m6 :=
          sep_iff.mpr ⟨mg, breg.At _, hug, hdg, hmg, rfl⟩
        have h5 : (Eq (bf.At (p + 104#64)) ⋆ _) m5 := sep_iff.mpr ⟨mf, m6, huf, hdf, hmf, h6⟩
        have h4 : (Eq (be.At _) ⋆ _) m4 := sep_iff.mpr ⟨be.At _, m5, hue, hde, rfl, h5⟩
        have h3 : (Eq (bd.At _) ⋆ _) m3 := sep_iff.mpr ⟨md, m4, hud, hdd, hmd, h4⟩
        have h2 : (Eq (bc.At _) ⋆ _) m2 := sep_iff.mpr ⟨mc, m3, huc, hdc, hmc, h3⟩
        have h1 : (Eq (bb.At _) ⋆ _) m1 := sep_iff.mpr ⟨mb, m2, hub, hdb, hmb, h2⟩
        have h0 : (Eq (ba.At p) ⋆ _) m := sep_iff.mpr ⟨ba.At p, m1, hua, hda, rfl, h1⟩
        fperm h0
      have hde_m : Eq ((bd ++ be).At (p + 40#64)) =
          (Eq (bd.At (p + 40#64)) ⋆
            Eq (be.At (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)))) := by
        rw [Mem.At_append_sep bd be (p + 40#64) (by rw [hbdL, hbeL]; omega), hbdL]
      have hfg_m : Eq ((bf ++ bg).At (p + 104#64)) =
          (Eq (bf.At (p + 104#64)) ⋆ Eq (bg.At (p + 108#64))) := by
        rw [Mem.At_append_sep bf bg (p + 104#64) (by simp [bf, bg, Int.toBytes_length]),
          show bf.length = 4 from Int.toBytes_length 4 _, bv64_add_ofNat_srv]
      have hfgr_m : Eq (((bf ++ bg) ++ breg).At (p + 104#64)) =
          (Eq ((bf ++ bg).At (p + 104#64)) ⋆ Eq (breg.At (p + 112#64))) := by
        rw [Mem.At_append_sep (bf ++ bg) breg (p + 104#64)
            (by simp [bf, bg, Int.toBytes_length, hbregL]),
          show (bf ++ bg).length = 8 by simp [bf, bg, Int.toBytes_length], bv64_add_ofNat_srv]
      have hdefgr_m : Eq (((bd ++ be) ++ ((bf ++ bg) ++ breg)).At (p + 40#64)) =
          (Eq ((bd ++ be).At (p + 40#64)) ⋆ Eq (((bf ++ bg) ++ breg).At (p + 104#64))) := by
        have hlen : (bd ++ be).length = 64 := by rw [List.length_append, hbdL, hbeL]; omega
        rw [Mem.At_append_sep (bd ++ be) _ (p + 40#64)
            (by simp [hlen, bf, bg, Int.toBytes_length, hbregL]), hlen, bv64_add_ofNat_srv]
      have hc_m : Eq ((bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg))).At (p + 36#64)) =
          (Eq (bc.At (p + 36#64)) ⋆ Eq (((bd ++ be) ++ ((bf ++ bg) ++ breg)).At (p + 40#64))) := by
        rw [Mem.At_append_sep bc _ (p + 36#64)
            (by simp [bc, bf, bg, Int.toBytes_length, hbdL, hbeL, hbregL]; omega),
          show bc.length = 4 from Int.toBytes_length 4 _, bv64_add_ofNat_srv]
      have hb_m : Eq ((bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg)))).At (p + 32#64)) =
          (Eq (bb.At (p + 32#64)) ⋆
            Eq ((bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg))).At (p + 36#64))) := by
        rw [Mem.At_append_sep bb _ (p + 32#64)
            (by simp [bb, bc, bf, bg, Int.toBytes_length, hbdL, hbeL, hbregL]; omega),
          show bb.length = 4 from Int.toBytes_length 4 _, bv64_add_ofNat_srv]
      have ha_m : Eq ((ba ++ (bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg))))).At p) =
          (Eq (ba.At p) ⋆
            Eq ((bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg)))).At (p + 32#64))) := by
        rw [Mem.At_append_sep ba _ p
            (by simp [hba32, bb, bc, bf, bg, Int.toBytes_length, hbdL, hbeL, hbregL]; omega),
          hba32]
      have hassoc : bs = ba ++ (bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg)))) := by
        simp [bs]
      rw [hassoc, ha_m, hb_m, hc_m, hdefgr_m, hde_m, hfgr_m, hfg_m]
      fperm hm_all
    exact ⟨bs, hbsL, hcat.symm⟩
  | sha384 =>
    unfold HashCtxMem Sha384CtxMem at hm
    have hr : acc.length % 128 < 128 := Nat.mod_lt _ (by decide)
    have htailL : (sha384Tail acc).length = acc.length % 128 := by
      unfold sha384Tail; rw [List.length_drop]; omega
    have hm_r : (array64 p (sha384Chain acc).toList ⋆
        (array64 (p + 64#64)
          [packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64), BitVec.ofNat 64 acc.length] ⋆
        (Eq ((sha384Tail acc).At (p + 80#64)) ⋆
          region (p + 80#64 + BitVec.ofNat 64 (acc.length % 128))
            (128 - acc.length % 128)))) m := by
      fperm hm
    obtain ⟨ma, m1, hua, hda, hma, hm1⟩ := sep_iff.mp hm_r
    obtain ⟨ba, hbaL, rfl⟩ := array64_to_bytes_fch
      (by rw [sha384List_len_fch]; decide) hma
    have hba64 : ba.length = 64 := by rw [sha384List_len_fch] at hbaL; exact hbaL
    obtain ⟨mb, m2, hub, hdb, hmb, hm2⟩ := sep_iff.mp hm1
    obtain ⟨bb, hbbL, rfl⟩ := array64_to_bytes_fch (by simp) hmb
    have hbb16 : bb.length = 16 := by simpa using hbbL
    obtain ⟨mc, md, huc, hdc, hmc, ⟨bd, hbdL, rfl⟩⟩ := sep_iff.mp hm2
    let bc := sha384Tail acc
    have hbcL : bc.length = acc.length % 128 := htailL
    let bs := ba ++ bb ++ bc ++ bd
    have hbsL : bs.length = 208 := by
      simp only [bs, List.length_append, hba64, hbb16, hbcL, hbdL]; omega
    have hcat : Eq (bs.At p) m := by
      have hm_all : (Eq (ba.At p) ⋆ Eq (bb.At (p + 64#64)) ⋆ Eq (bc.At (p + 80#64)) ⋆
          Eq (bd.At (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) m := by
        have hcd : (Eq (bc.At (p + 80#64)) ⋆
            Eq (bd.At (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) m2 :=
          sep_iff.mpr ⟨mc, bd.At _, huc, hdc, hmc, rfl⟩
        have hbcd : (Eq (bb.At (p + 64#64)) ⋆ _) m1 :=
          sep_iff.mpr ⟨bb.At _, m2, hub, hdb, rfl, hcd⟩
        have h0 : (Eq (ba.At p) ⋆ _) m := sep_iff.mpr ⟨ba.At p, m1, hua, hda, rfl, hbcd⟩
        fperm h0
      have hcd_m : Eq ((bc ++ bd).At (p + 80#64)) =
          (Eq (bc.At (p + 80#64)) ⋆
            Eq (bd.At (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) := by
        rw [Mem.At_append_sep bc bd (p + 80#64) (by rw [hbcL, hbdL]; omega), hbcL]
      have hbcd_m : Eq ((bb ++ (bc ++ bd)).At (p + 64#64)) =
          (Eq (bb.At (p + 64#64)) ⋆ Eq ((bc ++ bd).At (p + 80#64))) := by
        rw [Mem.At_append_sep bb (bc ++ bd) (p + 64#64) (by simp [hbb16, hbcL, hbdL]; omega),
          hbb16, bv64_add_ofNat_srv]
      have habcd_m : Eq ((ba ++ (bb ++ (bc ++ bd))).At p) =
          (Eq (ba.At p) ⋆ Eq ((bb ++ (bc ++ bd)).At (p + 64#64))) := by
        rw [Mem.At_append_sep ba _ p (by simp [hba64, hbb16, hbcL, hbdL]; omega), hba64]
      have hassoc : bs = ba ++ (bb ++ (bc ++ bd)) := by simp [bs]
      rw [hassoc, habcd_m, hbcd_m, hcd_m]; fperm hm_all
    exact ⟨bs, hbsL, hcat.symm⟩

private theorem bv64_ofBytes_toBytes_eq (v : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v := by
  rw [ofBytes_toBytes_mod 8 v.toInt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hv := v.isLt
  have hti : v.toInt % (2 ^ (8 * 8) : Int) = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [hti]; omega

private theorem transcript_hdr_tail_to_struct_fch {trPtr blen bcap bufPtr : BitVec 64} {m : Mem 64}
    {bs1 bs2 : List UInt8} (hl1 : bs1.length = 40) (hl2 : bs2.length = 208)
    (hblen : (bs1.drop 16).take 8 = Int.toBytes 8 blen.toInt)
    (hbcap : (bs1.drop 24).take 8 = Int.toBytes 8 bcap.toInt)
    (hbuf : (bs1.drop 32).take 8 = Int.toBytes 8 bufPtr.toInt)
    (hm : (Eq (bs1.At trPtr) ⋆ Eq (bs2.At (trPtr + 40#64))) m) :
    ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr ∧ tr.buffer = bufPtr ∧
      tr.buffer_len = blen ∧ tr.buffer_cap = bcap := by
  let bs := bs1 ++ bs2
  have hbsL : bs.length = 248 := by rw [List.length_append, hl1, hl2]
  have hAt : m = bs.At trPtr := by
    have ha := Mem.At_append_sep bs1 bs2 trPtr (by omega)
    rw [hl1] at ha; exact (ha.symm ▸ hm).symm
  let tr := SSL_TRANSCRIPT.fromBytes bs
  have htrB : tr.toBytes = bs := SSL_TRANSCRIPT.toBytes_fromBytes bs (by omega)
  have hfield : ∀ (off : Nat) (x y : BitVec 64), off + 8 ≤ 40 →
      (tr.toBytes.drop off).take 8 = Int.toBytes 8 x.toInt →
      (bs1.drop off).take 8 = Int.toBytes 8 y.toInt → x = y := by
    intro off x y hoff hx hy
    rw [htrB] at hx
    have hd : ((bs1 ++ bs2).drop off).take 8 = (bs1.drop off).take 8 := by
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, hl1]; omega)]
    rw [hd, hy] at hx
    have hi := congrArg (BitVec.ofInt 64 ∘ Int.ofBytes) hx
    simp only [Function.comp_apply, bv64_ofBytes_toBytes_eq] at hi
    exact hi.symm
  exact ⟨tr, by rw [hAt, SSL_TRANSCRIPT.At, htrB],
    hfield 32 tr.buffer bufPtr (by decide) (SSL_TRANSCRIPT.slice_buffer tr) hbuf,
    hfield 16 tr.buffer_len blen (by decide) (SSL_TRANSCRIPT.slice_buffer_len tr) hblen,
    hfield 24 tr.buffer_cap bcap (by decide) (SSL_TRANSCRIPT.slice_buffer_cap tr) hbcap⟩

public theorem transcriptStructMem_to_struct_fch {ro : RoState} {trPtr : BitVec 64}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {bufPtr : BitVec 64} {m : Mem 64}
    (hm : TranscriptStructMem ro trPtr bt cid? bufPtr m) :
    ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr ∧ tr.buffer = bufPtr ∧
      tr.buffer_len = BitVec.ofNat 64 bt.buffer.length ∧
      tr.buffer_cap = BitVec.ofNat 64 bt.bufferCap := by
  unfold TranscriptStructMem at hm
  rcases hm with ⟨_, _, hmd⟩
  cases hbt : bt.md? with
  | none =>
    rw [hbt] at hmd; rcases hmd with ⟨_, hrest⟩
    split at hrest
    · rcases hrest with ⟨_, _, _, hm1⟩
      obtain ⟨m1, m2, hu, hd, hh, ⟨b2, hl2, rfl⟩⟩ := sep_iff.mp hm1
      obtain ⟨b1, hl1, rfl, hbl, hbc, hbuf⟩ := transcriptHdrMem_to_bytes_fch hh
      exact transcript_hdr_tail_to_struct_fch hl1 hl2 hbl hbc hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)
    · obtain ⟨m1, m2, hu, hd, hh, ⟨b2, hl2, rfl⟩⟩ := sep_iff.mp hrest
      obtain ⟨b1, hl1, rfl, hbl, hbc, hbuf⟩ := transcriptHdrMem_to_bytes_fch hh
      exact transcript_hdr_tail_to_struct_fch hl1 hl2 hbl hbc hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)
  | some h =>
    rw [hbt] at hmd; rcases hmd with ⟨_, _, _, _, _, _, hrest⟩
    split at hrest
    · rcases hrest with ⟨_, _, hm1⟩
      obtain ⟨m1, m2, hu, hd, hh, ⟨b2, hl2, rfl⟩⟩ := sep_iff.mp hm1
      obtain ⟨b1, hl1, rfl, hbl, hbc, hbuf⟩ := transcriptHdrMem_to_bytes_fch hh
      exact transcript_hdr_tail_to_struct_fch hl1 hl2 hbl hbc hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)
    · rcases hrest with ⟨_, hm1⟩
      obtain ⟨m1, m2, hu, hd, hh, hhc⟩ := sep_iff.mp hm1
      obtain ⟨b1, hl1, rfl, hbl, hbc, hbuf⟩ := transcriptHdrMem_to_bytes_fch hh
      obtain ⟨b2, hl2, rfl⟩ := hashCtxMem_to_bytes_fch hhc
      exact transcript_hdr_tail_to_struct_fch hl1 hl2 hbl hbc hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)

public theorem srvTrWf_of_trStruct {ro : RoState} {ctxPtr : BitVec 64} {ctx : SSL_SERVER_CTX}
    {tr' : SSL_TRANSCRIPT} {bt' : BufferedTranscript} {cid'? : Option Tls13Cipher}
    {trBuf' : List UInt8}
    (hst : TranscriptStructMem ro (ctxPtr + 48#64) bt' cid'? ctx.hs.transcript.buffer
      (tr'.At (ctxPtr + 48#64)))
    (hbuf : tr'.buffer = ctx.hs.transcript.buffer)
    (hlen : tr'.buffer_len = BitVec.ofNat 64 bt'.buffer.length)
    (hcap : tr'.buffer_cap = BitVec.ofNat 64 bt'.bufferCap)
    (hbuf0 : ctx.hs.transcript.buffer = 0#64 → bt'.bufferCap = 0)
    (hcapBuf : ctx.hs.transcript.buffer ≠ 0#64 →
      bt'.bufferCap = trBuf'.length ∧ trBuf'.length < 2 ^ 64 ∧
      trBuf'.take bt'.buffer.length = bt'.buffer) :
    SrvTrWf ro ctxPtr (ctx.hs.set_transcript tr') bt' cid'? trBuf' := by
  have htr : (ctx.hs.set_transcript tr').transcript = tr' := rfl
  refine ⟨by rw [htr, hbuf]; exact hst, ?_, ?_, ?_⟩
  · rw [htr]
    by_cases hb : ctx.hs.transcript.buffer = 0#64
    · left; rw [hbuf, hb]
    · right
      obtain ⟨hcE, hmax, _⟩ := hcapBuf hb
      have hblLe : bt'.buffer.length ≤ bt'.bufferCap := hst.2.1
      refine ⟨by rw [hcap, hcE], ?_, hmax⟩
      rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bt'.buffer.length < 2 ^ 64)]
      omega
  · rw [htr, hbuf]; exact hbuf0
  · rw [htr, hbuf]; intro hb; exact (hcapBuf hb).2.2

public theorem fsm_fail_call_fch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    {ctxPtr : BitVec 64} {alert : BitVec 32} {ctx : SSL_SERVER_CTX}
    {trBuf : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hCtxNN : ctxPtr ≠ 0#64) (hTrWf : TrBufWf ctx.hs.transcript trBuf)
    (hVtab : HsAeadVtablesRo ro m ctx.hs) (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ R) m)
    (hQ : ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ →
      (ctx.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) →
      (Eq ((srvCtxFailClosed ctx alert).At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆ R) m' →
      Q (-alert, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i32]) (bs := [i32]) "fsm_fail"
        (Arg.var ctxPtr, Arg.imm alert, ()) fun r => .ret (Arg.var r.fst, ())) m := by
  have hmA : ((Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf) ⋆ R) m := by fperm hm
  obtain ⟨m12, mR, hu, hd, hm12, hmR⟩ := sep_iff.mp hmA
  have hmEq : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ Eq mR) m := by
    have : ((Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨m12, mR, hu, hd, hm12, rfl⟩
    fperm this
  let trBuf' :=
    if ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64 then
      List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
        trBuf.drop ctx.hs.transcript.buffer_len.toNat
    else trBuf
  have htrL : ctx.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length := by
    intro hb
    dsimp only [trBuf']
    split
    · rcases hTrWf with h0 | ⟨_, hle, _⟩
      · exact absurd h0 hb
      · rw [List.length_append, List.length_replicate, List.length_drop]; omega
    · rfl
  refine ⟨fun r m' => r = (-alert, ()) ∧
      (Eq ((srvCtxFailClosed ctx alert).At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
        Eq mR) m',
    X, hFail _ m _ X ⟨ctx, trBuf, Eq mR, hCtxNN, hTrWf, hVtab, hmEq, fun m' hm' => ⟨rfl, hm'⟩⟩,
    fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hm'⟩ => ?_, fun _ _ _ _ hx => hx⟩
  cases hrc
  have hdom : ∀ k, k ∈ m ↔ k ∈ m' := by
    refine sep_same_dom_srv (A1 := Eq (ctx.At ctxPtr))
      (A2 := Eq ((srvCtxFailClosed ctx alert).At ctxPtr))
      (B1 := TrBufMem ctx.hs.transcript trBuf ⋆ Eq mR)
      (B2 := TrBufMem ctx.hs.transcript trBuf' ⋆ Eq mR)
      (fun a1 a2 h1 h2 => by
        subst h1; subst h2
        exact at_same_dom_of_len_srv (by simp [SSL_SERVER_CTX.toBytes_length]))
      (fun b1 b2 h1 h2 => sep_same_dom_srv
        (trBufMem_same_dom_srv rfl fun hb => (htrL hb).symm)
        eq_same_dom_srv h1 h2)
      (by fperm hmEq) (by fperm hm')
  have hDisj' : m'.inter ro.mem = ∅ := mem_inter_ro_of_same_dom_srv hdom hDisj
  have hmR' : (Eq ((srvCtxFailClosed ctx alert).At ctxPtr) ⋆
      TrBufMem ctx.hs.transcript trBuf' ⋆ R) m' := by
    have h1 : ((Eq ((srvCtxFailClosed ctx alert).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript trBuf') ⋆ Eq mR) m' := by fperm hm'
    obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp h1
    subst hmb
    have h2 : ((Eq ((srvCtxFailClosed ctx alert).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript trBuf') ⋆ R) m' :=
      sep_iff.mpr ⟨ma, mR, hua, hda, hma, hmR⟩
    fperm h2
  exact hQ trBuf' m' hDisj' htrL hmR'

/-! ## 4. `#assert_std3` Audits -/

#assert_std3 bv64_add_ofNat_srv
#assert_std3 mem_inter_ro_of_same_dom_srv
#assert_std3 at_same_dom_of_len_srv
#assert_std3 region_same_dom_srv
#assert_std3 sep_same_dom_srv
#assert_std3 eq_same_dom_srv
#assert_std3 trBufMem_same_dom_srv
#assert_std3 nullReserved_of_same_dom_srv
#assert_std3 nullReserved_of_sep_eq_srv
#assert_std3 nullReserved_of_store_srv
#assert_std3 stackalloc_ne_null_srv
#assert_std3 hsAeadVtablesRo_of_same_aead
#assert_std3 bytesReadableDisj_mono_m
#assert_std3 bytesReadableDisj_of_eq_frame
#assert_std3 trFrame_to_bytesReadableDisj_fch
#assert_std3 trFrame_of_eq_frame_fch
#assert_std3 trFrame_weaken_frame_fch
#assert_std3 trFrame_slice_fch
#assert_std3 bytesReadableDisj_to_x509Frame
#assert_std3 ctx_split_hs_fch
#assert_std3 ctx_repack_hs_fch
#assert_std3 ctx_split_tr_fch
#assert_std3 ctx_repack_tr_fch
#assert_std3 ctx_split_legacy_sid
#assert_std3 ctx_repack_legacy_sid
#assert_std3 hsZeroFrom_eq_hsZeroPreservingTranscript
#assert_std3 srvCtxBufPreserved_refl
#assert_std3 srvCtxBufPreserved_trans
#assert_std3 srvCtxFailClosed_bufPreserved
#assert_std3 srvFailEmitBytes_eq_pure
#assert_std3 srvOutSliceMem_of_failEmitOutMem
#assert_std3 emitShRecBytes_hrr_len
#assert_std3 extractEd25519CertFull_pub32_length
#assert_std3 transcriptStructMem_to_struct_fch
#assert_std3 srvTrWf_of_trStruct
#assert_std3 fsm_fail_call_fch

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

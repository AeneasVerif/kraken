/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmChHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmFinHelpers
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
# WP Soundness Proof for `srv_fin_verify_and_switch`
(`Proofs.Ssl.Tls13Server.srv_fin_verify_and_switch`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem wpCall {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs}
    (hS : ∀ xs m Q X, S xs m Q X → Γ f as bs xs m Q X)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem wpCallInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m Q' X)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨Q', X, hpre, hcont, fun _ _ _ _ hx => hx⟩

private theorem outMem_to_region {outPtr msgPtr ptLen : BitVec 64} {msgBs : List UInt8}
    {outCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hmsgL : msgBs.length = ptLen.toNat)
    (hCap : outPtr ≠ 0#64 ∧ msgPtr = outPtr → ptLen.toNat ≤ outCap)
    (hCapMax : outPtr ≠ 0#64 → outCap ≤ 2 ^ 64)
    (hm : ((if outPtr = 0#64 then emp
            else if msgPtr = outPtr then
              Eq (msgBs.At outPtr) ⋆ region (outPtr + ptLen) (outCap - ptLen.toNat)
            else region outPtr outCap) ⋆ F) m) :
    ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆ F) m := by
  by_cases ho : outPtr = 0#64
  · rw [ite_eq_left ho] at hm ⊢; exact hm
  · rw [ite_eq_right ho] at hm ⊢
    by_cases hmo : msgPtr = outPtr
    · rw [ite_eq_left hmo] at hm
      have hle := hCap ⟨ho, hmo⟩
      have hmx := hCapMax ho
      have hsp : region outPtr outCap =
          (region outPtr ptLen.toNat ⋆ region (outPtr + ptLen) (outCap - ptLen.toNat)) := by
        have h1 := region_split (a := outPtr) (n1 := ptLen.toNat) (n2 := outCap - ptLen.toNat)
          (by omega)
        rw [show ptLen.toNat + (outCap - ptLen.toNat) = outCap by omega,
          show BitVec.ofNat 64 ptLen.toNat = ptLen by simp] at h1
        exact h1
      rw [hsp]; framecalc using hm
    · rw [ite_eq_right hmo] at hm; exact hm

private theorem msg_trFrameBytesReadable {ro : RoState} {outPtr msgPtr ptLen : BitVec 64}
    {msgBs : List UInt8} {outCap : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hBr : outPtr = 0#64 ∨ msgPtr ≠ outPtr → TrFrameBytesReadable ro m R msgPtr msgBs) :
    TrFrameBytesReadable ro m
      (P ⋆ (if outPtr = 0#64 then emp
            else if msgPtr = outPtr then
              Eq (msgBs.At outPtr) ⋆ region (outPtr + ptLen) (outCap - ptLen.toNat)
            else region outPtr outCap) ⋆ R) msgPtr msgBs := by
  intro mr hmr
  by_cases hmo : outPtr ≠ 0#64 ∧ msgPtr = outPtr
  · rw [ite_eq_right hmo.1, ite_eq_left hmo.2] at hmr
    refine ⟨P ⋆ region (outPtr + ptLen) (outCap - ptLen.toNat) ⋆ R, ?_⟩
    rw [hmo.2]; fperm hmr
  · have hor : outPtr = 0#64 ∨ msgPtr ≠ outPtr := by
      by_cases ho : outPtr = 0#64
      · exact Or.inl ho
      · exact Or.inr (fun heq => hmo ⟨ho, heq⟩)
    obtain ⟨_, mR, hu, hd, hL, hmrR⟩ := sep_iff.mp hmr
    obtain ⟨R', hR'⟩ := hBr hor mR hmrR
    have hcomb : ((P ⋆ (if outPtr = 0#64 then emp
        else if msgPtr = outPtr then
          Eq (msgBs.At outPtr) ⋆ region (outPtr + ptLen) (outCap - ptLen.toNat)
        else region outPtr outCap)) ⋆ (Eq (msgBs.At msgPtr) ⋆ R')) mr :=
      sep_iff.mpr ⟨_, mR, hu, hd, hL, hR'⟩
    exact ⟨_, by fperm hcomb⟩

private theorem msg_bytesReadable_drop4 {ro : RoState} {outPtr msgPtr ptLen : BitVec 64}
    {msgBs : List UInt8} {outCap : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hmsgL : msgBs.length = ptLen.toNat) (hge4 : 4 ≤ msgBs.length)
    (hm : (P ⋆ (if outPtr = 0#64 then emp
            else if msgPtr = outPtr then
              Eq (msgBs.At outPtr) ⋆ region (outPtr + ptLen) (outCap - ptLen.toNat)
            else region outPtr outCap) ⋆ R) m)
    (hBr : outPtr = 0#64 ∨ msgPtr ≠ outPtr → TrFrameBytesReadable ro m R msgPtr msgBs) :
    BytesReadable ro m (msgPtr + 4#64) (msgBs.drop 4) := by
  have hFull : BytesReadable ro m msgPtr msgBs := by
    by_cases hmo : outPtr ≠ 0#64 ∧ msgPtr = outPtr
    · rw [ite_eq_right hmo.1, ite_eq_left hmo.2] at hm
      exact Or.inl ⟨P ⋆ region (outPtr + ptLen) (outCap - ptLen.toNat) ⋆ R,
        by rw [hmo.2]; fperm hm⟩
    · have hor : outPtr = 0#64 ∨ msgPtr ≠ outPtr := by
        by_cases ho : outPtr = 0#64
        · exact Or.inl ho
        · exact Or.inr (fun heq => hmo ⟨ho, heq⟩)
      exact bytesReadable_of_disj (by fperm hm) (Or.inl (hBr hor))
  have h1 := bytesReadable_slice (off := 4) (n := msgBs.length - 4) (by omega)
    (by have := ptLen.isLt; omega) hFull
  rwa [List.take_of_length_le (by rw [List.length_drop]; omega)] at h1

private theorem stackalloc_exit_disj {ro : RoState} {H : Mem 64 → Prop} {p : BitVec 64} {sz : Nat}
    {m : Mem 64} {P : Mem 64 → Prop}
    (hD : m.inter ro.mem = ∅) (hm : (H ⋆ region p sz) m)
    (hP : ∀ m', m'.inter ro.mem = ∅ → H m' → P m') :
    ∃ m', (Eq m' ⋆ region p sz) m ∧ P m' := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hm
  have hmlD : ml.inter ro.mem = ∅ := inter_of_union_left (hu ▸ hD)
  exact ⟨ml, sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr⟩, hP ml hmlD hml⟩

private theorem hs_noAlias_c0_aead {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64} {c : Tls13Cipher}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hHlen : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen)
    (hm : (Eq (hs.At hsPtr) ⋆ F) m) :
    recBuffersAlias (hsPtr + 1704#64) (BitVec.setWidth 64 hs.hash_len)
      (hsPtr + 296#64) 608#64 = false ∧
    recBuffersAlias (hsPtr + 1704#64) (BitVec.setWidth 64 hs.hash_len)
      (hsPtr + 1896#64) (BitVec.setWidth 64 hs.hash_len) = false := by
  have hdLe : c.hash.digestLen ≤ 48 := by rcases cipher_digestLen_32_or_48 c with h | h <;> omega
  have hLen := SSL_HANDSHAKE.toBytes_length hs
  constructor
  · have h2 : (region (hsPtr + 1704#64) (BitVec.setWidth 64 hs.hash_len).toNat ⋆
        region (hsPtr + 296#64) (608#64 : BitVec 64).toNat ⋆
        (Eq ((hs.toBytes.take 296).At hsPtr) ⋆
         Eq (((hs.toBytes.drop 904).take 800).At (hsPtr + 904#64)) ⋆
         Eq (((hs.toBytes.drop (1704 + c.hash.digestLen)).take (48 - c.hash.digestLen)).At
           (hsPtr + 1704#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
         Eq ((hs.toBytes.drop 1752).At (hsPtr + 1752#64)) ⋆ F)) m := by
      rw [hHlen, show (608#64 : BitVec 64).toNat = 608 from rfl]
      have hsp1 := bytes_split_n hsPtr hs.toBytes 1704 (by omega) (by omega)
      have hsp2 := bytes_split_n hsPtr (hs.toBytes.take 1704) 296 (by simp [hLen]) (by simp [hLen])
      have hsp3 := bytes_split_n (hsPtr + 296#64) ((hs.toBytes.take 1704).drop 296) 608
        (by simp [hLen]) (by simp [hLen])
      have hsp4 := bytes_split_n (hsPtr + 1704#64) (hs.toBytes.drop 1704) c.hash.digestLen
        (by simp [hLen]; omega) (by simp [hLen])
      have hsp5 := bytes_split_n (hsPtr + 1704#64 + BitVec.ofNat 64 c.hash.digestLen)
        ((hs.toBytes.drop 1704).drop c.hash.digestLen) (48 - c.hash.digestLen)
        (by simp [hLen]; omega) (by simp [hLen]; omega)
      have hL1 : ((hs.toBytes.drop 1704).take c.hash.digestLen).length = c.hash.digestLen := by
        simp [hLen]; omega
      have hL2 : (((hs.toBytes.take 1704).drop 296).take 608).length = 608 := by simp [hLen]
      have hm' : (bytes hsPtr hs.toBytes ⋆ F) m := hm
      rw [hsp1, hsp2, hsp3, hsp4, hsp5] at hm'
      simp only [List.take_take, List.drop_drop, List.drop_take,
        show min 296 1704 = 296 from rfl, show 1704 - 296 - 608 = 800 from rfl,
        show 296 + 608 = 904 from rfl,
        show hsPtr + 296#64 + 608#64 = hsPtr + 904#64 by bv_omega,
        show hsPtr + 1704#64 + BitVec.ofNat 64 c.hash.digestLen +
          BitVec.ofNat 64 (48 - c.hash.digestLen) = hsPtr + 1752#64 by
            rcases cipher_digestLen_32_or_48 c with h | h <;> rw [h] <;> bv_omega,
        show 1704 + c.hash.digestLen + (48 - c.hash.digestLen) = 1752 by omega] at hm'
      framecalc using hm'
    exact recBuffersAlias_false_of_sep h2
  · have h2 : (region (hsPtr + 1704#64) (BitVec.setWidth 64 hs.hash_len).toNat ⋆
        region (hsPtr + 1896#64) (BitVec.setWidth 64 hs.hash_len).toNat ⋆
        (Eq ((hs.toBytes.take 1704).At hsPtr) ⋆
         Eq (((hs.toBytes.drop (1704 + c.hash.digestLen)).take (192 - c.hash.digestLen)).At
           (hsPtr + 1704#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
         Eq ((hs.toBytes.drop (1896 + c.hash.digestLen)).At
           (hsPtr + 1896#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆ F)) m := by
      rw [hHlen]
      have hsp1 := bytes_split_n hsPtr hs.toBytes 1704 (by omega) (by omega)
      have hsp2 := bytes_split_n (hsPtr + 1704#64) (hs.toBytes.drop 1704) c.hash.digestLen
        (by simp [hLen]; omega) (by simp [hLen])
      have hsp3 := bytes_split_n (hsPtr + 1704#64 + BitVec.ofNat 64 c.hash.digestLen)
        ((hs.toBytes.drop 1704).drop c.hash.digestLen) (192 - c.hash.digestLen)
        (by simp [hLen]; omega) (by simp [hLen]; omega)
      have hsp4 := bytes_split_n (hsPtr + 1896#64) (hs.toBytes.drop 1896) c.hash.digestLen
        (by simp [hLen]; omega) (by simp [hLen])
      have hL1 : ((hs.toBytes.drop 1704).take c.hash.digestLen).length = c.hash.digestLen := by
        simp [hLen]; omega
      have hL2 : ((hs.toBytes.drop 1896).take c.hash.digestLen).length = c.hash.digestLen := by
        simp [hLen]; omega
      have hm' : (bytes hsPtr hs.toBytes ⋆ F) m := hm
      rw [hsp1, hsp2, hsp3] at hm'
      simp only [List.drop_drop,
        show hsPtr + 1704#64 + BitVec.ofNat 64 c.hash.digestLen +
          BitVec.ofNat 64 (192 - c.hash.digestLen) = hsPtr + 1896#64 by
            rcases cipher_digestLen_32_or_48 c with h | h <;> rw [h] <;> bv_omega,
        show 1704 + c.hash.digestLen + (192 - c.hash.digestLen) = 1896 by omega] at hm'
      rw [hsp4] at hm'
      simp only [List.drop_drop] at hm'
      framecalc using hm'
    exact recBuffersAlias_false_of_sep h2

private theorem fmac_post_disj_res {ro : RoState} {hsPtr pExp : BitVec 64}
    {hs hsMac : SSL_HANDSHAKE} {v0 v1 : BitVec 64} {m1 m2 m_base : Mem 64}
    (hD1 : m1.inter ro.mem = ∅)
    (hm1 : ((Eq (hs.At hsPtr) ⋆ cell64 pExp v0) ⋆ Eq m_base) m1)
    (hm2 : ((Eq (hsMac.At hsPtr) ⋆ cell64 pExp v1) ⋆ Eq m_base) m2) :
    m2.inter ro.mem = ∅ ∧ (tlsBothNullReserved ro m1 → tlsBothNullReserved ro m2) := by
  obtain ⟨m12, _, hu, _, h12, rfl⟩ := sep_iff.mp hm1
  obtain ⟨_, _, hu12, _, rfl, rfl⟩ := sep_iff.mp h12
  obtain ⟨m12', _, hu', _, h12', rfl⟩ := sep_iff.mp hm2
  obtain ⟨_, _, hu12', _, rfl, rfl⟩ := sep_iff.mp h12'
  have h1D : m2.inter ro.mem = ∅ := by
    rw [← hu, ← hu12] at hD1; rw [← hu', ← hu12']
    exact inter_union_empty
      (inter_union_empty
        (at_inter_empty_of_len_eq (by simp [SSL_HANDSHAKE.toBytes_length])
          (inter_of_union_left (inter_of_union_left hD1)))
        (at_inter_empty_of_len_eq (by simp [Int.toBytes_length])
          (inter_of_union_right (inter_of_union_left hD1))))
      (inter_of_union_right hD1)
  refine ⟨h1D, fun hr => tlsBothNullReserved_of_dom_eq hr fun k hk => ?_⟩
  rw [← hu, ← hu12] at hk; rw [← hu', ← hu12']
  rcases Std.ExtHashMap.mem_union_iff.mp hk with h1 | h2
  · rcases Std.ExtHashMap.mem_union_iff.mp h1 with h1a | h1b
    · exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (Std.ExtHashMap.mem_union_iff.mpr
        (Or.inl ((at_mem_same_len (by simp [SSL_HANDSHAKE.toBytes_length]) k).mp h1a))))
    · exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (Std.ExtHashMap.mem_union_iff.mpr
        (Or.inr ((at_mem_same_len (by simp [Int.toBytes_length]) k).mp h1b))))
  · exact Std.ExtHashMap.mem_union_iff.mpr (Or.inr h2)

private theorem set_read_state_spec_wrap {ro : RoState} {hsPtr : BitVec 64} {c : Tls13Cipher}
    {hs2 : SSL_HANDSHAKE} {m5 m_eb : Mem 64} {Q : Post [i32]} {X : XPost}
    (hHsV : HsPtrValid hsPtr) (hAeadC : EvpAeadCipherRo ro c)
    (hCid : cipherIdToCipher? hs2.cipher_id = some c)
    (hHlen : hs2.hash_len = BitVec.ofNat 8 c.hash.digestLen)
    (hKlen : hs2.key_len = BitVec.ofNat 8 c.keyLen)
    (hD5 : m5.inter ro.mem = ∅) (hm5 : (Eq (hs2.At hsPtr) ⋆ Eq m_eb) m5)
    (hQ : let capSec := (c0ArrToByteList hs2.client_traffic_secret_0).take c.hash.digestLen
      let appRdKeys := deriveTrafficKeys c capSec
      ∀ (actx' : SSL_AEAD_CTX) (m6 : Mem 64),
        SslAeadCtxInv ro actx' c appRdKeys 0 →
        (Eq (((hs2.set_read_aead actx').set_read_traffic_secret
          (c0ArrSetPrefix hs2.read_traffic_secret capSec)).At hsPtr) ⋆ Eq m_eb) m6 →
        Q (1#32, ()) m6) :
    bsslTls13SetReadStateSpec ro
      (hsPtr, hsPtr + 1704#64, BitVec.setWidth 64 hs2.hash_len, ()) m5 Q X := by
  dsimp only [bsslTls13SetReadStateSpec, bsslTls13SetTrafficKeySpec]
  have hC0NN : hsPtr + 1704#64 ≠ 0#64 := ptr_add_ne_zero hHsV.1 hHsV.2 (by decide)
  rw [ite_eq_right (by rintro (h | h); exact hHsV.1 h; exact hC0NN h)]
  refine ⟨hs2, Eq m_eb, hHsV, hm5, ?_⟩
  have hHlenEq : (BitVec.setWidth 64 hs2.hash_len).toNat = c.hash.digestLen := by
    rw [hHlen, bv_zext_toNat (by decide)]
    rcases cipher_digestLen_32_or_48 c with h | h <;> simp [h]
  have hHlenIf := cipherIdToCipher?_hlen_eq hCid
  rw [ite_eq_right (by omega : ¬ (BitVec.setWidth 64 hs2.hash_len).toNat ≠
    if hs2.cipher_id = 0x1302#16 then 48 else 32)]
  have hKlenOk : ¬ (hs2.key_len ≠ 16#8 ∧ hs2.key_len ≠ 32#8) := by
    rw [hKlen]; rcases cipher_keyLen_16_or_32 c with h | h <;> simp [h]
  rw [ite_eq_right hKlenOk, hCid]; dsimp only
  have hCapL : ((c0ArrToByteList hs2.client_traffic_secret_0).take c.hash.digestLen).length =
      c.hash.digestLen := by
    rw [List.length_take, c0ArrToByteList_length]
    rcases cipher_digestLen_32_or_48 c with h | h <;> omega
  have hCapBr : BytesReadable ro m5 (hsPtr + 1704#64)
      ((c0ArrToByteList hs2.client_traffic_secret_0).take c.hash.digestLen) := by
    have hf := hs_focus_field_ff (by decide : 1704 + 48 ≤ 2752)
      (SSL_HANDSHAKE.slice_client_traffic_secret_0 hs2) hm5
    have h48 : (c0ArrToByteList hs2.client_traffic_secret_0).length = 48 := c0ArrToByteList_length _
    have hSl := bytesReadable_slice (ro := ro) (off := 0) (n := c.hash.digestLen)
      (bs := c0ArrToByteList hs2.client_traffic_secret_0)
      (by rw [h48]; rcases cipher_digestLen_32_or_48 c with h | h <;> omega)
      (by rw [h48]; decide) (Or.inl ⟨_, hf⟩)
    simpa using hSl
  obtain ⟨hNoAl1, hNoAl2⟩ := hs_noAlias_c0_aead (c := c) hHlenEq hm5
  refine ⟨hD5, hAeadC, (c0ArrToByteList hs2.client_traffic_secret_0).take c.hash.digestLen,
    hCapL, hCapBr, by simpa using hNoAl1, Or.inr (by simpa using hNoAl2), ?_⟩
  have hKeyEq : hs2.key_len.toNat = c.keyLen := by
    rw [hKlen]; rcases cipher_keyLen_16_or_32 c with h | h <;> simp [h]
  rw [ite_eq_right (by omega : ¬ hs2.key_len.toNat ≠ c.keyLen)]
  intro actx' m6 hInv6 _ _ hm6
  exact hQ actx' m6 hInv6 hm6

private theorem fin_trWf_after {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {tr' : SSL_TRANSCRIPT} {bt bt' : BufferedTranscript} {cid? : Option Tls13Cipher}
    {trBuf : List UInt8}
    (hTrWf : SrvTrWf ro hsPtr hs bt cid? trBuf)
    (hTr' : TranscriptStructMem ro (hsPtr + 48#64) bt' cid? hs.transcript.buffer
      (tr'.At (hsPtr + 48#64)))
    (htr'Buf : tr'.buffer = hs.transcript.buffer)
    (htr'Len : tr'.buffer_len = BitVec.ofNat 64 bt'.buffer.length)
    (htr'CapEq : tr'.buffer_cap = hs.transcript.buffer_cap)
    (hbtBuf : bt'.buffer = bt.buffer) (hbtCap : bt'.bufferCap = bt.bufferCap)
    {hsFinal : SSL_HANDSHAKE} (hTrEq : hsFinal.transcript = tr') :
    SrvTrWf ro hsPtr hsFinal bt' cid? trBuf := by
  rw [SrvTrWf, hTrEq]
  refine ⟨by rw [htr'Buf]; exact hTr', ?_, ?_, ?_⟩
  · by_cases hb0 : hs.transcript.buffer = 0#64
    · left; rw [htr'Buf, hb0]
    · right
      rcases hTrWf.2.1 with h0 | ⟨hcap, _, hmax⟩
      · exact absurd h0 hb0
      · have htk := hTrWf.2.2.2 hb0
        have hbl : bt.buffer.length ≤ trBuf.length := by
          have hlt := congrArg List.length htk; rw [List.length_take] at hlt; omega
        refine ⟨htr'CapEq.trans hcap, ?_, hmax⟩
        rw [htr'Len, hbtBuf, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64)]
        exact hbl
  · intro hb0; rw [hbtCap]; exact hTrWf.2.2.1 (htr'Buf.symm.trans hb0)
  · intro hb; rw [hbtBuf]; exact hTrWf.2.2.2 (fun h0 => hb (htr'Buf.trans h0))

private theorem hs_tail_secrets {hs : SSL_HANDSHAKE} {tr' : SSL_TRANSCRIPT}
    {c : Tls13Cipher} {actx' : SSL_AEAD_CTX} {resSec capSec : List UInt8}
    (hResL : resSec.length = c.hash.digestLen) (hCapL : capSec.length = c.hash.digestLen) :
    let hs0 := hs.set_expected_verify_data (c0ArrZero 48)
    let hs1 := hs0.set_transcript tr'
    let hs2 := hs1.set_resumption_master_secret
      (c0ArrSetPrefix hs1.resumption_master_secret resSec)
    let hs3 := (hs2.set_read_aead actx').set_read_traffic_secret
      (c0ArrSetPrefix hs2.read_traffic_secret capSec)
    let hsF := ((((((((hs3.set_secret (c0ArrZero 48)).set_client_handshake_secret
      (c0ArrZero 48)).set_server_handshake_secret (c0ArrZero 48)).set_ecdhe_private
      (c0ArrZero 32)).set_ecdhe_shared (c0ArrZero 32)).set_finished_verified
      1#8).set_in_handshake 0#8).set_state 14#32).set_wait 1#32
    (c0ArrToByteList hsF.read_traffic_secret).take c.hash.digestLen = capSec ∧
    (c0ArrToByteList hsF.resumption_master_secret).take c.hash.digestLen = resSec := by
  have hdLe : c.hash.digestLen ≤ 48 := by
    rcases cipher_digestLen_32_or_48 c with h | h <;> omega
  constructor
  · change (c0ArrToByteList (c0ArrSetPrefix hs.read_traffic_secret capSec)).take
      c.hash.digestLen = capSec
    rw [← hCapL]; exact c0ArrToByteList_setPrefix_take _ _ (by omega)
  · change (c0ArrToByteList (c0ArrSetPrefix hs.resumption_master_secret resSec)).take
      c.hash.digestLen = resSec
    rw [← hResL]; exact c0ArrToByteList_setPrefix_take _ _ (by omega)

private theorem trBufWf_after_fail_emit {hs : SSL_HANDSHAKE} {alert : BitVec 32}
    {outPtr outLenPtr : BitVec 64} {trBuf : List UInt8}
    (hTrWf : TrBufWf hs.transcript trBuf) :
    let trBuf' :=
      if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        List.replicate hs.transcript.buffer_len.toNat 0 ++
          trBuf.drop hs.transcript.buffer_len.toNat
      else trBuf
    TrBufWf (hsAfterSrvFailEmit hs alert outPtr outLenPtr).transcript trBuf' := by
  intro trBuf'
  have htrBuf : (hsAfterSrvFailEmit hs alert outPtr outLenPtr).transcript.buffer =
      hs.transcript.buffer := by unfold hsAfterSrvFailEmit; split <;> rfl
  have htrCap : (hsAfterSrvFailEmit hs alert outPtr outLenPtr).transcript.buffer_cap =
      hs.transcript.buffer_cap := by unfold hsAfterSrvFailEmit; split <;> rfl
  have htrLen : (hsAfterSrvFailEmit hs alert outPtr outLenPtr).transcript.buffer_len = 0#64 := by
    unfold hsAfterSrvFailEmit; split <;> rfl
  have htrL : hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length := by
    intro hb; dsimp only [trBuf']; split
    · rcases hTrWf with h0 | ⟨_, hle, _⟩
      · exact absurd h0 hb
      · rw [List.length_append, List.length_replicate, List.length_drop]; omega
    · rfl
  unfold TrBufWf; rw [htrBuf, htrCap, htrLen]
  by_cases hb0 : hs.transcript.buffer = 0#64
  · left; exact hb0
  · right
    rcases hTrWf with h0 | ⟨hcap, _, hmax⟩
    · exact absurd h0 hb0
    · refine ⟨hcap.trans (by rw [htrL hb0]), Nat.zero_le _, by rw [htrL hb0]; exact hmax⟩

private theorem dom_eq_trWipe (hs : SSL_HANDSHAKE) :
    ∀ mp mq k, HsTrWipePre hs mp → HsTrWipePost hs mq → (k ∈ mp ↔ k ∈ mq) := by
  intro mp mq k hp hq
  unfold HsTrWipePre at hp; unfold HsTrWipePost at hq
  split at hp
  · rename_i hb; rw [ite_eq_left hb] at hq
    obtain ⟨bs0, hl0, rfl⟩ := hp; subst hq
    exact at_mem_same_len (hl0.trans List.length_replicate.symm) k
  · rename_i hb; rw [ite_eq_right hb] at hq
    rw [emp_iff.mp hp, emp_iff.mp hq]

private theorem fin_fail_emit_wrap {ro : RoState} {hsPtr outPtr outLenPtr : BitVec 64}
    {alert : BitVec 32} {hs : SSL_HANDSHAKE} {trBuf : List UInt8}
    {outCap : Nat} {oldOutLen : BitVec 64}
    {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hHsV : HsPtrValid hsPtr) (hVtab : HsAeadVtablesRo ro m hs)
    (hTrWf : TrBufWf hs.transcript trBuf) (hAead : SrvAeadState ro hs.write_aead wrAead?)
    (hLenNN : outLenPtr ≠ 0#64) (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hNullRes : outPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 →
      tlsBothNullReserved ro m ∧
      (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64))
    (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr oldOutLen ⋆ F) m)
    (hQ : ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ →
      TrBufWf (hsAfterSrvFailEmit hs alert outPtr outLenPtr).transcript trBuf' →
      (Eq ((hsAfterSrvFailEmit hs alert outPtr outLenPtr).At hsPtr) ⋆
        TrBufMem hs.transcript trBuf' ⋆
        SrvFailEmitOutMem hs alert false wrAead? outPtr outLenPtr outCap oldOutLen ⋆ F) m' →
      Q (-alert, ()) m') :
    bsslTls13FailEmitSpec ro (hsPtr, alert, outPtr, outLenPtr, 0#8, ()) m Q X := by
  let trRest : Mem 64 → Prop :=
    if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
      Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
        (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
    else TrBufMem hs.transcript trBuf
  let trBuf' :=
    if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
      List.replicate hs.transcript.buffer_len.toNat 0 ++
        trBuf.drop hs.transcript.buffer_len.toNat
    else trBuf
  have hTrWf' : TrBufWf (hsAfterSrvFailEmit hs alert outPtr outLenPtr).transcript trBuf' :=
    trBufWf_after_fail_emit hTrWf
  have hDomHs : ∀ (hs1 : SSL_HANDSHAKE) mp mq k, Eq (hs.At hsPtr) mp → Eq (hs1.At hsPtr) mq →
      (k ∈ mp ↔ k ∈ mq) := fun hs1 =>
    dom_eq_bytes_bytes (by simp [SSL_HANDSHAKE.toBytes_length])
  have hDomCell : ∀ (v : BitVec 64) mp mq k, region outLenPtr 8 mp → cell64 outLenPtr v mq →
      (k ∈ mp ↔ k ∈ mq) := fun v => dom_eq_reg_bytes (Int.toBytes_length 8 _)
  dsimp only [bsslTls13FailEmitSpec]
  by_cases hOut0 : outPtr = 0#64
  · rw [ite_eq_left (Or.inl hOut0)]
    dsimp only [bsslTls13FailClosedSpec]; rw [ite_eq_right hHsV.1]
    have hmTr : (HsTrWipePre hs ⋆ Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆
        trRest ⋆ F) m := by
      rw [ite_eq_left hOut0] at hm
      have h1 := trBuf_wipe_pre_ff hs trBuf hTrWf
        (F := Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ F) (by fperm hm)
      dsimp only [trRest]; fperm h1
    obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
      (by fperm hmTr : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs) ⋆
        (cell64 outLenPtr oldOutLen ⋆ trRest ⋆ F)) m)
    refine ⟨hs, Eq m_rem, hVtab.1, hVtab.2, ?_⟩
    have hhsEq : hsAfterSrvFailEmit hs alert outPtr outLenPtr = hsFailClosed hs alert := by
      simp [hsAfterSrvFailEmit, hOut0]
    by_cases hb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
    · rw [ite_eq_left hb]
      refine ⟨by unfold HsTrWipePre at hmR; rw [ite_eq_left hb] at hmR; fperm hmR,
        fun m' hm' => ?_⟩
      have hm'W : ((Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs) ⋆ Eq m_rem) m' := by
        unfold HsTrWipePost; rw [ite_eq_left hb]; fperm hm'
      have hD' := (sep_dom_eq_ro hDisj hmR hm'W
        (dom_eq_sep (hDomHs _) (dom_eq_trWipe hs))).1
      have hm'2 := sep_eq_rem_elim_ff hFrem hm'W
      refine hQ trBuf' m' hD' hTrWf' ?_
      rw [hhsEq, SrvFailEmitOutMem, ite_eq_left (Or.inl hOut0), ite_eq_left hOut0,
        ite_eq_right hLenNN]
      have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
        (F := Eq ((hsFailClosed hs alert).At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ F)
        (by dsimp only [trRest] at hm'2; fperm hm'2)
      dsimp only [trBuf']; fperm h1
    · rw [ite_eq_right hb]
      refine ⟨by unfold HsTrWipePre at hmR; rw [ite_eq_right hb] at hmR; fperm hmR,
        fun m' hm' => ?_⟩
      have hm'W : ((Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs) ⋆ Eq m_rem) m' := by
        unfold HsTrWipePost; rw [ite_eq_right hb]; fperm hm'
      have hD' := (sep_dom_eq_ro hDisj hmR hm'W
        (dom_eq_sep (hDomHs _) (dom_eq_trWipe hs))).1
      have hm'2 := sep_eq_rem_elim_ff hFrem hm'W
      refine hQ trBuf' m' hD' hTrWf' ?_
      rw [hhsEq, SrvFailEmitOutMem, ite_eq_left (Or.inl hOut0), ite_eq_left hOut0,
        ite_eq_right hLenNN]
      have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
        (F := Eq ((hsFailClosed hs alert).At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ F)
        (by dsimp only [trRest] at hm'2; fperm hm'2)
      dsimp only [trBuf']; fperm h1
  · have hno : ¬ (outPtr = 0#64 ∨ outLenPtr = 0#64) := by rintro (h | h) <;> contradiction
    rw [ite_eq_right hno]; rw [ite_eq_right hOut0] at hm
    obtain ⟨hCap30, hCapMax⟩ := hOutCap hOut0
    have hmTr : (HsTrWipePre hs ⋆ Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr oldOutLen ⋆ trRest ⋆ F) m := by
      have h1 := trBuf_wipe_pre_ff hs trBuf hTrWf
        (F := Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr oldOutLen ⋆ F)
        (by fperm hm)
      dsimp only [trRest]; fperm h1
    by_cases ha0 : hs.write_aead.ctx.aead = 0#64
    · obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
        (by framecalc using hmTr :
          ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outLenPtr 8) ⋆
            (region outPtr outCap ⋆ trRest ⋆ F)) m)
      refine ⟨hs, Eq m_rem, hHsV, hVtab, ?_⟩
      rw [ite_eq_left ha0, ite_eq_left rfl]
      refine ⟨by fperm hmR, fun m' hm' => ?_⟩
      have hD' := (sep_dom_eq_ro hDisj hmR (by fperm hm' :
          ((Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆ cell64 outLenPtr 0#64) ⋆
            Eq m_rem) m')
        (dom_eq_sep (dom_eq_sep (hDomHs _) (dom_eq_trWipe hs)) (hDomCell _))).1
      have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
      have hhsEq : hsAfterSrvFailEmit hs alert outPtr outLenPtr = hsFailClosed hs alert := by
        simp [hsAfterSrvFailEmit, ha0]
      have hBsEq : srvFailEmitBytes hs alert false wrAead? = [] := by
        simp [srvFailEmitBytes, ha0]
      refine hQ trBuf' m' hD' hTrWf' ?_
      rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hno, ite_eq_right (by simp [ha0]), hBsEq]
      simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
      have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
        (F := Eq ((hsFailClosed hs alert).At hsPtr) ⋆ region outPtr outCap ⋆
          cell64 outLenPtr 0#64 ⋆ F) (by dsimp only [trRest] at hm'2; framecalc using hm'2)
      dsimp only [trBuf']; framecalc using h1
    · let sendCcs := hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
      have hhsEq : hsAfterSrvFailEmit hs alert outPtr outLenPtr =
          hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) alert := by
        unfold hsAfterSrvFailEmit
        by_cases hsc : sendCcs
        · simp [hOut0, hLenNN, ha0, hsc, sendCcs]
        · have hnot : ¬ (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
              hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧
              hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8) := fun ⟨_, _, _, a, b, c⟩ => hsc ⟨a, b, c⟩
          simp [hnot, hsc]
      by_cases hseq : hs.write_aead.seq = 0xffffffffffffffff#64
      · by_cases hsc : sendCcs
        · have hsp6 : region outPtr outCap =
              (region outPtr 6 ⋆ region (outPtr + 6#64) (outCap - 6)) := by
            conv => lhs; rw [show outCap = 6 + (outCap - 6) by omega]
            exact region_split (n1 := 6) (n2 := outCap - 6) (by omega)
          rw [hsp6] at hmTr
          obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr :
              ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr 6 ⋆ region outLenPtr 8) ⋆
                (region (outPtr + 6#64) (outCap - 6) ⋆ trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVtab, ?_⟩
          rw [ite_eq_right ha0, ite_eq_left hseq]
          dsimp only [sendCcs] at hsc; rw [ite_eq_left hsc]
          refine ⟨by fperm hmR, fun m' hm' => ?_⟩
          have hD' := (sep_dom_eq_ro hDisj hmR
            (by rw [ite_eq_left hsc, ite_eq_left hsc] at hm'; fperm hm' :
              ((Eq ((hsFailClosed (hs.set_ccs_sent 1#8) alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
                Eq (compatCcsRecord.At outPtr) ⋆ cell64 outLenPtr 0#64) ⋆ Eq m_rem) m')
            (dom_eq_sep (dom_eq_sep (dom_eq_sep (hDomHs _) (dom_eq_trWipe hs))
              (dom_eq_reg_bytes rfl)) (hDomCell _))).1
          have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
          dsimp only [sendCcs] at hhsEq; rw [ite_eq_left hsc] at hhsEq
          refine hQ trBuf' m' hD' hTrWf' ?_
          rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hno, ite_eq_left ⟨ha0, hseq⟩, hsp6]
          have hccsL : compatCcsRecord.length = 6 := rfl
          have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
            (F := Eq ((hsFailClosed (hs.set_ccs_sent 1#8) alert).At hsPtr) ⋆
              region outPtr 6 ⋆ region (outPtr + 6#64) (outCap - 6) ⋆ cell64 outLenPtr 0#64 ⋆ F)
            (by rw [ite_eq_left hsc, ite_eq_left hsc] at hm'2; dsimp only [trRest] at hm'2
                framecalc using hm'2)
          dsimp only [trBuf']; framecalc using h1
        · obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr :
              ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outLenPtr 8) ⋆
                (region outPtr outCap ⋆ trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVtab, ?_⟩
          rw [ite_eq_right ha0, ite_eq_left hseq]
          dsimp only [sendCcs] at hsc; rw [ite_eq_right hsc]
          refine ⟨by fperm hmR, fun m' hm' => ?_⟩
          have hD' := (sep_dom_eq_ro hDisj hmR
            (by rw [ite_eq_right hsc, ite_eq_right hsc] at hm'; fperm hm' :
              ((Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
                cell64 outLenPtr 0#64) ⋆ Eq m_rem) m')
            (dom_eq_sep (dom_eq_sep (hDomHs _) (dom_eq_trWipe hs)) (hDomCell _))).1
          have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
          dsimp only [sendCcs] at hhsEq; rw [ite_eq_right hsc] at hhsEq
          refine hQ trBuf' m' hD' hTrWf' ?_
          rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hno, ite_eq_left ⟨ha0, hseq⟩]
          have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
            (F := Eq ((hsFailClosed hs alert).At hsPtr) ⋆ region outPtr outCap ⋆
              cell64 outLenPtr 0#64 ⋆ F)
            (by rw [ite_eq_right hsc, ite_eq_right hsc] at hm'2; dsimp only [trRest] at hm'2
                framecalc using hm'2)
          dsimp only [trBuf']; framecalc using h1
      · cases hwr : wrAead? with
        | none => rw [hwr] at hAead; exact absurd hAead ha0
        | some ck =>
          rcases ck with ⟨c, keys⟩
          rw [hwr] at hAead
          obtain ⟨hInv, _⟩ := hAead
          obtain ⟨hNullR, hOut6⟩ := hNullRes ⟨hOut0, ha0⟩
          let ccsOff : Nat := if sendCcs then 6 else 0
          have hOffLe : ccsOff + 24 ≤ outCap := by dsimp only [ccsOff]; split <;> omega
          have hsp : region outPtr outCap =
              (region outPtr (ccsOff + 24) ⋆
                region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24))) := by
            conv => lhs; rw [show outCap = (ccsOff + 24) + (outCap - (ccsOff + 24)) by omega]
            exact region_split (n1 := ccsOff + 24) (n2 := outCap - (ccsOff + 24)) (by omega)
          rw [hsp] at hmTr
          obtain ⟨sealedAl, hSeal, hSealLen⟩ := seal_alert_ok_len_ff c keys
            (UInt64.ofBitVec hs.write_aead.seq) (UInt8.ofNat (alert.toNat % 256))
            (by simpa using hseq)
          obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr :
              ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr (ccsOff + 24) ⋆
                region outLenPtr 8) ⋆
                (region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24)) ⋆
                  trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVtab, ?_⟩
          rw [ite_eq_right ha0, ite_eq_right hseq]
          refine ⟨c, keys, hNullR, hOut6, hInv, by fperm hmR, ?_⟩
          rw [alert_byte_eq_ff, hSeal]
          intro m' hm'
          have hBsLen : ((if sendCcs then compatCcsRecord else []) ++ sealedAl).length =
              ccsOff + 24 := by
            rw [List.length_append, hSealLen]; dsimp only [ccsOff]; split <;> rfl
          have hD' := (sep_dom_eq_ro hDisj hmR (by fperm hm' :
              ((Eq ((hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) alert).At hsPtr) ⋆
                HsTrWipePost hs ⋆
                Eq (((if sendCcs then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 (ccsOff + 24))) ⋆ Eq m_rem) m')
            (dom_eq_sep (dom_eq_sep (dom_eq_sep (hDomHs _) (dom_eq_trWipe hs))
              (dom_eq_reg_bytes hBsLen)) (hDomCell _))).1
          have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
          have hBsEq : srvFailEmitBytes hs alert false (some (c, keys)) =
              (if sendCcs then compatCcsRecord else []) ++ sealedAl := by
            unfold srvFailEmitBytes; rw [ite_eq_left ha0]; dsimp only
            have hSeal' : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                [2, UInt8.ofNat (alert.toNat % 256)] ssl3RtAlert 0 = .ok sealedAl := hSeal
            rw [hSeal']; rfl
          refine hQ trBuf' m' hD' hTrWf' ?_
          have hnotSat : ¬ (hs.write_aead.ctx.aead ≠ 0#64 ∧
              hs.write_aead.seq = 0xffffffffffffffff#64) := fun h => hseq h.2
          rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hno, ite_eq_right hnotSat, hwr, hBsEq]
          dsimp only; rw [hBsLen]
          have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
            (F := Eq ((hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) alert).At hsPtr) ⋆
              Eq (((if sendCcs then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
              region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24)) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 (ccsOff + 24)) ⋆ F)
            (by dsimp only [trRest] at hm'2; framecalc using hm'2)
          dsimp only [trBuf']; framecalc using h1

public theorem srv_fin_verify_and_switch_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFMac : Γ.Has "bssl_tls13_finished_mac" (srvFinishedMacEvdSpec ro))
    (hMemeq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hDerRes : Γ.Has "bssl_tls13_derive_resumption_secret" (bsslTls13DeriveResumptionSecretSpec ro))
    (hSetRead : ∀ fp, ro.codeAddr "bssl_tls13_set_read_state" = some fp →
      ∀ xs m Q X, bsslTls13SetReadStateSpec ro xs m Q X →
        Ψ fp [i64, i64, i64] [i32] xs m Q X) :
    ∀ xs m Q X, srvFinVerifyAndSwitchSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_fin_verify_and_switch_body xs m Q X := by
  rintro ⟨hsPtr, msgPtr, ptLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, msgBs, trBuf, outCap, ol0, wrAead?, R,
     hHsV, hVtab, hDead, hMethRo, hMsgL, hTrWf, hWrAead, hLenNN, hOutCap, hNullRes,
     hm, hMsgCap, hMsgBr, hDisj, hSpec⟩
  dsimp only [Func.wpRoInd, srv_fin_verify_and_switch_body]
  let outMem : Mem 64 → Prop :=
    if outPtr = 0#64 then emp
    else if msgPtr = outPtr then
      Eq (msgBs.At outPtr) ⋆ region (outPtr + ptLen) (outCap - ptLen.toNat)
    else region outPtr outCap
  have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := bv64_signExtend_zero
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pExp _ _ _ _ _ _ done hd _ _ _ m1 hSt0 hm1D
      have hRes1 : tlsBothNullReserved ro m → tlsBothNullReserved ro m1 := fun hr => by
        obtain ⟨_, _, hu', _, rfl, _⟩ := sep_iff.mp hSt0
        exact tlsBothNullReserved_of_dom_eq hr
          (fun k hk => hu' ▸ Std.ExtHashMap.mem_union_iff.mpr (Or.inl hk))
      have hm1Sep : (Eq (hs.At hsPtr) ⋆ cell64 pExp 0#64 ⋆ TrBufMem hs.transcript trBuf ⋆
          outMem ⋆ cell64 outLenPtr ol0 ⋆ R) m1 := by
        have := sep_of_eq_m hm hSt0
        dsimp only [outMem]; framecalc using this
      obtain ⟨m_base, hm1_b, hbase⟩ := sep_eq_rem_intro_ff
        (by fperm hm1Sep : ((Eq (hs.At hsPtr) ⋆ cell64 pExp 0#64) ⋆
          (TrBufMem hs.transcript trBuf ⋆ outMem ⋆ cell64 outLenPtr ol0 ⋆ R)) m1)
      have hm1_hs : (Eq (hs.At hsPtr) ⋆ (cell64 pExp 0#64 ⋆ Eq m_base)) m1 := by fperm hm1_b
      let hs0 := hs.set_expected_verify_data (c0ArrZero 48)
      cases hcid : cipherIdToCipher? hs.cipher_id with
      | none =>
        rw [hcid] at hSpec; dsimp only at hSpec
        refine wpCall hFMac ?_
        dsimp only [srvFinishedMacEvdSpec, vals, Arg.val]
        refine ⟨by rw [hSext0, BitVec.add_zero]; rfl, hs, bt, cid?,
          cell64 pExp 0#64 ⋆ Eq m_base, hHsV, hm1D, hm1_hs, hTrWf.1, ?_⟩
        rw [hcid]; dsimp only
        refine FC.Head.wpRoInd_unroll_group fun J hJ => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            obtain ⟨m_eb, hm1_eb, heb⟩ := sep_eq_rem_intro_ff
              (by fperm hm1Sep : (Eq (hs.At hsPtr) ⋆
                (cell64 pExp 0#64 ⋆ TrBufMem hs.transcript trBuf ⋆ outMem ⋆
                  cell64 outLenPtr ol0 ⋆ R)) m1)
            refine hs_memzero_arr_wp hMemzero (by decide)
              (SSL_HANDSHAKE.slice_expected_verify_data _)
              (SSL_HANDSHAKE.set_expected_verify_data_toBytes _ _) hm1_eb
              (by rw [hSext0, BitVec.add_zero]; rfl) fun m2 hm2 => ?_
            obtain ⟨hD2, hdom2⟩ := sep_replace_hs_ro_disj hm1D hm1_eb hm2
            have hm2' := sep_eq_rem_elim_ff heb hm2
            have hm2Reg := outMem_to_region hMsgL hMsgCap (fun h => (hOutCap h).2)
              (F := Eq (hs0.At hsPtr) ⋆ cell64 pExp 0#64 ⋆ TrBufMem hs.transcript trBuf ⋆
                cell64 outLenPtr ol0 ⋆ R) (by dsimp only [outMem] at hm2'; fperm hm2')
            have hVt2 : HsAeadVtablesRo ro m2 hs0 :=
              ⟨fun h => ⟨hD2, (hVtab.1 h).2⟩, fun h => ⟨hD2, (hVtab.2 h).2⟩⟩
            have hNR2 : outPtr ≠ 0#64 ∧ hs0.write_aead.ctx.aead ≠ 0#64 →
                tlsBothNullReserved ro m2 ∧
                (hs0.is_server = 0#8 ∧ hs0.ccs_sent = 0#8 ∧ hs0.in_handshake ≠ 0#8 →
                  outPtr + 6#64 ≠ 0#64) := fun h =>
              let ⟨hr, ho⟩ := hNullRes h
              ⟨tlsBothNullReserved_of_dom_eq (hRes1 hr) hdom2, ho⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wpCall hFailEmit ?_
                dsimp only [vals, Arg.val]
                exact fin_fail_emit_wrap hHsV hVt2 hTrWf.2.1 hWrAead hLenNN
                  hOutCap hNR2 hD2 (F := region pExp 8 ⋆ R)
                  (by framecalc using hm2Reg)
                  (fun trBuf' m' hD' hWf' hm' => by
                    dsimp only [wpRoInd, vals, Arg.val]
                    exact hd _ _ (stackalloc_exit_disj
                      (H := Eq ((hsAfterSrvFailEmit hs0 51#32 outPtr outLenPtr).At hsPtr) ⋆
                        TrBufMem hs.transcript trBuf' ⋆
                        SrvFailEmitOutMem hs0 51#32 false wrAead? outPtr outLenPtr outCap ol0 ⋆ R)
                      hD' (by fperm hm') (fun m'' hD'' hm'' => hSpec trBuf' m'' hD'' hWf' hm'')))
      | some c =>
        rw [hcid] at hSpec
        rcases hSpec with ⟨th, hAeadC, hHlen, hKlen, hPtL, hBtErr, hBtMd, hGetH, hBtBound, hSpec⟩
        refine wpCall hFMac ?_
        dsimp only [srvFinishedMacEvdSpec, vals, Arg.val]
        refine ⟨by rw [hSext0, BitVec.add_zero]; rfl, hs, bt, cid?,
          cell64 pExp 0#64 ⋆ Eq m_base, hHsV, hm1D, hm1_hs, hTrWf.1, ?_⟩
        rw [hcid]; dsimp only
        refine ⟨hHlen, ?_⟩
        rw [hGetH]; dsimp only
        have hExpPtr : pExp + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = pExp := by
          rw [hSext0, BitVec.zero_mul, BitVec.add_zero]
        refine ⟨hBtMd, Eq m_base, by rw [hExpPtr]; framecalc using hm1_hs, fun m2 hm2 => ?_⟩
        rw [hExpPtr] at hm2
        let mac := Spec.ksFinishedMac (hsToKsState c hs) (0#32 ≠ 0#32) th
        let hsMac := hs.set_expected_verify_data (c0ArrSetPrefix hs.expected_verify_data mac)
        obtain ⟨hD2, hRes12⟩ := fmac_post_disj_res hm1D hm1_b (by fperm hm2)
        have hHlen64 : BitVec.setWidth 64 hs.hash_len = BitVec.ofNat 64 c.hash.digestLen := by
          rw [hHlen]; apply BitVec.eq_of_toNat_eq
          rw [bv_zext_toNat (by decide)]
          rcases cipher_digestLen_32_or_48 c with h | h <;> simp [h]
        have hm2Full : (Eq (hsMac.At hsPtr) ⋆ cell64 pExp (BitVec.ofNat 64 c.hash.digestLen) ⋆
            TrBufMem hs.transcript trBuf ⋆ outMem ⋆ cell64 outLenPtr ol0 ⋆ R) m2 := by
          have := sep_eq_rem_elim_ff hbase (by fperm hm2 :
            ((Eq (hsMac.At hsPtr) ⋆ cell64 pExp (BitVec.ofNat 64 c.hash.digestLen)) ⋆
              Eq m_base) m2)
          fperm this
        have hMacL : mac.length = c.hash.digestLen :=
          c.hash.hmac_length _ _
        obtain ⟨m_eb, hm2_eb, heb⟩ := sep_eq_rem_intro_ff
          (by fperm hm2Full : (Eq (hsMac.At hsPtr) ⋆
            (cell64 pExp (BitVec.ofNat 64 c.hash.digestLen) ⋆ TrBufMem hs.transcript trBuf ⋆
              outMem ⋆ cell64 outLenPtr ol0 ⋆ R)) m2)
        have hEvdBr : BytesReadable ro m2 (hsPtr + 1992#64) mac := by
          have hf := hs_focus_field_ff (by decide : 1992 + 48 ≤ 2752)
            (SSL_HANDSHAKE.slice_expected_verify_data hsMac) hm2_eb
          have h48 : (c0ArrToByteList hsMac.expected_verify_data).length = 48 :=
            c0ArrToByteList_length _
          have hSl := bytesReadable_slice (ro := ro) (off := 0) (n := c.hash.digestLen)
            (bs := c0ArrToByteList hsMac.expected_verify_data)
            (by rw [h48]; rcases cipher_digestLen_32_or_48 c with h | h <;> omega)
            (by rw [h48]; decide) (Or.inl ⟨_, hf⟩)
          have hTk : (c0ArrToByteList hsMac.expected_verify_data).take c.hash.digestLen = mac := by
            change (c0ArrToByteList (c0ArrSetPrefix hs.expected_verify_data mac)).take
              c.hash.digestLen = mac
            rw [← hMacL]; exact c0ArrToByteList_setPrefix_take _ _
              (by rw [hMacL]; rcases cipher_digestLen_32_or_48 c with h | h <;> omega)
          simpa [hTk] using hSl
        have hVerBr : BytesReadable ro m2 (msgPtr + 4#64) (msgBs.drop 4) :=
          msg_bytesReadable_drop4 hMsgL (by omega)
            (P := Eq (hsMac.At hsPtr) ⋆ cell64 pExp (BitVec.ofNat 64 c.hash.digestLen) ⋆
              TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr ol0)
            (by dsimp only [outMem] at hm2Full; fperm hm2Full) hMsgBr
        refine FC.Head.wpRoInd_unroll_group fun J hJ => ?_
        rw [hHlen64]
        have hm2Load : (cell64 pExp (BitVec.ofNat 64 c.hash.digestLen) ⋆
            (Eq (hsMac.At hsPtr) ⋆ Eq m_base)) m2 := by fperm hm2
        have hExpRead : loadVal (roLoadMem ro.mem m2) i64
            (pExp + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64)) =
            some (BitVec.ofNat 64 c.hash.digestLen) := by
          rw [hExpPtr]; exact loadVal_roLoadMem_of_mem (loadVal_cell64 hm2Load)
        rw [wpRoInd]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
        rw [wpRoInd]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [wpRoInd]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
        rw [wpRoInd]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
        rw [wpRoInd]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
        rw [wpRoInd]; refine ⟨BitVec.ofNat 64 c.hash.digestLen, hExpRead, ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ⟨_, _, hMemeq _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
            dsimp only [bsslCtMemeqSpec, vals, Arg.val]
            rw [show BitVec.signExtend 64 (4 : BitVec 32) = 4#64 by decide,
              hSext0, BitVec.add_zero]
            have hLen64 : (BitVec.ofNat 64 c.hash.digestLen).toNat = c.hash.digestLen := by
              rcases cipher_digestLen_32_or_48 c with h | h <;> simp [h]
            refine ⟨msgBs.drop 4, mac, by rw [List.length_drop, hMsgL, hPtL, hLen64]; omega,
              by rw [hMacL, hLen64], hVerBr, hEvdBr, ?_⟩
            apply hJ
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hs_memzero_arr_wp hMemzero (by decide)
                  (SSL_HANDSHAKE.slice_expected_verify_data _)
                  (SSL_HANDSHAKE.set_expected_verify_data_toBytes _ _) hm2_eb
                  (by rw [hSext0, BitVec.add_zero]; rfl) fun m3 hm3 => ?_
                obtain ⟨hD3, hdom3⟩ := sep_replace_hs_ro_disj hD2 hm2_eb hm3
                have hHsEq : hsMac.set_expected_verify_data (c0ArrZero 48) = hs0 := by
                  cases hs; rfl
                rw [hHsEq] at hm3
                have hMacEq : tls13FinishedVerifyData c.hash
                    (hkdfExpandLabel c.hash
                      ((c0ArrToByteList hs.client_handshake_secret).take c.hash.digestLen)
                      labelFinished [] c.hash.digestLen) th = mac := rfl
                by_cases hNe : msgBs.drop 4 ≠ mac
                · rw [ite_eq_right (fun h => hNe h)]
                  dsimp only at hSpec; rw [hMacEq, ite_eq_left hNe] at hSpec
                  have hm3' := sep_eq_rem_elim_ff heb hm3
                  have hm3Reg := outMem_to_region hMsgL hMsgCap (fun h => (hOutCap h).2)
                    (F := Eq (hs0.At hsPtr) ⋆
                      cell64 pExp (BitVec.ofNat 64 c.hash.digestLen) ⋆
                      TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr ol0 ⋆ R)
                    (by dsimp only [outMem] at hm3'; fperm hm3')
                  have hVt3 : HsAeadVtablesRo ro m3 hs0 :=
                    ⟨fun h => ⟨hD3, (hVtab.1 h).2⟩, fun h => ⟨hD3, (hVtab.2 h).2⟩⟩
                  have hNR3 : outPtr ≠ 0#64 ∧ hs0.write_aead.ctx.aead ≠ 0#64 →
                      tlsBothNullReserved ro m3 ∧
                      (hs0.is_server = 0#8 ∧ hs0.ccs_sent = 0#8 ∧ hs0.in_handshake ≠ 0#8 →
                        outPtr + 6#64 ≠ 0#64) := fun h =>
                    let ⟨hr, ho⟩ := hNullRes h
                    ⟨tlsBothNullReserved_of_dom_eq (hRes12 (hRes1 hr)) hdom3, ho⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨_, _, hFailEmit _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                      dsimp only [vals, Arg.val]
                      exact fin_fail_emit_wrap hHsV hVt3 hTrWf.2.1 hWrAead hLenNN
                        hOutCap hNR3 hD3 (F := region pExp 8 ⋆ R)
                        (by framecalc using hm3Reg)
                        (fun trBuf' m' hD' hWf' hm' => by
                          dsimp only [wpRoInd, vals, Arg.val]
                          exact hd _ _ (stackalloc_exit_disj
                            (H := Eq ((hsAfterSrvFailEmit hs0 51#32 outPtr outLenPtr).At hsPtr) ⋆
                              TrBufMem hs.transcript trBuf' ⋆
                              SrvFailEmitOutMem hs0 51#32 false wrAead? outPtr outLenPtr outCap
                                ol0 ⋆ R)
                            hD' (by fperm hm')
                            (fun m'' hD'' hm'' => hSpec trBuf' m'' hD'' hWf' hm'')))
                · have hEq : msgBs.drop 4 = mac := Classical.not_not.mp hNe
                  rw [ite_eq_left hEq]
                  dsimp only at hSpec; rw [hMacEq, ite_eq_right hNe] at hSpec
                  have htrFoc : (TranscriptStructMem ro (hsPtr + 48#64) bt cid?
                      hs.transcript.buffer ⋆ hsFieldFrame hs0 hsPtr 48 248 (Eq m_eb)) m3 := by
                    have hf := hs_focus_field_ff (by decide : 48 + 248 ≤ 2752)
                      (SSL_HANDSHAKE.slice_transcript hs0) hm3
                    obtain ⟨ma, mb, hu, hd0, hma, hmb⟩ := sep_iff.mp hf
                    exact sep_iff.mpr ⟨ma, mb, hu, hd0, hma ▸ hTrWf.1, hmb⟩
                  have hTrBr : TrFrameBytesReadable ro m3
                      (hsFieldFrame hs0 hsPtr 48 248 (Eq m_eb)) msgPtr msgBs := fun mr hmr => by
                    unfold hsFieldFrame at hmr
                    have hmr' := sep_eq_rem_elim_ff heb (by fperm hmr :
                      ((Eq ((hs0.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
                        Eq ((hs0.toBytes.take 48).At hsPtr)) ⋆ Eq m_eb) mr)
                    exact msg_trFrameBytesReadable (ptLen := ptLen) (outCap := outCap)
                      (P := Eq ((hs0.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
                        Eq ((hs0.toBytes.take 48).At hsPtr) ⋆
                        cell64 pExp (BitVec.ofNat 64 c.hash.digestLen) ⋆
                        TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr ol0)
                      hMsgBr mr (by dsimp only [outMem] at hmr'; fperm hmr')
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨_, _, hTrUpd _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                      dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
                      refine ⟨bt, cid?, hs.transcript.buffer,
                        hsFieldFrame hs0 hsPtr 48 248 (Eq m_eb), ?_⟩
                      rw [ite_eq_right (by simp [hBtErr]), hBtMd]
                      refine ⟨msgBs, hMsgL, hBtBound, hD3, htrFoc, hTrBr, fun m4 hm4 => ?_⟩
                      have hbt'Eq : (bt.update msgBs).2 =
                          { bt with hashedMsgs := bt.hashedMsgs ++ msgBs } := by
                        simp [BufferedTranscript.update, hBtErr, hBtMd]
                      obtain ⟨_, mFr4, hu4, hd4, hTr4, hFr4⟩ := sep_iff.mp hm4
                      obtain ⟨tr', rfl, htr'Buf, htr'Len, htr'Cap⟩ :=
                        transcriptStructMem_to_struct_fch hTr4
                      have htr'CapEq : tr'.buffer_cap = hs.transcript.buffer_cap := by
                        rw [htr'Cap, hbt'Eq, ← transcriptStructMem_buffer_cap_eq hTrWf.1]
                      let hs1 := hs0.set_transcript tr'
                      have hm4_hs : (Eq (hs1.At hsPtr) ⋆ Eq m_eb) m4 :=
                        hs_repack_field_ff (SSL_TRANSCRIPT.toBytes_length tr') (by decide)
                          (SSL_HANDSHAKE.set_transcript_toBytes hs0 tr')
                          (sep_iff.mpr ⟨tr'.At (hsPtr + 48#64), mFr4, hu4, hd4, rfl, hFr4⟩)
                      have hD4 : m4.inter ro.mem = ∅ := (sep_replace_hs_ro_disj hD3 hm3 hm4_hs).1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨_, _, hDerRes _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                          dsimp only [bsslTls13DeriveResumptionSecretSpec, vals, Arg.val]
                          refine ⟨hs1, (bt.update msgBs).2, cid?, Eq m_eb, hHsV, hD4, hm4_hs,
                            by change TranscriptStructMem ro (hsPtr + 48#64) (bt.update msgBs).2
                                cid? tr'.buffer (tr'.At (hsPtr + 48#64))
                               rw [htr'Buf]; exact hTr4, ?_⟩
                          have hGetH' : (bt.update msgBs).2.getHash =
                              some (c.hash.hash (bt.hashedMsgs ++ msgBs)) := by
                            simp [BufferedTranscript.getHash, hbt'Eq, hBtErr, hBtMd]
                          rw [hGetH']; dsimp only
                          have hHlenLe48 : ¬ 48 < hs1.hash_len.toNat := by
                            change ¬ 48 < hs.hash_len.toNat; rw [hHlen]
                            rcases cipher_digestLen_32_or_48 c with h | h <;> simp [h]
                          rw [ite_eq_right hHlenLe48,
                            show cipherIdToCipher? hs1.cipher_id = some c from hcid]
                          dsimp only
                          refine ⟨by simp [hbt'Eq, hBtMd], fun m5 hm5 => ?_⟩
                          let stRes := Spec.ksDeriveResumption (hsToKsState c hs1)
                            (c.hash.hash (bt.hashedMsgs ++ msgBs))
                          let hs2 := hs1.set_resumption_master_secret
                            (c0ArrSetPrefix hs1.resumption_master_secret
                              stRes.resumptionMasterSecret)
                          have hD5 : m5.inter ro.mem = ∅ :=
                            (sep_replace_hs_ro_disj hD4 hm4_hs hm5).1
                          obtain ⟨meth, hSrCode, _, _, hLoadSr, _, _⟩ :=
                            srvProtocolMethodRo_loads ro hs.method m5 hD5 hMethRo
                          have hLoadSr' : loadVal (roLoadMem ro.mem m5) i64
                              (hs2.method + 16#64) = some meth.set_read_state := by
                            change loadVal (roLoadMem ro.mem m5) i64 (hs.method + 16#64) = _
                            simpa using hLoadSr
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rw [wpRoInd]; refine ⟨meth.set_read_state, hLoadSr', ?_⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ⟨_, _, hSetRead _ hSrCode _ _ _ _ ?_, fun _ _ hr => hr,
                                    fun _ _ _ _ hx => hx⟩
                                  dsimp only [vals, Arg.val]
                                  rw [hSext0, BitVec.add_zero]
                                  refine set_read_state_spec_wrap (hs2 := hs2) hHsV hAeadC hcid
                                    hHlen hKlen hD5 hm5 fun actx' m6 hInv6 hm6 => ?_
                                  have hD6 : m6.inter ro.mem = ∅ :=
                                    (sep_replace_hs_ro_disj hD5 hm5 hm6).1
                                  obtain ⟨hRdAead, hRdSeq0⟩ := srvAeadState_of_inv hInv6 hAeadC
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine hs_memzero_arr_wp hMemzero (by decide)
                                        (SSL_HANDSHAKE.slice_secret _)
                                        (SSL_HANDSHAKE.set_secret_toBytes _ _) hm6
                                        (by rw [hSext0, BitVec.add_zero]; rfl) fun m7 hm7 => ?_
                                      refine hs_zero_step_wp hMemzero (by decide)
                                        (SSL_HANDSHAKE.slice_client_handshake_secret _)
                                        (SSL_HANDSHAKE.set_client_handshake_secret_toBytes _ _)
                                        hm7 fun m8 hm8 => ?_
                                      refine hs_zero_step_wp hMemzero (by decide)
                                        (SSL_HANDSHAKE.slice_server_handshake_secret _)
                                        (SSL_HANDSHAKE.set_server_handshake_secret_toBytes _ _)
                                        hm8 fun m9 hm9 => ?_
                                      refine hs_zero_step_wp hMemzero (by decide)
                                        (SSL_HANDSHAKE.slice_ecdhe_private _)
                                        (SSL_HANDSHAKE.set_ecdhe_private_toBytes _ _) hm9
                                        fun m10 hm10 => ?_
                                      refine hs_zero_step_wp hMemzero (by decide)
                                        (SSL_HANDSHAKE.slice_ecdhe_shared _)
                                        (SSL_HANDSHAKE.set_ecdhe_shared_toBytes _ _) hm10
                                        fun m11 hm11 => ?_
                                      have hD11 : m11.inter ro.mem = ∅ :=
                                        (sep_replace_hs_ro_disj hD6 hm6 hm11).1
                                      sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          rename_i m12 hm12 hD12
                                          let hs3 :=
                                            (hs2.set_read_aead actx').set_read_traffic_secret
                                            (c0ArrSetPrefix hs2.read_traffic_secret
                                              ((c0ArrToByteList hs.client_traffic_secret_0).take
                                                c.hash.digestLen))
                                          let hsFinal := ((((((((hs3.set_secret
                                            (c0ArrZero 48)).set_client_handshake_secret
                                            (c0ArrZero 48)).set_server_handshake_secret
                                            (c0ArrZero 48)).set_ecdhe_private
                                            (c0ArrZero 32)).set_ecdhe_shared
                                            (c0ArrZero 32)).set_finished_verified
                                            1#8).set_in_handshake 0#8).set_state
                                            14#32).set_wait 1#32
                                          have hm12' := sep_eq_rem_elim_ff heb hm12
                                          have hm12Reg := outMem_to_region hMsgL hMsgCap
                                            (fun h => (hOutCap h).2)
                                            (F := Eq (hsFinal.At hsPtr) ⋆
                                              cell64 pExp (BitVec.ofNat 64 c.hash.digestLen) ⋆
                                              TrBufMem hs.transcript trBuf ⋆
                                              cell64 outLenPtr ol0 ⋆ R)
                                            (by dsimp only [outMem] at hm12'; fperm hm12')
                                          have hCapL : ((c0ArrToByteList
                                              hs.client_traffic_secret_0).take
                                              c.hash.digestLen).length = c.hash.digestLen := by
                                            rw [List.length_take, c0ArrToByteList_length]
                                            rcases cipher_digestLen_32_or_48 c with h | h <;> omega
                                          have hResL : stRes.resumptionMasterSecret.length =
                                              c.hash.digestLen :=
                                            hkdfExpandLabel_length c.hash _ _ _ _
                                              (by dsimp only [hsToKsState]; cases c <;> decide)
                                          obtain ⟨hSecR, hSecRes⟩ := hs_tail_secrets (hs := hs)
                                            (tr' := tr') (actx' := actx') hResL hCapL
                                          have hTrWfF := fin_trWf_after hTrWf hTr4 htr'Buf htr'Len
                                            htr'CapEq (by rw [hbt'Eq]) (by rw [hbt'Eq])
                                            (hsFinal := hsFinal) rfl
                                          exact stackalloc_exit_disj
                                            (H := Eq (hsFinal.At hsPtr) ⋆
                                              TrBufMem hs.transcript trBuf ⋆
                                              (if outPtr = 0#64 then emp
                                               else region outPtr outCap) ⋆
                                              cell64 outLenPtr ol0 ⋆ R)
                                            hD12 (by framecalc using hm12Reg)
                                            fun mOut hDOut hmOut =>
                                              hSpec hsFinal trBuf mOut hDOut
                                                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htr'Buf,
                                                 htr'CapEq, rfl⟩
                                                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                                                rfl rfl rfl rfl rfl rfl rfl rfl rfl
                                                ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                rfl rfl rfl rfl hDead hTrWfF
                                                (hsAeadVtablesRo_of_srvAead hDOut hRdAead hWrAead)
                                                hSecR (by rw [hbt'Eq]; exact hSecRes)
                                                hRdAead hRdSeq0 hmOut

#assert_std3 srv_fin_verify_and_switch_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

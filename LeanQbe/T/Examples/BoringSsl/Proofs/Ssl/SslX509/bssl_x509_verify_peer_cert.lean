/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_x509_verify_peer_cert`

Unified proof covering ALL branches of `bsslX509VerifyPeerCertSpec ro`, split into:
- Pure `CertificateEntry` framing & parser lemmas (`CertEntriesAt`, `parseCertMsgBody_ok_valid`).
- Modular callee, null-reservation, and zero-init helpers.
- `verify_peer_cert_parse_fail_wp` (header/scan error paths).
- `verify_peer_cert_ok_parse_wp` (valid-parse scan, no-root wipe, and depth-aware chain verify).
- `bssl_x509_verify_peer_cert_wp` (unified top-level dispatch).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure `CertificateEntry` Framing & Parser Lemmas -/

private def CertEntriesAt (msg : List UInt8) (pos : Nat) : List (List UInt8) → Nat → Prop
  | [], endPos => endPos = pos
  | e :: es, endPos =>
    pos + 3 ≤ msg.length ∧
    hsReadU24Nat msg pos = e.length ∧
    0 < e.length ∧
    pos + 3 + e.length + 2 ≤ msg.length ∧
    (msg.drop (pos + 3)).take e.length = e ∧
    hsReadU16Nat msg (pos + 3 + e.length) = 0 ∧
    CertEntriesAt msg (pos + 3 + e.length + 2) es endPos

private theorem certEntriesAt_append {msg : List UInt8} {p1 p2 p3 : Nat}
    {es1 es2 : List (List UInt8)}
    (h1 : CertEntriesAt msg p1 es1 p2) (h2 : CertEntriesAt msg p2 es2 p3) :
    CertEntriesAt msg p1 (es1 ++ es2) p3 := by
  induction es1 generalizing p1 with
  | nil => rw [h1] at h2; exact h2
  | cons e es ih =>
    obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := h1
    exact ⟨ha, hb, hc, hd, he, hf, ih hg⟩

private theorem certEntriesAt_end_unique {msg : List UInt8} {p e1 e2 : Nat}
    {es : List (List UInt8)} (h1 : CertEntriesAt msg p es e1) (h2 : CertEntriesAt msg p es e2) :
    e1 = e2 := by
  induction es generalizing p with
  | nil => exact h1.trans h2.symm
  | cons e es ih => exact ih h1.2.2.2.2.2.2 h2.2.2.2.2.2.2

private theorem certEntriesAt_entry_at {msg : List UInt8} {p0 pEnd : Nat}
    {entries : List (List UInt8)} (h : CertEntriesAt msg p0 entries pEnd)
    {k : Nat} (hk : k < entries.length) :
    ∃ off,
      CertEntriesAt msg p0 (entries.take k) off ∧
      off + 3 ≤ msg.length ∧
      hsReadU24Nat msg off = (entries.getD k []).length ∧
      0 < (entries.getD k []).length ∧
      off + 3 + (entries.getD k []).length + 2 ≤ msg.length ∧
      (msg.drop (off + 3)).take (entries.getD k []).length = entries.getD k [] ∧
      hsReadU16Nat msg (off + 3 + (entries.getD k []).length) = 0 ∧
      CertEntriesAt msg p0 (entries.take (k + 1)) (off + 3 + (entries.getD k []).length + 2) := by
  induction entries generalizing p0 k with
  | nil => simp at hk
  | cons e es ih =>
    obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := h
    cases k with
    | zero =>
      exact ⟨p0, rfl, ha, hb, hc, hd, he, hf, ⟨ha, hb, hc, hd, he, hf, rfl⟩⟩
    | succ k' =>
      obtain ⟨off, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hg (by simpa using hk)
      refine ⟨off, ⟨ha, hb, hc, hd, he, hf, h1⟩, h2, h3, h4, h5, h6, h7,
        ⟨ha, hb, hc, hd, he, hf, h8⟩⟩

private theorem parseCertEntriesAux_fuel_irrel (msg : List UInt8) :
    ∀ n scan acc f1 f2, msg.length - scan = n → n ≤ f1 → n ≤ f2 →
      parseCertEntriesAux f1 msg scan acc = parseCertEntriesAux f2 msg scan acc := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro scan acc f1 f2 hn hf1 hf2
    by_cases hge : scan ≥ msg.length
    · cases f1 <;> cases f2 <;> simp [parseCertEntriesAux, hge]
    · rcases f1 with _ | f1'; · omega
      rcases f2 with _ | f2'; · omega
      simp only [parseCertEntriesAux, hge, ↓reduceIte]
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      have hcl : 0 < hsReadU24Nat msg scan := by
        have hne := ‹¬ (hsReadU24Nat msg scan = 0 ∨
          scan + 3 + hsReadU24Nat msg scan + 2 > msg.length)›
        omega
      exact ih (msg.length - (scan + 3 + hsReadU24Nat msg scan + 2)) (by omega)
        (scan + 3 + hsReadU24Nat msg scan + 2) _ f1' f2' rfl (by omega) (by omega)

private theorem parseCertEntriesAux_ok_valid (msg : List UInt8) :
    ∀ fuel scan acc entries,
      CertEntriesAt msg 4 acc.reverse scan →
      parseCertEntriesAux fuel msg scan acc = .ok entries →
      CertEntriesAt msg 4 entries msg.length ∧ 1 ≤ entries.length ∧ entries.length ≤ 16 := by
  intro fuel; induction fuel with
  | zero =>
    intro scan acc entries hprev hok
    simp only [parseCertEntriesAux] at hok
    split at hok
    · injection hok with heq; subst heq
      rename_i hc; rw [hc.1] at hprev; exact ⟨hprev, by simpa using hc.2.1, by simpa using hc.2.2⟩
    · contradiction
  | succ f ih =>
    intro scan acc entries hprev hok
    simp only [parseCertEntriesAux] at hok
    split at hok
    · split at hok
      · injection hok with heq; subst heq
        rename_i hc; rw [hc.1] at hprev
        exact ⟨hprev, by simpa using hc.2.1, by simpa using hc.2.2⟩
      · contradiction
    · split at hok
      · contradiction
      · split at hok
        · contradiction
        · split at hok
          · contradiction
          · split at hok
            · split at hok
              · contradiction
              · split at hok <;> contradiction
            · rename_i hge h3 hcl _ hel
              have hel0 : hsReadU16Nat msg (scan + 3 + hsReadU24Nat msg scan) = 0 := by
                simpa [bne_iff_ne] using hel
              have htakeL : ((msg.drop (scan + 3)).take (hsReadU24Nat msg scan)).length =
                  hsReadU24Nat msg scan := List.length_take_of_le (by rw [List.length_drop]; omega)
              have hnext : CertEntriesAt msg 4
                  (((msg.drop (scan + 3)).take (hsReadU24Nat msg scan)) :: acc).reverse
                  (scan + 3 + hsReadU24Nat msg scan + 2) := by
                rw [List.reverse_cons]
                refine certEntriesAt_append hprev ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [htakeL]
                · rw [htakeL]; omega
                · rw [htakeL]; omega
                · rw [htakeL]
                · rw [htakeL]; exact hel0
                · rw [htakeL]; rfl
              exact ih _ _ entries hnext hok

private theorem parseCertMsgBody_ok_props {msg : List UInt8} {entries : List (List UInt8)}
    (hok : parseCertMsgBody msg = .ok entries) :
    10 ≤ msg.length ∧ msg.getD 0 0 = 0 ∧
    4 + hsReadU24Nat msg 1 = msg.length ∧ 5 ≤ hsReadU24Nat msg 1 ∧
    CertEntriesAt msg 4 entries msg.length ∧ 1 ≤ entries.length ∧ entries.length ≤ 16 := by
  unfold parseCertMsgBody at hok
  by_cases h10 : msg.length < 10
  · rw [ite_eq_left h10] at hok; contradiction
  · rw [ite_eq_right h10] at hok
    by_cases h0 : (msg.getD 0 0 != 0) = true
    · rw [ite_eq_left h0] at hok; contradiction
    · rw [ite_eq_right h0] at hok; dsimp only at hok
      by_cases h4 : 4 + hsReadU24Nat msg 1 ≠ msg.length ∨ hsReadU24Nat msg 1 < 5
      · rw [ite_eq_left h4] at hok; contradiction
      · rw [ite_eq_right h4] at hok
        have hctx : msg.getD 0 0 = 0 := by simpa [bne_iff_ne] using h0
        have ⟨hv, h1, h16⟩ := parseCertEntriesAux_ok_valid msg msg.length 4 [] entries rfl hok
        exact ⟨by omega, hctx, by omega, by omega, hv, h1, h16⟩

/-! ## 2. Null-Reservation, Frame-Preservation, & Callee Helpers -/

private def RWithMeta (ro : RoState) (hsPtr : BitVec 64) (mInit : Mem 64)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mr => R mr ∧
    (mInit.inter ro.mem = ∅ → mr.inter ro.mem = ∅) ∧
    (sslX509NullReserved ro mInit →
      (0#64 : BitVec 64) ∈ ro.mem ∨
      (∃ k < 2752, 0#64 = hsPtr + BitVec.ofNat 64 k) ∨
      (0#64 : BitVec 64) ∈ mr)

private theorem sep_hs_to_RWithMeta {ro : RoState} {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq (hs.At hsPtr) ⋆ RWithMeta ro hsPtr m R) m ∧
    (m.inter ro.mem = ∅ → ∀ hs' : SSL_HANDSHAKE, (hs'.At hsPtr).inter ro.mem = ∅) := by
  rcases sep_iff.mp hm with ⟨_, m2, hu, hd, rfl, hR⟩
  refine ⟨sep_iff.mpr ⟨hs.At hsPtr, m2, hu, hd, rfl, hR, ?_, ?_⟩, ?_⟩
  · intro hdisj
    exact mem_inter_empty_iff.mpr fun k hk =>
      mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
  · intro hnr
    rcases hnr with hm0 | hro0
    · rw [← hu] at hm0
      rcases ExtHashMap.mem_union_iff.mp hm0 with h1 | h2
      · rw [mem_At_iff, SSL_HANDSHAKE.toBytes_length] at h1; exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · exact Or.inl hro0
  · intro hdisj hs'
    exact mem_inter_empty_iff.mpr fun k hk =>
      mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl (by
        simpa [mem_At_iff, SSL_HANDSHAKE.toBytes_length] using hk)))

private theorem ro_disj_of_RWithMeta {ro : RoState} {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    {R : Mem 64 → Prop} {m0 m1 : Mem 64}
    (hHsRo : m0.inter ro.mem = ∅ → ∀ hs' : SSL_HANDSHAKE, (hs'.At hsPtr).inter ro.mem = ∅)
    (hm1 : (Eq (hs.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) m1) :
    m0.inter ro.mem = ∅ → m1.inter ro.mem = ∅ := by
  intro hdisj
  rcases sep_iff.mp hm1 with ⟨_, m2, hu, _, rfl, _, hR2, _⟩
  refine mem_inter_empty_iff.mpr fun k hk => ?_
  rw [← hu] at hk
  rcases ExtHashMap.mem_union_iff.mp hk with h1 | h2
  · exact mem_inter_empty_iff.mp (hHsRo hdisj hs) k h1
  · exact mem_inter_empty_iff.mp (hR2 hdisj) k h2

private theorem nullReserved_of_RWithMeta {ro : RoState} {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    {P R : Mem 64 → Prop} {m0 m1 : Mem 64}
    (hnr : sslX509NullReserved ro m0)
    (hm1 : ((Eq (hs.At hsPtr) ⋆ P) ⋆ RWithMeta ro hsPtr m0 R) m1) :
    sslX509NullReserved ro m1 := by
  rcases sep_iff.mp hm1 with ⟨m12, m3, hu1, _, hm12, _, _, hnull⟩
  rcases sep_iff.mp hm12 with ⟨_, _, hu2, _, rfl, _⟩
  rcases hnull hnr with hro0 | ⟨k, hk, heq⟩ | hm3
  · exact Or.inr hro0
  · left; rw [← hu1]; apply ExtHashMap.mem_union_iff.mpr; left
    rw [← hu2]; apply ExtHashMap.mem_union_iff.mpr; left
    rw [mem_At_iff, SSL_HANDSHAKE.toBytes_length]; exact ⟨k, hk, heq⟩
  · left; rw [← hu1]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hm3)

private theorem nullReserved_of_sep_eq_l {ro : RoState} {m0 m1 : Mem 64} {P : Mem 64 → Prop}
    (hnr : sslX509NullReserved ro m0) (hm : (Eq m0 ⋆ P) m1) : sslX509NullReserved ro m1 := by
  rcases hnr with hm0 | hro0
  · left; rcases sep_iff.mp hm with ⟨_, _, hu, _, rfl, _⟩
    exact hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hm0)
  · exact Or.inr hro0

private theorem nullReserved_of_RWithMeta_plain {ro : RoState} {hs : SSL_HANDSHAKE}
    {hsPtr : BitVec 64} {R : Mem 64 → Prop} {m0 m1 : Mem 64}
    (hnr : sslX509NullReserved ro m0)
    (hm1 : (Eq (hs.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) m1) :
    sslX509NullReserved ro m1 := by
  have h1 : ((Eq (hs.At hsPtr) ⋆ emp) ⋆ RWithMeta ro hsPtr m0 R) m1 := by
    simpa [sep_emp] using hm1
  exact nullReserved_of_RWithMeta hnr h1

private theorem call_hs_read_u24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {msgPtr : BitVec 64} {msg : List UInt8} {off : Nat} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hU24 : Γ.Has "hs_read_u24" (hsReadU24Spec ro))
    (hbr : BytesReadable ro m msgPtr msg) (hfit : off + 3 ≤ msg.length)
    (hmax : msg.length < 2 ^ 64) (ha : a.val = msgPtr + BitVec.ofNat 64 off)
    (hk : wpRoInd ro Γ Ψ Q X (k (hsReadU24At msg off, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "hs_read_u24" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  have hsub := bytesReadable_subslice hbr hfit hmax
  have hsl : (msg.drop off).take 3 =
      [msg.getD off 0, msg.getD (off + 1) 0, msg.getD (off + 2) 0] := by
    have h0 : off < msg.length := by omega
    have h1 : off + 1 < msg.length := by omega
    have h2 : off + 2 < msg.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some]
    rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
      List.drop_eq_getElem_cons h1, List.take_succ_cons,
      List.drop_eq_getElem_cons h2, List.take_succ_cons, List.take_zero]
  rw [hsl] at hsub
  refine wpRoInd_call_m hU24 ?_
  dsimp only [vals, hsReadU24Spec]; rw [ha]
  exact ⟨msg.getD off 0, msg.getD (off + 1) 0, msg.getD (off + 2) 0, hsub, hk⟩

private theorem call_hs_read_u16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {msgPtr : BitVec 64} {msg : List UInt8} {off : Nat} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i16] → Expr Val Cont rs}
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hbr : BytesReadable ro m msgPtr msg) (hfit : off + 2 ≤ msg.length)
    (hmax : msg.length < 2 ^ 64) (ha : a.val = msgPtr + BitVec.ofNat 64 off)
    (hk : wpRoInd ro Γ Ψ Q X (k (hsReadU16At msg off, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "hs_read_u16" (as := [i64]) (bs := [i16]) (a, ()) k) m := by
  have hsub := bytesReadable_subslice hbr hfit hmax
  have hsl : (msg.drop off).take 2 = [msg.getD off 0, msg.getD (off + 1) 0] := by
    have h0 : off < msg.length := by omega
    have h1 : off + 1 < msg.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      Option.getD_some]
    rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
      List.drop_eq_getElem_cons h1, List.take_succ_cons, List.take_zero]
  rw [hsl] at hsub
  refine wpRoInd_call_m hU16 ?_
  dsimp only [vals, hsReadU16Spec]; rw [ha]
  exact ⟨msg.getD off 0, msg.getD (off + 1) 0, hsub, hk⟩

private theorem bv64_add_sext0 (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) = p := by
  rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero, BitVec.add_zero]

private theorem call_hs_zero_peer_pubkey {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE} {R : Mem 64 → Prop}
    {m : Mem 64} {a_p a_n : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) (hp : a_p.val = hsPtr + 2200#64) (hn : a_n.val = 32#64)
    (hk : ∀ m', (Eq ((hs.set_peer_pubkey (c0ArrZero 32)).At hsPtr) ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := []) (a_p, a_n, ()) k) m
    := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 2200 32 R m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  have hreg := eq_At_to_region_sep (n := 32)
    (List.length_take_of_le (by simp [SSL_HANDSHAKE.toBytes_length])) hf
  refine wpRoInd_call_m hZero ?_
  dsimp only [vals, bsslMemzeroU8Spec]; rw [hp, hn]
  refine ⟨_, by simpa [show (BitVec.ofNat 64 2200 : BitVec 64) = 2200#64 from rfl] using hreg,
    fun m' hm' => hk m' ?_⟩
  exact sep_slice_repack hsPtr hs.toBytes (List.replicate 32 0)
    (hs.set_peer_pubkey (c0ArrZero 32)).toBytes 2752 2200 32 R m'
    (SSL_HANDSHAKE.toBytes_length hs) List.length_replicate (by decide) (by decide)
    (by have h := SSL_HANDSHAKE.set_peer_pubkey_toBytes hs (c0ArrZero 32)
        rwa [c0ArrToBytes_c0ArrZero] at h)
    (by simpa [show (BitVec.ofNat 64 2200 : BitVec 64) = 2200#64 from rfl] using hm')

private theorem call_stack_zero32 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {a_p a_n : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hm : (region p 32 ⋆ R) m) (hp : a_p.val = p) (hn : a_n.val = 32#64)
    (hk : ∀ m', (region p 32 ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := []) (a_p, a_n, ()) k) m
    := by
  refine wpRoInd_call_m hZero ?_
  dsimp only [vals, bsslMemzeroU8Spec]; rw [hp, hn]
  exact ⟨R, by simpa using hm, fun m' hm' => hk m'
    (eq_At_to_region_sep (n := 32) List.length_replicate (by simpa using hm'))⟩

private theorem call_copy_root_to_cur {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr curPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {R : Mem 64 → Prop} {m : Mem 64} {a_d a_s a_n : Arg Val i64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hm : (region curPtr 32 ⋆ Eq (hs.At hsPtr) ⋆ R) m)
    (hd : a_d.val = curPtr) (hs_a : a_s.val = hsPtr + 2248#64) (hn : a_n.val = 32#64)
    (hk : ∀ m', (Eq ((c0ArrToByteList hs.trusted_root_pubkey).At curPtr) ⋆
      Eq (hs.At hsPtr) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := []) (a_d, a_s, a_n, ()) k) m := by
  refine wpRoInd_call_m hMcpy ?_
  dsimp only [vals, bsslMemcpyU8Spec]; rw [hd, hs_a, hn]
  right; right
  refine ⟨c0ArrToByteList hs.trusted_root_pubkey, Eq (hs.At hsPtr) ⋆ R,
    c0ArrToByteList_length _, by fperm hm, Or.inl fun mr hmr => ?_,
    fun m' hm' => hk m' (by fperm hm')⟩
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 2248 32 R mr
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hmr
  rw [SSL_HANDSHAKE.slice_trusted_root_pubkey] at hf
  dsimp only [c0ArrToByteList]
  exact ⟨_, by simpa [show (BitVec.ofNat 64 2248 : BitVec 64) = 2248#64 from rfl] using hf⟩

private theorem call_copy_cur_to_peer {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr curPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {curPk : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {a_d a_s a_n : Arg Val i64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) (hcurL : curPk.length = 32)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (curPk.At curPtr) ⋆ R) m)
    (hd : a_d.val = hsPtr + 2200#64) (hs_a : a_s.val = curPtr) (hn : a_n.val = 32#64)
    (hk : ∀ m', (Eq ((hs.set_peer_pubkey
        (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 curPk)).At hsPtr) ⋆
      Eq (curPk.At curPtr) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := []) (a_d, a_s, a_n, ()) k) m := by
  have hbytes : c0ArrToBytes (c0ScalarToBytes 1 8)
      (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 curPk) = curPk :=
    c0ArrToBytes_fromBytes_u8 curPk hcurL
  generalize c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 curPk = pkArr at hbytes hk
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 2200 32 (Eq (curPk.At curPtr) ⋆ R) m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm)
  have hreg := eq_At_to_region_sep (n := 32)
    (List.length_take_of_le (by simp [SSL_HANDSHAKE.toBytes_length])) hf
  refine wpRoInd_call_m hMcpy ?_
  dsimp only [vals, bsslMemcpyU8Spec]; rw [hd, hs_a, hn]
  right; right
  refine ⟨curPk, _, hcurL,
    by simpa [show (BitVec.ofNat 64 2200 : BitVec 64) = 2200#64 from rfl] using hreg,
    Or.inl fun mr hmr =>
      ⟨Eq ((hs.toBytes.drop (2200 + 32)).At (hsPtr + 2200#64 + 32#64)) ⋆
        Eq ((hs.toBytes.take 2200).At hsPtr) ⋆ R, by fperm hmr⟩,
    fun m' hm' => hk m' ?_⟩
  have hrep := sep_slice_repack hsPtr hs.toBytes curPk (hs.set_peer_pubkey pkArr).toBytes
    2752 2200 32 (Eq (curPk.At curPtr) ⋆ R) m' (SSL_HANDSHAKE.toBytes_length hs) hcurL
    (by decide) (by decide)
    (by have h := SSL_HANDSHAKE.set_peer_pubkey_toBytes hs pkArr; rwa [hbytes] at h)
    (by simpa [show (BitVec.ofNat 64 2200 : BitVec 64) = 2200#64 from rfl] using hm')
  fperm hrep

private theorem call_copy_next_to_cur {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {curPtr nextPtr : BitVec 64} {nextPk : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {a_d a_s a_n : Arg Val i64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) (hnxtL : nextPk.length = 32)
    (hm : (region curPtr 32 ⋆ Eq (nextPk.At nextPtr) ⋆ R) m)
    (hd : a_d.val = curPtr) (hs_a : a_s.val = nextPtr) (hn : a_n.val = 32#64)
    (hk : ∀ m', (Eq (nextPk.At curPtr) ⋆ region nextPtr 32 ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := []) (a_d, a_s, a_n, ()) k) m := by
  refine wpRoInd_call_m hMcpy ?_
  dsimp only [vals, bsslMemcpyU8Spec]; rw [hd, hs_a, hn]
  right; right
  refine ⟨nextPk, Eq (nextPk.At nextPtr) ⋆ R, hnxtL, by fperm hm,
    Or.inl fun mr hmr => ⟨R, hmr⟩, fun m' hm' => hk m' ?_⟩
  have h1 : (Eq (nextPk.At curPtr) ⋆ (region nextPtr 32 ⋆ R)) m' :=
    sep_mono_r (fun _ hx => eq_At_to_region_sep (n := 32) hnxtL hx) hm'
  fperm h1

private theorem bv64_zext32_u24_lt (msg : List UInt8) (off : Nat) :
    (BitVec.setWidth 64 (hsReadU24At msg off)).toNat = hsReadU24Nat msg off ∧
    hsReadU24Nat msg off < 2 ^ 24 := by
  have h1 : (BitVec.setWidth 64 (hsReadU24At msg off)).toNat = hsReadU24Nat msg off := by
    rw [bv_zext_toNat (by decide : 32 ≤ 64), hsReadU24At, hsReadU24Bv_toNat]; rfl
  have h2 : hsReadU24Nat msg off < 2 ^ 24 := by
    dsimp only [hsReadU24Nat]
    have ha := (msg.getD off 0).toBitVec.isLt
    have hb := (msg.getD (off + 1) 0).toBitVec.isLt
    have hc := (msg.getD (off + 2) 0).toBitVec.isLt
    dsimp only [UInt8.toNat] at ha hb hc ⊢; omega
  exact ⟨h1, h2⟩

private theorem bv64_zext16_u16_lt (msg : List UInt8) (off : Nat) :
    (BitVec.setWidth 64 (hsReadU16At msg off)).toNat = hsReadU16Nat msg off ∧
    hsReadU16Nat msg off < 2 ^ 16 := by
  have h1 : (BitVec.setWidth 64 (hsReadU16At msg off)).toNat = hsReadU16Nat msg off := by
    rw [bv_zext_toNat (by decide : 16 ≤ 64), hsReadU16At, hsReadU16Bv_toNat]; rfl
  have h2 : hsReadU16Nat msg off < 2 ^ 16 := by
    dsimp only [hsReadU16Nat]
    have ha := (msg.getD off 0).toBitVec.isLt
    have hb := (msg.getD (off + 1) 0).toBitVec.isLt
    dsimp only [UInt8.toNat] at ha hb ⊢; omega
  exact ⟨h1, h2⟩

private theorem add_offset_ne_zero {base : BitVec 64} {off len : Nat}
    (hNe : base ≠ 0#64) (hNoWrap : base.toNat + len < 2 ^ 64) (hOff : off ≤ len) :
    base + BitVec.ofNat 64 off ≠ 0#64 := by
  intro hz
  have hpos : 0 < base.toNat := by
    have : base.toNat ≠ 0 := fun h => hNe (BitVec.eq_of_toNat_eq h); omega
  have ht := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht
  change base.toNat + off = 0 at ht; omega

private theorem add_offset_no_wrap {base : BitVec 64} {off n len : Nat}
    (hNoWrap : base.toNat + len < 2 ^ 64) (hFit : off + n ≤ len) :
    (base + BitVec.ofNat 64 off).toNat + n < 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ram_subslice_3 {ro : RoState} {hsPtr msgPtr : BitVec 64} {m0 : Mem 64}
    {msg : List UInt8} {off n : Nat} {A B R : Mem 64 → Prop}
    (hfit : off + n ≤ msg.length) (hmax : msg.length < 2 ^ 64)
    (hmsgRam : ∀ mr, R mr → ∃ R', (Eq (msg.At msgPtr) ⋆ R') mr) :
    ∀ mr, (A ⋆ (B ⋆ RWithMeta ro hsPtr m0 R)) mr →
      ∃ R', (Eq (((msg.drop off).take n).At (msgPtr + BitVec.ofNat 64 off)) ⋆ R') mr := by
  intro mr hmr
  rcases sep_iff.mp hmr with ⟨mA, mBC, hu1, hd1, _, hBC⟩
  rcases sep_iff.mp hBC with ⟨mB, mC, hu2, hd2, _, hC⟩
  obtain ⟨R', hR'⟩ := x509Frame_ram_subslice (off := off) (n := n) hfit hmax
    (fun m' h' => hmsgRam m' h'.1) mC hC
  have hcomb : (Eq mA ⋆ (Eq mB ⋆
      (Eq (((msg.drop off).take n).At (msgPtr + BitVec.ofNat 64 off)) ⋆ R'))) mr :=
    sep_iff.mpr ⟨mA, mBC, hu1, hd1, rfl, sep_iff.mpr ⟨mB, mC, hu2, hd2, rfl, hR'⟩⟩
  exact ⟨Eq mA ⋆ Eq mB ⋆ R', by fperm hcomb⟩

private theorem reclaim2_ok {ro : RoState} {hsPtr curPtr nxtPtr : BitVec 64} {m0 : Mem 64}
    {hs : SSL_HANDSHAKE} {leafArr : C0Arr (BitVec 8) 32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hm : (region nxtPtr 32 ⋆ region curPtr 32 ⋆
      Eq ((((hs.set_peer_pubkey leafArr).set_last_alert 0#32).set_cert_verified 1#8).At hsPtr) ⋆
      RWithMeta ro hsPtr m0 R) m)
    (hQ : ∀ m', (Eq ((((hs.set_peer_pubkey leafArr).set_last_alert 0#32).set_cert_verified
        1#8).At hsPtr) ⋆ R) m' → Q (1#32, ()) m') :
    ∃ m1, (Eq m1 ⋆ region nxtPtr 32) m ∧ ∃ m2, (Eq m2 ⋆ region curPtr 32) m1 ∧
      Q (1#32, ()) m2 := by
  have h1 : (region nxtPtr 32 ⋆ (region curPtr 32 ⋆
      (Eq ((((hs.set_peer_pubkey leafArr).set_last_alert 0#32).set_cert_verified 1#8).At hsPtr) ⋆
        RWithMeta ro hsPtr m0 R))) m := by fperm hm
  have h2 := sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ h => h.1))) h1
  obtain ⟨mA, hmA, hA⟩ := stackalloc_reclaim h2
  obtain ⟨mB, hmB, hB⟩ := stackalloc_reclaim hA
  exact ⟨mA, hmA, mB, hmB, hQ mB hB⟩

private theorem reclaim5_err {ro : RoState} {hsPtr curPtr nxtPtr moPtr mlPtr msPtr : BitVec 64}
    {m0 : Mem 64} {hs : SSL_HANDSHAKE} {al : UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hm : (region msPtr 8 ⋆ region mlPtr 8 ⋆ region moPtr 8 ⋆ region nxtPtr 32 ⋆
      region curPtr 32 ⋆
      Eq ((((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
        (BitVec.ofNat 32 al.toNat)).At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) m)
    (hQ : ∀ m', (Eq ((((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
        (BitVec.ofNat 32 al.toNat)).At hsPtr) ⋆ R) m' → Q (0#32, ()) m') :
    ∃ m1, (Eq m1 ⋆ region msPtr 8) m ∧
    ∃ m2, (Eq m2 ⋆ region mlPtr 8) m1 ∧
    ∃ m3, (Eq m3 ⋆ region moPtr 8) m2 ∧
    ∃ m4, (Eq m4 ⋆ region nxtPtr 32) m3 ∧
    ∃ m5, (Eq m5 ⋆ region curPtr 32) m4 ∧ Q (0#32, ()) m5 := by
  have h1 : (region msPtr 8 ⋆ (region mlPtr 8 ⋆ (region moPtr 8 ⋆ (region nxtPtr 32 ⋆
      (region curPtr 32 ⋆ (Eq ((((hs.set_cert_verified 0#8).set_peer_pubkey
        (c0ArrZero 32)).set_last_alert (BitVec.ofNat 32 al.toNat)).At hsPtr) ⋆
        RWithMeta ro hsPtr m0 R)))))) m := by fperm hm
  have h2 := sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ h => h.1)))))) h1
  obtain ⟨m1, hm1, h1'⟩ := stackalloc_reclaim h2
  obtain ⟨m2, hm2, h2'⟩ := stackalloc_reclaim h1'
  obtain ⟨m3, hm3, h3'⟩ := stackalloc_reclaim h2'
  obtain ⟨m4, hm4, h4'⟩ := stackalloc_reclaim h3'
  obtain ⟨m5, hm5, h5'⟩ := stackalloc_reclaim h4'
  exact ⟨m1, hm1, m2, hm2, m3, hm3, m4, hm4, m5, hm5, hQ m5 h5'⟩

private theorem hs1_alert_zero_peer_eq (hs : SSL_HANDSHAKE) (al : UInt8) :
    (((hs.set_cert_verified 0#8).set_last_alert 50#32).set_last_alert
      (BitVec.ofNat 32 al.toNat)).set_peer_pubkey (c0ArrZero 32) =
    ((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
      (BitVec.ofNat 32 al.toNat) := rfl

private theorem hs1_ok_eq (hs : SSL_HANDSHAKE) (arr : C0Arr (BitVec 8) 32) :
    ((((hs.set_cert_verified 0#8).set_last_alert 50#32).set_peer_pubkey arr).set_last_alert
      0#32).set_cert_verified 1#8 =
    ((hs.set_peer_pubkey arr).set_last_alert 0#32).set_cert_verified 1#8 := rfl

private theorem verify_peer_cert_build_core {ro : RoState} {hsPtr msgPtr curPtr nxtPtr : BitVec 64}
    {m0 mO : Mem 64} {hs1 : SSL_HANDSHAKE} {msg certDer curPk : List UInt8}
    {R : Mem 64 → Prop} {mode depth off : Nat} {cptr clen : BitVec 64}
    {Jv : Tup Val [i32] → Mem 64 → Prop}
    (hcurNe0 : curPtr ≠ 0#64) (hnxtNe0 : nxtPtr ≠ 0#64) (hcptrNe0 : cptr ≠ 0#64)
    (hnrO : x509NullReserved ro mO) (hclenNat : certDer.length = clen.toNat)
    (hcptrNoWrap : cptr.toNat + certDer.length < 2 ^ 64)
    (hcptrEq : cptr = msgPtr + BitVec.ofNat 64 (off + 3))
    (hslice : (msg.drop (off + 3)).take certDer.length = certDer)
    (hfit : off + 3 + certDer.length ≤ msg.length) (hmsgMax : msg.length < 2 ^ 64)
    (hcurPkL : curPk.length = 32)
    (hmO : (Eq (curPk.At curPtr) ⋆ region nxtPtr 32 ⋆
      Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mO)
    (hbrO : BytesReadable ro mO msgPtr msg)
    (hmsgRam : ∀ mr, R mr → ∃ R', (Eq (msg.At msgPtr) ⋆ R') mr)
    (hJv : ∀ ok mV,
      (match Spec.Crypto.X509.X509.verifyEd25519CertDepth certDer curPk mode depth with
      | some nextPk =>
        ok = 1#32 ∧ nextPk.length = 32 ∧
        (Eq (curPk.At curPtr) ⋆ Eq (nextPk.At nxtPtr) ⋆
          Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mV
      | none =>
        ok = 0#32 ∧
        (Eq (curPk.At curPtr) ⋆ region nxtPtr 32 ⋆
          Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mV) →
      Jv (ok, ()) mV) :
    x509VerifyEd25519CoreSpec ro mode depth cptr clen curPtr nxtPtr mO Jv := by
  dsimp only [x509VerifyEd25519CoreSpec]
  rw [ite_eq_right (by simp [hcurNe0, hnxtNe0, hcptrNe0])]
  refine ⟨hnrO, certDer, hclenNat, hcptrNoWrap, ?_⟩
  cases hex : Spec.Crypto.X509.X509.extractEd25519CertFull certDer mode depth with
  | none =>
    have hvN : Spec.Crypto.X509.X509.verifyEd25519CertDepth certDer curPk mode depth = none := by
      unfold Spec.Crypto.X509.X509.verifyEd25519CertDepth; rw [hex]
    refine ⟨?_, hJv 0#32 mO (by rw [hvN]; exact ⟨rfl, hmO⟩)⟩
    rw [hcptrEq, ← hslice]; exact bytesReadable_subslice hbrO hfit hmsgMax
  | some ext =>
    refine ⟨curPk, Eq (curPk.At curPtr) ⋆ (Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R),
      hcurPkL, by fperm hmO, ?_, fun mr hmr => ⟨_, hmr⟩, ?_⟩
    · rw [hcptrEq, ← hslice]; exact ram_subslice_3 hfit hmsgMax hmsgRam
    · cases hv : Spec.Crypto.X509.X509.verifyEd25519CertDepth certDer curPk mode depth with
      | some pub32 =>
        intro mV hmV
        exact hJv 1#32 mV
          (by rw [hv]; exact ⟨rfl, verifyEd25519CertDepth_pub_length hv, by fperm hmV⟩)
      | none =>
        intro mV hmV
        exact hJv 0#32 mV (by
          rw [hv]
          exact ⟨rfl, by
            have hreg := eq_At_to_region_sep (n := 32) List.length_replicate hmV
            fperm hreg⟩)

private theorem verify_peer_cert_err_zeroize_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {hsPtr curPtr nxtPtr moPtr mlPtr msPtr : BitVec 64} {m0 mA : Mem 64}
    {hs : SSL_HANDSHAKE} {curPk : List UInt8} {al : UInt8} {R : Mem 64 → Prop}
    {Q' : Post [i32]} {X' : XPost} {a1 : Arg Val i64} {kEnd : Expr Val Cont [i32]}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (hcurPkL : curPk.length = 32)
    (ha1 : a1.val = curPtr)
    (hmA : (region moPtr 8 ⋆ region mlPtr 8 ⋆ region msPtr 8 ⋆ region nxtPtr 32 ⋆
      Eq (curPk.At curPtr) ⋆
      Eq ((((hs.set_cert_verified 0#8).set_last_alert 50#32).set_last_alert
        (BitVec.ofNat 32 al.toNat)).At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mA)
    (hkEnd : ∀ mZ3, (region msPtr 8 ⋆ region mlPtr 8 ⋆ region moPtr 8 ⋆ region nxtPtr 32 ⋆
      region curPtr 32 ⋆
      Eq ((((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
        (BitVec.ofNat 32 al.toNat)).At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mZ3 →
      wpRoInd ro Γ Ψ Q' X' kEnd mZ3) :
    wpRoInd ro Γ Ψ Q' X'
      (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := []) (a1, Arg.imm 32#64, ()) fun _ =>
        .let_ (Op.mk (.sext 32 64) (Arg.imm 0#32, ())) fun p2 =>
          .let_ (Op.mk (.add i64) (Arg.var nxtPtr, Arg.var p2.1, ())) fun p3 =>
            .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
              (Arg.var p3.1, Arg.imm 32#64, ()) fun _ =>
              .let_ (Op.mk (.add i64) (Arg.var hsPtr, Arg.imm 2200#64, ())) fun p4 =>
                .let_ (Op.mk (.sext 32 64) (Arg.imm 0#32, ())) fun p5 =>
                  .let_ (Op.mk (.add i64) (Arg.var p4.1, Arg.var p5.1, ())) fun p6 =>
                    .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                      (Arg.var p6.1, Arg.imm 32#64, ()) fun _ => kEnd) mA := by
  refine call_stack_zero32 hZero (p := curPtr)
    (eq_At_to_region_sep hcurPkL (by fperm hmA)) ha1 rfl fun mZ1 hmZ1 => ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      refine call_stack_zero32 hZero (p := nxtPtr) (by fperm hmZ1)
        (by simp [Arg.val]) rfl fun mZ2 hmZ2 => ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine call_hs_zero_peer_pubkey hZero
            (hs := ((hs.set_cert_verified 0#8).set_last_alert 50#32).set_last_alert
              (BitVec.ofNat 32 al.toNat))
            (by fperm hmZ2) (by simp [Arg.val]) rfl fun mZ3 hmZ3 => ?_
          rw [hs1_alert_zero_peer_eq] at hmZ3
          exact hkEnd mZ3 (by fperm hmZ3)

private theorem verify_peer_cert_reclaim5 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {hsPtr curPtr nxtPtr moPtr mlPtr msPtr : BitVec 64} {m0 mZ3 : Mem 64}
    {hs : SSL_HANDSHAKE} {al : UInt8} {R : Mem 64 → Prop}
    {Q : Post [i32]} {X : XPost} {Q' : Post [i32]} {X' : XPost}
    {done1 done2 done3 done4 done5 : Cont [i32]}
    (hdone1 : ∀ res mo, (∃ m', (Eq m' ⋆ region curPtr 32) mo ∧
      wpRoInd ro Γ Ψ Q X ((fun p => Expr.ret (Arg.var p.1, ())) res) m') → done1 res mo)
    (hdone2 : ∀ res mo, (∃ m', (Eq m' ⋆ region nxtPtr 32) mo ∧
      wpRoInd ro Γ Ψ (fun r mo' => ∃ m'', (Eq m'' ⋆ region curPtr 32) mo' ∧ Q r m'')
        (fun f cs xs => X f cs xs ⋆ region curPtr 32)
        ((fun p => Expr.jump done1 (Arg.var p.1, ())) res) m') → done2 res mo)
    (hdone3 : ∀ res mo, (∃ m', (Eq m' ⋆ region moPtr 8) mo ∧
      wpRoInd ro Γ Ψ
        (fun r mo' => ∃ m'', (Eq m'' ⋆ region nxtPtr 32) mo' ∧
          ∃ m''', (Eq m''' ⋆ region curPtr 32) m'' ∧ Q r m''')
        (fun f cs xs => X f cs xs ⋆ region curPtr 32 ⋆ region nxtPtr 32)
        ((fun p => Expr.jump done2 (Arg.var p.1, ())) res) m') → done3 res mo)
    (hdone4 : ∀ res mo, (∃ m', (Eq m' ⋆ region mlPtr 8) mo ∧
      wpRoInd ro Γ Ψ
        (fun r mo' => ∃ m'', (Eq m'' ⋆ region moPtr 8) mo' ∧
          (fun r mo'' => ∃ m''', (Eq m''' ⋆ region nxtPtr 32) mo'' ∧
            ∃ m'''', (Eq m'''' ⋆ region curPtr 32) m''' ∧ Q r m'''') r m'')
        (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region curPtr 32 ⋆ region nxtPtr 32) f cs xs ⋆
          region moPtr 8)
        ((fun p => Expr.jump done3 (Arg.var p.1, ())) res) m') → done4 res mo)
    (hdone5 : ∀ res mo, (∃ m', (Eq m' ⋆ region msPtr 8) mo ∧
      wpRoInd ro Γ Ψ
        (fun r mo' => ∃ m'', (Eq m'' ⋆ region mlPtr 8) mo' ∧
          (fun r mo'' => ∃ m''', (Eq m''' ⋆ region moPtr 8) mo'' ∧
            (fun r mo''' => ∃ m'''', (Eq m'''' ⋆ region nxtPtr 32) mo''' ∧
              ∃ m''''', (Eq m''''' ⋆ region curPtr 32) m'''' ∧ Q r m''''') r m''') r m'')
        (fun f cs xs =>
          (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region curPtr 32 ⋆ region nxtPtr 32) f cs xs ⋆
            region moPtr 8) f cs xs ⋆ region mlPtr 8)
        ((fun p => Expr.jump done4 (Arg.var p.1, ())) res) m') → done5 res mo)
    (hmZ3 : (region msPtr 8 ⋆ region mlPtr 8 ⋆ region moPtr 8 ⋆ region nxtPtr 32 ⋆
      region curPtr 32 ⋆
      Eq ((((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
        (BitVec.ofNat 32 al.toNat)).At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mZ3)
    (hQe : ∀ m', (Eq ((((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
        (BitVec.ofNat 32 al.toNat)).At hsPtr) ⋆ R) m' → Q (0#32, ()) m') :
    wpRoInd ro Γ Ψ Q' X' (.jump done5 (Arg.imm 0#32, ())) mZ3 := by
  obtain ⟨m1r, h1r, m2r, h2r, m3r, h3r, m4r, h4r, m5r, h5r, hQ5⟩ := reclaim5_err hmZ3 hQe
  exact hdone5 (0#32, ()) mZ3 ⟨m1r, h1r, hdone4 (0#32, ()) m1r ⟨m2r, h2r,
    hdone3 (0#32, ()) m2r ⟨m3r, h3r, hdone2 (0#32, ()) m3r ⟨m4r, h4r,
      hdone1 (0#32, ()) m4r ⟨m5r, h5r, hQ5⟩⟩⟩⟩⟩

/-! ## 3. Branch A: Parse-Failure Paths (`parseCertMsgBody msg = .error alert`) -/

private theorem verify_peer_cert_parse_fail_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hU24 : Γ.Has "hs_read_u24" (hsReadU24Spec ro))
    {hsPtr msgPtr len : BitVec 64} {hs : SSL_HANDSHAKE} {msg : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost} {alert : UInt8}
    (hhsNe : hsPtr ≠ 0#64) (hlenGe : 10 ≤ len.toNat) (hmsgNe : msgPtr ≠ 0#64)
    (hmsgL : msg.length = len.toNat) (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hfr : Spec.Ssl.SslX509.X509FrameBytesReadable ro m R msgPtr msg)
    (hparse : parseCertMsgBody msg = .error alert)
    (hQ : ∀ m', (Eq (((hs.set_cert_verified 0#8).set_last_alert
        (BitVec.ofNat 32 alert.toNat)).At hsPtr) ⋆ R) m' → Q (0#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body (hsPtr, msgPtr, len, ()) m Q X := by
  have hmsgMax : msg.length < 2 ^ 64 := hmsgL ▸ len.isLt
  have hUlt10F : BitVec.ult len 10#64 = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  obtain ⟨hmMeta, hHsRo⟩ := sep_hs_to_RWithMeta (ro := ro) hm
  clear hm
  let hs1 := (hs.set_cert_verified 0#8).set_last_alert 50#32
  unfold Func.wpRoInd bssl_x509_verify_peer_cert_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1Meta
      have hm1Plain : (Eq (hs1.At hsPtr) ⋆ R) m1 := sep_mono_r (fun _ h => h.1) hm1Meta
      have hbr1 : BytesReadable ro m1 msgPtr msg := by
        rcases hfr with hR | ⟨hmd, R_ro, hro⟩
        · exact bytesReadable_of_x509Frame hm1Plain (Or.inl hR)
        · exact Or.inr ⟨ro_disj_of_RWithMeta hHsRo hm1Meta hmd, R_ro, hro⟩
      have hl0 : loadVal (roLoadMem ro.mem m1) i8 msgPtr = some (msg.getD 0 0).toBitVec := by
        have h0 : 0 < msg.length := by omega
        have h := load_byte_of_bytesReadable hbr1 h0 hmsgMax
        simpa [List.getD, List.getElem?_eq_getElem h0, BitVec.add_zero] using h
      refine ⟨(msg.getD 0 0).toBitVec, by simpa [bv64_signExtend_zero, BitVec.add_zero] using hl0,
        ?_⟩
      by_cases hctx : msg.getD 0 0 = 0
      · have hctx0 : BitVec.setWidth 64 (msg.getD 0 0).toBitVec = 0#64 := by rw [hctx]; rfl
        have h13 : ¬ (len.toNat < 4) := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine call_hs_read_u24 hU24 hbr1 (off := 1) (by omega) hmsgMax
              (by simp [Arg.val]) ?_
            obtain ⟨heNat, heLt⟩ := bv64_zext32_u24_lt msg 1
            by_cases hbadHdr : 4 + hsReadU24Nat msg 1 ≠ msg.length ∨ hsReadU24Nat msg 1 < 5
            · have halEq : alert = sslAdDecodeError := by
                unfold parseCertMsgBody at hparse
                rw [ite_eq_right (by omega : ¬ msg.length < 10),
                  ite_eq_right (by rw [hctx]; decide : ¬ (msg.getD 0 0 != 0) = true)] at hparse
                dsimp only at hparse
                rw [ite_eq_left hbadHdr] at hparse
                exact (Except.error.inj hparse).symm
              have hq1 : Q (0#32, ()) m1 :=
                hQ m1 (by subst halEq; exact hm1Plain)
              have hbadBv : (4#64 + BitVec.setWidth 64 (hsReadU24At msg 1) ≠ len) ∨
                  BitVec.ult (BitVec.setWidth 64 (hsReadU24At msg 1)) 5#64 = true := by
                rcases hbadHdr with hne | hlt5
                · left; intro heq
                  have ht := congrArg BitVec.toNat heq
                  rw [BitVec.toNat_add, heNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : 4 + hsReadU24Nat msg 1 < 2 ^ 64)] at ht
                  omega
                · right
                  simp only [BitVec.ult, heNat, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
              sym => fsteps_nogrp; all_goals tactic =>
                first | exact hq1 | omega | exact absurd ‹_› ‹_›
            · simp only [not_or, Classical.not_not] at hbadHdr
              obtain ⟨hsumEq, hge5⟩ := hbadHdr
              have hpe : parseCertEntriesAux msg.length msg 4 [] = .error alert := by
                unfold parseCertMsgBody at hparse
                rw [ite_eq_right (by omega : ¬ msg.length < 10),
                  ite_eq_right (by rw [hctx]; decide : ¬ (msg.getD 0 0 != 0) = true)] at hparse
                dsimp only at hparse
                rwa [ite_eq_right (by omega)] at hparse
              have hlenSmall : msg.length < 4 + 2 ^ 24 := by omega
              have hposEq : (1#64 + 3#64) + BitVec.setWidth 64 (hsReadU24At msg 1) = len := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, heNat, show (1#64 + 3#64 : BitVec 64).toNat = 4 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
                omega
              have hult5F : BitVec.ult (BitVec.setWidth 64 (hsReadU24At msg 1)) 5#64 = false := by
                simp only [BitVec.ult, heNat, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  let InvScan : Tup Val [i64, i64] → Mem 64 → Prop := fun (sc, cnt, ()) mS =>
                    ∃ acc : List (List UInt8),
                      sc.toNat ≤ msg.length ∧ cnt.toNat = acc.length ∧
                      acc.length ≤ sc.toNat ∧ mS = m1 ∧
                      parseCertEntriesAux (msg.length - sc.toNat) msg sc.toNat acc = .error alert
                  refine wpRoInd_loop_inv InvScan (fun (sc, _, ()) _ => msg.length - sc.toNat)
                    (fun J hJ => ?_) (fun J (sc, cnt, ()) mS hInv hIH => ?_)
                  · sym => fsteps; tactic =>
                      have h4 : ((1 : BitVec 64) + (3 : BitVec 64)).toNat = 4 := rfl
                      refine ⟨[], by rw [h4]; omega, rfl, Nat.zero_le _, rfl, ?_⟩
                      rw [h4, parseCertEntriesAux_fuel_irrel msg (msg.length - 4) 4 []
                        (msg.length - 4) msg.length rfl (Nat.le_refl _) (Nat.sub_le _ _)]
                      exact hpe
                  · rcases hInv with ⟨acc, hscLe, hcntEq, haccLe, rfl, hparseEq⟩
                    dsimp only [Blocks.get_here]
                    by_cases hlt : sc.toNat < msg.length
                    · have hfuelEq : msg.length - sc.toNat = (msg.length - sc.toNat - 1) + 1 := by
                        omega
                      rw [hfuelEq] at hparseEq
                      simp only [parseCertEntriesAux, show ¬ (sc.toNat ≥ msg.length) by omega,
                        ↓reduceIte] at hparseEq
                      by_cases h3 : sc.toNat + 3 > msg.length
                      · rw [ite_eq_left h3] at hparseEq
                        have halEq : alert = sslAdDecodeError := (Except.error.inj hparseEq).symm
                        have hq1 : Q (0#32, ()) m1 := hQ m1 (by subst halEq; exact hm1Plain)
                        sym => fsteps_nogrp; all_goals tactic => first | exact hq1 | omega
                      · rw [ite_eq_right h3] at hparseEq
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine call_hs_read_u24 hU24 hbr1 (off := sc.toNat) (by omega) hmsgMax
                              (by simp [Arg.val]) ?_
                            obtain ⟨hclNat, hclLt⟩ := bv64_zext32_u24_lt msg sc.toNat
                            by_cases hclBad : hsReadU24Nat msg sc.toNat = 0 ∨
                                sc.toNat + 3 + hsReadU24Nat msg sc.toNat + 2 > msg.length
                            · rw [ite_eq_left hclBad] at hparseEq
                              have halEq : alert = sslAdDecodeError :=
                                (Except.error.inj hparseEq).symm
                              have hq1 : Q (0#32, ()) m1 := hQ m1 (by subst halEq; exact hm1Plain)
                              sym => fsteps_nogrp; all_goals tactic => first | exact hq1 | omega
                            · rw [ite_eq_right hclBad] at hparseEq
                              simp only [not_or] at hclBad
                              obtain ⟨hclNe0, hclFit⟩ := hclBad
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hscan2 : (sc + 3#64 + BitVec.setWidth 64
                                      (hsReadU24At msg sc.toNat)) =
                                      BitVec.ofNat 64 (sc.toNat + 3 + hsReadU24Nat msg sc.toNat)
                                      := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [BitVec.toNat_add, BitVec.toNat_add, hclNat,
                                      show (3#64 : BitVec 64).toNat = 3 from rfl,
                                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                  refine call_hs_read_u16 hU16 hbr1
                                    (off := sc.toNat + 3 + hsReadU24Nat msg sc.toNat)
                                    (by omega) hmsgMax (by simp [Arg.val, hscan2]) ?_
                                  obtain ⟨helNat, helLt⟩ :=
                                    bv64_zext16_u16_lt msg
                                      (sc.toNat + 3 + hsReadU24Nat msg sc.toNat)
                                  by_cases helOob : sc.toNat + 3 + hsReadU24Nat msg sc.toNat + 2 +
                                      hsReadU16Nat msg (sc.toNat + 3 + hsReadU24Nat msg sc.toNat)
                                        > msg.length
                                  · rw [ite_eq_left helOob] at hparseEq
                                    have halEq : alert = sslAdDecodeError :=
                                      (Except.error.inj hparseEq).symm
                                    have hq1 : Q (0#32, ()) m1 :=
                                      hQ m1 (by subst halEq; exact hm1Plain)
                                    sym => fsteps_nogrp; all_goals tactic =>
                                      first | exact hq1 | omega
                                  · rw [ite_eq_right helOob] at hparseEq
                                    by_cases helNz :
                                        hsReadU16Nat msg
                                          (sc.toNat + 3 + hsReadU24Nat msg sc.toNat) ≠ 0
                                    · rw [ite_eq_left (bne_iff_ne.mpr helNz)] at hparseEq
                                      let ep := sc.toNat + 3 + hsReadU24Nat msg sc.toNat + 2
                                      let eend := ep + hsReadU16Nat msg
                                        (sc.toNat + 3 + hsReadU24Nat msg sc.toNat)
                                      by_cases hep4 : ep + 4 > eend
                                      · rw [ite_eq_left hep4] at hparseEq
                                        have halEq : alert = sslAdDecodeError :=
                                          (Except.error.inj hparseEq).symm
                                        have hq1 : Q (0#32, ()) m1 :=
                                          hQ m1 (by subst halEq; exact hm1Plain)
                                        sym => fsteps_nogrp; all_goals tactic =>
                                          first | exact hq1 | omega
                                      · rw [ite_eq_right hep4] at hparseEq
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            have hep2 : msgPtr + (sc + 3#64 + BitVec.setWidth 64
                                                (hsReadU24At msg sc.toNat) + 2#64) + 2#64 =
                                                msgPtr + BitVec.ofNat 64 (ep + 2) := by
                                              rw [BitVec.add_assoc, hscan2]
                                              congr 1; apply BitVec.eq_of_toNat_eq
                                              dsimp only [ep]
                                              rw [BitVec.toNat_add, BitVec.toNat_add,
                                                BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                                BitVec.toNat_ofNat]
                                              omega
                                            refine call_hs_read_u16 hU16 hbr1 (off := ep + 2)
                                              (by omega) hmsgMax (by simp [Arg.val, hep2]) ?_
                                            obtain ⟨hexlNat, hexlLt⟩ :=
                                              bv64_zext16_u16_lt msg (ep + 2)
                                            have h24 : (hsReadU24At msg sc.toNat).toNat =
                                                hsReadU24Nat msg sc.toNat :=
                                              hsReadU24Bv_toNat _ _ _
                                            have h16a : (hsReadU16At msg (sc.toNat + 3 +
                                                hsReadU24Nat msg sc.toNat)).toNat =
                                                hsReadU16Nat msg (sc.toNat + 3 +
                                                  hsReadU24Nat msg sc.toNat) :=
                                              hsReadU16Bv_toNat _ _
                                            have h16b : (hsReadU16At msg (ep + 2)).toNat =
                                                hsReadU16Nat msg (ep + 2) :=
                                              hsReadU16Bv_toNat _ _
                                            by_cases hexlOob : ep + 4 + hsReadU16Nat msg (ep + 2)
                                                > eend
                                            · rw [ite_eq_left hexlOob] at hparseEq
                                              have halEq : alert = sslAdDecodeError :=
                                                (Except.error.inj hparseEq).symm
                                              have hq1 : Q (0#32, ()) m1 :=
                                                hQ m1 (by subst halEq; exact hm1Plain)
                                              sym => fsteps_nogrp; all_goals tactic =>
                                                first
                                                | exact hq1
                                                | (simp only [
                                                    show (2 : BitVec 64).toNat = 2 from rfl,
                                                    show (3 : BitVec 64).toNat = 3 from rfl,
                                                    show (4 : BitVec 64).toNat = 4 from rfl,
                                                    h24, h16a, h16b] at *; omega)
                                            · rw [ite_eq_right hexlOob] at hparseEq
                                              have halEq : alert = sslAdUnsupportedExtension :=
                                                (Except.error.inj hparseEq).symm
                                              subst halEq
                                              sym => fsteps_nogrp; all_goals tactic =>
                                                first
                                                | exact sep_mono_r
                                                    (fun _ (h : RWithMeta ro hsPtr m R _) => h.1)
                                                    (by assumption)
                                                | (apply hQ
                                                   exact sep_mono_r
                                                     (fun _ (h : RWithMeta ro hsPtr m R _) => h.1)
                                                     (by assumption))
                                                | (simp only [
                                                    show (2 : BitVec 64).toNat = 2 from rfl,
                                                    show (3 : BitVec 64).toNat = 3 from rfl,
                                                    show (4 : BitVec 64).toNat = 4 from rfl,
                                                    h24, h16a, h16b] at *; omega)
                                    · have hel0 : hsReadU16Nat msg
                                          (sc.toNat + 3 + hsReadU24Nat msg sc.toNat) = 0 :=
                                        Classical.not_not.mp helNz
                                      rw [ite_eq_right (by simp [hel0] :
                                        ¬ (hsReadU16Nat msg
                                            (sc.toNat + 3 + hsReadU24Nat msg sc.toNat) != 0) =
                                          true)] at hparseEq
                                      have hhelBv : BitVec.setWidth 64 (hsReadU16At msg
                                          (sc.toNat + 3 + hsReadU24Nat msg sc.toNat)) = 0#64 := by
                                        apply BitVec.eq_of_toNat_eq; rw [helNat, hel0]; rfl
                                      have hscNextNat : (sc + 3 +
                                          BitVec.setWidth 64 (hsReadU24At msg sc.toNat) +
                                          2 + BitVec.setWidth 64 (hsReadU16At msg
                                            (sc.toNat + 3 + hsReadU24Nat msg sc.toNat))).toNat =
                                          sc.toNat + 3 + hsReadU24Nat msg sc.toNat + 2 := by
                                        rw [show sc + (3 : BitVec 64) +
                                            BitVec.setWidth 64 (hsReadU24At msg sc.toNat) =
                                            sc + 3#64 + BitVec.setWidth 64
                                              (hsReadU24At msg sc.toNat) from rfl,
                                          hscan2, hhelBv, BitVec.add_zero, BitVec.toNat_add,
                                          BitVec.toNat_ofNat,
                                          show (2 : BitVec 64).toNat = 2 from rfl,
                                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                      have hcntNextNat : (cnt + (1 : BitVec 64)).toNat =
                                          acc.length + 1 := by
                                        rw [BitVec.toNat_add, hcntEq,
                                          show (1 : BitVec 64).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by omega)]
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => omega
                                        · tactic =>
                                            refine ⟨(msg.drop (sc.toNat + 3)).take
                                                (hsReadU24Nat msg sc.toNat) :: acc,
                                              by omega, hcntNextNat,
                                              by simp only [List.length_cons]; omega, rfl, ?_⟩
                                            rw [hscNextNat,
                                              parseCertEntriesAux_fuel_irrel msg
                                                (msg.length -
                                                  (sc.toNat + 3 + hsReadU24Nat msg sc.toNat + 2))
                                                (sc.toNat + 3 + hsReadU24Nat msg sc.toNat + 2) _
                                                _ (msg.length - sc.toNat - 1) rfl (Nat.le_refl _)
                                                (by omega)]
                                            exact hparseEq
                    · have hscEq : sc.toNat = msg.length := by omega
                      rw [hscEq, Nat.sub_self] at hparseEq
                      simp only [parseCertEntriesAux] at hparseEq
                      have hcntBad : ¬ (1 ≤ acc.length ∧ acc.length ≤ 16) := by
                        intro hok
                        rw [ite_eq_left ⟨trivial, hok.1, hok.2⟩] at hparseEq; contradiction
                      rw [ite_eq_right (by omega)] at hparseEq
                      have halEq : alert = sslAdDecodeError := (Except.error.inj hparseEq).symm
                      have hq1 : Q (0#32, ()) m1 := hQ m1 (by subst halEq; exact hm1Plain)
                      sym => fsteps_nogrp; all_goals tactic => first | exact hq1 | omega
      · have halEq : alert = sslAdDecodeError := by
          unfold parseCertMsgBody at hparse
          rw [ite_eq_right (by omega : ¬ msg.length < 10),
            ite_eq_left (bne_iff_ne.mpr hctx)] at hparse
          exact (Except.error.inj hparse).symm
        have hq1 : Q (0#32, ()) m1 := hQ m1 (by subst halEq; exact hm1Plain)
        have hctxNe : BitVec.setWidth 64 (msg.getD 0 0).toBitVec ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_zext_toNat (by decide : 8 ≤ 64)] at this
          exact hctx (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this))
        sym => fsteps_nogrp; tactic => exact hq1

/-! ## 4. Branch B: Valid-Parse Scan, No-Root Wipe, & Depth-Aware Chain Verification -/

private theorem stack2_merge_cur_nxt {ro : RoState} {hsPtr curPtr nxtPtr : BitVec 64}
    {m0 m1 mAll1 mC0 mAll2 mN0 : Mem 64} {hs1 : SSL_HANDSHAKE} {R : Mem 64 → Prop}
    {curBs pkC0 nxtBs pkN0 : List UInt8}
    (hnr1 : sslX509NullReserved ro m1) (hcurL : curBs.length = 32) (hnxtL : nxtBs.length = 32)
    (hpkC : pkC0.length = 32) (hpkN : pkN0.length = 32)
    (hcurRo : (curBs.At curPtr).inter ro.mem = ∅) (hnxtRo : (nxtBs.At nxtPtr).inter ro.mem = ∅)
    (hm1Meta : (Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) m1)
    (hmCurAll : (Eq m1 ⋆ bytes curPtr curBs) mAll1) (hmC0 : (Eq m1 ⋆ bytes curPtr pkC0) mC0)
    (hmNxtAll : (Eq mC0 ⋆ bytes nxtPtr nxtBs) mAll2) (hmN0 : (Eq mC0 ⋆ bytes nxtPtr pkN0) mN0) :
    curPtr ≠ 0#64 ∧ nxtPtr ≠ 0#64 ∧
      (region curPtr 32 ⋆ region nxtPtr 32 ⋆ Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mN0 := by
  have hcurNe0 := stackalloc_ptr_ne_zero (by omega) hnr1 hcurRo hmCurAll
  have hnrC0 := nullReserved_of_sep_eq_l hnr1 hmC0
  have hnxtNe0 := stackalloc_ptr_ne_zero (by omega) hnrC0 hnxtRo hmNxtAll
  have h1 : (Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R ⋆ Eq (pkC0.At curPtr)) mC0 := by
    have := sep_eq_m_elim hm1Meta hmC0; fperm this
  have h2 : (Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R ⋆ Eq (pkC0.At curPtr) ⋆
      Eq (pkN0.At nxtPtr)) mN0 := by
    have := sep_eq_m_elim h1 hmN0; fperm this
  have h3 := eq_At_to_region_sep (n := 32) hpkC (by fperm h2)
  have h4 := eq_At_to_region_sep (n := 32) hpkN (by fperm h3)
  exact ⟨hcurNe0, hnxtNe0, by fperm h4⟩

private theorem stack3_merge_meta {ro : RoState}
    {hsPtr curPtr nxtPtr moPtr mlPtr msPtr : BitVec 64}
    {m0 mV mA1 mE1 mA2 mE2 mA3 mE3 : Mem 64} {hs1 : SSL_HANDSHAKE} {curPk : List UInt8}
    {R : Mem 64 → Prop} {moBs pkE1 mlBs pkE2 msBs pkE3 : List UInt8}
    (hnrV : sslX509NullReserved ro mV)
    (hmoL : moBs.length = 8) (hmlL : mlBs.length = 8) (hmsL : msBs.length = 8)
    (hpk1 : pkE1.length = 8) (hpk2 : pkE2.length = 8) (hpk3 : pkE3.length = 8)
    (hmoRo : (moBs.At moPtr).inter ro.mem = ∅) (hmlRo : (mlBs.At mlPtr).inter ro.mem = ∅)
    (hmsRo : (msBs.At msPtr).inter ro.mem = ∅)
    (hmV : (Eq (curPk.At curPtr) ⋆ region nxtPtr 32 ⋆
      Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mV)
    (hmMoAll : (Eq mV ⋆ bytes moPtr moBs) mA1) (hmE1 : (Eq mV ⋆ bytes moPtr pkE1) mE1)
    (hmMlAll : (Eq mE1 ⋆ bytes mlPtr mlBs) mA2) (hmE2 : (Eq mE1 ⋆ bytes mlPtr pkE2) mE2)
    (hmMsAll : (Eq mE2 ⋆ bytes msPtr msBs) mA3) (hmE3 : (Eq mE2 ⋆ bytes msPtr pkE3) mE3) :
    moPtr ≠ 0#64 ∧ mlPtr ≠ 0#64 ∧ msPtr ≠ 0#64 ∧ x509NullReserved ro mE3 ∧
      (region moPtr 8 ⋆ region mlPtr 8 ⋆ region msPtr 8 ⋆ region nxtPtr 32 ⋆
        Eq (curPk.At curPtr) ⋆ Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mE3 := by
  have hmoNe := stackalloc_ptr_ne_zero (by omega) hnrV hmoRo hmMoAll
  have hnrE1 := nullReserved_of_sep_eq_l hnrV hmE1
  have hmlNe := stackalloc_ptr_ne_zero (by omega) hnrE1 hmlRo hmMlAll
  have hnrE2 := nullReserved_of_sep_eq_l hnrE1 hmE2
  have hmsNe := stackalloc_ptr_ne_zero (by omega) hnrE2 hmsRo hmMsAll
  have hnrE3 : x509NullReserved ro mE3 := nullReserved_of_sep_eq_l hnrE2 hmE3
  have s1 := sep_eq_m_elim hmV hmE1
  have s2 := sep_eq_m_elim s1 hmE2
  have s3 := sep_eq_m_elim s2 hmE3
  have r1 := eq_At_to_region_sep (n := 8) hpk1 (by fperm s3)
  have r2 := eq_At_to_region_sep (n := 8) hpk2 (by fperm r1)
  have r3 := eq_At_to_region_sep (n := 8) hpk3 (by fperm r2)
  exact ⟨hmoNe, hmlNe, hmsNe, hnrE3, by fperm r3⟩

private theorem extract_some_to_regions {ro : RoState}
    {hsPtr curPtr nxtPtr moPtr mlPtr msPtr : BitVec 64} {m0 mE4 : Mem 64}
    {hs1 : SSL_HANDSHAKE} {curPk certDer : List UInt8} {R : Mem 64 → Prop}
    {ext : ExtractedEd25519Cert}
    (hex2 : Spec.Crypto.X509.X509.extractEd25519CertFull certDer 2 0 = some ext)
    (hmE4 : (cell64 moPtr (BitVec.ofNat 64 ext.tbsOff) ⋆
      cell64 mlPtr (BitVec.ofNat 64 ext.tbsLen) ⋆
      cell64 msPtr (BitVec.ofNat 64 ext.sigOff) ⋆
      Eq (ext.pub32.At nxtPtr) ⋆
      (Eq (curPk.At curPtr) ⋆ (Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R))) mE4) :
    (region moPtr 8 ⋆ region mlPtr 8 ⋆ region msPtr 8 ⋆ region nxtPtr 32 ⋆
      Eq (curPk.At curPtr) ⋆ Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m0 R) mE4 := by
  dsimp only [cell64, cell] at hmE4
  have r1 := eq_At_to_region_sep (p := moPtr) (n := 8) (Int.toBytes_length 8 _) (by fperm hmE4)
  have r2 := eq_At_to_region_sep (p := mlPtr) (n := 8) (Int.toBytes_length 8 _) (by fperm r1)
  have r3 := eq_At_to_region_sep (p := msPtr) (n := 8) (Int.toBytes_length 8 _) (by fperm r2)
  have r4 := eq_At_to_region_sep (p := nxtPtr) (n := 32) (extractEd25519CertFull_pub_length hex2)
    (by fperm r3)
  fperm r4

private theorem seek_step_arith {msg : List UInt8} {pBv kBv : BitVec 64} {off clen : Nat}
    (hpEq : pBv.toNat = off) (hu24 : hsReadU24Nat msg off = clen)
    (hu16 : hsReadU16Nat msg (off + 3 + clen) = 0)
    (hfit : off + 3 + clen + 2 < 2 ^ 64) (hkLt : kBv.toNat + 1 < 2 ^ 64) :
    pBv + 3#64 + BitVec.setWidth 64 (hsReadU24At msg off) = BitVec.ofNat 64 (off + 3 + clen) ∧
    BitVec.setWidth 64 (hsReadU16At msg (off + 3 + clen)) = 0#64 ∧
    (pBv + (3 : BitVec 64) + BitVec.setWidth 64 (hsReadU24At msg off) + (2 : BitVec 64) +
      BitVec.setWidth 64 (hsReadU16At msg (off + 3 + clen))).toNat = off + 3 + clen + 2 ∧
    (kBv + (1 : BitVec 64)).toNat = kBv.toNat + 1 := by
  obtain ⟨hclN, _⟩ := bv64_zext32_u24_lt msg off
  obtain ⟨helN, _⟩ := bv64_zext16_u16_lt msg (off + 3 + clen)
  have h1 : pBv + 3#64 + BitVec.setWidth 64 (hsReadU24At msg off) =
      BitVec.ofNat 64 (off + 3 + clen) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hpEq, hclN, hu24,
      show (3#64 : BitVec 64).toNat = 3 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : BitVec.setWidth 64 (hsReadU16At msg (off + 3 + clen)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [helN, hu16]; rfl
  have h3 : (pBv + (3 : BitVec 64) + BitVec.setWidth 64 (hsReadU24At msg off) + (2 : BitVec 64) +
      BitVec.setWidth 64 (hsReadU16At msg (off + 3 + clen))).toNat = off + 3 + clen + 2 := by
    rw [show pBv + (3 : BitVec 64) + BitVec.setWidth 64 (hsReadU24At msg off) =
        pBv + 3#64 + BitVec.setWidth 64 (hsReadU24At msg off) from rfl,
      h1, h2, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h4 : (kBv + (1 : BitVec 64)).toNat = kBv.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, h2, h3, h4⟩

private theorem verify_target_prep {msg certDer : List UInt8} {msgPtr pBv : BitVec 64} {off : Nat}
    (hmsgNe : msgPtr ≠ 0#64) (hmsgNoWrap : msgPtr.toNat + msg.length < 2 ^ 64)
    (hpEq : pBv.toNat = off) (hu24 : hsReadU24Nat msg off = certDer.length)
    (hfit : off + 3 + certDer.length ≤ msg.length) :
    pBv = BitVec.ofNat 64 off ∧
    certDer.length = (BitVec.setWidth 64 (hsReadU24At msg off)).toNat ∧
    msgPtr + pBv + 3#64 = msgPtr + BitVec.ofNat 64 (off + 3) ∧
    msgPtr + pBv + 3#64 ≠ 0#64 ∧
    (msgPtr + pBv + 3#64).toNat + certDer.length < 2 ^ 64 := by
  have hpBv : pBv = BitVec.ofNat 64 off := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hpEq)
  have hcl : certDer.length = (BitVec.setWidth 64 (hsReadU24At msg off)).toNat := by
    rw [(bv64_zext32_u24_lt msg off).1, hu24]
  have hcEq : msgPtr + pBv + 3#64 = msgPtr + BitVec.ofNat 64 (off + 3) := by
    rw [hpBv, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcNe : msgPtr + pBv + 3#64 ≠ 0#64 := by
    rw [hcEq]; exact add_offset_ne_zero hmsgNe hmsgNoWrap (by omega)
  have hcNW : (msgPtr + pBv + 3#64).toNat + certDer.length < 2 ^ 64 := by
    rw [hcEq]; exact add_offset_no_wrap hmsgNoWrap (by omega)
  exact ⟨hpBv, hcl, hcEq, hcNe, hcNW⟩

private theorem verify_peer_cert_leaf_ca_dispatch {ro : RoState} {Γ : Env}
    (hVerLeaf : Γ.Has "bssl_x509_verify_ed25519_der" (bsslX509VerifyEd25519DerSpec ro))
    (hVerCa : Γ.Has "bssl_x509_verify_ed25519_ca_depth_der"
      (bsslX509VerifyEd25519CaDepthDerSpec ro))
    {msgPtr pBv curPtr nxtPtr clen remBv : BitVec 64} {mO : Mem 64}
    {target : Nat} {Jv : Tup Val [i32] → Mem 64 → Prop} {X' : XPost}
    (hremSucc : remBv.toNat = target + 1)
    (hcore : x509VerifyEd25519CoreSpec ro (if target == 0 then 0 else 1)
      (if target == 0 then 0 else target - 1) (msgPtr + pBv + 3#64) clen curPtr nxtPtr mO Jv) :
    (liftCmp CmpOp.eq.evalBits CmpOp.eq.evalBool i64 (remBv - (1 : BitVec 64)) (0 : BitVec 64) =
      true →
      ∃ P' X'',
        Γ "bssl_x509_verify_ed25519_der" [i64, i64, i64, i64] [i32]
          (msgPtr + pBv + 3#64, clen, curPtr + BitVec.signExtend 64 (0 : BitVec 32),
            nxtPtr + BitVec.signExtend 64 (0 : BitVec 32), ()) mO P' X'' ∧
        (∀ r m', P' r m' → Jv (r.1, ()) m') ∧
        (∀ f as xs m', X'' f as xs m' → X' f as xs m')) ∧
    (liftCmp CmpOp.eq.evalBits CmpOp.eq.evalBool i64 (remBv - (1 : BitVec 64)) (0 : BitVec 64) =
      false →
      ∃ P' X'',
        Γ "bssl_x509_verify_ed25519_ca_depth_der" [i64, i64, i64, i64, i64] [i32]
          (msgPtr + pBv + 3#64, clen, curPtr + BitVec.signExtend 64 (0 : BitVec 32),
            nxtPtr + BitVec.signExtend 64 (0 : BitVec 32),
            remBv - (1 : BitVec 64) - (1 : BitVec 64), ()) mO P' X'' ∧
        (∀ r m', P' r m' → Jv (r.1, ()) m') ∧
        (∀ f as xs m', X'' f as xs m' → X' f as xs m')) := by
  refine ⟨fun hEq => ?_, fun hNe => ?_⟩
  · have ht0 : target = 0 := by
      simp only [liftCmp, CmpOp.evalBits, decide_eq_true_eq] at hEq
      have := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl,
        show (0 : BitVec 64).toNat = 0 from rfl] at this; omega
    refine ⟨Jv, _, hVerLeaf _ _ _ _ ?_,
      fun r _ hr => by rcases r with ⟨_, ⟨⟩⟩; exact hr, fun _ _ _ _ hx => hx⟩
    dsimp only [bsslX509VerifyEd25519DerSpec]
    rw [bv64_add_sext0, bv64_add_sext0]; simpa [ht0] using hcore
  · have htNe : target ≠ 0 := by
      simp only [liftCmp, CmpOp.evalBits, decide_eq_false_iff_not] at hNe
      intro hz; apply hNe; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl,
        show (0 : BitVec 64).toNat = 0 from rfl]; omega
    have hsub2 : (remBv - (1 : BitVec 64) - (1 : BitVec 64)).toNat = target - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]; omega
    refine ⟨Jv, _, hVerCa _ _ _ _ ?_,
      fun r _ hr => by rcases r with ⟨_, ⟨⟩⟩; exact hr, fun _ _ _ _ hx => hx⟩
    dsimp only [bsslX509VerifyEd25519CaDepthDerSpec]
    rw [bv64_add_sext0, bv64_add_sext0, hsub2]; simpa [htNe] using hcore

set_option maxHeartbeats 600000 in
private theorem verify_peer_cert_ok_parse_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hU24 : Γ.Has "hs_read_u24" (hsReadU24Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hVerLeaf : Γ.Has "bssl_x509_verify_ed25519_der" (bsslX509VerifyEd25519DerSpec ro))
    (hVerCa : Γ.Has "bssl_x509_verify_ed25519_ca_depth_der"
      (bsslX509VerifyEd25519CaDepthDerSpec ro))
    (hExt : Γ.Has "bssl_x509_extract_ed25519_cert" (bsslX509ExtractEd25519CertSpec ro))
    {hsPtr msgPtr len : BitVec 64} {hs : SSL_HANDSHAKE} {msg : List UInt8}
    {entries : List (List UInt8)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hhsNe : hsPtr ≠ 0#64) (hlenGe : 10 ≤ len.toNat) (hmsgNe : msgPtr ≠ 0#64)
    (hmsgL : msg.length = len.toNat) (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hfr : Spec.Ssl.SslX509.X509FrameBytesReadable ro m R msgPtr msg)
    (hparse : parseCertMsgBody msg = .ok entries)
    (hbody : if hs.has_trusted_root = 0#8 then
        ∀ m', (Eq (((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
          48#32 |>.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
      else
        sslX509NullReserved ro m ∧
        msgPtr.toNat + msg.length < 2 ^ 64 ∧
        (∀ mr, R mr → ∃ R', (Eq (msg.At msgPtr) ⋆ R') mr) ∧
        match verifyPeerCertChainFull entries (c0ArrToByteList hs.trusted_root_pubkey) with
        | .error alert =>
          ∀ m', (Eq (((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
            (BitVec.ofNat 32 alert.toNat) |>.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
        | .ok leafPk =>
          ∀ m', (Eq (((hs.set_peer_pubkey
            (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 leafPk)).set_last_alert
            0#32).set_cert_verified 1#8 |>.At hsPtr) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body (hsPtr, msgPtr, len, ()) m Q X := by
  obtain ⟨_, hctx0Byte, hsumEq, hge5, hvalidAll, hcnt1, hcnt16⟩ := parseCertMsgBody_ok_props hparse
  have hmsgMax : msg.length < 2 ^ 64 := hmsgL ▸ len.isLt
  have hUlt10F : BitVec.ult len 10#64 = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  obtain ⟨hmMeta, hHsRo⟩ := sep_hs_to_RWithMeta (ro := ro) hm
  clear hm
  let hs1 := (hs.set_cert_verified 0#8).set_last_alert 50#32
  have hctx0 : BitVec.setWidth 64 (msg.getD 0 0).toBitVec = 0#64 := by rw [hctx0Byte]; rfl
  obtain ⟨heNat, heLt⟩ := bv64_zext32_u24_lt msg 1
  have hlenSmall : msg.length < 4 + 2 ^ 24 := by omega
  have hposEq : (1#64 + 3#64) + BitVec.setWidth 64 (hsReadU24At msg 1) = len := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, heNat, show (1#64 + 3#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hult5F : BitVec.ult (BitVec.setWidth 64 (hsReadU24At msg 1)) 5#64 = false := by
    simp only [BitVec.ult, heNat, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  unfold Func.wpRoInd bssl_x509_verify_peer_cert_body
  sym => fsteps_nogrp; ftactic =>
    rename_i m1 hm1Meta
    have hm1Plain : (Eq (hs1.At hsPtr) ⋆ R) m1 := sep_mono_r (fun _ h => h.1) hm1Meta
    have hbr1 : BytesReadable ro m1 msgPtr msg := by
      rcases hfr with hR | ⟨hmd, R_ro, hro⟩
      · exact bytesReadable_of_x509Frame hm1Plain (Or.inl hR)
      · exact Or.inr ⟨ro_disj_of_RWithMeta hHsRo hm1Meta hmd, R_ro, hro⟩
    have hl0 : loadVal (roLoadMem ro.mem m1) i8 msgPtr = some (msg.getD 0 0).toBitVec := by
      have h0 : 0 < msg.length := by omega
      have h := load_byte_of_bytesReadable hbr1 h0 hmsgMax
      simpa [List.getD, List.getElem?_eq_getElem h0, BitVec.add_zero] using h
    refine ⟨(msg.getD 0 0).toBitVec, by simpa [bv64_signExtend_zero, BitVec.add_zero] using hl0, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      refine call_hs_read_u24 hU24 hbr1 (off := 1) (by omega) hmsgMax (by simp [Arg.val]) ?_
      sym => fsteps_nogrp; ftactic =>
        let InvScan : Tup Val [i64, i64] → Mem 64 → Prop := fun (sc, cnt, ()) mS =>
          cnt.toNat ≤ entries.length ∧
          CertEntriesAt msg 4 (entries.take cnt.toNat) sc.toNat ∧
          sc.toNat ≤ msg.length ∧ mS = m1
        refine wpRoInd_loop_inv InvScan (fun (_, cnt, ()) _ => entries.length - cnt.toNat)
          (fun J hJ => ?_) (fun J (sc, cnt, ()) mS hInv hIH => ?_)
        · sym => fsteps; tactic =>
            have h4 : ((1 : BitVec 64) + (3 : BitVec 64)).toNat = 4 := rfl
            refine ⟨Nat.zero_le _, ?_, by rw [h4]; omega, rfl⟩
            rw [h4]; rfl
        · rcases hInv with ⟨hkLe, hkCert, hscLe, rfl⟩
          dsimp only [Blocks.get_here]
          by_cases hkLt : cnt.toNat < entries.length
          · obtain ⟨off, hoffCert, h3, hu24, hpos, hfit, _, hu16, hnextCert⟩ :=
              certEntriesAt_entry_at hvalidAll hkLt
            have hscEq : sc.toNat = off := certEntriesAt_end_unique hkCert hoffCert
            have hscBv : sc = BitVec.ofNat 64 off := BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hscEq)
            sym => fsteps_nogrp; ftactic =>
              refine call_hs_read_u24 hU24 hbr1 (off := off) (by omega) hmsgMax
                (by simp [Arg.val, hscBv]) ?_
              obtain ⟨hscan2, hhel0, hscNNat, hkNNat⟩ :=
                seek_step_arith (kBv := cnt) hscEq hu24 hu16 (by omega) (by omega)
              sym => fsteps_nogrp; ftactic =>
                refine call_hs_read_u16 hU16 hbr1
                  (off := off + 3 + (entries.getD cnt.toNat []).length)
                  (by omega) hmsgMax (by simp [Arg.val, hscan2]) ?_
                sym =>
                  fsteps_nogrp
                  · tactic => omega
                  · tactic =>
                      refine ⟨by omega, ?_, by omega, rfl⟩
                      rw [hkNNat, hscNNat]; exact hnextCert
          · have hkEq : cnt.toNat = entries.length := by omega
            have hscEnd : sc.toNat = msg.length :=
              certEntriesAt_end_unique (by rwa [hkEq, List.take_length] at hkCert) hvalidAll
            have hscEqLen : sc = len := BitVec.eq_of_toNat_eq (by omega)
            have hcntNe0 : cnt ≠ 0#64 := by
              intro hz; have := congrArg BitVec.toNat hz; simp at this; omega
            have hcntLe16 : ¬ (16#64 < cnt) := by
              rw [BitVec.lt_def]; change ¬ (16 < cnt.toNat); omega
            have hloadHr : loadVal (roLoadMem ro.mem m1) i8 (hsPtr + BitVec.ofInt 64 2312) =
                some hs1.has_trusted_root :=
              loadVal_bits_mem_off ro hsPtr hs1.toBytes 2752 2312 8 hs1.has_trusted_root R m1
                (SSL_HANDSHAKE.toBytes_length hs1) (by decide) (by decide)
                (SSL_HANDSHAKE.slice_has_trusted_root hs1) hm1Plain
            by_cases hnoRoot : hs.has_trusted_root = 0#8
            · rw [ite_eq_left hnoRoot] at hbody
              have hhr1 : hs1.has_trusted_root = 0#8 := hnoRoot
              sym => fsteps_nogrp; ftactic =>
                refine ⟨hs1.has_trusted_root, hloadHr, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  refine call_hs_zero_peer_pubkey hZero (hs := hs1) (R := R) hm1Plain
                    (by simp only [Arg.val, bv64_add_sext0]; rfl) rfl fun m2 hm2 => ?_
                  sym => fsteps_nogrp; tactic => assumption
            · rw [ite_eq_right hnoRoot] at hbody
              obtain ⟨hnr0, hmsgNoWrap, hmsgRam, hchain⟩ := hbody
              have hhr1 : hs1.has_trusted_root ≠ 0#8 := hnoRoot
              have hhr32 : BitVec.setWidth 32 hs1.has_trusted_root ≠ 0#32 :=
                (bv8_zext32_ne_zero _).mpr hnoRoot
              have hnr1 : sslX509NullReserved ro m1 :=
                nullReserved_of_RWithMeta_plain hnr0 hm1Meta
              have hmsgRamM : ∀ mr, RWithMeta ro hsPtr m R mr →
                  ∃ R', (Eq (msg.At msgPtr) ⋆ R') mr := fun mr hmr => hmsgRam mr hmr.1
              sym => fsteps_nogrp; ftactic =>
                refine ⟨hs1.has_trusted_root, hloadHr, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  rename_i curPtr curBs _ hcurL hcurRo _ hmCurAll _ hdone1
                    _ _ _ hpkC1 _ _ _ _ hpkC2 _ _ _ _ hpkC3 _ mC0 pkC0 _ hpkC4 hmC0
                    nxtPtr nxtBs _ hnxtL hnxtRo _ hmNxtAll _ hdone2
                    _ _ _ hpkN1 _ _ _ _ hpkN2 _ _ _ _ hpkN3 _ mN0 pkN0 _ hpkN4 hmN0
                  obtain ⟨hcurNe0, hnxtNe0, hmN0'⟩ := stack2_merge_cur_nxt hnr1 hcurL hnxtL
                    (by omega) (by omega) hcurRo hnxtRo hm1Meta hmCurAll hmC0 hmNxtAll hmN0
                  clear hmCurAll hmC0 hmNxtAll hmN0
                  refine call_copy_root_to_cur hMcpy (hsPtr := hsPtr) (curPtr := curPtr)
                    (hs := hs1) (R := region nxtPtr 32 ⋆ RWithMeta ro hsPtr m R)
                    (by fperm hmN0') (by simp [Arg.val]) (by simp [Arg.val]) rfl
                    fun mW0 hmW0 => ?_
                  let InvOut : Tup Val [i64] → Mem 64 → Prop := fun (remBv, ()) mO =>
                    ∃ (curPk : List UInt8),
                      remBv.toNat ≤ entries.length ∧ curPk.length = 32 ∧
                      (Eq (curPk.At curPtr) ⋆ region nxtPtr 32 ⋆
                        Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m R) mO ∧
                      verifyPeerCertChainAux entries entries.length remBv.toNat curPk =
                        verifyPeerCertChainFull entries (c0ArrToByteList hs.trusted_root_pubkey)
                  refine wpRoInd_loop_inv InvOut (fun (remBv, ()) _ => remBv.toNat)
                    (fun JO hJO => ?_) (fun JO (remBv, ()) mO hInvO hIHO => ?_)
                  · dsimp only [wpRoInd, vals, Arg.val]
                    refine hJO (cnt, ()) mW0 ⟨c0ArrToByteList hs.trusted_root_pubkey,
                      by omega, c0ArrToByteList_length _, by fperm hmW0, ?_⟩
                    unfold verifyPeerCertChainFull
                    rw [ite_eq_right (by
                      have : entries.isEmpty = false :=
                        List.isEmpty_eq_false_iff.mpr (by intro h; simp [h] at hcnt1)
                      simp [this, hcnt16]), hkEq]
                  · rcases hInvO with ⟨curPk, hremLe, hcurPkL, hmO, hchEq⟩
                    dsimp only [Blocks.get_here]
                    by_cases hrem0 : remBv.toNat = 0
                    · have hremZ : remBv = 0#64 := BitVec.eq_of_toNat_eq hrem0
                      rw [hrem0] at hchEq; dsimp only [verifyPeerCertChainAux] at hchEq
                      rw [← hchEq] at hchain
                      sym => fsteps_nogrp; ftactic =>
                        refine call_copy_cur_to_peer hMcpy (hsPtr := hsPtr) (curPtr := curPtr)
                          (hs := hs1) (curPk := curPk)
                          (R := region nxtPtr 32 ⋆ RWithMeta ro hsPtr m R) hcurPkL
                          (by fperm hmO) (by simp [Arg.val]) (by simp [Arg.val]) rfl
                          fun mF1 hmF1 => ?_
                        sym => fsteps_nogrp; ftactic =>
                          refine call_stack_zero32 hZero (p := curPtr)
                            (eq_At_to_region_sep hcurPkL (by fperm hmF1))
                            (by simp [Arg.val]) rfl fun mF2 hmF2 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            refine call_stack_zero32 hZero (p := nxtPtr)
                              (by fperm hmF2) (by simp [Arg.val]) rfl fun mF3 hmF3 => ?_
                            sym => fsteps_nogrp; ftactic =>
                              rename_i _ _ mF4 hmF4
                              have hmF4' : (region nxtPtr 32 ⋆ region curPtr 32 ⋆
                                  Eq ((((hs.set_peer_pubkey (c0ArrFromBytes
                                    (c0ScalarFromBytes 8) 1 32 curPk)).set_last_alert
                                    0#32).set_cert_verified 1#8).At hsPtr) ⋆
                                  RWithMeta ro hsPtr m R) mF4 := by
                                rw [← hs1_ok_eq hs]; framecalc
                              obtain ⟨mA, hmA, mB, hmB, hQok⟩ := reclaim2_ok hmF4' hchain
                              refine ⟨mA, hmA, ?_⟩
                              sym => fsteps_nogrp; ftactic =>
                                refine ⟨mB, hmB, ?_⟩
                                sym => fsteps_nogrp; tactic => exact hQok
                    · let target := remBv.toNat - 1
                      have hremSucc : remBv.toNat = target + 1 := by omega
                      have htLt : target < entries.length := by omega
                      have hbrO : BytesReadable ro mO msgPtr msg :=
                        bytesReadable_of_x509Frame
                          (by fperm hmO :
                            ((Eq (curPk.At curPtr) ⋆ region nxtPtr 32 ⋆
                              Eq (hs1.At hsPtr)) ⋆ RWithMeta ro hsPtr m R) mO)
                          (Or.inl hmsgRamM)
                      have hremPos : 0#64 < remBv := by
                        rw [BitVec.lt_def]; change 0 < remBv.toNat; omega
                      sym => fsteps_nogrp; ftactic =>
                        let InvSeek : Tup Val [i64, i64] → Mem 64 → Prop :=
                          fun (pBv, kBv, ()) mK =>
                            kBv.toNat ≤ target ∧
                            CertEntriesAt msg 4 (entries.take kBv.toNat) pBv.toNat ∧
                            pBv.toNat ≤ msg.length ∧ mK = mO
                        refine wpRoInd_loop_inv InvSeek (fun (_, kBv, ()) _ => target - kBv.toNat)
                          (fun JK hJK => ?_) (fun JK (pBv, kBv, ()) mK hInvK hIHK => ?_)
                        · sym => fsteps; tactic =>
                            have h4 : ((1 : BitVec 64) + (3 : BitVec 64)).toNat = 4 := rfl
                            refine ⟨Nat.zero_le _, ?_, by rw [h4]; omega, rfl⟩
                            rw [h4]; rfl
                        · rcases hInvK with ⟨hkLe, hkCert, hpLe, hmKEq⟩
                          subst mK
                          dsimp only [Blocks.get_here]
                          by_cases hkLt : kBv.toNat < target
                          · have hkEnt : kBv.toNat < entries.length := by omega
                            obtain ⟨off, hoffCert, _, hu24, _, hfit, _, hu16, hnextCert⟩ :=
                              certEntriesAt_entry_at hvalidAll hkEnt
                            have hpEq : pBv.toNat = off := certEntriesAt_end_unique hkCert hoffCert
                            have hpBvEq : pBv = BitVec.ofNat 64 off := BitVec.eq_of_toNat_eq (by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hpEq)
                            sym => fsteps_nogrp; ftactic =>
                              refine call_hs_read_u24 hU24 hbrO (off := off)
                                (by omega) hmsgMax (by simp [Arg.val, hpBvEq]) ?_
                              obtain ⟨hp1Eq, _, hpNextNat, hkNextNat⟩ :=
                                seek_step_arith (kBv := kBv) hpEq hu24 hu16 (by omega) (by omega)
                              sym => fsteps_nogrp; ftactic =>
                                refine call_hs_read_u16 hU16 hbrO
                                  (off := off + 3 + (entries.getD kBv.toNat []).length)
                                  (by omega) hmsgMax (by simp [Arg.val, hp1Eq]) ?_
                                sym =>
                                  fsteps_nogrp
                                  · tactic => omega
                                  · tactic =>
                                      refine ⟨by omega, ?_, by omega, rfl⟩
                                      rw [hkNextNat, hpNextNat]; exact hnextCert
                          · have hkEqT : kBv.toNat = target := by omega
                            obtain ⟨off, hoffCert, _, hu24, _, hfit, hslice, _, _⟩ :=
                              certEntriesAt_entry_at hvalidAll htLt
                            have hpEq : pBv.toNat = off :=
                              certEntriesAt_end_unique (hkEqT ▸ hkCert) hoffCert
                            let certDer := entries.getD target []
                            obtain ⟨hpBvEq, hclenNat, hcptrEq, hcptrNe0, hcptrNoWrap⟩ :=
                              verify_target_prep hmsgNe hmsgNoWrap hpEq hu24 (by omega)
                            have hnrO : x509NullReserved ro mO :=
                              nullReserved_of_RWithMeta hnr0 (by fperm hmO)
                            rw [hremSucc] at hchEq
                            dsimp only [verifyPeerCertChainAux] at hchEq
                            let mode := if target == 0 then 0 else 1
                            let depth := if target == 0 then 0 else target - 1
                            sym => fsteps_nogrp; ftactic =>
                              refine call_hs_read_u24 hU24 hbrO (off := off)
                                (by omega) hmsgMax (by simp [Arg.val, hpBvEq]) ?_
                              let okGoal : BitVec 32 → Mem 64 → Prop := fun ok mV =>
                                match Spec.Crypto.X509.X509.verifyEd25519CertDepth
                                    certDer curPk mode depth with
                                | some nextPk =>
                                  ok = 1#32 ∧ nextPk.length = 32 ∧
                                  (Eq (curPk.At curPtr) ⋆ Eq (nextPk.At nxtPtr) ⋆
                                    Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m R) mV
                                | none =>
                                  ok = 0#32 ∧
                                  (Eq (curPk.At curPtr) ⋆ region nxtPtr 32 ⋆
                                    Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m R) mV
                              dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals,
                                Arg.val, lift1, lift2, i32, i64]
                              rintro ⟨Jv, ⟨⟩⟩ ⟨hJvClose, _⟩
                              have hJv : ∀ ok mV, okGoal ok mV → Jv (ok, ()) mV := by
                                intro ok mV hOk
                                refine hJvClose (ok, ()) mV ?_
                                dsimp only [okGoal] at hOk
                                cases hv :
                                    Spec.Crypto.X509.X509.verifyEd25519CertDepth
                                      certDer curPk mode depth with
                                | some nextPk =>
                                  rw [hv] at hOk; obtain ⟨rfl, hnpL, hmV⟩ := hOk
                                  have hvCh : (if target == 0 then
                                      Spec.Crypto.X509.X509.verifyEd25519CertDepth certDer curPk 0 0
                                    else Spec.Crypto.X509.X509.verifyEd25519CertDepth
                                        certDer curPk 1 (target - 1)) = some nextPk := by
                                    by_cases ht0 : target = 0 <;> simpa [ht0, mode, depth] using hv
                                  rw [hvCh] at hchEq
                                  sym => fsteps_nogrp; ftactic =>
                                    refine call_copy_next_to_cur hMcpy (curPtr := curPtr)
                                      (nextPtr := nxtPtr) (nextPk := nextPk)
                                      (R := Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m R) hnpL
                                      (by have := eq_At_to_region_sep hcurPkL (by fperm hmV)
                                          fperm this)
                                      (by simp [Arg.val]) (by simp [Arg.val]) rfl
                                      fun mNext hmNext => ?_
                                    have htSub : (remBv - (1 : BitVec 64)).toNat = target := by
                                      rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]
                                      omega
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => omega
                                      · tactic =>
                                          refine ⟨nextPk, by omega, hnpL, by fperm hmNext, ?_⟩
                                          rw [htSub]; exact hchEq
                                | none =>
                                  rw [hv] at hOk; obtain ⟨rfl, hmV⟩ := hOk
                                  have hvCh : (if target == 0 then
                                      Spec.Crypto.X509.X509.verifyEd25519CertDepth certDer curPk 0 0
                                    else Spec.Crypto.X509.X509.verifyEd25519CertDepth
                                        certDer curPk 1 (target - 1)) = none := by
                                    by_cases ht0 : target = 0 <;> simpa [ht0, mode, depth] using hv
                                  rw [hvCh] at hchEq
                                  have hnrV : sslX509NullReserved ro mV :=
                                    nullReserved_of_RWithMeta hnr0 (by fperm hmV)
                                  sym => fsteps_nogrp; ftactic =>
                                    rename_i moPtr moBs _ hmoL hmoRo _ hmMoAll done3 hdone3 mE1 hmE1
                                      mlPtr mlBs _ hmlL hmlRo _ hmMlAll done4 hdone4 mE2 hmE2
                                      msPtr msBs _ hmsL hmsRo _ hmMsAll done5 hdone5 mE3 hmE3
                                    obtain ⟨hmoNe, hmlNe, hmsNe, hnrE3, hmE3'⟩ :=
                                      stack3_merge_meta hnrV hmoL hmlL hmsL
                                        (Int.toBytes_length 8 _) (Int.toBytes_length 8 _)
                                        (Int.toBytes_length 8 _) hmoRo hmlRo hmsRo hmV
                                        hmMoAll hmE1 hmMlAll hmE2 hmMsAll hmE3
                                    clear hmMoAll hmE1 hmMlAll hmE2 hmMsAll hmE3
                                    refine wpRoInd_call_m hExt ?_
                                    dsimp only [vals, Arg.val, bsslX509ExtractEd25519CertSpec]
                                    simp only [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64
                                        from bv64_signExtend_zero, BitVec.zero_mul, BitVec.add_zero]
                                    rw [ite_eq_right (by simp [hmoNe, hmlNe, hmsNe, hcptrNe0,
                                      hnxtNe0])]
                                    refine ⟨hnrE3, certDer, hclenNat, hcptrNoWrap, ?_⟩
                                    cases hex2 :
                                        Spec.Crypto.X509.X509.extractEd25519CertFull
                                          certDer 2 0 with
                                    | none =>
                                      dsimp only at hchEq
                                      rw [show Spec.Crypto.X509.X509.extractEd25519CertFull
                                        (entries.getD target []) 2 0 = none from hex2] at hchEq
                                      rw [← hchEq] at hchain
                                      refine ⟨?_, ?_⟩
                                      · have hbrE3 : BytesReadable ro mE3 msgPtr msg :=
                                          bytesReadable_of_x509Frame
                                            (by fperm hmE3' : (_ ⋆ RWithMeta ro hsPtr m R) mE3)
                                            (Or.inl hmsgRamM)
                                        rw [show msgPtr + pBv + (3 : BitVec 64) =
                                            msgPtr + BitVec.ofNat 64 (off + 3) from hcptrEq]
                                        dsimp only [certDer]; rw [← hslice]
                                        exact bytesReadable_subslice hbrE3 (by omega) hmsgMax
                                      · sym => fsteps_nogrp; ftactic =>
                                          rename_i _ hmAl
                                          exact verify_peer_cert_err_zeroize_wp hZero hcurPkL
                                            (by simp [Arg.val]) (by fperm hmAl)
                                            (fun _ hmZ3 => verify_peer_cert_reclaim5 hdone1 hdone2
                                              hdone3 hdone4 hdone5 hmZ3 hchain)
                                    | some ext =>
                                      dsimp only at hchEq
                                      rw [show Spec.Crypto.X509.X509.extractEd25519CertFull
                                        (entries.getD target []) 2 0 = some ext from hex2] at hchEq
                                      rw [← hchEq] at hchain
                                      refine ⟨Eq (curPk.At curPtr) ⋆
                                        (Eq (hs1.At hsPtr) ⋆ RWithMeta ro hsPtr m R),
                                        by fperm hmE3', ?_, fun mE4 hmE4 => ?_⟩
                                      · left
                                        rw [show msgPtr + pBv + (3 : BitVec 64) =
                                            msgPtr + BitVec.ofNat 64 (off + 3) from hcptrEq]
                                        dsimp only [certDer]; rw [← hslice]
                                        exact ram_subslice_3 (by omega) hmsgMax hmsgRam
                                      · have hE4 := extract_some_to_regions hex2 hmE4
                                        clear hmE4
                                        by_cases htop : target + 1 = entries.length
                                        · have hremEqCnt : remBv = cnt := by
                                            apply BitVec.eq_of_toNat_eq; omega
                                          rw [ite_eq_left (beq_iff_eq.mpr htop)] at hchain
                                          sym => fsteps_nogrp; ftactic =>
                                            rename_i _ hmAl
                                            exact verify_peer_cert_err_zeroize_wp hZero hcurPkL
                                              (by simp [Arg.val]) (by fperm hmAl)
                                              (fun _ hmZ3 => verify_peer_cert_reclaim5 hdone1 hdone2
                                                hdone3 hdone4 hdone5 hmZ3 hchain)
                                        · have hremNeCnt : remBv ≠ cnt := by
                                            intro h; have := congrArg BitVec.toNat h; omega
                                          rw [ite_eq_right (by simp [htop])] at hchain
                                          sym => fsteps_nogrp; ftactic =>
                                            rename_i _ hmAl
                                            exact verify_peer_cert_err_zeroize_wp hZero hcurPkL
                                              (by simp [Arg.val]) (by fperm hmAl)
                                              (fun _ hmZ3 => verify_peer_cert_reclaim5 hdone1 hdone2
                                                hdone3 hdone4 hdone5 hmZ3 hchain)
                              have hcore := verify_peer_cert_build_core hcurNe0 hnxtNe0 hcptrNe0
                                hnrO hclenNat hcptrNoWrap hcptrEq hslice (by omega) hmsgMax
                                hcurPkL hmO hbrO hmsgRam hJv
                              exact verify_peer_cert_leaf_ca_dispatch hVerLeaf hVerCa hremSucc
                                hcore

/-! ## 5. Top-Level Unified WP Theorem -/

/-- Unified WP soundness proof of `bssl_x509_verify_peer_cert` against
`bsslX509VerifyPeerCertSpec ro`. -/
public theorem bssl_x509_verify_peer_cert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hU24 : Γ.Has "hs_read_u24" (hsReadU24Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hVerLeaf : Γ.Has "bssl_x509_verify_ed25519_der" (bsslX509VerifyEd25519DerSpec ro))
    (hVerCa : Γ.Has "bssl_x509_verify_ed25519_ca_depth_der"
      (bsslX509VerifyEd25519CaDepthDerSpec ro))
    (hExt : Γ.Has "bssl_x509_extract_ed25519_cert" (bsslX509ExtractEd25519CertSpec ro)) :
    ∀ a m Q X, bsslX509VerifyPeerCertSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body a m Q X := by
  rintro ⟨hsPtr, msgPtr, len, ⟨⟩⟩ m Q X hpre
  dsimp only [bsslX509VerifyPeerCertSpec] at hpre
  by_cases hguard : hsPtr = 0#64 ∨ len.toNat < 10 ∨ msgPtr = 0#64
  · rw [ite_eq_left hguard] at hpre
    unfold Func.wpRoInd bssl_x509_verify_peer_cert_body
    rcases hguard with rfl | hshort | rfl
    · sym => fsteps
    · have hult : BitVec.ult len 10#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      sym => fsteps <;> tactic => first | exact hpre | exact absurd hult ‹_›
    · sym => fsteps
  · rw [ite_eq_right hguard] at hpre
    simp only [not_or] at hguard
    obtain ⟨hhsNe, hlenGe10, hmsgNe⟩ := hguard
    rcases hpre with ⟨hs, msg, R, hmsgL, hm, hfr, hbody⟩
    cases hp : parseCertMsgBody msg with
    | error alert =>
      rw [hp] at hbody
      exact verify_peer_cert_parse_fail_wp ro Γ Ψ hU16 hU24 hhsNe (by omega) hmsgNe hmsgL hm hfr
        hp hbody
    | ok entries =>
      rw [hp] at hbody
      exact verify_peer_cert_ok_parse_wp ro Γ Ψ hU16 hU24 hZero hMcpy hVerLeaf hVerCa hExt
        hhsNe (by omega) hmsgNe hmsgL hm hfr hp hbody

#assert_std3 bssl_x509_verify_peer_cert_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509

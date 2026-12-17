/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FlightHelpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_build_client_cert_verify`

Proves RFC 8446 §4.4.3 client `CertificateVerify` emission:
- Rejects null pointers (`-80`), non-Ed25519 algorithms (`-40`), and insufficient capacity (`-80`).
- Calls `bssl_tls13_cert_verify_sig_input(hs, 0, ...)` strictly with `is_server = 0` (`"TLS 1.3,
  client CertificateVerify"`, proven domain-separated from server CV in `Proofs.Ref.PskMtls`).
- Signs with real RFC 8032 `Spec.ed25519SignSpec`, scrubs stack `sig_in[146]` via
  `bssl_memzero_u8`, and emits the exact 72-byte `RfcCertificateVerify.encodeMessage` wire output.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
open scoped LeanQbe.T.FC

private theorem bt_getHash_some_md {bt : BufferedTranscript} {th : List UInt8}
    (hg : bt.getHash = some th) :
    ∃ h : Tls13Hash, bt.md? = some h ∧ th = h.hash bt.hashedMsgs ∧ th.length = h.digestLen := by
  unfold BufferedTranscript.getHash at hg
  by_cases herr : bt.err = true
  · simp [herr] at hg
  · simp only [herr, Bool.false_eq_true, ↓reduceIte] at hg
    cases hmd : bt.md? with
    | none => simp [hmd] at hg
    | some h =>
      simp [hmd] at hg
      exact ⟨h, rfl, hg.symm, hg ▸ Tls13Hash.hash_length h bt.hashedMsgs⟩

private theorem cred_seed_memReadable {cred : BSSL_CLIENT_CRED} {credPtr : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (cred.At credPtr) ⋆ F) m) :
    MemBytesReadable m (credPtr + 16#64) (c0ArrToByteList cred.priv_seed) := by
  have hsl := BSSL_CLIENT_CRED.slice_priv_seed cred
  have hsl' : (cred.toBytes.drop 16).take 32 = c0ArrToByteList cred.priv_seed := hsl
  have hlen := BSSL_CLIENT_CRED.toBytes_length cred
  have hsp1 : cred.toBytes = cred.toBytes.take 16 ++ cred.toBytes.drop 16 :=
    (List.take_append_drop 16 _).symm
  have hsp2 : cred.toBytes.drop 16 =
      (cred.toBytes.drop 16).take 32 ++ (cred.toBytes.drop 16).drop 32 :=
    (List.take_append_drop 32 _).symm
  have ht16 : (cred.toBytes.take 16).length = 16 := by simp [hlen]
  have ht32 : ((cred.toBytes.drop 16).take 32).length = 32 := by simp [hlen]
  have hAt : Eq (cred.At credPtr) =
      (Eq ((cred.toBytes.take 16).At credPtr) ⋆
        Eq ((c0ArrToByteList cred.priv_seed).At (credPtr + 16#64)) ⋆
        Eq (((cred.toBytes.drop 16).drop 32).At (credPtr + 48#64))) := by
    dsimp only [BSSL_CLIENT_CRED.At]
    have h1 := Mem.At_append_sep (cred.toBytes.take 16) (cred.toBytes.drop 16) credPtr
      (by simp [hlen])
    rw [← hsp1, ht16] at h1
    have h2 := Mem.At_append_sep ((cred.toBytes.drop 16).take 32) ((cred.toBytes.drop 16).drop 32)
      (credPtr + 16#64) (by simp [hlen])
    rw [← hsp2, ht32, hsl'] at h2
    have h48 : credPtr + 16#64 + 32#64 = credPtr + 48#64 := by bv_omega
    rw [h48] at h2
    rw [h1, h2]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hAt] at hm
  exact ⟨Eq ((cred.toBytes.take 16).At credPtr) ⋆
    Eq (((cred.toBytes.drop 16).drop 32).At (credPtr + 48#64)) ⋆ F, by fperm hm⟩

private theorem cred_seed_ne_null {ro : RoState} {cred : BSSL_CLIENT_CRED} {credPtr : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hdisj : m.inter ro.mem = ∅)
    (hm : (Eq (cred.At credPtr) ⋆ F) m) :
    credPtr + 16#64 ≠ 0#64 := by
  obtain ⟨R', hR'⟩ := cred_seed_memReadable hm
  have hreg : (region (credPtr + 16#64) 32 ⋆ R') m :=
    bytes_At_to_region (c0ArrToByteList_length cred.priv_seed) hR'
  exact region_ne_null_of_nullRo (n := 32) hNullRo (by decide) hdisj
    (sep_mono_r (fun _ _ => trivial) hreg)

private theorem sep_inter_ro_empty_cv {ro : RoState} {P Q : Mem 64 → Prop} {m : Mem 64}
    (hP : ∀ m1, P m1 → m1.inter ro.mem = ∅) (hQ : ∀ m2, Q m2 → m2.inter ro.mem = ∅)
    (hm : (P ⋆ Q) m) : m.inter ro.mem = ∅ := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, _, hm1, hm2⟩
  refine mem_inter_empty_iff.mpr fun addr haddr => ?_
  rcases mem_union_iff.mp haddr with ha | ha
  · exact mem_inter_empty_iff.mp (hP m1 hm1) addr ha
  · exact mem_inter_empty_iff.mp (hQ m2 hm2) addr ha

private theorem cv_wire_eq (sig : List UInt8) (hsigL : sig.length = 64) :
    RfcCertificateVerify.encodeMessage { algorithm := sigAlgEd25519, signature := sig } =
      [15, 0, 0, 68] ++ pmWriteU16Bytes 0x0807#16 ++ pmWriteU16Bytes 64#16 ++ sig := by
  simp only [RfcCertificateVerify.encodeMessage, RfcCertificateVerify.toHandshakeMessage,
    RfcCertificateVerify.encodeBody, HandshakeMessage.encode, HandshakeType.toUInt8,
    vecU16, encodeU16BE, encodeU24BE, sigAlgEd25519, pmWriteU16Bytes,
    List.length_append, List.length_cons, List.length_nil, hsigL, List.append_assoc]
  rfl

private theorem out72_split {p : BitVec 64} :
    region p 72 = (region p 4 ⋆ region (p + 4#64) 2 ⋆ region (p + 6#64) 2 ⋆
      region (p + 8#64) 64) := by
  have h1 : region p 72 = (region p 8 ⋆ region (p + 8#64) 64) :=
    RegionBytes.region_split_eq (by decide) (by decide)
  have h2 : region p 8 = (region p 4 ⋆ region (p + 4#64) 4) :=
    RegionBytes.region_split_eq (by decide) (by decide)
  have h3 : region (p + 4#64) 4 = (region (p + 4#64) 2 ⋆ region (p + 4#64 + 2#64) 2) :=
    RegionBytes.region_split_eq (by decide) (by decide)
  have h6 : p + 4#64 + 2#64 = p + 6#64 := by bv_omega
  rw [h1, h2, h3, h6]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem region4_to_cells {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 4 ⋆ F) m) :
    ∃ v0 v1 v2 v3 : BitVec 8,
      (cell (t := i8) p v0 ⋆ cell (t := i8) (p + 1#64) v1 ⋆
        cell (t := i8) (p + 2#64) v2 ⋆ cell (t := i8) (p + 3#64) v3 ⋆ F) m := by
  have hsp : region p 4 = (region p 1 ⋆ region (p + 1#64) 1 ⋆ region (p + 2#64) 1 ⋆
      region (p + 3#64) 1) := by
    have h1 := RegionBytes.region_split_eq (a := p) (n1 := 1) (n2 := 3) (n := 4)
      (by decide) (by decide)
    have h2 := RegionBytes.region_split_eq (a := p + 1#64) (n1 := 1) (n2 := 2) (n := 3)
      (by decide) (by decide)
    have h3 := RegionBytes.region_split_eq (a := p + 2#64) (n1 := 1) (n2 := 1) (n := 2)
      (by decide) (by decide)
    have ha2 : p + 1#64 + 1#64 = p + 2#64 := by bv_omega
    have ha3 : p + 2#64 + 1#64 = p + 3#64 := by bv_omega
    rw [h1, h2, ha2, h3, ha3]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hsp] at hm
  obtain ⟨v0, hm0⟩ := region_to_cell_bits (w := 8) rfl rfl (by fperm hm : (region p 1 ⋆ _) m)
  obtain ⟨v1, hm1⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm hm0 : (region (p + 1#64) 1 ⋆ _) m)
  obtain ⟨v2, hm2⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm hm1 : (region (p + 2#64) 1 ⋆ _) m)
  obtain ⟨v3, hm3⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm hm2 : (region (p + 3#64) 1 ⋆ _) m)
  exact ⟨v0, v1, v2, v3, by fperm hm3⟩

private theorem merge_cv_wire {p : BitVec 64} {sig : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hsigL : sig.length = 64)
    (hm : (cell (t := i8) p 15#8 ⋆ cell (t := i8) (p + 1#64) 0#8 ⋆
      cell (t := i8) (p + 2#64) 0#8 ⋆ cell (t := i8) (p + 3#64) 68#8 ⋆
      Eq ((pmWriteU16Bytes 0x0807#16).At (p + 4#64)) ⋆
      Eq ((pmWriteU16Bytes 64#16).At (p + 6#64)) ⋆
      Eq (sig.At (p + 8#64)) ⋆ F) m) :
    (Eq ((RfcCertificateVerify.encodeMessage
      { algorithm := sigAlgEd25519, signature := sig }).At p) ⋆ F) m := by
  have hc15 : ∀ q, cell (t := i8) q 15#8 = Eq ([(15 : UInt8)].At q) := fun q => by
    funext mx; dsimp only [cell, bytes, Ty.bytes, Ty.size, toBits]
    rw [show Int.toBytes 1 (BitVec.setWidth 8 15#8).toInt = [(15 : UInt8)] by decide]
  have hc0 : ∀ q, cell (t := i8) q 0#8 = Eq ([(0 : UInt8)].At q) := fun q => by
    funext mx; dsimp only [cell, bytes, Ty.bytes, Ty.size, toBits]
    rw [show Int.toBytes 1 (BitVec.setWidth 8 0#8).toInt = [(0 : UInt8)] by decide]
  have hc68 : ∀ q, cell (t := i8) q 68#8 = Eq ([(68 : UInt8)].At q) := fun q => by
    funext mx; dsimp only [cell, bytes, Ty.bytes, Ty.size, toBits]
    rw [show Int.toBytes 1 (BitVec.setWidth 8 68#8).toInt = [(68 : UInt8)] by decide]
  have h4 : (Eq (([15, 0, 0, 68] : List UInt8).At p)) =
      (cell (t := i8) p 15#8 ⋆ cell (t := i8) (p + 1#64) 0#8 ⋆
        cell (t := i8) (p + 2#64) 0#8 ⋆ cell (t := i8) (p + 3#64) 68#8) := by
    rw [hc15 p, hc0 (p + 1#64), hc0 (p + 2#64), hc68 (p + 3#64)]
    have h12 : ([15, 0, 0, 68] : List UInt8) = [15] ++ ([0] ++ ([0] ++ [68])) := rfl
    rw [h12, Mem.At_append_sep _ _ p (by decide),
      show BitVec.ofNat 64 [(15 : UInt8)].length = 1#64 from rfl,
      Mem.At_append_sep _ _ (p + 1#64) (by decide),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl,
      Mem.At_append_sep _ _ (p + 1#64 + 1#64) (by decide),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl]
    have ha2 : p + 1#64 + 1#64 = p + 2#64 := by bv_omega
    have ha3 : p + 2#64 + 1#64 = p + 3#64 := by bv_omega
    rw [ha2, ha3]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [cv_wire_eq sig hsigL]
  have hfull : Eq (([15, 0, 0, 68] ++ pmWriteU16Bytes 0x0807#16 ++
      pmWriteU16Bytes 64#16 ++ sig).At p) =
      (Eq (([15, 0, 0, 68] : List UInt8).At p) ⋆
        Eq ((pmWriteU16Bytes 0x0807#16).At (p + 4#64)) ⋆
        Eq ((pmWriteU16Bytes 64#16).At (p + 6#64)) ⋆
        Eq (sig.At (p + 8#64))) := by
    have ha : [15, 0, 0, 68] ++ pmWriteU16Bytes 0x0807#16 ++ pmWriteU16Bytes 64#16 ++ sig =
        [15, 0, 0, 68] ++ (pmWriteU16Bytes 0x0807#16 ++ (pmWriteU16Bytes 64#16 ++ sig)) := by
      simp [List.append_assoc]
    rw [ha, Mem.At_append_sep _ _ p (by simp [pmWriteU16Bytes, encodeU16BE, hsigL]),
      show BitVec.ofNat 64 ([15, 0, 0, 68] : List UInt8).length = 4#64 from rfl,
      Mem.At_append_sep _ _ (p + 4#64) (by simp [pmWriteU16Bytes, encodeU16BE, hsigL]),
      show BitVec.ofNat 64 (pmWriteU16Bytes 0x0807#16).length = 2#64 from rfl,
      Mem.At_append_sep _ _ (p + 4#64 + 2#64) (by simp [pmWriteU16Bytes, encodeU16BE, hsigL]),
      show BitVec.ofNat 64 (pmWriteU16Bytes 64#16).length = 2#64 from rfl]
    have h6 : p + 4#64 + 2#64 = p + 6#64 := by bv_omega
    have h8 : p + 6#64 + 2#64 = p + 8#64 := by bv_omega
    rw [h6, h8]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hfull, h4]; fperm hm

set_option maxHeartbeats 500000 in
/-- WP soundness proof for `bssl_tls13_build_client_cert_verify`. -/
public theorem bssl_tls13_build_client_cert_verify_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hSigIn : Γ.Has "bssl_tls13_cert_verify_sig_input" (bsslTls13CertVerifySigInputSpec ro))
    (hSign : Γ.Has "bssl_ed25519_sign" (bsslEd25519SignSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hW16 : Γ.Has "pm_write_u16" pmWriteU16Spec) :
    ∀ a m Q X, bsslTls13BuildClientCertVerifySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_build_client_cert_verify_body a m Q X := by
  rintro ⟨hsPtr, credPtr, sigAlg, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13BuildClientCertVerifySpec, withZeroOutLen] at hPre
  unfold Func.wpRoInd bssl_tls13_build_client_cert_verify_body
  by_cases hol : outLenPtr = 0#64
  · rw [ite_eq_left hol] at hPre; subst hol
    rw [ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))] at hPre
    by_cases h1 : hsPtr = 0#64 <;> (try subst h1) <;>
    by_cases h2 : credPtr = 0#64 <;> (try subst h2) <;>
    by_cases h3 : outPtr = 0#64 <;> (try subst h3) <;> sym => fsteps
  · rw [ite_eq_right hol] at hPre
    rcases hPre with ⟨R_l, hm_l, hK⟩
    obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl hm_l
    clear hm_l
    sym =>
      fstep; fstep; fstep; fstep; fstep; ftactic =>
        apply hJ
        have hPost := hK _ (by assumption)
        by_cases hnull : hsPtr = 0#64 ∨ credPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64
        · rw [ite_eq_left hnull] at hPost
          rcases hnull with rfl | rfl | rfl | hnull
          · sym => fsteps
          · by_cases h1 : hsPtr = 0#64 <;> (try subst h1) <;> sym => fsteps
          · by_cases h1 : hsPtr = 0#64 <;> (try subst h1) <;>
            by_cases h2 : credPtr = 0#64 <;> (try subst h2) <;> sym => fsteps
          · exact absurd hnull hol
        · rw [ite_eq_right hnull] at hPost
          rcases not_or.mp hnull with ⟨hhsNz, hr1⟩
          rcases not_or.mp hr1 with ⟨hcredNz, hr2⟩
          rcases not_or.mp hr2 with ⟨houtNz, _⟩
          by_cases halg : sigAlg ≠ 0x0807#16
          · rw [ite_eq_left halg] at hPost
            have halg32 : BitVec.setWidth 32 sigAlg ≠ 0x0807#32 := fun h => halg (by
              have := congrArg (BitVec.setWidth 16) h; simpa using this)
            sym => fsteps
          · rw [ite_eq_right halg] at hPost
            have hsigAlg : sigAlg = 0x0807#16 := Classical.byContradiction halg
            subst hsigAlg
            by_cases hcap : outCap.toNat < 72
            · rw [ite_eq_left hcap] at hPost
              have hlt72 : BitVec.ult outCap 72#64 = true := by
                rw [BitVec.ult, show (72#64).toNat = 72 from rfl]; exact decide_eq_true hcap
              sym => fsteps
            · rw [ite_eq_right hcap] at hPost
              have hge72 : BitVec.ult outCap 72#64 = false := by
                rw [BitVec.ult, show (72#64).toNat = 72 from rfl]; exact decide_eq_false hcap
              rcases hPost with ⟨hs, bt, cid?, cred, R, hv, hdisj, htr, hm0, hRest⟩
              -- Step guard checks up to stackalloc `sig_in[146]`
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                ftactic =>
                  refine FC.Head.head_wpRoInd_stackalloc_direct (size := 146) (align := 1)
                    ⟨by decide, by decide, by decide⟩
                    fun pIn bsIn _ hbsIn hInRo ma1 hma1 dIn hdIn => ?_
                  have hInNz : pIn ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hInRo
                  have hdisj1 : ma1.inter ro.mem = ∅ :=
                    inter_ro_empty_of_sep_bytes hdisj hma1 hInRo
                  sym =>
                    -- Zero-init `sig_in[146]` (18 × 8B + 1 × 2B = 37 fsteps)
                    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                    fstep; fstep; fstep; fstep; fstep; fstep; fstep
                    ftactic =>
                      rename_i _ _ _ h0 _ _ _ _ _ h1 _ _ _ _ _ h2 _ _ _ _ _ h3 _ _ _ _ _ h4
                        _ _ _ _ _ h5 _ _ _ _ _ h6 _ _ _ _ _ h7 _ _ _ _ _ h8 _ _ _ _ _ h9
                        _ _ _ _ _ h10 _ _ _ _ _ h11 _ _ _ _ _ h12 _ _ _ _ _ h13 _ _ _ _ _ h14
                        _ _ _ _ _ h15 _ _ _ _ _ h16 _ _ _ _ _ h17 _ _ m18 pk18 _ h18 hm18 hdisj18
                      have hregIn18 : (region pIn 146 ⋆
                          Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m18 := by
                        dsimp only [bytes] at hm18
                        have := bytes_At_to_region (by omega : pk18.length = 146)
                          (by fperm hm18 : (Eq (pk18.At pIn) ⋆ _) m18)
                        fperm this
                      have hroIn := region_inter_ro_of_mem_disj hdisj18 hregIn18
                      refine FC.Head.head_wpRoInd_stackalloc_direct (size := 8) (align := 8)
                        ⟨by decide, by decide, by decide⟩
                        fun pLen bsLen _ hbsLen hLenRo ma2 hma2 dLen hdLen => ?_
                      have hdisj2 : ma2.inter ro.mem = ∅ :=
                        inter_ro_empty_of_sep_bytes hdisj18 hma2 hLenRo
                      dsimp only [bytes] at hma2
                      obtain ⟨oldLen, hmLenCell⟩ := region_to_cell_bits (w := 64) rfl rfl
                        (sep_mono (fun _ h => ⟨bsLen, by rw [hbsLen]; rfl, h.symm⟩)
                          (by fperm hma2 : (Eq (bsLen.At pLen) ⋆ _) ma2))
                      sym => fsteps; ftactic =>
                        rename_i m_s _ hm_s hdisj_s
                        change (cell64 pLen 0#64 ⋆ Eq m18) m_s at hm_s
                        have hregAll : (Eq (hs.At hsPtr) ⋆ Eq (cred.At credPtr) ⋆
                            region outPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R ⋆
                            region pIn 146 ⋆ cell64 pLen 0#64) m_s := by
                          have hm0' : (Eq (hs.At hsPtr) ⋆ Eq (cred.At credPtr) ⋆
                              region outPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R)
                              (Mem.storeInt m outLenPtr 8 (0#64).toInt) := hm0
                          have h1 := sep_mono (fun _ heq => heq ▸ hregIn18)
                            (by fperm hm_s : (Eq m18 ⋆ cell64 pLen 0#64) m_s)
                          have h2 := sep_mono (fun _ heq => heq ▸ hm0')
                            (by fperm h1 :
                              (Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆ _) m_s)
                          fperm h2
                        have hregAll_m0 : (region pIn 146 ⋆ cell64 pLen 0#64 ⋆
                            Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m_s := by
                          have h1 := sep_mono (fun _ heq => heq ▸ hregIn18)
                            (by fperm hm_s : (Eq m18 ⋆ cell64 pLen 0#64) m_s)
                          fperm h1
                        -- 1. bssl_tls13_cert_verify_sig_input(hs, 0, &sig_in[0], &sig_in_len)
                        refine FC.Head.head_wpRoInd_call rfl (hSigIn _ _ _ _ ?_)
                        dsimp only [bsslTls13CertVerifySigInputSpec, vals, Arg.val]
                        rw [add_sext0]
                        cases hget : bt.getHash with
                        | none =>
                          rw [hget] at hRest; dsimp only at hRest
                          refine ⟨hs, bt, cid?, Eq (cred.At credPtr) ⋆ region outPtr 72 ⋆
                            cell64 outLenPtr 0#64 ⋆ R ⋆ region pIn 146 ⋆ cell64 pLen 0#64,
                            hv, by fperm hregAll, htr, ?_⟩
                          rw [hget]; dsimp only
                          sym => fsteps; ftactic =>
                            refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                            dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
                            refine ⟨cell64 pLen 0#64 ⋆
                              Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt),
                              by fperm hregAll_m0, fun mz hmz => ?_⟩
                            sym => fsteps; ftactic =>
                              have hrIn := bytes_At_to_region
                                (List.length_replicate (n := 146) (a := (0 : UInt8)))
                                (by fperm hmz :
                                  (Eq ((List.replicate 146 (0 : UInt8)).At pIn) ⋆ _) mz)
                              have hrLen : (region pLen 8 ⋆ region pIn 146 ⋆
                                  Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) mz := by
                                have h1 : (cell64 pLen 0#64 ⋆ (region pIn 146 ⋆
                                    Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt))) mz := by
                                  fperm hrIn
                                have h2 : (region pLen 8 ⋆ (region pIn 146 ⋆
                                    Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt))) mz :=
                                  sep_mono (fun _ h => ⟨Int.toBytes 8 (0#64).toInt,
                                    by decide, h.symm⟩) h1
                                fperm h2
                              obtain ⟨mfL, hmfL, hRL⟩ := pop_stack_1
                                (by fperm hrLen : (region pLen 8 ⋆ (region pIn 146 ⋆ _)) mz)
                              obtain ⟨mfI, hmfI, hRI⟩ := pop_stack_1 hRL
                              exact ⟨mfL, hmfL, by
                                dsimp only [wpRoInd, vals, Arg.val]
                                exact hdIn (-80#32, ()) mfL ⟨mfI, hmfI, hRI ▸ hRest⟩⟩
                        | some th =>
                          rw [hget] at hRest; dsimp only at hRest
                          obtain ⟨h, hmd, _, hthL⟩ := bt_getHash_some_md hget
                          have h146 : 98 + h.digestLen ≤ 146 := by cases h <;> decide
                          have h146Sp : region pIn 146 = (region pIn (98 + h.digestLen) ⋆
                              region (pIn + BitVec.ofNat 64 (98 + h.digestLen))
                                (146 - (98 + h.digestLen))) := by
                            cases h <;> exact RegionBytes.region_split_eq (by decide) (by decide)
                          have hLenReg : (Eq (hs.At hsPtr) ⋆ region pIn (98 + h.digestLen) ⋆
                              region pLen 8 ⋆
                              region (pIn + BitVec.ofNat 64 (98 + h.digestLen))
                                (146 - (98 + h.digestLen)) ⋆
                              Eq (cred.At credPtr) ⋆ region outPtr 72 ⋆
                              cell64 outLenPtr 0#64 ⋆ R) m_s := by
                            rw [h146Sp] at hregAll
                            let F_l := Eq (hs.At hsPtr) ⋆ Eq (cred.At credPtr) ⋆ region outPtr 72 ⋆
                              cell64 outLenPtr 0#64 ⋆ R ⋆ region pIn (98 + h.digestLen) ⋆
                              region (pIn + BitVec.ofNat 64 (98 + h.digestLen))
                                (146 - (98 + h.digestLen))
                            have h1 : (cell64 pLen 0#64 ⋆ F_l) m_s := by fperm hregAll
                            have h2 : (region pLen 8 ⋆ F_l) m_s :=
                              sep_mono (fun _ h => ⟨Int.toBytes 8 (0#64).toInt,
                                by decide, h.symm⟩) h1
                            fperm h2
                          refine ⟨hs, bt, cid?, Eq (cred.At credPtr) ⋆ region outPtr 72 ⋆
                            cell64 outLenPtr 0#64 ⋆ R ⋆ region pIn 146 ⋆ cell64 pLen 0#64,
                            hv, by fperm hregAll, htr, ?_⟩
                          rw [hget]; dsimp only
                          refine ⟨h, region (pIn + BitVec.ofNat 64 (98 + h.digestLen))
                              (146 - (98 + h.digestLen)) ⋆ Eq (cred.At credPtr) ⋆
                              region outPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R,
                            hmd, hdisj_s, by fperm hLenReg, fun m3 hm3 => ?_⟩
                          have hcvEq : certVerifySigInput (decide ((0 : BitVec 32) ≠ 0#32)) th =
                              clientCertVerifyContent th := by
                            have hne : ((0 : BitVec 32) ≠ 0#32) ↔ False := by decide
                            simp only [hne, decide_false]
                            exact (Proofs.Ref.PskMtls.clientCertVerifyContent_eq_spec th).symm
                          rw [hcvEq] at hm3
                          have hsigInL : (clientCertVerifyContent th).length =
                              98 + h.digestLen := by
                            have hstr :
                                (asciiBytes "TLS 1.3, client CertificateVerify").length = 33 := by
                              decide
                            simp only [clientCertVerifyContent, List.length_append,
                              List.length_replicate, List.length_cons, List.length_nil, hstr, hthL]
                          have hsigLenBv : (BitVec.ofNat 64 (98 + h.digestLen)).toNat =
                              98 + h.digestLen := by cases h <;> decide
                          have hsigLenNz : BitVec.ofNat 64 (98 + h.digestLen) ≠ 0#64 := by
                            cases h <;> decide
                          obtain ⟨sig64, hSignEq, hsig64L⟩ :=
                            ed25519SignSpec_some (msg := clientCertVerifyContent th)
                              (c0ArrToByteList_length cred.priv_seed)
                          rw [hSignEq] at hRest; dsimp only at hRest
                          -- Step jnz + load sig_in_len -> bssl_ed25519_sign
                          sym => fsteps; ftactic =>
                            refine FC.Head.head_wpRoInd_call rfl (hSign _ _ _ _ ?_)
                            dsimp only [bsslEd25519SignSpec, vals, Arg.val]
                            rw [add_sext0, add_sext0]
                            have hseedNz : credPtr + 16#64 ≠ 0#64 :=
                              cred_seed_ne_null hNullRo hdisj (by fperm hm0)
                            have hout8Nz : outPtr + 8#64 ≠ 0#64 := by
                              rw [out72_split] at hm0
                              exact region_ne_null_of_nullRo (n := 64) hNullRo (by decide) hdisj
                                (sep_mono_r (fun _ _ => trivial)
                                  (by fperm hm0 : (region (outPtr + 8#64) 64 ⋆ _) _))
                            rw [ite_eq_right (by intro ho; rcases ho with h1 | h1 | ⟨_, h1⟩
                                                 · exact hseedNz h1
                                                 · exact hout8Nz h1
                                                 · exact hInNz h1)]
                            have hm3_out : (region (outPtr + 8#64) 64 ⋆
                                region outPtr 4 ⋆ region (outPtr + 4#64) 2 ⋆
                                region (outPtr + 6#64) 2 ⋆
                                Eq (hs.At hsPtr) ⋆ Eq ((clientCertVerifyContent th).At pIn) ⋆
                                cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆
                                region (pIn + BitVec.ofNat 64 (98 + h.digestLen))
                                  (146 - (98 + h.digestLen)) ⋆
                                Eq (cred.At credPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m3 := by
                              rw [out72_split] at hm3; fperm hm3
                            refine ⟨c0ArrToByteList cred.priv_seed, clientCertVerifyContent th,
                              sig64, _, c0ArrToByteList_length cred.priv_seed,
                              by rw [hsigInL, hsigLenBv], hSignEq, by fperm hm3_out,
                              cred_seed_memReadable (by fperm hm3 : (Eq (cred.At credPtr) ⋆ _) m3),
                              fun _ => ⟨Eq (hs.At hsPtr) ⋆
                                cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆
                                region (pIn + BitVec.ofNat 64 (98 + h.digestLen))
                                  (146 - (98 + h.digestLen)) ⋆
                                Eq (cred.At credPtr) ⋆ region outPtr 72 ⋆
                                cell64 outLenPtr 0#64 ⋆ R, by fperm hm3⟩,
                              fun m4 hm4 => ?_⟩
                            -- 3. bssl_memzero_u8(&sig_in[0], 146)
                            have hm4_rIn : (region pIn 146 ⋆
                                Eq (sig64.At (outPtr + 8#64)) ⋆
                                region outPtr 4 ⋆ region (outPtr + 4#64) 2 ⋆
                                region (outPtr + 6#64) 2 ⋆
                                Eq (hs.At hsPtr) ⋆
                                cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆
                                Eq (cred.At credPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m4 := by
                              have h1 := bytes_At_to_region hsigInL
                                (by fperm hm4 :
                                  (Eq ((clientCertVerifyContent th).At pIn) ⋆ _) m4)
                              rw [h146Sp]; fperm h1
                            sym => fsteps; ftactic =>
                              refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                              dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
                              refine ⟨_, by fperm hm4_rIn, fun m5 hm5 => ?_⟩
                              obtain ⟨v0, v1, v2, v3, hm5_c⟩ :=
                                region4_to_cells (by fperm hm5 : (region outPtr 4 ⋆ _) m5)
                              -- Step jnz (ok == 1) + 4 byte stores + pm_write_u16 × 2
                              sym => fsteps; ftactic =>
                                rename_i hm_b4
                                refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                                dsimp only [pmWriteU16Spec, vals, Arg.val]
                                refine ⟨_, by fperm hm_b4, fun m6 hm6 => ?_⟩
                                sym => fsteps; ftactic =>
                                  refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                                  dsimp only [pmWriteU16Spec, vals, Arg.val]
                                  refine ⟨_, by fperm hm6, fun m7 hm7 => ?_⟩
                                  sym => fsteps; ftactic =>
                                    rename_i m_end hm_end
                                    have hrIn := bytes_At_to_region
                                      (List.length_replicate (n := 146) (a := (0 : UInt8)))
                                      (by fperm hm_end :
                                        (Eq ((List.replicate 146 (0 : UInt8)).At pIn) ⋆ _) m_end)
                                    have hrLen : (region pLen 8 ⋆ region pIn 146 ⋆
                                        Eq (hs.At hsPtr) ⋆ Eq (cred.At credPtr) ⋆
                                        Eq ((RfcCertificateVerify.encodeMessage
                                          { algorithm := sigAlgEd25519, signature := sig64 }).At
                                            outPtr) ⋆
                                        cell64 outLenPtr 72#64 ⋆ R) m_end := by
                                      let F_end := region pIn 146 ⋆ Eq (hs.At hsPtr) ⋆
                                        Eq (cred.At credPtr) ⋆
                                        cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆
                                        cell64 outLenPtr 72#64 ⋆ R
                                      have h1 : (Eq ((RfcCertificateVerify.encodeMessage
                                          { algorithm := sigAlgEd25519, signature := sig64 }).At
                                            outPtr) ⋆ F_end) m_end :=
                                        merge_cv_wire hsig64L (by fperm hrIn)
                                      let F_end2 := region pIn 146 ⋆ Eq (hs.At hsPtr) ⋆
                                        Eq (cred.At credPtr) ⋆
                                        Eq ((RfcCertificateVerify.encodeMessage
                                          { algorithm := sigAlgEd25519, signature := sig64 }).At
                                            outPtr) ⋆
                                        cell64 outLenPtr 72#64 ⋆ R
                                      have h2 : (region pLen 8 ⋆ F_end2) m_end :=
                                        sep_mono (fun _ hc =>
                                          ⟨Int.toBytes 8 (BitVec.ofNat 64 (98 + h.digestLen)).toInt,
                                            Int.toBytes_length 8 _, hc.symm⟩)
                                          (by fperm h1 :
                                            (cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆
                                              F_end2) m_end)
                                      fperm h2
                                    obtain ⟨mfL, hmfL, hRL⟩ := pop_stack_1
                                      (by fperm hrLen : (region pLen 8 ⋆ (region pIn 146 ⋆ _))
                                        m_end)
                                    obtain ⟨mfI, hmfI, hRI⟩ := pop_stack_1 hRL
                                    exact ⟨mfL, hmfL, by
                                      dsimp only [wpRoInd, vals, Arg.val]
                                      exact hdIn (1#32, ()) mfL ⟨mfI, hmfI,
                                        hRest mfI (by fperm hRI)⟩⟩

#assert_std3 bssl_tls13_build_client_cert_verify_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

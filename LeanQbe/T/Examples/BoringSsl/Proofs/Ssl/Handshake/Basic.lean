/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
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
# Shared Proof Infrastructure for `Proofs.Ssl.Handshake` (`Basic`)

FrameCalc V2.9 helpers (`0` `public section`, `<= std3`) shared across all `4` per-function
`Ssl.Handshake` WP proof leaves.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Generic `wpRoInd`, Separation-Logic, & `.rodata` Helpers -/

public theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m :=
  sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm

public theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, not_and]

public theorem region_inter_ro_of_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {roMem m : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (region p n ⋆ R) m) :
    ∀ m1, region p n m1 → m1.inter roMem = ∅ := by
  rcases sep_iff.mp hm with ⟨m0, _, hu, _, ⟨bs0, hl0, rfl⟩, _⟩
  rintro m1 ⟨bs1, hl1, rfl⟩
  exact mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr
      (Or.inl (by simpa [mem_At_iff, hl0, hl1] using hk)))

public theorem sep_carry_ro_disj {P R : Mem 64 → Prop} {roMem m : Mem 64}
    (hdisj : m.inter roMem = ∅) (hm : (P ⋆ R) m) :
    (P ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  have hm2 : m2.inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
  exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2, hm2⟩

public theorem sep_restore_ro_disj {P R : Mem 64 → Prop} {roMem m' : Mem 64}
    (hP : ∀ m1, P m1 → m1.inter roMem = ∅)
    (hm' : (P ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m') :
    m'.inter roMem = ∅ ∧ (P ⋆ R) m' := by
  rcases sep_iff.mp hm' with ⟨m1, m2, hu, hd, h1, h2, hd2⟩
  refine ⟨mem_inter_empty_iff.mpr fun k hk => ?_, sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩⟩
  rw [← hu] at hk
  rcases ExtHashMap.mem_union_iff.mp hk with h1k | h2k
  · exact mem_inter_empty_iff.mp (hP m1 h1) k h1k
  · exact mem_inter_empty_iff.mp hd2 k h2k

/-! ## 2. `SSL_HANDSHAKE` Field-Zeroization, Transcript, & Cipher Helpers -/

public theorem hs_memzero_call {Γ : Env}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hsPtr : BitVec 64) (off n : Nat) (setter : SSL_HANDSHAKE → SSL_HANDSHAKE)
    (hfit : off + n ≤ 2752)
    (hset : ∀ s : SSL_HANDSHAKE,
      s.toBytes.take off ++ List.replicate n 0 ++ s.toBytes.drop (off + n) = (setter s).toBytes) :
    ∀ (xs : Tup Val [i64, i64]) m P E,
      (xs.1 = hsPtr + BitVec.ofNat 64 off ∧ xs.2.1 = BitVec.ofNat 64 n ∧
        ∃ (s : SSL_HANDSHAKE) (R : Mem 64 → Prop),
          (Eq (s.At hsPtr) ⋆ R) m ∧ ∀ m', (Eq ((setter s).At hsPtr) ⋆ R) m' → P () m') →
      Γ "bssl_memzero_u8" [i64, i64] [] xs m P E := by
  rintro ⟨dst, nBv, ⟨⟩⟩ m P E ⟨rfl, rfl, s, R, hm, hP⟩
  have hlt : n < 2 ^ 64 := by omega
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hf := sep_slice_focus hsPtr s.toBytes 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length s) hfit (by decide) hm
  have hreg := eq_At_to_region_sep (n := n)
    (List.length_take_of_le (by simp [SSL_HANDSHAKE.toBytes_length]; omega)) hf
  refine hZero _ _ _ _ ⟨_, by rw [hnNat]; exact hreg, fun m' hm' => hP m' ?_⟩
  rw [hnNat] at hm'
  exact sep_slice_repack hsPtr s.toBytes (List.replicate n 0) (setter s).toBytes 2752 off n R m'
    (SSL_HANDSHAKE.toBytes_length s) List.length_replicate hfit (by decide) (hset s) hm'

public theorem hs_aead_cleanup_null_call {ro : RoState} {Γ : Env}
    (hClean : Γ.Has "bssl_aead_ctx_cleanup" (bsslAeadCtxCleanupSpec ro))
    (hsPtr : BitVec 64) (isRead : Bool) :
    ∀ (xs : Tup Val [i64]) m P E,
      (xs.1 = hsPtr + BitVec.ofNat 64 (if isRead then 296 else 904) ∧
        ∃ (s : SSL_HANDSHAKE) (R : Mem 64 → Prop),
          (if isRead then s.read_aead.ctx.aead else s.write_aead.ctx.aead) = 0#64 ∧
          (Eq (s.At hsPtr) ⋆ R) m ∧
          ∀ m',
            (Eq ((if isRead then
                s.set_read_aead (zeroSslAeadCtx s.read_aead.ctx._pad0)
              else
                s.set_write_aead (zeroSslAeadCtx s.write_aead.ctx._pad0)).At hsPtr) ⋆ R) m' →
            P () m') →
      Γ "bssl_aead_ctx_cleanup" [i64] [] xs m P E := by
  cases isRead
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rintro ⟨_, ⟨⟩⟩ m P E ⟨rfl, s, R, ha0, hm, hP⟩
    have hf := sep_slice_focus hsPtr s.toBytes 2752 904 608 R m
      (SSL_HANDSHAKE.toBytes_length s) (by decide) (by decide) hm
    rw [SSL_HANDSHAKE.slice_write_aead] at hf
    refine hClean _ _ _ _ ⟨s.write_aead, _, hf, fun hne => absurd ha0 hne, fun m' hm' => hP m' ?_⟩
    exact sep_slice_repack hsPtr s.toBytes (zeroSslAeadCtx s.write_aead.ctx._pad0).toBytes _ 2752
      904 608 R m' (SSL_HANDSHAKE.toBytes_length s) (SSL_AEAD_CTX.toBytes_length _)
      (by decide) (by decide) (SSL_HANDSHAKE.set_write_aead_toBytes s _) hm'
  · simp only [↓reduceIte]
    rintro ⟨_, ⟨⟩⟩ m P E ⟨rfl, s, R, ha0, hm, hP⟩
    have hf := sep_slice_focus hsPtr s.toBytes 2752 296 608 R m
      (SSL_HANDSHAKE.toBytes_length s) (by decide) (by decide) hm
    rw [SSL_HANDSHAKE.slice_read_aead] at hf
    refine hClean _ _ _ _ ⟨s.read_aead, _, hf, fun hne => absurd ha0 hne, fun m' hm' => hP m' ?_⟩
    exact sep_slice_repack hsPtr s.toBytes (zeroSslAeadCtx s.read_aead.ctx._pad0).toBytes _ 2752
      296 608 R m' (SSL_HANDSHAKE.toBytes_length s) (SSL_AEAD_CTX.toBytes_length _)
      (by decide) (by decide) (SSL_HANDSHAKE.set_read_aead_toBytes s _) hm'

private theorem list_split7_248 (xs : List UInt8) :
    xs = xs.take 8 ++ (xs.drop 8).take 4 ++ (xs.drop 12).take 4 ++ (xs.drop 16).take 8 ++
      (xs.drop 24).take 8 ++ (xs.drop 32).take 8 ++ xs.drop 40 := by
  have step (k n : Nat) (ys : List UInt8) :
      ys.drop k = (ys.drop k).take n ++ ys.drop (k + n) := by
    simpa [List.drop_drop, Nat.add_comm] using (List.take_append_drop n (ys.drop k)).symm
  have h0 := (List.take_append_drop 8 xs).symm
  rw [step 8 4, step 12 4, step 16 8, step 24 8, step 32 8] at h0
  simpa [List.append_assoc] using h0

public theorem transcript_At_eq_hdr (tr : SSL_TRANSCRIPT) (p : BitVec 64) :
    Eq (tr.At p) =
      (TranscriptHdrMem p tr.md tr.active_hash_type tr.error tr.buffer_len tr.buffer_cap
        tr.buffer ⋆ Eq ((tr.toBytes.drop 40).At (p + 40#64))) := by
  have hlen := SSL_TRANSCRIPT.toBytes_length tr
  have hsp := list_split7_248 tr.toBytes
  rw [SSL_TRANSCRIPT.slice_md, SSL_TRANSCRIPT.slice_active_hash_type, SSL_TRANSCRIPT.slice_error,
    SSL_TRANSCRIPT.slice_buffer_len, SSL_TRANSCRIPT.slice_buffer_cap,
    SSL_TRANSCRIPT.slice_buffer] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  have hd : (tr.toBytes.drop 40).length = 208 := by simp [List.length_drop, hlen]
  have hc32 : ∀ (q : BitVec 64) (v : BitVec 32),
      cell (t := i32) q v = Eq ((Int.toBytes 4 v.toInt).At q) := fun q v => by
    rw [FC.cell_i32_eq_bytes]; rfl
  change Eq (tr.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [h8, h4, hd]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4])]
  simp only [List.length_append, h8, h4, ← hc32]
  dsimp only [TranscriptHdrMem]
  have h64 : ∀ (q : BitVec 64) (v : BitVec 64),
      Eq ((Int.toBytes 8 v.toInt).At q) = cell64 q v := fun _ _ => rfl
  simp only [h64]

public theorem transcriptInitVal_structMem (ro : RoState) (trPtr bufPtr cap : BitVec 64) :
    TranscriptStructMem ro trPtr (BufferedTranscript.init cap.toNat) none bufPtr
      ((transcriptInitVal bufPtr cap).At trPtr) := by
  refine ⟨cap.isLt, Nat.zero_le _, rfl, ?_⟩
  simp only [BufferedTranscript.init, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  have hcap : BitVec.ofNat 64 cap.toNat = cap := by simp
  rw [hcap]
  have heq : Eq ((transcriptInitVal bufPtr cap).At trPtr) ((transcriptInitVal bufPtr cap).At trPtr)
      := rfl
  rw [transcript_At_eq_hdr] at heq
  dsimp only [transcriptInitVal] at heq
  refine sep_mono_r (fun _ hx => ?_) heq
  exact ⟨(transcriptInitVal bufPtr cap).toBytes.drop 40,
    by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length], hx.symm⟩

public theorem transcriptStructMem_materialize_none {ro : RoState} {trPtr bufPtr : BitVec 64}
    {bt : BufferedTranscript} {m : Mem 64} (hmd : bt.md? = none)
    (hm : TranscriptStructMem ro trPtr bt none bufPtr m) :
    ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr ∧
      TranscriptStructMem ro trPtr bt none bufPtr (tr.At trPtr) := by
  rcases hm with ⟨hcap, hlen, hmatch⟩
  rw [hmd] at hmatch
  rcases hmatch with ⟨_, hbody⟩
  have hmat : ∀ (actType err : BitVec 32),
      (TranscriptHdrMem trPtr 0#64 actType err (BitVec.ofNat 64 bt.buffer.length)
        (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆ region (trPtr + 40#64) 208) m →
      ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr := by
    intro actType err hhdr
    rcases sep_iff.mp hhdr with ⟨mHdr, _, hu, hd, hH, ⟨bs, hbsL, rfl⟩⟩
    let bv : BitVec 1664 := BitVec.ofInt 1664 (Int.ofBytes bs)
    let tr : SSL_TRANSCRIPT :=
      { md := 0#64, active_hash_type := actType, error := err,
        buffer_len := BitVec.ofNat 64 bt.buffer.length,
        buffer_cap := BitVec.ofNat 64 bt.bufferCap,
        buffer := bufPtr, hash := { _bytes := bv } }
    have hDrop : tr.toBytes.drop 40 = bs := by
      have htk : (tr.toBytes.drop 40).take 208 = tr.toBytes.drop 40 :=
        List.take_of_length_le (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])
      rw [← htk, SSL_TRANSCRIPT.slice_hash]
      change Int.toBytes 208 bv.toInt = bs
      exact FC.toBytes_ofInt_ofBytes 1664 208 rfl hbsL
    have hEq : Eq (tr.At trPtr) m := by
      rw [transcript_At_eq_hdr, hDrop]
      exact sep_iff.mpr ⟨mHdr, bs.At (trPtr + 40#64), hu, hd, hH, rfl⟩
    exact ⟨tr, hEq.symm⟩
  by_cases herr : bt.err = true
  · rw [ite_eq_left herr] at hbody
    rcases hbody with ⟨actType, err, herrNe, hhdr⟩
    obtain ⟨tr, rfl⟩ := hmat actType err hhdr
    exact ⟨tr, rfl, hcap, hlen, by
      rw [hmd]; refine ⟨rfl, ?_⟩; rw [ite_eq_left herr]; exact ⟨actType, err, herrNe, hhdr⟩⟩
  · rw [ite_eq_right herr] at hbody
    obtain ⟨tr, rfl⟩ := hmat 0#32 0#32 hbody
    exact ⟨tr, rfl, hcap, hlen, by rw [hmd]; refine ⟨rfl, ?_⟩; rw [ite_eq_right herr]; exact hbody⟩

public theorem cipherIdToCipher?_iff (cid : BitVec 16) :
    (∃ c, cipherIdToCipher? cid = some c) ↔
      cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
  constructor
  · rintro ⟨c, hc⟩; unfold cipherIdToCipher? Spec.cipherFromId? at hc
    by_cases h1 : cid = 0x1301#16
    · exact Or.inl h1
    · by_cases h2 : cid = 0x1302#16
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : cid = 0x1303#16
        · exact Or.inr (Or.inr h3)
        · have hb : ∀ x : UInt16, cid ≠ x.toBitVec →
              (UInt16.ofBitVec cid == x) = false := fun x hne =>
            beq_eq_false_iff_ne.mpr fun h => hne (congrArg UInt16.toBitVec h)
          simp [hb tlsCipherAes128GcmSha256 h1, hb tlsCipherAes256GcmSha384 h2,
            hb tlsCipherChaCha20Poly1305Sha256 h3] at hc
  · rintro (rfl | rfl | rfl)
    · exact ⟨.aes128GcmSha256, by decide⟩
    · exact ⟨.aes256GcmSha384, by decide⟩
    · exact ⟨.chacha20Poly1305Sha256, by decide⟩

public theorem cipherIdToCipher?_cases {cid : BitVec 16} {c : Tls13Cipher}
    (hc : cipherIdToCipher? cid = some c) :
    (cid = 0x1301#16 ∧ c = .aes128GcmSha256) ∨
    (cid = 0x1302#16 ∧ c = .aes256GcmSha384) ∨
    (cid = 0x1303#16 ∧ c = .chacha20Poly1305Sha256) := by
  rcases (cipherIdToCipher?_iff cid).mp ⟨c, hc⟩ with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩
  · exact Or.inr (Or.inl ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩)
  · exact Or.inr (Or.inr ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩)

#assert_std3 wpRoInd_call_m
#assert_std3 eq_At_to_region_sep
#assert_std3 mem_inter_empty_iff
#assert_std3 region_inter_ro_of_sep
#assert_std3 sep_carry_ro_disj
#assert_std3 sep_restore_ro_disj
#assert_std3 hs_memzero_call
#assert_std3 hs_aead_cleanup_null_call
#assert_std3 transcript_At_eq_hdr
#assert_std3 transcriptInitVal_structMem
#assert_std3 transcriptStructMem_materialize_none
#assert_std3 cipherIdToCipher?_iff
#assert_std3 cipherIdToCipher?_cases

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake

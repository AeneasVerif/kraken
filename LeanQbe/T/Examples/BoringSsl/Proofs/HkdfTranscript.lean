/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Proofs.LibCryptoEvp
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.FullMod
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.ListSimp
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL `HKDF-Expand-Label` & `SSL_TRANSCRIPT` Lifecycle Proofs (`HkdfTranscript`)

FrameCalc V2.9 functional `Func.wpRoInd` verification completing `bssl_lc_evp` in `LibCrypto.lean`,
refining `BoringSsl.Spec` and `Crypto.Tls13` (`<= std3`, `0` ISA imports, `0` `legacy-sep-ac`):
1. `bssl_tls13_hkdf_expand_label_wp`: positive RFC 8446 §7.1 `HkdfLabel` framing, `out_len = 0`
   immediate success, iterative `T(i)` expansion over `hmac_sha256` (`md_size = 32`) and
   `hmac_sha384` (`md_size = 48`) up to `255 * hlen`, full stack buffer zeroization, and output
   equality to `Tls13.hkdfExpandLabel`.
2. `bssl_transcript_init_hash_wp`: null/error/invalid-cipher rejection, idempotent re-init &
   cipher mismatch rejection, and initial setup via `bssl_evp_sha{256,384}` + `.callInd md->init`
   + buffered `.callInd md->update` replay & zeroization, refining
   `Spec.BufferedTranscript.initHash`.
3. `bssl_transcript_update_for_hrr_wp`: null/error/uninit rejection, `bssl_transcript_get_hash`
   digest extraction, `.callInd md->init` + `[0xFE, 0x00, 0x00, hlen] ++ digest` updates, stack
   buffer wipe, buffer zeroization & `buffer_len := 0`, refining
   `Spec.BufferedTranscript.updateForHrr` and `Spec.BoringTranscript.updateForHrr`.
4. Concrete non-vacuous witnesses (`*_nonvacuous`) and `#assert_std3` audits.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.HkdfTranscript

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.LibCryptoEvp
open scoped LeanQbe.T.FC

public section

/-! ## 0. Shared Callee Contracts, `EVP_MD` Vtable Specs, & Helpers -/

/-- Callee contract for `bssl_evp_sha256()` (satisfied by `bssl_evp_sha256_wp`). -/
@[expose] public def bsslEvpSha256Spec (ro : RoState) : Spec [] [i64] :=
  fun () m Q _ => ∀ p, ro.addr "k_evp_sha256__ro_bytes" = some p → Q (p, ()) m

/-- Callee contract for `bssl_evp_sha384()` (satisfied by `bssl_evp_sha384_wp`). -/
@[expose] public def bsslEvpSha384Spec (ro : RoState) : Spec [] [i64] :=
  fun () m Q _ => ∀ p, ro.addr "k_evp_sha384__ro_bytes" = some p → Q (p, ()) m

/-- Concrete `208`-byte streaming digest state predicate inside `SSL_TRANSCRIPT.hash.raw`. -/
@[expose] public def BsslHashCtxMem (h : Tls13Hash) (acc : List UInt8) (p : BitVec 64) :
    Mem 64 → Prop :=
  match h with
  | .sha256 => BsslSha256CtxMem acc p ⋆ region (p + 112#64) 96
  | .sha384 => Sha384.BsslSha384CtxMem acc p

/-- `40`-byte `SSL_TRANSCRIPT` header (`md`, `active_hash_type`, `error`, `buffer_len`,
`buffer_cap`, `buffer`). -/
@[expose] public def TranscriptHdrMem (trPtr mdPtr : BitVec 64) (activeType err : BitVec 32)
    (bufLen bufCap bufPtr : BitVec 64) : Mem 64 → Prop :=
  cell64 trPtr mdPtr ⋆
  cell (t := i32) (trPtr + 8#64) activeType ⋆
  cell (t := i32) (trPtr + 12#64) err ⋆
  cell64 (trPtr + 16#64) bufLen ⋆
  cell64 (trPtr + 24#64) bufCap ⋆
  cell64 (trPtr + 32#64) bufPtr

fc_unfold TranscriptHdrMem

/-- Indirect-call contract for `EVP_MD::init(raw_ctx)` over a `208`-byte `hash.raw` slot. -/
@[expose] public def MdInitSpec (CtxMem : Tls13Hash → List UInt8 → BitVec 64 → Mem 64 → Prop)
    (h : Tls13Hash) : Spec [i64] [] :=
  fun (rawCtx, ()) m Q _ =>
    ∃ R, (region rawCtx 208 ⋆ R) m ∧ ∀ m', (CtxMem h [] rawCtx ⋆ R) m' → Q () m'

/-- Indirect-call contract for `EVP_MD::update(raw_ctx, data, len)`. -/
@[expose] public def MdUpdateSpec (CtxMem : Tls13Hash → List UInt8 → BitVec 64 → Mem 64 → Prop)
    (h : Tls13Hash) : Spec [i64, i64, i64] [] :=
  fun (rawCtx, dataPtr, len, ()) m Q _ =>
    ∃ (acc data : List UInt8) (R : Mem 64 → Prop),
      data.length = len.toNat ∧
      (CtxMem h acc rawCtx ⋆ Eq (data.At dataPtr) ⋆ R) m ∧
      ∀ m', (CtxMem h (acc ++ data) rawCtx ⋆ Eq (data.At dataPtr) ⋆ R) m' → Q () m'

/-- Callee contract for `bssl_transcript_get_hash(tr, out48, out_len)` over a live `CtxMem`
transcript (returning `1#32` with `h.hash acc` in `out48[0..hlen)` and `hlen` in `*out_len`,
or `0#32` on failure while preserving state). -/
@[expose] public def bsslTranscriptGetHashCtxSpec
    (CtxMem : Tls13Hash → List UInt8 → BitVec 64 → Mem 64 → Prop) (h : Tls13Hash) :
    Spec [i64, i64, i64] [i32] :=
  fun (trPtr, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (mdPtr bufLen bufCap bufPtr oldLen : BitVec 64) (activeType : BitVec 32)
      (acc : List UInt8) (R : Mem 64 → Prop),
      mdPtr ≠ 0#64 ∧
      (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
        CtxMem h acc (trPtr + 40#64) ⋆ region outPtr 48 ⋆ cell64 outLenPtr oldLen ⋆ R) m ∧
      (∀ m' (rc : BitVec 32),
        (rc = 0#32 ∧
          (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
            CtxMem h acc (trPtr + 40#64) ⋆ region outPtr 48 ⋆ cell64 outLenPtr oldLen ⋆ R) m') ∨
        (rc = 1#32 ∧
          (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
            CtxMem h acc (trPtr + 40#64) ⋆ Eq ((h.hash acc).At outPtr) ⋆
            region (outPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R) m') →
        Q (rc, ()) m')
private theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
private theorem wpRoInd_callInd_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m Q' (fun _ _ _ _ => False))
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨Q', _, hpre, hcont, fun _ _ _ _ hf => False.elim hf⟩
private theorem wpRoInd_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wpRoInd ro Γ Ψ Q X (b (J, ()) xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun Js => .cons (b Js) .nil) entry) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  exact hentry J fun xs m' hi => hJ xs m' (hbody J xs m' hi)
private theorem region_to_eq_At {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  exact ⟨bs, hl, sep_iff.mpr ⟨bs.At p, m2, hu, hd, rfl, hR⟩⟩
private theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m :=
  sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm
private theorem sep_bytes_merge {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m) :
    (Eq ((xs ++ ys).At p) ⋆ R) m := by
  rw [Mem.At_append_sep xs ys p hfit]; fperm hm
private theorem sep_bytes_split {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64) (hm : (Eq ((xs ++ ys).At p) ⋆ R) m) :
    (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m := by
  rw [Mem.At_append_sep xs ys p hfit] at hm; fperm hm
private theorem bind_stack_ptr {A : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m_all : Mem 64} {Goal : Prop} (_h : (A ⋆ bytes p bs) m_all) (k : ∀ ptr, ptr = p → Goal) :
    Goal := k p rfl
private theorem bind_mem {P : Mem 64 → Prop} {m : Mem 64} {Goal : Prop} (_h : P m)
    (k : ∀ m', m' = m → Goal) : Goal := k m rfl
private theorem sep_eq_m_elim {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m ma : Mem 64} (hm : P m) (hall : (Eq m ⋆ bytes p bs) ma) : (P ⋆ Eq (bs.At p)) ma := by
  rw [ChaChaPoly.bytes_eq_eq_At] at hall; rcases sep_iff.mp hall with ⟨_, m2, hu, hd, rfl, h2⟩
  exact sep_iff.mpr ⟨m, m2, hu, hd, hm, h2⟩
private theorem sep_region_reclaim_l {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop}
    {mo : Mem 64} (h : (region p sz ⋆ P) mo) : ∃ m', (Eq m' ⋆ region p sz) mo ∧ P m' := by
  have h' : (P ⋆ region p sz) mo := by fperm h
  rcases sep_iff.mp h' with ⟨m1, m2, hu, hd, hP, hR⟩
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩
private theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, not_and]
private theorem sep_carry_ro_disj {P R : Mem 64 → Prop} {roMem m : Mem 64}
    (hdisj : m.inter roMem = ∅) (hm : (P ⋆ R) m) :
    (P ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  have hm2 : m2.inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
  exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2, hm2⟩
private theorem region_inter_ro_of_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {roMem m : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (region p n ⋆ R) m) :
    ∀ m1, region p n m1 → m1.inter roMem = ∅ := by
  rcases sep_iff.mp hm with ⟨m0, m2, hu, _, ⟨bs0, hl0, rfl⟩, _⟩
  rintro m1 ⟨bs1, hl1, rfl⟩
  exact mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr
      (Or.inl (by simpa [mem_At_iff, hl0, hl1] using hk)))
private theorem sep_restore_ro_disj {P R : Mem 64 → Prop} {roMem m' : Mem 64}
    (hP : ∀ m1, P m1 → m1.inter roMem = ∅)
    (hm' : (P ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m') :
    m'.inter roMem = ∅ ∧ (P ⋆ R) m' := by
  rcases sep_iff.mp hm' with ⟨m1, m2, hu, hd, h1, h2, hd2⟩
  refine ⟨mem_inter_empty_iff.mpr fun k hk => ?_, sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩⟩
  rw [← hu] at hk
  rcases ExtHashMap.mem_union_iff.mp hk with h1k | h2k
  · exact mem_inter_empty_iff.mp (hP m1 h1) k h1k
  · exact mem_inter_empty_iff.mp hd2 k h2k
private theorem list_split7_248 (xs : List UInt8) (_h : xs.length = 248) :
    xs = xs.take 8 ++ (xs.drop 8).take 4 ++ (xs.drop 12).take 4 ++ (xs.drop 16).take 8 ++
      (xs.drop 24).take 8 ++ (xs.drop 32).take 8 ++ xs.drop 40 := by
  have step (k n : Nat) (ys : List UInt8) : ys.drop k = (ys.drop k).take n ++ ys.drop (k + n) := by
    simpa [List.drop_drop, Nat.add_comm] using (List.take_append_drop n (ys.drop k)).symm
  have h0 := (List.take_append_drop 8 xs).symm
  rw [step 8 4, step 12 4, step 16 8, step 24 8, step 32 8] at h0
  simpa [List.append_assoc] using h0
private theorem transcript_At_eq_hdr (tr : SSL_TRANSCRIPT) (p : BitVec 64) :
    Eq (tr.At p) =
      (TranscriptHdrMem p tr.md tr.active_hash_type tr.error tr.buffer_len tr.buffer_cap
        tr.buffer ⋆ Eq ((tr.toBytes.drop 40).At (p + 40#64))) := by
  have hlen := SSL_TRANSCRIPT.toBytes_length tr
  have hsp := list_split7_248 tr.toBytes hlen
  rw [SSL_TRANSCRIPT.slice_md, SSL_TRANSCRIPT.slice_active_hash_type, SSL_TRANSCRIPT.slice_error,
    SSL_TRANSCRIPT.slice_buffer_len, SSL_TRANSCRIPT.slice_buffer_cap,
    SSL_TRANSCRIPT.slice_buffer] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  have hd : (tr.toBytes.drop 40).length = 208 := by simp [List.length_drop, hlen]
  have hc32 : ∀ (q : BitVec 64) (v : BitVec 32),
      cell (t := i32) q v = Eq ((Int.toBytes 4 v.toInt).At q) := fun q v => by
    rw [FC.cell_i32_eq_bytes, ChaChaPoly.bytes_eq_eq_At]
  change Eq (tr.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [h8, h4, hd]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4])]
  simp only [List.length_append, h8, h4, ← hc32]
  dsimp only [TranscriptHdrMem]
  have h64 : ∀ (q : BitVec 64) (v : BitVec 64),
      Eq ((Int.toBytes 8 v.toInt).At q) = cell64 q v := fun _ _ => rfl
  simp only [h64]
private theorem cipherFromId?_iff (cid : BitVec 16) :
    (∃ c, Spec.cipherFromId? (UInt16.ofBitVec cid) = some c) ↔
      cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
  constructor
  · rintro ⟨c, hc⟩; unfold Spec.cipherFromId? at hc
    by_cases h1 : cid = 0x1301#16
    · exact Or.inl h1
    · by_cases h2 : cid = 0x1302#16
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : cid = 0x1303#16
        · exact Or.inr (Or.inr h3)
        · have hb : ∀ x : UInt16, cid ≠ x.toBitVec → (UInt16.ofBitVec cid == x) = false :=
            fun x hne => beq_eq_false_iff_ne.mpr fun h => hne (congrArg UInt16.toBitVec h)
          simp [hb tlsCipherAes128GcmSha256 h1, hb tlsCipherAes256GcmSha384 h2,
            hb tlsCipherChaCha20Poly1305Sha256 h3] at hc
  · rintro (rfl | rfl | rfl)
    · exact ⟨.aes128GcmSha256, by decide⟩
    · exact ⟨.aes256GcmSha384, by decide⟩
    · exact ⟨.chacha20Poly1305Sha256, by decide⟩
private theorem cipherFromId?_cases {cid : BitVec 16} {c : Tls13Cipher}
    (hc : Spec.cipherFromId? (UInt16.ofBitVec cid) = some c) :
    (cid = 0x1301#16 ∧ c = .aes128GcmSha256) ∨
    (cid = 0x1302#16 ∧ c = .aes256GcmSha384) ∨
    (cid = 0x1303#16 ∧ c = .chacha20Poly1305Sha256) := by
  rcases (cipherFromId?_iff cid).mp ⟨c, hc⟩ with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩
  · exact Or.inr (Or.inl ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩)
  · exact Or.inr (Or.inr ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩)
private theorem zext16_32_eq {x : BitVec 16} {k : Nat} (hk : k < 2 ^ 16)
    (h : BitVec.setWidth 32 x = BitVec.ofNat 32 k) : x = BitVec.ofNat 16 k := by
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht ⊢
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)] at ht
  rw [Nat.mod_eq_of_lt hk]; exact ht
private theorem cell32_to_region_sep {p : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell (t := i32) p v ⋆ R) m) : (region p 4 ⋆ R) m :=
  sep_mono (fun _ hc => by
    rw [FC.cell_i32_eq_bytes, ChaChaPoly.bytes_eq_eq_At] at hc
    exact ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 _, hc.symm⟩) hm

/-- `BsslHashCtxMem h acc p` occupies the exact `208`-byte `SSL_TRANSCRIPT.hash.raw` region. -/
public theorem bsslHashCtxMem_to_region (h : Tls13Hash) (acc : List UInt8) (p : BitVec 64)
    (m : Mem 64) (hm : BsslHashCtxMem h acc p m) : region p 208 m := by
  have hmE : (BsslHashCtxMem h acc p ⋆ emp) m := by simpa [sep_emp] using hm
  cases h with
  | sha384 =>
    dsimp only [BsslHashCtxMem, Sha384.BsslSha384CtxMem] at hmE
    let r := acc.length % 128
    have hrLt : r < 128 := Nat.mod_lt _ (by decide)
    have htl : (Sha384.sha384Tail acc).length = r := Sha384.sha384Tail_length acc
    have h1 := Sha384.sep_array64_to_region (a := p) (xs := (Sha384.sha384Chain acc).toList)
      (n := 8) (by cases Sha384.sha384Chain acc; rfl) (by decide) (by fperm hmE)
    have h2 := Sha384.sep_array64_to_region (a := p + 64#64)
      (xs := [Sha384.packSha512CtxMeta (acc.length % 128) 48 (acc.length / 2 ^ 64),
        BitVec.ofNat 64 acc.length]) (n := 2) rfl (by decide) (by fperm h1)
    have h3 : (region (p + 80#64) r ⋆ region (p + 80#64 + BitVec.ofNat 64 r) (128 - r) ⋆
        region p 64 ⋆ region (p + 64#64) 16 ⋆ emp) m := by
      have ha : (Eq ((Sha384.sha384Tail acc).At (p + 80#64)) ⋆
          (region (p + 80#64 + BitVec.ofNat 64 r) (128 - r) ⋆
            region p 64 ⋆ region (p + 64#64) 16 ⋆ emp)) m := by
        rw [ChaChaPoly.bytes_eq_eq_At] at h2; fperm h2
      have hb := eq_At_to_region_sep htl ha; fperm hb
    have h4 : (region (p + 80#64) 128 ⋆ region p 64 ⋆ region (p + 64#64) 16 ⋆ emp) m := by
      rw [show (128 : Nat) = r + (128 - r) by omega, region_split (by omega)]; fperm h3
    have h5 : (region p 208 ⋆ emp) m := by
      rw [show (208 : Nat) = 64 + (16 + 128) from rfl, region_split (by decide),
        region_split (by decide), show p + 64#64 + 16#64 = p + 80#64 from by
          rw [BitVec.add_assoc]; rfl]
      fperm h4
    simpa [sep_emp] using h5
  | sha256 =>
    dsimp only [BsslHashCtxMem, BsslSha256CtxMem] at hmE
    let r := acc.length % 64
    have hrLt : r < 64 := Nat.mod_lt _ (by decide)
    have htl : (HmacHkdf.sha256Tail acc).length = r := HmacHkdf.sha256Tail_length acc
    have h1 := HmacHkdf.sep_array_to_region (t := i32) (n := 32)
      (xs := (HmacHkdf.sha256Chain acc).toWords)
      (by rw [HmacHkdf.State.toWords_length]; rfl) (by decide) (by fperm hmE)
    have h2 := cell32_to_region_sep (by fperm h1 : (cell (t := i32) (p + 32#64) _ ⋆ _) m)
    have h3 := cell32_to_region_sep (by fperm h2 : (cell (t := i32) (p + 36#64) _ ⋆ _) m)
    have h4 := cell32_to_region_sep (by fperm h3 : (cell (t := i32) (p + 104#64) _ ⋆ _) m)
    have h5 := cell32_to_region_sep (by fperm h4 : (cell (t := i32) (p + 108#64) _ ⋆ _) m)
    have h6 := eq_At_to_region_sep htl
      (by fperm h5 : (Eq ((HmacHkdf.sha256Tail acc).At (p + 40#64)) ⋆ _) m)
    have h6b : (region (p + 40#64) 64 ⋆ region p 32 ⋆ region (p + 32#64) 4 ⋆
        region (p + 36#64) 4 ⋆ region (p + 104#64) 4 ⋆ region (p + 108#64) 4 ⋆
        region (p + 112#64) 96) m := by
      have hsp64 : region (p + 40#64) 64 =
          (region (p + 40#64) r ⋆ region (p + 40#64 + BitVec.ofNat 64 r) (64 - r)) := by
        simpa [show r + (64 - r) = 64 by omega] using
          region_split (a := p + 40#64) (n1 := r) (n2 := 64 - r) (by omega)
      rw [hsp64]; fperm h6
    have h7 : region p 208 m := by
      have hsp208 : region p 208 =
          (region p 32 ⋆ region (p + 32#64) 4 ⋆ region (p + 36#64) 4 ⋆ region (p + 40#64) 64 ⋆
            region (p + 104#64) 4 ⋆ region (p + 108#64) 4 ⋆ region (p + 112#64) 96) := by
        rw [show (208 : Nat) = 32 + (4 + (4 + (64 + (4 + (4 + 96))))) from rfl,
          region_split (by decide), region_split (by decide), region_split (by decide),
          region_split (by decide), region_split (by decide), region_split (by decide)]
        simp only [BitVec.add_assoc]
        rw [show (32#64 : BitVec 64) + 4#64 = 36#64 from rfl,
          show (32#64 : BitVec 64) + (4#64 + 4#64) = 40#64 from rfl,
          show (32#64 : BitVec 64) + (4#64 + (4#64 + 64#64)) = 104#64 from rfl,
          show (32#64 : BitVec 64) + (4#64 + (4#64 + (64#64 + 4#64))) = 108#64 from rfl,
          show (32#64 : BitVec 64) + (4#64 + (4#64 + (64#64 + (4#64 + 4#64)))) = 112#64 from rfl]
        funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
      rw [hsp208]; fperm h6b
    exact h7

/-! ## 1. `bssl_transcript_init_hash_wp` (`ssl/ssl_transcript.cc:43-64`) -/

/-- `bssl_transcript_init_hash(tr, cipher_id)` verifies:
- null `tr`, sticky `tr->error != 0`, and invalid `cipher_id ∉ {0x1301, 0x1302, 0x1303}` return
  `0#32` without modifying memory;
- **idempotent re-init** (`tr->md != nullptr`): returns `1#32` iff `tr->md` matches the resolved
  `EVP_MD` and `tr->active_hash_type == cipher_id`, else `0#32`, leaving memory untouched;
- **initial hash setup** (`tr->md == nullptr`): resolves `bssl_evp_sha{256,384}`, stores `tr->md`
  and `tr->active_hash_type := cipher_id`, calls `.callInd md->init`, replays buffered
  `tr->buffer[0..buffer_len)` via `.callInd md->update` (when `buffer_len > 0`), zeroes the
  replayed buffer prefix and clears `tr->buffer_len := 0`, refining
  `Spec.BufferedTranscript.initHash`. -/
public theorem bssl_transcript_init_hash_wp
    (CtxMem : Tls13Hash → List UInt8 → BitVec 64 → Mem 64 → Prop)
    (hCtxReg : ∀ h acc p mx, CtxMem h acc p mx → region p 208 mx)
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (trPtr : BitVec 64) (cipherId : BitVec 16) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre :
      if trPtr = 0#64 then Q (0#32, ()) m
      else ∃ (tr : SSL_TRANSCRIPT) (R : Mem 64 → Prop),
        (Eq (tr.At trPtr) ⋆ R) m ∧
        if tr.error ≠ 0#32 then Q (0#32, ()) m
        else match Spec.cipherFromId? (UInt16.ofBitVec cipherId) with
        | none => Q (0#32, ()) m
        | some c =>
          let mdSym : Sym := match c.hash with
            | .sha256 => "k_evp_sha256__ro_bytes"
            | .sha384 => "k_evp_sha384__ro_bytes"
          ∃ (mdPtr : BitVec 64), ro.addr mdSym = some mdPtr ∧
          if tr.md ≠ 0#64 then
            Q (if tr.md = mdPtr ∧ tr.active_hash_type = BitVec.setWidth 32 cipherId
               then 1#32 else 0#32, ()) m
          else ∃ (buf : List UInt8) (R1 : Mem 64 → Prop) (mdV : EVP_MD) (R_ro : Mem 64 → Prop)
              (bt : BufferedTranscript),
            TranscriptMemWf tr buf ∧
            (TranscriptMem trPtr tr buf ⋆ R1) m ∧
            m.inter ro.mem = ∅ ∧ (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem ∧
            (∀ xs mu Qu Xu, MdInitSpec CtxMem c.hash xs mu Qu Xu →
              Ψ mdV.init [i64] [] xs mu Qu Xu) ∧
            (∀ xs mu Qu Xu, MdUpdateSpec CtxMem c.hash xs mu Qu Xu →
              Ψ mdV.update [i64, i64, i64] [] xs mu Qu Xu) ∧
            bt.err = false ∧ bt.md? = none ∧ bt.hashedMsgs = [] ∧
            bt.buffer = buf.take tr.buffer_len.toNat ∧
            let res := bt.initHash (UInt16.ofBitVec cipherId)
            let buf' := List.replicate tr.buffer_len.toNat 0 ++ buf.drop tr.buffer_len.toNat
            ∀ m',
              res.1 = true ∧ res.2.md? = some c.hash ∧ res.2.buffer = [] ∧
              res.2.hashedMsgs = bt.buffer ∧ res.2.toBoring = bt.toBoring.initHash c.hash →
              (TranscriptHdrMem trPtr mdPtr (BitVec.setWidth 32 cipherId) 0#32 0#64
                  tr.buffer_cap tr.buffer ⋆
                CtxMem c.hash res.2.hashedMsgs (trPtr + 40#64) ⋆
                Eq (buf'.At tr.buffer) ⋆ R1) m' →
              Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_hash_body (trPtr, cipherId, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_transcript_init_hash_body]
  by_cases htr0 : trPtr = 0#64
  · subst htr0; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right htr0] at hpre
    rcases hpre with ⟨tr, R, hmTr, hrest⟩
    rw [transcript_At_eq_hdr] at hmTr
    by_cases herr : tr.error ≠ 0#32
    · rw [ite_eq_left herr] at hrest; sym => fsteps_nogrp
    · rw [ite_eq_right herr] at hrest
      have he0 : tr.error = 0#32 := Classical.byContradiction herr
      rw [he0] at hmTr; dsimp only [TranscriptHdrMem] at hmTr
      cases hcid : Spec.cipherFromId? (UInt16.ofBitVec cipherId) with
      | none =>
        rw [hcid] at hrest
        have hne : ¬ (cipherId = 0x1301#16 ∨ cipherId = 0x1302#16 ∨ cipherId = 0x1303#16) := by
          intro h; obtain ⟨c, hc⟩ := (cipherFromId?_iff cipherId).mpr h; rw [hc] at hcid
          exact nomatch hcid
        have h1 : cipherId ≠ 0x1301#16 := fun h => hne (Or.inl h)
        have h2 : cipherId ≠ 0x1302#16 := fun h => hne (Or.inr (Or.inl h))
        have h3 : cipherId ≠ 0x1303#16 := fun h => hne (Or.inr (Or.inr h))
        sym => fsteps_nogrp; all_goals tactic =>
          first
          | exact hrest
          | (exfalso; have := zext16_32_eq (by decide) (by simpa using ‹_›); contradiction)
      | some c =>
        rw [hcid] at hrest
        rcases hrest with ⟨mdPtr, hmdAddr, hrest2⟩
        have hCases := cipherFromId?_cases hcid
        rcases hCases with ⟨hcidEq, hcEq⟩ | ⟨hcidEq, hcEq⟩ | ⟨hcidEq, hcEq⟩ <;> (
          sym => fsteps_nogrp; tactic =>
            rename_i J hJ _
            first
            | (refine wpRoInd_call_m hSha256 fun p hp => ?_
               rw [hcEq] at hmdAddr; rw [Option.some.inj (hp.symm.trans hmdAddr)])
            | (refine wpRoInd_call_m hSha384 fun p hp => ?_
               rw [hcEq] at hmdAddr; rw [Option.some.inj (hp.symm.trans hmdAddr)])
            apply hJ; dsimp only [vals, Arg.val]
            by_cases hmdNe : tr.md ≠ 0#64
            · rw [ite_eq_left hmdNe] at hrest2
              by_cases hmeq : tr.md = mdPtr
              · by_cases haeq : tr.active_hash_type = BitVec.setWidth 32 cipherId
                · simp only [hmeq, haeq, and_self, ↓reduceIte] at hrest2
                  rw [hmeq, haeq] at hmTr; sym => fsteps_nogrp
                · simp only [hmeq, haeq, and_false, ↓reduceIte] at hrest2
                  rw [hmeq] at hmTr; sym => fsteps_nogrp
              · simp only [hmeq, false_and, ↓reduceIte] at hrest2
                sym => fsteps_nogrp
            · rw [ite_eq_right hmdNe] at hrest2
              have hmd0 : tr.md = 0#64 := Classical.byContradiction hmdNe
              rcases hrest2 with ⟨buf, R1, mdV, R_ro, bt, ⟨hcap, hblLe, hbufLt⟩, hmBuf, hdisj,
                hroV, hInitInd, hUpdInd, hbtErr, hbtMd, hbtHs, hbtBuf, hQ⟩
              have hSpec :
                  let res := bt.initHash (UInt16.ofBitVec cipherId)
                  res.1 = true ∧ res.2.md? = some c.hash ∧ res.2.buffer = [] ∧
                  res.2.hashedMsgs = bt.buffer ∧ res.2.toBoring = bt.toBoring.initHash c.hash := by
                have hEq : bt.initHash (UInt16.ofBitVec cipherId) =
                    (true, { bt with md? := some c.hash, hashedMsgs := bt.buffer,
                                     buffer := [] }) := by
                  simp [BufferedTranscript.initHash, hbtErr, hbtMd, hcid]
                have hcl := BufferedTranscript.initHash_clears_buffer hbtErr hbtMd hbtHs hcid hEq
                rw [hEq]; exact ⟨rfl, hcl.2.1, hcl.1, rfl, hcl.2.2⟩
              have hResHs : (bt.initHash (UInt16.ofBitVec cipherId)).2.hashedMsgs = bt.buffer :=
                hSpec.2.2.2.1
              dsimp only [TranscriptMem] at hmBuf
              rw [transcript_At_eq_hdr, he0, hmd0] at hmBuf; clear hmTr
              have hHashRo : ∀ m1, region (trPtr + 40#64) 208 m1 → m1.inter ro.mem = ∅ :=
                region_inter_ro_of_sep hdisj
                  (eq_At_to_region_sep (bs := tr.toBytes.drop 40)
                    (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length]) (by fperm hmBuf))
              dsimp only [TranscriptHdrMem] at hmBuf
              sym => fsteps_nogrp; tactic =>
                rename_i m1 hm1 hdisj1
                have hm1' : (region (trPtr + 40#64) 208 ⋆
                    (fun mr => (TranscriptHdrMem trPtr mdPtr (BitVec.setWidth 32 cipherId) 0#32
                      tr.buffer_len tr.buffer_cap tr.buffer ⋆ Eq (buf.At tr.buffer) ⋆ R1) mr ∧
                      mr.inter ro.mem = ∅)) m1 :=
                  sep_carry_ro_disj hdisj1
                    (eq_At_to_region_sep (bs := tr.toBytes.drop 40)
                      (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])
                      (by dsimp only [TranscriptHdrMem]; fperm hm1))
                refine wpRoInd_callInd_m (Q' := fun _ m2 =>
                  (CtxMem c.hash [] (trPtr + 40#64) ⋆
                    (fun mr => (TranscriptHdrMem trPtr mdPtr (BitVec.setWidth 32 cipherId) 0#32
                      tr.buffer_len tr.buffer_cap tr.buffer ⋆ Eq (buf.At tr.buffer) ⋆ R1) mr ∧
                      mr.inter ro.mem = ∅)) m2)
                  (hInitInd _ _ _ _ ⟨_, hm1', fun _ hm2 => hm2⟩)
                  fun () m2 hm2 => ?_
                obtain ⟨hdisj2, hm2'⟩ := sep_restore_ro_disj
                  (fun mx hx => hHashRo mx (hCtxReg c.hash [] (trPtr + 40#64) mx hx)) hm2
                dsimp only [TranscriptHdrMem] at hm2'
                let buf' := List.replicate tr.buffer_len.toNat 0 ++ buf.drop tr.buffer_len.toNat
                by_cases hbl0 : tr.buffer_len = 0#64
                · rw [hbl0] at hm2'
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hSpec
                    · tactic =>
                        have hblN : tr.buffer_len.toNat = 0 := by rw [hbl0]; rfl
                        have hbtNil : bt.buffer = [] := by rw [hbtBuf, hblN, List.take_zero]
                        rw [hResHs, hbtNil, hblN, List.replicate_zero, List.drop_zero,
                          List.nil_append]
                        dsimp only [TranscriptHdrMem]; fperm hm2'
                · have hblPos : 0 < tr.buffer_len.toNat := by
                    have : tr.buffer_len.toNat ≠ 0 := fun h => hbl0 (BitVec.eq_of_toNat_eq h)
                    omega
                  sym => fsteps_nogrp; tactic =>
                    have hbufSplit := sep_bytes_split (p := tr.buffer)
                      (xs := buf.take tr.buffer_len.toNat) (ys := buf.drop tr.buffer_len.toNat)
                      (by rw [List.length_take_of_le hblLe, List.length_drop]; omega)
                      (by rw [List.take_append_drop]; fperm hm2')
                    rw [List.length_take_of_le hblLe] at hbufSplit
                    let R_upd : Mem 64 → Prop :=
                      TranscriptHdrMem trPtr mdPtr (BitVec.setWidth 32 cipherId) 0#32
                        tr.buffer_len tr.buffer_cap tr.buffer ⋆
                        Eq ((buf.drop tr.buffer_len.toNat).At
                          (tr.buffer + BitVec.ofNat 64 tr.buffer_len.toNat)) ⋆ R1
                    refine wpRoInd_callInd_m
                      (Q' := fun _ m3 =>
                        (CtxMem c.hash ([] ++ buf.take tr.buffer_len.toNat) (trPtr + 40#64) ⋆
                          Eq ((buf.take tr.buffer_len.toNat).At tr.buffer) ⋆ R_upd) m3)
                      ?_ fun _ m3 hm3 => ?_
                    · exact hUpdInd (trPtr + 40#64, tr.buffer, tr.buffer_len, ()) m2 _ _
                        ⟨[], buf.take tr.buffer_len.toNat, R_upd,
                          List.length_take_of_le hblLe,
                          (by dsimp only [R_upd, TranscriptHdrMem]; fperm hbufSplit),
                          fun _ hm3 => hm3⟩
                    dsimp only [R_upd, TranscriptHdrMem] at hm3
                    sym => fsteps_nogrp; tactic =>
                      refine wpRoInd_call_m hZero ⟨buf.take tr.buffer_len.toNat, _,
                        List.length_take_of_le hblLe, by omega,
                        (by dsimp only [Arg.val]; fperm hm3), fun m4 hm4 => ?_⟩
                      dsimp only [Arg.val] at hm4
                      have hm4m := sep_bytes_merge (p := tr.buffer)
                        (xs := List.replicate tr.buffer_len.toNat 0)
                        (ys := buf.drop tr.buffer_len.toNat)
                        (by rw [List.length_replicate, List.length_drop]; omega)
                        (by rw [List.length_replicate]; fperm hm4)
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hSpec
                        · tactic =>
                            rename_i pk hpk _ hm5
                            rw [hpk, List.nil_append, ← hbtBuf] at hm5
                            rw [hResHs]; dsimp only [TranscriptHdrMem]; fperm hm5)

/-! ## 2. `bssl_transcript_update_for_hrr_wp` (`ssl/ssl_transcript.cc:121-139`) -/
private theorem sep_inter_ro_union {A B : Mem 64 → Prop} {roMem : Mem 64}
    (hA : ∀ m1, A m1 → m1.inter roMem = ∅) (hB : ∀ m2, B m2 → m2.inter roMem = ∅) :
    ∀ m, (A ⋆ B) m → m.inter roMem = ∅ := by
  intro m hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, _, h1, h2⟩
  refine mem_inter_empty_iff.mpr fun k hk => ?_
  rw [← hu] at hk
  rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
  · exact mem_inter_empty_iff.mp (hA m1 h1) k hk1
  · exact mem_inter_empty_iff.mp (hB m2 h2) k hk2
private theorem cell64_inter_ro_of_sep {p v : BitVec 64} {R : Mem 64 → Prop}
    {roMem m : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (cell64 p v ⋆ R) m) :
    ∀ v' m1, cell64 p v' m1 → m1.inter roMem = ∅ := by
  intro v' m1 h1
  have hr : region p 8 m1 := ⟨Int.toBytes 8 v'.toInt, Int.toBytes_length 8 _, h1.symm⟩
  have hrm : (region p 8 ⋆ R) m :=
    sep_mono (fun _ hc => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hc.symm⟩) hm
  exact region_inter_ro_of_sep hdisj hrm m1 hr
private theorem cell32_inter_ro_of_sep {p : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop}
    {roMem m : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (cell (t := i32) p v ⋆ R) m) :
    ∀ v' m1, cell (t := i32) p v' m1 → m1.inter roMem = ∅ := by
  intro v' m1 h1
  rw [FC.cell_i32_eq_bytes, ChaChaPoly.bytes_eq_eq_At] at h1
  have hr : region p 4 m1 := ⟨Int.toBytes 4 v'.toInt, Int.toBytes_length 4 _, h1.symm⟩
  exact region_inter_ro_of_sep hdisj (cell32_to_region_sep hm) m1 hr
private theorem trHdr_inter_ro_of_sep {trPtr mdPtr bufLen bufCap bufPtr : BitVec 64}
    {activeType err : BitVec 32} {R : Mem 64 → Prop} {roMem m : Mem 64}
    (hdisj : m.inter roMem = ∅)
    (hm : (TranscriptHdrMem trPtr mdPtr activeType err bufLen bufCap bufPtr ⋆ R) m) :
    ∀ md' act' err' bl' bc' bp' m1,
      TranscriptHdrMem trPtr md' act' err' bl' bc' bp' m1 → m1.inter roMem = ∅ := by
  dsimp only [TranscriptHdrMem] at hm ⊢
  intro md' act' err' bl' bc' bp' m1 h1
  have c0 := cell64_inter_ro_of_sep hdisj (by fperm hm : (cell64 trPtr mdPtr ⋆ _) m) md'
  have c1 := cell32_inter_ro_of_sep hdisj
    (by fperm hm : (cell (t := i32) (trPtr + 8#64) activeType ⋆ _) m) act'
  have c2 := cell32_inter_ro_of_sep hdisj
    (by fperm hm : (cell (t := i32) (trPtr + 12#64) err ⋆ _) m) err'
  have c3 := cell64_inter_ro_of_sep hdisj (by fperm hm : (cell64 (trPtr + 16#64) bufLen ⋆ _) m) bl'
  have c4 := cell64_inter_ro_of_sep hdisj (by fperm hm : (cell64 (trPtr + 24#64) bufCap ⋆ _) m) bc'
  have c5 := cell64_inter_ro_of_sep hdisj (by fperm hm : (cell64 (trPtr + 32#64) bufPtr ⋆ _) m) bp'
  exact sep_inter_ro_union (sep_inter_ro_union (sep_inter_ro_union
    (sep_inter_ro_union (sep_inter_ro_union c0 c1) c2) c3) c4) c5 m1 h1

/-- `bssl_transcript_update_for_hrr(tr)` verifies:
- null `tr`, sticky `tr->error != 0`, and uninitialized `tr->md == nullptr` return `0#32` without
  modifying memory (refining `BoringTranscript.updateForHrr_none_of_uninit`);
- on a live transcript (`tr->error == 0`, `tr->md != nullptr`), calls `bssl_transcript_get_hash`
  into stack `old_hash[48]`, re-initializes via `.callInd tr->md->init`, feeds RFC 8446 §4.4.1
  `[0xFE, 0x00, 0x00, hlen]` and `old_hash[0..hlen)` via `.callInd tr->md->update`, wipes stack
  `old_hash[48]`, zeroes `tr->buffer[0..buffer_len)` (when `buffer != nullptr ∧ buffer_len > 0`)
  and clears `tr->buffer_len := 0`, refining `Spec.BufferedTranscript.updateForHrr` and
  `Spec.BoringTranscript.updateForHrr`. -/
public theorem bssl_transcript_update_for_hrr_wp
    (CtxMem : Tls13Hash → List UInt8 → BitVec 64 → Mem 64 → Prop)
    (hCtxReg : ∀ h acc p mx, CtxMem h acc p mx → region p 208 mx)
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (h : Tls13Hash)
    (hGetHash : Γ.Has "bssl_transcript_get_hash" (bsslTranscriptGetHashCtxSpec CtxMem h))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (trPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre :
      if trPtr = 0#64 then Q (0#32, ()) m
      else ∃ (mdPtr bufLen bufCap bufPtr : BitVec 64) (activeType err : BitVec 32)
          (R : Mem 64 → Prop),
        (TranscriptHdrMem trPtr mdPtr activeType err bufLen bufCap bufPtr ⋆ R) m ∧
        if err ≠ 0#32 ∨ mdPtr = 0#64 then Q (0#32, ()) m
        else ∃ (bt : BufferedTranscript) (buf : List UInt8) (R1 : Mem 64 → Prop)
            (mdV : EVP_MD) (R_ro : Mem 64 → Prop),
          bt.err = false ∧ bt.md? = some h ∧
          (bufPtr ≠ 0#64 ∧ bufLen ≠ 0#64 → bufLen.toNat ≤ buf.length ∧ buf.length < 2 ^ 64) ∧
          (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
            CtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆
            (if bufPtr ≠ 0#64 ∧ bufLen ≠ 0#64 then Eq (buf.At bufPtr) else emp) ⋆ R1) m ∧
          m.inter ro.mem = ∅ ∧ (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem ∧
          (∀ xs mu Qu Xu, MdInitSpec CtxMem h xs mu Qu Xu →
            Ψ mdV.init [i64] [] xs mu Qu Xu) ∧
          (∀ xs mu Qu Xu, MdUpdateSpec CtxMem h xs mu Qu Xu →
            Ψ mdV.update [i64, i64, i64] [] xs mu Qu Xu) ∧
          (∀ m0,
            (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
              CtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆
              (if bufPtr ≠ 0#64 ∧ bufLen ≠ 0#64 then Eq (buf.At bufPtr) else emp) ⋆ R1) m0 →
            Q (0#32, ()) m0) ∧
          let res := bt.updateForHrr
          let buf' := List.replicate bufLen.toNat 0 ++ buf.drop bufLen.toNat
          ∀ m',
            res.1 = true ∧ res.2.buffer = [] ∧
            res.2.hashedMsgs =
              [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen] ++ h.hash bt.hashedMsgs ∧
            (bt.buffer = [] → bt.toBoring.updateForHrr = some res.2.toBoring) →
            (TranscriptHdrMem trPtr mdPtr activeType 0#32 0#64 bufCap bufPtr ⋆
              CtxMem h res.2.hashedMsgs (trPtr + 40#64) ⋆
              (if bufPtr ≠ 0#64 ∧ bufLen ≠ 0#64 then Eq (buf'.At bufPtr) else emp) ⋆ R1) m' →
            Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_transcript_update_for_hrr_body (trPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_transcript_update_for_hrr_body]
  by_cases htr0 : trPtr = 0#64
  · subst htr0; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right htr0] at hpre
    rcases hpre with ⟨mdPtr, bufLen, bufCap, bufPtr, activeType, err, R, hmHdr, hrest⟩
    dsimp only [TranscriptHdrMem] at hmHdr
    by_cases hbad : err ≠ 0#32 ∨ mdPtr = 0#64
    · rw [ite_eq_left hbad] at hrest
      rcases hbad with herr | hmd0
      · sym => fsteps_nogrp
      · subst hmd0; by_cases herr : err = 0#32
        · subst herr; sym => fsteps_nogrp
        · sym => fsteps_nogrp
    · rw [ite_eq_right hbad] at hrest
      have he0 : err = 0#32 := Classical.byContradiction fun hc => hbad (Or.inl hc)
      have hmdNe : mdPtr ≠ 0#64 := fun hc => hbad (Or.inr hc)
      subst he0
      rcases hrest with ⟨bt, buf, R1, mdV, R_ro, hbtErr, hbtMd, hbufWf, hmLive, hdisj, hroV,
        hInitInd, hUpdInd, hQfail, hQok⟩
      clear hmHdr
      have hSpec :
          let res := bt.updateForHrr
          res.1 = true ∧ res.2.buffer = [] ∧
          res.2.hashedMsgs =
            [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen] ++ h.hash bt.hashedMsgs ∧
          (bt.buffer = [] → bt.toBoring.updateForHrr = some res.2.toBoring) := by
        have hEq : bt.updateForHrr =
            (true,
              { bt with
                hashedMsgs :=
                  [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen] ++ h.hash bt.hashedMsgs
                buffer := [] }) := by
          simp [BufferedTranscript.updateForHrr, hbtErr, hbtMd]
        refine ⟨by rw [hEq], by rw [hEq], by rw [hEq], fun hbn => ?_⟩
        rw [hEq]; exact (BufferedTranscript.updateForHrr_simulates hbtErr hbtMd hbn hEq).2
      have hResHs : bt.updateForHrr.2.hashedMsgs =
          [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen] ++ h.hash bt.hashedMsgs :=
        hSpec.2.2.1
      have hHdrRo := trHdr_inter_ro_of_sep hdisj (by fperm hmLive)
      have hHashRo : ∀ m1, region (trPtr + 40#64) 208 m1 → m1.inter ro.mem = ∅ :=
        region_inter_ro_of_sep hdisj
          (sep_mono (fun mx hx => hCtxReg h bt.hashedMsgs (trPtr + 40#64) mx hx)
            (by fperm hmLive : (CtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ _) m))
      let bufPred : Mem 64 → Prop :=
        if bufPtr ≠ 0#64 ∧ bufLen ≠ 0#64 then Eq (buf.At bufPtr) else emp
      change (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
        CtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ bufPred ⋆ R1) m at hmLive
      dsimp only [TranscriptHdrMem] at hmLive
      sym => fsteps_nogrp; tactic =>
        rename_i pk_oh _ _ hm_ohz _ hlPtr _ _ _ _ _ _ done_hl hdone_hl _ hm_hlz hdisj_hlz
        refine bind_stack_ptr hm_ohz fun ohPtr hohEq => ?_; subst hohEq
        refine bind_mem hm_hlz fun m_hlz hm_hlzEq => ?_
        rw [← hm_hlzEq] at hdisj_hlz hm_hlz ⊢
        have hm_all := sep_eq_m_elim (sep_eq_m_elim hmLive hm_ohz) hm_hlz
        have hpk_ohL : pk_oh.length = 48 := by omega
        have hOhRo : ∀ m1, region ohPtr 48 m1 → m1.inter ro.mem = ∅ :=
          region_inter_ro_of_sep hdisj_hlz (eq_At_to_region_sep hpk_ohL (by fperm hm_all))
        have hHl0 : Eq ((Int.toBytes 8 (0#64).toInt).At hlPtr) = cell64 hlPtr 0#64 := rfl
        rw [hHl0] at hm_all
        have hHlRo : ∀ v' m1, cell64 hlPtr v' m1 → m1.inter ro.mem = ∅ :=
          cell64_inter_ro_of_sep hdisj_hlz (by fperm hm_all)
        have hm_gh : (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
            CtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ region ohPtr 48 ⋆ cell64 hlPtr 0#64 ⋆
            (fun mr => (bufPred ⋆ R1) mr ∧ mr.inter ro.mem = ∅)) m_hlz := by
          have hregOh : (region ohPtr 48 ⋆
              (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
                CtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ cell64 hlPtr 0#64 ⋆
                bufPred ⋆ R1)) m_hlz :=
            eq_At_to_region_sep hpk_ohL (by dsimp only [TranscriptHdrMem]; fperm hm_all)
          have hc := sep_carry_ro_disj hdisj_hlz
            (by fperm hregOh :
              ((TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
                CtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ region ohPtr 48 ⋆ cell64 hlPtr 0#64) ⋆
                (bufPred ⋆ R1)) m_hlz)
          fperm hc
        refine wpRoInd_call_m hGetHash ⟨mdPtr, bufLen, bufCap, bufPtr, 0#64, activeType,
          bt.hashedMsgs, (fun mr => (bufPred ⋆ R1) mr ∧ mr.inter ro.mem = ∅),
          hmdNe, hm_gh, fun m1 rc hrc => ?_⟩
        rcases hrc with ⟨rfl, hm1⟩ | ⟨rfl, hm1⟩
        · -- `bssl_transcript_get_hash` returned 0: reclaim `hlen[8]` and `old_hash[48]`
          have hm1' : (region hlPtr 8 ⋆ (region ohPtr 48 ⋆
              (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
                CtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ bufPred ⋆ R1))) m1 := by
            have hno := sep_mono (fun _ h => h.1)
              (by fperm hm1 : ((fun mr => (bufPred ⋆ R1) mr ∧ mr.inter ro.mem = ∅) ⋆ _) m1)
            have hregHl : (region hlPtr 8 ⋆ _) m1 :=
              sep_mono (fun _ hc => ⟨Int.toBytes 8 (0#64).toInt, Int.toBytes_length 8 _,
                hc.symm⟩) (by fperm hno : (cell64 hlPtr 0#64 ⋆ _) m1)
            fperm hregHl
          sym => fsteps_nogrp; tactic =>
            obtain ⟨m2, hm2s, hm2p⟩ := sep_region_reclaim_l hm1'
            refine ⟨m2, hm2s, ?_⟩
            sym => fsteps_nogrp; tactic =>
              obtain ⟨m3, hm3s, hm3p⟩ := sep_region_reclaim_l hm2p
              refine ⟨m3, hm3s, ?_⟩
              sym => fsteps_nogrp; tactic => exact hQfail m3 hm3p
        · -- `bssl_transcript_get_hash` returned 1: construct `hdr[4]`, re-init, 2 updates, wipe
          have hdisj1 : m1.inter ro.mem = ∅ := by
            have hOh1 : ∀ mx, (Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
                region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) mx →
                mx.inter ro.mem = ∅ := by
              intro mx hmx
              have hr1 : (region ohPtr h.digestLen ⋆
                  region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) mx :=
                eq_At_to_region_sep (h.hash_length bt.hashedMsgs) hmx
              have hsp48 : region ohPtr 48 =
                  (region ohPtr h.digestLen ⋆
                    region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) := by
                have hsum : h.digestLen + (48 - h.digestLen) = 48 := by cases h <;> decide
                simpa [hsum] using region_split (a := ohPtr) (n1 := h.digestLen)
                  (n2 := 48 - h.digestLen) (by omega)
              exact hOhRo mx (hsp48.symm ▸ hr1)
            exact (sep_restore_ro_disj
              (sep_inter_ro_union (sep_inter_ro_union (sep_inter_ro_union
                (hHdrRo mdPtr activeType 0#32 bufLen bufCap bufPtr)
                (fun mx hx => hHashRo mx (hCtxReg h bt.hashedMsgs (trPtr + 40#64) mx hx)))
                hOh1) (hHlRo (BitVec.ofNat 64 h.digestLen)))
              (by fperm hm1)).1
          have hm1' : (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
              CtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆
              Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
              region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
              cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufPred ⋆ R1) m1 := by
            have hno := sep_mono (fun _ h => h.1)
              (by fperm hm1 : ((fun mr => (bufPred ⋆ R1) mr ∧ mr.inter ro.mem = ∅) ⋆ _) m1)
            fperm hno
          dsimp only [TranscriptHdrMem] at hm1'
          sym => fsteps_nogrp; tactic =>
            rename_i hpk1 _ _ _ _ _ hpk2 _ _ _ _ pk3 hpk3 _ hm2a hdisj2a
            refine bind_stack_ptr hm2a fun hdrPtr hhdrEqPtr => ?_; subst hhdrEqPtr
            have hpk3Val : pk3 = [254, 0, 0, 0] := by rw [hpk3, hpk2, hpk1]; decide
            rw [hpk3Val] at hm2a
            have hm2a_all := sep_eq_m_elim hm1' hm2a; clear hm2a
            sym => fsteps_nogrp; tactic =>
              rename_i pk_hdr hpk_hdr hpk_hdrL hm2 hdisj2
              refine bind_mem hm2 fun m2 hm2Eq => ?_
              rw [← hm2Eq] at hdisj2 hm2 ⊢
              let hdr4 : List UInt8 :=
                [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen]
              have hhdrEq : pk_hdr = hdr4 := by
                rw [hpk_hdr]; cases h <;> decide
              rw [hhdrEq] at hm2
              have hHdr4Ro : ∀ m1, region hdrPtr 4 m1 → m1.inter ro.mem = ∅ :=
                region_inter_ro_of_sep hdisj2
                  (eq_At_to_region_sep (bs := hdr4) rfl (by fperm hm2))
              let R_i := fun mr => (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap
                bufPtr ⋆ Eq (hdr4.At hdrPtr) ⋆ Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
                region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufPred ⋆ R1) mr ∧
                mr.inter ro.mem = ∅
              have hm2_init : (region (trPtr + 40#64) 208 ⋆ R_i) m2 :=
                sep_carry_ro_disj hdisj2
                  (sep_mono (fun mx hx => hCtxReg h bt.hashedMsgs (trPtr + 40#64) mx hx)
                    (by dsimp only [TranscriptHdrMem, hdr4]; fperm hm2))
              refine wpRoInd_callInd_m
                (Q' := fun _ m3 => (CtxMem h [] (trPtr + 40#64) ⋆ R_i) m3)
                ?_ fun _ m3 hm3 => ?_
              · exact hInitInd (trPtr + 40#64, ()) m2 _ _ ⟨R_i, hm2_init, fun _ hm3 => hm3⟩
              obtain ⟨hdisj3, hm3'⟩ := sep_restore_ro_disj
                (fun mx hx => hHashRo mx (hCtxReg h [] (trPtr + 40#64) mx hx)) hm3
              dsimp only [TranscriptHdrMem] at hm3'
              sym => fsteps_nogrp; tactic =>
                let R_u1 := fun mr => (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap
                  bufPtr ⋆ Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
                  region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                  cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufPred ⋆ R1) mr ∧
                  mr.inter ro.mem = ∅
                have hm3_u1 : (CtxMem h [] (trPtr + 40#64) ⋆ Eq (hdr4.At hdrPtr) ⋆ R_u1) m3 := by
                  have hc := sep_carry_ro_disj hdisj3
                    (by dsimp only [TranscriptHdrMem]; fperm hm3' :
                      ((CtxMem h [] (trPtr + 40#64) ⋆ Eq (hdr4.At hdrPtr)) ⋆
                        (TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
                          Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
                          region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                          cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufPred ⋆ R1)) m3)
                  fperm hc
                refine wpRoInd_callInd_m
                  (Q' := fun _ m4 =>
                    (CtxMem h ([] ++ hdr4) (trPtr + 40#64) ⋆ Eq (hdr4.At hdrPtr) ⋆ R_u1) m4)
                  ?_ fun _ m4 hm4 => ?_
                · exact hUpdInd (trPtr + 40#64, hdrPtr, 4#64, ()) m3 _ _
                    ⟨[], hdr4, R_u1, rfl, hm3_u1, fun _ hm4 => hm4⟩
                obtain ⟨hdisj4, hm4'⟩ := sep_restore_ro_disj
                  (sep_inter_ro_union
                    (fun mx hx => hHashRo mx (hCtxReg h ([] ++ hdr4) (trPtr + 40#64) mx hx))
                    (fun mx (hx : Eq (hdr4.At hdrPtr) mx) => hHdr4Ro mx ⟨hdr4, rfl, hx.symm⟩))
                  (by fperm hm4)
                dsimp only [TranscriptHdrMem] at hm4'
                sym => fsteps_nogrp; tactic =>
                  have hdlMod : (BitVec.ofNat 64 h.digestLen).toNat = h.digestLen := by
                    cases h <;> decide
                  let R_u2 : Mem 64 → Prop :=
                    TranscriptHdrMem trPtr mdPtr activeType 0#32 bufLen bufCap bufPtr ⋆
                      Eq (hdr4.At hdrPtr) ⋆
                      region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                      cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufPred ⋆ R1
                  refine wpRoInd_callInd_m
                    (Q' := fun _ m5 =>
                      (CtxMem h ([] ++ hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64) ⋆
                        Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆ R_u2) m5)
                    ?_ fun _ m5 hm5 => ?_
                  · exact hUpdInd (trPtr + 40#64, ohPtr, BitVec.ofNat 64 h.digestLen, ()) m4 _ _
                      ⟨[] ++ hdr4, h.hash bt.hashedMsgs, R_u2,
                        by rw [h.hash_length, hdlMod],
                        (by dsimp only [R_u2, TranscriptHdrMem]; fperm hm4'), fun _ hm5 => hm5⟩
                  dsimp only [R_u2] at hm5
                  rw [List.nil_append] at hm5
                  obtain ⟨ohPad, hohPadL, hm5p⟩ := region_to_eq_At
                    (p := ohPtr + BitVec.ofNat 64 h.digestLen) (n := 48 - h.digestLen)
                    (by fperm hm5)
                  have hm5m := sep_bytes_merge (p := ohPtr) (xs := h.hash bt.hashedMsgs)
                    (ys := ohPad) (by rw [h.hash_length, hohPadL]; cases h <;> decide)
                    (by rw [h.hash_length]; fperm hm5p)
                  have hohAllL : (h.hash bt.hashedMsgs ++ ohPad).length = 48 := by
                    rw [List.length_append, h.hash_length, hohPadL]; cases h <;> decide
                  sym => fsteps_nogrp; tactic =>
                    refine wpRoInd_call_m hZero ⟨h.hash bt.hashedMsgs ++ ohPad, _,
                      (by dsimp only [Arg.val]; exact hohAllL), by decide,
                      (by dsimp only [Arg.val]; fperm hm5m), fun m6 hm6 => ?_⟩
                    dsimp only [Arg.val] at hm6
                    rw [show (48 : BitVec 64).toNat = 48 from rfl] at hm6
                    have hm6r := eq_At_to_region_sep (bs := List.replicate 48 0) (n := 48)
                      (List.length_replicate ..) hm6
                    clear hm6
                    dsimp only [TranscriptHdrMem] at hm6r
                    by_cases hbufClr : bufPtr ≠ 0#64 ∧ bufLen ≠ 0#64
                    · obtain ⟨hbpNe, hblNe⟩ := hbufClr
                      obtain ⟨hblLe, hbufLt⟩ := hbufWf ⟨hbpNe, hblNe⟩
                      have hblPos : 0 < bufLen.toNat := by
                        have : bufLen.toNat ≠ 0 := fun hz => hblNe (BitVec.eq_of_toNat_eq hz)
                        omega
                      dsimp only [bufPred] at hm6r
                      rw [ite_eq_left ⟨hbpNe, hblNe⟩] at hm6r
                      sym => fsteps_nogrp; tactic =>
                        have hbufSp := sep_bytes_split (p := bufPtr)
                          (xs := buf.take bufLen.toNat) (ys := buf.drop bufLen.toNat)
                          (by rw [List.length_take_of_le hblLe, List.length_drop]; omega)
                          (by rw [List.take_append_drop]; fperm hm6r)
                        rw [List.length_take_of_le hblLe] at hbufSp
                        refine wpRoInd_call_m (S := bsslMemzeroSpec) (f := "bssl_memzero_u8")
                          hZero ⟨buf.take bufLen.toNat, _,
                          List.length_take_of_le hblLe, by omega,
                          (by dsimp only [Arg.val]; fperm hbufSp), fun m7 hm7 => ?_⟩
                        dsimp only [Arg.val] at hm7
                        have hm7m := sep_bytes_merge (p := bufPtr)
                          (xs := List.replicate bufLen.toNat 0) (ys := buf.drop bufLen.toNat)
                          (by rw [List.length_replicate, List.length_drop]; omega)
                          (by rw [List.length_replicate]; fperm hm7)
                        sym => fsteps_nogrp; tactic =>
                          rename_i pkB hpkB _ hm8
                          refine bind_mem hm8 fun m8 hm8Eq => ?_
                          rw [← hm8Eq] at hm8 ⊢
                          have hm8r : (region hdrPtr 4 ⋆ (region hlPtr 8 ⋆ (region ohPtr 48 ⋆
                              (TranscriptHdrMem trPtr mdPtr activeType 0#32 0#64 bufCap bufPtr ⋆
                                CtxMem h (hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64) ⋆
                                Eq ((List.replicate bufLen.toNat 0 ++ buf.drop bufLen.toNat).At
                                  bufPtr) ⋆ R1)))) m8 := by
                            have hrHdr := eq_At_to_region_sep (bs := hdr4) (n := 4) rfl
                              (by fperm hm8 : (Eq (hdr4.At hdrPtr) ⋆ _) m8)
                            have hrHl : (region hlPtr 8 ⋆ _) m8 :=
                              sep_mono (fun _ hc =>
                                ⟨Int.toBytes 8 (BitVec.ofNat 64 h.digestLen).toInt,
                                 Int.toBytes_length 8 _, hc.symm⟩)
                                (by fperm hrHdr : (cell64 hlPtr _ ⋆ _) m8)
                            rw [hpkB] at hrHl
                            dsimp only [TranscriptHdrMem]; fperm hrHl
                          obtain ⟨m9, hm9s, hm9p⟩ := sep_region_reclaim_l hm8r
                          refine ⟨m9, hm9s, ?_⟩
                          sym => fsteps_nogrp; tactic =>
                            obtain ⟨m10, hm10s, hm10p⟩ := sep_region_reclaim_l hm9p
                            refine ⟨m10, hm10s, ?_⟩
                            sym => fsteps_nogrp; tactic =>
                              obtain ⟨m11, hm11s, hm11p⟩ := sep_region_reclaim_l hm10p
                              refine ⟨m11, hm11s, ?_⟩
                              sym => fsteps_nogrp; tactic =>
                                refine hQok m11 hSpec ?_
                                rw [ite_eq_left ⟨hbpNe, hblNe⟩, hResHs]; fperm hm11p
                    · have hnot : ¬ (bufPtr ≠ 0#64 ∧ bufLen ≠ 0#64) := hbufClr
                      dsimp only [bufPred] at hm6r
                      rw [ite_eq_right hnot] at hm6r
                      have hcases : bufPtr = 0#64 ∨ (bufPtr ≠ 0#64 ∧ bufLen = 0#64) := by
                        by_cases hbp : bufPtr = 0#64
                        · exact Or.inl hbp
                        · exact Or.inr ⟨hbp, Classical.byContradiction fun hbl => hnot ⟨hbp, hbl⟩⟩
                      rcases hcases with hbpEq | ⟨hbpNe, hblEq⟩ <;> (
                        (try rw [hbpEq] at hm6r); (try rw [hblEq] at hm6r)
                        sym => fsteps_nogrp; tactic =>
                          rename_i hm8
                          refine bind_mem hm8 fun m8 hm8Eq => ?_
                          rw [← hm8Eq] at hm8 ⊢
                          have hm8r : (region hdrPtr 4 ⋆ (region hlPtr 8 ⋆ (region ohPtr 48 ⋆
                              (TranscriptHdrMem trPtr mdPtr activeType 0#32 0#64 bufCap bufPtr ⋆
                                CtxMem h (hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64) ⋆
                                emp ⋆ R1)))) m8 := by
                            have hrHdr := eq_At_to_region_sep (bs := hdr4) (n := 4) rfl
                              (by fperm hm8 : (Eq (hdr4.At hdrPtr) ⋆ _) m8)
                            have hrHl : (region hlPtr 8 ⋆ _) m8 :=
                              sep_mono (fun _ hc =>
                                ⟨Int.toBytes 8 (BitVec.ofNat 64 h.digestLen).toInt,
                                 Int.toBytes_length 8 _, hc.symm⟩)
                                (by fperm hrHdr : (cell64 hlPtr _ ⋆ _) m8)
                            dsimp only [TranscriptHdrMem]; (try rw [hbpEq]); fperm hrHl
                          obtain ⟨m9, hm9s, hm9p⟩ := sep_region_reclaim_l hm8r
                          refine ⟨m9, hm9s, ?_⟩
                          sym => fsteps_nogrp; tactic =>
                            obtain ⟨m10, hm10s, hm10p⟩ := sep_region_reclaim_l hm9p
                            refine ⟨m10, hm10s, ?_⟩
                            sym => fsteps_nogrp; tactic =>
                              obtain ⟨m11, hm11s, hm11p⟩ := sep_region_reclaim_l hm10p
                              refine ⟨m11, hm11s, ?_⟩
                              sym => fsteps_nogrp; tactic =>
                                refine hQok m11 hSpec ?_
                                rw [ite_eq_right hnot, hResHs]; fperm hm11p)

/-! ## 3. Positive `bssl_tls13_hkdf_expand_label_wp` (`ssl/tls13_enc.cc:100-138`) -/

/-- Unified RFC 5869 forward HKDF-Expand loop state for SHA-256 and SHA-384. -/
@[expose] public def tls13HkdfLoopState (h : Tls13Hash) (prk info : List UInt8) (outLen : Nat) :
    Nat → List UInt8 × List UInt8 :=
  match h with
  | .sha256 => HmacHkdf.hkdfExpandLoopState prk info outLen
  | .sha384 => Sha384.Spec.hkdfExpandLoopState384 prk info outLen
private theorem tls13HkdfLoopState_zero (h : Tls13Hash) (prk info : List UInt8) (outLen : Nat) :
    tls13HkdfLoopState h prk info outLen 0 = ([], []) := by
  cases h <;> rfl
private theorem tls13HkdfLoopState_succ (h : Tls13Hash) (prk info : List UInt8)
    (outLen idx : Nat) :
    let (acc, prevT) := tls13HkdfLoopState h prk info outLen idx
    let ti := h.hmac prk (prevT ++ info ++ [UInt8.ofNat (idx + 1)])
    let takeLen := min h.digestLen (outLen - h.digestLen * idx)
    tls13HkdfLoopState h prk info outLen (idx + 1) = (acc ++ ti.take takeLen, ti) := by
  cases h <;> rfl
private theorem tls13HkdfLoopState_fst_length (h : Tls13Hash) (prk info : List UInt8)
    (outLen idx : Nat) (hle : idx ≤ (outLen + h.digestLen - 1) / h.digestLen) :
    (tls13HkdfLoopState h prk info outLen idx).1.length = min (h.digestLen * idx) outLen := by
  cases h with
  | sha256 => exact HmacHkdf.hkdfExpandLoopState_fst_length prk info outLen idx hle
  | sha384 => exact Sha384.Spec.hkdfExpandLoopState384_fst_length prk info outLen idx hle
private theorem tls13HkdfLoopState_snd_length (h : Tls13Hash) (prk info : List UInt8)
    (outLen idx : Nat) :
    (tls13HkdfLoopState h prk info outLen idx).2.length = if idx = 0 then 0 else h.digestLen := by
  cases h with
  | sha256 => exact HmacHkdf.hkdfExpandLoopState_snd_length prk info outLen idx
  | sha384 => exact Sha384.Spec.hkdfExpandLoopState384_snd_length prk info outLen idx
private theorem tls13HkdfLoopState_eq_hkdfExpand (h : Tls13Hash) (prk info : List UInt8)
    (outLen : Nat) :
    (tls13HkdfLoopState h prk info outLen ((outLen + h.digestLen - 1) / h.digestLen)).1 =
      h.hkdfExpand prk info outLen := by
  cases h with
  | sha256 => exact HmacHkdf.hkdfExpandLoopState_eq_hkdfExpand prk info outLen
  | sha384 => exact Sha384.Spec.hkdfExpandLoopState384_eq_hkdfExpandSha384 prk info outLen
attribute [irreducible] tls13HkdfLoopState
private theorem tls13HkdfExpandLabel_zero (h : Tls13Hash) (sec lbl hsh : List UInt8) :
    Tls13.hkdfExpandLabel h sec lbl hsh 0 = [] := by
  cases h <;> rfl

/-- Exact RFC 8446 §7.1 `HkdfLabel` framing equivalence & length (`10 + |label| + |hash|`). -/
public theorem hkdfLabel_framing_eq (outLen : Nat) (lbl hsh : List UInt8) :
    CbsCbb.encodeHkdfLabel outLen lbl hsh =
      Spec.encodeU16BE outLen ++ [UInt8.ofNat (6 + lbl.length)] ++
        [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] ++ lbl ++ [UInt8.ofNat hsh.length] ++ hsh ∧
    (CbsCbb.encodeHkdfLabel outLen lbl hsh).length = 10 + lbl.length + hsh.length := by
  have htls : CbsCbb.asciiBytes "tls13 " = [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] := by decide
  refine ⟨by simp [CbsCbb.encodeHkdfLabel, CbsCbb.encodeU16BE, Spec.encodeU16BE, htls], ?_⟩
  simp [CbsCbb.encodeHkdfLabel, CbsCbb.encodeU16BE, htls]; omega
private theorem wpRoInd_while_record_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]} {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ st ml, Inv st ml → J (proj st) ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64), Inv st ml →
      (∀ st' ml', μ st' < μ st → Inv st' ml' → J (proj st') ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  cases hcons : bodies (J, ()) with
  | cons b _ =>
    have hc' : ∀ xs ml, wpRoInd ro Γ Ψ Q X (b xs) ml → J xs ml := by rw [hcons] at hc; exact hc.1
    have hP : ∀ n st ml, μ st = n → Inv st ml → J (proj st) ml := by
      intro n; induction n using Nat.strongRecOn with
      | _ n ih =>
        intro st ml hμ hi; refine hc' (proj st) ml ?_
        have hb := hbody J st ml hi fun st' ml' hlt hi' => ih (μ st') (hμ ▸ hlt) st' ml' rfl hi'
        simpa only [hcons, Blocks.get] using hb
    exact hentry J fun st ml hi => hP (μ st) st ml rfl hi
private theorem wpRoInd_zero_init_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {k : Expr Val Cont rs}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n < 2 ^ 64) (hlen : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At p) ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [[i64]]) (fun Js => .cons (fun idx =>
      .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl,
              args := (.var idx.1, .imm (BitVec.ofNat 64 n), ()) } fun c =>
      .jnz (.var c.1)
        (.let_ { sig := [i64, i64], code := .add i64, args := (.var p, .var idx.1, ()) } fun a =>
         .store (t := i8) (.imm 0#8) (.var a.1)
           (.let_ { sig := [i64, i64], code := .add i64, args := (.var idx.1, .imm 1#64, ()) }
             fun i1 => .jump Js.1 (.var i1.1, ()))) k) .nil)
      (fun Js => .jump Js.1 (.imm 0#64, ()))) m := by
  refine wpRoInd_while_record_mem (α := Nat) (fun i => (BitVec.ofNat 64 i, ())) (fun i => n - i)
    (fun i ml => i ≤ n ∧ (Eq ((List.replicate i 0 ++ bs.drop i).At p) ⋆ R) ml)
    (fun J hJ => hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    (fun J i ml ⟨hi, hml⟩ ih => ?_)
  dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64, i8]
  constructor
  · intro hlt
    have hi_lt : i < n := by
      change BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = true at hlt
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt hn, decide_eq_true_eq] at hlt; exact hlt
    have hcurL : (List.replicate i 0 ++ bs.drop i).length = n := by
      simp [List.length_drop, hlen]; omega
    obtain ⟨hst, hml'⟩ := store_byte_off p (List.replicate i 0 ++ bs.drop i) n i 0#8 R ml hcurL
      hi_lt hn hml
    have hset : (List.replicate i 0 ++ bs.drop i).set i (UInt8.ofNat (0#8).toNat) =
        List.replicate (i + 1) 0 ++ bs.drop (i + 1) := by
      rw [show UInt8.ofNat (0#8).toNat = (0 : UInt8) from rfl,
        List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
        List.drop_eq_getElem_cons (by omega : i < bs.length), List.set_cons_zero,
        List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hset] at hml'
    refine ⟨hst, ?_⟩
    dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
    rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from BitVec.eq_of_toNat_eq
      (by simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)])]
    exact ih (i + 1) _ (by omega) ⟨by omega, hml'⟩
  · intro hge
    have hi_eq : i = n := by
      change BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = false at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt hn, decide_eq_false_iff_not] at hge; omega
    subst hi_eq; rw [← hlen, List.drop_length, List.append_nil, hlen] at hml
    exact hk ml hml
private theorem wpRoInd_let_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} (hk : wpRoInd ro Γ Ψ Q X (k (a.val + b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (a, b, ()) } k) m := hk
private theorem wpRoInd_zero_i64_at {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p off : BitVec 64} {n : Nat} {k : Expr Val Cont rs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) (hfit : off.toNat + 8 ≤ n)
    (hn : n < 2 ^ 64) (hk : ∀ m', (region p n ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (.imm 0#64) (.var (p + off)) k) m := by
  have hoff : BitVec.ofNat 64 off.toNat = off := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsp : region p n =
      (region p off.toNat ⋆ (region (p + off) 8 ⋆
        region (p + off + 8#64) (n - (off.toNat + 8)))) := by
    have h1 : region p n = (region p off.toNat ⋆ region (p + off) (n - off.toNat)) := by
      simpa [show off.toNat + (n - off.toNat) = n by omega, hoff] using
        region_split (a := p) (n1 := off.toNat) (n2 := n - off.toNat) (by omega)
    have h2 : region (p + off) (n - off.toNat) =
        (region (p + off) 8 ⋆ region (p + off + 8#64) (n - (off.toNat + 8))) := by
      simpa [show 8 + (n - (off.toNat + 8)) = n - off.toNat by omega] using
        region_split (a := p + off) (n1 := 8) (n2 := n - (off.toNat + 8)) (by omega)
    rw [h1, h2]
  rw [hsp] at hm
  have hc := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
    (by fperm hm : (region (p + off) 8 ⋆ _) m)
  rw [sep_ex_l] at hc; obtain ⟨v0, hc⟩ := hc
  obtain ⟨hst, hm'⟩ := store_cell (t := i64) 0#64 (by decide) hc
  refine ⟨hst, hk _ ?_⟩
  have hr8 : (region (p + off) 8 ⋆ _) (storeMem m i64 (p + off) 0#64) :=
    sep_mono (fun _ h => by
      rw [FC.cell_i64_eq] at h
      exact ⟨Int.toBytes 8 (0#64).toInt, Int.toBytes_length 8 _, h.symm⟩) hm'
  dsimp only [Arg.val]; rw [hsp]; fperm hr8
private theorem wpRoInd_zero_i64_at0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {k : Expr Val Cont rs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) (hfit : 8 ≤ n) (hn : n < 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (.imm 0#64) (.var p) k) m := by
  have h := wpRoInd_zero_i64_at (off := 0#64) hm (by simp; omega) hn hk
  simpa only [BitVec.add_zero] using h
private theorem bv64_add_ofNat {a b : Nat} (hlt : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hlt]
private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact hle)]
  simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
private theorem eq_nil_At_eq_emp (p : BitVec 64) : Eq (([] : List UInt8).At p) = emp := by
  rw [← ChaChaPoly.bytes_eq_eq_At, FC.bytes_nil]
private theorem region_zero_eq_emp (p : BitVec 64) : region p 0 = emp := by
  funext m; apply propext; constructor
  · rintro ⟨bs, hl, rfl⟩; rw [List.eq_nil_of_length_eq_zero hl, ← eq_nil_At_eq_emp p]
  · intro hm; rw [← eq_nil_At_eq_emp p] at hm; exact ⟨[], rfl, hm.symm⟩
private theorem hkdf_u8_hi (v : BitVec 64) :
    UInt8.ofNat (BitVec.setWidth 8 ((v >>> (8 : BitVec 64)) &&& 255#64)).toNat =
      UInt8.ofNat ((v.toNat / 256) % 256) := by
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#64 : BitVec 64).toNat = 255 from rfl, show (2 : Nat) ^ 8 = 256 from rfl,
    show ∀ x : Nat, x &&& 255 = x % 256 from fun x => Nat.and_two_pow_sub_one_eq_mod x 8,
    Nat.mod_mod]
  change (v >>> (8 : Nat)).toNat % 256 = v.toNat / 256 % 256
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem hkdf_u8_lo (v : BitVec 64) :
    UInt8.ofNat (BitVec.setWidth 8 (v &&& 255#64)).toNat = UInt8.ofNat (v.toNat % 256) := by
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#64 : BitVec 64).toNat = 255 from rfl,
    show ∀ x : Nat, x &&& 255 = x % 256 from fun x => Nat.and_two_pow_sub_one_eq_mod x 8,
    Nat.mod_mod]
private theorem hkdf_u8_add6 (v : BitVec 64) (hv : v.toNat ≤ 249) :
    UInt8.ofNat (BitVec.setWidth 8 (6#64 + v)).toNat = UInt8.ofNat (6 + v.toNat) := by
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, show (6#64 : BitVec 64).toNat = 6 from rfl,
    Nat.mod_eq_of_lt (by omega : 6 + v.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 6 + v.toNat < 2 ^ 8)]
private theorem hkdf_u8_ctr (k : Nat) (hk : k ≤ 255) :
    UInt8.ofNat (BitVec.setWidth 8 (BitVec.ofNat 32 k &&& 255#32)).toNat = UInt8.ofNat k := by
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show (255#32 : BitVec 32).toNat = 255 from rfl,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    show ∀ x : Nat, x &&& 255 = x % 256 from fun x => Nat.and_two_pow_sub_one_eq_mod x 8,
    Nat.mod_eq_of_lt (by omega : k < 256)]
private theorem hkdf_prefix9_merge {p : BitVec 64} {outLen lblLen : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hlbl : lblLen.toNat ≤ 249)
    (hm : (cell (t := i8) (p + 48#64)
        (BitVec.setWidth 8 ((outLen >>> (8 : BitVec 64)) &&& 255#64)) ⋆
      cell (t := i8) (p + 49#64) (BitVec.setWidth 8 (outLen &&& 255#64)) ⋆
      cell (t := i8) (p + 50#64) (BitVec.setWidth 8 (6#64 + lblLen)) ⋆
      cell (t := i8) (p + 51#64) 0x74#8 ⋆ cell (t := i8) (p + 52#64) 0x6c#8 ⋆
      cell (t := i8) (p + 53#64) 0x73#8 ⋆ cell (t := i8) (p + 54#64) 0x31#8 ⋆
      cell (t := i8) (p + 55#64) 0x33#8 ⋆ cell (t := i8) (p + 56#64) 0x20#8 ⋆ R) m) :
    (Eq ((Spec.encodeU16BE outLen.toNat ++ [UInt8.ofNat (6 + lblLen.toNat)] ++
      [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20]).At (p + 48#64)) ⋆ R) m := by
  have toB (q : BitVec 64) (v : BitVec 8) :
      cell (t := i8) q v = Eq ([UInt8.ofNat v.toNat].At q) := by
    rw [byte_At_eq_cell_i8]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [toB, toB, toB, toB, toB, toB, toB, toB, toB,
    hkdf_u8_hi outLen, hkdf_u8_lo outLen, hkdf_u8_add6 lblLen hlbl] at hm
  let b0 := UInt8.ofNat ((outLen.toNat / 256) % 256)
  let b1 := UInt8.ofNat (outLen.toNat % 256)
  let b2 := UInt8.ofNat (6 + lblLen.toNat)
  have m1 (xs : List UInt8) (b : UInt8) (R' : Mem 64 → Prop) (hfit : xs.length + 1 ≤ 2 ^ 64)
      (h : (Eq (xs.At (p + 48#64)) ⋆ Eq ([b].At (p + 48#64 + BitVec.ofNat 64 xs.length)) ⋆ R') m) :
      (Eq ((xs ++ [b]).At (p + 48#64)) ⋆ R') m := sep_bytes_merge hfit h
  have h0 := m1 [b0] b1 _ (by simp) (by simp only [List.length_singleton, BitVec.add_assoc,
    show (48#64 : BitVec 64) + 1#64 = 49#64 from rfl]; fperm hm)
  have h1 := m1 [b0, b1] b2 _ (by simp) (by simp only [List.length_cons, List.length_nil,
    BitVec.add_assoc, show (48#64 : BitVec 64) + 2#64 = 50#64 from rfl]; fperm h0)
  have h2 := m1 [b0, b1, b2] 0x74 _ (by simp) (by simp only [List.length_cons, List.length_nil,
    BitVec.add_assoc, show (48#64 : BitVec 64) + 3#64 = 51#64 from rfl]; fperm h1)
  have h3 := m1 [b0, b1, b2, 0x74] 0x6c _ (by simp) (by simp only [List.length_cons,
    List.length_nil, BitVec.add_assoc, show (48#64 : BitVec 64) + 4#64 = 52#64 from rfl]; fperm h2)
  have h4 := m1 [b0, b1, b2, 0x74, 0x6c] 0x73 _ (by simp) (by simp only [List.length_cons,
    List.length_nil, BitVec.add_assoc, show (48#64 : BitVec 64) + 5#64 = 53#64 from rfl]; fperm h3)
  have h5 := m1 [b0, b1, b2, 0x74, 0x6c, 0x73] 0x31 _ (by simp) (by simp only [List.length_cons,
    List.length_nil, BitVec.add_assoc, show (48#64 : BitVec 64) + 6#64 = 54#64 from rfl]; fperm h4)
  have h6 := m1 [b0, b1, b2, 0x74, 0x6c, 0x73, 0x31] 0x33 _ (by simp)
    (by simp only [List.length_cons, List.length_nil, BitVec.add_assoc,
      show (48#64 : BitVec 64) + 7#64 = 55#64 from rfl]; fperm h5)
  have h7 := m1 [b0, b1, b2, 0x74, 0x6c, 0x73, 0x31, 0x33] 0x20 _ (by simp)
    (by simp only [List.length_cons, List.length_nil, BitVec.add_assoc,
      show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]; fperm h6)
  simpa [Spec.encodeU16BE, b0, b1, b2] using h7
private theorem hkdf_split_mac576 {macPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((List.replicate 576 0).At macPtr) ⋆ R) m) :
    (region macPtr 48 ⋆ cell (t := i8) (macPtr + 48#64) 0#8 ⋆
      cell (t := i8) (macPtr + 49#64) 0#8 ⋆ cell (t := i8) (macPtr + 50#64) 0#8 ⋆
      cell (t := i8) (macPtr + 51#64) 0#8 ⋆ cell (t := i8) (macPtr + 52#64) 0#8 ⋆
      cell (t := i8) (macPtr + 53#64) 0#8 ⋆ cell (t := i8) (macPtr + 54#64) 0#8 ⋆
      cell (t := i8) (macPtr + 55#64) 0#8 ⋆ cell (t := i8) (macPtr + 56#64) 0#8 ⋆
      region (macPtr + 57#64) 519 ⋆ R) m := by
  have hrep : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      Eq ((List.replicate (a + b) (0 : UInt8)).At q) =
        (Eq ((List.replicate a 0).At q) ⋆ Eq ((List.replicate b 0).At (q + BitVec.ofNat 64 a))) :=
    fun q a b hab => by
      rw [HmacHkdf.rep_add_u8, Mem.At_append_sep _ _ q (by simp [hab]), List.length_replicate]
  rw [show (576 : Nat) = 48 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 519))))))))) from rfl,
    hrep _ 48 _ (by decide), hrep _ 1 _ (by decide), hrep _ 1 _ (by decide), hrep _ 1 _ (by decide),
    hrep _ 1 _ (by decide), hrep _ 1 _ (by decide), hrep _ 1 _ (by decide), hrep _ 1 _ (by decide),
    hrep _ 1 _ (by decide), hrep _ 1 _ (by decide)] at hm
  simp only [BitVec.add_assoc] at hm
  rw [show (48#64 : BitVec 64) + 1#64 = 49#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + 1#64) = 50#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + 1#64)) = 51#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + 1#64))) = 52#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + 1#64)))) = 53#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + 1#64))))) = 54#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + 1#64)))))) =
      55#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + 1#64))))))) =
      56#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 +
      1#64)))))))) = 57#64 from rfl] at hm
  have h1c (q : BitVec 64) : Eq ((List.replicate 1 (0 : UInt8)).At q) = cell (t := i8) q 0#8 :=
    byte_At_eq_cell_i8 q 0
  rw [h1c, h1c, h1c, h1c, h1c, h1c, h1c, h1c, h1c] at hm
  have hr48 := eq_At_to_region_sep (bs := List.replicate 48 0) (n := 48)
    (List.length_replicate ..) (by fperm hm)
  fperm (eq_At_to_region_sep (bs := List.replicate 519 0) (n := 519) (List.length_replicate ..)
    (by fperm hr48))
private theorem wpRoInd_load_cell64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell64 p v ⋆ R) m)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load i64 (.var p) k) m :=
  FC.Head.head_wpRoInd_load_mem (loadVal_cell64 hm) hk
private theorem wpRoInd_memzero_arr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {k : Tup Val [] → Expr Val Cont rs}
    {R : Mem 64 → Prop} {m : Mem 64} (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hn : n < 2 ^ 64) (hm : (region p n ⋆ R) m)
    (hk : ∀ m', (region p n ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p, .var p1.1, ()) } fun p2 =>
       .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
         (.var p2.1, .imm (BitVec.ofNat 64 n), ()) k) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64, i32]
  rw [bv64_signExtend_zero, BitVec.add_zero]
  obtain ⟨bs, hbsl, hm'⟩ := region_to_eq_At (p := p) (n := n) hm
  have htn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine ⟨_, _, hZero _ _ _ _ ⟨bs, R, by rw [htn]; exact hbsl, by rw [htn]; exact hn, hm',
    fun m' hm'' => ?_⟩, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
  rw [htn] at hm''
  exact hk m' (eq_At_to_region_sep (List.length_replicate ..) hm'')
private theorem hkdf_mac_unsplit {macPtr : BitVec 64} {prevT info : List UInt8} {ctrB : UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hprev : prevT.length ≤ 48) (hinfo : info.length ≤ 514)
    (hm : (Eq ((prevT ++ info ++ [ctrB]).At (macPtr + BitVec.ofNat 64 (48 - prevT.length))) ⋆
      region macPtr (48 - prevT.length) ⋆
      region (macPtr + 48#64 + BitVec.ofNat 64 info.length + 1#64) (527 - info.length) ⋆ R) m) :
    (region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
      region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆ R) m := by
  let msgOff := 48 - prevT.length
  have hs1 := sep_bytes_split (p := macPtr + BitVec.ofNat 64 msgOff)
    (xs := prevT ++ info) (ys := [ctrB]) (by simp; omega) (by fperm hm)
  have hs2 := sep_bytes_split (p := macPtr + BitVec.ofNat 64 msgOff)
    (xs := prevT) (ys := info) (by omega) (by fperm hs1)
  have hrPrev := eq_At_to_region_sep (bs := prevT) rfl (by fperm hs2)
  have hrCtr := eq_At_to_region_sep (bs := [ctrB]) (n := 1) rfl
    (by fperm hrPrev : (Eq ([ctrB].At _) ⋆ _) m)
  have hr48 : region macPtr 48 =
      (region macPtr msgOff ⋆ region (macPtr + BitVec.ofNat 64 msgOff) prevT.length) := by
    simpa [show msgOff + prevT.length = 48 by omega] using
      region_split (a := macPtr) (n1 := msgOff) (n2 := prevT.length) (by omega)
  have hspCtr : region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) =
      (region (macPtr + 48#64 + BitVec.ofNat 64 info.length) 1 ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 info.length + 1#64) (527 - info.length)) := by
    simpa [show 1 + (527 - info.length) = 528 - info.length by omega] using
      region_split (a := macPtr + 48#64 + BitVec.ofNat 64 info.length)
        (n1 := 1) (n2 := 527 - info.length) (by omega)
  have hptrInfo : macPtr + BitVec.ofNat 64 msgOff + BitVec.ofNat 64 prevT.length =
      macPtr + 48#64 := by
    rw [BitVec.add_assoc, bv64_add_ofNat (by omega), show msgOff + prevT.length = 48 by omega]
  have hptrCtr : macPtr + BitVec.ofNat 64 msgOff + BitVec.ofNat 64 (prevT ++ info).length =
      macPtr + 48#64 + BitVec.ofNat 64 info.length := by
    rw [List.length_append, ← bv64_add_ofNat (by omega), ← BitVec.add_assoc, hptrInfo]
  rw [hptrInfo, hptrCtr] at hrCtr
  rw [hr48, hspCtr]; fperm hrCtr
private theorem hkdf_exit_reassemble {h : Tls13Hash} {macPtr tbufPtr wsPtr keyPtr out secIn secPtr :
    BitVec 64} {secBs lblBs hshBs info : List UInt8} {outLen : BitVec 64} {nBlocks : Nat}
    {R_key R_rest : Mem 64 → Prop} {ml : Mem 64}
    (hinfo : info = CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs)
    (hnBlocks : nBlocks = (outLen.toNat + h.digestLen - 1) / h.digestLen)
    (hlblMax : lblBs.length ≤ 249) (hhshMax : hshBs.length ≤ 255)
    (houtMax : outLen.toNat ≤ 255 * h.digestLen)
    (hkeyBack : ∀ mx, (Eq (secBs.At secPtr) ⋆ R_key) mx →
      (region keyPtr 128 ⋆ Eq (secBs.At secIn)) mx)
    (hml :
      (Eq ((tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.At out) ⋆
        region (out + BitVec.ofNat 64
            (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length)
          (outLen.toNat - (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length) ⋆
        region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
        (if nBlocks = 0 then region tbufPtr 48
         else Eq ((tls13HkdfLoopState h secBs info outLen.toNat nBlocks).2.At tbufPtr) ⋆
           region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) ⋆
        region wsPtr 1152 ⋆ Eq (secBs.At secPtr) ⋆ R_key ⋆ R_rest) ml) :
    (Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆
      region keyPtr 128 ⋆ region tbufPtr 48 ⋆ region wsPtr 1152 ⋆ region macPtr 576 ⋆
      Eq (secBs.At secIn) ⋆ R_rest) ml := by
  have hinfoL : info.length = 10 + lblBs.length + hshBs.length := by
    rw [hinfo]; exact (hkdfLabel_framing_eq outLen.toNat lblBs hshBs).2
  have hst1Out : (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1 =
      Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat := by
    rw [hinfo, hnBlocks]; exact tls13HkdfLoopState_eq_hkdfExpand h secBs _ outLen.toNat
  have hst1Eq : (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length = outLen.toNat := by
    rw [hst1Out]; exact Tls13.hkdfExpandLabel_length h secBs lblBs hshBs outLen.toNat houtMax
  have hst2L := tls13HkdfLoopState_snd_length h secBs info outLen.toNat nBlocks
  have hmac576 : region macPtr 576 =
      (region macPtr 48 ⋆ region (macPtr + 48#64) info.length ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length)) := by
    have h1 := region_split (a := macPtr) (n1 := 48) (n2 := 528) (by decide)
    have h2 : region (macPtr + 48#64) 528 =
        (region (macPtr + 48#64) info.length ⋆
          region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length)) := by
      simpa [show info.length + (528 - info.length) = 528 by omega] using
        region_split (a := macPtr + 48#64) (n1 := info.length) (n2 := 528 - info.length) (by omega)
    rw [show (576 : Nat) = 48 + 528 from rfl, h1, h2]
    funext mx; exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  have htb48 : (region tbufPtr 48 ⋆
      (Eq ((tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.At out) ⋆
        region (out + BitVec.ofNat 64
            (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length)
          (outLen.toNat - (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length) ⋆
        region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
        region wsPtr 1152 ⋆ Eq (secBs.At secPtr) ⋆ R_key ⋆ R_rest)) ml := by
    by_cases hnb0 : nBlocks = 0
    · subst hnb0; simp only [↓reduceIte] at hml; fperm hml
    · simp only [hnb0, ↓reduceIte] at hml
      have h2d : (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).2.length = h.digestLen := by
        simp [hnb0] at hst2L; exact hst2L
      have hr2 := eq_At_to_region_sep h2d
        (by fperm hml : (Eq ((tls13HkdfLoopState h secBs info outLen.toNat nBlocks).2.At tbufPtr) ⋆
          _) ml)
      have hsp48 : region tbufPtr 48 =
          (region tbufPtr h.digestLen ⋆
            region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) := by
        simpa [show h.digestLen + (48 - h.digestLen) = 48 by cases h <;> decide] using
          region_split (a := tbufPtr) (n1 := h.digestLen) (n2 := 48 - h.digestLen)
            (by cases h <;> decide)
      rw [hsp48]; fperm hr2
  have hinfoR := eq_At_to_region_sep (bs := info) rfl
    (by fperm htb48 : (Eq (info.At (macPtr + 48#64)) ⋆ _) ml)
  have hkeyM : ((region keyPtr 128 ⋆ Eq (secBs.At secIn)) ⋆
      (region macPtr 576 ⋆ region tbufPtr 48 ⋆ region wsPtr 1152 ⋆
        Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆ R_rest)) ml := by
    refine sep_mono hkeyBack ?_
    rw [hst1Eq, Nat.sub_self, region_zero_eq_emp, hst1Out] at hinfoR
    rw [hmac576]; fperm hinfoR
  fperm hkeyM
private theorem hkdf_expand_label_zero_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (h : Tls13Hash) (out md secret label hash secIn lblIn hshIn : BitVec 64)
    (secBs lblBs hshBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32])
    (X : XPost) (hmdNe : md ≠ 0#64) (hsecNe : secret ≠ 0#64) (hlblNe : label ≠ 0#64)
    (hhshNe : hash ≠ 0#64) (hsecInNe : secBs.length = 0 ∨ secIn ≠ 0#64)
    (hlblInNe : lblBs.length = 0 ∨ lblIn ≠ 0#64) (hhshInNe : hshBs.length = 0 ∨ hshIn ≠ 0#64)
    (hlblMax : lblBs.length ≤ 249) (hhshMax : hshBs.length ≤ 255)
    (hldMd : loadVal (roLoadMem ro.mem m) i32 (md + 4#64) = some (BitVec.ofNat 32 h.digestLen))
    (hm : (IvecMem secret secIn (BitVec.ofNat 64 secBs.length) ⋆
      IvecMem label lblIn (BitVec.ofNat 64 lblBs.length) ⋆
      IvecMem hash hshIn (BitVec.ofNat 64 hshBs.length) ⋆
      Eq (secBs.At secIn) ⋆ Eq (lblBs.At lblIn) ⋆ Eq (hshBs.At hshIn) ⋆ region out 0 ⋆ R) m)
    (hQ : ∀ m', (IvecMem secret secIn (BitVec.ofNat 64 secBs.length) ⋆
      IvecMem label lblIn (BitVec.ofNat 64 lblBs.length) ⋆
      IvecMem hash hshIn (BitVec.ofNat 64 hshBs.length) ⋆
      Eq (secBs.At secIn) ⋆ Eq (lblBs.At lblIn) ⋆ Eq (hshBs.At hshIn) ⋆
      Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs 0).At out) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_hkdf_expand_label_body
      (out, 0#64, md, secret, label, hash, ()) m Q X := by
  refine bssl_tls13_hkdf_expand_label_reject_wp ro Γ Ψ out 0#64 md secret label hash m Q X ?_
  rw [ite_eq_right (by intro h0; rcases h0 with rfl | rfl | rfl | rfl | ⟨_, hne⟩ <;> contradiction)]
  refine ⟨BitVec.ofNat 32 h.digestLen, hldMd, ?_⟩
  rw [ite_eq_right (by cases h <;> decide)]
  refine ⟨secIn, BitVec.ofNat 64 secBs.length, lblIn, BitVec.ofNat 64 lblBs.length,
    hshIn, BitVec.ofNat 64 hshBs.length, _, by fperm hm, ?_⟩
  have hnb : ¬ (255 * (if BitVec.ofNat 32 h.digestLen = 32#32 then 32 else 48) < (0#64).toNat ∨
      249 < (BitVec.ofNat 64 lblBs.length).toNat ∨ 255 < (BitVec.ofNat 64 hshBs.length).toNat ∨
      (BitVec.ofNat 64 lblBs.length ≠ 0#64 ∧ lblIn = 0#64) ∨
      (BitVec.ofNat 64 hshBs.length ≠ 0#64 ∧ hshIn = 0#64) ∨
      (BitVec.ofNat 64 secBs.length ≠ 0#64 ∧ secIn = 0#64)) := by
    have hll : (BitVec.ofNat 64 lblBs.length).toNat = lblBs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hhl : (BitVec.ofNat 64 hshBs.length).toNat = hshBs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    intro hb
    rcases hb with h1 | h2 | h3 | ⟨h4a, h4b⟩ | ⟨h5a, h5b⟩ | ⟨h6a, h6b⟩
    · simp at h1
    · omega
    · omega
    · exact hlblInNe.elim (fun h0 => h4a (by rw [h0])) (· h4b)
    · exact hhshInNe.elim (fun h0 => h5a (by rw [h0])) (· h5b)
    · exact hsecInNe.elim (fun h0 => h6a (by rw [h0])) (· h6b)
  rw [ite_eq_right hnb]
  refine ⟨rfl, hQ m ?_⟩
  rw [tls13HkdfExpandLabel_zero, eq_nil_At_eq_emp]; rw [region_zero_eq_emp] at hm; fperm hm
private theorem region_split_eq {a : BitVec 64} {n n1 n2 : Nat} (hsum : n1 + n2 = n)
    (hfit : n ≤ 2 ^ 64) :
    region a n = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) := by
  subst hsum; exact region_split (a := a) (n1 := n1) (n2 := n2) hfit
private theorem wpRoInd_memcpy_region {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {dstA srcA lenA : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    {srcBs : List UInt8} {m : Mem 64}
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec) (hlen : srcBs.length = lenA.val.toNat)
    (h : ∃ R : Mem 64 → Prop,
      (region dstA.val srcBs.length ⋆ Eq (srcBs.At srcA.val) ⋆ R) m ∧
      ∀ m', (Eq (srcBs.At dstA.val) ⋆ Eq (srcBs.At srcA.val) ⋆ R) m' →
        wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := []) (dstA, srcA, lenA, ()) k) m := by
  rcases h with ⟨R, hm, hk⟩
  obtain ⟨db, hdbl, hm'⟩ := region_to_eq_At (p := dstA.val) (n := srcBs.length) (by fperm hm)
  exact wpRoInd_call_m hCopy
    ⟨db, srcBs, R, hdbl.trans hlen, hlen, lenA.val.isLt, by fperm hm', fun m' hm'' => hk m' hm''⟩
private theorem wpRoInd_hmac256_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {outA keyA klenA msgA mlenA wsA : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {keyBs msgBs : List UInt8} {m : Mem 64}
    (hHmac : Γ.Has "hmac_sha256" HmacHkdf.hmacSha256Spec)
    (hkL : keyBs.length = klenA.val.toNat) (hmL : msgBs.length = mlenA.val.toNat)
    (hkMax : klenA.val.toNat < HmacHkdf.maxMsgBytes)
    (hmMax : mlenA.val.toNat < HmacHkdf.maxMsgBytes)
    (h : ∃ R : Mem 64 → Prop,
      (region outA.val 32 ⋆ Eq (keyBs.At keyA.val) ⋆ Eq (msgBs.At msgA.val) ⋆
        region wsA.val 1152 ⋆ R) m ∧
      ∀ m', (Eq ((HmacHkdf.hmacSha256 keyBs msgBs).At outA.val) ⋆
        Eq (keyBs.At keyA.val) ⋆ Eq (msgBs.At msgA.val) ⋆ region wsA.val 1152 ⋆ R) m' →
        wpRoInd ro Γ Ψ Q X (k (1#64, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "hmac_sha256" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (outA, keyA, klenA, msgA, mlenA, wsA, ()) k) m := by
  rcases h with ⟨R, hm, hk⟩
  have hspWs : region wsA.val 1152 =
      (region wsA.val HmacHkdf.hmacWorkBytes ⋆ region (wsA.val + 576#64) 576) := by
    simpa [HmacHkdf.hmacWorkBytes] using region_split_eq (n1 := 576) (n2 := 576) rfl (by decide)
  rw [hspWs] at hm
  refine wpRoInd_call_m hHmac ?_
  dsimp only [HmacHkdf.hmacSha256Spec, vals]; rw [ite_eq_left ⟨hkMax, hmMax⟩]
  refine ⟨keyBs, msgBs, region (wsA.val + 576#64) 576 ⋆ R, hkL.symm, hmL.symm,
    by fperm hm, fun m' hm' => ?_⟩
  have hrW := eq_At_to_region_sep (bs := List.replicate HmacHkdf.hmacWorkBytes 0)
    (n := HmacHkdf.hmacWorkBytes) (List.length_replicate ..) (by fperm hm')
  exact hk m' (by rw [hspWs]; fperm hrW)
private theorem wpRoInd_hmac384_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {outA keyA klenA msgA mlenA wsA : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {keyBs msgBs : List UInt8} {m : Mem 64}
    (hHmac : Γ.Has "hmac_sha384" Sha384.hmacSha384Spec)
    (hkL : keyBs.length = klenA.val.toNat) (hmL : msgBs.length = mlenA.val.toNat)
    (hkMax : klenA.val.toNat < Sha512.maxMsgBytes)
    (hmMax : mlenA.val.toNat < Sha512.maxMsgBytes)
    (h : ∃ R : Mem 64 → Prop,
      (region outA.val 48 ⋆ Eq (keyBs.At keyA.val) ⋆ Eq (msgBs.At msgA.val) ⋆
        region wsA.val 1152 ⋆ R) m ∧
      ∀ m', (Eq ((Sha384.Spec.hmacSha384 keyBs msgBs).At outA.val) ⋆
        Eq (keyBs.At keyA.val) ⋆ Eq (msgBs.At msgA.val) ⋆ region wsA.val 1152 ⋆ R) m' →
        wpRoInd ro Γ Ψ Q X (k (1#64, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "hmac_sha384" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (outA, keyA, klenA, msgA, mlenA, wsA, ()) k) m := by
  rcases h with ⟨R, hm, hk⟩
  refine wpRoInd_call_m hHmac ?_
  dsimp only [Sha384.hmacSha384Spec, vals]; rw [ite_eq_left ⟨hkMax, hmMax⟩]
  refine ⟨keyBs, msgBs, R, hkL, hmL,
    by rw [ChaChaPoly.bytes_eq_eq_At, ChaChaPoly.bytes_eq_eq_At]; fperm hm, fun m' hm' => ?_⟩
  rw [ChaChaPoly.bytes_eq_eq_At, ChaChaPoly.bytes_eq_eq_At,
    ChaChaPoly.bytes_eq_eq_At, ChaChaPoly.bytes_eq_eq_At] at hm'
  have hrW := eq_At_to_region_sep (bs := List.replicate Sha384.hmacSha384WorkBytes 0)
    (n := 1152) (List.length_replicate ..) (by fperm hm')
  exact hk m' (by fperm hrW)
private theorem hkdf_nblocks_le_255 (h : Tls13Hash) (outLen : Nat)
    (hout : outLen ≤ 255 * h.digestLen) : (outLen + h.digestLen - 1) / h.digestLen ≤ 255 := by
  cases h <;> simp [Tls13Hash.digestLen] at hout ⊢ <;> omega
private theorem hkdf_idx_lt_nblocks (h : Tls13Hash) (outLen idx : Nat)
    (hlt : min (h.digestLen * idx) outLen < outLen) :
    idx < (outLen + h.digestLen - 1) / h.digestLen := by
  cases h <;> simp [Tls13Hash.digestLen] at hlt ⊢ <;> omega
private theorem hkdf_idx_eq_nblocks (h : Tls13Hash) (outLen idx : Nat)
    (hle : idx ≤ (outLen + h.digestLen - 1) / h.digestLen)
    (hge : ¬ min (h.digestLen * idx) outLen < outLen) :
    idx = (outLen + h.digestLen - 1) / h.digestLen := by
  cases h <;> simp [Tls13Hash.digestLen] at hle hge ⊢ <;> omega
private theorem hkdf_done_next (h : Tls13Hash) (outLen idx : Nat)
    (hlt : h.digestLen * idx < outLen) (hout : outLen < 2 ^ 64) :
    BitVec.ofNat 64 (min (h.digestLen * idx) outLen) +
      BitVec.ofNat 64 (min h.digestLen (outLen - h.digestLen * idx)) =
    BitVec.ofNat 64 (min (h.digestLen * (idx + 1)) outLen) := by
  rw [bv64_add_ofNat (by omega)]; congr 1
  cases h <;> simp [Tls13Hash.digestLen] at hlt ⊢ <;> omega
private theorem hkdf_ctr_next (idx : Nat) (h : idx ≤ 255) :
    BitVec.ofNat 32 (idx + 1) + (1 : BitVec 32) = BitVec.ofNat 32 (idx + 1 + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : idx + 2 < 2 ^ 32)]
private theorem hkdf_step_reassemble {h : Tls13Hash} {out tbufPtr : BitVec 64}
    {secBs info : List UInt8} {outLen idx : Nat} {R_tail : Mem 64 → Prop} {m : Mem 64}
    (hle : idx ≤ (outLen + h.digestLen - 1) / h.digestLen)
    (hlt : h.digestLen * idx < outLen) (hout : outLen < 2 ^ 64)
    (hm :
      (Eq (((h.hmac secBs ((tls13HkdfLoopState h secBs info outLen idx).2 ++ info ++
            [UInt8.ofNat (idx + 1)])).take
          (min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))).At
          (out + BitVec.ofNat 64 (tls13HkdfLoopState h secBs info outLen idx).1.length)) ⋆
        Eq (((h.hmac secBs ((tls13HkdfLoopState h secBs info outLen idx).2 ++ info ++
            [UInt8.ofNat (idx + 1)])).take
          (min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))).At
          tbufPtr) ⋆
        Eq (((h.hmac secBs ((tls13HkdfLoopState h secBs info outLen idx).2 ++ info ++
            [UInt8.ofNat (idx + 1)])).drop
          (min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))).At
          (tbufPtr + BitVec.ofNat 64 ((h.hmac secBs ((tls13HkdfLoopState h secBs info outLen idx).2
            ++ info ++ [UInt8.ofNat (idx + 1)])).take (min h.digestLen
              (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))).length)) ⋆
        Eq ((tls13HkdfLoopState h secBs info outLen idx).1.At out) ⋆
        region (out + BitVec.ofNat 64 ((tls13HkdfLoopState h secBs info outLen idx).1.length +
            min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length)))
          (outLen - ((tls13HkdfLoopState h secBs info outLen idx).1.length +
            min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))) ⋆
        R_tail) m) :
    (Eq ((tls13HkdfLoopState h secBs info outLen (idx + 1)).1.At out) ⋆
      region (out + BitVec.ofNat 64 (tls13HkdfLoopState h secBs info outLen (idx + 1)).1.length)
        (outLen - (tls13HkdfLoopState h secBs info outLen (idx + 1)).1.length) ⋆
      Eq ((tls13HkdfLoopState h secBs info outLen (idx + 1)).2.At tbufPtr) ⋆ R_tail) m := by
  let st := tls13HkdfLoopState h secBs info outLen idx
  let ti := h.hmac secBs (st.2 ++ info ++ [UInt8.ofNat (idx + 1)])
  let takeN := min h.digestLen (outLen - st.1.length)
  have hst1L : st.1.length = h.digestLen * idx := by
    rw [tls13HkdfLoopState_fst_length h secBs info outLen idx hle, Nat.min_eq_left (by omega)]
  have htiL : ti.length = h.digestLen := h.hmac_length _ _
  have htkL : (ti.take takeN).length = takeN := List.length_take_of_le (by omega)
  have hm_ti := sep_bytes_merge (p := tbufPtr) (xs := ti.take takeN) (ys := ti.drop takeN)
    (by rw [htkL, List.length_drop, htiL]; cases h <;> simp [Tls13Hash.digestLen] <;> omega)
    (by fperm hm)
  rw [List.take_append_drop] at hm_ti
  have hm_out := sep_bytes_merge (p := out) (xs := st.1) (ys := ti.take takeN)
    (by rw [htkL]; omega) (by fperm hm_ti)
  have hstep := tls13HkdfLoopState_succ h secBs info outLen idx
  have hst1' : (tls13HkdfLoopState h secBs info outLen (idx + 1)).1 = st.1 ++ ti.take takeN := by
    rw [hstep]; dsimp only [st, ti, takeN]; rw [hst1L]
  have hst2' : (tls13HkdfLoopState h secBs info outLen (idx + 1)).2 = ti := by rw [hstep]
  rw [hst1', hst2', List.length_append, htkL]; fperm hm_out
private theorem hkdf_bv64_ult_true {a : Nat} {b : BitVec 64} (hlt : a < b.toNat) :
    BitVec.ult (BitVec.ofNat 64 a) b = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    decide_eq_true_eq]; exact hlt
private theorem hkdf_bv64_ult_false {a : Nat} {b : BitVec 64} (hge : b.toNat ≤ a)
    (ha : a < 2 ^ 64) : BitVec.ult (BitVec.ofNat 64 a) b = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, decide_eq_false_iff_not]; omega
private theorem hkdf_take_branch {J : Cont [i64]} {m : Mem 64} {rem hlen : Nat}
    (hrem : rem < 2 ^ 64) (hh : hlen < 2 ^ 64)
    (hTk : ∀ xs m', xs = (BitVec.ofNat 64 (min hlen rem), ()) ∧ m' = m → J xs m') :
    (BitVec.ult (BitVec.ofNat 64 rem) (BitVec.ofNat 64 hlen) = true →
      J (BitVec.ofNat 64 rem, ()) m) ∧
    (BitVec.ult (BitVec.ofNat 64 rem) (BitVec.ofNat 64 hlen) = false →
      J (BitVec.ofNat 64 hlen, ()) m) := by
  by_cases hlt : rem < hlen
  · have hu : BitVec.ult (BitVec.ofNat 64 rem) (BitVec.ofNat 64 hlen) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt hh,
        decide_eq_true_eq]; exact hlt
    rw [hu]; exact ⟨fun _ => hTk _ _ ⟨by rw [Nat.min_eq_right (by omega)], rfl⟩,
      fun h0 => absurd h0 (by decide)⟩
  · have hu : BitVec.ult (BitVec.ofNat 64 rem) (BitVec.ofNat 64 hlen) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt hh,
        decide_eq_false_iff_not]; omega
    rw [hu]; exact ⟨fun h1 => absurd h1 (by decide),
      fun _ => hTk _ _ ⟨by rw [Nat.min_eq_left (by omega)], rfl⟩⟩
private theorem hkdf_hmac_pre_perm {tbufPtr secPtr msgPtr wsPtr macPtr infoEnd out : BitVec 64}
    {hlen msgOff remInfo remOut : Nat} {secBs msgBs st1Bs : List UInt8}
    {R_loop : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (msgBs.At msgPtr) ⋆ (region macPtr msgOff ⋆ (region infoEnd remInfo ⋆
      (region tbufPtr hlen ⋆ (region (tbufPtr + BitVec.ofNat 64 hlen) (48 - hlen) ⋆
      (Eq (st1Bs.At out) ⋆ (region (out + BitVec.ofNat 64 st1Bs.length) remOut ⋆
      (region wsPtr 1152 ⋆ (Eq (secBs.At secPtr) ⋆ R_loop))))))))) m) :
    (region tbufPtr hlen ⋆ Eq (secBs.At secPtr) ⋆ Eq (msgBs.At msgPtr) ⋆ region wsPtr 1152 ⋆
      (region macPtr msgOff ⋆ region infoEnd remInfo ⋆
        region (tbufPtr + BitVec.ofNat 64 hlen) (48 - hlen) ⋆ Eq (st1Bs.At out) ⋆
        region (out + BitVec.ofNat 64 st1Bs.length) remOut ⋆ R_loop)) m := by
  fperm hm
private theorem hkdf_hmac_post_perm {tbufPtr secPtr msgPtr wsPtr macPtr infoEnd out : BitVec 64}
    {hlen msgOff remInfo remOut : Nat} {tiBs secBs msgBs st1Bs : List UInt8}
    {R_loop : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (tiBs.At tbufPtr) ⋆ Eq (secBs.At secPtr) ⋆ Eq (msgBs.At msgPtr) ⋆ region wsPtr 1152 ⋆
      (region macPtr msgOff ⋆ region infoEnd remInfo ⋆
        region (tbufPtr + BitVec.ofNat 64 hlen) (48 - hlen) ⋆ Eq (st1Bs.At out) ⋆
        region (out + BitVec.ofNat 64 st1Bs.length) remOut ⋆ R_loop)) m) :
    (Eq (tiBs.At tbufPtr) ⋆ region (tbufPtr + BitVec.ofNat 64 hlen) (48 - hlen) ⋆
      Eq (msgBs.At msgPtr) ⋆ region macPtr msgOff ⋆ region infoEnd remInfo ⋆ region wsPtr 1152 ⋆
      Eq (secBs.At secPtr) ⋆ Eq (st1Bs.At out) ⋆
      region (out + BitVec.ofNat 64 st1Bs.length) remOut ⋆ R_loop) m := by
  fperm hm
private theorem hkdf_ctr_merge {macPtr : BitVec 64} {prevT info : List UInt8} {ctr : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : prevT.length ≤ 48) (hi : info.length ≤ 514)
    (hc : ctr ≤ 255)
    (hm : (Eq ((prevT ++ info).At (macPtr + BitVec.ofNat 64 (48 - prevT.length))) ⋆
      cell (t := i8) (macPtr + (48#64 + BitVec.ofNat 64 info.length))
        (BitVec.setWidth 8 (BitVec.ofNat 32 ctr &&& 255#32)) ⋆ R) m) :
    (Eq ((prevT ++ info ++ [UInt8.ofNat ctr]).At
      (macPtr + BitVec.ofNat 64 (48 - prevT.length))) ⋆ R) m := by
  have hctrCell : cell (t := i8) (macPtr + (48#64 + BitVec.ofNat 64 info.length))
        (BitVec.setWidth 8 (BitVec.ofNat 32 ctr &&& 255#32)) =
      Eq ([UInt8.ofNat ctr].At (macPtr + 48#64 + BitVec.ofNat 64 info.length)) := by
    rw [BitVec.add_assoc, byte_At_eq_cell_i8]; congr 1
    rw [← hkdf_u8_ctr ctr hc]; apply BitVec.eq_of_toNat_eq; simp
  rw [hctrCell] at hm
  refine sep_bytes_merge (p := macPtr + BitVec.ofNat 64 (48 - prevT.length))
    (xs := prevT ++ info) (ys := [UInt8.ofNat ctr]) (by simp; omega) ?_
  rw [List.length_append, BitVec.add_assoc,
    show BitVec.ofNat 64 (48 - prevT.length) + BitVec.ofNat 64 (prevT.length + info.length) =
      48#64 + BitVec.ofNat 64 info.length from by
        rw [bv64_add_ofNat (by omega), show 48 - prevT.length + (prevT.length + info.length) =
          48 + info.length by omega, ← bv64_add_ofNat (by omega)],
    ← BitVec.add_assoc]
  fperm hm
private theorem bv64_sext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := rfl
private c0_subexpr! hkdfLoopSub from bssl_tls13_hkdf_expand_label_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF,
   to_stackalloc, stackBody, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_stackalloc, stackBody, to_group, body 0,
   to_stackalloc, stackBody, to_stackalloc, stackBody,
   to_group, body 0, to_jnz, jnzF]
private theorem hkdf_while_loop_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hHmac256 : Γ.Has "hmac_sha256" HmacHkdf.hmacSha256Spec)
    (hHmac384 : Γ.Has "hmac_sha384" Sha384.hmacSha384Spec)
    (h : Tls13Hash) (out outLen secret macPtr infoLen keyPtr secPtr tbufPtr wsPtr secIn : BitVec 64)
    (secBs lblBs hshBs : List UInt8) (R_key R_tail : Mem 64 → Prop)
    (done_ws : Cont [i32]) (m_w0 : Mem 64) (Q : Post [i32]) (X : XPost)
    (houtMax : outLen.toNat ≤ 255 * h.digestLen)
    (hlblMax : lblBs.length ≤ 249) (hhshMax : hshBs.length ≤ 255)
    (hsecMax : secBs.length <
      match h with | .sha256 => HmacHkdf.maxMsgBytes | .sha384 => Sha512.maxMsgBytes)
    (hinfoLen : infoLen = BitVec.ofNat 64 (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length)
    (hkeyBack : ∀ mx, (Eq (secBs.At secPtr) ⋆ R_key) mx →
      (region keyPtr 128 ⋆ Eq (secBs.At secIn)) mx)
    (hm_w0 :
      (region wsPtr 1152 ⋆ region tbufPtr 48 ⋆ Eq (secBs.At secPtr) ⋆ R_key ⋆
        region macPtr 48 ⋆
        Eq ((CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).At (macPtr + 48#64)) ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64
            (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length)
          (528 - (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length) ⋆
        region out outLen.toNat ⋆ cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail)
        m_w0)
    (hdone : ∀ m_z, (region wsPtr 1152 ⋆ (region tbufPtr 48 ⋆ (region keyPtr 128 ⋆
      (region macPtr 576 ⋆ (Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆
        Eq (secBs.At secIn) ⋆ cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail)))))
      m_z → done_ws (1#32, ()) m_z) :
    wpRoInd ro Γ Ψ Q X (hkdfLoopSub out outLen secret (BitVec.ofNat 64 h.digestLen) macPtr infoLen
      keyPtr secPtr tbufPtr wsPtr done_ws) m_w0 := by
  subst hinfoLen
  let info := CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs
  have hinfoL : info.length = 10 + lblBs.length + hshBs.length :=
    (hkdfLabel_framing_eq outLen.toNat lblBs hshBs).2
  have hsecLt64 : secBs.length < 2 ^ 64 := by
    cases h <;> simp [HmacHkdf.maxMsgBytes, Sha512.maxMsgBytes] at hsecMax <;> omega
  have hslN : (BitVec.ofNat 64 secBs.length).toNat = secBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsecLt64]
  let R_rest : Mem 64 → Prop := cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail
  let R_loop : Mem 64 → Prop := R_key ⋆ R_rest
  dsimp only [hkdfLoopSub]
  refine wpRoInd_group1 (ts := [i64, i32, i32])
    (fun xs ml => xs.2.2.1 = 1#32 ∧
      (Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆
        region keyPtr 128 ⋆ region tbufPtr 48 ⋆ region wsPtr 1152 ⋆ region macPtr 576 ⋆
        Eq (secBs.At secIn) ⋆ R_rest) ml)
    (fun _ hAfter => ?_) (fun _ xs m_end ⟨hok1, hm_end⟩ => ?_)
  · let nBlocks := (outLen.toNat + h.digestLen - 1) / h.digestLen
    have hnBlocksMax := hkdf_nblocks_le_255 h outLen.toNat houtMax
    refine wpRoInd_while_record_mem (α := Nat)
      (fun idx => (BitVec.ofNat 64 (min (h.digestLen * idx) outLen.toNat),
        BitVec.ofNat 32 (idx + 1), ()))
      (fun idx => nBlocks - idx)
      (fun idx ml => idx ≤ nBlocks ∧
        let st := tls13HkdfLoopState h secBs info outLen.toNat idx
        (Eq (st.1.At out) ⋆
          region (out + BitVec.ofNat 64 st.1.length) (outLen.toNat - st.1.length) ⋆
          region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
          region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
          (if idx = 0 then region tbufPtr 48
           else Eq (st.2.At tbufPtr) ⋆
             region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) ⋆
          region wsPtr 1152 ⋆ Eq (secBs.At secPtr) ⋆ R_loop) ml)
      (fun _ hLoop => by
        refine hLoop 0 m_w0 ⟨Nat.zero_le _, ?_⟩
        simp only [tls13HkdfLoopState_zero, List.length_nil, Nat.sub_zero, eq_nil_At_eq_emp,
          BitVec.add_zero, ↓reduceIte]
        dsimp only [R_loop, R_rest]; fperm hm_w0)
      (fun _ idx ml ⟨hidxLe, hml⟩ ih => ?_)
    by_cases hdoneLt : min (h.digestLen * idx) outLen.toNat < outLen.toNat
    · let st := tls13HkdfLoopState h secBs info outLen.toNat idx
      have hst1L := tls13HkdfLoopState_fst_length h secBs info outLen.toNat idx hidxLe
      have hst2L := tls13HkdfLoopState_snd_length h secBs info outLen.toNat idx
      have hidxLt := hkdf_idx_lt_nblocks h outLen.toNat idx hdoneLt
      have hdoneEq : min (h.digestLen * idx) outLen.toNat = h.digestLen * idx :=
        Nat.min_eq_left (by omega)
      have hst1Eq : st.1.length = h.digestLen * idx := by rw [hst1L, hdoneEq]
      dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      refine ⟨fun _ => ?_, fun hge => by
        dsimp only [Arg.val, liftCmp, CmpOp.evalBits, i64] at hge
        exact absurd (hkdf_bv64_ult_true hdoneLt) (by rw [hge]; decide)⟩
      let msgOff := 48 - st.2.length
      let msgLen := st.2.length + info.length + 1
      refine wpRoInd_group1 (ts := [i64, i64])
        (fun xs m_m => xs = (macPtr + BitVec.ofNat 64 msgOff, BitVec.ofNat 64 msgLen, ()) ∧
          (region macPtr msgOff ⋆ Eq ((st.2 ++ info).At (macPtr + BitVec.ofNat 64 msgOff)) ⋆
            region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
            region tbufPtr h.digestLen ⋆
            region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ Eq (st.1.At out) ⋆
            region (out + BitVec.ofNat 64 st.1.length) (outLen.toNat - st.1.length) ⋆
            region wsPtr 1152 ⋆ Eq (secBs.At secPtr) ⋆ R_loop) m_m)
        (fun _ _ => ?_) (fun _ _ m_m ⟨hmsgXs, hm_m⟩ => ?_)
      · by_cases hi0 : idx = 0
        · subst hi0
          have hst2Nil : st.2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hst2L)
          have hspTb := region_split_eq (a := tbufPtr) (n := 48) (n1 := h.digestLen)
            (n2 := 48 - h.digestLen) (by cases h <;> decide) (by decide)
          simp only [↓reduceIte, hspTb] at hml
          sym => fsteps_nogrp; tactic =>
            refine ⟨by dsimp only [lift2, msgOff, msgLen, info]
                       simp only [hst2Nil, List.length_nil, Nat.sub_zero, Nat.zero_add]
                       rw [show (1 : BitVec 64) = 1#64 from rfl,
                         bv64_add_ofNat
                           (a := (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length) (b := 1)
                           (by change info.length + 1 < 2 ^ 64; omega)]; rfl,
              by simp only [msgOff, hst2Nil, List.length_nil, Nat.sub_zero, List.nil_append]
                 fperm hml⟩
        · have hst2D : st.2.length = h.digestLen := by simp [hi0] at hst2L; exact hst2L
          simp only [hi0, ↓reduceIte] at hml
          have hspMac48 := region_split_eq (a := macPtr) (n := 48) (n1 := 48 - h.digestLen)
            (n2 := h.digestLen) (by cases h <;> decide) (by decide)
          rw [hspMac48] at hml
          have hltCtr : (1#32 : BitVec 32).ult (BitVec.ofNat 32 (idx + 1)) = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32), decide_eq_true_eq]; omega
          sym => fsteps_nogrp; tactic =>
            have hsub48 : (48 : BitVec 64) - BitVec.ofNat 64 h.digestLen =
                BitVec.ofNat 64 (48 - h.digestLen) :=
              bv64_sub_ofNat (by cases h <;> decide) (by decide)
            refine wpRoInd_memcpy_region (srcBs := st.2) hCopy
              (by dsimp [Arg.val]; rw [hst2D]; cases h <;> decide)
              ⟨_, (by dsimp only [Arg.val]; rw [hst2D, hsub48, bv64_sext0, BitVec.add_zero]
                      fperm hml),
                fun m_cp hm_cp => ?_⟩
            dsimp only [Arg.val] at hm_cp; rw [hsub48, bv64_sext0, BitVec.add_zero] at hm_cp
            have hm_cm := sep_bytes_merge (p := macPtr + BitVec.ofNat 64 (48 - h.digestLen))
              (xs := st.2) (ys := info)
              (by rw [hst2D]; cases h <;> simp [Tls13Hash.digestLen] <;> omega)
              (by rw [hst2D, BitVec.add_assoc, bv64_add_ofNat (by cases h <;> decide),
                show 48 - h.digestLen + h.digestLen = 48 by cases h <;> decide]; fperm hm_cp)
            have hrTb := eq_At_to_region_sep hst2D
              (by fperm hm_cm : (Eq (st.2.At tbufPtr) ⋆ _) m_cp)
            sym => fsteps_nogrp; tactic =>
              refine ⟨by dsimp only [msgOff, msgLen, info]
                         rw [hst2D, hsub48, show (1 : BitVec 64) = 1#64 from rfl,
                           bv64_add_ofNat (a := h.digestLen)
                             (b := (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length)
                             (by change h.digestLen + info.length < 2 ^ 64
                                 cases h <;> simp [Tls13Hash.digestLen] <;> omega),
                           bv64_add_ofNat
                             (a := h.digestLen +
                               (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length) (b := 1)
                             (by change h.digestLen + info.length + 1 < 2 ^ 64
                                 cases h <;> simp [Tls13Hash.digestLen] <;> omega)],
                by simp only [msgOff, hst2D]; fperm hrTb⟩
      · cases hmsgXs
        have hspCtr := region_split_eq (a := macPtr + 48#64 + BitVec.ofNat 64 info.length)
          (n := 528 - info.length) (n1 := 1) (n2 := 527 - info.length) (by omega) (by omega)
        rw [hspCtr] at hm_m
        have hcC := sep_mono (fun _ hf => region_to_cell_bits (b := 1) hf)
          (by fperm hm_m : (region (macPtr + 48#64 + BitVec.ofNat 64 info.length) 1 ⋆ _) m_m)
        rw [sep_ex_l] at hcC; obtain ⟨_, hcC⟩ := hcC
        sym => fstep; fstep; fstep; fstep; fstep; tactic =>
          rename_i m_ct hm_ct
          have hst2Le48 : st.2.length ≤ 48 := by
            rw [hst2L]; by_cases h0 : idx = 0 <;> simp [h0] <;> cases h <;> decide
          have hm_msg := hkdf_ctr_merge (prevT := st.2) (info := info) (ctr := idx + 1)
            hst2Le48 (by omega) (by omega) (by rw [← BitVec.add_assoc]; fperm hm_ct)
          let msgBs := st.2 ++ info ++ [UInt8.ofNat (idx + 1)]
          have hmsgBsL : msgBs.length = msgLen := by simp [msgBs, msgLen]; omega
          let ti := h.hmac secBs msgBs
          have htiL : ti.length = h.digestLen := h.hmac_length _ _
          refine wpRoInd_group1 (ts := [i64])
            (fun xs m_hm => xs = (1#64, ()) ∧
              (Eq (ti.At tbufPtr) ⋆
                region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                Eq (msgBs.At (macPtr + BitVec.ofNat 64 msgOff)) ⋆ region macPtr msgOff ⋆
                region (macPtr + 48#64 + BitVec.ofNat 64 info.length + 1#64) (527 - info.length) ⋆
                region wsPtr 1152 ⋆ Eq (secBs.At secPtr) ⋆ Eq (st.1.At out) ⋆
                region (out + BitVec.ofNat 64 st.1.length) (outLen.toNat - st.1.length) ⋆
                R_loop) m_hm)
            (fun _ hRc => ?_) (fun _ _ m_hm ⟨hrc1, hm_hm⟩ => ?_)
          · have hm_pre := hkdf_hmac_pre_perm hm_msg
            dsimp only [R_loop, R_rest] at hm_msg
            cases h with
            | sha256 =>
              dsimp only [Tls13Hash.digestLen] at hm_msg hm_pre hsecMax ⊢
              sym => fsteps_nogrp; tactic =>
                refine wpRoInd_hmac256_call (keyBs := secBs) (msgBs := msgBs) hHmac256
                  (by dsimp [Arg.val]; omega)
                  (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by dsimp [msgLen]; omega), hmsgBsL])
                  (by dsimp [Arg.val]; omega)
                  (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by dsimp [msgLen]; omega)]
                      dsimp only [msgLen]; unfold HmacHkdf.maxMsgBytes; omega)
                  ⟨_, (by dsimp only [Arg.val]; rw [bv64_sext0, BitVec.add_zero, BitVec.add_zero]
                          exact hm_pre), fun m_h hm_h => ?_⟩
                dsimp only [Arg.val] at hm_h
                rw [bv64_sext0, BitVec.add_zero, BitVec.add_zero] at hm_h
                exact hRc (1#64, ()) m_h ⟨rfl, hkdf_hmac_post_perm hm_h⟩
            | sha384 =>
              dsimp only [Tls13Hash.digestLen] at hm_msg hm_pre hsecMax ⊢
              sym => fsteps_nogrp; tactic =>
                refine wpRoInd_hmac384_call (keyBs := secBs) (msgBs := msgBs) hHmac384
                  (by dsimp [Arg.val]; omega)
                  (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by dsimp [msgLen]; omega), hmsgBsL])
                  (by dsimp [Arg.val]; omega)
                  (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by dsimp [msgLen]; omega)]
                      dsimp only [msgLen]; unfold Sha512.maxMsgBytes; omega)
                  ⟨_, (by dsimp only [Arg.val]; rw [bv64_sext0, BitVec.add_zero, BitVec.add_zero]
                          exact hm_pre), fun m_h hm_h => ?_⟩
                dsimp only [Arg.val] at hm_h
                rw [bv64_sext0, BitVec.add_zero, BitVec.add_zero] at hm_h
                exact hRc (1#64, ()) m_h ⟨rfl, hkdf_hmac_post_perm hm_h⟩
          · cases hrc1
            let takeN := min h.digestLen (outLen.toNat - st.1.length)
            have hsubRem : outLen - BitVec.ofNat 64 (min (h.digestLen * idx) outLen.toNat) =
                BitVec.ofNat 64 (outLen.toNat - st.1.length) := by
              rw [hst1L]; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (by
                rw [BitVec.le_def]
                simp [Nat.mod_eq_of_lt (by omega : min (h.digestLen * idx) outLen.toNat < 2 ^ 64)]
                omega)]
              simp [Nat.mod_eq_of_lt (by omega : min (h.digestLen * idx) outLen.toNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega :
                  outLen.toNat - min (h.digestLen * idx) outLen.toNat < 2 ^ 64)]
            have hm_macBack := hkdf_mac_unsplit (macPtr := macPtr) (prevT := st.2) (info := info)
              (ctrB := UInt8.ofNat (idx + 1)) hst2Le48 (by omega) (by fperm hm_hm)
            sym => fstep; fstep; fstep; tactic =>
              refine wpRoInd_group1 (ts := [i64])
                (fun xs ml => xs = (BitVec.ofNat 64 takeN, ()) ∧ ml = m_hm)
                (fun _ hTk => by
                  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
                    CmpOp.evalBits, i64]
                  rw [hsubRem]; exact hkdf_take_branch (by omega) (by cases h <;> decide) hTk)
                (fun _ _ _ ⟨htkEq, hmeq⟩ => ?_)
              cases htkEq; cases hmeq
              have hspOut := region_split_eq (a := out + BitVec.ofNat 64 st.1.length)
                (n := outLen.toNat - st.1.length) (n1 := takeN)
                (n2 := outLen.toNat - (st.1.length + takeN)) (by omega) (by omega)
              rw [BitVec.add_assoc, bv64_add_ofNat (by omega)] at hspOut; rw [hspOut] at hm_macBack
              have hm_tiSp := sep_bytes_split (p := tbufPtr) (xs := ti.take takeN)
                (ys := ti.drop takeN)
                (by rw [List.length_take_of_le (by omega), List.length_drop, htiL]
                    cases h <;> simp [Tls13Hash.digestLen] <;> omega)
                (by rw [List.take_append_drop]; fperm hm_macBack)
              sym => fsteps_nogrp; tactic =>
                refine wpRoInd_memcpy_region (srcBs := ti.take takeN) hCopy
                  (by dsimp [Arg.val]; rw [List.length_take_of_le (by omega), BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)])
                  ⟨_, (by dsimp only [Arg.val]
                          rw [List.length_take_of_le (by omega), ← hst1L, bv64_sext0,
                            BitVec.add_zero]
                          fperm hm_tiSp), fun m_nxt hm_nxt => ?_⟩
                dsimp only [Arg.val] at hm_nxt; rw [← hst1L, bv64_sext0, BitVec.add_zero] at hm_nxt
                have hm_nxt' := hkdf_step_reassemble (out := out) (tbufPtr := tbufPtr)
                  (secBs := secBs) (info := info) hidxLe (by omega) outLen.isLt
                  (by dsimp only [takeN, ti, msgBs, st] at hm_nxt; fperm hm_nxt)
                have hdoneNxt : BitVec.ofNat 64 (min (h.digestLen * idx) outLen.toNat) +
                    BitVec.ofNat 64 takeN =
                    BitVec.ofNat 64 (min (h.digestLen * (idx + 1)) outLen.toNat) := by
                  dsimp only [takeN]; rw [hst1Eq]
                  exact hkdf_done_next h outLen.toNat idx (by omega) outLen.isLt
                have hctrNxt := hkdf_ctr_next idx (by omega)
                sym => fsteps_nogrp; tactic =>
                  rw [hdoneNxt, hctrNxt]
                  refine ih (idx + 1) m_nxt (by omega) ⟨by omega, ?_⟩
                  simp only [Nat.succ_ne_zero, ↓reduceIte]; fperm hm_nxt'
    · have hidxEq := hkdf_idx_eq_nblocks h outLen.toNat idx hidxLe hdoneLt
      subst hidxEq
      dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      refine ⟨fun ht => by
        dsimp only [Arg.val, liftCmp, CmpOp.evalBits, i64] at ht
        exact absurd ht (by rw [hkdf_bv64_ult_false (by omega) (by omega)]; decide),
        fun _ => hAfter _ ml ⟨rfl, hkdf_exit_reassemble rfl rfl hlblMax hhshMax houtMax hkeyBack
          (by dsimp only [R_loop] at hml; fperm hml)⟩⟩
  · refine wpRoInd_memzero_arr (n := 128) hZero (by decide) (by fperm hm_end) fun m1 hm1 => ?_
    refine wpRoInd_memzero_arr (n := 48) hZero (by decide) (by fperm hm1) fun m2 hm2 => ?_
    refine wpRoInd_memzero_arr (n := 1152) hZero (by decide) (by fperm hm2) fun m3 hm3 => ?_
    refine wpRoInd_memzero_arr (n := 576) hZero (by decide) (by fperm hm3) fun m_z hm_z => ?_
    rw [hok1]
    refine wpRoInd_group1 (fun _ ml => ml = m_z)
      (fun _ _ => by sym => fsteps_nogrp; tactic => rfl) (fun _ _ _ hm_eq => ?_)
    cases hm_eq; exact hdone m_z (by dsimp only [R_rest] at hm_z; fperm hm_z)

/-- Positive `bssl_tls13_hkdf_expand_label(out, out_len, md, secret, label, hash)` WP
(`ssl/tls13_enc.cc:100-138`): exact RFC 8446 §7.1 `HkdfLabel` framing, `out_len = 0` immediate
success, iterative `T(i)` expansion over `hmac_sha256` (`32` B) and `hmac_sha384` (`48` B) up to
`255 * hlen`, full stack buffer zeroization, and output equality to `Tls13.hkdfExpandLabel`. -/
public theorem bssl_tls13_hkdf_expand_label_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hHmac256 : Γ.Has "hmac_sha256" HmacHkdf.hmacSha256Spec)
    (hHmac384 : Γ.Has "hmac_sha384" Sha384.hmacSha384Spec)
    (h : Tls13Hash) (out outLen md secret label hash : BitVec 64)
    (secIn lblIn hshIn : BitVec 64) (secBs lblBs hshBs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hmdNe : md ≠ 0#64) (hsecNe : secret ≠ 0#64) (hlblNe : label ≠ 0#64) (hhshNe : hash ≠ 0#64)
    (houtNe : outLen = 0#64 ∨ out ≠ 0#64)
    (hsecInNe : secBs.length = 0 ∨ secIn ≠ 0#64)
    (hlblInNe : lblBs.length = 0 ∨ lblIn ≠ 0#64)
    (hhshInNe : hshBs.length = 0 ∨ hshIn ≠ 0#64)
    (houtMax : outLen.toNat ≤ 255 * h.digestLen)
    (hlblMax : lblBs.length ≤ 249) (hhshMax : hshBs.length ≤ 255)
    (hsecMax : secBs.length <
      match h with | .sha256 => HmacHkdf.maxMsgBytes | .sha384 => Sha512.maxMsgBytes)
    (hldMd : loadVal (roLoadMem ro.mem m) i32 (md + 4#64) = some (BitVec.ofNat 32 h.digestLen))
    (hm : (IvecMem secret secIn (BitVec.ofNat 64 secBs.length) ⋆
      IvecMem label lblIn (BitVec.ofNat 64 lblBs.length) ⋆
      IvecMem hash hshIn (BitVec.ofNat 64 hshBs.length) ⋆
      Eq (secBs.At secIn) ⋆ Eq (lblBs.At lblIn) ⋆ Eq (hshBs.At hshIn) ⋆
      region out outLen.toNat ⋆ R) m)
    (hQ : ∀ m', (IvecMem secret secIn (BitVec.ofNat 64 secBs.length) ⋆
      IvecMem label lblIn (BitVec.ofNat 64 lblBs.length) ⋆
      IvecMem hash hshIn (BitVec.ofNat 64 hshBs.length) ⋆
      Eq (secBs.At secIn) ⋆ Eq (lblBs.At lblIn) ⋆ Eq (hshBs.At hshIn) ⋆
      Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆ R) m' →
      Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_hkdf_expand_label_body
      (out, outLen, md, secret, label, hash, ()) m Q X := by
  have hsecLt64 : secBs.length < 2 ^ 64 := by
    cases h <;> simp [HmacHkdf.maxMsgBytes, Sha512.maxMsgBytes] at hsecMax <;> omega
  by_cases hol0 : outLen = 0#64
  · subst hol0
    exact hkdf_expand_label_zero_wp ro Γ Ψ h out md secret label hash secIn lblIn hshIn
      secBs lblBs hshBs R m Q X hmdNe hsecNe hlblNe hhshNe hsecInNe hlblInNe hhshInNe
      hlblMax hhshMax hldMd hm hQ
  have houtPos : 0 < outLen.toNat := by
    have : outLen.toNat ≠ 0 := fun h0 => hol0 (BitVec.eq_of_toNat_eq h0); omega
  have houtPtrNe : out ≠ 0#64 := houtNe.elim (absurd · hol0) id
  have hllN : (BitVec.ofNat 64 lblBs.length).toNat = lblBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hhlN : (BitVec.ofNat 64 hshBs.length).toNat = hshBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hslN : (BitVec.ofNat 64 secBs.length).toNat = secBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsecLt64]
  have h255 : (255#64 * BitVec.ofNat 64 h.digestLen).toNat = 255 * h.digestLen := by
    cases h <;> decide
  dsimp only [Func.wpRoInd, bssl_tls13_hkdf_expand_label_body]; dsimp only [IvecMem] at hm hQ
  sym => fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
    refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => by sym => fsteps; tactic => rfl)
      (fun _ _ _ hmEq => ?_); cases hmEq
    refine wpRoInd_group1 (ts := [i64])
      (fun xs m' => xs = (BitVec.ofNat 64 h.digestLen, ()) ∧ m = m')
      (fun _ _ => ?_) (fun _ _ _ hxs => ?_)
    · cases h with
      | sha256 => sym => fstep; tactic =>
          exact ⟨32#32, hldMd, by sym => fsteps; tactic => exact ⟨rfl, rfl⟩⟩
      | sha384 => sym => fstep; tactic =>
          refine ⟨48#32, hldMd, ?_⟩; sym => fstep; fstep; fstep; tactic =>
            exact ⟨48#32, hldMd, by sym => fsteps; tactic => exact ⟨rfl, rfl⟩⟩
    · rcases hxs with ⟨rfl, rfl⟩
      sym => fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
        refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => by
          by_cases h0 : BitVec.ofNat 64 lblBs.length = 0#64
          · sym => fsteps; tactic => rfl
          · have : lblIn ≠ 0#64 := hlblInNe.elim (fun hz => absurd (by rw [hz]) h0) id
            sym => fsteps; tactic => rfl) (fun _ _ _ h1 => ?_); cases h1
        refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => by
          by_cases h0 : BitVec.ofNat 64 hshBs.length = 0#64
          · sym => fsteps; tactic => rfl
          · have : hshIn ≠ 0#64 := hhshInNe.elim (fun hz => absurd (by rw [hz]) h0) id
            sym => fsteps; tactic => rfl) (fun _ _ _ h2 => ?_); cases h2
        refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => by
          by_cases h0 : BitVec.ofNat 64 secBs.length = 0#64
          · sym => fsteps; tactic => rfl
          · have : secIn ≠ 0#64 := hsecInNe.elim (fun hz => absurd (by rw [hz]) h0) id
            sym => fsteps; tactic => rfl) (fun _ _ _ h3 => ?_); cases h3
        sym => fsteps_nogrp; tactic =>
          rename_i macPtr macBs _ hmacL _ m_mac hm_mac done_mac hdone_mac
          have hm_mac' := sep_eq_m_elim hm hm_mac; clear hm_mac
          refine wpRoInd_zero_init_loop (by decide) hmacL (by fperm hm_mac') fun _ hm_mz => ?_
          have hm_m9 := hkdf_split_mac576 hm_mz; clear hm_mz
          sym =>
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            fstep; fstep; fstep
            tactic =>
            rename_i hm_p9
            have hm_p9m := hkdf_prefix9_merge (p := macPtr) (outLen := outLen)
              (lblLen := BitVec.ofNat 64 lblBs.length) (by omega) (by fperm hm_p9)
            clear hm_p9; rw [hllN] at hm_p9m
            let pfx9 : List UInt8 := Spec.encodeU16BE outLen.toNat ++
              [UInt8.ofNat (6 + lblBs.length)] ++ [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20]
            have hpfx9L : pfx9.length = 9 := by simp [pfx9, Spec.encodeU16BE]
            let R_ivecs : Mem 64 → Prop :=
              cell64 secret secIn ⋆ cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆
              cell64 label lblIn ⋆ cell64 (label + 8#64) (BitVec.ofNat 64 lblBs.length) ⋆
              cell64 hash hshIn ⋆ cell64 (hash + 8#64) (BitVec.ofNat 64 hshBs.length) ⋆
              Eq (secBs.At secIn) ⋆ Eq (lblBs.At lblIn) ⋆ Eq (hshBs.At hshIn) ⋆
              region out outLen.toNat ⋆ R
            refine wpRoInd_group1 (ts := [i64])
              (fun xs ml => xs = (BitVec.ofNat 64 (57 + lblBs.length), ()) ∧
                (region macPtr 48 ⋆ Eq ((pfx9 ++ lblBs).At (macPtr + 48#64)) ⋆
                  region (macPtr + BitVec.ofNat 64 (57 + lblBs.length)) (519 - lblBs.length) ⋆
                  R_ivecs) ml)
              (fun _ hJ => ?_) (fun _ _ m_l ⟨hlPos, hm_l⟩ => ?_)
            · by_cases hl0 : lblBs.length = 0
              · have hln : lblBs = [] := List.eq_nil_of_length_eq_zero hl0; subst hln
                sym => fsteps_nogrp; tactic =>
                  refine ⟨rfl, ?_⟩; dsimp only [R_ivecs, pfx9]; rw [List.append_nil]; fperm hm_p9m
              · have hspLbl := region_split_eq (a := macPtr + 57#64) (n := 519)
                  (n1 := lblBs.length) (n2 := 519 - lblBs.length) (by omega) (by decide)
                rw [BitVec.add_assoc, bv64_add_ofNat (by omega)] at hspLbl; rw [hspLbl] at hm_p9m
                sym => fsteps_nogrp; tactic =>
                  refine wpRoInd_memcpy_region (srcBs := lblBs) hCopy (by dsimp [Arg.val]; omega)
                    ⟨_, (by dsimp only [Arg.val]
                            rw [show (48 : BitVec 64) + 9 = 57#64 from rfl]; fperm hm_p9m),
                      fun m_lc hm_lc => ?_⟩
                  dsimp only [Arg.val] at hm_lc
                  rw [show (48 : BitVec 64) + 9 = 57#64 from rfl] at hm_lc
                  have hm_lm := sep_bytes_merge (p := macPtr + 48#64) (xs := pfx9) (ys := lblBs)
                    (by omega) (by rw [hpfx9L, BitVec.add_assoc,
                      show (48#64 : BitVec 64) + 9#64 = 57#64 from rfl]; fperm hm_lc)
                  refine wpRoInd_let_add (wpRoInd_load_cell64 (v := BitVec.ofNat 64 lblBs.length)
                    (by dsimp only [Arg.val]; fperm hm_lm) (wpRoInd_let_add ?_))
                  exact hJ _ _ ⟨by apply Prod.ext
                                   · dsimp only [vals, Arg.val]; apply BitVec.eq_of_toNat_eq
                                     simp [Nat.mod_eq_of_lt (by omega : 57 + lblBs.length < 2 ^ 64),
                                       Nat.mod_eq_of_lt (by omega : lblBs.length < 2 ^ 64)]
                                   · rfl, by dsimp only [R_ivecs]; fperm hm_lm⟩
            · cases hlPos
              have hspHlen := region_split_eq (a := macPtr + BitVec.ofNat 64 (57 + lblBs.length))
                (n := 519 - lblBs.length) (n1 := 1) (n2 := 518 - lblBs.length) (by omega) (by omega)
              rw [BitVec.add_assoc, bv64_add_ofNat (by omega),
                show 57 + lblBs.length + 1 = 58 + lblBs.length by omega] at hspHlen
              rw [hspHlen] at hm_l
              have hcH := sep_mono (fun _ hf => region_to_cell_bits (b := 1) hf)
                (by fperm hm_l : (region (macPtr + BitVec.ofNat 64 (57 + lblBs.length)) 1 ⋆ _) m_l)
              rw [sep_ex_l] at hcH; obtain ⟨_, hcH⟩ := hcH; dsimp only [R_ivecs] at hcH
              sym => fstep; fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
                rename_i m_hl hm_hl
                have hbyteH : cell (t := i8) (macPtr + BitVec.ofNat 64 (57 + lblBs.length))
                      (BitVec.setWidth 8 (BitVec.ofNat 64 hshBs.length &&& 255#64)) =
                    Eq ([UInt8.ofNat hshBs.length].At
                      (macPtr + BitVec.ofNat 64 (57 + lblBs.length))) := by
                  rw [byte_At_eq_cell_i8]; congr 1
                  have h1 := hkdf_u8_lo (BitVec.ofNat 64 hshBs.length)
                  rw [hhlN, Nat.mod_eq_of_lt (by omega : hshBs.length < 256)] at h1
                  rw [← h1]; apply BitVec.eq_of_toNat_eq; simp
                rw [hbyteH] at hm_hl
                have hm_hlm := sep_bytes_merge (p := macPtr + 48#64) (xs := pfx9 ++ lblBs)
                  (ys := [UInt8.ofNat hshBs.length]) (by simp [hpfx9L]; omega)
                  (by simp only [List.length_append, hpfx9L, BitVec.add_assoc,
                    bv64_add_ofNat (a := 48) (b := 9 + lblBs.length) (by omega),
                    show 48 + (9 + lblBs.length) = 57 + lblBs.length by omega]; fperm hm_hl)
                clear hm_hl
                let info := CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs
                have hinfoEq : info = pfx9 ++ lblBs ++ [UInt8.ofNat hshBs.length] ++ hshBs :=
                  (hkdfLabel_framing_eq outLen.toNat lblBs hshBs).1
                have hinfoL : info.length = 10 + lblBs.length + hshBs.length :=
                  (hkdfLabel_framing_eq outLen.toNat lblBs hshBs).2
                refine wpRoInd_group1 (ts := [i64])
                  (fun xs ml => xs = (BitVec.ofNat 64 (58 + lblBs.length + hshBs.length), ()) ∧
                    (region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
                      region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
                      R_ivecs) ml)
                  (fun _ hJ => ?_) (fun _ _ m_i ⟨hiPos, hm_i⟩ => ?_)
                · by_cases hh0 : hshBs.length = 0
                  · have hhn : hshBs = [] := List.eq_nil_of_length_eq_zero hh0; subst hhn
                    sym => fsteps_nogrp; tactic =>
                      refine ⟨by rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                                   bv64_add_ofNat (by omega),
                                   show 57 + lblBs.length + 1 = 58 + lblBs.length + 0 by omega]
                                 rfl, ?_⟩
                      rw [hinfoL, hinfoEq, List.append_nil, List.length_nil,
                        show 10 + lblBs.length + 0 = 10 + lblBs.length by omega,
                        show 528 - (10 + lblBs.length) = 518 - lblBs.length by omega,
                        BitVec.add_assoc, bv64_add_ofNat (by omega),
                        show 48 + (10 + lblBs.length) = 58 + lblBs.length by omega]
                      dsimp only [R_ivecs]; fperm hm_hlm
                  · have hspHsh : region (macPtr + BitVec.ofNat 64 (58 + lblBs.length))
                        (518 - lblBs.length) =
                      (region (macPtr + BitVec.ofNat 64 (58 + lblBs.length)) hshBs.length ⋆
                        region (macPtr + 48#64 + BitVec.ofNat 64 info.length)
                          (528 - info.length)) := by
                      simpa [hinfoL, BitVec.add_assoc,
                        bv64_add_ofNat (a := 58 + lblBs.length) (b := hshBs.length) (by omega),
                        bv64_add_ofNat (a := 48) (b := 10 + lblBs.length + hshBs.length) (by omega),
                        show 48 + (10 + lblBs.length + hshBs.length) =
                          58 + lblBs.length + hshBs.length by omega] using
                        region_split_eq (a := macPtr + BitVec.ofNat 64 (58 + lblBs.length))
                          (n := 518 - lblBs.length) (n1 := hshBs.length) (n2 := 528 - info.length)
                          (by omega) (by omega)
                    rw [hspHsh] at hm_hlm
                    sym => fsteps_nogrp; tactic =>
                      have hpos58 : BitVec.ofNat 64 (57 + lblBs.length) + 1 =
                          BitVec.ofNat 64 (58 + lblBs.length) := by
                        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                          bv64_add_ofNat (a := 57 + lblBs.length) (b := 1) (by omega)]
                        congr 1; omega
                      refine wpRoInd_memcpy_region (srcBs := hshBs) hCopy
                        (by dsimp [Arg.val]; omega)
                        ⟨_, (by dsimp only [Arg.val]; rw [hpos58]; fperm hm_hlm),
                          fun m_hc hm_hc => ?_⟩
                      dsimp only [Arg.val] at hm_hc; rw [hpos58] at hm_hc
                      have hm_hm := sep_bytes_merge (p := macPtr + 48#64)
                        (xs := pfx9 ++ lblBs ++ [UInt8.ofNat hshBs.length]) (ys := hshBs)
                        (by simp [hpfx9L]; omega)
                        (by simp only [List.length_append, List.length_singleton, hpfx9L,
                          BitVec.add_assoc, bv64_add_ofNat (a := 48) (b := 9 + lblBs.length + 1)
                            (by omega), show 48 + (9 + lblBs.length + 1) = 58 + lblBs.length
                            by omega]; fperm hm_hc)
                      refine wpRoInd_let_add (wpRoInd_load_cell64
                        (v := BitVec.ofNat 64 hshBs.length)
                        (by dsimp only [Arg.val]; fperm hm_hm) (wpRoInd_let_add ?_))
                      exact hJ _ _ ⟨by apply Prod.ext
                                       · dsimp only [vals, Arg.val]; apply BitVec.eq_of_toNat_eq
                                         simp [Nat.mod_eq_of_lt
                                             (by omega : 57 + lblBs.length < 2 ^ 64),
                                           Nat.mod_eq_of_lt (by omega : hshBs.length < 2 ^ 64),
                                           Nat.mod_eq_of_lt (by omega :
                                             58 + lblBs.length + hshBs.length < 2 ^ 64)]; omega
                                       · rfl,
                                     by rw [← hinfoEq] at hm_hm; dsimp only [R_ivecs]; fperm hm_hm⟩
                · cases hiPos
                  have hinfoSub : BitVec.ofNat 64 (58 + lblBs.length + hshBs.length) - 48#64 =
                      BitVec.ofNat 64 info.length := by
                    rw [bv64_sub_ofNat (by omega) (by omega), hinfoL]; congr 1; omega
                  sym => fstep; fstep; tactic =>
                    rename_i keyPtr keyBs _ hkeyL _ m_k hm_k done_k hdone_k
                    have hm_k' := eq_At_to_region_sep hkeyL
                      (by fperm (sep_eq_m_elim hm_i hm_k)); clear hm_k
                    repeat (
                      first
                      | refine wpRoInd_let_add ?_
                      | (refine wpRoInd_zero_i64_at0 hm_k' ?_ ?_ fun _ hm_k' => ?_
                         · decide
                         · decide)
                      | (refine wpRoInd_zero_i64_at hm_k' ?_ ?_ fun _ hm_k' => ?_
                         · decide
                         · decide))
                    dsimp only [R_ivecs, Arg.val] at hm_k'
                    let R_tail : Mem 64 → Prop :=
                      cell64 secret secIn ⋆ cell64 label lblIn ⋆
                      cell64 (label + 8#64) (BitVec.ofNat 64 lblBs.length) ⋆
                      cell64 hash hshIn ⋆ cell64 (hash + 8#64) (BitVec.ofNat 64 hshBs.length) ⋆
                      Eq (lblBs.At lblIn) ⋆ Eq (hshBs.At hshIn) ⋆ R
                    let R_rest : Mem 64 → Prop :=
                      cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail
                    let SecPost : Tup Val [i64] → Mem 64 → Prop := fun xs ml =>
                      ∃ (secPtr : BitVec 64) (R_key : Mem 64 → Prop), xs = (secPtr, ()) ∧
                        (Eq (secBs.At secPtr) ⋆ R_key ⋆ region macPtr 48 ⋆
                          Eq (info.At (macPtr + 48#64)) ⋆
                          region (macPtr + 48#64 + BitVec.ofNat 64 info.length)
                            (528 - info.length) ⋆ region out outLen.toNat ⋆ R_rest) ml ∧
                        ∀ mx, (Eq (secBs.At secPtr) ⋆ R_key) mx →
                          (region keyPtr 128 ⋆ Eq (secBs.At secIn)) mx
                    sym => fstep; tactic =>
                      refine wpRoInd_group1 (ts := [i64]) SecPost (fun _ hJ => ?_)
                        (fun _ _ m_sec ⟨secPtr, R_key, hspEq, hm_sec, hkeyBack⟩ => ?_)
                      · by_cases hs0 : secBs.length = 0
                        · have hsn : secBs = [] := List.eq_nil_of_length_eq_zero hs0; subst hsn
                          sym => fsteps_nogrp; tactic =>
                            refine ⟨keyPtr, region keyPtr 128 ⋆ Eq (([]:List UInt8).At secIn),
                              by simp,
                              by rw [eq_nil_At_eq_emp]; dsimp only [R_rest, R_tail]; fperm hm_k',
                              fun mx hmx => by simp only [eq_nil_At_eq_emp] at hmx ⊢; fperm hmx⟩
                        · have hsNe : BitVec.ofNat 64 secBs.length ≠ 0#64 := fun heq => by
                            have h0 := congrArg BitVec.toNat heq
                            rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0; omega
                          sym => fstep; fstep; fstep; fstep; tactic =>
                            refine wpRoInd_group1 (ts := [i64]) SecPost (fun _ hJ2 => ?_)
                              (fun _ _ _ hi => hJ _ _ hi)
                            by_cases hs128 : secBs.length ≤ 128
                            · have hspK := region_split_eq (a := keyPtr) (n := 128)
                                (n1 := secBs.length) (n2 := 128 - secBs.length)
                                (by omega) (by decide)
                              rw [hspK] at hm_k'
                              sym => fsteps_nogrp; tactic =>
                                refine wpRoInd_memcpy_region (srcBs := secBs) hCopy
                                  (by dsimp [Arg.val]; omega)
                                  ⟨_, (by dsimp only [Arg.val]
                                          rw [bv64_sext0, BitVec.add_zero]; fperm hm_k'),
                                    fun m_kc hm_kc => ?_⟩
                                dsimp only [Arg.val] at hm_kc
                                rw [bv64_sext0, BitVec.add_zero] at hm_kc
                                dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2,
                                  i64, i32]
                                refine hJ2 _ _ ⟨keyPtr,
                                  region (keyPtr + BitVec.ofNat 64 secBs.length)
                                    (128 - secBs.length) ⋆ Eq (secBs.At secIn),
                                  by simp,
                                  by dsimp only [R_rest, R_tail]; fperm hm_kc, fun mx hmx => ?_⟩
                                have h1 := eq_At_to_region_sep (p := keyPtr) (bs := secBs) rfl
                                  (by fperm hmx)
                                rw [hspK]; fperm h1
                            · refine wpRoInd_let_add (wpRoInd_load_cell64
                                (v := BitVec.ofNat 64 secBs.length)
                                (by dsimp only [Arg.val]; fperm hm_k') ?_)
                              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
                                CmpOp.evalBits, i64]
                              have hgt :
                                  BitVec.ule (BitVec.ofNat 64 secBs.length) (128 : BitVec 64) =
                                    false := by
                                simp only [BitVec.ule, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt hsecLt64,
                                  show (128 : BitVec 64).toNat = 128 from rfl,
                                  decide_eq_false_iff_not]; omega
                              exact ⟨fun ht => absurd ht (by rw [hgt]; decide), fun _ =>
                                hJ2 _ _ ⟨secIn, region keyPtr 128, rfl,
                                  by dsimp only [R_rest, R_tail]; fperm hm_k',
                                  fun mx hmx => by fperm hmx⟩⟩
                      · cases hspEq
                        refine FC.Head.head_wpRoInd_stackalloc hm_sec
                          (checkStackAllocOk_iff.mp (by decide))
                          fun tbufPtr tbufBs _ htbufL _ m_tb hm_tb done_tb hdone_tb => ?_
                        rw [ChaChaPoly.bytes_eq_eq_At] at hm_tb
                        have hm_tb' := eq_At_to_region_sep htbufL (by fperm hm_tb); clear hm_tb
                        repeat (
                          first
                          | refine wpRoInd_let_add ?_
                          | (refine wpRoInd_zero_i64_at0 hm_tb' ?_ ?_ fun _ hm_tb' => ?_
                             · decide
                             · decide)
                          | (refine wpRoInd_zero_i64_at hm_tb' ?_ ?_ fun _ hm_tb' => ?_
                             · decide
                             · decide))
                        dsimp only [Arg.val] at hm_tb'
                        refine FC.Head.head_wpRoInd_stackalloc hm_tb'
                          (checkStackAllocOk_iff.mp (by decide))
                          fun wsPtr wsBs _ hwsL _ m_ws hm_ws done_ws hdone_ws => ?_
                        rw [ChaChaPoly.bytes_eq_eq_At] at hm_ws
                        refine wpRoInd_zero_init_loop (by decide) hwsL (by fperm hm_ws)
                          fun m_w0 hm_w0 => ?_
                        have hm_w0r := eq_At_to_region_sep (bs := List.replicate 1152 0)
                          (n := 1152) (List.length_replicate ..) hm_w0
                        refine hkdf_while_loop_wp ro Γ Ψ hCopy hZero hHmac256 hHmac384 h out outLen
                          secret macPtr _ keyPtr secPtr tbufPtr wsPtr secIn secBs lblBs hshBs R_key
                          R_tail done_ws m_w0 _ _ houtMax hlblMax hhshMax hsecMax hinfoSub hkeyBack
                          (by dsimp only [R_rest] at hm_w0r; fperm hm_w0r) fun m_z hm_z => ?_
                        obtain ⟨m1, h1s, h1p⟩ := sep_region_reclaim_l hm_z
                        refine hdone_ws (1#32, ()) m_z ⟨m1, h1s, ?_⟩
                        obtain ⟨m2, h2s, h2p⟩ := sep_region_reclaim_l h1p
                        refine hdone_tb (1#32, ()) m1 ⟨m2, h2s, ?_⟩
                        obtain ⟨m3, h3s, h3p⟩ := sep_region_reclaim_l h2p
                        refine hdone_k (1#32, ()) m2 ⟨m3, h3s, ?_⟩
                        obtain ⟨m4, h4s, h4p⟩ := sep_region_reclaim_l h3p
                        refine hdone_mac (1#32, ()) m3 ⟨m4, h4s, ?_⟩
                        sym => fsteps_nogrp; tactic =>
                          dsimp only [R_tail] at h4p; fperm h4p

/-! ## 4. Concrete Non-Vacuous Witnesses -/

/-- Non-vacuous witness: `bssl_tls13_hkdf_expand_label_wp` SHA-256 `"derived"` (32 B, empty hash)
and `"key"` (16 B, empty ctx) expansions produce exact `Tls13.hkdfExpandLabel .sha256` bytes. -/
public theorem bssl_tls13_hkdf_expand_label_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hHmac256 : Γ.Has "hmac_sha256" HmacHkdf.hmacSha256Spec)
    (hHmac384 : Γ.Has "hmac_sha384" Sha384.hmacSha384Spec)
    (secBs : List UInt8) (hsecL : secBs.length = 32)
    (mdPtr : BitVec 64) (hmdNe : mdPtr ≠ 0#64) (m1 m2 : Mem 64)
    (hld1 : loadVal (roLoadMem ro.mem m1) i32 (mdPtr + 4#64) = some 32#32)
    (hld2 : loadVal (roLoadMem ro.mem m2) i32 (mdPtr + 4#64) = some 32#32)
    (hm1 : (IvecMem 0x2000#64 0x5000#64 32#64 ⋆ IvecMem 0x3000#64 0x6000#64 7#64 ⋆
      IvecMem 0x4000#64 0#64 0#64 ⋆ Eq (secBs.At 0x5000#64) ⋆
      Eq ((CbsCbb.asciiBytes "derived").At 0x6000#64) ⋆ region 0x1000#64 32) m1)
    (hm2 : (IvecMem 0x2000#64 0x5000#64 32#64 ⋆ IvecMem 0x3000#64 0x6000#64 3#64 ⋆
      IvecMem 0x4000#64 0#64 0#64 ⋆ Eq (secBs.At 0x5000#64) ⋆
      Eq ((CbsCbb.asciiBytes "key").At 0x6000#64) ⋆ region 0x1000#64 16) m2) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_hkdf_expand_label_body
      (0x1000#64, 32#64, mdPtr, 0x2000#64, 0x3000#64, 0x4000#64, ()) m1
      (fun (rc, ()) m' => rc = 1#32 ∧ ∃ R',
        (Eq ((Tls13.hkdfExpandLabel .sha256 secBs (CbsCbb.asciiBytes "derived") [] 32).At
          0x1000#64) ⋆ R') m') (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_tls13_hkdf_expand_label_body
      (0x1000#64, 16#64, mdPtr, 0x2000#64, 0x3000#64, 0x4000#64, ()) m2
      (fun (rc, ()) m' => rc = 1#32 ∧ ∃ R',
        (Eq ((Tls13.hkdfExpandLabel .sha256 secBs (CbsCbb.asciiBytes "key") [] 16).At
          0x1000#64) ⋆ R') m') (fun _ _ _ _ => False) := by
  have hdL : (CbsCbb.asciiBytes "derived").length = 7 := by decide
  have hkL : (CbsCbb.asciiBytes "key").length = 3 := by decide
  refine ⟨?_, ?_⟩
  · refine bssl_tls13_hkdf_expand_label_wp ro Γ Ψ hCopy hZero hHmac256 hHmac384 .sha256
      0x1000#64 32#64 mdPtr 0x2000#64 0x3000#64 0x4000#64 0x5000#64 0x6000#64 0#64 secBs
      (CbsCbb.asciiBytes "derived") [] emp m1 _ _ hmdNe (by decide) (by decide) (by decide)
      (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl rfl) (by decide)
      (by rw [hdL]; decide) (by decide) (by rw [hsecL]; unfold HmacHkdf.maxMsgBytes; decide) hld1
      (by rw [hsecL, hdL, List.length_nil, eq_nil_At_eq_emp]; fperm hm1)
      fun m' hm' => ⟨rfl,
        IvecMem 0x2000#64 0x5000#64 32#64 ⋆ IvecMem 0x3000#64 0x6000#64 7#64 ⋆
          IvecMem 0x4000#64 0#64 0#64 ⋆ Eq (secBs.At 0x5000#64) ⋆
          Eq ((CbsCbb.asciiBytes "derived").At 0x6000#64),
        by rw [hsecL, hdL, List.length_nil, eq_nil_At_eq_emp] at hm'; fperm hm'⟩
  · refine bssl_tls13_hkdf_expand_label_wp ro Γ Ψ hCopy hZero hHmac256 hHmac384 .sha256
      0x1000#64 16#64 mdPtr 0x2000#64 0x3000#64 0x4000#64 0x5000#64 0x6000#64 0#64 secBs
      (CbsCbb.asciiBytes "key") [] emp m2 _ _ hmdNe (by decide) (by decide) (by decide)
      (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl rfl) (by decide)
      (by rw [hkL]; decide) (by decide) (by rw [hsecL]; unfold HmacHkdf.maxMsgBytes; decide) hld2
      (by rw [hsecL, hkL, List.length_nil, eq_nil_At_eq_emp]; fperm hm2)
      fun m' hm' => ⟨rfl,
        IvecMem 0x2000#64 0x5000#64 32#64 ⋆ IvecMem 0x3000#64 0x6000#64 3#64 ⋆
          IvecMem 0x4000#64 0#64 0#64 ⋆ Eq (secBs.At 0x5000#64) ⋆
          Eq ((CbsCbb.asciiBytes "key").At 0x6000#64),
        by rw [hsecL, hkL, List.length_nil, eq_nil_At_eq_emp] at hm'; fperm hm'⟩

/-- Non-vacuous witness: `bssl_transcript_init_hash_wp` idempotent re-init (`0x1301` -> `1#32`),
cipher mismatch reject (`0x1302` -> `0#32`), and null transcript reject (`0#32`). -/
public theorem bssl_transcript_init_hash_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hro256 : ro.addr "k_evp_sha256__ro_bytes" = some 0x9000#64)
    (hro384 : ro.addr "k_evp_sha384__ro_bytes" = some 0x9100#64) :
    let tr := SSL_TRANSCRIPT.mk 0x9000#64 0x1301#32 0#32 0#64 64#64 0x5000#64
      (bssl_hash_ctx_u.mk 0#1664)
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_hash_body (0x4000#64, 0x1301#16, ()) (tr.At 0x4000#64)
      (fun (rc, ()) m' => rc = 1#32 ∧ m' = tr.At 0x4000#64) (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_hash_body (0x4000#64, 0x1302#16, ()) (tr.At 0x4000#64)
      (fun (rc, ()) m' => rc = 0#32 ∧ m' = tr.At 0x4000#64) (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_hash_body (0#64, 0x1301#16, ()) ∅
      (fun (rc, ()) m' => rc = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False) := by
  intro tr; refine ⟨?_, ?_, ?_⟩
  · refine bssl_transcript_init_hash_wp BsslHashCtxMem bsslHashCtxMem_to_region ro Γ Ψ
      hSha256 hSha384 hZero 0x4000#64 0x1301#16 (tr.At 0x4000#64) _ _ ?_
    rw [ite_eq_right (by decide)]; refine ⟨tr, emp, by rw [Std.ExtHashMap.sep_emp], ?_⟩
    rw [ite_eq_right (by decide), show Spec.cipherFromId? (UInt16.ofBitVec 0x1301#16) =
      some .aes128GcmSha256 from by decide]
    exact ⟨0x9000#64, hro256, by rw [ite_eq_left (by decide)]; exact ⟨by decide, rfl⟩⟩
  · refine bssl_transcript_init_hash_wp BsslHashCtxMem bsslHashCtxMem_to_region ro Γ Ψ
      hSha256 hSha384 hZero 0x4000#64 0x1302#16 (tr.At 0x4000#64) _ _ ?_
    rw [ite_eq_right (by decide)]; refine ⟨tr, emp, by rw [Std.ExtHashMap.sep_emp], ?_⟩
    rw [ite_eq_right (by decide), show Spec.cipherFromId? (UInt16.ofBitVec 0x1302#16) =
      some .aes256GcmSha384 from by decide]
    exact ⟨0x9100#64, hro384, by rw [ite_eq_left (by decide)]; exact ⟨by decide, rfl⟩⟩
  · exact bssl_transcript_init_hash_wp BsslHashCtxMem bsslHashCtxMem_to_region ro Γ Ψ
      hSha256 hSha384 hZero 0#64 0x1301#16 ∅ _ _ (by rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩)

/-- Non-vacuous witness: `bssl_transcript_update_for_hrr_wp` replaces a live SHA-256 transcript
with `[0xFE, 0, 0, 32] ++ sha256Digest msg`, refining `Spec.BoringTranscript.updateForHrr`. -/
public theorem bssl_transcript_update_for_hrr_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetHash : Γ.Has "bssl_transcript_get_hash"
      (bsslTranscriptGetHashCtxSpec BsslHashCtxMem .sha256))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) (mdV : EVP_MD) (R_ro : Mem 64 → Prop)
    (m : Mem 64)
    (hm : (TranscriptHdrMem 0x4000#64 0x9000#64 0x1301#32 0#32 0#64 64#64 0x5000#64 ⋆
      BsslHashCtxMem .sha256 [0x01, 0x00, 0x00, 0x01, 0x42] (0x4000#64 + 40#64)) m)
    (hdisj : m.inter ro.mem = ∅) (hroV : (Eq (mdV.At 0x9000#64) ⋆ R_ro) ro.mem)
    (hInitInd : ∀ xs mu Qu Xu, MdInitSpec BsslHashCtxMem .sha256 xs mu Qu Xu →
      Ψ mdV.init [i64] [] xs mu Qu Xu)
    (hUpdInd : ∀ xs mu Qu Xu, MdUpdateSpec BsslHashCtxMem .sha256 xs mu Qu Xu →
      Ψ mdV.update [i64, i64, i64] [] xs mu Qu Xu) :
    let msg : List UInt8 := [0x01, 0x00, 0x00, 0x01, 0x42]
    let bt : BufferedTranscript :=
      { md? := some .sha256, err := false, hashedMsgs := msg, buffer := [], bufferCap := 64 }
    Func.wpRoInd ro Γ Ψ bssl_transcript_update_for_hrr_body (0x4000#64, ()) m
      (fun (rc, ()) m' => rc = 0#32 ∨ (rc = 1#32 ∧
        bt.toBoring.updateForHrr = some bt.updateForHrr.2.toBoring ∧
        (TranscriptHdrMem 0x4000#64 0x9000#64 0x1301#32 0#32 0#64 64#64 0x5000#64 ⋆
          BsslHashCtxMem .sha256 ([0xFE, 0x00, 0x00, 0x20] ++ HmacHkdf.sha256Digest msg)
            (0x4000#64 + 40#64)) m')) (fun _ _ _ _ => False) := by
  intro msg bt
  refine bssl_transcript_update_for_hrr_wp BsslHashCtxMem bsslHashCtxMem_to_region ro Γ Ψ .sha256
    hGetHash hZero 0x4000#64 m _ _ ?_
  rw [ite_eq_right (by decide)]
  refine ⟨0x9000#64, 0#64, 64#64, 0x5000#64, 0x1301#32, 0#32, _, by fperm hm, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨bt, [], emp, mdV, R_ro, rfl, rfl, fun h => absurd h.2 (by decide),
    by rw [ite_eq_right (fun h => h.2 rfl)]; fperm hm, hdisj, hroV, hInitInd, hUpdInd,
    fun _ _ => Or.inl rfl, fun m' ⟨_, _, hh, hb⟩ hm' => Or.inr ⟨rfl, hb rfl, ?_⟩⟩
  rw [ite_eq_right (fun h => h.2 rfl), hh] at hm'; fperm hm'

#assert_std3 bsslHashCtxMem_to_region
#assert_std3 bssl_transcript_init_hash_wp
#assert_std3 bssl_transcript_update_for_hrr_wp
#assert_std3 hkdfLabel_framing_eq
#assert_std3 bssl_tls13_hkdf_expand_label_wp
#assert_std3 bssl_tls13_hkdf_expand_label_nonvacuous
#assert_std3 bssl_transcript_init_hash_nonvacuous
#assert_std3 bssl_transcript_update_for_hrr_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.HkdfTranscript

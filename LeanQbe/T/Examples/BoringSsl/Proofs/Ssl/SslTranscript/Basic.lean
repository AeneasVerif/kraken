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
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslTranscript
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
# Shared Infrastructure for `Proofs.Ssl.SslTranscript` (`Basic`)

FrameCalc V2.9 helpers (`0` `public section`, `<= std3`) shared across all `5` per-function
`SSL_TRANSCRIPT` WP proof leaves:
1. `EvpMdDispatch`: `.data.rel.ro` `EVP_MD` vtable & indirect-call dispatch bundle for SHA-256 and
   SHA-384 tying `Ψ` to canonical `Spec.Crypto.Fipsmodule.Digest.Digests` specs.
2. Separation-logic `.rodata` disjointness, `region`/`Eq (_.At _)` splitting, `TrFrameBytesReadable`
   frame-lifting, and `TranscriptHdrMem` / `SSL_TRANSCRIPT` decomposition lemmas.
3. `HashCtxMem` byte-serialization, relocation (`hashCtxMem_relocate`), and uniform `mdInit` /
   `mdUpdate` / `mdFinal` dispatch bridges.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

fc_unfold TranscriptHdrMem

/-! ## 1. `EVP_MD` Indirect-Call Dispatch Bundle -/

/-- `.data.rel.ro` `EVP_MD` vtables for SHA-256 and SHA-384 and `Ψ` dispatch against canonical
`Spec.Crypto.Fipsmodule.Digest.Digests` contracts. -/
@[expose] public def EvpMdDispatch (ro : RoState) (Ψ : CodeSpecEnv) : Prop :=
  (∃ (mdPtr : BitVec 64) (mdV : EVP_MD) (R_ro : Mem 64 → Prop),
    ro.addr (evpMdSym .sha256) = some mdPtr ∧ mdPtr ≠ 0#64 ∧
    mdV.md_size = 32#32 ∧ (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem ∧
    (∀ xs m Q X, bsslMdSha256InitSpec xs m Q X → Ψ mdV.init [i64] [] xs m Q X) ∧
    (∀ xs m Q X, bsslMdSha256UpdateSpec ro xs m Q X →
      Ψ mdV.update [i64, i64, i64] [] xs m Q X) ∧
    (∀ xs m Q X, bsslMdSha256FinalSpec xs m Q X → Ψ mdV.final_md [i64, i64] [] xs m Q X)) ∧
  (∃ (mdPtr : BitVec 64) (mdV : EVP_MD) (R_ro : Mem 64 → Prop),
    ro.addr (evpMdSym .sha384) = some mdPtr ∧ mdPtr ≠ 0#64 ∧
    mdV.md_size = 48#32 ∧ (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem ∧
    (∀ xs m Q X, bsslMdSha384InitSpec xs m Q X → Ψ mdV.init [i64] [] xs m Q X) ∧
    (∀ xs m Q X, bsslMdSha384UpdateSpec ro xs m Q X →
      Ψ mdV.update [i64, i64, i64] [] xs m Q X) ∧
    (∀ xs m Q X, bsslMdSha384FinalSpec xs m Q X → Ψ mdV.final_md [i64, i64] [] xs m Q X))

/-! ## 2. Generic `wpRoInd`, Separation-Logic, & `.rodata` Disjointness Helpers -/

public theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_callInd_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m Q' (fun _ _ _ _ => False))
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨Q', _, hpre, hcont, fun _ _ _ _ hf => False.elim hf⟩

public theorem region_to_eq_At {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  exact ⟨bs, hl, sep_iff.mpr ⟨bs.At p, m2, hu, hd, rfl, hR⟩⟩

public theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m :=
  sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm

public theorem sep_bytes_merge {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m) :
    (Eq ((xs ++ ys).At p) ⋆ R) m := by
  rw [Mem.At_append_sep xs ys p hfit]; fperm hm

public theorem sep_bytes_split {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64) (hm : (Eq ((xs ++ ys).At p) ⋆ R) m) :
    (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m := by
  rw [Mem.At_append_sep xs ys p hfit] at hm; fperm hm

public theorem sep_eq_m_elim {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m ma : Mem 64} (hm : P m) (hall : (Eq m ⋆ bytes p bs) ma) : (P ⋆ Eq (bs.At p)) ma := by
  rw [ChaChaPoly.bytes_eq_eq_At] at hall; rcases sep_iff.mp hall with ⟨_, m2, hu, hd, rfl, h2⟩
  exact sep_iff.mpr ⟨m, m2, hu, hd, hm, h2⟩

public theorem sep_region_reclaim_l {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop}
    {mo : Mem 64} (h : (region p sz ⋆ P) mo) : ∃ m', (Eq m' ⋆ region p sz) mo ∧ P m' := by
  have h' : (P ⋆ region p sz) mo := by fperm h
  rcases sep_iff.mp h' with ⟨m1, m2, hu, hd, hP, hR⟩
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

public theorem bind_stack_ptr {A : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m_all : Mem 64} {Goal : Prop} (_h : (A ⋆ bytes p bs) m_all) (k : ∀ ptr, ptr = p → Goal) :
    Goal := k p rfl

public theorem bind_mem {P : Mem 64 → Prop} {m : Mem 64} {Goal : Prop} (_h : P m)
    (k : ∀ m', m' = m → Goal) : Goal := k m rfl

public theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, not_and]

public theorem sep_carry_ro_disj {P R : Mem 64 → Prop} {roMem m : Mem 64}
    (hdisj : m.inter roMem = ∅) (hm : (P ⋆ R) m) :
    (P ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  have hm2 : m2.inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
  exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2, hm2⟩

public theorem region_inter_ro_of_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {roMem m : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (region p n ⋆ R) m) :
    ∀ m1, region p n m1 → m1.inter roMem = ∅ := by
  rcases sep_iff.mp hm with ⟨m0, m2, hu, _, ⟨bs0, hl0, rfl⟩, _⟩
  rintro m1 ⟨bs1, hl1, rfl⟩
  exact mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr
      (Or.inl (by simpa [mem_At_iff, hl0, hl1] using hk)))

public theorem sep_inter_ro_union {A B : Mem 64 → Prop} {roMem : Mem 64}
    (hA : ∀ m1, A m1 → m1.inter roMem = ∅) (hB : ∀ m2, B m2 → m2.inter roMem = ∅) :
    ∀ m, (A ⋆ B) m → m.inter roMem = ∅ := by
  intro m hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, _, h1, h2⟩
  refine mem_inter_empty_iff.mpr fun k hk => ?_
  rw [← hu] at hk
  rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
  · exact mem_inter_empty_iff.mp (hA m1 h1) k hk1
  · exact mem_inter_empty_iff.mp (hB m2 h2) k hk2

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

public theorem cell32_to_region_sep {p : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell (t := i32) p v ⋆ R) m) : (region p 4 ⋆ R) m :=
  sep_mono (fun _ hc => by
    rw [FC.cell_i32_eq_bytes, ChaChaPoly.bytes_eq_eq_At] at hc
    exact ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 _, hc.symm⟩) hm

public theorem cell64_to_region_sep {p v : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hc => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hc.symm⟩) hm

public theorem cell64_inter_ro_of_sep {p v : BitVec 64} {R : Mem 64 → Prop}
    {roMem m : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (cell64 p v ⋆ R) m) :
    ∀ v' m1, cell64 p v' m1 → m1.inter roMem = ∅ := fun v' m1 h1 =>
  region_inter_ro_of_sep hdisj (cell64_to_region_sep hm) m1
    ⟨Int.toBytes 8 v'.toInt, Int.toBytes_length 8 _, h1.symm⟩

public theorem cell32_inter_ro_of_sep {p : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop}
    {roMem m : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (cell (t := i32) p v ⋆ R) m) :
    ∀ v' m1, cell (t := i32) p v' m1 → m1.inter roMem = ∅ := fun v' m1 h1 => by
  rw [FC.cell_i32_eq_bytes, ChaChaPoly.bytes_eq_eq_At] at h1
  exact region_inter_ro_of_sep hdisj (cell32_to_region_sep hm) m1
    ⟨Int.toBytes 4 v'.toInt, Int.toBytes_length 4 _, h1.symm⟩

public theorem trHdr_inter_ro_of_sep {trPtr mdPtr bufLen bufCap bufPtr : BitVec 64}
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
  have c3 := cell64_inter_ro_of_sep hdisj
    (by fperm hm : (cell64 (trPtr + 16#64) bufLen ⋆ _) m) bl'
  have c4 := cell64_inter_ro_of_sep hdisj
    (by fperm hm : (cell64 (trPtr + 24#64) bufCap ⋆ _) m) bc'
  have c5 := cell64_inter_ro_of_sep hdisj
    (by fperm hm : (cell64 (trPtr + 32#64) bufPtr ⋆ _) m) bp'
  exact sep_inter_ro_union (sep_inter_ro_union (sep_inter_ro_union
    (sep_inter_ro_union (sep_inter_ro_union c0 c1) c2) c3) c4) c5 m1 h1

/-- Lift `TrFrameBytesReadable` from frame `R` into a larger frame `P ⋆ R`. -/
public theorem trFrameBytesReadable_lift {ro : RoState} {m : Mem 64} {P R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (h : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m (P ⋆ R) p bs := by
  intro mr hmr
  rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, hP, hR2⟩
  obtain ⟨R', hbs⟩ := h m2 hR2
  have hcomb : (P ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, hP, hbs⟩
  exact ⟨P ⋆ R', by fperm hcomb⟩

/-! ## 3. `SSL_TRANSCRIPT` Header/Struct & Cipher-ID Helpers -/

public theorem int_toBytes_zero : ∀ n : Nat, Int.toBytes n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [Int.toBytes, List.replicate_succ, int_toBytes_zero n]

private theorem list_split7_248 (xs : List UInt8) (_h : xs.length = 248) :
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

public theorem cipherFromId?_iff (cid : BitVec 16) :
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
        · have hb : ∀ x : UInt16, cid ≠ x.toBitVec →
              (UInt16.ofBitVec cid == x) = false := fun x hne =>
            beq_eq_false_iff_ne.mpr fun h => hne (congrArg UInt16.toBitVec h)
          simp [hb tlsCipherAes128GcmSha256 h1, hb tlsCipherAes256GcmSha384 h2,
            hb tlsCipherChaCha20Poly1305Sha256 h3] at hc
  · rintro (rfl | rfl | rfl)
    · exact ⟨.aes128GcmSha256, by decide⟩
    · exact ⟨.aes256GcmSha384, by decide⟩
    · exact ⟨.chacha20Poly1305Sha256, by decide⟩

public theorem cipherFromId?_cases {cid : BitVec 16} {c : Tls13Cipher}
    (hc : Spec.cipherFromId? (UInt16.ofBitVec cid) = some c) :
    (cid = 0x1301#16 ∧ c = .aes128GcmSha256) ∨
    (cid = 0x1302#16 ∧ c = .aes256GcmSha384) ∨
    (cid = 0x1303#16 ∧ c = .chacha20Poly1305Sha256) := by
  rcases (cipherFromId?_iff cid).mp ⟨c, hc⟩ with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩
  · exact Or.inr (Or.inl ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩)
  · exact Or.inr (Or.inr ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩)

public theorem zext16_32_eq {x : BitVec 16} {k : Nat} (hk : k < 2 ^ 16)
    (h : BitVec.setWidth 32 x = BitVec.ofNat 32 k) : x = BitVec.ofNat 16 k := by
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht ⊢
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)] at ht
  rw [Nat.mod_eq_of_lt hk]; exact ht

/-! ## 4. `HashCtxMem` Byte Serialization, Relocation, & Uniform `EVP_MD` Dispatch -/

private theorem bytes_At_eq_imp_eq {p : BitVec 64} {xs ys : List UInt8}
    (hl : xs.length = ys.length) (hmax : xs.length ≤ 2 ^ 64)
    (heq : xs.At p = ys.At p) : xs = ys := by
  refine List.ext_getElem hl fun i hi1 hi2 => ?_
  have h1 := get?_At_idx xs p i (Nat.lt_of_lt_of_le hi1 hmax) hmax
  have h2 := get?_At_idx ys p i (Nat.lt_of_lt_of_le hi2 (hl ▸ hmax)) (hl ▸ hmax)
  rw [List.getElem?_eq_getElem hi1] at h1
  rw [List.getElem?_eq_getElem hi2] at h2
  rw [heq] at h1; exact Option.some.inj (h1.symm.trans h2)

private theorem flatMap_toBytes_len {α : Type _} (k : Nat) (f : α → Int) (ws : List α) :
    (ws.flatMap fun w => Int.toBytes k (f w)).length = k * ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, Int.toBytes_length, ih, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    omega

private theorem array32_eq_bytes {p : BitVec 64} {ws : List (BitVec 32)}
    (hfit : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) p ws = Eq ((ws.flatMap fun w => Int.toBytes 4 w.toInt).At p) := by
  induction ws generalizing p with
  | nil =>
    funext m; simp only [array, List.flatMap_nil, list_At_nil_eq_empty, emp_iff]
    exact propext ⟨Eq.symm, Eq.symm⟩
  | cons w ws ih =>
    have h4 : (Int.toBytes 4 w.toInt).length = 4 := Int.toBytes_length 4 _
    have htl : (ws.flatMap fun x => Int.toBytes 4 x.toInt).length = 4 * ws.length :=
      flatMap_toBytes_len 4 BitVec.toInt ws
    simp only [array, List.flatMap_cons]
    rw [ih (by simp at hfit; omega), FC.cell_i32_eq_bytes, ChaChaPoly.bytes_eq_eq_At,
      Mem.At_append_sep _ _ p (by rw [h4, htl]; simp at hfit; omega), h4]
    rfl

private theorem array64_eq_bytes {p : BitVec 64} {ws : List (BitVec 64)}
    (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws = Eq ((ws.flatMap fun w => Int.toBytes 8 w.toInt).At p) := by
  induction ws generalizing p with
  | nil =>
    funext m; simp only [array64, List.flatMap_nil, list_At_nil_eq_empty, emp_iff]
    exact propext ⟨Eq.symm, Eq.symm⟩
  | cons w ws ih =>
    have h8 : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 _
    have htl : (ws.flatMap fun x => Int.toBytes 8 x.toInt).length = 8 * ws.length :=
      flatMap_toBytes_len 8 BitVec.toInt ws
    simp only [array64, List.flatMap_cons]
    rw [ih (by simp at hfit; omega),
      show cell64 p w = Eq ((Int.toBytes 8 w.toInt).At p) from rfl,
      Mem.At_append_sep _ _ p (by rw [h8, htl]; simp at hfit; omega), h8]
    rfl

private theorem sha256Ctx_flatLen (acc : List UInt8) :
    ((HmacHkdf.sha256Chain acc).toWords.flatMap fun w => Int.toBytes 4 w.toInt).length = 32 := by
  have hl : (HmacHkdf.sha256Chain acc).toWords.length = 8 := by
    rw [HmacHkdf.State.toWords_length]
  generalize (HmacHkdf.sha256Chain acc).toWords = ws at hl
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4,
    _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [List.flatMap_cons, Int.toBytes_length] at hl ⊢

private theorem sha384Chain_flatLen (acc : List UInt8) :
    ((Spec.Ssl.SslTranscript.sha384Chain acc).toList.flatMap
      fun w => Int.toBytes 8 w.toInt).length = 64 := by
  cases Spec.Ssl.SslTranscript.sha384Chain acc
  simp [Sha384.Spec.State512.toList, List.flatMap_cons, Int.toBytes_length]

private theorem sha256_hashCtx_split (acc : List UInt8) (p : BitVec 64) (pad1 pad2 : List UInt8)
    (hp1 : pad1.length = 64 - acc.length % 64) (hp2 : pad2.length = 96) :
    let r := acc.length % 64
    let bits := acc.length * 8
    let bs := ((HmacHkdf.sha256Chain acc).toWords.flatMap fun w => Int.toBytes 4 w.toInt) ++
      Int.toBytes 4 (BitVec.ofNat 32 bits).toInt ++
      Int.toBytes 4 (BitVec.ofNat 32 (bits / 2 ^ 32)).toInt ++
      HmacHkdf.sha256Tail acc ++ pad1 ++
      Int.toBytes 4 (BitVec.ofNat 32 r).toInt ++
      Int.toBytes 4 (32#32 : BitVec 32).toInt ++ pad2
    bs.length = 208 ∧
    Eq (bs.At p) =
      (array (t := i32) p (HmacHkdf.sha256Chain acc).toWords ⋆
        cell (t := i32) (p + 32#64) (BitVec.ofNat 32 bits) ⋆
        cell (t := i32) (p + 36#64) (BitVec.ofNat 32 (bits / 2 ^ 32)) ⋆
        Eq ((HmacHkdf.sha256Tail acc).At (p + 40#64)) ⋆
        Eq (pad1.At (p + 40#64 + BitVec.ofNat 64 r)) ⋆
        cell (t := i32) (p + 104#64) (BitVec.ofNat 32 r) ⋆
        cell (t := i32) (p + 108#64) 32#32 ⋆
        Eq (pad2.At (p + 112#64))) := by
  intro r bits bs
  have hrLt : r < 64 := Nat.mod_lt _ (by decide)
  have htl : (HmacHkdf.sha256Tail acc).length = r := HmacHkdf.sha256Tail_length acc
  have hfl : ((HmacHkdf.sha256Chain acc).toWords.flatMap fun w => Int.toBytes 4 w.toInt).length =
      32 := sha256Ctx_flatLen acc
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  have hbsL : bs.length = 208 := by
    simp only [bs, List.length_append, hfl, h4, htl, hp1, hp2]; omega
  refine ⟨hbsL, ?_⟩
  have ha32 : array (t := i32) p (HmacHkdf.sha256Chain acc).toWords =
      Eq (((HmacHkdf.sha256Chain acc).toWords.flatMap fun w => Int.toBytes 4 w.toInt).At p) :=
    array32_eq_bytes (by rw [HmacHkdf.State.toWords_length]; decide)
  have hc32 : ∀ (q : BitVec 64) (v : BitVec 32),
      cell (t := i32) q v = Eq ((Int.toBytes 4 v.toInt).At q) := fun q v => by
    rw [FC.cell_i32_eq_bytes, ChaChaPoly.bytes_eq_eq_At]
  rw [ha32, hc32, hc32, hc32, hc32]
  dsimp only [bs]
  rw [Mem.At_append_sep _ _ p (by simp [List.length_append, hfl, h4, htl, hp1, hp2]; omega),
    Mem.At_append_sep _ _ p (by simp [List.length_append, hfl, h4, htl, hp1]; omega),
    Mem.At_append_sep _ _ p (by simp [List.length_append, hfl, h4, htl, hp1]; omega),
    Mem.At_append_sep _ _ p (by simp [List.length_append, hfl, h4, htl, hp1]; omega),
    Mem.At_append_sep _ _ p (by simp [List.length_append, hfl, h4, htl]; omega),
    Mem.At_append_sep _ _ p (by simp [List.length_append, hfl, h4]),
    Mem.At_append_sep _ _ p (by simp [hfl, h4])]
  simp only [List.length_append, hfl, h4, htl, hp1]
  have ha1 : p + BitVec.ofNat 64 (32 + 4) = p + 36#64 := rfl
  have ha2 : p + BitVec.ofNat 64 (32 + 4 + 4) = p + 40#64 := rfl
  have ha3 : p + BitVec.ofNat 64 (32 + 4 + 4 + r) = p + 40#64 + BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha4 : p + BitVec.ofNat 64 (32 + 4 + 4 + r + (64 - r)) = p + 104#64 := by
    rw [show 32 + 4 + 4 + r + (64 - r) = 104 by omega]
  have ha5 : p + BitVec.ofNat 64 (32 + 4 + 4 + r + (64 - r) + 4) = p + 108#64 := by
    rw [show 32 + 4 + 4 + r + (64 - r) + 4 = 108 by omega]
  have ha6 : p + BitVec.ofNat 64 (32 + 4 + 4 + r + (64 - r) + 4 + 4) = p + 112#64 := by
    rw [show 32 + 4 + 4 + r + (64 - r) + 4 + 4 = 112 by omega]
  rw [ha1, ha2, ha3, ha4, ha5, ha6]

private theorem sha384_hashCtx_split (acc : List UInt8) (p : BitVec 64) (pad : List UInt8)
    (hp : pad.length = 128 - acc.length % 128) :
    let r := acc.length % 128
    let metaW := packSha512Meta r 48 (acc.length / 2 ^ 64)
    let lowW := BitVec.ofNat 64 acc.length
    let bs := ((Spec.Ssl.SslTranscript.sha384Chain acc).toList.flatMap
        fun w => Int.toBytes 8 w.toInt) ++
      ([metaW, lowW].flatMap fun w => Int.toBytes 8 w.toInt) ++
      Spec.Ssl.SslTranscript.sha384Tail acc ++ pad
    bs.length = 208 ∧
    Eq (bs.At p) =
      (array64 p (Spec.Ssl.SslTranscript.sha384Chain acc).toList ⋆
        array64 (p + 64#64) [metaW, lowW] ⋆
        Eq ((Spec.Ssl.SslTranscript.sha384Tail acc).At (p + 80#64)) ⋆
        Eq (pad.At (p + 80#64 + BitVec.ofNat 64 r))) := by
  intro r metaW lowW bs
  have hrLt : r < 128 := Nat.mod_lt _ (by decide)
  have htl : (Spec.Ssl.SslTranscript.sha384Tail acc).length = r := by
    simp [Spec.Ssl.SslTranscript.sha384Tail, r]; omega
  have hfl : ((Spec.Ssl.SslTranscript.sha384Chain acc).toList.flatMap
      fun w => Int.toBytes 8 w.toInt).length = 64 := sha384Chain_flatLen acc
  have hml : ([metaW, lowW].flatMap fun w => Int.toBytes 8 w.toInt).length = 16 := by
    simp [List.flatMap_cons, Int.toBytes_length]
  have hbsL : bs.length = 208 := by
    simp only [bs, List.length_append, hfl, hml, htl, hp]; omega
  refine ⟨hbsL, ?_⟩
  have hlen8 : (Spec.Ssl.SslTranscript.sha384Chain acc).toList.length = 8 := by
    cases Spec.Ssl.SslTranscript.sha384Chain acc; rfl
  have ha1 : array64 p (Spec.Ssl.SslTranscript.sha384Chain acc).toList =
      Eq (((Spec.Ssl.SslTranscript.sha384Chain acc).toList.flatMap
        fun w => Int.toBytes 8 w.toInt).At p) :=
    array64_eq_bytes (by rw [hlen8]; decide)
  have ha2 : array64 (p + 64#64) [metaW, lowW] =
      Eq (([metaW, lowW].flatMap fun w => Int.toBytes 8 w.toInt).At (p + 64#64)) :=
    array64_eq_bytes (by simp)
  rw [ha1, ha2]; dsimp only [bs]
  rw [Mem.At_append_sep _ _ p (by simp [List.length_append, hfl, htl, hp]; omega),
    Mem.At_append_sep _ _ p (by simp [List.length_append, hfl, htl]; omega),
    Mem.At_append_sep _ _ p (by simp [hfl])]
  simp only [List.length_append, hfl, hml, htl]
  have hx1 : p + BitVec.ofNat 64 (64 + 16) = p + 80#64 := rfl
  have hx2 : p + BitVec.ofNat 64 (64 + 16 + r) = p + 80#64 + BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hx1, hx2]

/-- Every `HashCtxMem h acc p` state equals `bs.At p` for a `208`-byte list `bs`. -/
public theorem hashCtxMem_to_bytes (h : Tls13Hash) (acc : List UInt8) (p : BitVec 64)
    (m : Mem 64) (hm : HashCtxMem h acc p m) :
    ∃ bs : List UInt8, bs.length = 208 ∧ m = bs.At p := by
  have hmE : (HashCtxMem h acc p ⋆ emp) m := by simpa [sep_emp] using hm
  cases h with
  | sha256 =>
    dsimp only [HashCtxMem, Sha256CtxMem] at hmE
    obtain ⟨pad1, hp1, h1⟩ := region_to_eq_At (by fperm hmE :
      (region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆ _) m)
    obtain ⟨pad2, hp2, h2⟩ := region_to_eq_At (by fperm h1 : (region (p + 112#64) 96 ⋆ _) m)
    obtain ⟨hbsL, hbsEq⟩ := sha256_hashCtx_split acc p pad1 pad2 hp1 hp2
    let bs := ((HmacHkdf.sha256Chain acc).toWords.flatMap fun w => Int.toBytes 4 w.toInt) ++
      Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8)).toInt ++
      Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)).toInt ++
      HmacHkdf.sha256Tail acc ++ pad1 ++
      Int.toBytes 4 (BitVec.ofNat 32 (acc.length % 64)).toInt ++
      Int.toBytes 4 (32#32 : BitVec 32).toInt ++ pad2
    have h4 : (Eq (bs.At p) ⋆ emp) m := by rw [hbsEq]; fperm h2
    have h3 : bs.At p = m := by simpa [sep_emp] using h4
    exact ⟨bs, hbsL, h3.symm⟩
  | sha384 =>
    dsimp only [HashCtxMem, Sha384CtxMem] at hmE
    obtain ⟨pad, hp, h1⟩ := region_to_eq_At (by fperm hmE :
      (region (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)) (128 - acc.length % 128) ⋆ _) m)
    obtain ⟨hbsL, hbsEq⟩ := sha384_hashCtx_split acc p pad hp
    let bs := ((Spec.Ssl.SslTranscript.sha384Chain acc).toList.flatMap
        fun w => Int.toBytes 8 w.toInt) ++
      ([packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64),
        BitVec.ofNat 64 acc.length].flatMap fun w => Int.toBytes 8 w.toInt) ++
      Spec.Ssl.SslTranscript.sha384Tail acc ++ pad
    have h4 : (Eq (bs.At p) ⋆ emp) m := by rw [hbsEq]; fperm h1
    have h3 : bs.At p = m := by simpa [sep_emp] using h4
    exact ⟨bs, hbsL, h3.symm⟩

/-- `HashCtxMem h acc p` occupies the exact `208`-byte `SSL_TRANSCRIPT.hash.raw` region. -/
public theorem hashCtxMem_to_region (h : Tls13Hash) (acc : List UInt8) (p : BitVec 64)
    (m : Mem 64) (hm : HashCtxMem h acc p m) : region p 208 m :=
  hashCtxMem_to_bytes h acc p m hm

/-- `HashCtxMem h acc` is translation-invariant (relocatable across byte copies such as
`bssl_transcript_get_hash`'s stack copy `tmp.raw`). -/
public theorem hashCtxMem_relocate (h : Tls13Hash) (acc : List UInt8) (p1 p2 : BitVec 64)
    (bs : List UInt8) (hbsL : bs.length = 208) (hm : HashCtxMem h acc p1 (bs.At p1)) :
    HashCtxMem h acc p2 (bs.At p2) := by
  have hmE : (HashCtxMem h acc p1 ⋆ emp) (bs.At p1) := by simpa [sep_emp] using hm
  cases h with
  | sha256 =>
    dsimp only [HashCtxMem, Sha256CtxMem] at hmE ⊢
    obtain ⟨pad1, hp1, h1⟩ := region_to_eq_At (by fperm hmE :
      (region (p1 + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆ _)
        (bs.At p1))
    obtain ⟨pad2, hp2, h2⟩ := region_to_eq_At (by fperm h1 :
      (region (p1 + 112#64) 96 ⋆ _) (bs.At p1))
    obtain ⟨hL1, hEq1⟩ := sha256_hashCtx_split acc p1 pad1 pad2 hp1 hp2
    obtain ⟨_, hEq2⟩ := sha256_hashCtx_split acc p2 pad1 pad2 hp1 hp2
    let bs' := ((HmacHkdf.sha256Chain acc).toWords.flatMap fun w => Int.toBytes 4 w.toInt) ++
      Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8)).toInt ++
      Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)).toInt ++
      HmacHkdf.sha256Tail acc ++ pad1 ++
      Int.toBytes 4 (BitVec.ofNat 32 (acc.length % 64)).toInt ++
      Int.toBytes 4 (32#32 : BitVec 32).toInt ++ pad2
    have h4 : (Eq (bs'.At p1) ⋆ emp) (bs.At p1) := by rw [hEq1]; fperm h2
    have hAtEq : bs'.At p1 = bs.At p1 := by simpa [sep_emp] using h4
    have hbsEq : bs = bs' := (bytes_At_eq_imp_eq (hL1.trans hbsL.symm) (by omega) hAtEq).symm
    have h2p : (array (t := i32) p2 (HmacHkdf.sha256Chain acc).toWords ⋆
        cell (t := i32) (p2 + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
        cell (t := i32) (p2 + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
        Eq ((HmacHkdf.sha256Tail acc).At (p2 + 40#64)) ⋆
        Eq (pad1.At (p2 + 40#64 + BitVec.ofNat 64 (acc.length % 64))) ⋆
        cell (t := i32) (p2 + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
        cell (t := i32) (p2 + 108#64) 32#32 ⋆
        Eq (pad2.At (p2 + 112#64))) (bs.At p2) := by
      rw [hbsEq, ← hEq2]
    have h2E : (array (t := i32) p2 (HmacHkdf.sha256Chain acc).toWords ⋆
        cell (t := i32) (p2 + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
        cell (t := i32) (p2 + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
        Eq ((HmacHkdf.sha256Tail acc).At (p2 + 40#64)) ⋆
        Eq (pad1.At (p2 + 40#64 + BitVec.ofNat 64 (acc.length % 64))) ⋆
        cell (t := i32) (p2 + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
        cell (t := i32) (p2 + 108#64) 32#32 ⋆
        Eq (pad2.At (p2 + 112#64)) ⋆ emp) (bs.At p2) := by
      have h2e : ((array (t := i32) p2 (HmacHkdf.sha256Chain acc).toWords ⋆
        cell (t := i32) (p2 + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
        cell (t := i32) (p2 + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
        Eq ((HmacHkdf.sha256Tail acc).At (p2 + 40#64)) ⋆
        Eq (pad1.At (p2 + 40#64 + BitVec.ofNat 64 (acc.length % 64))) ⋆
        cell (t := i32) (p2 + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
        cell (t := i32) (p2 + 108#64) 32#32 ⋆
        Eq (pad2.At (p2 + 112#64))) ⋆ emp) (bs.At p2) := by simpa [sep_emp] using h2p
      fperm h2e
    have h2r1 := eq_At_to_region_sep hp1 (by fperm h2E :
      (Eq (pad1.At (p2 + 40#64 + BitVec.ofNat 64 (acc.length % 64))) ⋆ _) (bs.At p2))
    have h2r2 := eq_At_to_region_sep hp2 (by fperm h2r1 :
      (Eq (pad2.At (p2 + 112#64)) ⋆ _) (bs.At p2))
    have hfin : ((array (t := i32) p2 (HmacHkdf.sha256Chain acc).toWords ⋆
        cell (t := i32) (p2 + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
        cell (t := i32) (p2 + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
        Eq ((HmacHkdf.sha256Tail acc).At (p2 + 40#64)) ⋆
        region (p2 + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆
        cell (t := i32) (p2 + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
        cell (t := i32) (p2 + 108#64) 32#32 ⋆
        region (p2 + 112#64) 96) ⋆ emp) (bs.At p2) := by fperm h2r2
    simpa [sep_emp] using hfin
  | sha384 =>
    dsimp only [HashCtxMem, Sha384CtxMem] at hmE ⊢
    obtain ⟨pad, hp, h1⟩ := region_to_eq_At (by fperm hmE :
      (region (p1 + 80#64 + BitVec.ofNat 64 (acc.length % 128)) (128 - acc.length % 128) ⋆ _)
        (bs.At p1))
    obtain ⟨hL1, hEq1⟩ := sha384_hashCtx_split acc p1 pad hp
    obtain ⟨_, hEq2⟩ := sha384_hashCtx_split acc p2 pad hp
    let bs' := ((Spec.Ssl.SslTranscript.sha384Chain acc).toList.flatMap
        fun w => Int.toBytes 8 w.toInt) ++
      ([packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64),
        BitVec.ofNat 64 acc.length].flatMap fun w => Int.toBytes 8 w.toInt) ++
      Spec.Ssl.SslTranscript.sha384Tail acc ++ pad
    have h4 : (Eq (bs'.At p1) ⋆ emp) (bs.At p1) := by rw [hEq1]; fperm h1
    have hAtEq : bs'.At p1 = bs.At p1 := by simpa [sep_emp] using h4
    have hbsEq : bs = bs' := (bytes_At_eq_imp_eq (hL1.trans hbsL.symm) (by omega) hAtEq).symm
    have h2p : (array64 p2 (Spec.Ssl.SslTranscript.sha384Chain acc).toList ⋆
        array64 (p2 + 64#64) [packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64),
          BitVec.ofNat 64 acc.length] ⋆
        Eq ((Spec.Ssl.SslTranscript.sha384Tail acc).At (p2 + 80#64)) ⋆
        Eq (pad.At (p2 + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) (bs.At p2) := by
      rw [hbsEq, ← hEq2]
    have h2E : (array64 p2 (Spec.Ssl.SslTranscript.sha384Chain acc).toList ⋆
        array64 (p2 + 64#64) [packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64),
          BitVec.ofNat 64 acc.length] ⋆
        Eq ((Spec.Ssl.SslTranscript.sha384Tail acc).At (p2 + 80#64)) ⋆
        Eq (pad.At (p2 + 80#64 + BitVec.ofNat 64 (acc.length % 128))) ⋆ emp) (bs.At p2) := by
      have h2e : ((array64 p2 (Spec.Ssl.SslTranscript.sha384Chain acc).toList ⋆
        array64 (p2 + 64#64) [packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64),
          BitVec.ofNat 64 acc.length] ⋆
        Eq ((Spec.Ssl.SslTranscript.sha384Tail acc).At (p2 + 80#64)) ⋆
        Eq (pad.At (p2 + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) ⋆ emp) (bs.At p2) := by
        simpa [sep_emp] using h2p
      fperm h2e
    have h2r := eq_At_to_region_sep hp (by fperm h2E :
      (Eq (pad.At (p2 + 80#64 + BitVec.ofNat 64 (acc.length % 128))) ⋆ _) (bs.At p2))
    have hfin : ((array64 p2 (Spec.Ssl.SslTranscript.sha384Chain acc).toList ⋆
        array64 (p2 + 64#64) [packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64),
          BitVec.ofNat 64 acc.length] ⋆
        Eq ((Spec.Ssl.SslTranscript.sha384Tail acc).At (p2 + 80#64)) ⋆
        region (p2 + 80#64 + BitVec.ofNat 64 (acc.length % 128)) (128 - acc.length % 128)) ⋆
        emp) (bs.At p2) := by fperm h2r
    simpa [sep_emp] using hfin

/-- Extract `SSL_TRANSCRIPT` value witnessing `Eq (tr.At trPtr)` from `TranscriptHdrMem` plus a
`208`-byte `hash.raw` predicate `H`. -/
public theorem transcript_materialize {trPtr mdPtr bufLen bufCap bufPtr : BitVec 64}
    {actType err : BitVec 32} {H : Mem 64 → Prop} {m : Mem 64}
    (hH : ∀ mx, H mx → ∃ bs : List UInt8, bs.length = 208 ∧ mx = bs.At (trPtr + 40#64))
    (hm : (TranscriptHdrMem trPtr mdPtr actType err bufLen bufCap bufPtr ⋆ H) m) :
    ∃ tr : SSL_TRANSCRIPT,
      tr.md = mdPtr ∧ tr.active_hash_type = actType ∧ tr.error = err ∧
      tr.buffer_len = bufLen ∧ tr.buffer_cap = bufCap ∧ tr.buffer = bufPtr ∧
      m = tr.At trPtr := by
  rcases sep_iff.mp hm with ⟨mHdr, mHash, hu, hd, hHdr, hHash⟩
  obtain ⟨bs, hbsL, rfl⟩ := hH mHash hHash
  let bv : BitVec 1664 := BitVec.ofInt 1664 (Int.ofBytes bs)
  let tr : SSL_TRANSCRIPT :=
    { md := mdPtr, active_hash_type := actType, error := err,
      buffer_len := bufLen, buffer_cap := bufCap, buffer := bufPtr,
      hash := { _bytes := bv } }
  have hDrop : tr.toBytes.drop 40 = bs := by
    have htk : (tr.toBytes.drop 40).take 208 = tr.toBytes.drop 40 :=
      List.take_of_length_le (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])
    rw [← htk, SSL_TRANSCRIPT.slice_hash]
    change Int.toBytes 208 bv.toInt = bs
    exact FC.toBytes_ofInt_ofBytes 1664 208 rfl hbsL
  have hEq : Eq (tr.At trPtr) m := by
    rw [transcript_At_eq_hdr, hDrop]
    exact sep_iff.mpr ⟨mHdr, bs.At (trPtr + 40#64), hu, hd, hHdr, rfl⟩
  exact ⟨tr, rfl, rfl, rfl, rfl, rfl, rfl, hEq.symm⟩

/-- Uniform `EVP_MD` vtable lookup & indirect-call dispatch for either SHA-256 or SHA-384. -/
public theorem evpMdDispatch_lookup {ro : RoState} {Ψ : CodeSpecEnv}
    (hMd : EvpMdDispatch ro Ψ) (h : Tls13Hash) {mdPtr : BitVec 64}
    (hAddr : ro.addr (evpMdSym h) = some mdPtr) :
    ∃ (mdV : EVP_MD) (R_ro : Mem 64 → Prop),
      mdPtr ≠ 0#64 ∧ mdV.md_size = BitVec.ofNat 32 h.digestLen ∧
      (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem ∧
      (∀ (rawCtx : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []),
        (region rawCtx 208 ⋆ R) m →
        (∀ m', (HashCtxMem h [] rawCtx ⋆ R) m' → Q () m') →
        Ψ mdV.init [i64] [] (rawCtx, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ (rawCtx dataPtr len : BitVec 64) (acc dataBs : List UInt8) (R : Mem 64 → Prop)
          (m : Mem 64) (Q : Post []),
        dataBs.length = len.toNat →
        acc.length + dataBs.length < maxHashMsgBytes h →
        (HashCtxMem h acc rawCtx ⋆ R) m →
        TrFrameBytesReadable ro m R dataPtr dataBs →
        (∀ m', (HashCtxMem h (acc ++ dataBs) rawCtx ⋆ R) m' → Q () m') →
        Ψ mdV.update [i64, i64, i64] [] (rawCtx, dataPtr, len, ()) m Q
          (fun _ _ _ _ => False)) ∧
      (∀ (outPtr rawCtx : BitVec 64) (acc : List UInt8) (R : Mem 64 → Prop)
          (m : Mem 64) (Q : Post []),
        acc.length < maxHashMsgBytes h →
        (region outPtr h.digestLen ⋆ HashCtxMem h acc rawCtx ⋆ R) m →
        (∀ m', (Eq ((h.hash acc).At outPtr) ⋆ region rawCtx 208 ⋆ R) m' → Q () m') →
        Ψ mdV.final_md [i64, i64] [] (outPtr, rawCtx, ()) m Q (fun _ _ _ _ => False)) := by
  cases h with
  | sha256 =>
    obtain ⟨⟨p, mdV, R_ro, hp, hpNe, hsz, hro, hInit, hUpd, hFin⟩, _⟩ := hMd
    have rfl_p : mdPtr = p := Option.some.inj (hAddr.symm.trans hp)
    subst rfl_p
    refine ⟨mdV, R_ro, hpNe, hsz, hro, ?_, ?_, ?_⟩
    · intro rawCtx R m Q hm hQ
      apply hInit
      have hsp : (region rawCtx 112 ⋆ (region (rawCtx + 112#64) 96 ⋆ R)) m := by
        rw [show (208 : Nat) = 112 + 96 from rfl, region_split (by decide)] at hm; fperm hm
      exact ⟨region (rawCtx + 112#64) 96 ⋆ R, hsp, fun m' hm' =>
        hQ m' (by dsimp only [HashCtxMem]; fperm [BsslSha256CtxMem, Sha256CtxMem] hm')⟩
    · intro rawCtx dataPtr len acc dataBs R m Q hdl hmax hm hRd hQ
      apply hUpd; dsimp only [bsslMdSha256UpdateSpec]
      by_cases hl0 : len = 0#64
      · rw [ite_eq_left hl0]
        have hdNil : dataBs = [] := List.eq_nil_of_length_eq_zero (by rw [hdl, hl0]; rfl)
        rw [hdNil, List.append_nil] at hQ; exact hQ m hm
      · rw [ite_eq_right hl0]
        dsimp only [HashCtxMem] at hm
        have hbits : (acc.length + dataBs.length) * 8 < 2 ^ 64 := by
          dsimp only [maxHashMsgBytes, HmacHkdf.maxMsgBytes] at hmax; omega
        refine ⟨acc, dataBs, region (rawCtx + 112#64) 96 ⋆ R, hdl, hbits,
          by fperm [Sha256CtxMem, BsslSha256CtxMem] hm, trFrameBytesReadable_lift hRd,
          fun m' hm' => hQ m' (by
            dsimp only [HashCtxMem]; fperm [BsslSha256CtxMem, Sha256CtxMem] hm')⟩
    · intro outPtr rawCtx acc R m Q hmax hm hQ
      apply hFin; dsimp only [HashCtxMem] at hm
      have hbits : acc.length * 8 < 2 ^ 64 := by
        dsimp only [maxHashMsgBytes, HmacHkdf.maxMsgBytes] at hmax; omega
      refine ⟨acc, region (rawCtx + 112#64) 96 ⋆ R, hbits,
        by fperm [Sha256CtxMem, BsslSha256CtxMem] hm, fun m' hm' => hQ m' ?_⟩
      have h1 := eq_At_to_region_sep (bs := List.replicate 112 0) (n := 112)
        (List.length_replicate ..) (by fperm hm' : (Eq ((List.replicate 112 0).At rawCtx) ⋆ _) m')
      rw [show (208 : Nat) = 112 + 96 from rfl, region_split (by decide)]; fperm h1
  | sha384 =>
    obtain ⟨_, ⟨p, mdV, R_ro, hp, hpNe, hsz, hro, hInit, hUpd, hFin⟩⟩ := hMd
    have rfl_p : mdPtr = p := Option.some.inj (hAddr.symm.trans hp)
    subst rfl_p
    refine ⟨mdV, R_ro, hpNe, hsz, hro, ?_, ?_, ?_⟩
    · intro rawCtx R m Q hm hQ
      exact hInit _ _ _ _ ⟨R, hm, hQ⟩
    · intro rawCtx dataPtr len acc dataBs R m Q hdl hmax hm hRd hQ
      apply hUpd; dsimp only [bsslMdSha384UpdateSpec]
      by_cases hl0 : len = 0#64
      · rw [ite_eq_left hl0]
        have hdNil : dataBs = [] := List.eq_nil_of_length_eq_zero (by rw [hdl, hl0]; rfl)
        rw [hdNil, List.append_nil] at hQ; exact hQ m hm
      · rw [ite_eq_right hl0]
        have hlt96 : acc.length + dataBs.length < 2 ^ 96 := by
          dsimp only [maxHashMsgBytes] at hmax; omega
        exact ⟨acc, dataBs, R, hdl, hlt96, hm, hRd, hQ⟩
    · intro outPtr rawCtx acc R m Q hmax hm hQ
      apply hFin
      have hlt96 : acc.length < 2 ^ 96 := by dsimp only [maxHashMsgBytes] at hmax; omega
      refine ⟨acc, R, hlt96, hm, fun m' hm' => hQ m' ?_⟩
      have h1 := eq_At_to_region_sep (bs := List.replicate 208 0) (n := 208)
        (List.length_replicate ..) (by fperm hm' : (Eq ((List.replicate 208 0).At rawCtx) ⋆ _) m')
      fperm h1

public theorem evpMd_load_init {ro : RoState} {mdPtr : BitVec 64} {mdV : EVP_MD}
    {R_ro : Mem 64 → Prop} {m : Mem 64} (hdisj : m.inter ro.mem = ∅)
    (hro : (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (mdPtr + 16#64) = some mdV.init := by
  have h := loadVal_bits_ro_off ro mdPtr mdV.toBytes 56 16 64 mdV.init R_ro m hdisj
    (EVP_MD.toBytes_length mdV) (by decide) (by decide) (EVP_MD.slice_init mdV) hro
  simpa using h

public theorem evpMd_load_update {ro : RoState} {mdPtr : BitVec 64} {mdV : EVP_MD}
    {R_ro : Mem 64 → Prop} {m : Mem 64} (hdisj : m.inter ro.mem = ∅)
    (hro : (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (mdPtr + 24#64) = some mdV.update := by
  have h := loadVal_bits_ro_off ro mdPtr mdV.toBytes 56 24 64 mdV.update R_ro m hdisj
    (EVP_MD.toBytes_length mdV) (by decide) (by decide) (EVP_MD.slice_update mdV) hro
  simpa using h

public theorem evpMd_load_final_md {ro : RoState} {mdPtr : BitVec 64} {mdV : EVP_MD}
    {R_ro : Mem 64 → Prop} {m : Mem 64} (hdisj : m.inter ro.mem = ∅)
    (hro : (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (mdPtr + 32#64) = some mdV.final_md := by
  have h := loadVal_bits_ro_off ro mdPtr mdV.toBytes 56 32 64 mdV.final_md R_ro m hdisj
    (EVP_MD.toBytes_length mdV) (by decide) (by decide) (EVP_MD.slice_final_md mdV) hro
  simpa using h

public theorem evpMd_load_md_size {ro : RoState} {mdPtr : BitVec 64} {mdV : EVP_MD}
    {R_ro : Mem 64 → Prop} {m : Mem 64} (hdisj : m.inter ro.mem = ∅)
    (hro : (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i32 (mdPtr + 4#64) = some mdV.md_size := by
  have h := loadVal_bits_ro_off ro mdPtr mdV.toBytes 56 4 32 mdV.md_size R_ro m hdisj
    (EVP_MD.toBytes_length mdV) (by decide) (by decide) (EVP_MD.slice_md_size mdV) hro
  simpa using h

#assert_std3 wpRoInd_call_m
#assert_std3 wpRoInd_callInd_m
#assert_std3 region_to_eq_At
#assert_std3 eq_At_to_region_sep
#assert_std3 sep_bytes_merge
#assert_std3 sep_bytes_split
#assert_std3 sep_eq_m_elim
#assert_std3 sep_region_reclaim_l
#assert_std3 bind_stack_ptr
#assert_std3 bind_mem
#assert_std3 mem_inter_empty_iff
#assert_std3 sep_carry_ro_disj
#assert_std3 region_inter_ro_of_sep
#assert_std3 sep_inter_ro_union
#assert_std3 sep_restore_ro_disj
#assert_std3 cell32_to_region_sep
#assert_std3 cell64_to_region_sep
#assert_std3 cell64_inter_ro_of_sep
#assert_std3 cell32_inter_ro_of_sep
#assert_std3 trHdr_inter_ro_of_sep
#assert_std3 trFrameBytesReadable_lift
#assert_std3 int_toBytes_zero
#assert_std3 transcript_At_eq_hdr
#assert_std3 cipherFromId?_iff
#assert_std3 cipherFromId?_cases
#assert_std3 zext16_32_eq
#assert_std3 hashCtxMem_to_bytes
#assert_std3 hashCtxMem_to_region
#assert_std3 hashCtxMem_relocate
#assert_std3 transcript_materialize
#assert_std3 evpMdDispatch_lookup
#assert_std3 evpMd_load_init
#assert_std3 evpMd_load_update
#assert_std3 evpMd_load_final_md
#assert_std3 evpMd_load_md_size

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript

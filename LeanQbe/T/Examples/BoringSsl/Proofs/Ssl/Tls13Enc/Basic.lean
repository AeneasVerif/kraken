/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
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
# Shared Proof Infrastructure for `Proofs.Ssl.Tls13Enc` (`Proofs.Ssl.Tls13Enc.Basic`)

FrameCalc V2.9 helpers (direct `public` declarations, `set_option framecalc.check true`, `<= std3`)
shared across the 16 per-function WP proofs in `Proofs/Ssl/Tls13Enc/`:
1. Pure `C0Arr` / `cipherIdToCipher?` / `HsPtrValid` / `recBuffersAlias` / `BufferedTranscript`
   lemmas.
2. `BytesReadable` / `FrameBytesReadable` / `.rodata` disjointness and null-reservation stack
   non-nullness helpers (`stackalloc_ne_null_of_nullRo`, no artificial null-region preconditions).
3. `Tls13EncRo` `.rodata` bundle, `CodeHas`, and `ro`-aware CryptoBase HMAC/HKDF callee contracts.
4. `SSL_HANDSHAKE` slice/prefix framing, stack-frame focus/pop, `CRYPTO_IVEC` stack store, and
   shared transcript-derivation helpers.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure `C0Arr`, Cipher, Address, & Transcript Lemmas -/

private theorem c0Scalar_to_from_8 (bs : List UInt8) (h : bs.length = 1) :
    c0ScalarToBytes 1 8 (c0ScalarFromBytes 8 bs) = bs := by
  simpa [c0ScalarToBytes, c0ScalarFromBytes] using toBytes_ofInt_ofBytes_eq 1 bs h

public theorem c0ArrToByteList_ofBytes {n : Nat} (bs : List UInt8) (h : bs.length = n) :
    c0ArrToByteList (c0ArrFromBytes (c0ScalarFromBytes 8) 1 n bs) = bs := by
  simpa [c0ArrToByteList] using
    c0ArrToBytes_fromBytes 1 n (c0ScalarToBytes 1 8) (c0ScalarFromBytes 8)
      (fun v => Int.toBytes_length 1 v.toInt) c0Scalar_to_from_8 bs (by omega)

public theorem c0ArrToByteList_setPrefix {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8)
    (h : bs.length ≤ n) :
    c0ArrToByteList (c0ArrSetPrefix xs bs) = bs ++ (c0ArrToByteList xs).drop bs.length := by
  apply c0ArrToByteList_ofBytes
  rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega

public theorem c0ArrToByteList_setPrefix_take {n : Nat} (xs : C0Arr (BitVec 8) n)
    (bs : List UInt8) (h : bs.length ≤ n) :
    (c0ArrToByteList (c0ArrSetPrefix xs bs)).take bs.length = bs := by
  rw [c0ArrToByteList_setPrefix xs bs h, List.take_left' rfl]

public theorem c0ArrSetPrefix_idempotent {n : Nat} (xs : C0Arr (BitVec 8) n)
    (bs : List UInt8) (h : bs.length ≤ n) :
    c0ArrSetPrefix (c0ArrSetPrefix xs bs) bs = c0ArrSetPrefix xs bs := by
  dsimp only [c0ArrSetPrefix]
  rw [c0ArrToByteList_ofBytes (bs ++ (c0ArrToByteList xs).drop bs.length)
    (by rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega),
    List.drop_left' rfl]

public theorem c0ArrSetPrefix_self_of_take {n : Nat} (xs : C0Arr (BitVec 8) n)
    (bs : List UInt8) (htake : (c0ArrToByteList xs).take bs.length = bs) :
    c0ArrToByteList (c0ArrSetPrefix xs bs) = c0ArrToByteList xs := by
  have hle : bs.length ≤ n := by
    have := congrArg List.length htake
    rw [List.length_take, c0ArrToByteList_length] at this; omega
  rw [c0ArrToByteList_setPrefix xs bs hle]
  have h1 := List.take_append_drop bs.length (c0ArrToByteList xs)
  rwa [htake] at h1

private theorem int_toBytes_zero_n : ∀ n : Nat, Int.toBytes n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [Int.toBytes, List.replicate_succ, int_toBytes_zero_n n]

public theorem hashCtxZero_toBytes :
    ({ _bytes := 0#1664 } : bssl_hash_ctx_u).toBytes = List.replicate 208 0 := by
  change Int.toBytes 208 (0#1664 : BitVec 1664).toInt = List.replicate 208 0
  simpa using int_toBytes_zero_n 208

public theorem cipherIdToCipher?_eq_some_iff (cid : BitVec 16) :
    (∃ c, cipherIdToCipher? cid = some c) ↔
      cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
  unfold cipherIdToCipher? cipherFromId?
  constructor
  · rintro ⟨c, hc⟩
    by_cases h1 : UInt16.ofBitVec cid == tlsCipherAes128GcmSha256
    · left; have := congrArg UInt16.toBitVec (beq_iff_eq.mp h1)
      simpa [tlsCipherAes128GcmSha256] using this
    · by_cases h2 : UInt16.ofBitVec cid == tlsCipherAes256GcmSha384
      · right; left; have := congrArg UInt16.toBitVec (beq_iff_eq.mp h2)
        simpa [tlsCipherAes256GcmSha384] using this
      · by_cases h3 : UInt16.ofBitVec cid == tlsCipherChaCha20Poly1305Sha256
        · right; right; have := congrArg UInt16.toBitVec (beq_iff_eq.mp h3)
          simpa [tlsCipherChaCha20Poly1305Sha256] using this
        · simp [h1, h2, h3] at hc
  · rintro (rfl | rfl | rfl)
    · exact ⟨.aes128GcmSha256, rfl⟩
    · exact ⟨.aes256GcmSha384, rfl⟩
    · exact ⟨.chacha20Poly1305Sha256, rfl⟩

public theorem cipherIdToCipher?_cases {cid : BitVec 16} {c : Tls13Cipher}
    (h : cipherIdToCipher? cid = some c) :
    (cid = 0x1301#16 ∧ c = .aes128GcmSha256) ∨
    (cid = 0x1302#16 ∧ c = .aes256GcmSha384) ∨
    (cid = 0x1303#16 ∧ c = .chacha20Poly1305Sha256) := by
  rcases (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, h⟩ with rfl | rfl | rfl
  · left; exact ⟨rfl, Option.some.inj (Eq.trans h.symm (by decide))⟩
  · right; left; exact ⟨rfl, Option.some.inj (Eq.trans h.symm (by decide))⟩
  · right; right; exact ⟨rfl, Option.some.inj (Eq.trans h.symm (by decide))⟩

public theorem hsPtrValid_add_ne_null {hsPtr : BitVec 64} (hv : HsPtrValid hsPtr)
    {off : Nat} (hoff : off < 2752) : hsPtr + BitVec.ofNat 64 off ≠ 0#64 := by
  rcases hv with ⟨hnz, hlt⟩
  have hpos : 0 < hsPtr.toNat := Nat.pos_of_ne_zero fun h => hnz (BitVec.eq_of_toNat_eq h)
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h
  simp at h; omega

public theorem bufferedTranscript_getHash_some {bt : BufferedTranscript} {th : List UInt8}
    (hget : bt.getHash = some th) :
    ∃ h : Tls13Hash, bt.md? = some h ∧ bt.err = false ∧ th = h.hash bt.hashedMsgs ∧
      th.length = h.digestLen := by
  unfold BufferedTranscript.getHash at hget
  cases herr : bt.err with
  | true => simp [herr] at hget
  | false =>
    simp only [herr, Bool.false_eq_true, ↓reduceIte] at hget
    cases hmd : bt.md? with
    | none => simp [hmd] at hget
    | some h =>
      simp only [hmd, Option.map_some, Option.some.injEq] at hget
      exact ⟨h, rfl, rfl, hget.symm, hget ▸ h.hash_length bt.hashedMsgs⟩

/-! ## 2. Memory Disjointness, `BytesReadable`, `FrameBytesReadable`, & `recBuffersAlias` -/

public theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, not_and]

public theorem list_nil_At (p : BitVec 64) : (([] : List UInt8).At p) = (∅ : Mem 64) := by
  apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k; simp [mem_At_iff]

public theorem eq_nil_At_eq_emp (p : BitVec 64) : Eq (([] : List UInt8).At p) = emp :=
  FC.bytes_nil p

public theorem region_zero_eq_emp (p : BitVec 64) : region p 0 = emp := by
  funext m; apply propext; constructor
  · rintro ⟨bs, hl, rfl⟩; rw [List.eq_nil_of_length_eq_zero hl, ← eq_nil_At_eq_emp p]
  · intro hm; rw [← eq_nil_At_eq_emp p] at hm; exact ⟨[], rfl, hm.symm⟩

public theorem bytes_inter_ro_same_len {p : BitVec 64} {bs1 bs2 : List UInt8} {roMem : Mem 64}
    (h1 : (bs1.At p).inter roMem = ∅) (hl : bs1.length = bs2.length) :
    (bs2.At p).inter roMem = ∅ := by
  refine mem_inter_empty_iff.mpr fun k hk => mem_inter_empty_iff.mp h1 k ?_
  rw [mem_At_iff] at hk ⊢; rcases hk with ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

public theorem stackalloc_ne_null_of_nullRo {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hpos : 0 < bs.length)
    (hro : (bs.At p).inter ro.mem = ∅) : p ≠ 0#64 := by
  intro hp; subst hp
  have hmem : (0#64 : BitVec 64) ∈ bs.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, hpos, by simp⟩
  exact mem_inter_empty_iff.mp hro 0#64 hmem hNullRo

public theorem region_ne_null_of_nullRo {ro : RoState} {p : BitVec 64} {n : Nat}
    {m : Mem 64} (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hpos : 0 < n)
    (hdisj : m.inter ro.mem = ∅) (hm : (region p n ⋆ fun _ => True) m) : p ≠ 0#64 := by
  obtain ⟨m1, _, hu, _, ⟨bs, hl, rfl⟩, _⟩ := sep_iff.mp hm
  intro hp; subst hp
  have hmem : (0#64 : BitVec 64) ∈ m := hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl (by
    rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩))
  exact mem_inter_empty_iff.mp hdisj 0#64 hmem hNullRo

public theorem region_inter_ro_of_mem_disj {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {m roMem : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (region p n ⋆ R) m) :
    ∀ ma, region p n ma → ma.inter roMem = ∅ := by
  obtain ⟨m1, _, hu, _, ⟨bs0, hl0, rfl⟩, _⟩ := sep_iff.mp hm
  have h1 : (bs0.At p).inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hk))
  rintro ma ⟨bs1, hl1, rfl⟩
  exact bytes_inter_ro_same_len h1 (by omega)

public theorem inter_ro_empty_of_sep {A : Mem 64 → Prop} {m1 m2 roMem : Mem 64}
    (hd1 : m1.inter roMem = ∅) (hm : (Eq m1 ⋆ A) m2)
    (hA : ∀ ma, A ma → ma.inter roMem = ∅) : m2.inter roMem = ∅ := by
  obtain ⟨_, ma, hu, _, rfl, hma⟩ := sep_iff.mp hm
  exact mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hka
    · exact mem_inter_empty_iff.mp hd1 k hk1
    · exact mem_inter_empty_iff.mp (hA ma hma) k hka

public theorem bytesReadable_nil (ro : RoState) (p : BitVec 64) (m : Mem 64) :
    BytesReadable ro m p [] :=
  Or.inl ⟨Eq m, by rw [eq_nil_At_eq_emp, emp_sep]⟩

public theorem bytesReadable_of_mem {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs.At p) ⋆ R) m) :
    BytesReadable ro m p bs := Or.inl ⟨R, hm⟩

public theorem bytesReadable_of_ro {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {R_ro : Mem 64 → Prop} {m : Mem 64} (hdisj : m.inter ro.mem = ∅)
    (hro : (Eq (bs.At p) ⋆ R_ro) ro.mem) :
    BytesReadable ro m p bs := Or.inr ⟨hdisj, R_ro, hro⟩

public theorem bytesReadable_take {ro : RoState} {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (k : Nat) (hfit : bs.length ≤ 2 ^ 64) (hr : BytesReadable ro m p bs) :
    BytesReadable ro m p (bs.take k) := by
  have hsp : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hlen : (bs.take k).length + (bs.drop k).length ≤ 2 ^ 64 := by
    have := congrArg List.length hsp; rw [List.length_append] at this; omega
  rcases hr with ⟨R, hm⟩ | ⟨hd, R_ro, hro⟩
  · rw [hsp, Mem.At_append_sep _ _ p hlen] at hm
    exact Or.inl ⟨Eq ((bs.drop k).At (p + BitVec.ofNat 64 (bs.take k).length)) ⋆ R, by fperm hm⟩
  · rw [hsp, Mem.At_append_sep _ _ p hlen] at hro
    exact Or.inr ⟨hd, Eq ((bs.drop k).At (p + BitVec.ofNat 64 (bs.take k).length)) ⋆ R_ro,
      by fperm hro⟩

public theorem bytesReadable_sep_extend {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {A : Mem 64 → Prop} {m m_all : Mem 64}
    (hr : BytesReadable ro m p bs) (hm : (Eq m ⋆ A) m_all)
    (hA_ro : ∀ ma, A ma → ma.inter ro.mem = ∅) :
    BytesReadable ro m_all p bs := by
  rcases hr with ⟨R, hbm⟩ | ⟨hdisj, R_ro, hro⟩
  · have h1 := sep_mono (fun _ heq => heq ▸ hbm) hm
    exact Or.inl ⟨R ⋆ A, by fperm h1⟩
  · exact Or.inr ⟨inter_ro_empty_of_sep hdisj hm hA_ro, R_ro, hro⟩

public theorem bytesReadable_of_frame {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {P R : Mem 64 → Prop} {m : Mem 64} (hm : (P ⋆ R) m)
    (hf : FrameBytesReadable ro m R p bs) : BytesReadable ro m p bs := by
  rcases hf with hram | hro
  · obtain ⟨m1, m2, hu, hd, hp, hr⟩ := sep_iff.mp hm
    obtain ⟨R', hR'⟩ := hram m2 hr
    exact Or.inl ⟨R' ⋆ P, by
      have h1 : (P ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hd, hp, hR'⟩
      fperm h1⟩
  · exact Or.inr hro

public theorem bytesReadable_submap_same {ro : RoState} {p : BitVec 64} {bs1 bs2 : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs1.length = bs2.length)
    (hmax : bs1.length < 2 ^ 64)
    (hm : (Eq (bs1.At p) ⋆ R) m) (hr : BytesReadable ro m p bs2) : bs1 = bs2 := by
  rcases hr with ⟨R2, hm2⟩ | ⟨hdisj, _, hro⟩
  · refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    have h1 := load_byte_off_ro ro p bs1 bs1.length i R m rfl hi1 hmax hm
    have h2 := load_byte_off_ro ro p bs2 bs2.length i R2 m rfl hi2 (hlen ▸ hmax) hm2
    have hbv : bs1[i].toBitVec = bs2[i].toBitVec := Option.some.inj (h1.symm.trans h2)
    exact UInt8.ofBitVec_toBitVec (a := bs1[i]) ▸ UInt8.ofBitVec_toBitVec (a := bs2[i]) ▸
      congrArg UInt8.ofBitVec hbv
  · cases bs1 with
    | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
    | cons b tl =>
      exfalso
      obtain ⟨_, _, hu1, _, rfl, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, hur, _, rfl, _⟩ := sep_iff.mp hro
      have hpos2 : 0 < bs2.length := by rw [← hlen]; simp
      have h1 : p ∈ m := hu1 ▸ ExtHashMap.mem_union_iff.mpr (Or.inl (by
        rw [mem_At_iff]; exact ⟨0, by simp, by simp⟩))
      have h2 : p ∈ ro.mem := hur ▸ ExtHashMap.mem_union_iff.mpr (Or.inl (by
        rw [mem_At_iff]; exact ⟨0, hpos2, by simp⟩))
      exact mem_inter_empty_iff.mp hdisj p h1 h2

public theorem sep_disj_submap_of_bytes {p1 p2 : BitVec 64} {bs1 bs2 : List UInt8}
    {m1 m : Mem 64} {R2 : Mem 64 → Prop}
    (hm1 : (Eq (bs1.At p1) ⋆ Eq m1) m) (hm2 : (Eq (bs2.At p2) ⋆ R2) m)
    (hdisj : (bs1.At p1).inter (bs2.At p2) = ∅) :
    ∃ R', (Eq (bs2.At p2) ⋆ R') m1 := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm1
  obtain ⟨_, mr2, hu2, hd2, rfl, _⟩ := sep_iff.mp hm2
  have hsub : ∀ k, k ∈ bs2.At p2 → m1[k]? = (bs2.At p2)[k]? := by
    intro k hk
    have hnot1 : k ∉ bs1.At p1 := fun h1 => mem_inter_empty_iff.mp hdisj k h1 hk
    have hnotr : k ∉ mr2 := fun hr => mem_inter_empty_iff.mp hd2 k hk hr
    have hmk : m[k]? = m1[k]? := by
      rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hnot1]
      cases m1[k]? <;> rfl
    have hmk2 : m[k]? = (bs2.At p2)[k]? := by
      rw [← hu2, ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hnotr]
      cases (bs2.At p2)[k]? <;> rfl
    exact hmk.symm.trans hmk2
  let m1_rest : Mem 64 := m1.filter fun k _ => !(k ∈ bs2.At p2)
  have hrest_none : ∀ k, k ∈ bs2.At p2 → m1_rest[k]? = none := fun k hk =>
    ExtHashMap.getElem?_eq_none fun hm => by
      have := ExtHashMap.mem_filter.mp hm; simp [hk] at this
  have hrest_keep : ∀ k, k ∉ bs2.At p2 → m1_rest[k]? = m1[k]? := fun k hk => by
    by_cases hmem : k ∈ m1
    · have hmem' : k ∈ m1_rest := ExtHashMap.mem_filter.mpr ⟨hmem, by simp [hk]⟩
      rw [ExtHashMap.getElem?_eq_some_getElem hmem', ExtHashMap.getElem?_eq_some_getElem hmem]
      congr 1; exact ExtHashMap.getElem_filter (m := m1) (k := k) (h' := hmem')
    · rw [ExtHashMap.getElem?_eq_none (fun hm => hmem (ExtHashMap.mem_filter.mp hm).1),
        ExtHashMap.getElem?_eq_none hmem]
  refine ⟨Eq m1_rest, sep_iff.mpr ⟨bs2.At p2, m1_rest, ?_, ?_, rfl, rfl⟩⟩
  · apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hk : k ∈ bs2.At p2
    · rw [hrest_none k hk, Option.none_or, hsub k hk]
    · rw [ExtHashMap.getElem?_eq_none hk, hrest_keep k hk]; cases m1[k]? <;> rfl
  · refine mem_inter_empty_iff.mpr fun k hk1 hk2 => ?_
    have := ExtHashMap.mem_filter.mp hk2; simp [hk1] at this

public theorem recBuffersAlias_false_disj_hs {hsPtr secPtr : BitVec 64}
    {secBs dstBs : List UInt8} {off n : Nat}
    (hv : HsPtrValid hsPtr) (hsecLe : secBs.length ≤ 48)
    (hoffLo : 48 ≤ off) (hoffHi : off + n ≤ 2752 - 48)
    (hn : n = dstBs.length)
    (hno : recBuffersAlias secPtr (BitVec.ofNat 64 secBs.length)
      (hsPtr + BitVec.ofNat 64 off) (BitVec.ofNat 64 n) = false) :
    (dstBs.At (hsPtr + BitVec.ofNat 64 off)).inter (secBs.At secPtr) = ∅ := by
  refine mem_inter_empty_iff.mpr fun k hkd hks => ?_
  rw [mem_At_iff] at hkd hks
  rcases hkd with ⟨j, hj, rfl⟩
  rcases hks with ⟨i, hi, heq⟩
  rcases hv with ⟨hhsNz, hhsLt⟩
  have hhsPos : 0 < hsPtr.toNat := Nat.pos_of_ne_zero fun h => hhsNz (BitVec.eq_of_toNat_eq h)
  have hsecLenBv : (BitVec.ofNat 64 secBs.length).toNat = secBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnBv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbTo : (hsPtr + BitVec.ofNat 64 off).toNat = hsPtr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hbjTo : (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = hsPtr.toNat + off + j := by
    rw [BitVec.toNat_add, hbTo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hsiNoWrap : secPtr.toNat + i < 2 ^ 64 := Classical.byContradiction fun hwrap => by
    have hsiTo : (secPtr + BitVec.ofNat 64 i).toNat = secPtr.toNat + i - 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      have := secPtr.isLt; omega
    have h1 := congrArg BitVec.toNat heq; rw [hsiTo, hbjTo] at h1; omega
  have hsiTo : (secPtr + BitVec.ofNat 64 i).toNat = secPtr.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt hsiNoWrap]
  have hnatEq : secPtr.toNat + i = hsPtr.toNat + off + j := by
    have h1 := congrArg BitVec.toNat heq; rw [hsiTo, hbjTo] at h1; exact h1.symm
  unfold recBuffersAlias at hno
  have hne0a : (BitVec.ofNat 64 secBs.length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h0; have := congrArg BitVec.toNat h0
    rw [hsecLenBv, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  have hne0b : (BitVec.ofNat 64 n == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h0; have := congrArg BitVec.toNat h0
    rw [hnBv, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  simp only [hne0a, hne0b, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hno
  by_cases heqPtr : secPtr = hsPtr + BitVec.ofNat 64 off
  · simp [heqPtr] at hno
  · have hbeq : (secPtr == hsPtr + BitVec.ofNat 64 off) = false :=
      beq_eq_false_iff_ne.mpr heqPtr
    rw [hbeq] at hno; simp only [Bool.false_eq_true, ↓reduceIte] at hno
    by_cases hlt : secPtr.toNat < (hsPtr + BitVec.ofNat 64 off).toNat
    · have hult : secPtr.ult (hsPtr + BitVec.ofNat 64 off) = true := by
        rw [BitVec.ult, decide_eq_true_eq]; exact hlt
      rw [hult] at hno; simp only [↓reduceIte] at hno
      rw [BitVec.ult, decide_eq_false_iff_not] at hno
      have hsub : ((hsPtr + BitVec.ofNat 64 off) - secPtr).toNat =
          (hsPtr + BitVec.ofNat 64 off).toNat - secPtr.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
      rw [hsub, hbTo, hsecLenBv] at hno; omega
    · have hult : secPtr.ult (hsPtr + BitVec.ofNat 64 off) = false := by
        rw [BitVec.ult, decide_eq_false_iff_not]; exact hlt
      rw [hult] at hno; simp only [Bool.false_eq_true, ↓reduceIte] at hno
      rw [BitVec.ult, decide_eq_false_iff_not] at hno
      have hsub : (secPtr - (hsPtr + BitVec.ofNat 64 off)).toNat =
          secPtr.toNat - (hsPtr + BitVec.ofNat 64 off).toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
      rw [hsub, hbTo, hnBv] at hno; omega

public theorem recBuffersAlias_hs_aead_ts_false {hsPtr : BitVec 64} (hv : HsPtrValid hsPtr)
    {offA nA offB nB : Nat} (hA : offA + nA ≤ offB) (hB : offB + nB ≤ 2752) :
    recBuffersAlias (hsPtr + BitVec.ofNat 64 offB) (BitVec.ofNat 64 nB)
      (hsPtr + BitVec.ofNat 64 offA) (BitVec.ofNat 64 nA) = false := by
  rcases hv with ⟨_, hlt⟩
  unfold recBuffersAlias
  by_cases hz : (BitVec.ofNat 64 nB == 0#64 || BitVec.ofNat 64 nA == 0#64) = true
  · simp [hz]
  · rw [Bool.eq_false_iff.mpr hz]; simp only [Bool.false_eq_true, ↓reduceIte]
    have haTo : (hsPtr + BitVec.ofNat 64 offA).toNat = hsPtr.toNat + offA := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offA < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    have hbTo : (hsPtr + BitVec.ofNat 64 offB).toNat = hsPtr.toNat + offB := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offB < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    have hnATo : (BitVec.ofNat 64 nA).toNat = nA := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnAPos : 0 < nA := Classical.byContradiction fun h0 => by
      have : nA = 0 := by omega
      subst this; simp at hz
    have hne : (hsPtr + BitVec.ofNat 64 offB == hsPtr + BitVec.ofNat 64 offA) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [hbTo, haTo] at this; omega
    have hult : (hsPtr + BitVec.ofNat 64 offB).ult (hsPtr + BitVec.ofNat 64 offA) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hbTo, haTo]; omega
    rw [hne, hult]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ult, decide_eq_false_iff_not,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [haTo, hbTo]; omega)),
      hbTo, haTo, hnATo]
    omega

/-! ## 3. Separation-Logic, Stack, & `SSL_HANDSHAKE` Framing Helpers -/

public theorem sep_region_split_eq {a : BitVec 64} {n1 n2 : Nat} (h : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  region_split h

public theorem region_split_eq {a : BitVec 64} {n n1 n2 : Nat} (hsum : n1 + n2 = n)
    (hfit : n ≤ 2 ^ 64) :
    region a n = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) := by
  subst hsum; exact region_split (a := a) (n1 := n1) (n2 := n2) hfit

public theorem bytes_At_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At a) ⋆ R) m) :
    (region a n ⋆ R) m :=
  sep_mono (fun _ heq => ⟨bs, hl, heq.symm⟩) hm

public theorem cell64_to_region_8 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i64) p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ h => by
    rw [cell_i64_eq] at h; exact ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, h.symm⟩) hm

public theorem cell64_eq_region_8 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ h => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, h.symm⟩) hm

public theorem pop_stack_1 {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop} {m_out : Mem 64}
    (hm : (region p sz ⋆ P) m_out) : ∃ mf, (Eq mf ⋆ region p sz) m_out ∧ P mf := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact ⟨m2, sep_iff.mpr ⟨m2, m1, union_comm_of_disjoint m1 m2 hd ▸ hu,
    disjoint_symm hd, rfl, h1⟩, h2⟩

public theorem sep_eq_rem_intro {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ m_rem, (A ⋆ Eq m_rem) m ∧ B m_rem := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨m2, sep_iff.mpr ⟨m1, m2, hu, hd, h1, rfl⟩, h2⟩

public theorem sep_eq_rem_elim {A B : Mem 64 → Prop} {m_rem m' : Mem 64}
    (h : (A ⋆ Eq m_rem) m') (hB : B m_rem) : (A ⋆ B) m' :=
  sep_mono_r (fun _ heq => heq ▸ hB) h

public theorem sep_eq_eq_unique {a b m m' : Mem 64}
    (h1 : (Eq a ⋆ Eq b) m) (h2 : (Eq a ⋆ Eq b) m') : m = m' := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp h1
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2]

public theorem add_sext0 (p : BitVec 64) : p + BitVec.signExtend 64 (0 : Val i32) = p := by
  change p + BitVec.signExtend 64 0#32 = p; rw [bv64_signExtend_zero, BitVec.add_zero]

public theorem bv64_add_ofNat {a b : Nat} (hlt : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hlt]

public theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact hle)]
  simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]

public theorem bytes_slice_focus {p : BitVec 64} {bs : List UInt8} {len off n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = len) (hfit : off + n ≤ len)
    (hmax : len < 2 ^ 64) (hm : (Eq (bs.At p) ⋆ R) m) :
    (Eq (((bs.drop off).take n).At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.take off).At p) ⋆
        Eq ((bs.drop (off + n)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆ R)) m := by
  have hf := sep_slice_focus p bs len off n R m hlen hfit hmax hm; fperm hf

public theorem bytes_slice_repack {p : BitVec 64} {bs v : List UInt8} {len off n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = len) (hv : v.length = n)
    (hfit : off + n ≤ len) (hmax : len < 2 ^ 64)
    (hm : (Eq (v.At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.take off).At p) ⋆
        Eq ((bs.drop (off + n)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆ R)) m) :
    (Eq ((bs.take off ++ v ++ bs.drop (off + n)).At p) ⋆ R) m :=
  sep_slice_repack p bs v (bs.take off ++ v ++ bs.drop (off + n)) len off n R m hlen hv hfit
    hmax rfl (by fperm hm)

/-- Frame predicate around an `n`-byte field at offset `off` inside `SSL_HANDSHAKE` at `hsPtr`. -/
@[expose] public def hsFieldFrame (hs : SSL_HANDSHAKE) (hsPtr : BitVec 64) (off n : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((hs.toBytes.take off).At hsPtr) ⋆
  Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆ R

public theorem hs_focus_field {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n : Nat}
    {valBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = valBs)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq (valBs.At (hsPtr + BitVec.ofNat 64 off)) ⋆ hsFieldFrame hs hsPtr off n R) m := by
  have hf := bytes_slice_focus (SSL_HANDSHAKE.toBytes_length hs) hfit (by decide) hm
  rw [hslice] at hf; exact hf

public theorem hs_repack_field {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n : Nat}
    {valBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hv : valBs.length = n) (hfit : off + n ≤ 2752)
    (hset : hs.toBytes.take off ++ valBs ++ hs.toBytes.drop (off + n) = hs'.toBytes)
    (hm : (Eq (valBs.At (hsPtr + BitVec.ofNat 64 off)) ⋆ hsFieldFrame hs hsPtr off n R) m) :
    (Eq (hs'.At hsPtr) ⋆ R) m := by
  have hr := bytes_slice_repack (SSL_HANDSHAKE.toBytes_length hs) hv hfit (by decide) hm
  rwa [hset] at hr

public theorem hs_focus_prefix48 {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off k : Nat}
    {arr : C0Arr (BitVec 8) 48} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k ≤ 48) (hfit : off + 48 ≤ 2752)
    (hslice : (hs.toBytes.drop off).take 48 = c0ArrToByteList arr)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (region (hsPtr + BitVec.ofNat 64 off) k ⋆
      (Eq (((c0ArrToByteList arr).drop k).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) ⋆
        hsFieldFrame hs hsPtr off 48 R)) m := by
  have hf := hs_focus_field hfit hslice hm
  have hlen : (c0ArrToByteList arr).length = 48 := c0ArrToByteList_length arr
  have hsp : c0ArrToByteList arr =
      (c0ArrToByteList arr).take k ++ (c0ArrToByteList arr).drop k :=
    (List.take_append_drop k _).symm
  have htkL : ((c0ArrToByteList arr).take k).length = k := List.length_take_of_le (by omega)
  have htot : ((c0ArrToByteList arr).take k).length + ((c0ArrToByteList arr).drop k).length ≤
      2 ^ 64 := by rw [htkL, List.length_drop, hlen]; omega
  rw [hsp, Mem.At_append_sep _ _ _ htot, htkL] at hf
  exact bytes_At_to_region htkL (by fperm hf)

public theorem hs_repack_prefix48 {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off k : Nat}
    {arr : C0Arr (BitVec 8) 48} {v : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hv : v.length = k) (hk : k ≤ 48) (hfit : off + 48 ≤ 2752)
    (hset : hs.toBytes.take off ++ c0ArrToByteList (c0ArrSetPrefix arr v) ++
      hs.toBytes.drop (off + 48) = hs'.toBytes)
    (hm : (Eq (v.At (hsPtr + BitVec.ofNat 64 off)) ⋆
      (Eq (((c0ArrToByteList arr).drop k).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) ⋆
        hsFieldFrame hs hsPtr off 48 R)) m) :
    (Eq (hs'.At hsPtr) ⋆ R) m := by
  have hlen : (c0ArrToByteList arr).length = 48 := c0ArrToByteList_length arr
  have hfull : (Eq ((c0ArrToByteList (c0ArrSetPrefix arr v)).At (hsPtr + BitVec.ofNat 64 off)) ⋆
      hsFieldFrame hs hsPtr off 48 R) m := by
    rw [c0ArrToByteList_setPrefix arr v (by omega), hv,
      Mem.At_append_sep _ _ _ (by rw [hv, List.length_drop, hlen]; omega), hv]
    fperm hm
  exact hs_repack_field (c0ArrToByteList_length _) hfit hset hfull

public theorem hs_bytesReadable_prefix48 {ro : RoState} {hs : SSL_HANDSHAKE}
    {hsPtr : BitVec 64} {off k : Nat} {arr : C0Arr (BitVec 8) 48} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : off + 48 ≤ 2752)
    (hslice : (hs.toBytes.drop off).take 48 = c0ArrToByteList arr)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    BytesReadable ro m (hsPtr + BitVec.ofNat 64 off) ((c0ArrToByteList arr).take k) :=
  bytesReadable_take k (by rw [c0ArrToByteList_length]; decide)
    (bytesReadable_of_mem (hs_focus_field hfit hslice hm))

public theorem hs_replace_disj_ro {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    {m m' m_rem roMem : Mem 64} (hdisj : m.inter roMem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m) (hm' : (Eq (hs'.At hsPtr) ⋆ Eq m_rem) m') :
    m'.inter roMem = ∅ := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hm'
  have hhs1 : (hs.At hsPtr).inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu1 ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hk))
  have hhs2 : (hs'.At hsPtr).inter roMem = ∅ :=
    bytes_inter_ro_same_len hhs1
      (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length])
  exact mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu2] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
    · exact mem_inter_empty_iff.mp hhs2 k hk1
    · exact mem_inter_empty_iff.mp hdisj k (hu1 ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk2))

public theorem hs_set_tr_self (hs : SSL_HANDSHAKE) :
    hs.toBytes.take 48 ++ hs.transcript.toBytes ++ hs.toBytes.drop 296 = hs.toBytes := by
  simpa [SSL_HANDSHAKE.set_transcript] using SSL_HANDSHAKE.set_transcript_toBytes hs hs.transcript

/-! ## 4. WP Control-Flow, Stack, & Zero-Init Helpers -/

public theorem wpRoInd_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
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

public theorem focus_wp_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64}
    (h : ∀ m_c, m_c = m → wpRoInd ro Γ Ψ Q X e m_c) :
    wpRoInd ro Γ Ψ Q X e m := h m rfl

public theorem focus_stack1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {sz : Nat} {e : Expr Val Cont rs} {m_c : Mem 64}
    (h : ∀ (p0 : BitVec 64) (mc : Mem 64), p0 = p → mc = m_c →
      wpRoInd ro Γ Ψ (fun r mo => ∃ mf, (Eq mf ⋆ region p0 sz) mo ∧ Q r mf)
        (fun g cs xs => X g cs xs ⋆ region p0 sz) e mc) :
    wpRoInd ro Γ Ψ (fun r mo => ∃ mf, (Eq mf ⋆ region p sz) mo ∧ Q r mf)
      (fun g cs xs => X g cs xs ⋆ region p sz) e m_c := h p m_c rfl rfl

public theorem focus_stack2 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p1 p2 : BitVec 64} {sz1 sz2 : Nat} {e : Expr Val Cont rs}
    {m_c : Mem 64}
    (h : ∀ (q1 q2 : BitVec 64) (mc : Mem 64), q1 = p1 → q2 = p2 → mc = m_c →
      wpRoInd ro Γ Ψ
        (fun r mo => ∃ mf, (Eq mf ⋆ region q2 sz2) mo ∧
          (fun r mo => ∃ mf, (Eq mf ⋆ region q1 sz1) mo ∧ Q r mf) r mf)
        (fun g cs xs => (fun g cs xs => X g cs xs ⋆ region q1 sz1) g cs xs ⋆ region q2 sz2)
        e mc) :
    wpRoInd ro Γ Ψ
      (fun r mo => ∃ mf, (Eq mf ⋆ region p2 sz2) mo ∧
        (fun r mo => ∃ mf, (Eq mf ⋆ region p1 sz1) mo ∧ Q r mf) r mf)
      (fun g cs xs => (fun g cs xs => X g cs xs ⋆ region p1 sz1) g cs xs ⋆ region p2 sz2)
      e m_c := h p1 p2 m_c rfl rfl rfl

private theorem list_set_zero_prefix (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (List.replicate i (0 : UInt8) ++ bs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ bs.drop (i + 1) := by
  have hne : bs.drop i ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hcons⟩
  have htl : bs.drop (i + 1) = tl := by
    have := congrArg List.tail hcons; rwa [List.tail_drop] at this
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self, hcons,
    List.set_cons_zero, htl, List.replicate_succ', List.append_assoc, List.singleton_append]

public theorem wpRoInd_zero_init_eq {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {N : Nat} {k : Expr Val Cont rs}
    {bs : List UInt8} {m0 m_all : Mem 64}
    (hN : N < 2 ^ 64) (hbs : bs.length = N) (hm : (Eq m0 ⋆ bytes p bs) m_all)
    (hk : ∀ m', (Eq m0 ⋆ Eq ((List.replicate N 0).At p)) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun (idx : Tup Val [i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
              args := (Arg.var idx.fst, Arg.imm (BitVec.ofNat 64 N), PUnit.unit) } fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.var idx.fst, PUnit.unit) } fun addr =>
            Expr.store (t := i8) (Arg.imm (0#8 : Val i8)) (Arg.var addr.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var idx.fst, Arg.imm 1#64, PUnit.unit) } fun next =>
              Expr.jump Js.fst (Arg.var next.fst, PUnit.unit))) k) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0#64, PUnit.unit))) m_all := by
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun rem (i, ()) m' =>
    i.toNat ≤ N ∧ rem = N - i.toNat ∧
    (Eq ((List.replicate i.toNat 0 ++ bs.drop i.toNat).At p) ⋆ Eq m0) m'
  refine wpRoInd_loop1
    (body := fun J (idx : Tup Val [i64]) =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
          args := (Arg.var idx.fst, Arg.imm (BitVec.ofNat 64 N), PUnit.unit) } fun c =>
      Expr.jnz (Arg.var c.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p, Arg.var idx.fst, PUnit.unit) } fun addr =>
        Expr.store (t := i8) (Arg.imm (0#8 : Val i8)) (Arg.var addr.fst)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var idx.fst, Arg.imm 1#64, PUnit.unit) } fun next =>
          Expr.jump J (Arg.var next.fst, PUnit.unit))) k)
    (entry := fun J => Expr.jump J (Arg.imm 0#64, PUnit.unit)) Inv ?_ ?_
  · rintro J rem ⟨i, ⟨⟩⟩ m' ih ⟨hile, hrem, hm'⟩
    dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits]
    constructor
    · intro hlt
      have hiN : i.toNat < N := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, decide_eq_true_eq] at hlt
        exact hlt
      have hcurL : (List.replicate i.toNat 0 ++ bs.drop i.toNat).length = N := by
        rw [List.length_append, List.length_replicate, List.length_drop, hbs]; omega
      obtain ⟨hst, hm_st⟩ := store_byte_off p (List.replicate i.toNat 0 ++ bs.drop i.toNat)
        N i.toNat 0#8 (Eq m0) m' hcurL hiN hN hm'
      have hof : BitVec.ofNat 64 i.toNat = i := by simp
      rw [hof] at hst hm_st; refine ⟨hst, ?_⟩
      rw [show UInt8.ofNat (0#8).toNat = (0 : UInt8) from rfl,
        list_set_zero_prefix bs i.toNat (hbs ▸ hiN)] at hm_st
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ih (N - (i.toNat + 1)) (i + 1#64, ()) _ (by omega)
        ⟨by omega, by rw [hi1], by rw [hi1]; exact hm_st⟩
    · intro hge
      have hieq : i.toNat = N := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN,
          decide_eq_false_iff_not] at hge; omega
      rw [hieq, List.drop_eq_nil_of_le (by omega), List.append_nil] at hm'
      exact hk m' (by fperm hm')
  · intro J hJ
    refine hJ N (0#64, ()) m_all ⟨Nat.zero_le _, rfl, ?_⟩
    simpa [bytes] using (by fperm hm : (bytes p bs ⋆ Eq m0) m_all)

public theorem wpRoInd_store_ivec {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p inPtr lenVal : BitVec 64} {bs : List UInt8}
    {m0 m_all : Mem 64} {k : Expr Val Cont rs}
    (hbs : bs.length = 16) (hm : (Eq m0 ⋆ bytes p bs) m_all)
    (hro_p : (bs.At p).inter ro.mem = ∅)
    (hk : ∀ m',
      (Eq m0 ⋆ Eq (({ «in» := inPtr, len := lenVal } : CRYPTO_IVEC).At p)) m' →
      (∀ ma, Eq (({ «in» := inPtr, len := lenVal } : CRYPTO_IVEC).At p) ma →
        ma.inter ro.mem = ∅) →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p, Arg.imm 8#64, PUnit.unit) } fun a0 =>
          .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a0.fst)
            (.store (t := i64) (Arg.var inPtr) (Arg.var p)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p, Arg.imm 8#64, PUnit.unit) } fun a8 =>
                .store (t := i64) (Arg.var lenVal) (Arg.var a8.fst) k)))) m_all := by
  have h1l : (bs.take 8).length = 8 := List.length_take_of_le (by omega)
  have h2l : (bs.drop 8).length = 8 := by rw [List.length_drop, hbs]
  have hm_sp : (Eq ((bs.take 8).At p) ⋆ (Eq ((bs.drop 8).At (p + 8#64)) ⋆ Eq m0)) m_all := by
    dsimp only [bytes] at hm; have h0 : (Eq (bs.At p) ⋆ Eq m0) m_all := by fperm hm
    rw [(List.take_append_drop 8 bs).symm, Mem.At_append_sep _ _ p (by rw [h1l, h2l]; decide),
      h1l] at h0; fperm h0
  have mkCell : ∀ (a : BitVec 64) (s : List UInt8) (hl : s.length = 8) (R : Mem 64 → Prop) m',
      (Eq (s.At a) ⋆ R) m' → (cell (t := i64) a (BitVec.ofInt 64 (Int.ofBytes s)) ⋆ R) m' :=
    fun a s hl _ _ => sep_mono fun _ hb => by
      rw [cell_i64_eq]; unfold cell64; rw [toBytes_ofInt_ofBytes 64 8 rfl hl]; exact hb
  obtain ⟨hst0a, hm0a⟩ := store_cell (t := i64) 0#64 (by decide) (mkCell p _ h1l _ _ hm_sp)
  obtain ⟨hst0b, hm0b⟩ := store_cell (t := i64) 0#64 (by decide)
    (mkCell (p + 8#64) _ h2l _ _ (by fperm hm0a))
  obtain ⟨hst1, hm1⟩ := store_cell (t := i64) inPtr (by decide)
    (by fperm hm0b : (cell (t := i64) p 0#64 ⋆ (cell (t := i64) (p + 8#64) 0#64 ⋆ Eq m0)) _)
  obtain ⟨hst2, hm2⟩ := store_cell (t := i64) lenVal (by decide)
    (by fperm hm1 : (cell (t := i64) (p + 8#64) 0#64 ⋆ (cell (t := i64) p inPtr ⋆ Eq m0)) _)
  refine ⟨hst0a, ?_⟩
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2]; refine ⟨hst0b, hst1, hst2, ?_⟩
  let v : CRYPTO_IVEC := { «in» := inPtr, len := lenVal }
  have hv_bytes : v.toBytes = Int.toBytes 8 inPtr.toInt ++ Int.toBytes 8 lenVal.toInt := by
    have hlen := CRYPTO_IVEC.toBytes_length v
    have hdrop : (v.toBytes.drop 8).take 8 = v.toBytes.drop 8 :=
      List.take_of_length_le (by rw [List.length_drop, hlen]; decide)
    have hspv : v.toBytes = v.toBytes.take 8 ++ (v.toBytes.drop 8).take 8 := by
      rw [hdrop, List.take_append_drop]
    rw [hspv, CRYPTO_IVEC.slice_in v, CRYPTO_IVEC.slice_len v]
  let m_fin := storeMem (storeMem (storeMem (storeMem m_all i64 p 0#64) i64 (p + 8#64) 0#64)
    i64 p inPtr) i64 (p + 8#64) lenVal
  have hm_ivec : (Eq m0 ⋆ Eq (v.At p)) m_fin := by
    change (Eq m0 ⋆ Eq (v.toBytes.At p)) m_fin
    rw [hv_bytes, Mem.At_append_sep _ _ p (by simp [Int.toBytes_length]), Int.toBytes_length,
      show Eq ((Int.toBytes 8 inPtr.toInt).At p) = cell (t := i64) p inPtr by
        rw [cell_i64_eq]; rfl,
      show Eq ((Int.toBytes 8 lenVal.toInt).At (p + 8#64)) = cell (t := i64) (p + 8#64) lenVal by
        rw [cell_i64_eq]; rfl]
    fperm hm2
  exact hk m_fin hm_ivec fun _ heq => heq ▸
    bytes_inter_ro_same_len hro_p (by rw [hbs, CRYPTO_IVEC.toBytes_length])

/-! ## 5. `.rodata` Bundle `Tls13EncRo`, `CodeHas`, & `ro`-Aware CryptoBase Callee Specs -/

/-- `.rodata` symbol presence with non-null address and exact bytes `bs`. -/
@[expose] public def RoHasBytes (ro : RoState) (nm : Sym) (bs : List UInt8) : Prop :=
  ∃ p R_ro, ro.addr nm = some p ∧ p ≠ 0#64 ∧ (Eq (bs.At p) ⋆ R_ro) ro.mem

/-- `.rodata` bundle for `Src.Ssl.Tls13Enc.bssl_hs_enc_module` (11 TLS 1.3 label strings plus
`k_bssl_empty_sha256` and `k_bssl_empty_sha384`). -/
public structure Tls13EncRo (ro : RoState) : Prop where
  lbl_derived : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_0"
    (Tls13.labelDerived ++ [0])
  lbl_key : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_1"
    (Tls13.labelKey ++ [0])
  lbl_iv : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_2"
    (Tls13.labelIv ++ [0])
  lbl_c_hs : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_3"
    (Tls13.labelClientHsTraffic ++ [0])
  lbl_s_hs : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_4"
    (Tls13.labelServerHsTraffic ++ [0])
  lbl_c_ap : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_5"
    (Tls13.labelClientAppTraffic ++ [0])
  lbl_s_ap : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_6"
    (Tls13.labelServerAppTraffic ++ [0])
  lbl_exp : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_7"
    (Tls13.labelExpMaster ++ [0])
  lbl_res : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_8"
    (Tls13.labelResMaster ++ [0])
  lbl_upd : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_9"
    (Spec.labelTrafficUpd ++ [0])
  lbl_fin : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Enc_bssl_hs_enc_3817f9af_str_10"
    (Tls13.labelFinished ++ [0])
  empty_sha256 : RoHasBytes ro "k_bssl_empty_sha256" Tls13Hash.sha256.emptyHash
  empty_sha384 : RoHasBytes ro "k_bssl_empty_sha384" Tls13Hash.sha384.emptyHash

public theorem roHasBytes_to_ro_sep {ro : RoState} {nm : Sym} {bs pfx : List UInt8}
    (h : RoHasBytes ro nm bs) (htake : bs.take pfx.length = pfx) (hle : bs.length ≤ 2 ^ 64) :
    ∃ p, ro.addr nm = some p ∧ p ≠ 0#64 ∧
      (Eq (pfx.At p) ⋆ (fun _ => True)) ro.mem := by
  obtain ⟨p, R_ro, ha, hnz, hmem⟩ := h
  have hsp : bs = pfx ++ bs.drop pfx.length := by
    conv => lhs; rw [← List.take_append_drop pfx.length bs, htake]
  have hlen : pfx.length + (bs.drop pfx.length).length ≤ 2 ^ 64 := by
    have := congrArg List.length hsp; rw [List.length_append] at this; omega
  rw [hsp, Mem.At_append_sep _ _ p hlen] at hmem
  exact ⟨p, ha, hnz, sep_mono_r (fun _ _ => trivial) (by fperm hmem)⟩

public theorem roHasBytes_take_readable {ro : RoState} {nm : Sym} {bs pfx : List UInt8}
    {m : Mem 64} (h : RoHasBytes ro nm bs) (hdisj : m.inter ro.mem = ∅)
    (htake : bs.take pfx.length = pfx) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ p, ro.addr nm = some p ∧ p ≠ 0#64 ∧ BytesReadable ro m p pfx := by
  rcases h with ⟨p, R_ro, ha, hnz, hro⟩
  exact ⟨p, ha, hnz, htake ▸ bytesReadable_take pfx.length hfit (bytesReadable_of_ro hdisj hro)⟩

/-- Predicate asserting `Ψ` provides spec `S` at code pointer `fp`. -/
@[expose] public def CodeHas (Ψ : CodeSpecEnv) (fp : BitVec 64) {as bs : List Ty}
    (S : Spec as bs) : Prop :=
  ∀ xs m Q X, S xs m Q X → Ψ fp as bs xs m Q X

/-- `ro`-aware callee spec for `hmac_sha256` allowing `key` in RAM frame `R` or disjoint `.rodata`.
-/
@[expose] public def hmacSha256RoSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < HmacHkdf.maxMsgBytes ∧ mlen.toNat < HmacHkdf.maxMsgBytes then
      ∃ (kbs mbs : List UInt8) (R : Mem 64 → Prop),
        klen.toNat = kbs.length ∧ mlen.toNat = mbs.length ∧
        (region out 32 ⋆ Eq (mbs.At msg) ⋆ region work HmacHkdf.hmacWorkBytes ⋆ R) m ∧
        FrameBytesReadable ro m R key kbs ∧
        ∀ m', (Eq ((HmacHkdf.hmacSha256 kbs mbs).At out) ⋆ Eq (mbs.At msg) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

/-- `ro`-aware callee spec for `hmac_sha384` allowing `key` in RAM frame `R` or disjoint `.rodata`.
-/
@[expose] public def hmacSha384RoSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < Sha512.maxMsgBytes ∧ mlen.toNat < Sha512.maxMsgBytes then
      ∃ (kbs mbs : List UInt8) (R : Mem 64 → Prop),
        kbs.length = klen.toNat ∧ mbs.length = mlen.toNat ∧
        (region out 48 ⋆ Eq (mbs.At msg) ⋆ region work Sha384.hmacSha384WorkBytes ⋆ R) m ∧
        FrameBytesReadable ro m R key kbs ∧
        ∀ m', (Eq ((Sha384.Spec.hmacSha384 kbs mbs).At out) ⋆ Eq (mbs.At msg) ⋆
          Eq ((List.replicate Sha384.hmacSha384WorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

/-- `ro`-aware callee spec for `hkdf_extract_sha256_bssl_outlen` (`BytesReadable` inputs). -/
@[expose] public def bsslHkdfExtract256RoSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, outLen, secret, slen, salt, saltLen, ()) m Q _ =>
    if saltLen.toNat < HmacHkdf.maxMsgBytes ∧ slen.toNat < HmacHkdf.maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
        slen.toNat = secBs.length ∧ saltLen.toNat = saltBs.length ∧
        (region outWs HmacHkdf.hkdfExtractOutlenWsBytes ⋆
          (if outLen = 0#64 then emp else region outLen 8) ⋆ R) m ∧
        BytesReadable ro m secret secBs ∧ BytesReadable ro m salt saltBs ∧
        ∀ m', (Eq ((Tls13Hash.sha256.hkdfExtract saltBs secBs).At outWs) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (outWs + 32#64)) ⋆
          (if outLen = 0#64 then emp else cell (t := i64) outLen 32#64) ⋆ R) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

/-- `ro`-aware callee spec for `bssl_hkdf_extract_sha384` (`BytesReadable` inputs). -/
@[expose] public def bsslHkdfExtract384RoSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, outLen, secret, slen, salt, saltLen, ()) m Q _ =>
    if saltLen.toNat < Sha512.maxMsgBytes ∧ slen.toNat < Sha512.maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
        secBs.length = slen.toNat ∧ saltBs.length = saltLen.toNat ∧
        (region outWs (48 + Sha384.hmacSha384WorkBytes) ⋆
          (if outLen = 0#64 then emp else region outLen 8) ⋆ R) m ∧
        BytesReadable ro m secret secBs ∧ BytesReadable ro m salt saltBs ∧
        ∀ m', (Eq ((Tls13Hash.sha384.hkdfExtract saltBs secBs).At outWs) ⋆
          Eq ((List.replicate Sha384.hmacSha384WorkBytes 0).At (outWs + 48#64)) ⋆
          (if outLen = 0#64 then emp else cell (t := i64) outLen 48#64) ⋆ R) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

/-! ## 6. Shared `derive_*_secrets` Stack & Derivation Helpers -/

public theorem reg2_inter_ro {p1 p2 : BitVec 64} {n1 n2 : Nat} {roMem : Mem 64}
    (h1 : ∀ ma, region p1 n1 ma → ma.inter roMem = ∅)
    (h2 : ∀ ma, region p2 n2 ma → ma.inter roMem = ∅) :
    ∀ ma, (region p1 n1 ⋆ region p2 n2) ma → ma.inter roMem = ∅ := by
  intro ma hma; obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hma
  exact mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
    · exact mem_inter_empty_iff.mp (h1 m1 hm1) k hk1
    · exact mem_inter_empty_iff.mp (h2 m2 hm2) k hk2

public theorem mem_inter_ro_of_reg {p1 p2 : BitVec 64} {n1 n2 : Nat} {m m_cur roMem : Mem 64}
    (hdisj : m.inter roMem = ∅)
    (h12 : ∀ ma, (region p1 n1 ⋆ region p2 n2) ma → ma.inter roMem = ∅)
    (hm : ((region p1 n1 ⋆ region p2 n2) ⋆ Eq m) m_cur) : m_cur.inter roMem = ∅ := by
  obtain ⟨ma, _, hu, _, hma, rfl⟩ := sep_iff.mp hm
  exact mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with hka | hkb
    · exact mem_inter_empty_iff.mp (h12 ma hma) k hka
    · exact mem_inter_empty_iff.mp hdisj k hkb

public theorem hs_derive_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {c : Tls13Cipher} {hs hs' : SSL_HANDSHAKE}
    {hsPtr p_lbl p_th : BitVec 64} {off : Nat} {dstArr : C0Arr (BitVec 8) 48}
    {lbl th : List UInt8} {m m_rem : Mem 64} {e : Tup Val [i32] → Expr Val Cont rs}
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro))
    (hcid : cipherIdToCipher? hs.cipher_id = some c)
    (hfit : off + 48 ≤ 2752) (hslice_dst : (hs.toBytes.drop off).take 48 = c0ArrToByteList dstArr)
    (hset : hs.toBytes.take off ++
      c0ArrToByteList (c0ArrSetPrefix dstArr
        (Tls13.deriveSecret c.hash ((c0ArrToByteList hs.secret).take c.hash.digestLen) lbl th)) ++
      hs.toBytes.drop (off + 48) = hs'.toBytes)
    (hdisj : m.inter ro.mem = ∅) (hm : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m)
    (hlbl_le : lbl.length ≤ 249) (hthL : th.length = c.hash.digestLen)
    (hsec_nz : hsPtr + 1512#64 ≠ 0#64) (hdst_nz : hsPtr + BitVec.ofNat 64 off ≠ 0#64)
    (hlbl_nz : p_lbl ≠ 0#64) (hth_nz : p_th ≠ 0#64)
    (hro_lbl : (Eq (lbl.At p_lbl) ⋆ (fun _ => True)) ro.mem)
    (hm_th : (Eq (th.At p_th) ⋆ (fun _ => True)) m_rem)
    (hk : ∀ m', m'.inter ro.mem = ∅ → (Eq (hs'.At hsPtr) ⋆ Eq m_rem) m' →
      wpRoInd ro Γ Ψ Q X (e (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_hs_derive_secret" (as := [i16, i64, i64, i64, i64, i64]) (bs := [i32])
        (Arg.var hs.cipher_id, Arg.var (hsPtr + BitVec.ofNat 64 off),
          Arg.var (hsPtr + 1512#64), Arg.var p_lbl,
          Arg.imm (BitVec.ofNat 64 lbl.length), Arg.var p_th, ()) e) m := by
  have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have hll_to : (BitVec.ofNat 64 lbl.length).toNat = lbl.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfoc := hs_focus_prefix48 (k := c.hash.digestLen) hhl_le hfit hslice_dst hm
  have hrSec := hs_bytesReadable_prefix48 (ro := ro) (k := c.hash.digestLen) (by decide)
    (SSL_HANDSHAKE.slice_secret hs) hm
  have hrLbl : BytesReadable ro m p_lbl lbl := bytesReadable_of_ro hdisj hro_lbl
  have hrTh : BytesReadable ro m p_th th := by
    have h1 : (Eq (th.At p_th) ⋆ (Eq (hs.At hsPtr) ⋆ (fun _ => True))) m := by
      have := sep_mono_r (fun _ heq => heq ▸ hm_th) hm; fperm this
    exact bytesReadable_of_mem h1
  refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
  dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
  rw [ite_eq_right (by intro hbad; rcases hbad with h1 | h2 | h3 | h4 | ⟨_, h5⟩ <;>
    first | exact hdst_nz h1 | exact hsec_nz h2 | exact hth_nz h3 | omega | exact hlbl_nz h5)]
  refine ⟨(c0ArrToByteList hs.secret).take c.hash.digestLen, lbl, th, _, hdisj,
    List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hhl_le), hll_to.symm, hthL,
    hfoc, hrSec, hrLbl, hrTh, fun m1 hm1 => ?_⟩
  have hrep := hs_repack_prefix48 (hs' := hs') (Tls13.deriveSecret_length _ _ _ _)
    hhl_le hfit hset hm1
  exact hk m1 (hs_replace_disj_ro hdisj hm hrep) hrep

public theorem bssl_wipe_thash_pop2_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {a1 p_th p_th' p_hl p_hl' : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [] → Expr Val Cont [i32]}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (ha1 : a1 = p_th) (hpth : p_th = p_th') (hphl : p_hl = p_hl')
    (hreg : (region p_th 48 ⋆ (region p_hl 8 ⋆ P)) m)
    (hk : ∀ mf1 mf2 mw, (Eq mf1 ⋆ region p_hl' 8) mw → (Eq mf2 ⋆ region p_th' 48) mf1 → P mf2 →
      wpRoInd ro Γ Ψ Q X (k ()) mw) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (Arg.var a1, Arg.imm 48#64, ()) k)
      m := by
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [ha1]; exact hreg, fun mw hmw => ?_⟩; rw [ha1] at hmw
  have hwt := bytes_At_to_region (n := 48) List.length_replicate hmw
  obtain ⟨mf1, hmf1, hR1⟩ := pop_stack_1 (by fperm hwt : (region p_hl 8 ⋆ _) mw)
  obtain ⟨mf2, hmf2, hR2⟩ := pop_stack_1 hR1
  exact hk mf1 mf2 mw (hphl ▸ hmf1) (hpth ▸ hmf2) hR2

public theorem derive_stack2_setup {ro : RoState} {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    (p_th p_hl : BitVec 64) {m m_rest m_z m_zt : Mem 64}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m)
    (hdisj_z : m_z.inter ro.mem = ∅)
    (hcell : (cell (t := i64) p_hl 0#64 ⋆ Eq m_zt) m_z) (hreg_th : (region p_th 48 ⋆ Eq m) m_zt) :
    (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m) m_z ∧ p_th ≠ 0#64 ∧
      (∀ ma, (region p_th 48 ⋆ region p_hl 8) ma → ma.inter ro.mem = ∅) ∧
      (Eq (hs.transcript.toBytes.At (hsPtr + 48#64)) ⋆
        hsFieldFrame hs hsPtr 48 248 (Eq m_rest ⋆ region p_th 48 ⋆ region p_hl 8)) m_z := by
  have hreg_both : (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m) m_z := by
    have := sep_mono_r (fun _ heq => heq ▸ hreg_th) (cell64_to_region_8 hcell); fperm this
  have h1 : (region p_hl 8 ⋆ region p_th 48 ⋆ Eq m) m_z := by fperm hreg_both
  have hm_z_tr : (Eq (hs.At hsPtr) ⋆ Eq m_rest ⋆ region p_th 48 ⋆ region p_hl 8) m_z := by
    have := sep_mono (fun _ heq => heq ▸ hm_hs)
      (by fperm h1 : (Eq m ⋆ (region p_th 48 ⋆ region p_hl 8)) m_z)
    fperm this
  refine ⟨hreg_both,
    region_ne_null_of_nullRo (n := 48) hNullRo (by decide) hdisj_z
      (sep_mono_r (fun _ _ => trivial)
        (by fperm hreg_both : (region p_th 48 ⋆ (region p_hl 8 ⋆ Eq m)) m_z)),
    reg2_inter_ro
      (region_inter_ro_of_mem_disj hdisj_z (by fperm hreg_both : (region p_th 48 ⋆ _) m_z))
      (region_inter_ro_of_mem_disj hdisj_z (by fperm hreg_both : (region p_hl 8 ⋆ _) m_z)),
    hs_focus_field (off := 48) (n := 248) (by decide) (SSL_HANDSHAKE.slice_transcript hs)
      (by fperm hm_z_tr)⟩

public theorem derive_after_gethash {ro : RoState} {hs : SSL_HANDSHAKE}
    {hsPtr p_th p_hl : BitVec 64} {h : Tls13Hash} {th : List UInt8}
    {m m_rest m1 : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m)
    (hthhl_ro : ∀ ma, (region p_th 48 ⋆ region p_hl 8) ma → ma.inter ro.mem = ∅)
    (hthL : th.length = h.digestLen)
    (hm1 : (Eq (hs.transcript.At (hsPtr + 48#64)) ⋆ Eq (th.At p_th) ⋆
      cell64 p_hl (BitVec.ofNat 64 h.digestLen) ⋆
      region (p_th + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
      hsFieldFrame hs hsPtr 48 248 (Eq m_rest)) m1) :
    (∃ m_r1, (Eq (hs.At hsPtr) ⋆ Eq m_r1) m1 ∧
      (Eq (th.At p_th) ⋆ (fun _ => True)) m_r1 ∧
      (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m_rest) m_r1) ∧
    (region p_th 48 ⋆ (region p_hl 8 ⋆ Eq m)) m1 ∧ m1.inter ro.mem = ∅ ∧
    loadVal (roLoadMem ro.mem m1) i16 (hsPtr + 8#64) = some hs.cipher_id := by
  have hle : h.digestLen ≤ 48 := by cases h <;> decide
  have hrep1 := hs_repack_field (hs' := hs) (SSL_TRANSCRIPT.toBytes_length hs.transcript)
    (by decide) (hs_set_tr_self hs)
    (by dsimp only [SSL_TRANSCRIPT.At] at hm1; fperm [hsFieldFrame] hm1)
  obtain ⟨m_r1, hm1_hs, hm_r1⟩ := sep_eq_rem_intro
    (by fperm hrep1 : (Eq (hs.At hsPtr) ⋆ (Eq (th.At p_th) ⋆
      cell64 p_hl (BitVec.ofNat 64 h.digestLen) ⋆
      region (p_th + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ Eq m_rest)) m1)
  have hreg_r1 : (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m_rest) m_r1 := by
    have h1 := bytes_At_to_region hthL (by fperm hm_r1 : (Eq (th.At p_th) ⋆ _) m_r1)
    have h2 := cell64_eq_region_8
      (by fperm h1 : (cell64 p_hl (BitVec.ofNat 64 h.digestLen) ⋆ _) m_r1)
    have h48 : region p_th 48 =
        (region p_th h.digestLen ⋆
          region (p_th + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) :=
      region_split_eq (by omega) (by decide)
    rw [h48]; fperm h2
  have hreg1_m : (region p_th 48 ⋆ (region p_hl 8 ⋆ Eq m)) m1 := by
    have h1 : ((region p_th 48 ⋆ region p_hl 8) ⋆ (Eq (hs.At hsPtr) ⋆ Eq m_rest)) m1 := by
      have := sep_eq_rem_elim hm1_hs hreg_r1; fperm this
    have := sep_mono_r (fun _ heq => sep_eq_eq_unique hm_hs heq) h1; fperm this
  refine ⟨⟨m_r1, hm1_hs, sep_mono_r (fun _ _ => trivial) (by fperm hm_r1), hreg_r1⟩,
    hreg1_m, mem_inter_ro_of_reg hdisj hthhl_ro (by fperm hreg1_m),
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 8 16 hs.cipher_id _ m1
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_cipher_id hs) (by fperm hrep1)⟩

public theorem reg_of_hs_split {hs' : SSL_HANDSHAKE} {hsPtr p_th p_hl : BitVec 64}
    {m_rest m_r1 m' : Mem 64} {R : Mem 64 → Prop}
    (hm' : (Eq (hs'.At hsPtr) ⋆ Eq m_r1) m')
    (hr1 : (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m_rest) m_r1)
    (hrest : R m_rest) :
    (region p_th 48 ⋆ (region p_hl 8 ⋆ (Eq (hs'.At hsPtr) ⋆ R))) m' := by
  have h1 : (Eq (hs'.At hsPtr) ⋆ (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m_rest)) m' :=
    sep_eq_rem_elim hm' hr1
  have h2 : (Eq (hs'.At hsPtr) ⋆ (region p_th 48 ⋆ region p_hl 8 ⋆ R)) m' := by
    have := sep_mono_r (fun _ heq => heq ▸ hrest)
      (by fperm h1 : ((Eq (hs'.At hsPtr) ⋆ region p_th 48 ⋆ region p_hl 8) ⋆ Eq m_rest) m')
    fperm this
  fperm h2

/-! ## 7. `#assert_std3` Guards for Every Exported Theorem -/

#assert_std3 c0ArrToByteList_ofBytes
#assert_std3 c0ArrToByteList_setPrefix
#assert_std3 c0ArrToByteList_setPrefix_take
#assert_std3 c0ArrSetPrefix_idempotent
#assert_std3 c0ArrSetPrefix_self_of_take
#assert_std3 hashCtxZero_toBytes
#assert_std3 cipherIdToCipher?_eq_some_iff
#assert_std3 cipherIdToCipher?_cases
#assert_std3 hsPtrValid_add_ne_null
#assert_std3 bufferedTranscript_getHash_some
#assert_std3 mem_inter_empty_iff
#assert_std3 list_nil_At
#assert_std3 eq_nil_At_eq_emp
#assert_std3 region_zero_eq_emp
#assert_std3 bytes_inter_ro_same_len
#assert_std3 stackalloc_ne_null_of_nullRo
#assert_std3 region_ne_null_of_nullRo
#assert_std3 region_inter_ro_of_mem_disj
#assert_std3 inter_ro_empty_of_sep
#assert_std3 bytesReadable_nil
#assert_std3 bytesReadable_of_mem
#assert_std3 bytesReadable_of_ro
#assert_std3 bytesReadable_take
#assert_std3 bytesReadable_sep_extend
#assert_std3 bytesReadable_of_frame
#assert_std3 bytesReadable_submap_same
#assert_std3 sep_disj_submap_of_bytes
#assert_std3 recBuffersAlias_false_disj_hs
#assert_std3 recBuffersAlias_hs_aead_ts_false
#assert_std3 sep_region_split_eq
#assert_std3 region_split_eq
#assert_std3 bytes_At_to_region
#assert_std3 cell64_to_region_8
#assert_std3 cell64_eq_region_8
#assert_std3 pop_stack_1
#assert_std3 sep_eq_rem_intro
#assert_std3 sep_eq_rem_elim
#assert_std3 sep_eq_eq_unique
#assert_std3 add_sext0
#assert_std3 bv64_add_ofNat
#assert_std3 bv64_sub_ofNat
#assert_std3 bytes_slice_focus
#assert_std3 bytes_slice_repack
#assert_std3 hs_focus_field
#assert_std3 hs_repack_field
#assert_std3 hs_focus_prefix48
#assert_std3 hs_repack_prefix48
#assert_std3 hs_bytesReadable_prefix48
#assert_std3 hs_replace_disj_ro
#assert_std3 hs_set_tr_self
#assert_std3 wpRoInd_group1
#assert_std3 focus_wp_mem
#assert_std3 focus_stack1
#assert_std3 focus_stack2
#assert_std3 wpRoInd_zero_init_eq
#assert_std3 wpRoInd_store_ivec
#assert_std3 roHasBytes_to_ro_sep
#assert_std3 roHasBytes_take_readable
#assert_std3 reg2_inter_ro
#assert_std3 mem_inter_ro_of_reg
#assert_std3 hs_derive_step
#assert_std3 bssl_wipe_thash_pop2_wp
#assert_std3 derive_stack2_setup
#assert_std3 derive_after_gethash
#assert_std3 reg_of_hs_split

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

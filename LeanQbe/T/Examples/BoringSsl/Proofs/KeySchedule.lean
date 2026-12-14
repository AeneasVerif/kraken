/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.C0StepRules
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
# FrameCalc V2.9 Verification of BoringSSL TLS 1.3 Key Schedule (`Proofs.KeySchedule`)

Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`, zero legacy sep-AC tactics)
`Func.wpRoInd` refinement proofs for `BoringSsl.KeySchedule` (`bssl_hs_prim` + core `bssl_hs_enc`)
explicitly refining `BoringSsl.Spec` and `Crypto.Tls13`:
1. Primitives: `ks_valid_cipher`, `bssl_hs_hkdf_extract`, `bssl_hs_derive_secret`,
   `bssl_hs_expand_empty`, plus `bssl_memcpy_u8_flex_wp` (disjoint + self-copy).
2. Key schedule progression & traffic keys: `bssl_tls13_init_key_schedule`,
   `bssl_tls13_advance_key_schedule`, `bssl_tls13_set_traffic_key` (supporting external buffers,
   in-struct secret fields, and self-copy for key rotation), `bssl_tls13_set_read_state`,
   `bssl_tls13_set_write_state`.
3. Shared `.rodata` bundle (`KeyScheduleRo`), `SSL_HANDSHAKE` slice/prefix framing helpers,
   stack-frame focus lemmas (`focus_stack1`, `focus_stack2`, `focus_stack4`), and `#assert_std3`
   guards on every exported theorem.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.KeySchedule

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
open scoped LeanQbe.T.FC

public section

/-! ## 0. Pure Byte/Cipher Helpers, `.rodata` Bundle, & Callee Specs -/

/-- Byte view of a fixed-length `C0Arr (BitVec 8) n` field. -/
@[expose] public def c0ArrBytes {n : Nat} (xs : C0Arr (BitVec 8) n) : List UInt8 :=
  c0ArrToBytes (c0ScalarToBytes 1 8) xs

/-- Inverse constructor from `List UInt8` into `C0Arr (BitVec 8) n`. -/
@[expose] public def c0ArrOfBytes (n : Nat) (bs : List UInt8) : C0Arr (BitVec 8) n :=
  c0ArrFromBytes (c0ScalarFromBytes 8) 1 n bs

/-- All-zero `C0Arr (BitVec 8) n`. -/
@[expose] public def c0ArrZero (n : Nat) : C0Arr (BitVec 8) n :=
  c0ArrOfBytes n (List.replicate n 0)

/-- Overwrite the first `bs.length` bytes of `xs : C0Arr (BitVec 8) n` with `bs`. -/
@[expose] public def c0ArrSetPrefix {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8) :
    C0Arr (BitVec 8) n :=
  c0ArrOfBytes n (bs ++ (c0ArrBytes xs).drop bs.length)

public theorem c0ArrBytes_length {n : Nat} (xs : C0Arr (BitVec 8) n) :
    (c0ArrBytes xs).length = n := by
  simpa [c0ArrBytes] using c0ArrToBytes_bits_length 1 8 n xs

private theorem c0Scalar_to_from_8 (bs : List UInt8) (h : bs.length = 1) :
    c0ScalarToBytes 1 8 (c0ScalarFromBytes 8 bs) = bs := by
  simpa [c0ScalarToBytes, c0ScalarFromBytes] using toBytes_ofInt_ofBytes_eq 1 bs h

public theorem c0ArrBytes_ofBytes {n : Nat} (bs : List UInt8) (h : bs.length = n) :
    c0ArrBytes (c0ArrOfBytes n bs) = bs := by
  simpa [c0ArrBytes, c0ArrOfBytes] using
    c0ArrToBytes_fromBytes 1 n (c0ScalarToBytes 1 8) (c0ScalarFromBytes 8)
      (fun v => Int.toBytes_length 1 v.toInt) c0Scalar_to_from_8 bs (by omega)

public theorem c0ArrBytes_zero (n : Nat) :
    c0ArrBytes (c0ArrZero n) = List.replicate n 0 :=
  c0ArrBytes_ofBytes (List.replicate n 0) List.length_replicate

public theorem c0ArrBytes_setPrefix {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8)
    (h : bs.length ≤ n) :
    c0ArrBytes (c0ArrSetPrefix xs bs) = bs ++ (c0ArrBytes xs).drop bs.length := by
  apply c0ArrBytes_ofBytes; rw [List.length_append, List.length_drop, c0ArrBytes_length]; omega

public theorem c0ArrBytes_setPrefix_take {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8)
    (h : bs.length ≤ n) : (c0ArrBytes (c0ArrSetPrefix xs bs)).take bs.length = bs := by
  rw [c0ArrBytes_setPrefix xs bs h, List.take_left' rfl]

/-- Zeroed `EVP_AEAD_CTX` and `SSL_AEAD_CTX` matching `rec_zero_aead_ctx` /
`bssl_aead_ctx_cleanup`. -/
@[expose] public def evpAeadCtxZero : EVP_AEAD_CTX :=
  { aead := 0#64, state := ⟨List.replicate 70 0#64, List.length_replicate⟩,
    tag_len := 0#8, _pad0 := 0#56 }

@[expose] public def aeadCtxZero : SSL_AEAD_CTX :=
  { cipher_id := 0#16, version := 0#16, secret_len := 0#8, fixed_nonce_len := 0#8,
    variable_nonce_len := 0#8, xor_fixed_nonce := 0#8, seq := 0#64, ctx := evpAeadCtxZero,
    fixed_nonce := c0ArrZero 12, _pad0 := 0#32 }

/-- Zeroed `bssl_hash_ctx_u` (`208` zero bytes). -/
@[expose] public def hashCtxZero : bssl_hash_ctx_u := { _bytes := 0#1664 }

private theorem int_toBytes_zero_n : ∀ n : Nat, Int.toBytes n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [Int.toBytes, List.replicate_succ, int_toBytes_zero_n n]

public theorem hashCtxZero_toBytes : hashCtxZero.toBytes = List.replicate 208 0 := by
  change Int.toBytes 208 (0#1664 : BitVec 1664).toInt = List.replicate 208 0
  rw [BitVec.toInt_zero]; exact int_toBytes_zero_n 208

/-- Map a wire `BitVec 16` cipher ID to `Spec.cipherFromId?`. -/
@[expose] public def cipherIdToCipher? (cid : BitVec 16) : Option Tls13Cipher :=
  Spec.cipherFromId? (UInt16.ofBitVec cid)

public theorem cipherIdToCipher?_eq_some_iff (cid : BitVec 16) :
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
        · have hb : ∀ x : UInt16, cid ≠ x.toBitVec → (UInt16.ofBitVec cid == x) = false :=
            fun x hne => beq_eq_false_iff_ne.mpr fun h => hne (congrArg UInt16.toBitVec h)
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
  rcases (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hc⟩ with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩
  · exact Or.inr (Or.inl ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩)
  · exact Or.inr (Or.inr ⟨rfl, Option.some.inj (hc.symm.trans (by decide))⟩)

public theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, not_and]

private theorem mem_union_assoc {a b c : Mem 64} :
    (a.union b).union c = a.union (b.union c) := by
  apply ExtHashMap.ext_getElem?; intro k
  simpa only [ExtHashMap.union_eq, ExtHashMap.getElem?_union] using (Option.or_assoc).symm

private theorem list_nil_At (p : BitVec 64) : (([] : List UInt8).At p) = (∅ : Mem 64) := by
  apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k; simp [mem_At_iff]

/-- `bs` is readable at `p` from `roLoadMem ro.mem m` (mutable `m` or `.rodata` `ro.mem`). -/
@[expose] public def RoReadable (ro : RoState) (p : BitVec 64) (bs : List UInt8)
    (m : Mem 64) : Prop :=
  ∃ R : Mem 64 → Prop, (Eq (bs.At p) ⋆ R) (roLoadMem ro.mem m)

public theorem roReadable_nil (ro : RoState) (p : BitVec 64) (m : Mem 64) :
    RoReadable ro p [] m :=
  ⟨Eq (roLoadMem ro.mem m), by
    rw [list_nil_At p]
    exact sep_iff.mpr ⟨∅, roLoadMem ro.mem m, by
      apply ExtHashMap.ext_getElem?; intro k; simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union],
      mem_inter_empty_iff.mpr (fun k hk => by simp at hk), rfl, rfl⟩⟩

private theorem roReadable_of_union {a b : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (hdisj : a.inter b = ∅) (ha : (Eq (bs.At p) ⋆ R) a) :
    ∃ R', (Eq (bs.At p) ⋆ R') (a.union b) := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp ha
  have hab := mem_inter_empty_iff.mp hdisj; have h12 := mem_inter_empty_iff.mp hd
  have hd2b : m2.inter b = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    hab k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
  have hd12b : m1.inter (m2.union b) = ∅ := mem_inter_empty_iff.mpr fun k hk h2 => by
    rcases ExtHashMap.mem_union_iff.mp h2 with hm2 | hb
    · exact h12 k hk hm2
    · exact hab k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hk)) hb
  exact ⟨Eq m2 ⋆ Eq b, sep_iff.mpr ⟨m1, m2.union b, by rw [← mem_union_assoc, hu], hd12b, h1,
    sep_iff.mpr ⟨m2, b, rfl, hd2b, rfl, rfl⟩⟩⟩

public theorem roReadable_of_mem {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hdisj : m.inter ro.mem = ∅)
    (hm : (Eq (bs.At p) ⋆ R) m) : RoReadable ro p bs m := by
  unfold RoReadable; rw [roLoadMem_comm_of_disjoint hdisj]; exact roReadable_of_union hdisj hm

public theorem roReadable_of_ro {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {R_ro : Mem 64 → Prop} {m : Mem 64} (hdisj : m.inter ro.mem = ∅)
    (hro : (Eq (bs.At p) ⋆ R_ro) ro.mem) : RoReadable ro p bs m :=
  roReadable_of_union (disjoint_symm hdisj) hro

public theorem roReadable_take {ro : RoState} {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (n : Nat) (hfit : bs.length ≤ 2 ^ 64) (hr : RoReadable ro p bs m) :
    RoReadable ro p (bs.take n) m := by
  obtain ⟨R, hR⟩ := hr
  have hsp : bs = bs.take n ++ bs.drop n := (List.take_append_drop n bs).symm
  have hlen : (bs.take n).length + (bs.drop n).length ≤ 2 ^ 64 := by
    have hd : (bs.take n).length + (bs.drop n).length = bs.length := by
      rw [← List.length_append, List.take_append_drop]
    omega
  rw [hsp, Mem.At_append_sep _ _ p hlen] at hR
  exact ⟨Eq ((bs.drop n).At (p + BitVec.ofNat 64 (bs.take n).length)) ⋆ R, by fperm hR⟩

public theorem roReadable_sep_extend {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {m m_ext : Mem 64} {A : Mem 64 → Prop} (hr : RoReadable ro p bs m)
    (hext : (Eq m ⋆ A) m_ext) (hA_ro : ∀ ma, A ma → ma.inter ro.mem = ∅) :
    RoReadable ro p bs m_ext := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hext; subst h1
  have hm2_ro := mem_inter_empty_iff.mp (hA_ro m2 h2); have hm1_m2 := mem_inter_empty_iff.mp hd
  obtain ⟨R, hR⟩ := hr
  have hdj : (roLoadMem ro.mem m).inter m2 = ∅ := mem_inter_empty_iff.mpr fun k hk hm2 => by
    rcases ExtHashMap.mem_union_iff.mp hk with hro | hm1
    · exact hm2_ro k hm2 hro
    · exact hm1_m2 k hm1 hm2
  have hj : ((Eq (bs.At p) ⋆ R) ⋆ Eq m2) (roLoadMem ro.mem m_ext) :=
    sep_iff.mpr ⟨roLoadMem ro.mem m, m2, by rw [← hu]; exact mem_union_assoc, hdj, hR, rfl⟩
  exact ⟨R ⋆ Eq m2, by fperm hj⟩

public theorem bytes_inter_ro_same_len {p : BitVec 64} {bs1 bs2 : List UInt8} {roMem : Mem 64}
    (h1 : (bs1.At p).inter roMem = ∅) (hlen : bs1.length = bs2.length) :
    (bs2.At p).inter roMem = ∅ :=
  mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp h1 k (by simpa [mem_At_iff, hlen] using hk)

public theorem sep_region_split_eq {a : BitVec 64} {n1 n2 : Nat} (h : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  region_split (a := a) (n1 := n1) (n2 := n2) h

public theorem bytes_At_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = n) (hm : (Eq (bs.At a) ⋆ R) m) :
    (region a n ⋆ R) m := sep_mono (fun _ heq => ⟨bs, hlen, heq.symm⟩) hm

public theorem cell64_to_region_8 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i64) p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hc => by
    rw [cell_i64_eq] at hc; exact ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hc.symm⟩) hm

public theorem pop_stack_1 {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop} {m_out : Mem 64}
    (h : (region p sz ⋆ P) m_out) : ∃ m', (Eq m' ⋆ region p sz) m_out ∧ P m' := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨m2, sep_iff.mpr ⟨m2, m1, union_comm_of_disjoint m1 m2 hd ▸ hu,
    disjoint_symm hd, rfl, h1⟩, h2⟩

public theorem add_sext0 (p : BitVec 64) : p + BitVec.signExtend 64 (0 : Val i32) = p := by
  change p + BitVec.signExtend 64 0#32 = p; rw [bv64_signExtend_zero, BitVec.add_zero]

/-- Focus an `n`-byte slice at offset `off` inside a `len`-byte buffer `bs` at `p`. -/
public theorem bytes_slice_focus {p : BitVec 64} {bs : List UInt8} {len off n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = len) (hfit : off + n ≤ len)
    (hmax : len < 2 ^ 64) (hm : (Eq (bs.At p) ⋆ R) m) :
    (Eq (((bs.drop off).take n).At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.take off).At p) ⋆
       Eq ((bs.drop (off + n)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆ R)) m := by
  have hf := sep_slice_focus p bs len off n R m hlen hfit hmax hm; fperm hf

/-- Repack a modified `n`-byte slice `v` at offset `off` back into `bs` at `p`, using `fperm`. -/
public theorem bytes_slice_repack {p : BitVec 64} {bs v : List UInt8} {len off n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = len) (hv : v.length = n)
    (hfit : off + n ≤ len) (hmax : len < 2 ^ 64)
    (hm : (Eq (v.At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.take off).At p) ⋆
       Eq ((bs.drop (off + n)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆ R)) m) :
    (Eq ((bs.take off ++ v ++ bs.drop (off + n)).At p) ⋆ R) m := by
  have hpfl : (bs.take off).length = off := List.length_take_of_le (by omega)
  have h2l : v.length + (bs.drop (off + n)).length ≤ 2 ^ 64 := by
    simp only [List.length_drop, hv, hlen]; omega
  have htot : (bs.take off).length + (v ++ bs.drop (off + n)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, List.length_drop, hpfl, hv, hlen]; omega
  rw [List.append_assoc, Mem.At_append_sep _ _ p htot, hpfl,
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 off) h2l, hv]; fperm hm

private theorem list_set_zero_prefix (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (List.replicate i (0 : UInt8) ++ bs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ bs.drop (i + 1) := by
  have h1 : (List.replicate i (0 : UInt8) ++ bs.drop i).set i 0 =
      List.replicate i (0 : UInt8) ++ (bs.drop i).set 0 0 := by
    rw [List.set_append, ite_eq_right (by simp), List.length_replicate, Nat.sub_self]
  rw [h1, List.drop_eq_getElem_cons hi, List.set_cons_zero, List.replicate_succ', List.append_assoc,
    List.singleton_append]

/-- Discharge C++0's zero-init loop on a stack array `u8 arr[N]` while preserving `Eq m0`. -/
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
      obtain ⟨hst, hm_st⟩ := Base.store_byte_off p (List.replicate i.toNat 0 ++ bs.drop i.toNat)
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

/-- Fill a 16-byte stack slot `p` with a zero-initialized `CRYPTO_IVEC` (`0`, `0`, `in`, `len`). -/
private theorem wpRoInd_store_ivec {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p inPtr lenVal : BitVec 64} {bs : List UInt8}
    {m0 m_all : Mem 64} {k : Expr Val Cont rs}
    (hbs : bs.length = 16) (hm : (Eq m0 ⋆ bytes p bs) m_all) (hro_p : (bs.At p).inter ro.mem = ∅)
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
      show Eq ((Int.toBytes 8 inPtr.toInt).At p) = cell (t := i64) p inPtr by rw [cell_i64_eq]; rfl,
      show Eq ((Int.toBytes 8 lenVal.toInt).At (p + 8#64)) = cell (t := i64) (p + 8#64) lenVal by
        rw [cell_i64_eq]; rfl]
    fperm hm2
  exact hk m_fin hm_ivec fun _ heq => heq ▸
    bytes_inter_ro_same_len hro_p (by rw [hbs, CRYPTO_IVEC.toBytes_length])

/-- `.rodata` symbol bundle for `bssl_hs_enc` string labels & empty SHA-{256,384} hashes. -/
@[expose] public def RoHasBytes (ro : RoState) (nm : Sym) (bs : List UInt8) : Prop :=
  ∃ p R_ro, ro.addr nm = some p ∧ p ≠ 0#64 ∧ (Eq (bs.At p) ⋆ R_ro) ro.mem

/-- `.rodata` bundle satisfied by any `RoState` conforming to `bssl_hs_enc_module` or
`bsslTls13FullMod` (with non-null `.rodata` placements). -/
structure KeyScheduleRo (ro : RoState) : Prop where
  lbl_derived : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_0"
    (Tls13.labelDerived ++ [0])
  lbl_key : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_1"
    (Tls13.labelKey ++ [0])
  lbl_iv : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_2"
    (Tls13.labelIv ++ [0])
  lbl_c_hs : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_3"
    (Tls13.labelClientHsTraffic ++ [0])
  lbl_s_hs : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_4"
    (Tls13.labelServerHsTraffic ++ [0])
  lbl_c_ap : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_5"
    (Tls13.labelClientAppTraffic ++ [0])
  lbl_s_ap : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_6"
    (Tls13.labelServerAppTraffic ++ [0])
  lbl_exp : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_7"
    (Tls13.labelExpMaster ++ [0])
  lbl_res : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_8"
    (Tls13.labelResMaster ++ [0])
  lbl_upd : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_9"
    (Spec.labelTrafficUpd ++ [0])
  lbl_fin : RoHasBytes ro
    "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_str_10"
    (Tls13.labelFinished ++ [0])
  empty_sha256 : RoHasBytes ro "k_bssl_empty_sha256" Tls13Hash.sha256.emptyHash
  empty_sha384 : RoHasBytes ro "k_bssl_empty_sha384" Tls13Hash.sha384.emptyHash

public theorem roHasBytes_take_readable {ro : RoState} {nm : Sym} {bs pfx : List UInt8}
    {m : Mem 64} (h : RoHasBytes ro nm bs) (hdisj : m.inter ro.mem = ∅)
    (htake : bs.take pfx.length = pfx) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ p, ro.addr nm = some p ∧ p ≠ 0#64 ∧ RoReadable ro p pfx m := by
  rcases h with ⟨p, R_ro, ha, hnz, hro⟩
  exact ⟨p, ha, hnz, htake ▸ roReadable_take pfx.length hfit (roReadable_of_ro hdisj hro)⟩

/-- Callee specs for `bssl_evp_sha{256,384}`, read-aliasing HKDF extractors, `hkdf_expand_label`,
`bssl_transcript_get_hash`, `bssl_aead_ctx_init`, and `bssl_aead_ctx_cleanup`. -/
@[expose] public def bsslEvpSha256Spec (ro : RoState) : Spec [] [i64] :=
  fun () m Q _ => ∀ p, ro.addr "k_evp_sha256__ro_bytes" = some p → Q (p, ()) m

@[expose] public def bsslEvpSha384Spec (ro : RoState) : Spec [] [i64] :=
  fun () m Q _ => ∀ p, ro.addr "k_evp_sha384__ro_bytes" = some p → Q (p, ()) m

@[expose] public def bsslHkdfExtract256RoSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, outLen, secret, slen, salt, saltLen, ()) m Q _ =>
    if saltLen.toNat < HmacHkdf.maxMsgBytes ∧ slen.toNat < HmacHkdf.maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
        slen.toNat = secBs.length ∧ saltLen.toNat = saltBs.length ∧
        (region outWs HmacHkdf.hkdfExtractOutlenWsBytes ⋆
          (if outLen = 0#64 then emp else region outLen 8) ⋆ R) m ∧
        RoReadable ro secret secBs m ∧ RoReadable ro salt saltBs m ∧
        ∀ m', (Eq ((Tls13Hash.sha256.hkdfExtract saltBs secBs).At outWs) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (outWs + 32#64)) ⋆
          (if outLen = 0#64 then emp else cell (t := i64) outLen 32#64) ⋆ R) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

@[expose] public def bsslHkdfExtract384RoSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, outLen, secret, slen, salt, saltLen, ()) m Q _ =>
    if saltLen.toNat < Sha512.maxMsgBytes ∧ slen.toNat < Sha512.maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
        secBs.length = slen.toNat ∧ saltBs.length = saltLen.toNat ∧
        (region outWs (48 + Sha384.hmacSha384WorkBytes) ⋆
          (if outLen = 0#64 then emp else region outLen 8) ⋆ R) m ∧
        RoReadable ro secret secBs m ∧ RoReadable ro salt saltBs m ∧
        ∀ m', (Eq ((Tls13Hash.sha384.hkdfExtract saltBs secBs).At outWs) ⋆
          Eq ((List.replicate Sha384.hmacSha384WorkBytes 0).At (outWs + 48#64)) ⋆
          (if outLen = 0#64 then emp else cell (t := i64) outLen 48#64) ⋆ R) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

@[expose] public def bsslTls13HkdfExpandLabelSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (outPtr, outLen, mdPtr, secVecPtr, lblVecPtr, hshVecPtr, ()) m Q _ =>
    ∃ (h : Tls13Hash) (secVec lblVec hshVec : CRYPTO_IVEC) (secBs lblBs hshBs : List UInt8)
      (R : Mem 64 → Prop),
      ro.addr (match h with | .sha256 => "k_evp_sha256__ro_bytes"
                            | .sha384 => "k_evp_sha384__ro_bytes") = some mdPtr ∧
      secBs.length = secVec.len.toNat ∧ lblBs.length = lblVec.len.toNat ∧
      hshBs.length = hshVec.len.toNat ∧
      (Eq (secVec.At secVecPtr) ⋆ Eq (lblVec.At lblVecPtr) ⋆ Eq (hshVec.At hshVecPtr) ⋆
        region outPtr outLen.toNat ⋆ R) m ∧
      RoReadable ro secVec.in secBs m ∧ RoReadable ro lblVec.in lblBs m ∧
      RoReadable ro hshVec.in hshBs m ∧
      if outLen.toNat ≤ 255 * h.digestLen ∧ lblBs.length ≤ 249 ∧ hshBs.length ≤ 255 ∧
         (outLen = 0#64 ∨ outPtr ≠ 0#64) ∧ (secBs.length = 0 ∨ secVec.in ≠ 0#64) ∧
         (lblBs.length = 0 ∨ lblVec.in ≠ 0#64) ∧ (hshBs.length = 0 ∨ hshVec.in ≠ 0#64) then
        ∀ m', (Eq (secVec.At secVecPtr) ⋆ Eq (lblVec.At lblVecPtr) ⋆ Eq (hshVec.At hshVecPtr) ⋆
          Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At outPtr) ⋆ R) m' →
          Q (1#32, ()) m'
      else Q (0#32, ()) m

/-- Callee spec for `bssl_transcript_get_hash(tr, out, out_len)` refining
`Spec.BoringTranscript.getHash`. -/
@[expose] public def bsslTranscriptGetHashSpec : Spec [i64, i64, i64] [i32] :=
  fun (trPtr, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (tr : SSL_TRANSCRIPT) (th? : Option (List UInt8)) (len0 : BitVec 64) (R : Mem 64 → Prop),
      (Eq (tr.At trPtr) ⋆ region outPtr 48 ⋆ cell (t := i64) outLenPtr len0 ⋆ R) m ∧
      match th? with
      | none => Q (0#32, ()) m
      | some th =>
        (th.length = 32 ∨ th.length = 48) ∧
        ∀ m' pad, pad.length = 48 - th.length →
          (Eq (tr.At trPtr) ⋆ Eq ((th ++ pad).At outPtr) ⋆
            cell (t := i64) outLenPtr (BitVec.ofNat 64 th.length) ⋆ R) m' →
          Q (1#32, ()) m'

/-- Callee spec for `bssl_aead_ctx_init(actx, cipher_id, key, key_len, iv, iv_len)`. -/
@[expose] public def bsslAeadCtxInitSpec : Spec [i64, i16, i64, i64, i64, i64] [i32] :=
  fun (actxPtr, cid, keyPtr, keyLen, ivPtr, ivLen, ()) m Q _ =>
    ∃ (actx0 : SSL_AEAD_CTX) (keyBs ivBs : List UInt8) (R : Mem 64 → Prop),
      keyBs.length = keyLen.toNat ∧ ivBs.length = ivLen.toNat ∧
      (AeadCtxMem actxPtr actx0 ⋆ Eq (keyBs.At keyPtr) ⋆ Eq (ivBs.At ivPtr) ⋆ R) m ∧
      ∀ (ok : BitVec 32) (actx' : SSL_AEAD_CTX) (m' : Mem 64),
        (ok = 0#32 ∨ (ok = 1#32 ∧ actx'.cipher_id = cid ∧ actx'.version = 0x0304#16 ∧
          actx'.secret_len = keyLen.setWidth 8 ∧ actx'.fixed_nonce_len = 12#8 ∧
          actx'.variable_nonce_len = 8#8 ∧ actx'.xor_fixed_nonce = 1#8 ∧
          actx'.seq = 0#64 ∧ c0ArrBytes actx'.fixed_nonce = ivBs)) →
        (AeadCtxMem actxPtr actx' ⋆ Eq (keyBs.At keyPtr) ⋆ Eq (ivBs.At ivPtr) ⋆ R) m' →
        Q (ok, ()) m'

/-- Callee spec for `bssl_aead_ctx_cleanup(actx)`: zeroes `SSL_AEAD_CTX` to `aeadCtxZero`. -/
@[expose] public def bsslAeadCtxCleanupSpec : Spec [i64] [] :=
  fun (actxPtr, ()) m Q _ =>
    ∃ (actx0 : SSL_AEAD_CTX) (R : Mem 64 → Prop), (AeadCtxMem actxPtr actx0 ⋆ R) m ∧
      ∀ m', (AeadCtxMem actxPtr aeadCtxZero ⋆ R) m' → Q () m'

/-- Self-copy spec for `bssl_memcpy_u8(p, p, n)` (e.g., `rotate_traffic_key` calling
`set_{read,write}_state(hs, &hs->{read,write}_traffic_secret[0], hlen)`). -/
@[expose] public def bsslMemcpyU8SelfSpec : Spec [i64, i64, i64] [] :=
  fun (dstPtr, srcPtr, n, ()) m Q _ =>
    dstPtr = srcPtr ∧ ∃ (bs : List UInt8) (R : Mem 64 → Prop), bs.length = n.toNat ∧
      (Eq (bs.At dstPtr) ⋆ R) m ∧ ∀ m', (Eq (bs.At dstPtr) ⋆ R) m' → Q () m'

/-- Unified spec for `bssl_memcpy_u8`: either disjoint copy (`bsslMemcpyU8Spec`) or self-copy. -/
@[expose] public def bsslMemcpyU8FlexSpec : Spec [i64, i64, i64] [] :=
  fun a m Q X => bsslMemcpyU8Spec a m Q X ∨ bsslMemcpyU8SelfSpec a m Q X

private theorem bssl_memcpy_u8_self_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslMemcpyU8SelfSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_memcpy_u8_body a m Q X := by
  rintro ⟨p, srcPtr, n, ⟨⟩⟩ m Q X ⟨rfl, bs, R, hbsL, hm, hQ⟩
  unfold Func.wpRoInd bssl_memcpy_u8_body
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun k (i, ()) m' =>
    n.toNat - i.toNat = k ∧ i.toNat ≤ n.toNat ∧ (Eq (bs.At p) ⋆ R) m'
  sym =>
    fsteps_nogrp; ftactic =>
      dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
      have hJ : ∀ k xs ml, Inv k xs ml → J xs ml := by
        intro k; induction k using Nat.strongRecOn with
        | ind k ih =>
          rintro ⟨i, ⟨⟩⟩ ml ⟨hk, hle, hml⟩
          apply hc.1; sym =>
            fsteps
            · tactic =>
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  have := n.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                refine ih (n.toNat - (i + 1#64).toNat) (by omega) (i + 1#64, ()) _
                  ⟨rfl, by omega, ?_⟩
                have hfit : i.toNat < bs.length := by omega
                have hsp : bs.take i.toNat ++ Int.toBytes 1
                    (BitVec.ofInt 8 (Int.ofBytes ((bs.drop i.toNat).take 1))).toInt ++
                    bs.drop (i.toNat + 1) = bs := by
                  rw [List.drop_eq_getElem_cons hfit, List.take_succ_cons, List.take_zero,
                    FC.ofInt_ofBytes_singleton, toBytes_1_bv8]
                  simp only [UInt8.ofNat_toNat, UInt8.toNat_toBitVec, List.append_assoc,
                    List.singleton_append, ← List.drop_eq_getElem_cons hfit, List.take_append_drop]
                rw [← hsp]; framecalc
            · tactic => exact hml
      sym => fsteps; tactic => exact hJ (n.toNat - 0) (0#64, ()) m ⟨by simp, Nat.zero_le _, hm⟩

/-- `bssl_memcpy_u8` satisfies both disjoint copy (`bsslMemcpyU8Spec`) and exact self-copy. -/
public theorem bssl_memcpy_u8_flex_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslMemcpyU8FlexSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_memcpy_u8_body a m Q X := fun a m Q X h =>
  h.elim (bssl_memcpy_u8_wp ro Γ Ψ a m Q X) (bssl_memcpy_u8_self_wp ro Γ Ψ a m Q X)

/-! ## 1. `bssl_hs_prim` (`ks_valid_cipher`, `hkdf_extract`, `derive_secret`, `expand_empty`) -/

@[expose] public def ksValidCipherSpec : Spec [i16] [i32] :=
  fun (cid, ()) m Q _ =>
    Q (if cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 then 1#32 else 0#32, ()) m

/-- `ks_valid_cipher(cipher_id)` returns `1#32` iff `cipher_id ∈ {0x1301, 0x1302, 0x1303}` (i.e.
`Spec.cipherFromId? ≠ none`), else `0#32`, without touching memory. -/
public theorem ks_valid_cipher_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, ksValidCipherSpec a m Q X → Func.wpRoInd ro Γ Ψ ks_valid_cipher_body a m Q X := by
  rintro ⟨cid, ⟨⟩⟩ m Q X hQ; dsimp only [ksValidCipherSpec] at hQ
  unfold Func.wpRoInd ks_valid_cipher_body
  by_cases h1 : cid = 0x1301#16
  · subst h1; simp only [true_or, ↓reduceIte] at hQ; sym => fsteps
  · by_cases h2 : cid = 0x1302#16
    · subst h2; simp only [true_or, or_true, ↓reduceIte] at hQ; sym => fsteps
    · by_cases h3 : cid = 0x1303#16
      · subst h3; simp only [or_true, ↓reduceIte] at hQ; sym => fsteps
      · simp only [h1, h2, h3, or_self, ↓reduceIte] at hQ
        have hne : ∀ v : BitVec 16, cid ≠ v → cid.setWidth 32 ≠ v.setWidth 32 := fun v h he =>
          h (by have := congrArg (BitVec.setWidth 16) he; simpa using this)
        have h1' := hne 0x1301#16 h1; have h2' := hne 0x1302#16 h2; have h3' := hne 0x1303#16 h3
        sym => fsteps

/-- Refinement spec for `bssl_hs_hkdf_extract`: rejects invalid `cipher_id` with `0#32`; on valid
`cipher_id` (`c`), dispatches SHA-256 (`0x1301`/`0x1303`) or SHA-384 (`0x1302`), writes
`c.hash.hkdfExtract saltBs secBs` to `out`, and wipes stack workspace `ws[1200]`. -/
@[expose] public def bsslHsHkdfExtractSpec (ro : RoState) :
    Spec [i16, i64, i64, i64, i64, i64] [i32] :=
  fun (cid, outPtr, secPtr, secLen, saltPtr, saltLen, ()) m Q _ =>
    match cipherIdToCipher? cid with
    | none => Q (0#32, ()) m
    | some c =>
      let h := c.hash
      let maxB := match h with | .sha256 => HmacHkdf.maxMsgBytes | .sha384 => Sha512.maxMsgBytes
      if saltLen.toNat < maxB ∧ secLen.toNat < maxB then
        ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
          secBs.length = secLen.toNat ∧ saltBs.length = saltLen.toNat ∧
          (region outPtr h.digestLen ⋆ R) m ∧
          RoReadable ro secPtr secBs m ∧ RoReadable ro saltPtr saltBs m ∧
          ∀ m', (Eq ((h.hkdfExtract saltBs secBs).At outPtr) ⋆ R) m' → Q (1#32, ()) m'
      else Q (0#32, ()) m

private theorem hkdf_extract_tail_ok {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {p p_1 outPtr : BitVec 64} {hlen wlen : Nat} {prk : List UInt8}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q_st : Post [i32]} {X_st : XPost} {done_1 : Cont [i32]}
    (hprkL : prk.length = hlen) (hsum : hlen + wlen ≤ 1200)
    (hm1 : (Eq (prk.At p) ⋆ Eq ((List.replicate wlen 0).At (p + BitVec.ofNat 64 hlen)) ⋆
      (if p_1 = 0#64 then emp else cell (t := i64) p_1 (BitVec.ofNat 64 hlen)) ⋆
      region (p + BitVec.ofNat 64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
      (if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆
      region outPtr hlen ⋆ R) m1)
    (hfin : ∀ m3, (region p_1 8 ⋆ region p 1200 ⋆ (Eq (prk.At outPtr) ⋆ R)) m3 →
      done_1 (1#32, ()) m3) :
    wpRoInd ro Γ Ψ Q_st X_st
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun a0 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.var a0.fst, ()) }
          fun a1 =>
        .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
          (Arg.var a1.fst, Arg.imm 1200#64, ()) fun _ =>
        .let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var 1#64, ()) } fun r32 =>
        .jump done_1 (Arg.var r32.fst, ())) Blocks.nil)
      fun Js =>
        .let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var 1#64, Arg.imm 1#64, ()) } fun eq1 =>
        .jnz (Arg.var eq1.fst)
          (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun b0 =>
           .let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p, Arg.var b0.fst, ()) } fun b1 =>
           .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
             (Arg.var outPtr, Arg.var b1.fst, Arg.var (BitVec.ofNat 64 hlen), ()) fun _ =>
           .jump Js.fst ())
          (.jump Js.fst ())) m1 := by
  have hlen_to : (BitVec.ofNat 64 hlen).toNat = hlen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym =>
    fsteps
    ftactic =>
      refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
      dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
      refine ⟨prk, Eq ((List.replicate wlen 0).At (p + BitVec.ofNat 64 hlen)) ⋆
        (if p_1 = 0#64 then emp else cell (t := i64) p_1 (BitVec.ofNat 64 hlen)) ⋆
        region (p + BitVec.ofNat 64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
        (if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆ R,
        by rw [hlen_to]; exact hprkL,
        by rw [bv64_signExtend_zero, BitVec.add_zero, hlen_to]; fperm hm1, ?_⟩
      intro m2 hm2; rw [bv64_signExtend_zero, BitVec.add_zero] at hm2
      have hws_re : (region p 1200 ⋆ ((Eq (prk.At outPtr) ⋆ R) ⋆ region p_1 8)) m2 := by
        have h1 := bytes_At_to_region hprkL (by fperm hm2 : (Eq (prk.At p) ⋆ _) m2)
        have h2 := bytes_At_to_region (n := wlen) List.length_replicate
          (by fperm h1 : (Eq ((List.replicate wlen 0).At (p + BitVec.ofNat 64 hlen)) ⋆ _) m2)
        have h8 : (region p hlen ⋆ region (p + BitVec.ofNat 64 hlen) wlen ⋆
            region (p + BitVec.ofNat 64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
            Eq (prk.At outPtr) ⋆ R ⋆ region p_1 8) m2 := by
          by_cases hp1 : p_1 = 0#64
          · simp only [hp1, ↓reduceIte, emp_sep] at h2; subst hp1
            have := bytes_At_to_region (Int.toBytes_length 8 (0#64).toInt)
              (by fperm h2 : (bytes 0#64 (Int.toBytes 8 (0#64).toInt) ⋆ _) m2)
            fperm this
          · simp only [hp1, ↓reduceIte, emp_sep] at h2
            have := cell64_to_region_8
              (by fperm h2 : (cell (t := i64) p_1 (BitVec.ofNat 64 hlen) ⋆ _) m2)
            fperm this
        have hhw : (region p (hlen + wlen) ⋆
            (region (p + BitVec.ofNat 64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
              Eq (prk.At outPtr) ⋆ R ⋆ region p_1 8)) m2 := by
          rw [sep_region_split_eq (a := p) (n1 := hlen) (n2 := wlen) (by omega)]; fperm h8
        have h1200 : (1200 : Nat) = (hlen + wlen) + (1200 - (hlen + wlen)) := by omega
        rw [h1200, sep_region_split_eq (a := p) (by omega)]; fperm hhw
      sym =>
        fsteps
        ftactic =>
          refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
          dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
          refine ⟨_, by rw [bv64_signExtend_zero, BitVec.add_zero]; exact hws_re, fun m3 hm3 => ?_⟩
          rw [bv64_signExtend_zero, BitVec.add_zero] at hm3
          have hwz := bytes_At_to_region (n := 1200) List.length_replicate hm3
          dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1]
          exact hfin m3 (by fperm hwz)

/-- `bssl_hs_hkdf_extract` rejects invalid `cipher_id` with `0#32`, and on valid `cipher_id`
dispatches SHA-256 (`0x1301`/`0x1303`) or SHA-384 (`0x1302`), refines `Tls13Hash.hkdfExtract`,
and wipes stack `ws[1200]`. -/
public theorem bssl_hs_hkdf_extract_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hValid : Γ.Has "ks_valid_cipher" ksValidCipherSpec)
    (hExt256 : Γ.Has "hkdf_extract_sha256_bssl_outlen" (bsslHkdfExtract256RoSpec ro))
    (hExt384 : Γ.Has "bssl_hkdf_extract_sha384" (bsslHkdfExtract384RoSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslHsHkdfExtractSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_hs_hkdf_extract_body a m Q X := by
  rintro ⟨cid, outPtr, secPtr, secLen, saltPtr, saltLen, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslHsHkdfExtractSpec] at hspec; unfold Func.wpRoInd bssl_hs_hkdf_extract_body
  cases hcid : cipherIdToCipher? cid with
  | none =>
    rw [hcid] at hspec; dsimp only at hspec
    have hbad : ¬ (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) := fun hor => by
      obtain ⟨c, hc⟩ := (cipherIdToCipher?_eq_some_iff cid).mpr hor; rw [hcid] at hc; cases hc
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hbad, ↓reduceIte]
      fsteps
  | some c =>
    rw [hcid] at hspec; dsimp only at hspec
    have hgood := (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hcid⟩
    have hlen48 : (cid = 0x1302#16) ↔ c.hash = .sha384 := by
      rcases cipherIdToCipher?_cases hcid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hgood, ↓reduceIte]
      fsteps_nogrp; ftactic =>
        rename_i p bs _ hbs hdisj_ro m_all hm_all done hdone
        refine wpRoInd_zero_init_eq (by decide) hbs hm_all fun m_z hm_z => ?_
        have hws_ro : ∀ ma, Eq ((List.replicate 1200 0).At p) ma → ma.inter ro.mem = ∅ := by
          rintro ma rfl; exact bytes_inter_ro_same_len hdisj_ro (by rw [hbs, List.length_replicate])
        refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
          fun p_1 bs_1 _ hbs_1 hdisj_ro_1 m_all_1 hm_all_1 done_1 hdone_1 => ?_
        have hm1_cell : (cell (t := i64) p_1 (BitVec.ofInt 64 (Int.ofBytes bs_1)) ⋆ Eq m_z)
            m_all_1 := by
          dsimp only [bytes] at hm_all_1
          exact sep_mono (fun _ hb => by
            rw [cell_i64_eq]; unfold cell64; rw [toBytes_ofInt_ofBytes 64 8 rfl hbs_1]; exact hb)
            (by fperm hm_all_1 : (Eq (bs_1.At p_1) ⋆ Eq m_z) m_all_1)
        obtain ⟨hst_ol, hm_ol⟩ := store_cell (t := i64) 0#64 (by decide) hm1_cell
        refine ⟨hst_ol, ?_⟩
        let m_st := storeMem m_all_1 i64 p_1 0#64
        have hm_st : (Eq m_z ⋆ bytes p_1 (Int.toBytes 8 (0#64).toInt)) m_st := by
          rw [show cell (t := i64) p_1 0#64 = bytes p_1 (Int.toBytes 8 (0#64).toInt) by
            rw [cell_i64_eq]; rfl] at hm_ol; fperm hm_ol
        have hol_ro : ∀ ma, bytes p_1 (Int.toBytes 8 (0#64).toInt) ma → ma.inter ro.mem = ∅ := by
          rintro ma rfl
          exact bytes_inter_ro_same_len hdisj_ro_1 (by rw [hbs_1, Int.toBytes_length])
        have hm_ol' : (region p 1200 ⋆ Eq m ⋆ bytes p_1 (Int.toBytes 8 (0#64).toInt)) m_st := by
          have ha : (Eq ((List.replicate 1200 0).At p) ⋆
              (Eq m ⋆ bytes p_1 (Int.toBytes 8 (0#64).toInt))) m_st := by
            have := sep_mono (fun _ heq => heq ▸ hm_z) hm_st; fperm this
          have := bytes_At_to_region (n := 1200) List.length_replicate ha; fperm this
        have finish_stack : ∀ (r : BitVec 32) (m_fin : Mem 64) (P_fin : Mem 64 → Prop),
            (region p_1 8 ⋆ region p 1200 ⋆ P_fin) m_fin →
            (∀ mf, P_fin mf → Q (r, ()) mf) → done_1 (r, ()) m_fin := fun r m_fin P_fin hm_f hQf =>
          let ⟨m_r, hm_r, h_r⟩ :=
            pop_stack_1 (by fperm hm_f : (region p_1 8 ⋆ (region p 1200 ⋆ P_fin)) m_fin)
          hdone_1 (r, ()) m_fin ⟨m_r, hm_r, by
            dsimp only [wpRoInd, vals, Arg.val]
            obtain ⟨m0, hm0, hP0⟩ := pop_stack_1 h_r; exact hdone (r, ()) m_r ⟨m0, hm0, hQf m0 hP0⟩⟩
        have finish_zero : ∀ {Q_st : Post [i32]} {X_st : XPost}, Q (0#32, ()) m →
            wpRoInd ro Γ Ψ Q_st X_st
              (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                .let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm 0#32, ()) } fun a0 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p, Arg.var a0.fst, ()) } fun a1 =>
                .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                  (Arg.var a1.fst, Arg.imm 1200#64, ()) fun _ =>
                .let_ { sig := [i64], code := OpCode.trunc 64 32,
                        args := (Arg.var 0#64, ()) } fun r32 =>
                .jump done_1 (Arg.var r32.fst, ())) Blocks.nil)
              fun Js =>
                .let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var 0#64, Arg.imm 1#64, ()) } fun eq1 =>
                .jnz (Arg.var eq1.fst)
                  (.let_ { sig := [i32], code := OpCode.sext 32 64,
                           args := (Arg.imm 0#32, ()) } fun b0 =>
                   .let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p, Arg.var b0.fst, ()) } fun b1 =>
                   .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
                     (Arg.var outPtr, Arg.var b1.fst,
                      Arg.var (BitVec.ofNat 64 c.hash.digestLen), ()) fun _ =>
                   .jump Js.fst ())
                  (.jump Js.fst ())) m_st := fun {_ _} hQ0 => by
          have hreg1 := bytes_At_to_region (Int.toBytes_length 8 (0#64).toInt)
            (by fperm hm_ol' :
              (bytes p_1 (Int.toBytes 8 (0#64).toInt) ⋆ (region p 1200 ⋆ Eq m)) m_st)
          sym =>
            fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
              dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
              refine ⟨Eq m ⋆ region p_1 8,
                by rw [bv64_signExtend_zero, BitVec.add_zero]
                   exact (by fperm hreg1 : (region p 1200 ⋆ (Eq m ⋆ region p_1 8)) m_st),
                fun m3 hm3 => ?_⟩
              rw [bv64_signExtend_zero, BitVec.add_zero] at hm3
              have hwz := bytes_At_to_region (n := 1200) List.length_replicate hm3
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1]
              exact finish_stack 0#32 m3 (Eq m) (by fperm hwz) (fun _ heq => heq ▸ hQ0)
        cases hhash : c.hash with
        | sha256 =>
          have hne384 : cid ≠ 0x1302#16 := fun h => by
            have := hlen48.mp h; rw [hhash] at this; cases this
          have hne384_32 : cid.setWidth 32 ≠ 4866#32 := fun h => hne384 (by
            have := congrArg (BitVec.setWidth 16) h; simpa using this)
          simp only [hhash, Tls13Hash.digestLen] at hspec finish_zero
          sym =>
            fsteps; ftactic =>
              by_cases hok :
                  saltLen.toNat < HmacHkdf.maxMsgBytes ∧ secLen.toNat < HmacHkdf.maxMsgBytes
              · rw [ite_eq_left hok] at hspec
                rcases hspec with ⟨secBs, saltBs, R, hsecL, hsaltL, hmR, hrSec, hrSalt, hQ⟩
                have hrSec2 := roReadable_sep_extend
                  (roReadable_sep_extend hrSec hm_z hws_ro) hm_st hol_ro
                have hrSalt2 := roReadable_sep_extend
                  (roReadable_sep_extend hrSalt hm_z hws_ro) hm_st hol_ro
                rw [sep_region_split_eq (a := p) (n1 := 608) (n2 := 592) (by decide)] at hm_ol'
                have hm2 : (region p 608 ⋆ region (p + 608#64) 592 ⋆ (region outPtr 32 ⋆ R) ⋆
                    bytes p_1 (Int.toBytes 8 (0#64).toInt)) m_st := by
                  have := sep_mono (fun _ heq => heq ▸ hmR)
                    (by fperm hm_ol' : (Eq m ⋆ (region p 608 ⋆ region (p + 608#64) 592 ⋆
                      bytes p_1 (Int.toBytes 8 (0#64).toInt))) m_st)
                  fperm this
                have hm_pre : (region p HmacHkdf.hkdfExtractOutlenWsBytes ⋆
                    (if p_1 = 0#64 then emp else region p_1 8) ⋆
                    (region (p + 608#64) 592 ⋆
                      (if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆
                      region outPtr 32 ⋆ R)) m_st := by
                  by_cases hp1 : p_1 = 0#64
                  · simp only [hp1, ↓reduceIte]; subst hp1; fperm hm2
                  · simp only [hp1, ↓reduceIte, sep_emp]
                    have hreg1 := bytes_At_to_region (Int.toBytes_length 8 (0#64).toInt)
                      (by fperm hm2 : (bytes p_1 (Int.toBytes 8 (0#64).toInt) ⋆
                        (region p 608 ⋆ region (p + 608#64) 592 ⋆ region outPtr 32 ⋆ R)) m_st)
                    fperm hreg1
                refine FC.Head.head_wpRoInd_call rfl (hExt256 _ _ _ _ ?_)
                dsimp only [bsslHkdfExtract256RoSpec, vals, Arg.val]; rw [ite_eq_left hok]
                refine ⟨secBs, saltBs, _, hsecL.symm, hsaltL.symm, by rw [add_sext0]; exact hm_pre,
                  hrSec2, hrSalt2, fun m1 hm1 => ?_⟩
                rw [add_sext0] at hm1; apply hJ
                exact hkdf_extract_tail_ok hMemcpy hMemzero (hlen := 32) (wlen := 576)
                  (Tls13Hash.hkdfExtract_length .sha256 saltBs secBs) (by decide) (by fperm hm1)
                  (fun m3 hm3 => finish_stack 1#32 m3 _ hm3 hQ)
              · rw [ite_eq_right hok] at hspec
                refine FC.Head.head_wpRoInd_call rfl (hExt256 _ _ _ _ ?_)
                dsimp only [bsslHkdfExtract256RoSpec, vals, Arg.val]; rw [ite_eq_right hok]
                apply hJ; exact finish_zero hspec
        | sha384 =>
          have heq384 : cid = 0x1302#16 := hlen48.mpr hhash; subst heq384
          simp only [hhash, Tls13Hash.digestLen] at hspec finish_zero
          sym =>
            fsteps; ftactic =>
              by_cases hok : saltLen.toNat < Sha512.maxMsgBytes ∧ secLen.toNat < Sha512.maxMsgBytes
              · rw [ite_eq_left hok] at hspec
                rcases hspec with ⟨secBs, saltBs, R, hsecL, hsaltL, hmR, hrSec, hrSalt, hQ⟩
                have hrSec2 := roReadable_sep_extend
                  (roReadable_sep_extend hrSec hm_z hws_ro) hm_st hol_ro
                have hrSalt2 := roReadable_sep_extend
                  (roReadable_sep_extend hrSalt hm_z hws_ro) hm_st hol_ro
                have hm2 : (region p 1200 ⋆ (region outPtr 48 ⋆ R) ⋆
                    bytes p_1 (Int.toBytes 8 (0#64).toInt)) m_st := by
                  have := sep_mono (fun _ heq => heq ▸ hmR)
                    (by fperm hm_ol' : (Eq m ⋆ (region p 1200 ⋆
                      bytes p_1 (Int.toBytes 8 (0#64).toInt))) m_st)
                  fperm this
                have hm_pre : (region p (48 + Sha384.hmacSha384WorkBytes) ⋆
                    (if p_1 = 0#64 then emp else region p_1 8) ⋆
                    ((if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆
                      region outPtr 48 ⋆ R)) m_st := by
                  by_cases hp1 : p_1 = 0#64
                  · simp only [hp1, ↓reduceIte]; subst hp1; fperm hm2
                  · simp only [hp1, ↓reduceIte]
                    have hreg1 := bytes_At_to_region (Int.toBytes_length 8 (0#64).toInt)
                      (by fperm hm2 : (bytes p_1 (Int.toBytes 8 (0#64).toInt) ⋆
                        (region p 1200 ⋆ region outPtr 48 ⋆ R)) m_st)
                    fperm hreg1
                refine FC.Head.head_wpRoInd_call rfl (hExt384 _ _ _ _ ?_)
                dsimp only [bsslHkdfExtract384RoSpec, vals, Arg.val]; rw [ite_eq_left hok]
                refine ⟨secBs, saltBs, _, hsecL, hsaltL, by rw [add_sext0]; exact hm_pre,
                  hrSec2, hrSalt2, fun m1 hm1 => ?_⟩
                rw [add_sext0] at hm1; apply hJ
                have hm1' : (Eq ((Tls13Hash.sha384.hkdfExtract saltBs secBs).At p) ⋆
                    Eq ((List.replicate 1152 0).At (p + BitVec.ofNat 64 48)) ⋆
                    (if p_1 = 0#64 then emp else cell (t := i64) p_1 (BitVec.ofNat 64 48)) ⋆
                    region (p + BitVec.ofNat 64 (48 + 1152)) (1200 - (48 + 1152)) ⋆
                    (if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆
                    region outPtr 48 ⋆ R) m1 := by
                  rw [show (1200 - (48 + 1152) : Nat) = 0 from rfl, region_zero, sep_emp]
                  fperm hm1
                exact hkdf_extract_tail_ok hMemcpy hMemzero (hlen := 48) (wlen := 1152)
                  (Tls13Hash.hkdfExtract_length .sha384 saltBs secBs) (by decide) hm1'
                  (fun m3 hm3 => finish_stack 1#32 m3 _ hm3 hQ)
              · rw [ite_eq_right hok] at hspec
                refine FC.Head.head_wpRoInd_call rfl (hExt384 _ _ _ _ ?_)
                dsimp only [bsslHkdfExtract384RoSpec, vals, Arg.val]; rw [ite_eq_right hok]
                apply hJ; exact finish_zero hspec

private theorem wpRoInd_ivec3_expand (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hExpand : Γ.Has "bssl_tls13_hkdf_expand_label" (bsslTls13HkdfExpandLabelSpec ro))
    {h : Tls13Hash} {outPtr outLen mdPtr secPtr secLen lblPtr lblLen hshPtr hshLen : BitVec 64}
    {secBs lblBs hshBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hmd : ro.addr (match h with | .sha256 => "k_evp_sha256__ro_bytes"
                                 | .sha384 => "k_evp_sha384__ro_bytes") = some mdPtr)
    (hsecL : secBs.length = secLen.toNat) (hlblL : lblBs.length = lblLen.toNat)
    (hhshL : hshBs.length = hshLen.toNat) (hmR : (region outPtr outLen.toNat ⋆ R) m)
    (hrSec : RoReadable ro secPtr secBs m) (hrLbl : RoReadable ro lblPtr lblBs m)
    (hrHsh : RoReadable ro hshPtr hshBs m)
    (hpost :
      if outLen.toNat ≤ 255 * h.digestLen ∧ lblBs.length ≤ 249 ∧ hshBs.length ≤ 255 ∧
         (outLen = 0#64 ∨ outPtr ≠ 0#64) ∧ (secBs.length = 0 ∨ secPtr ≠ 0#64) ∧
         (lblBs.length = 0 ∨ lblPtr ≠ 0#64) ∧ (hshBs.length = 0 ∨ hshPtr ≠ 0#64) then
        ∀ m', (Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At outPtr) ⋆ R) m' →
          Q (1#32, ()) m'
      else Q (0#32, ()) m) :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun p1 d1 =>
        .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p1, Arg.imm 8#64, ()) } fun a10 =>
            .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a10.fst)
              (.store (t := i64) (Arg.var secPtr) (Arg.var p1)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p1, Arg.imm 8#64, ()) } fun a1 =>
                  .store (t := i64) (Arg.var secLen) (Arg.var a1.fst)
                    (.stackalloc 16 8 (ts := [i32]) (fun p2 d2 =>
                      .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p2)
                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var p2, Arg.imm 8#64, ()) } fun a20 =>
                          .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a20.fst)
                            (.store (t := i64) (Arg.var lblPtr) (Arg.var p2)
                              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var p2, Arg.imm 8#64, ()) } fun a2 =>
                                .store (t := i64) (Arg.var lblLen) (Arg.var a2.fst)
                                  (.stackalloc 16 8 (ts := [i32]) (fun p3 d3 =>
                                    .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p3)
                                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                               args := (Arg.var p3, Arg.imm 8#64, ()) } fun a30 =>
                                        .store (t := i64) (Arg.imm (0#64 : Val i64))
                                          (Arg.var a30.fst)
                                          (.store (t := i64) (Arg.var hshPtr) (Arg.var p3)
                                            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                     args := (Arg.var p3, Arg.imm 8#64, ()) }
                                              fun a3 =>
                                              .store (t := i64) (Arg.var hshLen) (Arg.var a3.fst)
                                                (.call "bssl_tls13_hkdf_expand_label"
                                                  (as := [i64, i64, i64, i64, i64, i64])
                                                  (bs := [i32])
                                                  (Arg.var outPtr, Arg.var outLen, Arg.var mdPtr,
                                                   Arg.var p1, Arg.var p2, Arg.var p3, ())
                                                  (fun r => .jump d3 (Arg.var r.fst, ())))))))
                                    (fun r => .jump d2 (Arg.var r.fst, ())))))))
                      (fun r => .jump d1 (Arg.var r.fst, ())))))))
        (fun r => .ret (Arg.var r.fst, ()))) m := by
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p1 bs1 _ hbs1 hro1 m1 hm1 d1 hd1 =>
      wpRoInd_store_ivec hbs1 hm1 hro1 fun m1' hm1' hro1' => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p2 bs2 _ hbs2 hro2 m2 hm2 d2 hd2 =>
      wpRoInd_store_ivec hbs2 hm2 hro2 fun m2' hm2' hro2' => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p3 bs3 _ hbs3 hro3 m3 hm3 d3 hd3 =>
      wpRoInd_store_ivec hbs3 hm3 hro3 fun m3' hm3' hro3' => ?_
  let sV : CRYPTO_IVEC := { «in» := secPtr, len := secLen }
  let lV : CRYPTO_IVEC := { «in» := lblPtr, len := lblLen }
  let hV : CRYPTO_IVEC := { «in» := hshPtr, len := hshLen }
  have hm_all3 : (Eq (sV.At p1) ⋆ Eq (lV.At p2) ⋆ Eq (hV.At p3) ⋆ Eq m) m3' := by
    have h21 : ((Eq m ⋆ Eq (sV.At p1)) ⋆ Eq (lV.At p2)) m2' :=
      sep_mono (fun _ heq => heq ▸ hm1') hm2'
    have h32 : (((Eq m ⋆ Eq (sV.At p1)) ⋆ Eq (lV.At p2)) ⋆ Eq (hV.At p3)) m3' :=
      sep_mono (fun _ heq => heq ▸ h21) hm3'
    fperm h32
  have hm_call : (Eq (sV.At p1) ⋆ Eq (lV.At p2) ⋆ Eq (hV.At p3) ⋆
      region outPtr outLen.toNat ⋆ R) m3' := by
    have := sep_mono (fun _ heq => heq ▸ hmR)
      (by fperm hm_all3 : (Eq m ⋆ (Eq (sV.At p1) ⋆ Eq (lV.At p2) ⋆ Eq (hV.At p3))) m3')
    fperm this
  have hrS3 := roReadable_sep_extend
    (roReadable_sep_extend (roReadable_sep_extend hrSec hm1' hro1') hm2' hro2') hm3' hro3'
  have hrL3 := roReadable_sep_extend
    (roReadable_sep_extend (roReadable_sep_extend hrLbl hm1' hro1') hm2' hro2') hm3' hro3'
  have hrH3 := roReadable_sep_extend
    (roReadable_sep_extend (roReadable_sep_extend hrHsh hm1' hro1') hm2' hro2') hm3' hro3'
  have pop3 : ∀ (r : BitVec 32) (m_out : Mem 64) (P_fin : Mem 64 → Prop),
      (Eq (sV.At p1) ⋆ Eq (lV.At p2) ⋆ Eq (hV.At p3) ⋆ P_fin) m_out →
      (∀ mf, P_fin mf → Q (r, ()) mf) → d3 (r, ()) m_out := fun r m_out P_fin hm_out hQf => by
    have hr1 := bytes_At_to_region (CRYPTO_IVEC.toBytes_length sV)
      (by fperm hm_out : (Eq (sV.At p1) ⋆ (Eq (lV.At p2) ⋆ Eq (hV.At p3) ⋆ P_fin)) m_out)
    have hr2 := bytes_At_to_region (CRYPTO_IVEC.toBytes_length lV)
      (by fperm hr1 : (Eq (lV.At p2) ⋆ _) m_out)
    have hr3 := bytes_At_to_region (CRYPTO_IVEC.toBytes_length hV)
      (by fperm hr2 : (Eq (hV.At p3) ⋆ _) m_out)
    obtain ⟨mf3, hmf3, hR3⟩ := pop_stack_1
      (by fperm hr3 : (region p3 16 ⋆ (region p2 16 ⋆ (region p1 16 ⋆ P_fin))) m_out)
    obtain ⟨mf2, hmf2, hR2⟩ := pop_stack_1 hR3; obtain ⟨mf1, hmf1, hR1⟩ := pop_stack_1 hR2
    exact hd3 (r, ()) m_out ⟨mf3, hmf3, by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hd2 (r, ()) mf3 ⟨mf2, hmf2, by
        dsimp only [wpRoInd, vals, Arg.val]; exact hd1 (r, ()) mf2 ⟨mf1, hmf1, hQf mf1 hR1⟩⟩⟩
  refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
  dsimp only [bsslTls13HkdfExpandLabelSpec, vals, Arg.val]
  refine ⟨h, sV, lV, hV, secBs, lblBs, hshBs, R, hmd, hsecL, hlblL, hhshL, hm_call,
    hrS3, hrL3, hrH3, ?_⟩
  by_cases hcond : outLen.toNat ≤ 255 * h.digestLen ∧ lblBs.length ≤ 249 ∧ hshBs.length ≤ 255 ∧
      (outLen = 0#64 ∨ outPtr ≠ 0#64) ∧ (secBs.length = 0 ∨ secPtr ≠ 0#64) ∧
      (lblBs.length = 0 ∨ lblPtr ≠ 0#64) ∧ (hshBs.length = 0 ∨ hshPtr ≠ 0#64)
  · rw [ite_eq_left hcond] at hpost ⊢
    exact fun m' hm' => pop3 1#32 m'
      (Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At outPtr) ⋆ R)
      (by fperm hm') hpost
  · rw [ite_eq_right hcond] at hpost ⊢
    exact pop3 0#32 m3' (Eq m) hm_all3 (fun _ heq => heq ▸ hpost)

/-- Refinement spec for `bssl_hs_derive_secret`: rejects invalid `cipher_id` with `0#32`, and on
valid `cipher_id` refines `Tls13.deriveSecret`. -/
@[expose] public def bsslHsDeriveSecretSpec (ro : RoState) :
    Spec [i16, i64, i64, i64, i64, i64] [i32] :=
  fun (cid, outPtr, secPtr, lblPtr, lblLen, hshPtr, ()) m Q _ =>
    match cipherIdToCipher? cid with
    | none => Q (0#32, ()) m
    | some c =>
      let h := c.hash
      ∃ (secBs lblBs hshBs : List UInt8) (R : Mem 64 → Prop),
        secBs.length = h.digestLen ∧ lblBs.length = lblLen.toNat ∧ hshBs.length = h.digestLen ∧
        (region outPtr h.digestLen ⋆ R) m ∧
        RoReadable ro secPtr secBs m ∧ RoReadable ro lblPtr lblBs m ∧
        RoReadable ro hshPtr hshBs m ∧
        if lblBs.length ≤ 249 ∧ outPtr ≠ 0#64 ∧ secPtr ≠ 0#64 ∧
           (lblBs.length = 0 ∨ lblPtr ≠ 0#64) ∧ hshPtr ≠ 0#64 then
          ∀ m', (Eq ((Tls13.deriveSecret h secBs lblBs hshBs).At outPtr) ⋆ R) m' → Q (1#32, ()) m'
        else Q (0#32, ()) m

public theorem bssl_hs_derive_secret_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hValid : Γ.Has "ks_valid_cipher" ksValidCipherSpec)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hExpand : Γ.Has "bssl_tls13_hkdf_expand_label" (bsslTls13HkdfExpandLabelSpec ro)) :
    ∀ a m Q X, bsslHsDeriveSecretSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_hs_derive_secret_body a m Q X := by
  rintro ⟨cid, outPtr, secPtr, lblPtr, lblLen, hshPtr, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslHsDeriveSecretSpec] at hspec; unfold Func.wpRoInd bssl_hs_derive_secret_body
  cases hcid : cipherIdToCipher? cid with
  | none =>
    rw [hcid] at hspec; dsimp only at hspec
    have hbad : ¬ (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) := fun hor => by
      obtain ⟨c, hc⟩ := (cipherIdToCipher?_eq_some_iff cid).mpr hor; rw [hcid] at hc; cases hc
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hbad, ↓reduceIte]
      fsteps
  | some c =>
    rw [hcid] at hspec; dsimp only at hspec
    rcases hspec with ⟨secBs, lblBs, hshBs, R, hsecL, hlblL, hhshL, hmR, hrSec, hrLbl, hrHsh, hpost⟩
    have hgood := (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hcid⟩
    have hlen48 : (cid = 0x1302#16) ↔ c.hash = .sha384 := by
      rcases cipherIdToCipher?_cases hcid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hto : (BitVec.ofNat 64 c.hash.digestLen).toNat = c.hash.digestLen := by
      rw [BitVec.toNat_ofNat]; cases c.hash <;> decide
    have hpost_exp :
        if (BitVec.ofNat 64 c.hash.digestLen).toNat ≤ 255 * c.hash.digestLen ∧
           lblBs.length ≤ 249 ∧ hshBs.length ≤ 255 ∧
           (BitVec.ofNat 64 c.hash.digestLen = 0#64 ∨ outPtr ≠ 0#64) ∧
           (secBs.length = 0 ∨ secPtr ≠ 0#64) ∧ (lblBs.length = 0 ∨ lblPtr ≠ 0#64) ∧
           (hshBs.length = 0 ∨ hshPtr ≠ 0#64) then
          ∀ m', (Eq ((Tls13.hkdfExpandLabel c.hash secBs lblBs hshBs
            (BitVec.ofNat 64 c.hash.digestLen).toNat).At outPtr) ⋆ R) m' → Q (1#32, ()) m'
        else Q (0#32, ()) m := by
      have hle255 : (BitVec.ofNat 64 c.hash.digestLen).toNat ≤ 255 * c.hash.digestLen := by
        rw [hto]; cases c.hash <;> decide
      have hhsh255 : hshBs.length ≤ 255 := by rw [hhshL]; cases c.hash <;> decide
      have hnz_hl : BitVec.ofNat 64 c.hash.digestLen ≠ 0#64 := by cases c.hash <;> decide
      have hsec_nz : secBs.length ≠ 0 := by rw [hsecL]; cases c.hash <;> decide
      have hhsh_nz : hshBs.length ≠ 0 := by rw [hhshL]; cases c.hash <;> decide
      by_cases hc0 : lblBs.length ≤ 249 ∧ outPtr ≠ 0#64 ∧ secPtr ≠ 0#64 ∧
          (lblBs.length = 0 ∨ lblPtr ≠ 0#64) ∧ hshPtr ≠ 0#64
      · rw [ite_eq_left hc0] at hpost
        rw [ite_eq_left ⟨hle255, hc0.1, hhsh255, Or.inr hc0.2.1, Or.inr hc0.2.2.1,
          hc0.2.2.2.1, Or.inr hc0.2.2.2.2⟩, hto]; exact hpost
      · rw [ite_eq_right hc0] at hpost
        rw [ite_eq_right fun ⟨_, h1, _, h2, h3, h4, h5⟩ =>
          hc0 ⟨h1, h2.resolve_left hnz_hl, h3.resolve_left hsec_nz, h4, h5.resolve_left hhsh_nz⟩]
        exact hpost
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hgood, ↓reduceIte]
      ftactic =>
        cases hhash : c.hash with
        | sha256 =>
          have hne384 : cid ≠ 0x1302#16 := fun h => by
            have := hlen48.mp h; rw [hhash] at this; cases this
          have hne384_32 : cid.setWidth 32 ≠ 4866#32 := fun h => hne384 (by
            have := congrArg (BitVec.setWidth 16) h; simpa using this)
          sym =>
            fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hSha256 _ _ _ _ fun mdPtr hmd => ?_)
              dsimp only [wpRoInd, vals, Arg.val]; apply hJ
              refine FC.Head.wpRoInd_unroll_group fun _ hJ_h => ?_
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
                lift1, lift2, liftCmp, CmpOp.evalBits]
              refine ⟨fun hc => absurd (beq_iff_eq.mp hc) hne384_32, fun _ => hJ_h _ _ ?_⟩
              exact wpRoInd_ivec3_expand ro Γ Ψ hExpand (h := .sha256) (outLen := 32#64)
                (secLen := 32#64) (hshLen := 32#64) hmd
                (by simpa [hhash, Tls13Hash.digestLen] using hsecL) hlblL
                (by simpa [hhash, Tls13Hash.digestLen] using hhshL)
                (by simpa [hhash, Tls13Hash.digestLen] using hmR) hrSec hrLbl hrHsh
                (by simpa [hhash, Tls13Hash.digestLen] using hpost_exp)
        | sha384 =>
          have heq384 : cid = 0x1302#16 := hlen48.mpr hhash; subst heq384
          sym =>
            fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hSha384 _ _ _ _ fun mdPtr hmd => ?_)
              dsimp only [wpRoInd, vals, Arg.val]; apply hJ
              refine FC.Head.wpRoInd_unroll_group fun _ hJ_h => ?_
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
                lift1, lift2, liftCmp, CmpOp.evalBits]
              refine ⟨fun _ => hJ_h _ _ ?_, fun hc => by simp at hc⟩
              exact wpRoInd_ivec3_expand ro Γ Ψ hExpand (h := .sha384) (outLen := 48#64)
                (secLen := 48#64) (hshLen := 48#64) hmd
                (by simpa [hhash, Tls13Hash.digestLen] using hsecL) hlblL
                (by simpa [hhash, Tls13Hash.digestLen] using hhshL)
                (by simpa [hhash, Tls13Hash.digestLen] using hmR) hrSec hrLbl hrHsh
                (by simpa [hhash, Tls13Hash.digestLen] using hpost_exp)

/-- Refinement spec for `bssl_hs_expand_empty`: rejects invalid `cipher_id` with `0#32`, and on
valid `cipher_id` refines `Tls13.hkdfExpandLabel c.hash secBs lblBs [] outLen.toNat`. -/
@[expose] public def bsslHsExpandEmptySpec (ro : RoState) :
    Spec [i16, i64, i64, i64, i64, i64] [i32] :=
  fun (cid, outPtr, outLen, secPtr, lblPtr, lblLen, ()) m Q _ =>
    match cipherIdToCipher? cid with
    | none => Q (0#32, ()) m
    | some c =>
      let h := c.hash
      ∃ (secBs lblBs : List UInt8) (R : Mem 64 → Prop),
        secBs.length = h.digestLen ∧ lblBs.length = lblLen.toNat ∧
        (region outPtr outLen.toNat ⋆ R) m ∧
        RoReadable ro secPtr secBs m ∧ RoReadable ro lblPtr lblBs m ∧
        if outLen.toNat ≤ 255 * h.digestLen ∧ lblBs.length ≤ 249 ∧
           (outLen = 0#64 ∨ outPtr ≠ 0#64) ∧ secPtr ≠ 0#64 ∧
           (lblBs.length = 0 ∨ lblPtr ≠ 0#64) then
          ∀ m', (Eq ((Tls13.hkdfExpandLabel h secBs lblBs [] outLen.toNat).At outPtr) ⋆ R) m' →
            Q (1#32, ()) m'
        else Q (0#32, ()) m

public theorem bssl_hs_expand_empty_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hValid : Γ.Has "ks_valid_cipher" ksValidCipherSpec)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hExpand : Γ.Has "bssl_tls13_hkdf_expand_label" (bsslTls13HkdfExpandLabelSpec ro)) :
    ∀ a m Q X, bsslHsExpandEmptySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_hs_expand_empty_body a m Q X := by
  rintro ⟨cid, outPtr, outLen, secPtr, lblPtr, lblLen, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslHsExpandEmptySpec] at hspec; unfold Func.wpRoInd bssl_hs_expand_empty_body
  cases hcid : cipherIdToCipher? cid with
  | none =>
    rw [hcid] at hspec; dsimp only at hspec
    have hbad : ¬ (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) := fun hor => by
      obtain ⟨c, hc⟩ := (cipherIdToCipher?_eq_some_iff cid).mpr hor; rw [hcid] at hc; cases hc
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hbad, ↓reduceIte]
      fsteps
  | some c =>
    rw [hcid] at hspec; dsimp only at hspec
    rcases hspec with ⟨secBs, lblBs, R, hsecL, hlblL, hmR, hrSec, hrLbl, hpost⟩
    have hgood := (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hcid⟩
    have hlen48 : (cid = 0x1302#16) ↔ c.hash = .sha384 := by
      rcases cipherIdToCipher?_cases hcid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hpost_exp :
        if outLen.toNat ≤ 255 * c.hash.digestLen ∧ lblBs.length ≤ 249 ∧
           ([] : List UInt8).length ≤ 255 ∧ (outLen = 0#64 ∨ outPtr ≠ 0#64) ∧
           (secBs.length = 0 ∨ secPtr ≠ 0#64) ∧ (lblBs.length = 0 ∨ lblPtr ≠ 0#64) ∧
           (([] : List UInt8).length = 0 ∨ secPtr ≠ 0#64) then
          ∀ m', (Eq ((Tls13.hkdfExpandLabel c.hash secBs lblBs [] outLen.toNat).At outPtr) ⋆ R) m' →
            Q (1#32, ()) m'
        else Q (0#32, ()) m := by
      have hsec_nz : secBs.length ≠ 0 := by rw [hsecL]; cases c.hash <;> decide
      by_cases hc0 : outLen.toNat ≤ 255 * c.hash.digestLen ∧ lblBs.length ≤ 249 ∧
          (outLen = 0#64 ∨ outPtr ≠ 0#64) ∧ secPtr ≠ 0#64 ∧ (lblBs.length = 0 ∨ lblPtr ≠ 0#64)
      · rw [ite_eq_left hc0] at hpost
        rw [ite_eq_left ⟨hc0.1, hc0.2.1, by decide, hc0.2.2.1, Or.inr hc0.2.2.2.1,
          hc0.2.2.2.2, Or.inl rfl⟩]; exact hpost
      · rw [ite_eq_right hc0] at hpost
        rw [ite_eq_right fun ⟨h1, h2, _, h3, h4, h5, _⟩ =>
          hc0 ⟨h1, h2, h3, h4.resolve_left hsec_nz, h5⟩]; exact hpost
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hgood, ↓reduceIte]
      ftactic =>
        cases hhash : c.hash with
        | sha256 =>
          have hne384 : cid ≠ 0x1302#16 := fun h => by
            have := hlen48.mp h; rw [hhash] at this; cases this
          have hne384_32 : cid.setWidth 32 ≠ 4866#32 := fun h => hne384 (by
            have := congrArg (BitVec.setWidth 16) h; simpa using this)
          sym =>
            fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hSha256 _ _ _ _ fun mdPtr hmd => ?_)
              dsimp only [wpRoInd, vals, Arg.val]; apply hJ
              refine FC.Head.wpRoInd_unroll_group fun _ hJ_h => ?_
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
                lift1, lift2, liftCmp, CmpOp.evalBits]
              refine ⟨fun hc => absurd (beq_iff_eq.mp hc) hne384_32, fun _ => hJ_h _ _ ?_⟩
              exact wpRoInd_ivec3_expand ro Γ Ψ hExpand (h := .sha256) (outLen := outLen)
                (secLen := 32#64) (hshPtr := secPtr) (hshLen := 0#64) hmd
                (by simpa [hhash, Tls13Hash.digestLen] using hsecL) hlblL rfl hmR
                hrSec hrLbl (roReadable_nil ro secPtr m)
                (by simpa [hhash, Tls13Hash.digestLen] using hpost_exp)
        | sha384 =>
          have heq384 : cid = 0x1302#16 := hlen48.mpr hhash; subst heq384
          sym =>
            fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hSha384 _ _ _ _ fun mdPtr hmd => ?_)
              dsimp only [wpRoInd, vals, Arg.val]; apply hJ
              refine FC.Head.wpRoInd_unroll_group fun _ hJ_h => ?_
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
                lift1, lift2, liftCmp, CmpOp.evalBits]
              refine ⟨fun _ => hJ_h _ _ ?_, fun hc => by simp at hc⟩
              exact wpRoInd_ivec3_expand ro Γ Ψ hExpand (h := .sha384) (outLen := outLen)
                (secLen := 48#64) (hshPtr := secPtr) (hshLen := 0#64) hmd
                (by simpa [hhash, Tls13Hash.digestLen] using hsecL) hlblL rfl hmR
                hrSec hrLbl (roReadable_nil ro secPtr m)
                (by simpa [hhash, Tls13Hash.digestLen] using hpost_exp)

/-! ## 2. `SSL_HANDSHAKE` Framing & Key Schedule Progression (`init`, `advance`, `set_tk`) -/

public theorem mem0_of_region0 {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region 0#64 1 ⋆ R) m) : (0#64 : BitVec 64) ∈ m := by
  obtain ⟨m1, _, hu, _, ⟨bs0, hl0, rfl⟩, _⟩ := sep_iff.mp hm
  have h0 : (0#64 : BitVec 64) ∈ bs0.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩
  exact hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl h0)

public theorem stackalloc_ne_null_of_mem0 {m m_all : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (h0 : (0#64 : BitVec 64) ∈ m) (hpos : 0 < bs.length) (hm : (Eq m ⋆ bytes p bs) m_all) :
    p ≠ 0#64 := by
  intro hp; subst hp
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp hm; subst h1 h2
  have hmem : (0#64 : BitVec 64) ∈ bs.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, hpos, by simp⟩
  exact mem_inter_empty_iff.mp hd 0#64 h0 hmem

public theorem hs_field_ne_null {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R) m) {off : Nat} (hoff : off < 2752) :
    hsPtr + BitVec.ofNat 64 off ≠ 0#64 := by
  intro heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ :=
    sep_iff.mp (by fperm hm : (Eq (hs.At hsPtr) ⋆ (region 0#64 1 ⋆ R)) m)
  have hmem1 : (0#64 : BitVec 64) ∈ m1 := by
    rw [← h1, ← heq, mem_At_iff]
    exact ⟨off, by rw [SSL_HANDSHAKE.toBytes_length]; exact hoff, rfl⟩
  exact mem_inter_empty_iff.mp hd 0#64 hmem1 (mem0_of_region0 h2)

/-- Frame predicate around a `n`-byte field at offset `off` inside `SSL_HANDSHAKE` at `hsPtr`. -/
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
    (hslice : (hs.toBytes.drop off).take 48 = c0ArrBytes arr) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (region (hsPtr + BitVec.ofNat 64 off) k ⋆
      (Eq (((c0ArrBytes arr).drop k).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) ⋆
        hsFieldFrame hs hsPtr off 48 R)) m := by
  have hf := hs_focus_field hfit hslice hm
  have hlen : (c0ArrBytes arr).length = 48 := c0ArrBytes_length arr
  have hsp : c0ArrBytes arr = (c0ArrBytes arr).take k ++ (c0ArrBytes arr).drop k :=
    (List.take_append_drop k _).symm
  have htkL : ((c0ArrBytes arr).take k).length = k := List.length_take_of_le (by omega)
  have htot : ((c0ArrBytes arr).take k).length + ((c0ArrBytes arr).drop k).length ≤ 2 ^ 64 := by
    rw [htkL, List.length_drop, hlen]; omega
  rw [hsp, Mem.At_append_sep _ _ _ htot, htkL] at hf
  exact bytes_At_to_region htkL (by fperm hf)

public theorem hs_repack_prefix48 {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off k : Nat}
    {arr : C0Arr (BitVec 8) 48} {v : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hv : v.length = k) (hk : k ≤ 48) (hfit : off + 48 ≤ 2752)
    (hset : hs.toBytes.take off ++ c0ArrBytes (c0ArrSetPrefix arr v) ++
      hs.toBytes.drop (off + 48) = hs'.toBytes)
    (hm : (Eq (v.At (hsPtr + BitVec.ofNat 64 off)) ⋆
      (Eq (((c0ArrBytes arr).drop k).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) ⋆
        hsFieldFrame hs hsPtr off 48 R)) m) :
    (Eq (hs'.At hsPtr) ⋆ R) m := by
  have hlen : (c0ArrBytes arr).length = 48 := c0ArrBytes_length arr
  have hfull : (Eq ((c0ArrBytes (c0ArrSetPrefix arr v)).At (hsPtr + BitVec.ofNat 64 off)) ⋆
      hsFieldFrame hs hsPtr off 48 R) m := by
    rw [c0ArrBytes_setPrefix arr v (by omega), hv,
      Mem.At_append_sep _ _ _ (by rw [hv, List.length_drop, hlen]; omega), hv]
    fperm hm
  exact hs_repack_field (c0ArrBytes_length _) hfit hset hfull

public theorem hs_roReadable_prefix48 {ro : RoState} {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    {off k : Nat} {arr : C0Arr (BitVec 8) 48} {R : Mem 64 → Prop} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hfit : off + 48 ≤ 2752)
    (hslice : (hs.toBytes.drop off).take 48 = c0ArrBytes arr) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    RoReadable ro (hsPtr + BitVec.ofNat 64 off) ((c0ArrBytes arr).take k) m := by
  have hf := hs_focus_field hfit hslice hm
  exact roReadable_take k (by rw [c0ArrBytes_length]; decide) (roReadable_of_mem hdisj hf)

public theorem region_ne_null_of_mem0 {m m_cur : Mem 64} {p : BitVec 64} {n : Nat}
    (h0 : (0#64 : BitVec 64) ∈ m) (hpos : 0 < n) (hm : (region p n ⋆ Eq m) m_cur) :
    p ≠ 0#64 := by
  intro hp; subst hp
  obtain ⟨m1, m2, _, hd, ⟨bs, hl, rfl⟩, rfl⟩ := sep_iff.mp hm
  have hmem : (0#64 : BitVec 64) ∈ bs.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩
  exact mem_inter_empty_iff.mp hd 0#64 hmem h0

public theorem region_inter_ro_of_mem_disj {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {m roMem : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (region p n ⋆ R) m) :
    ∀ ma, region p n ma → ma.inter roMem = ∅ := by
  obtain ⟨m1, m2, hu, _, ⟨bs0, hl0, rfl⟩, _⟩ := sep_iff.mp hm
  have h1 : (bs0.At p).inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hk))
  rintro ma ⟨bs1, hl1, rfl⟩
  exact bytes_inter_ro_same_len h1 (by omega)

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

public theorem focus_stack4 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p1 p2 p3 p4 : BitVec 64} {sz1 sz2 sz3 sz4 : Nat}
    {e : Expr Val Cont rs} {m_c : Mem 64}
    (h : ∀ (q1 q2 q3 q4 : BitVec 64) (mc : Mem 64),
      q1 = p1 → q2 = p2 → q3 = p3 → q4 = p4 → mc = m_c →
      wpRoInd ro Γ Ψ
        (fun r mo => ∃ mf, (Eq mf ⋆ region q4 sz4) mo ∧
          (fun r mo => ∃ mf, (Eq mf ⋆ region q3 sz3) mo ∧
            (fun r mo => ∃ mf, (Eq mf ⋆ region q2 sz2) mo ∧
              (fun r mo => ∃ mf, (Eq mf ⋆ region q1 sz1) mo ∧ Q r mf) r mf) r mf) r mf)
        (fun g cs xs =>
          (fun g cs xs =>
            (fun g cs xs =>
              (fun g cs xs => X g cs xs ⋆ region q1 sz1) g cs xs ⋆ region q2 sz2)
            g cs xs ⋆ region q3 sz3) g cs xs ⋆ region q4 sz4)
        e mc) :
    wpRoInd ro Γ Ψ
      (fun r mo => ∃ mf, (Eq mf ⋆ region p4 sz4) mo ∧
        (fun r mo => ∃ mf, (Eq mf ⋆ region p3 sz3) mo ∧
          (fun r mo => ∃ mf, (Eq mf ⋆ region p2 sz2) mo ∧
            (fun r mo => ∃ mf, (Eq mf ⋆ region p1 sz1) mo ∧ Q r mf) r mf) r mf) r mf)
      (fun g cs xs =>
        (fun g cs xs =>
          (fun g cs xs =>
            (fun g cs xs => X g cs xs ⋆ region p1 sz1) g cs xs ⋆ region p2 sz2)
          g cs xs ⋆ region p3 sz3) g cs xs ⋆ region p4 sz4)
      e m_c := h p1 p2 p3 p4 m_c rfl rfl rfl rfl rfl

/-- Location of the `secret` argument passed to `bssl_tls13_set_traffic_key`: either a disjoint
external buffer in `R`, or one of `SSL_HANDSHAKE`'s secret fields (`off ≥ 1512`) either disjoint
from or equal to the target `{read,write}_traffic_secret` field `dstOff`. -/
@[expose] public def SetTrafficKeySec (hs : SSL_HANDSHAKE) (hsPtr secPtr : BitVec 64)
    (dstOff k : Nat) (R : Mem 64 → Prop) (secBs : List UInt8) : Prop :=
  (∃ R', ∀ x, R x ↔ (Eq (secBs.At secPtr) ⋆ R') x) ∨
  (∃ off : Nat, 1512 ≤ off ∧ off + 48 ≤ 2752 ∧
    secPtr = hsPtr + BitVec.ofNat 64 off ∧
    secBs = (hs.toBytes.drop off).take k ∧
    (off = dstOff ∨ off + 48 ≤ dstOff ∨ dstOff + 48 ≤ off))

private theorem setTrafficKeySec_roReadable {ro : RoState} {hs : SSL_HANDSHAKE}
    {hsPtr secPtr : BitVec 64} {dstOff k : Nat} {R : Mem 64 → Prop} {secBs : List UInt8}
    {m : Mem 64} (hdisj : m.inter ro.mem = ∅) (hk : k ≤ 48)
    (hm : (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R) m)
    (hloc : SetTrafficKeySec hs hsPtr secPtr dstOff k R secBs) :
    RoReadable ro secPtr secBs m := by
  rcases hloc with ⟨R', hR'⟩ | ⟨off, _, hfit, rfl, rfl, _⟩
  · have hm' : (Eq (secBs.At secPtr) ⋆ (R' ⋆ Eq (hs.At hsPtr) ⋆ region 0#64 1)) m := by
      have := sep_mono_r (fun x hx => (hR' x).mp hx)
        (by fperm hm : ((Eq (hs.At hsPtr) ⋆ region 0#64 1) ⋆ R) m)
      fperm this
    exact roReadable_of_mem hdisj hm'
  · have hf := bytes_slice_focus (SSL_HANDSHAKE.toBytes_length hs) (by omega : off + k ≤ 2752)
      (by decide) (by fperm hm)
    exact roReadable_of_mem hdisj hf

private theorem setTrafficKeySec_set_aead {hs : SSL_HANDSHAKE} {actx' : SSL_AEAD_CTX}
    {hsPtr secPtr : BitVec 64} {dstOff k : Nat} {R : Mem 64 → Prop} {secBs : List UInt8}
    (isRead : Bool) (hloc : SetTrafficKeySec hs hsPtr secPtr dstOff k R secBs) :
    SetTrafficKeySec (if isRead then hs.set_read_aead actx' else hs.set_write_aead actx')
      hsPtr secPtr dstOff k R secBs := by
  rcases hloc with h1 | ⟨off, hge, hfit, hptr, hbs, hdisj⟩
  · exact Or.inl h1
  · refine Or.inr ⟨off, hge, hfit, hptr, ?_, hdisj⟩
    cases isRead
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hbs]
      have hset := (SSL_HANDSHAKE.set_write_aead_toBytes hs actx').symm
      have hl : (hs.toBytes.take 904 ++ actx'.toBytes).length = 1512 := by
        rw [List.length_append,
          List.length_take_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; omega),
          SSL_AEAD_CTX.toBytes_length]
      rw [hset, List.drop_append,
        List.drop_eq_nil_of_le (as := hs.toBytes.take 904 ++ actx'.toBytes) (by rw [hl]; omega),
        List.nil_append, hl, List.drop_drop, show 1512 + (off - 1512) = off by omega]
    · simp only [↓reduceIte]; rw [hbs]
      have hset := (SSL_HANDSHAKE.set_read_aead_toBytes hs actx').symm
      have hl : (hs.toBytes.take 296 ++ actx'.toBytes).length = 904 := by
        rw [List.length_append,
          List.length_take_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; omega),
          SSL_AEAD_CTX.toBytes_length]
      rw [hset, List.drop_append,
        List.drop_eq_nil_of_le (as := hs.toBytes.take 296 ++ actx'.toBytes) (by rw [hl]; omega),
        List.nil_append, hl, List.drop_drop, show 904 + (off - 904) = off by omega]

private theorem list_splice_self_eq (l : List UInt8) (a k : Nat) :
    l.take a ++ (l.drop a).take k ++ l.drop (a + k) = l := by
  have h1 : (l.drop a).take k ++ l.drop (a + k) = l.drop a := by
    rw [show l.drop (a + k) = (l.drop a).drop k by rw [List.drop_drop, Nat.add_comm],
      List.take_append_drop]
  rw [List.append_assoc, h1, List.take_append_drop]

private theorem hs_memcpy_to_prefix48 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs hs' : SSL_HANDSHAKE} {hsPtr secPtr : BitVec 64}
    {dstOff k : Nat} {arr : C0Arr (BitVec 8) 48} {secBs : List UInt8}
    {R R_extra : Mem 64 → Prop} {m : Mem 64} {e : Unit → Expr Val Cont rs}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8FlexSpec)
    (hsecL : secBs.length = k) (hk : k ≤ 48) (hfit : dstOff + 48 ≤ 2752)
    (hslice : (hs.toBytes.drop dstOff).take 48 = c0ArrBytes arr)
    (hset : hs.toBytes.take dstOff ++ c0ArrBytes (c0ArrSetPrefix arr secBs) ++
      hs.toBytes.drop (dstOff + 48) = hs'.toBytes)
    (hloc : SetTrafficKeySec hs hsPtr secPtr dstOff k R secBs)
    (hm : (Eq (hs.At hsPtr) ⋆ R ⋆ R_extra) m)
    (hk_post : ∀ m', (Eq (hs'.At hsPtr) ⋆ R ⋆ R_extra) m' → wpRoInd ro Γ Ψ Q X (e ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
        (Arg.var (hsPtr + BitVec.ofNat 64 dstOff), Arg.var secPtr,
          Arg.var (BitVec.ofNat 64 k), ()) e) m := by
  have hk_to : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
  dsimp only [bsslMemcpyU8FlexSpec, bsslMemcpyU8Spec, bsslMemcpyU8SelfSpec, vals, Arg.val]
  rcases hloc with ⟨R', hR'⟩ | ⟨off, hge, hoff_fit, rfl, hbs, hcase⟩
  · left
    have hm1 : (Eq (hs.At hsPtr) ⋆ (Eq (secBs.At secPtr) ⋆ R' ⋆ R_extra)) m := by
      have := sep_mono_r (fun x hx => (hR' x).mp hx)
        (by fperm hm : ((Eq (hs.At hsPtr) ⋆ R_extra) ⋆ R) m)
      fperm this
    have hfoc := hs_focus_prefix48 hk hfit hslice hm1
    refine ⟨secBs, _, by rw [hsecL, hk_to], by rw [hk_to]; fperm [hsFieldFrame] hfoc,
      fun m' hm' => ?_⟩
    have hrep := hs_repack_prefix48 hsecL hk hfit hset (by fperm [hsFieldFrame] hm')
    have hm2 : (Eq (hs'.At hsPtr) ⋆ R ⋆ R_extra) m' := by
      have := sep_mono_r (fun x hx => (hR' x).mpr hx)
        (by fperm hrep : ((Eq (hs'.At hsPtr) ⋆ R_extra) ⋆ (Eq (secBs.At secPtr) ⋆ R')) m')
      fperm this
    exact hk_post m' hm2
  · rcases hcase with rfl | hlt | hgt
    · right
      have hf := hs_focus_field hfit hslice (by fperm hm : (Eq (hs.At hsPtr) ⋆ (R ⋆ R_extra)) m)
      have hsp : c0ArrBytes arr = (c0ArrBytes arr).take k ++ (c0ArrBytes arr).drop k :=
        (List.take_append_drop k _).symm
      have htk : (c0ArrBytes arr).take k = secBs := by
        rw [hbs, ← hslice, List.take_take, Nat.min_eq_left hk]
      rw [hsp, htk,
        Mem.At_append_sep _ _ _ (by rw [hsecL, List.length_drop, c0ArrBytes_length]; omega),
        hsecL] at hf
      refine ⟨rfl, secBs, _, by rw [hsecL, hk_to], by fperm hf, fun m' hm' => ?_⟩
      have hrep := hs_repack_prefix48 hsecL hk hfit hset (by fperm hm')
      exact hk_post m' (by fperm hrep)
    · left
      have hfoc := hs_focus_prefix48 hk hfit hslice
        (by fperm hm : (Eq (hs.At hsPtr) ⋆ (R ⋆ R_extra)) m)
      have htkL : (hs.toBytes.take dstOff).length = dstOff :=
        List.length_take_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; omega)
      have hpf : ((hs.toBytes.take dstOff).drop off).take k = secBs := by
        rw [hbs, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      have hsp := bytes_slice_focus (off := off) (n := k) htkL (by omega) (by omega)
        (by fperm [hsFieldFrame] hfoc : (Eq ((hs.toBytes.take dstOff).At hsPtr) ⋆ _) m)
      rw [hpf] at hsp
      refine ⟨secBs, _, by rw [hsecL, hk_to], by rw [hk_to]; fperm hsp, fun m' hm' => ?_⟩
      have hback := bytes_slice_repack (off := off) (n := k) htkL hsecL (by omega) (by omega)
        (by fperm hm')
      have heq_tk : (hs.toBytes.take dstOff).take off ++ secBs ++
          (hs.toBytes.take dstOff).drop (off + k) = hs.toBytes.take dstOff := by
        rw [← hpf]; exact list_splice_self_eq _ off k
      rw [heq_tk] at hback
      have hrep := hs_repack_prefix48 hsecL hk hfit hset (by fperm [hsFieldFrame] hback)
      exact hk_post m' (by fperm hrep)
    · left
      have hfoc := hs_focus_prefix48 hk hfit hslice
        (by fperm hm : (Eq (hs.At hsPtr) ⋆ (R ⋆ R_extra)) m)
      have hdpL : (hs.toBytes.drop (dstOff + 48)).length = 2752 - (dstOff + 48) := by
        rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]
      let rel := off - (dstOff + 48)
      have hdp_eq : ((hs.toBytes.drop (dstOff + 48)).drop rel).take k = secBs := by
        rw [hbs, List.drop_drop, show dstOff + 48 + rel = off by omega]
      have haddr : hsPtr + BitVec.ofNat 64 dstOff + BitVec.ofNat 64 48 + BitVec.ofNat 64 rel =
          hsPtr + BitVec.ofNat 64 off := by
        have h1 : BitVec.ofNat 64 dstOff + BitVec.ofNat 64 48 + BitVec.ofNat 64 rel =
            BitVec.ofNat 64 off := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 dstOff), h1]
      have hsp := bytes_slice_focus (off := rel) (n := k) hdpL (by omega) (by omega)
        (by fperm [hsFieldFrame] hfoc :
          (Eq ((hs.toBytes.drop (dstOff + 48)).At (hsPtr + BitVec.ofNat 64 dstOff + 48#64)) ⋆ _) m)
      rw [hdp_eq, haddr] at hsp
      refine ⟨secBs, _, by rw [hsecL, hk_to], by rw [hk_to]; fperm hsp, fun m' hm' => ?_⟩
      have hback := bytes_slice_repack (off := rel) (n := k) hdpL hsecL (by omega) (by omega)
        (by rw [← haddr] at hm'; fperm hm')
      have heq_dp : (hs.toBytes.drop (dstOff + 48)).take rel ++ secBs ++
          (hs.toBytes.drop (dstOff + 48)).drop (rel + k) = hs.toBytes.drop (dstOff + 48) := by
        rw [← hdp_eq]; exact list_splice_self_eq _ rel k
      rw [heq_dp] at hback
      have hrep := hs_repack_prefix48 hsecL hk hfit hset (by fperm [hsFieldFrame] hback)
      exact hk_post m' (by fperm hrep)

/-- Spec for `bssl_tls13_init_key_schedule(hs, psk, psk_len)`: rejects null `hs` or invalid
`cipher_id` without mutating `hs`; on valid `cipher_id` (`c`), sets `hash_len`/`key_len`,
zero-initializes `zeros[48]`, and sets `hs->secret` prefix to `(Spec.ksInit c pskOpt).secret`. -/
@[expose] public def bsslTls13InitKeyScheduleSpec (ro : RoState) :
    Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, pskPtr, pskLen, ()) m Q _ =>
    if hsPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
        match cipherIdToCipher? hs.cipher_id with
        | none => Q (0#32, ()) m
        | some c =>
          let h := c.hash
          let maxB := match h with | .sha256 => HmacHkdf.maxMsgBytes | .sha384 => Sha512.maxMsgBytes
          let hs1 : SSL_HANDSHAKE :=
            (hs.set_hash_len (BitVec.ofNat 8 h.digestLen)).set_key_len (BitVec.ofNat 8 c.keyLen)
          if pskLen ≠ 0#64 ∧ pskPtr ≠ 0#64 then
            if pskLen.toNat < maxB then
              ∃ (pskBs : List UInt8) (R' : Mem 64 → Prop),
                pskBs.length = pskLen.toNat ∧ R = (Eq (pskBs.At pskPtr) ⋆ R') ∧
                let sec := (Spec.ksInit c (some pskBs)).secret
                let hs' := hs1.set_secret (c0ArrSetPrefix hs1.secret sec)
                ∀ m', (Eq (hs'.At hsPtr) ⋆ Eq (pskBs.At pskPtr) ⋆ R') m' → Q (1#32, ()) m'
            else ∀ m', (Eq (hs1.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
          else
            let sec := (Spec.ksInit c none).secret
            let hs' := hs1.set_secret (c0ArrSetPrefix hs1.secret sec)
            ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- `bssl_tls13_init_key_schedule` rejects null/invalid `cipher_id` without mutating `hash_len` or
`key_len`; on valid `cipher_id`, sets `hash_len ∈ {32, 48}`, `key_len ∈ {16, 32}`, zeroes stack
`zeros[48]`, and refines `Spec.ksInit`. -/
public theorem bssl_tls13_init_key_schedule_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hExtract : Γ.Has "bssl_hs_hkdf_extract" (bsslHsHkdfExtractSpec ro)) :
    ∀ a m Q X, bsslTls13InitKeyScheduleSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_init_key_schedule_body a m Q X := by
  rintro ⟨hsPtr, pskPtr, pskLen, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTls13InitKeyScheduleSpec] at hspec
  unfold Func.wpRoInd bssl_tls13_init_key_schedule_body
  by_cases hnull : hsPtr = 0#64
  · rw [ite_eq_left hnull] at hspec; subst hnull; sym => fsteps
  rw [ite_eq_right hnull] at hspec
  rcases hspec with ⟨hs, R, hdisj, hm, hmatch⟩
  cases hcid : cipherIdToCipher? hs.cipher_id with
  | none =>
    rw [hcid] at hmatch; dsimp only at hmatch
    have hbad : ¬ (hs.cipher_id = 0x1301#16 ∨ hs.cipher_id = 0x1302#16 ∨
        hs.cipher_id = 0x1303#16) := fun hor => by
      obtain ⟨c, hc⟩ := (cipherIdToCipher?_eq_some_iff _).mpr hor; rw [hcid] at hc; cases hc
    have hne : ∀ v : BitVec 16, hs.cipher_id ≠ v → hs.cipher_id.setWidth 32 ≠ v.setWidth 32 :=
      fun v h he => h (by have := congrArg (BitVec.setWidth 16) he; simpa using this)
    have h1 := hne 0x1301#16 (fun h => hbad (Or.inl h))
    have h2 := hne 0x1302#16 (fun h => hbad (Or.inr (Or.inl h)))
    have h3 := hne 0x1303#16 (fun h => hbad (Or.inr (Or.inr h)))
    sym => fsteps
  | some c =>
    rw [hcid] at hmatch; dsimp only at hmatch
    let hs1 := (hs.set_hash_len (BitVec.ofNat 8 c.hash.digestLen)).set_key_len
      (BitVec.ofNat 8 c.keyLen)
    let hlen := c.hash.digestLen
    let maxB := match c.hash with | .sha256 => HmacHkdf.maxMsgBytes | .sha384 => Sha512.maxMsgBytes
    rcases cipherIdToCipher?_cases hcid with ⟨hcid_eq, rfl⟩ | ⟨hcid_eq, rfl⟩ | ⟨hcid_eq, rfl⟩ <;> (
      sym =>
        fsteps; ftactic =>
          refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_z m_z hp hm_eq => ?_
          have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
          obtain ⟨m2, hm2, hreg_z_eq⟩ :
              ∃ m2, (Eq (hs1.At hsPtr) ⋆ R) m2 ∧ (region p_z 48 ⋆ Eq m2) m_z :=
            ⟨_, by assumption, by rw [hp, hm_eq]; framecalc⟩
          have hro_z := region_inter_ro_of_mem_disj hdisj_z hreg_z_eq
          have hdisj2 : m2.inter ro.mem = ∅ := by
            obtain ⟨m_pz, _, hu2, _, _, rfl⟩ := sep_iff.mp hreg_z_eq
            exact mem_inter_empty_iff.mpr fun k hk =>
              mem_inter_empty_iff.mp hdisj_z k (hu2 ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
          refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
          dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
          refine ⟨Eq m2, by rw [add_sext0, ← hp]; exact hreg_z_eq, fun m3 hm3 => ?_⟩
          rw [add_sext0, ← hp] at hm3
          have hm3_48 : (Eq ((List.replicate 48 0).At p_z) ⋆ Eq m2) m3 := hm3
          have hdisj3 : m3.inter ro.mem = ∅ :=
            inter_ro_empty_of_sep_bytes hdisj2
              (by dsimp only [bytes]; fperm hm3_48 : (Eq m2 ⋆ bytes p_z (List.replicate 48 0)) m3)
              (hro_z _ ⟨_, List.length_replicate, rfl⟩)
          have hrz : RoReadable ro p_z (List.replicate hlen 0) m3 := by
            have h2 := roReadable_take hlen (by simp) (roReadable_of_mem hdisj3 hm3_48)
            rwa [List.take_replicate, Nat.min_eq_left (by decide)] at h2
          have hm3_hs : (Eq (hs1.At hsPtr) ⋆ (Eq ((List.replicate 48 0).At p_z) ⋆ R)) m3 := by
            have := sep_mono (fun _ heq => heq ▸ hm2)
              (by fperm hm3_48 : (Eq m2 ⋆ Eq ((List.replicate 48 0).At p_z)) m3)
            fperm this
          by_cases hpsk : pskLen ≠ 0#64 ∧ pskPtr ≠ 0#64
          · have hgt0 : BitVec.ult 0#64 pskLen = true := by
              have hnz : pskLen.toNat ≠ 0 := fun h => hpsk.1 (BitVec.eq_of_toNat_eq h)
              simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
            rw [ite_eq_left hpsk] at hmatch
            have hptr_nz := hpsk.2
            sym =>
              fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call rfl (hExtract _ _ _ _ ?_)
                dsimp only [bsslHsHkdfExtractSpec, vals, Arg.val]
                rw [show hs1.cipher_id = hs.cipher_id from rfl, hcid]; dsimp only
                by_cases hlt : pskLen.toNat < maxB
                · rw [ite_eq_left hlt] at hmatch
                  rcases hmatch with ⟨pskBs, R', hpskL, rfl, hQ1⟩
                  have hrPsk3 : RoReadable ro pskPtr pskBs m3 :=
                    roReadable_of_mem hdisj3 (by fperm hm3_hs : (Eq (pskBs.At pskPtr) ⋆ _) m3)
                  have hfoc := hs_focus_prefix48 (k := hlen) (by decide) (by decide)
                    (SSL_HANDSHAKE.slice_secret hs1) hm3_hs
                  rw [ite_eq_left ⟨by decide, hlt⟩]
                  refine ⟨pskBs, List.replicate hlen 0, _, hpskL, by decide,
                    by rw [add_sext0]; exact hfoc, hrPsk3, by rw [add_sext0, ← hp]; exact hrz,
                    fun m4 hm4 => ?_⟩
                  rw [add_sext0] at hm4
                  have hrep := hs_repack_prefix48 (hs' := hs1.set_secret
                    (c0ArrSetPrefix hs1.secret (Spec.ksInit _ (some pskBs)).secret))
                    (Tls13Hash.hkdfExtract_length _ _ _) (by decide) (by decide)
                    (SSL_HANDSHAKE.set_secret_toBytes hs1 _) hm4
                  have hreg_z4 := bytes_At_to_region (n := 48) List.length_replicate
                    (by fperm hrep : (Eq ((List.replicate 48 0).At p_z) ⋆ _) m4)
                  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 hreg_z4
                  sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hQ1 mf (by fperm hRes)⟩
                · rw [ite_eq_right hlt] at hmatch
                  rw [ite_eq_right (fun h => hlt h.2)]
                  obtain ⟨mf, hmf, hRes⟩ :=
                    pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hm3_48)
                  sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hmatch mf (hRes ▸ hm2)⟩
          · rw [ite_eq_right hpsk] at hmatch
            by_cases hlen0 : pskLen = 0#64
            · subst hlen0
              sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hExtract _ _ _ _ ?_)
                  dsimp only [bsslHsHkdfExtractSpec, vals, Arg.val]
                  rw [show hs1.cipher_id = hs.cipher_id from rfl, hcid]; dsimp only
                  rw [ite_eq_left ⟨by decide, by decide⟩]
                  have hfoc := hs_focus_prefix48 (k := hlen) (by decide) (by decide)
                    (SSL_HANDSHAKE.slice_secret hs1) hm3_hs
                  refine ⟨List.replicate hlen 0, List.replicate hlen 0, _, by decide,
                    by decide, by rw [add_sext0]; exact hfoc,
                    by rw [add_sext0, ← hp]; exact hrz, by rw [add_sext0, ← hp]; exact hrz,
                    fun m4 hm4 => ?_⟩
                  rw [add_sext0] at hm4
                  have hrep := hs_repack_prefix48 (hs' := hs1.set_secret
                    (c0ArrSetPrefix hs1.secret (Spec.ksInit _ none).secret))
                    (Tls13Hash.hkdfExtract_length _ _ _) (by decide) (by decide)
                    (SSL_HANDSHAKE.set_secret_toBytes hs1 _) hm4
                  have hreg_z4 := bytes_At_to_region (n := 48) List.length_replicate
                    (by fperm hrep : (Eq ((List.replicate 48 0).At p_z) ⋆ _) m4)
                  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 hreg_z4
                  sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hmatch mf (by fperm hRes)⟩
            · have hptr0 : pskPtr = 0#64 :=
                Classical.byContradiction fun hp => hpsk ⟨hlen0, hp⟩
              subst hptr0
              have hgt0 : BitVec.ult 0#64 pskLen = true := by
                have hnz : pskLen.toNat ≠ 0 := fun h => hlen0 (BitVec.eq_of_toNat_eq h)
                simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
              sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hExtract _ _ _ _ ?_)
                  dsimp only [bsslHsHkdfExtractSpec, vals, Arg.val]
                  rw [show hs1.cipher_id = hs.cipher_id from rfl, hcid]; dsimp only
                  rw [ite_eq_left ⟨by decide, by decide⟩]
                  have hfoc := hs_focus_prefix48 (k := hlen) (by decide) (by decide)
                    (SSL_HANDSHAKE.slice_secret hs1) hm3_hs
                  refine ⟨List.replicate hlen 0, List.replicate hlen 0, _, by decide,
                    by decide, by rw [add_sext0]; exact hfoc,
                    by rw [add_sext0, ← hp]; exact hrz, by rw [add_sext0, ← hp]; exact hrz,
                    fun m4 hm4 => ?_⟩
                  rw [add_sext0] at hm4
                  have hrep := hs_repack_prefix48 (hs' := hs1.set_secret
                    (c0ArrSetPrefix hs1.secret (Spec.ksInit _ none).secret))
                    (Tls13Hash.hkdfExtract_length _ _ _) (by decide) (by decide)
                    (SSL_HANDSHAKE.set_secret_toBytes hs1 _) hm4
                  have hreg_z4 := bytes_At_to_region (n := 48) List.length_replicate
                    (by fperm hrep : (Eq ((List.replicate 48 0).At p_z) ⋆ _) m4)
                  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 hreg_z4
                  sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hmatch mf (by fperm hRes)⟩)

/-- Spec for `bssl_tls13_advance_key_schedule(hs, in, len)`: loads `k_bssl_empty_sha{256,384}`
from `.rodata`, derives `"derived"`, calls `bssl_hs_hkdf_extract`, wipes stack `derived[48]`,
and refines `Spec.ksAdvance`. -/
@[expose] public def bsslTls13AdvanceKeyScheduleSpec (ro : RoState) :
    Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R) m ∧
      match cipherIdToCipher? hs.cipher_id with
      | none => Q (0#32, ()) m
      | some c =>
        let h := c.hash
        let maxB := match h with | .sha256 => HmacHkdf.maxMsgBytes | .sha384 => Sha512.maxMsgBytes
        hs.hash_len = BitVec.ofNat 8 h.digestLen ∧
        if inLen.toNat < maxB then
          ∃ (inBs : List UInt8), inBs.length = inLen.toNat ∧ RoReadable ro inPtr inBs m ∧
            let st0 : Tls13KsState := {
              cipher := c, secret := (c0ArrBytes hs.secret).take h.digestLen,
              earlyTrafficSecret := [], clientHsSecret := [], serverHsSecret := [],
              clientTrafficSecret0 := [], serverTrafficSecret0 := [], exporterSecret := [],
              resumptionMasterSecret := [], readTrafficSecret := [], writeTrafficSecret := [] }
            let hs' := hs.set_secret (c0ArrSetPrefix hs.secret (Spec.ksAdvance st0 inBs).secret)
            ∀ m', (Eq (hs'.At hsPtr) ⋆ region 0#64 1 ⋆ R) m' → Q (1#32, ()) m'
        else Q (0#32, ()) m

/-- `bssl_tls13_advance_key_schedule` loads `k_bssl_empty_sha{256,384}` from `.rodata`, calls
`bssl_hs_derive_secret` (`"derived"`) + `bssl_hs_hkdf_extract`, wipes stack `derived[48]` on all
paths, and refines `Spec.ksAdvance`. -/
public theorem bssl_tls13_advance_key_schedule_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : KeyScheduleRo ro)
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro))
    (hExtract : Γ.Has "bssl_hs_hkdf_extract" (bsslHsHkdfExtractSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13AdvanceKeyScheduleSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_advance_key_schedule_body a m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X ⟨hs, R, hdisj, hm, hmatch⟩
  unfold Func.wpRoInd bssl_tls13_advance_key_schedule_body
  obtain ⟨p_lbl, ha_lbl, hnz_lbl, hr_lbl⟩ := roHasBytes_take_readable hRo.lbl_derived hdisj
    (by decide : (Tls13.labelDerived ++ [0]).take Tls13.labelDerived.length = Tls13.labelDerived)
    (by decide)
  obtain ⟨p_e256, ha_e256, hnz_e256, hr_e256⟩ := roHasBytes_take_readable hRo.empty_sha256 hdisj
    List.take_length (by rw [Tls13Hash.emptyHash_length]; decide)
  obtain ⟨p_e384, ha_e384, hnz_e384, hr_e384⟩ := roHasBytes_take_readable hRo.empty_sha384 hdisj
    List.take_length (by rw [Tls13Hash.emptyHash_length]; decide)
  have hm0 : (0#64 : BitVec 64) ∈ m := mem0_of_region0 (by fperm hm : (region 0#64 1 ⋆ _) m)
  have hsec_nz : hsPtr + 1512#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  by_cases h48 : hs.hash_len = 48#8 <;> (
    have h48_64 : (BitVec.setWidth 64 hs.hash_len = 48#64) ↔ hs.hash_len = 48#8 :=
      ⟨fun h => by have := congrArg (BitVec.setWidth 8) h; simpa using this,
       fun h => by rw [h]; rfl⟩
    sym =>
      fsteps; ftactic =>
        refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_d m_z hp hm_eq => ?_
        have hreg_d : (region p_d 48 ⋆ Eq m) m_z := by rw [hp, hm_eq]; framecalc
        have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
        have hm_z_hs : (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R ⋆ region p_d 48) m_z := by
          have := sep_mono (fun _ heq => heq ▸ hm) (by fperm hreg_d : (Eq m ⋆ region p_d 48) m_z)
          fperm this
        have hd_nz : p_d ≠ 0#64 := region_ne_null_of_mem0 hm0 (by decide) hreg_d
        have hd_ro := region_inter_ro_of_mem_disj hdisj_z hreg_d
        sym =>
          fsteps; ftactic =>
            cases hcid : cipherIdToCipher? hs.cipher_id with
            | none =>
              rw [hcid] at hmatch; dsimp only at hmatch
              refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
              dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
              sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                  refine ⟨Eq m, by rw [add_sext0, ← hp]; exact hreg_d, fun m1 hm1 => ?_⟩
                  rw [add_sext0, ← hp] at hm1
                  obtain ⟨mf, hmf, hRes⟩ :=
                    pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hm1)
                  sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hRes ▸ hmatch⟩
            | some c =>
              rw [hcid] at hmatch; dsimp only at hmatch
              rcases hmatch with ⟨hhl_eq, hcond⟩
              have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
              have hhl_to : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen := by
                rw [hhl_eq, bv_zext_toNat (by decide), BitVec.toNat_ofNat]; cases c.hash <;> decide
              have hhl_lt : c.hash.digestLen <
                  match c.hash with
                  | .sha256 => HmacHkdf.maxMsgBytes | .sha384 => Sha512.maxMsgBytes := by
                cases c.hash <;> decide
              have hsp_d : (region p_d c.hash.digestLen ⋆
                  (region (p_d + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
                    Eq m)) m_z := by
                have h48e : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
                have h1 := hreg_d; rw [h48e, sep_region_split_eq (by omega)] at h1; fperm h1
              have hrSec := roReadable_sep_extend
                (hs_roReadable_prefix48 (k := c.hash.digestLen) hdisj (by decide)
                  (SSL_HANDSHAKE.slice_secret hs) (by fperm hm : (Eq (hs.At hsPtr) ⋆ _) m))
                (by fperm hreg_d) hd_ro
              have hrLbl := roReadable_sep_extend hr_lbl (by fperm hreg_d) hd_ro
              have hpe : (if hs.hash_len = 48#8 then p_e384 else p_e256) ≠ 0#64 ∧
                  RoReadable ro (if hs.hash_len = 48#8 then p_e384 else p_e256)
                    c.hash.emptyHash m := by
                cases hhash : c.hash with
                | sha256 =>
                  have hne : hs.hash_len ≠ 48#8 := by rw [hhl_eq, hhash]; decide
                  simp only [hne, ↓reduceIte]; exact ⟨hnz_e256, hr_e256⟩
                | sha384 =>
                  have heq : hs.hash_len = 48#8 := by rw [hhl_eq, hhash]; rfl
                  simp only [heq, ↓reduceIte]; exact ⟨hnz_e384, hr_e384⟩
              have hrEh := roReadable_sep_extend hpe.2 (by fperm hreg_d) hd_ro
              simp only [h48, ↓reduceIte] at hpe hrEh
              let derived := Tls13.deriveSecret c.hash
                ((c0ArrBytes hs.secret).take c.hash.digestLen) Tls13.labelDerived c.hash.emptyHash
              have hderL : derived.length = c.hash.digestLen := Tls13.deriveSecret_length _ _ _ _
              refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
              dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
              refine ⟨(c0ArrBytes hs.secret).take c.hash.digestLen,
                Tls13.labelDerived, c.hash.emptyHash, _,
                List.length_take_of_le (by rw [c0ArrBytes_length]; exact hhl_le), by decide,
                Tls13Hash.emptyHash_length c.hash,
                by rw [add_sext0, ← hp]; exact hsp_d, by rw [add_sext0]; exact hrSec, hrLbl,
                by rw [add_sext0]; exact hrEh, ?_⟩
              rw [ite_eq_left ⟨by decide, by rw [add_sext0, ← hp]; exact hd_nz,
                by rw [add_sext0]; exact hsec_nz, Or.inr hnz_lbl, by rw [add_sext0]; exact hpe.1⟩]
              intro m1 hm1; rw [add_sext0, ← hp] at hm1
              have hm1_hs : (Eq (hs.At hsPtr) ⋆ (region 0#64 1 ⋆ R ⋆ Eq (derived.At p_d) ⋆
                  region (p_d + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))) m1 := by
                have := sep_mono (fun _ heq => heq ▸ hm)
                  (by fperm hm1 : (Eq m ⋆ (Eq (derived.At p_d) ⋆
                    region (p_d + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))) m1)
                fperm this
              have hreg1_48 : (region p_d 48 ⋆ Eq m) m1 := by
                have h1 := bytes_At_to_region hderL hm1
                have h48e : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
                rw [h48e, sep_region_split_eq (by omega)]; fperm h1
              have hdisj1 : m1.inter ro.mem = ∅ := by
                obtain ⟨m_d, m_0, hu, _, hmd, rfl⟩ := sep_iff.mp hreg1_48
                exact mem_inter_empty_iff.mpr fun k hk => by
                  rw [← hu] at hk
                  rcases ExtHashMap.mem_union_iff.mp hk with hd1 | hm0'
                  · exact mem_inter_empty_iff.mp (hd_ro m_d hmd) k hd1
                  · exact mem_inter_empty_iff.mp hdisj k hm0'
              sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hExtract _ _ _ _ ?_)
                  dsimp only [bsslHsHkdfExtractSpec, vals, Arg.val]; rw [hcid]; dsimp only
                  by_cases hok : inLen.toNat <
                      match c.hash with
                      | .sha256 => HmacHkdf.maxMsgBytes | .sha384 => Sha512.maxMsgBytes
                  · rw [ite_eq_left hok] at hcond; rcases hcond with ⟨inBs, hinL, hrIn, hQ1⟩
                    rw [ite_eq_left ⟨hhl_to.symm ▸ hhl_lt, hok⟩]
                    have hrDer : RoReadable ro p_d derived m1 := roReadable_of_mem hdisj1 hm1
                    have hrIn1 := roReadable_sep_extend hrIn (by fperm hreg1_48) hd_ro
                    have hfoc := hs_focus_prefix48 (k := c.hash.digestLen) hhl_le (by decide)
                      (SSL_HANDSHAKE.slice_secret hs) hm1_hs
                    refine ⟨inBs, derived, _, hinL, by rw [hderL, hhl_to],
                      by rw [add_sext0]; exact hfoc, hrIn1, by rw [add_sext0, ← hp]; exact hrDer,
                      fun m2 hm2 => ?_⟩
                    rw [add_sext0] at hm2
                    have hrep := hs_repack_prefix48 (hs' := hs.set_secret
                      (c0ArrSetPrefix hs.secret (c.hash.hkdfExtract derived inBs)))
                      (Tls13Hash.hkdfExtract_length c.hash _ _) hhl_le (by decide)
                      (SSL_HANDSHAKE.set_secret_toBytes hs _) hm2
                    have hreg2 : (region p_d 48 ⋆ (Eq ((hs.set_secret
                        (c0ArrSetPrefix hs.secret (c.hash.hkdfExtract derived inBs))).At hsPtr) ⋆
                        region 0#64 1 ⋆ R)) m2 := by
                      have h1 := bytes_At_to_region hderL
                        (by fperm hrep : (Eq (derived.At p_d) ⋆ _) m2)
                      have h48e : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by
                        omega
                      have hsplit : region p_d 48 = (region p_d c.hash.digestLen ⋆
                          region (p_d + BitVec.ofNat 64 c.hash.digestLen)
                            (48 - c.hash.digestLen)) := by
                        have hsp0 := sep_region_split_eq (a := p_d) (n1 := c.hash.digestLen)
                          (n2 := 48 - c.hash.digestLen) (by omega)
                        rwa [← h48e] at hsp0
                      rw [hsplit]; fperm h1
                    sym =>
                      fsteps; ftactic =>
                        refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                        refine ⟨_, by rw [add_sext0, ← hp]; exact hreg2, fun m3 hm3 => ?_⟩
                        rw [add_sext0, ← hp] at hm3
                        obtain ⟨mf, hmf, hRes⟩ :=
                          pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hm3)
                        sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hQ1 mf hRes⟩
                  · rw [ite_eq_right hok] at hcond; rw [ite_eq_right (fun h => hok h.2)]
                    sym =>
                      fsteps; ftactic =>
                        refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                        refine ⟨Eq m, by rw [add_sext0, ← hp]; exact hreg1_48, fun m3 hm3 => ?_⟩
                        rw [add_sext0, ← hp] at hm3
                        obtain ⟨mf, hmf, hRes⟩ :=
                          pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hm3)
                        sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hRes ▸ hcond⟩)

/-- Spec for `bssl_tls13_set_traffic_key(hs, is_read, secret, secret_len)`: rejects null pointers,
`secret_len > 48`, or `key_len ∉ {16, 32}` with `0#32`; derives `(key, iv)` refining
`Tls13.deriveTrafficKeys`, initializes `read_aead` (`is_read ≠ 0`) or `write_aead` (`is_read = 0`),
copies `secret` into `{read,write}_traffic_secret`, and wipes stack `k_dst[32]` / `iv_dst[12]`. -/
@[expose] public def bsslTls13SetTrafficKeySpec (ro : RoState) :
    Spec [i64, i32, i64, i64] [i32] :=
  fun (hsPtr, isRead, secPtr, secLen, ()) m Q _ =>
    if hsPtr = 0#64 ∨ secPtr = 0#64 ∨ 48 < secLen.toNat then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R) m ∧
        if hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8 then Q (0#32, ()) m
        else
          match cipherIdToCipher? hs.cipher_id with
          | none => Q (0#32, ()) m
          | some c =>
            let dstOff := if isRead ≠ 0#32 then 1896 else 1944
            hs.key_len = BitVec.ofNat 8 c.keyLen ∧ secLen.toNat = c.hash.digestLen ∧
            ∃ (secBs : List UInt8),
              secBs.length = c.hash.digestLen ∧
              SetTrafficKeySec hs hsPtr secPtr dstOff c.hash.digestLen R secBs ∧
              let keys := Tls13.deriveTrafficKeys c secBs
              ∀ (ok : BitVec 32) (actx' : SSL_AEAD_CTX) (m' : Mem 64),
                (ok = 0#32 ∨ (ok = 1#32 ∧ actx'.cipher_id = hs.cipher_id ∧
                  actx'.version = 0x0304#16 ∧ actx'.secret_len = hs.key_len ∧
                  actx'.fixed_nonce_len = 12#8 ∧ actx'.variable_nonce_len = 8#8 ∧
                  actx'.xor_fixed_nonce = 1#8 ∧ actx'.seq = 0#64 ∧
                  c0ArrBytes actx'.fixed_nonce = keys.iv)) →
                let hs1 :=
                  if isRead ≠ 0#32 then hs.set_read_aead actx' else hs.set_write_aead actx'
                let hs' := if ok = 0#32 then hs1
                  else if isRead ≠ 0#32 then
                    hs1.set_read_traffic_secret (c0ArrSetPrefix hs1.read_traffic_secret secBs)
                  else
                    hs1.set_write_traffic_secret (c0ArrSetPrefix hs1.write_traffic_secret secBs)
                (Eq (hs'.At hsPtr) ⋆ region 0#64 1 ⋆ R) m' →
                Q (ok, ()) m'

private theorem aead_ok_norm {hs : SSL_HANDSHAKE} {keys : Tls13TrafficKeys} {ok : BitVec 32}
    {actx' : SSL_AEAD_CTX}
    (h : ok = 0#32 ∨ (ok = 1#32 ∧ actx'.cipher_id = hs.cipher_id ∧
      actx'.version = 0x0304#16 ∧ actx'.secret_len = (BitVec.setWidth 64 hs.key_len).setWidth 8 ∧
      actx'.fixed_nonce_len = 12#8 ∧ actx'.variable_nonce_len = 8#8 ∧
      actx'.xor_fixed_nonce = 1#8 ∧ actx'.seq = 0#64 ∧ c0ArrBytes actx'.fixed_nonce = keys.iv)) :
    ok = 0#32 ∨ (ok = 1#32 ∧ actx'.cipher_id = hs.cipher_id ∧
      actx'.version = 0x0304#16 ∧ actx'.secret_len = hs.key_len ∧
      actx'.fixed_nonce_len = 12#8 ∧ actx'.variable_nonce_len = 8#8 ∧
      actx'.xor_fixed_nonce = 1#8 ∧ actx'.seq = 0#64 ∧ c0ArrBytes actx'.fixed_nonce = keys.iv) := by
  rcases h with h0 | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h1, h2, h3, by rw [h4]; simp, h5, h6, h7, h8, h9⟩

private theorem keys_iv_to_regions {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {p_k p_iv : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hkL : keys.key.length = c.keyLen) (hivL : keys.iv.length = 12) (hle : c.keyLen ≤ 32)
    (hm : (Eq (keys.key.At p_k) ⋆ region (p_k + BitVec.ofNat 64 c.keyLen) (32 - c.keyLen) ⋆
      Eq (keys.iv.At p_iv) ⋆ P) m) :
    (region p_k 32 ⋆ (region p_iv 12 ⋆ P)) m := by
  have h1 := bytes_At_to_region hkL (by fperm hm : (Eq (keys.key.At p_k) ⋆ _) m)
  have h2 := bytes_At_to_region hivL (by fperm h1 : (Eq (keys.iv.At p_iv) ⋆ _) m)
  have h32 : (32 : Nat) = c.keyLen + (32 - c.keyLen) := by omega
  have hsp : region p_k 32 = (region p_k c.keyLen ⋆
      region (p_k + BitVec.ofNat 64 c.keyLen) (32 - c.keyLen)) := by
    have h0 := sep_region_split_eq (a := p_k) (n1 := c.keyLen) (n2 := 32 - c.keyLen) (by omega)
    rwa [← h32] at h0
  rw [hsp]; fperm h2

private theorem bssl_wipe_kiv_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {a1 p_k p_iv p_iv' : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i32]}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (ha1 : a1 = p_k) (hpiv : p_iv = p_iv')
    (hreg : (region p_k 32 ⋆ (region p_iv 12 ⋆ P)) m)
    (hk : ∀ mf1 mf2 mw2, (Eq mf1 ⋆ region p_iv' 12) mw2 → (Eq mf2 ⋆ region p_k 32) mf1 → P mf2 →
      wpRoInd ro Γ Ψ Q X (k ()) mw2) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (Arg.var a1, Arg.imm 32#64, ())
        fun _ =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_iv', Arg.var s.fst, ()) } fun a =>
        .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
          (Arg.var a.fst, Arg.imm 12#64, ()) k) m := by
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [ha1]; exact hreg, fun mw1 hmw1 => ?_⟩
  rw [ha1] at hmw1
  have hwk := bytes_At_to_region (n := 32) List.length_replicate hmw1
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, op1, vals, Arg.val, lift1, i32, i64]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [bv64_signExtend_zero, BitVec.add_zero, ← hpiv]; fperm hwk, fun mw2 hmw2 => ?_⟩
  rw [bv64_signExtend_zero, BitVec.add_zero, ← hpiv] at hmw2
  obtain ⟨mf1, hmf1, hR1⟩ := pop_stack_1 (bytes_At_to_region (n := 12) List.length_replicate hmw2)
  obtain ⟨mf2, hmf2, hR2⟩ := pop_stack_1 hR1
  exact hk mf1 mf2 mw2 (hpiv ▸ hmf1) hmf2 hR2

/-- `bssl_tls13_set_traffic_key` rejects null / invalid `key_len` with `0#32`, derives `(key, iv)`
refining `Tls13.deriveTrafficKeys`, initializes `read_aead`/`write_aead` via `bssl_aead_ctx_init`,
copies secret into `{read,write}_traffic_secret`, and wipes `k_dst[32]` and `iv_dst[12]`. -/
public theorem bssl_tls13_set_traffic_key_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : KeyScheduleRo ro)
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec ro))
    (hAeadInit : Γ.Has "bssl_aead_ctx_init" bsslAeadCtxInitSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8FlexSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13SetTrafficKeySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_set_traffic_key_body a m Q X := by
  rintro ⟨hsPtr, isRead, secPtr, secLen, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTls13SetTrafficKeySpec] at hspec
  unfold Func.wpRoInd bssl_tls13_set_traffic_key_body
  by_cases hbad0 : hsPtr = 0#64 ∨ secPtr = 0#64 ∨ 48 < secLen.toNat
  · rw [ite_eq_left hbad0] at hspec
    rcases hbad0 with rfl | rfl | hgt
    · sym => fsteps
    · sym => fsteps
    · have hgt' : 48#64 < secLen := by rw [BitVec.lt_def]; exact hgt
      sym => fsteps
  rw [ite_eq_right hbad0] at hspec
  have hhs_nz : hsPtr ≠ 0#64 := fun h => hbad0 (Or.inl h)
  have hsec_nz : secPtr ≠ 0#64 := fun h => hbad0 (Or.inr (Or.inl h))
  have hnot_gt48 : ¬ (48#64 < secLen) := by
    rw [BitVec.lt_def]; exact fun h => hbad0 (Or.inr (Or.inr h))
  rcases hspec with ⟨hs, R, hdisj, hm, hkl_ite⟩
  by_cases hbad_kl : hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8
  · rw [ite_eq_left hbad_kl] at hkl_ite
    have h16 : BitVec.setWidth 64 hs.key_len ≠ 16#64 := fun h => hbad_kl.1 (by
      have := congrArg (BitVec.setWidth 8) h; simpa using this)
    have h32 : BitVec.setWidth 64 hs.key_len ≠ 32#64 := fun h => hbad_kl.2 (by
      have := congrArg (BitVec.setWidth 8) h; simpa using this)
    sym => fsteps
  rw [ite_eq_right hbad_kl] at hkl_ite
  have hkl_ok : hs.key_len = 16#8 ∨ hs.key_len = 32#8 := by
    by_cases h16 : hs.key_len = 16#8
    · exact Or.inl h16
    · exact Or.inr (Classical.byContradiction fun h32 => hbad_kl ⟨h16, h32⟩)
  obtain ⟨p_key, ha_key, hnz_key, hr_key⟩ := roHasBytes_take_readable hRo.lbl_key hdisj
    (by decide : (Tls13.labelKey ++ [0]).take Tls13.labelKey.length = Tls13.labelKey) (by decide)
  obtain ⟨p_iv, ha_iv, hnz_iv, hr_iv⟩ := roHasBytes_take_readable hRo.lbl_iv hdisj
    (by decide : (Tls13.labelIv ++ [0]).take Tls13.labelIv.length = Tls13.labelIv) (by decide)
  have hm0 : (0#64 : BitVec 64) ∈ m := mem0_of_region0 (by fperm hm : (region 0#64 1 ⋆ _) m)
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; ftactic =>
      dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
      have hJ : J () m := by
        apply hc.1
        sym =>
          fsteps; ftactic =>
            refine focus_stack2 (rs := [i32]) (Q := Q) (X := X)
              fun p_k p_iv_s m_z hpk hpiv hm_eq => ?_
            obtain ⟨m_zk, hreg_iv0, hreg_k0⟩ :
                ∃ m_zk, (region p_iv_s 12 ⋆ Eq m_zk) m_z ∧ (region p_k 32 ⋆ Eq m) m_zk :=
              ⟨_, by rw [hpiv, hm_eq]; framecalc, by rw [hpk]; framecalc⟩
            have hreg_both : (region p_k 32 ⋆ region p_iv_s 12 ⋆ Eq m) m_z := by
              have := sep_mono_r (fun _ heq => heq ▸ hreg_k0) hreg_iv0; fperm this
            have hreg_k : (region p_k 32 ⋆ (region p_iv_s 12 ⋆ Eq m)) m_z := by fperm hreg_both
            have hreg_iv : (region p_iv_s 12 ⋆ (region p_k 32 ⋆ Eq m)) m_z := by fperm hreg_both
            have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
            have hm_z_hs : (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R ⋆ region p_k 32 ⋆
                region p_iv_s 12) m_z := by
              have := sep_mono (fun _ heq => heq ▸ hm)
                (by fperm hreg_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m_z)
              fperm this
            have hk_ro := region_inter_ro_of_mem_disj hdisj_z hreg_k
            have hiv_ro := region_inter_ro_of_mem_disj hdisj_z hreg_iv
            have hpk_nz : p_k ≠ 0#64 := by
              obtain ⟨mk, mr, _, hd, ⟨bsk, hlk, rfl⟩, hmr⟩ := sep_iff.mp hreg_k
              obtain ⟨_, m0', hu, _, _, rfl⟩ := sep_iff.mp hmr
              intro hp; subst hp
              exact mem_inter_empty_iff.mp hd 0#64
                (by rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩)
                (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hm0))
            have hpiv_nz : p_iv_s ≠ 0#64 := by
              obtain ⟨mi, mr, _, hd, ⟨bsi, hli, rfl⟩, hmr⟩ := sep_iff.mp hreg_iv
              obtain ⟨_, m0', hu, _, _, rfl⟩ := sep_iff.mp hmr
              intro hp; subst hp
              exact mem_inter_empty_iff.mp hd 0#64
                (by rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩)
                (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hm0))
            have hki_ro : ∀ ma, (region p_k 32 ⋆ region p_iv_s 12) ma → ma.inter ro.mem = ∅ := by
              intro ma hma; obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hma
              exact mem_inter_empty_iff.mpr fun k hk => by
                rw [← hu] at hk
                rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
                · exact mem_inter_empty_iff.mp (hk_ro m1 h1) k hk1
                · exact mem_inter_empty_iff.mp (hiv_ro m2 h2) k hk2
            sym =>
              fsteps; ftactic =>
                cases hcid : cipherIdToCipher? hs.cipher_id with
                | none =>
                  rw [hcid] at hkl_ite; dsimp only at hkl_ite
                  refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                  dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                  sym => fsteps; ftactic =>
                    refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv hreg_k
                      fun mf1 mf2 _ hmf1 hmf2 (hR2 : Eq m mf2) => by
                        sym => fsteps; ftactic =>
                          refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                            refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                            dsimp only [wpRoInd, vals, Arg.val]; exact hR2 ▸ hkl_ite
                | some c =>
                  rw [hcid] at hkl_ite; dsimp only at hkl_ite
                  rcases hkl_ite with ⟨hkl_c, hsecl_c, secBs, hsecBsL, hloc, hQ_post⟩
                  have hklen_to : (BitVec.setWidth 64 hs.key_len).toNat = c.keyLen := by
                    rw [hkl_c, bv_zext_toNat (by decide), BitVec.toNat_ofNat]; cases c <;> decide
                  have hklen_le32 : c.keyLen ≤ 32 := by cases c <;> decide
                  have hhl_le48 : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
                  have hrSec_m := setTrafficKeySec_roReadable hdisj hhl_le48 hm hloc
                  have hrSec_z := roReadable_sep_extend hrSec_m
                    (by fperm hreg_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m_z) hki_ro
                  have hrKey_z := roReadable_sep_extend hr_key
                    (by fperm hreg_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m_z) hki_ro
                  have hk_sp : (region p_k c.keyLen ⋆
                      (region (p_k + BitVec.ofNat 64 c.keyLen) (32 - c.keyLen) ⋆
                        region p_iv_s 12 ⋆ Eq m)) m_z := by
                    have h32 : (32 : Nat) = c.keyLen + (32 - c.keyLen) := by omega
                    have h1 := hreg_k; rw [h32, sep_region_split_eq (by omega)] at h1; fperm h1
                  refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                  dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                  refine ⟨secBs, Tls13.labelKey, _, hsecBsL, by decide,
                    by rw [add_sext0, ← hpk, hklen_to]; exact hk_sp, hrSec_z, hrKey_z, ?_⟩
                  rw [ite_eq_left ⟨by rw [hklen_to]; cases c <;> decide, by decide,
                    Or.inr (by rw [add_sext0, ← hpk]; exact hpk_nz), hsec_nz, Or.inr hnz_key⟩]
                  intro m1 hm1; rw [add_sext0, ← hpk, hklen_to] at hm1
                  let keys := Tls13.deriveTrafficKeys c secBs
                  have hkeyL : keys.key.length = c.keyLen :=
                    (Tls13.deriveTrafficKeys_lengths c secBs).1
                  have hivL : keys.iv.length = 12 := (Tls13.deriveTrafficKeys_lengths c secBs).2
                  have hreg1_both : (region p_k 32 ⋆ region p_iv_s 12 ⋆ Eq m) m1 := by
                    have h1 := bytes_At_to_region hkeyL hm1
                    have h32 : (32 : Nat) = c.keyLen + (32 - c.keyLen) := by omega
                    rw [h32, sep_region_split_eq (by omega)]; fperm h1
                  have hrSec1 := roReadable_sep_extend hrSec_m
                    (by fperm hreg1_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m1) hki_ro
                  have hrIv1 := roReadable_sep_extend hr_iv
                    (by fperm hreg1_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m1) hki_ro
                  have hm1_hs : (Eq (hs.At hsPtr) ⋆ (region 0#64 1 ⋆ R ⋆ Eq (keys.key.At p_k) ⋆
                      region (p_k + BitVec.ofNat 64 c.keyLen) (32 - c.keyLen) ⋆
                      region p_iv_s 12)) m1 := by
                    have := sep_mono (fun _ heq => heq ▸ hm)
                      (by fperm hm1 : (Eq m ⋆ (Eq (keys.key.At p_k) ⋆
                        region (p_k + BitVec.ofNat 64 c.keyLen) (32 - c.keyLen) ⋆
                        region p_iv_s 12)) m1)
                    fperm this
                  sym =>
                    fsteps; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                      dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                      refine ⟨secBs, Tls13.labelIv, _, hsecBsL, by decide,
                        by rw [add_sext0, ← hpiv]; fperm hm1, hrSec1, hrIv1, ?_⟩
                      rw [ite_eq_left ⟨by cases c <;> decide, by decide,
                        Or.inr (by rw [add_sext0, ← hpiv]; exact hpiv_nz), hsec_nz, Or.inr hnz_iv⟩]
                      intro m2 hm2; rw [add_sext0, ← hpiv] at hm2
                      change (Eq (keys.iv.At p_iv_s) ⋆ _) m2 at hm2
                      have hm2_hs : (Eq (hs.At hsPtr) ⋆ (region 0#64 1 ⋆ R ⋆ Eq (keys.key.At p_k) ⋆
                          region (p_k + BitVec.ofNat 64 c.keyLen) (32 - c.keyLen) ⋆
                          Eq (keys.iv.At p_iv_s))) m2 := by
                        have := sep_mono (fun _ heq => heq ▸ hm)
                          (by fperm hm2 : (Eq m ⋆ (Eq (keys.key.At p_k) ⋆
                            region (p_k + BitVec.ofNat 64 c.keyLen) (32 - c.keyLen) ⋆
                            Eq (keys.iv.At p_iv_s))) m2)
                        fperm this
                      have hsecl_bv : secLen = BitVec.ofNat 64 c.hash.digestLen := by
                        apply BitVec.eq_of_toNat_eq
                        rw [hsecl_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      by_cases hrd : isRead ≠ 0#32
                      · simp only [hrd] at hloc
                        sym =>
                          fsteps; ftactic =>
                            have hfoc := hs_focus_field (off := 296) (n := 608) (by decide)
                              (SSL_HANDSHAKE.slice_read_aead hs) hm2_hs
                            refine FC.Head.head_wpRoInd_call rfl (hAeadInit _ _ _ _ ?_)
                            dsimp only [bsslAeadCtxInitSpec, vals, Arg.val]
                            refine ⟨hs.read_aead, keys.key, keys.iv, _, by rw [hkeyL, hklen_to],
                              hivL, by rw [add_sext0, add_sext0, ← hpk, ← hpiv]
                                       dsimp only [AeadCtxMem, SSL_AEAD_CTX.At]
                                       fperm [hsFieldFrame] hfoc,
                              fun ok actx' m3 hok_p hm3 => ?_⟩
                            rw [add_sext0, add_sext0, ← hpk, ← hpiv] at hm3
                            dsimp only [AeadCtxMem, SSL_AEAD_CTX.At] at hm3
                            rw [show (296 : BitVec 64) = 296#64 from rfl] at hm3
                            have hrep := hs_repack_field (hs' := hs.set_read_aead actx')
                              (SSL_AEAD_CTX.toBytes_length actx') (by decide)
                              (SSL_HANDSHAKE.set_read_aead_toBytes hs _)
                              (by fperm [hsFieldFrame] hm3)
                            have hok_p' := aead_ok_norm hok_p
                            by_cases hok0 : ok = 0#32
                            · subst hok0
                              have hreg3 := keys_iv_to_regions hkeyL hivL hklen_le32 (by fperm hrep)
                              sym => fsteps; ftactic =>
                                refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv
                                  hreg3 fun mf1 mf2 _ hmf1 hmf2 hR2 => by
                                    sym => fsteps; ftactic =>
                                      refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                                        refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                                        dsimp only [wpRoInd, vals, Arg.val]
                                        have hq := hQ_post 0#32 actx' mf2 hok_p'
                                        simp only [hrd, ↓reduceIte] at hq; exact hq (by fperm hR2)
                            · sym =>
                                fsteps; ftactic =>
                                  have hloc1 := setTrafficKeySec_set_aead (actx' := actx') true hloc
                                  simp only [↓reduceIte] at hloc1
                                  rw [add_sext0, hsecl_bv]
                                  refine hs_memcpy_to_prefix48 hMemcpy hsecBsL hhl_le48 (by decide)
                                    (SSL_HANDSHAKE.slice_read_traffic_secret _)
                                    (SSL_HANDSHAKE.set_read_traffic_secret_toBytes _ _) hloc1
                                    (by fperm hrep) fun m4 hm4 => ?_
                                  have hreg4 :=
                                    keys_iv_to_regions hkeyL hivL hklen_le32 (by fperm hm4)
                                  sym => fsteps; ftactic =>
                                    refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv
                                      hreg4 fun mf1 mf2 _ hmf1 hmf2 hR2 => by
                                        sym => fsteps; ftactic =>
                                          refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                                            refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                                            dsimp only [wpRoInd, vals, Arg.val]
                                            have hq := hQ_post ok actx' mf2 hok_p'
                                            simp only [hrd, not_false_eq_true, hok0, ↓reduceIte]
                                              at hq
                                            exact hq (by fperm hR2)
                      · have hwr : isRead = 0#32 := Classical.byContradiction fun h => hrd h
                        subst hwr; simp only [not_true_eq_false, ↓reduceIte] at hloc
                        sym =>
                          fsteps; ftactic =>
                            have hfoc := hs_focus_field (off := 904) (n := 608) (by decide)
                              (SSL_HANDSHAKE.slice_write_aead hs) hm2_hs
                            refine FC.Head.head_wpRoInd_call rfl (hAeadInit _ _ _ _ ?_)
                            dsimp only [bsslAeadCtxInitSpec, vals, Arg.val]
                            refine ⟨hs.write_aead, keys.key, keys.iv, _, by rw [hkeyL, hklen_to],
                              hivL, by rw [add_sext0, add_sext0, ← hpk, ← hpiv]
                                       dsimp only [AeadCtxMem, SSL_AEAD_CTX.At]
                                       fperm [hsFieldFrame] hfoc,
                              fun ok actx' m3 hok_p hm3 => ?_⟩
                            rw [add_sext0, add_sext0, ← hpk, ← hpiv] at hm3
                            dsimp only [AeadCtxMem, SSL_AEAD_CTX.At] at hm3
                            rw [show (904 : BitVec 64) = 904#64 from rfl] at hm3
                            have hrep := hs_repack_field (hs' := hs.set_write_aead actx')
                              (SSL_AEAD_CTX.toBytes_length actx') (by decide)
                              (SSL_HANDSHAKE.set_write_aead_toBytes hs _)
                              (by fperm [hsFieldFrame] hm3)
                            have hok_p' := aead_ok_norm hok_p
                            by_cases hok0 : ok = 0#32
                            · subst hok0
                              have hreg3 := keys_iv_to_regions hkeyL hivL hklen_le32 (by fperm hrep)
                              sym => fsteps; ftactic =>
                                refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv
                                  hreg3 fun mf1 mf2 _ hmf1 hmf2 hR2 => by
                                    sym => fsteps; ftactic =>
                                      refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                                        refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                                        dsimp only [wpRoInd, vals, Arg.val]
                                        have hq := hQ_post 0#32 actx' mf2 hok_p'
                                        simp only [not_true_eq_false, ↓reduceIte] at hq
                                        exact hq (by fperm hR2)
                            · sym =>
                                fsteps; ftactic =>
                                  have hloc1 :=
                                    setTrafficKeySec_set_aead (actx' := actx') false hloc
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hloc1
                                  rw [add_sext0, hsecl_bv]
                                  refine hs_memcpy_to_prefix48 hMemcpy hsecBsL hhl_le48 (by decide)
                                    (SSL_HANDSHAKE.slice_write_traffic_secret _)
                                    (SSL_HANDSHAKE.set_write_traffic_secret_toBytes _ _) hloc1
                                    (by fperm hrep) fun m4 hm4 => ?_
                                  have hreg4 :=
                                    keys_iv_to_regions hkeyL hivL hklen_le32 (by fperm hm4)
                                  sym => fsteps; ftactic =>
                                    refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv
                                      hreg4 fun mf1 mf2 _ hmf1 hmf2 hR2 => by
                                        sym => fsteps; ftactic =>
                                          refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                                            refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                                            dsimp only [wpRoInd, vals, Arg.val]
                                            have hq := hQ_post ok actx' mf2 hok_p'
                                            simp only [hok0, not_true_eq_false, ↓reduceIte] at hq
                                            exact hq (by fperm hR2)
      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits]
      rcases hkl_ok with hkl_v | hkl_v
      · rw [hkl_v]; exact ⟨fun h => absurd h (by decide), fun _ => hJ⟩
      · rw [hkl_v]
        exact ⟨fun _ => ⟨fun h => absurd h (by decide), fun _ => hJ⟩,
          fun h => absurd h (by decide)⟩

/-- `bssl_tls13_set_read_state` calls `bssl_tls13_set_traffic_key(hs, 1, sec, len)`. -/
@[expose] public def bsslTls13SetReadStateSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, secPtr, secLen, ()) m Q X =>
    bsslTls13SetTrafficKeySpec ro (hsPtr, 1#32, secPtr, secLen, ()) m Q X

public theorem bssl_tls13_set_read_state_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSet : Γ.Has "bssl_tls13_set_traffic_key" (bsslTls13SetTrafficKeySpec ro)) :
    ∀ a m Q X, bsslTls13SetReadStateSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_set_read_state_body a m Q X := by
  rintro ⟨hsPtr, secPtr, secLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_tls13_set_read_state_body
  exact FC.Head.head_wpRoInd_call rfl (hSet _ _ _ _ hspec)

/-- `bssl_tls13_set_write_state` calls `bssl_tls13_set_traffic_key(hs, 0, sec, len)`. -/
@[expose] public def bsslTls13SetWriteStateSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, secPtr, secLen, ()) m Q X =>
    bsslTls13SetTrafficKeySpec ro (hsPtr, 0#32, secPtr, secLen, ()) m Q X

public theorem bssl_tls13_set_write_state_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSet : Γ.Has "bssl_tls13_set_traffic_key" (bsslTls13SetTrafficKeySpec ro)) :
    ∀ a m Q X, bsslTls13SetWriteStateSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_set_write_state_body a m Q X := by
  rintro ⟨hsPtr, secPtr, secLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_tls13_set_write_state_body
  exact FC.Head.head_wpRoInd_call rfl (hSet _ _ _ _ hspec)

#assert_std3 c0ArrBytes_length
#assert_std3 c0ArrBytes_ofBytes
#assert_std3 c0ArrBytes_zero
#assert_std3 c0ArrBytes_setPrefix
#assert_std3 c0ArrBytes_setPrefix_take
#assert_std3 hashCtxZero_toBytes
#assert_std3 cipherIdToCipher?_eq_some_iff
#assert_std3 cipherIdToCipher?_cases
#assert_std3 mem_inter_empty_iff
#assert_std3 roReadable_nil
#assert_std3 roReadable_of_mem
#assert_std3 roReadable_of_ro
#assert_std3 roReadable_take
#assert_std3 roReadable_sep_extend
#assert_std3 bytes_inter_ro_same_len
#assert_std3 sep_region_split_eq
#assert_std3 bytes_At_to_region
#assert_std3 cell64_to_region_8
#assert_std3 pop_stack_1
#assert_std3 add_sext0
#assert_std3 bytes_slice_focus
#assert_std3 bytes_slice_repack
#assert_std3 wpRoInd_zero_init_eq
#assert_std3 roHasBytes_take_readable
#assert_std3 bssl_memcpy_u8_flex_wp
#assert_std3 ks_valid_cipher_wp
#assert_std3 bssl_hs_hkdf_extract_wp
#assert_std3 bssl_hs_derive_secret_wp
#assert_std3 bssl_hs_expand_empty_wp
#assert_std3 mem0_of_region0
#assert_std3 stackalloc_ne_null_of_mem0
#assert_std3 hs_field_ne_null
#assert_std3 hs_focus_field
#assert_std3 hs_repack_field
#assert_std3 hs_focus_prefix48
#assert_std3 hs_repack_prefix48
#assert_std3 hs_roReadable_prefix48
#assert_std3 region_ne_null_of_mem0
#assert_std3 region_inter_ro_of_mem_disj
#assert_std3 focus_stack1
#assert_std3 focus_stack2
#assert_std3 focus_stack4
#assert_std3 bssl_tls13_init_key_schedule_wp
#assert_std3 bssl_tls13_advance_key_schedule_wp
#assert_std3 bssl_tls13_set_traffic_key_wp
#assert_std3 bssl_tls13_set_read_state_wp
#assert_std3 bssl_tls13_set_write_state_wp

end

end LeanQbe.T.Examples.BoringSsl.Proofs.KeySchedule


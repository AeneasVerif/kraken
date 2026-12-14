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
public import LeanQbe.T.WPGen
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Crypto.Sha512.CtxProofs
public import LeanQbe.T.Examples.Crypto.Ed25519.Proofs1
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
import LeanQbe.T.Examples.BoringSsl.Proofs.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL Asymmetric Crypto & X.509 v3 DER FrameCalc V2.9 Proofs (`Proofs.Asymmetric`)

FrameCalc V2.9 weakest-precondition (`Func.wpRoInd`), DOIT hardware safety, constant-time
(`Func.IsCTRo`), and non-vacuous verification for `LeanQbe.T.Examples.BoringSsl.Asymmetric`
(`<= std3`, `0` ISA imports):
1. Static DOIT safety across all 22 `bssl_asym_fns`, `asym_load_u64_le` WP + `Func.IsCTRo`, and
   RFC 8032 §5.1.7 Ed25519 scalar canonicality (`bssl_ed25519_scalar_is_canonical`, `S < edL`).
2. 3-part SHA-512 (`asym_sha512_3part`) functional WP + error-path stack zeroization.
3. RFC 8032 §5.1.7 Ed25519 verification (`bssl_ed25519_verify`) and RFC 8032 §5.1.6 deterministic
   Ed25519 signing (`bssl_ed25519_sign`) with unconditional 10-buffer stack zeroization, plus pure
   RFC 8032 spec soundness lemmas (`ed25519SignSpec_length`, non-canonical & bad-length rejection).
4. Fail-closed null-CA X.509 Ed25519 DER verification (`bssl_x509_verify_ed25519_der`,
   `bssl_x509_verify_ed25519_ca_depth_der`, `bssl_x509_verify_ed25519_ca_der`) and concrete
   non-vacuous witnesses.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha512.Ctx
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.Asymmetric
open scoped LeanQbe.T.FC

/-! ## 0. Shared Memory Predicates, External Callee Specs, & FrameCalc Helpers -/

public section

/-- Read-only slice containment: bytes `bs` are present at `p` in heap `m`. -/
@[expose] public def memHasBytes (p : BitVec 64) (bs : List UInt8) (m : Mem 64) : Prop :=
  ∃ Rb : Mem 64 → Prop, (bytes p bs ⋆ Rb) m

/-- 16-byte `CBS` struct heap predicate (`data` at `+0`, `len` at `+8`). -/
@[expose] public def cbsMem (p data len : BitVec 64) : Mem 64 → Prop :=
  cell64 p data ⋆ cell64 (p + 8#64) len

/-- 16-byte `CRYPTO_IVEC` struct heap predicate (`in` at `+0`, `len` at `+8`). -/
@[expose] public def ivecMem (p inp len : BitVec 64) : Mem 64 → Prop :=
  cell64 p inp ⋆ cell64 (p + 8#64) len

/-- 48-byte `CRYPTO_IVEC[3]` array heap predicate. -/
@[expose] public def ivec3Mem (p d0 l0 d1 l1 d2 l2 : BitVec 64) : Mem 64 → Prop :=
  ivecMem p d0 l0 ⋆ ivecMem (p + 16#64) d1 l1 ⋆ ivecMem (p + 32#64) d2 l2

/-- Read-only 48-byte `CRYPTO_IVEC[3]` containment in heap `m`. -/
@[expose] public def memHasIvec3 (p d0 l0 d1 l1 d2 l2 : BitVec 64) (m : Mem 64) : Prop :=
  ∃ Rv : Mem 64 → Prop, (ivec3Mem p d0 l0 d1 l1 d2 l2 ⋆ Rv) m

/-- External spec for `bssl_memcpy_u8(dst, src, n)`. -/
@[expose] public def bsslMemcpySpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, n, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = n.toNat ∧ n.toNat < 2 ^ 64 ∧ (region dst n.toNat ⋆ R) m ∧
      memHasBytes src bs m ∧ ∀ m', (bytes dst bs ⋆ R) m' → Q () m'

/-- External spec for `bssl_memzero_u8(dst, n)`. -/
@[expose] public def bsslMemzeroSpec : Spec [i64, i64] [] :=
  fun (dst, n, ()) m Q _ =>
    ∃ R : Mem 64 → Prop, n.toNat < 2 ^ 64 ∧ (region dst n.toNat ⋆ R) m ∧
      ∀ m', (bytes dst (List.replicate n.toNat 0) ⋆ R) m' → Q () m'

/-- External spec for `bssl_ct_memeq(a, b, n)` (read-only, permits aliasing). -/
@[expose] public def bsslCtMemeqSpec : Spec [i64, i64, i64] [i64] :=
  fun (a, b, n, ()) m Q _ =>
    ∃ (xs ys : List UInt8), xs.length = n.toNat ∧ ys.length = n.toNat ∧ n.toNat < 2 ^ 64 ∧
      memHasBytes a xs m ∧ memHasBytes b ys m ∧ Q (if xs = ys then 1#64 else 0#64, ()) m

/-- External spec for `bssl_cbs_init(cbs, data, len)`. -/
@[expose] public def bsslCbsInitSpec : Spec [i64, i64, i64] [] :=
  fun (cbs, data, len, ()) m Q _ =>
    ∃ R : Mem 64 → Prop, (region cbs 16 ⋆ R) m ∧ ∀ m', (cbsMem cbs data len ⋆ R) m' → Q () m'

end

private theorem roState_empty_ext (ro : RoState) : RoState.empty.Extends ro :=
  { addr_mono := fun _ _ h => nomatch h
    mem_mono := fun _ _ h => by simp only [RoState.empty, getElem?_empty] at h; exact nomatch h }

private theorem wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {as rs : List Ty}
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRo_to_wpRoInd (f Val Cont xs) m (Func.wpRo_mono_ro (roState_empty_ext ro)
    (fun _ _ _ _ _ _ _ hG => hG) ((Func.wp_iff_wpRo_empty Γ f xs m Q X).mp h))

private theorem sep_exists_split {A B : Mem 64 → Prop} {m_out : Mem 64} (h : (A ⋆ B) m_out) :
    ∃ m', (Eq m' ⋆ B) m_out ∧ A m' := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h
  exact ⟨ml, sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr⟩, hml⟩

private theorem sep_subst_eq_l {A B : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h1 : (Eq m0 ⋆ A) m1) (h2 : B m0) : (B ⋆ A) m1 := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨ml, mr, hu, hd, hml ▸ h2, hmr⟩

private theorem bytes_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (bytes p bs ⋆ R) m) :
    (region p n ⋆ R) m := sep_mono (fun _ h => hl ▸ bytes_to_region h) hm

private theorem memHasBytes_of_sep {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (bytes p bs ⋆ R) m) : memHasBytes p bs m := ⟨R, h⟩

private theorem memHasBytes_lift {p : BitVec 64} {bs : List UInt8} {A : Mem 64 → Prop}
    {m0 m1 : Mem 64} (hm : (Eq m0 ⋆ A) m1) (hb : memHasBytes p bs m0) : memHasBytes p bs m1 := by
  obtain ⟨Rb, hRb⟩ := hb; exact ⟨Rb ⋆ A, by have h := sep_subst_eq_l hm hRb; fperm h⟩

private theorem memHasBytes_slice {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (h : memHasBytes p bs m) {off len : Nat} (hle : off + len ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    memHasBytes (p + BitVec.ofNat 64 off) ((bs.drop off).take len) m := by
  obtain ⟨R, hm⟩ := h
  have h1 : bs = bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) := by
    have ha := List.take_append_drop off bs; have hb := List.take_append_drop len (bs.drop off)
    rw [List.drop_drop] at hb; rw [List.append_assoc, hb, ha]
  have l1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have l2 : ((bs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  unfold bytes at hm
  rw [h1, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1, l2]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take off).length) (by simp [l2]; omega),
    l1, l2] at hm
  exact ⟨bytes p (bs.take off) ⋆ bytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 len)
    (bs.drop (off + len)) ⋆ R, by unfold bytes; fperm hm⟩

private theorem load_byte_of_memHasBytes {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hb : memHasBytes p bs m) {i : Nat} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  have hs := memHasBytes_slice hb (off := i) (len := 1) (by omega) hfit
  rw [show (bs.drop i).take 1 = [bs[i]'hi] by rw [List.drop_eq_getElem_cons hi]; rfl] at hs
  obtain ⟨R, hm⟩ := hs
  have hld := Mem.loadInt_sep [bs[i]'hi] (p + BitVec.ofNat 64 i) 1 R m hm rfl (by decide)
  simp only [loadVal, Ty.bytes, Ty.size, i8, hld, Option.bind_some, ofBits]; congr 1
  rw [show Int.ofBytes [bs[i]'hi] = ((bs[i]'hi).toNat : Int) by simp [Int.ofBytes]]
  apply BitVec.eq_of_toNat_eq; simp [UInt8.toNat_toBitVec]

private theorem region_to_cbsMem {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) : ∃ d l : BitVec 64, (cbsMem p d l ⋆ R) m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := p) (by decide)] at hm
  obtain ⟨d, hd⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hm : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ R)) m))
  have hd' : (cell64 p d ⋆ (region (p + 8#64) 8 ⋆ R)) m := by simpa only [← cell64_eq_cell] using hd
  obtain ⟨l, hl⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hd' : (region (p + 8#64) 8 ⋆ (cell64 p d ⋆ R)) m))
  have hl' : (cell64 (p + 8#64) l ⋆ (cell64 p d ⋆ R)) m := by simpa only [← cell64_eq_cell] using hl
  exact ⟨d, l, by unfold cbsMem; fperm hl'⟩

private theorem cbsMem_to_region {p d l : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cbsMem p d l ⋆ R) m) : (region p 16 ⋆ R) m := by
  unfold cbsMem at hm; rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := p) (by decide)]
  have h1 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm hm : (cell64 p d ⋆ (cell64 (p + 8#64) l ⋆ R)) m)
  have h2 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm h1 : (cell64 (p + 8#64) l ⋆ (region p 8 ⋆ R)) m)
  fperm h2

private theorem region_to_ivec3Mem {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 48 ⋆ R) m) :
    ∃ d0 l0 d1 l1 d2 l2 : BitVec 64, (ivec3Mem p d0 l0 d1 l1 d2 l2 ⋆ R) m := by
  rw [show (48 : Nat) = 16 + 32 from rfl, region_split (a := p) (by decide),
    show (32 : Nat) = 16 + 16 from rfl, region_split (a := p + 16#64) (by decide),
    show p + 16#64 + 16#64 = p + 32#64 from by bv_omega] at hm
  obtain ⟨d0, l0, h0⟩ := region_to_cbsMem (p := p) (by fperm hm)
  obtain ⟨d1, l1, h1⟩ := region_to_cbsMem (p := p + 16#64) (by fperm h0)
  obtain ⟨d2, l2, h2⟩ := region_to_cbsMem (p := p + 32#64) (by fperm h1)
  exact ⟨d0, l0, d1, l1, d2, l2, by unfold ivec3Mem ivecMem cbsMem at *; fperm h2⟩

private theorem ivec3Mem_to_region {p d0 l0 d1 l1 d2 l2 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (ivec3Mem p d0 l0 d1 l1 d2 l2 ⋆ R) m) : (region p 48 ⋆ R) m := by
  rw [show (48 : Nat) = 16 + 32 from rfl, region_split (a := p) (by decide),
    show (32 : Nat) = 16 + 16 from rfl, region_split (a := p + 16#64) (by decide),
    show p + 16#64 + 16#64 = p + 32#64 from by bv_omega]
  have h1 := cbsMem_to_region (p := p) (d := d0) (l := l0) (by
    unfold ivec3Mem ivecMem cbsMem at *; fperm hm)
  have h2 := cbsMem_to_region (p := p + 16#64) (d := d1) (l := l1) (by
    unfold cbsMem; fperm h1)
  have h3 := cbsMem_to_region (p := p + 32#64) (d := d2) (l := l2) (by
    unfold cbsMem; fperm h2)
  fperm h3

private theorem load_cell64_of_sep {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : loadVal m i64 p = some v := by
  rw [cell64_eq_cell] at hm; exact loadVal_cell (t := i64) (by decide) hm

private theorem array64_to_region_sep {p : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 p ws ⋆ R) m) (hl : 8 * ws.length = n)
    (hfit : n ≤ 2 ^ 64) : (region p n ⋆ R) m := by
  subst hl; exact sep_mono (fun _ h => array64_to_region hfit h) hm

private theorem bytes_nil_eq_emp (p : BitVec 64) : bytes p [] = emp := by
  unfold bytes; rw [← eq_nil_At]

private theorem bytes_split_sep {p : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) :
    (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 k) (bs.drop k) ⋆ R) m := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have hsp : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  unfold bytes at hm ⊢
  rw [hsp, Mem.At_append_sep _ _ p (by simp [List.length_take, List.length_drop]; omega), hlen]
    at hm
  fperm hm

private theorem bytes_append_sep {p : BitVec 64} {a b : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : a.length + b.length ≤ 2 ^ 64)
    (hm : (bytes p a ⋆ bytes (p + BitVec.ofNat 64 a.length) b ⋆ R) m) :
    (bytes p (a ++ b) ⋆ R) m := by
  unfold bytes at hm ⊢
  rw [Mem.At_append_sep a b p hfit]; fperm hm

private theorem region_split_sep {p : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : a + b ≤ 2 ^ 64) (hm : (region p (a + b) ⋆ R) m) :
    (region p a ⋆ region (p + BitVec.ofNat 64 a) b ⋆ R) m := by
  rw [region_split hfit] at hm; fperm hm

private theorem region_merge_sep {p : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : a + b ≤ 2 ^ 64) (hm : (region p a ⋆ region (p + BitVec.ofNat 64 a) b ⋆ R) m) :
    (region p (a + b) ⋆ R) m := by
  rw [region_split hfit]; fperm hm

private theorem bv_u8_clamp0 (b : UInt8) :
    UInt8.ofBitVec ((BitVec.setWidth 32 b.toBitVec &&& 248#32).setWidth 8) = b &&& 0xf8 := by
  apply UInt8.eq_of_toBitVec_eq; ext i _; simp [UInt8.toBitVec_and]

private theorem bv_u8_clamp31 (b : UInt8) :
    UInt8.ofBitVec (((BitVec.setWidth 32 b.toBitVec &&& 127#32) ||| 64#32).setWidth 8) =
      (b &&& 0x7f) ||| 0x40 := by
  apply UInt8.eq_of_toBitVec_eq; ext i _; simp [UInt8.toBitVec_and, UInt8.toBitVec_or]

private theorem wp_jnz_ne0_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var 1#32, Arg.imm 0#32, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun _ => ht, fun hf => absurd hf (by decide)⟩

private theorem sep_eq_memHasBytes_split {p : BitVec 64} {bs : List UInt8}
    {A : Mem 64 → Prop} {m0 m : Mem 64} (hm : (A ⋆ Eq m0) m) (hb : memHasBytes p bs m0) :
    ∃ m_rb : Mem 64, (bytes p bs ⋆ A ⋆ Eq m_rb) m ∧
      ∀ (A' : Mem 64 → Prop) (m' : Mem 64), (bytes p bs ⋆ A' ⋆ Eq m_rb) m' → (A' ⋆ Eq m0) m' := by
  obtain ⟨Rb, hRb⟩ := hb; obtain ⟨ml, mr, hu, hd, hml, _⟩ := sep_iff.mp hRb
  have hm0 : (bytes p bs ⋆ Eq mr) m0 := sep_iff.mpr ⟨ml, mr, hu, hd, hml, rfl⟩
  have hsplit : (A ⋆ (bytes p bs ⋆ Eq mr)) m := by
    have h2 := sep_subst_eq_l (by fperm hm : (Eq m0 ⋆ A) m) hm0; fperm h2
  refine ⟨mr, by fperm hsplit, fun A' m' h' => ?_⟩
  obtain ⟨mA, mB, hu1, hd1, hA, hB⟩ := sep_iff.mp (by fperm h' : (A' ⋆ (bytes p bs ⋆ Eq mr)) m')
  obtain ⟨ml', mr', hu2, _, hml', hmr'⟩ := sep_iff.mp hB
  have hBeq : mB = m0 := by rw [← hu2, ← (hml' : bs.At p = ml'), ← (hmr' : mr = mr'), hml, hu]
  exact sep_iff.mpr ⟨mA, mB, hu1, hd1, hA, hBeq.symm⟩

private theorem store_region_off {t : Ty} {w : Nat} (ht : t = Ty.bits w) {b : Nat}
    (hb : t.bytes = b) (hb8 : 8 * b = w) {p : BitVec 64} {n off : Nat}
    (hfit : off + b ≤ n) (hn : n ≤ 2 ^ 64) (v : BitVec w)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    storeOk m t (p + BitVec.ofNat 64 off) ∧
      (region p n ⋆ R) (storeMem m t (p + BitVec.ofNat 64 off) (ht ▸ v)) := by
  subst ht; subst hb
  obtain ⟨bs, hlen, hbm⟩ := sep_region_to_bytes (a := p) (n := n) (R := R) hm
  let nb := (Ty.bits w).bytes
  have h1 : bs = bs.take off ++ (bs.drop off).take nb ++ bs.drop (off + nb) := by
    have ha := List.take_append_drop off bs; have hbb := List.take_append_drop nb (bs.drop off)
    rw [List.drop_drop] at hbb; rw [List.append_assoc, hbb, ha]
  have l1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have l2 : ((bs.drop off).take nb).length = nb := by rw [List.length_take, List.length_drop]; omega
  unfold bytes at hbm
  rw [h1, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1, l2]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take off).length) (by simp [l2]; omega),
    l1, l2] at hbm
  have hm1 : (bytes (p + BitVec.ofNat 64 off) ((bs.drop off).take nb) ⋆
      (bytes p (bs.take off) ⋆ bytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 nb)
        (bs.drop (off + nb)) ⋆ R)) m := by unfold bytes; fperm hbm
  have hld := Mem.loadInt_sep _ (p + BitVec.ofNat 64 off) nb _ m hm1 l2 (by omega)
  have hst := Mem.storeInt_sep (p + BitVec.ofNat 64 off) nb _ _ m ⟨hm1, l2⟩ v.toInt
  refine ⟨⟨_, hld⟩, bytes_to_region_sep (bs := bs.take off ++ Int.toBytes nb v.toInt ++
      bs.drop (off + nb)) (by simp [l1, Int.toBytes_length]; omega) ?_⟩
  unfold bytes
  rw [List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1, Int.toBytes_length]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take off).length)
      (by simp [Int.toBytes_length]; omega), l1, Int.toBytes_length]
  dsimp only [storeMem, toBits]; rw [show (v.setWidth (8 * nb)).toInt = v.toInt by
    rw [hb8, BitVec.setWidth_eq]]
  unfold bytes at hst; fperm hst

private theorem store_byte_in_bytes {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (i : Nat) (v : BitVec 8) (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) :
    storeOk m i8 (p + BitVec.ofNat 64 i) ∧
      (bytes p (bs.set i (UInt8.ofBitVec v)) ⋆ R) (storeMem m i8 (p + BitVec.ofNat 64 i) v) := by
  have hsp : bs = bs.take i ++ [bs[i]'hi] ++ bs.drop (i + 1) := by
    have h1 := List.take_append_drop i bs; rw [List.drop_eq_getElem_cons hi] at h1
    exact h1.symm.trans (by simp)
  have hsp2 : bs.set i (UInt8.ofBitVec v) = bs.take i ++ [UInt8.ofBitVec v] ++ bs.drop (i + 1) := by
    have h1 := List.set_eq_take_append_cons_drop (l := bs) (i := i) (a := UInt8.ofBitVec v)
    rw [ite_eq_left hi] at h1; simpa [List.append_assoc] using h1
  have l1 : (bs.take i).length = i := List.length_take_of_le (by omega)
  unfold bytes at hm
  rw [hsp, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take i).length) (by simp; omega), l1] at hm
  have hm1 : (bytes (p + BitVec.ofNat 64 i) [bs[i]'hi] ⋆
      (bytes p (bs.take i) ⋆ bytes (p + BitVec.ofNat 64 i + 1#64) (bs.drop (i + 1)) ⋆ R)) m := by
    unfold bytes; fperm hm
  have hld := Mem.loadInt_sep [bs[i]'hi] (p + BitVec.ofNat 64 i) 1 _ m hm1 rfl (by decide)
  have hst := Mem.storeInt_sep (p + BitVec.ofNat 64 i) 1 [bs[i]'hi] _ m ⟨hm1, rfl⟩ v.toInt
  have htb : Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
    have hv := BitVec.ofInt_ofBytes_toBytes 8 1 rfl v
    have hl1 : (Int.toBytes 1 v.toInt).length = 1 := Int.toBytes_length 1 v.toInt
    rcases hcons : Int.toBytes 1 v.toInt with _ | ⟨x, _ | _⟩ <;> try (simp [hcons] at hl1; done)
    rw [hcons, show Int.ofBytes [x] = (x.toNat : Int) by simp [Int.ofBytes]] at hv
    have hx : x = UInt8.ofBitVec v := by
      apply UInt8.eq_of_toBitVec_eq; rw [← hv]
      apply BitVec.eq_of_toNat_eq; simp [UInt8.toNat_toBitVec]
    simp [hx]
  refine ⟨⟨_, hld⟩, ?_⟩
  unfold bytes; rw [hsp2, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take i).length) (by simp; omega), l1]
  dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i8]
  rw [BitVec.setWidth_eq, ← htb]; unfold bytes at hst; fperm hst

private theorem wp_sa_region {Γ : Env} {rs ts : List Ty} {size align : Nat}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (m_all : Mem 64), (region p size ⋆ H) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p size) m_out →
          (∀ m', H' m' → wp Γ Q X (k res) m') → done res m_out) →
        wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out) (body p done) m_all) :
    wp Γ Q X (.stackalloc size align body k) m := by
  refine ⟨hok, fun p bs _ hlen m_all hmall done hdone => ?_⟩
  exact hbody p m_all
    (bytes_to_region_sep hlen (by have h := sep_subst_eq_l hmall hm; fperm h)) done
    fun res m_out H' hsep hk =>
      hdone res m_out (let ⟨m', h1, h2⟩ := sep_exists_split hsep; ⟨m', h1, hk m' h2⟩)

private theorem wp_zero_u64_0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p n ⋆ R) m) (h8 : 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) (Arg.imm 0#64) (Arg.var p) k) m := by
  have hst := store_region_off (t := i64) rfl rfl rfl (off := 0) (by omega) hn 0#64 hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst; exact ⟨hst.1, hk _ hst.2⟩

private theorem wp_zero_u64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {n : Nat} {off : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hm : (region p n ⋆ R) m) (hfit : off.toNat + 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p, Arg.imm off, ()) } fun q =>
              .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) k) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  have hst := store_region_off (t := i64) rfl rfl rfl (off := off.toNat) hfit hn 0#64 hm
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at hst; exact ⟨hst.1, hk _ hst.2⟩

private def zeroU64From {rs : List Ty} (p : Val i64) (off : Nat) :
    Nat → Expr Val Cont rs → Expr Val Cont rs
  | 0, k => k
  | n + 1, k =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p, Arg.imm (BitVec.ofNat 64 off), ()) } fun q =>
    .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) (zeroU64From p (off + 8) n k)

private theorem wp_zeroU64From {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {sz : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs} :
    ∀ {off cnt : Nat} {m : Mem 64}, (region p sz ⋆ R) m → off + 8 * cnt ≤ sz → sz ≤ 2 ^ 64 →
      (∀ m', (region p sz ⋆ R) m' → wp Γ Q X k m') →
      wp Γ Q X (zeroU64From p off cnt k) m
  | _, 0, _, hm, _, _, hk => hk _ hm
  | off, cnt + 1, _, hm, hfit, hsz, hk =>
    wp_zero_u64_off hm (by simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]; omega) hsz fun _ h1 =>
      wp_zeroU64From h1 (by omega) hsz hk

private theorem wp_sa_zeroU64 {Γ : Env} {rs ts : List Ty} {sz al cnt : Nat}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hok : StackAllocOk sz al) (hfit : 8 + 8 * cnt ≤ sz) (hsz : sz ≤ 2 ^ 64)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wp Γ Q X (k res) m') → d res m_out) →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1) :
    wp Γ Q X (.stackalloc sz al (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroU64From p 8 cnt (b p d))) k) m :=
  wp_sa_region hm hok fun p _ h0 d hd =>
    wp_zero_u64_0 h0 (by omega) hsz fun _ h1 =>
      wp_zeroU64From h1 (by omega) hsz fun _ h2 => hb p _ h2 d hd

private theorem wp_zero_u8_0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p n ⋆ R) m) (h1 : 1 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) (Arg.imm 0#8) (Arg.var p) k) m := by
  have hst := store_region_off (t := i8) rfl rfl rfl (off := 0) (by omega) hn 0#8 hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst; exact ⟨hst.1, hk _ hst.2⟩

private theorem wp_zero_bytes_loop_reg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hn : n < 2 ^ 64) (hm : (region p n ⋆ R) m)
    (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.group (sig := [[i64]])
      (fun Js => Blocks.cons (fun p_1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                    args := (Arg.var p_1.fst, Arg.imm (BitVec.ofNat 64 n), ()) } fun p_2 =>
        Expr.jnz (Arg.var p_2.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p, Arg.var p_1.fst, ()) } fun p_a =>
           Expr.store (t := i8) (Arg.imm 0#8) (Arg.var p_a.fst)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_1.fst, Arg.imm 1#64, ()) } fun p_i =>
              Expr.jump Js.fst (Arg.var p_i.fst, ())))
          cont) Blocks.nil)
      (fun Js => Expr.jump Js.fst (Arg.imm 0#64, ()))) m := by
  refine wp_while_record (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ())) (μ := fun i => n - i)
    (Inv := fun i => i ≤ n) (MemPred := fun _ => region p n) (R := R)
    (hentry := fun J hJ => by dsimp only [wp, vals, Arg.val]; exact hJ 0 m (Nat.zero_le n) hm)
    (hbody := fun J i ml hi hml ih => by
      dsimp only [Blocks.get, wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      constructor
      · intro hlt
        have hilt : i < n := by
          change (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 n) = true at hlt
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt hn, decide_eq_true_eq] at hlt; exact hlt
        obtain ⟨hst, hm'⟩ := store_region_off (t := i8) (b := 1) rfl rfl rfl (off := i)
          (by omega) (by omega) 0#8 hml
        refine ⟨hst, ?_⟩
        have hadd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        have hgoal := ih (i + 1) _ (by omega) (by omega) hm'
        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i8, i64]
        rw [← hadd] at hgoal; simpa [i8, i64] using hgoal
      · intro _; exact hk ml hml)

private theorem wp_store_cell64_at {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p v : BitVec 64) {p' old : BitVec 64} {vArg : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hp : p' = p) (hv : vArg.val = v)
    (hm : (cell64 p old ⋆ R) m) (hk : ∀ m', (cell64 p v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) vArg (Arg.var p') k) m := by
  subst p'; subst hv; obtain ⟨hst, hm'⟩ := store_cell64 vArg.val hm; exact ⟨hst, hk _ hm'⟩

private theorem wp_call_memzero {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p : BitVec 64) {p' : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) (hp : p' = p) (hn : n < 2 ^ 64)
    (hm : (region p n ⋆ R) m)
    (hk : ∀ m', (bytes p (List.replicate n 0) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
      (Arg.var p', Arg.imm (BitVec.ofNat 64 n), ()) k) m := by
  subst p'
  refine wp_call_has hZero (fun () m' => (bytes p (List.replicate n 0) ⋆ R) m') ?_
    fun () m' hm' => hk m' hm'
  dsimp only [bsslMemzeroSpec, vals, Arg.val]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact ⟨R, hn, hm, fun _ h => h⟩

private theorem wp_call_memcpy {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (dst src : BitVec 64) {dst' src' : BitVec 64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hCpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec) (hd : dst' = dst) (hs : src' = src)
    (hl : bs.length = n) (hn : n < 2 ^ 64) (hm : (region dst n ⋆ R) m) (hsrc : memHasBytes src bs m)
    (hk : ∀ m', (bytes dst bs ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
      (Arg.var dst', Arg.var src', Arg.imm (BitVec.ofNat 64 n), ()) k) m := by
  subst dst'; subst src'
  refine wp_call_has hCpy (fun () m' => (bytes dst bs ⋆ R) m') ?_ fun () m' hm' => hk m' hm'
  dsimp only [bsslMemcpySpec, vals, Arg.val]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact ⟨bs, R, hl, hn, hm, hsrc, fun _ h => h⟩

private theorem wp_call_ct_memeq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a b : BitVec 64) {a' b' : BitVec 64} {xs ys : List UInt8} {n : Nat} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hEq : Γ.Has "bssl_ct_memeq" bsslCtMemeqSpec) (ha : a' = a) (hb : b' = b)
    (hx : xs.length = n) (hy : ys.length = n) (hn : n < 2 ^ 64)
    (hmx : memHasBytes a xs m) (hmy : memHasBytes b ys m)
    (hk : wp Γ Q X (k (if xs = ys then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "bssl_ct_memeq"
      (Arg.var a', Arg.var b', Arg.var (BitVec.ofNat 64 n), ()) k) m := by
  subst a'; subst b'
  refine wp_call_has hEq (fun r m' => r.1 = (if xs = ys then 1#64 else 0#64) ∧ m' = m) ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr hm'; exact hk
  dsimp only [bsslCtMemeqSpec, vals, Arg.val]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact ⟨xs, ys, hx, hy, hn, hmx, hmy, rfl, rfl⟩

private theorem wp_call_bytes6_1in {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fname : Sym} {req0 reqOut : Nat}
    {extraOk : List UInt8 → List UInt8 → Prop} {outFn : List UInt8 → List UInt8 → List UInt8}
    (p0 pout : BitVec 64) {p0' p1 pout' : BitVec 64} {in0Bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCal : Γ.Has fname (bytes6EnvSpec req0 reqOut none extraOk outFn))
    (hp0 : p0' = p0) (hpo : pout' = pout)
    (h0 : in0Bs.length = req0) (hb0 : req0 ≤ Native.maxNativeArenaBytes)
    (hbOut : reqOut ≤ Native.maxNativeArenaBytes) (hex : extraOk in0Bs [])
    (hm : (bytes p0 in0Bs ⋆ region pout reqOut ⋆ R) m)
    (hk : ∀ m', (bytes pout (outFn in0Bs []) ⋆ bytes p0 in0Bs ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fname
      (Arg.var p0', Arg.imm (BitVec.ofNat 64 req0), Arg.var p1, Arg.imm 0#64,
       Arg.var pout', Arg.imm (BitVec.ofNat 64 reqOut), ()) k) m := by
  subst p0'; subst pout'
  obtain ⟨out0Bs, hoLen, hm0⟩ := sep_region_to_bytes (by fperm hm)
  refine wp_call_has hCal (fun r m' => r.1 = 1#64 ∧
      (bytes pout (outFn in0Bs []) ⋆ bytes p0 in0Bs ⋆ R) m') ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; exact hk m' hm'
  dsimp only [bytes6EnvSpec, vals, Arg.val]
  refine ⟨in0Bs, [], out0Bs, R, by omega, by decide, by omega, hex, ?_,
    by rw [h0], rfl, by rw [hoLen], ?_⟩
  · have h1 : (bytes p0 in0Bs ⋆ emp ⋆ bytes pout out0Bs ⋆ R) m := by rw [sep_emp]; fperm hm0
    rw [← bytes_nil_eq_emp p1] at h1; exact h1
  · intro rc outBs m' _ _ hiff h1 _ hm'
    have hrc : rc = 1#64 := hiff.mpr ⟨h0, hoLen, trivial⟩
    have hout : outBs = outFn in0Bs [] := h1 hrc; subst hrc hout
    have h2 : (bytes pout (outFn in0Bs []) ⋆ bytes p0 in0Bs ⋆ emp ⋆ R) m' := by
      rw [← bytes_nil_eq_emp p1]; exact hm'
    rw [sep_emp] at h2; exact ⟨rfl, h2⟩

private theorem wp_call_bytes6_2in {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fname : Sym} {req0 req1 reqOut : Nat}
    {extraOk : List UInt8 → List UInt8 → Prop} {outFn : List UInt8 → List UInt8 → List UInt8}
    (p0 p1 pout : BitVec 64) {p0' p1' pout' : BitVec 64} {in0Bs in1Bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCal : Γ.Has fname (bytes6EnvSpec req0 reqOut (some req1) extraOk outFn))
    (hp0 : p0' = p0) (hp1 : p1' = p1) (hpo : pout' = pout)
    (h0 : in0Bs.length = req0) (h1 : in1Bs.length = req1)
    (hb0 : req0 ≤ Native.maxNativeArenaBytes) (hb1 : req1 ≤ Native.maxNativeArenaBytes)
    (hbOut : reqOut ≤ Native.maxNativeArenaBytes) (hex : extraOk in0Bs in1Bs)
    (hm : (bytes p0 in0Bs ⋆ bytes p1 in1Bs ⋆ region pout reqOut ⋆ R) m)
    (hk : ∀ m', (bytes pout (outFn in0Bs in1Bs) ⋆ bytes p0 in0Bs ⋆ bytes p1 in1Bs ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fname
      (Arg.var p0', Arg.imm (BitVec.ofNat 64 req0), Arg.var p1', Arg.imm (BitVec.ofNat 64 req1),
       Arg.var pout', Arg.imm (BitVec.ofNat 64 reqOut), ()) k) m := by
  subst p0'; subst p1'; subst pout'
  obtain ⟨out0Bs, hoLen, hm0⟩ := sep_region_to_bytes (by fperm hm)
  refine wp_call_has hCal (fun r m' => r.1 = 1#64 ∧
      (bytes pout (outFn in0Bs in1Bs) ⋆ bytes p0 in0Bs ⋆ bytes p1 in1Bs ⋆ R) m') ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; exact hk m' hm'
  dsimp only [bytes6EnvSpec, vals, Arg.val]
  refine ⟨in0Bs, in1Bs, out0Bs, R, by omega, by omega, by omega, hex,
    by unfold bytes at hm0; fperm hm0, by rw [h0], by rw [h1], by rw [hoLen], ?_⟩
  intro rc outBs m' _ _ hiff hok _ hm'
  have hrc : rc = 1#64 := hiff.mpr ⟨h0, hoLen, h1⟩
  have hout : outBs = outFn in0Bs in1Bs := hok hrc; subst hrc hout; exact ⟨rfl, hm'⟩

private theorem wp_call_ed_decode {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (pin pout : BitVec 64) {pin' p1 pout' : BitVec 64} {inBs : List UInt8}
    {A : Mem 64 → Prop} {m0 m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hDec : Γ.Has "ed25519_point_decode_bytes" ed25519PointDecodeBytesSpec)
    (hpi : pin' = pin) (hpo : pout' = pout)
    (h32 : inBs.length = 32) (hb : memHasBytes pin inBs m0)
    (hm : ((region pout 128 ⋆ A) ⋆ Eq m0) m)
    (hkSome : ∀ P m', edPointDecode inBs = some P →
      ((bytes pout (extPointBytes P) ⋆ A) ⋆ Eq m0) m' → wp Γ Q X (k (1#64, ())) m')
    (hkNone : ∀ m', edPointDecode inBs = none →
      ((region pout 128 ⋆ A) ⋆ Eq m0) m' → wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "ed25519_point_decode_bytes"
      (Arg.var pin', Arg.imm 32#64, Arg.var p1, Arg.imm 0#64, Arg.var pout', Arg.imm 128#64, ()) k)
      m := by
  subst pin'; subst pout'
  obtain ⟨m_rb, hsplit, hrejoin⟩ := sep_eq_memHasBytes_split hm hb
  obtain ⟨out0Bs, hoLen, hm0⟩ := sep_region_to_bytes (by fperm hsplit)
  refine wp_call_has hDec (fun r m' =>
      match edPointDecode inBs with
      | some P => r.1 = 1#64 ∧ ((bytes pout (extPointBytes P) ⋆ A) ⋆ Eq m0) m'
      | none => r.1 = 0#64 ∧ ((region pout 128 ⋆ A) ⋆ Eq m0) m') ?_ ?_
  · dsimp only [ed25519PointDecodeBytesSpec, vals, Arg.val]
    refine ⟨inBs, [], out0Bs, A ⋆ Eq m_rb, by rw [h32]; decide, by decide, by rw [hoLen]; decide,
      ?_, by rw [h32], rfl, by rw [hoLen], ?_⟩
    · have h1 : (bytes pin inBs ⋆ emp ⋆ bytes pout out0Bs ⋆ (A ⋆ Eq m_rb)) m := by
        rw [sep_emp]; fperm hm0
      rw [← bytes_nil_eq_emp p1] at h1; exact h1
    · intro rc outBs m' _ _ hmatch _ hm'
      have h2 : (bytes pout outBs ⋆ bytes pin inBs ⋆ emp ⋆ (A ⋆ Eq m_rb)) m' := by
        rw [← bytes_nil_eq_emp p1]; exact hm'
      rw [sep_emp] at h2; have hres := hmatch ⟨h32, hoLen⟩
      cases hd : edPointDecode inBs with
      | none =>
        rw [hd] at hres; obtain ⟨rfl, rfl⟩ := hres
        have hreg := bytes_to_region_sep (extPointBytes_length edPointNeutral)
          (by fperm h2 : (bytes pout (extPointBytes edPointNeutral) ⋆
            (bytes pin inBs ⋆ (A ⋆ Eq m_rb))) m')
        exact ⟨rfl, hrejoin _ m' (by fperm hreg)⟩
      | some P =>
        rw [hd] at hres; obtain ⟨rfl, rfl⟩ := hres; exact ⟨rfl, hrejoin _ m' (by fperm h2)⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hpost
    cases hd : edPointDecode inBs with
    | none => rw [hd] at hpost; obtain ⟨rfl, hm'⟩ := hpost; exact hkNone m' hd hm'
    | some P => rw [hd] at hpost; obtain ⟨rfl, hm'⟩ := hpost; exact hkSome P m' hd hm'

private theorem wp_jnz_ne1_ok {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                      args := (Arg.var 1#64, Arg.imm 1#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun hf => absurd hf (by decide), fun _ => he⟩

private theorem wp_jnz_eq0_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var 1#32, Arg.imm 0#32, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun hf => absurd hf (by decide), fun _ => he⟩

private theorem wp_jnz_eq0_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {t e : Expr Val Cont rs} (hne : v ≠ 0#64) (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var v, Arg.imm 0#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun hf => absurd (beq_iff_eq.mp hf) hne, fun _ => he⟩

private theorem wp_jnz_eq0_zero {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var 0#64, Arg.imm 0#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun _ => ht, fun hf => absurd hf (by decide)⟩

private theorem wp_jnz_ugt0_pos {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {t e : Expr Val Cont rs} (hne : v ≠ 0#64) (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var v, Arg.imm 0#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  have hgt : (0#64 : BitVec 64).ult v = true := by
    simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
    exact Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun _ => ht, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩

private theorem wp_let_sext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {w1 w2 : Nat} {v : BitVec w1} {v' : BitVec w2} {k : Tup Val [Ty.bits w2] → Expr Val Cont rs}
    (hv : BitVec.signExtend w2 v = v') (hk : wp Γ Q X (k (v', ())) m) :
    wp Γ Q X (.let_ { sig := [Ty.bits w1], code := OpCode.sext w1 w2, args := (Arg.imm v, ()) } k)
      m := by
  dsimp only [wp, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1]; rwa [hv]

private theorem wp_let_trunc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {w1 w2 : Nat} {v : BitVec w1} {v' : BitVec w2} {k : Tup Val [Ty.bits w2] → Expr Val Cont rs}
    (hv : v.setWidth w2 = v') (hk : wp Γ Q X (k (v', ())) m) :
    wp Γ Q X (.let_ { sig := [Ty.bits w1], code := OpCode.trunc w1 w2, args := (Arg.imm v, ()) } k)
      m := by
  dsimp only [wp, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1]; rwa [hv]

private theorem wp_let_mul {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {v' : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hv : a.val * b.val = v') (hk : wp Γ Q X (k (v', ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, lift2, i64]; rwa [hv]

private theorem wp_let_add_0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p z : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hz : z = 0#64) (hk : wp Γ Q X (k (p, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p, Arg.var z, ()) } k) m := by
  subst hz; dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]; rwa [BitVec.add_zero]

private theorem wp_let_add_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (p + off, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p, Arg.var off, ()) } k) m := hk

private theorem wp_let_add_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (p + off, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p, Arg.imm off, ()) } k) m := hk

private theorem bv_se31 : BitVec.signExtend 64 (31 : BitVec 32) = 31#64 := by decide
private theorem bv_se32 : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
private theorem bv_m0_8 : (0#64 : BitVec 64) * 8#64 = 0#64 := by decide
private theorem bv_m0_16 : (0#64 : BitVec 64) * 16#64 = 0#64 := by decide
private theorem bv_m1_16 : (1#64 : BitVec 64) * 16#64 = 16#64 := by decide
private theorem bv_m2_16 : (2#64 : BitVec 64) * 16#64 = 32#64 := by decide

private theorem wp_sext0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } k) m :=
  wp_let_sext Base.bv64_signExtend_zero hk
private theorem wp_sext1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (1#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1#32, ()) } k) m :=
  wp_let_sext Base.bv64_signExtend_one hk
private theorem wp_sext2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (2#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2#32, ()) } k) m :=
  wp_let_sext Base.bv64_signExtend_two hk
private theorem wp_sext31 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (31#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 31#32, ()) } k) m := wp_let_sext bv_se31 hk
private theorem wp_sext32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (32#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 32#32, ()) } k) m := wp_let_sext bv_se32 hk
private theorem wp_mul_0_8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var 0#64, Arg.imm 8#64, ()) } k) m := wp_let_mul bv_m0_8 hk
private theorem wp_mul_0_16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var 0#64, Arg.imm 16#64, ()) } k) m := wp_let_mul bv_m0_16 hk
private theorem wp_mul_1_16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (16#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var 1#64, Arg.imm 16#64, ()) } k) m := wp_let_mul bv_m1_16 hk
private theorem wp_mul_2_16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (32#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var 2#64, Arg.imm 16#64, ()) } k) m := wp_let_mul bv_m2_16 hk

local macro "step_addr" : tactic => `(tactic| (
  repeat (first
    | refine wp_sext0 ?_
    | refine wp_sext1 ?_
    | refine wp_sext2 ?_
    | refine wp_sext31 ?_
    | refine wp_sext32 ?_
    | refine wp_mul_0_8 ?_
    | refine wp_mul_0_16 ?_
    | refine wp_mul_1_16 ?_
    | refine wp_mul_2_16 ?_
    | refine wp_let_add_0 rfl ?_
    | refine wp_let_add_var ?_
    | refine wp_let_add_imm ?_)))

private theorem wp_sa_z1 {Γ : Env} {rs ts : List Ty} (sz cnt : Nat)
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wp Γ Q X (k res) m') → d res m_out) →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1)
    (hfit : 8 + 8 * cnt ≤ sz := by decide) (hsz : sz < 2 ^ 31 := by decide) :
    wp Γ Q X (.stackalloc sz 1 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroU64From p 8 cnt (b p d))) k) m :=
  wp_sa_zeroU64 hm ⟨by decide, ⟨16, rfl⟩, hsz⟩ hfit (by omega) hb

private theorem wp_sa_z8 {Γ : Env} {rs ts : List Ty} (sz cnt : Nat)
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wp Γ Q X (k res) m') → d res m_out) →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1)
    (hfit : 8 + 8 * cnt ≤ sz := by decide) (hsz : sz < 2 ^ 31 := by decide) :
    wp Γ Q X (.stackalloc sz 8 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroU64From p 8 cnt (b p d))) k) m :=
  wp_sa_zeroU64 hm ⟨by decide, ⟨2, rfl⟩, hsz⟩ hfit (by omega) hb

private def ivecLenExpr {rs : List Ty} (p : Val i64) (idx : BitVec 32) (lArg : Arg Val i64)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm idx, ()) } fun s1 =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var s1.fst, Arg.imm 16#64, ()) } fun m1 =>
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p, Arg.var m1.fst, ()) } fun a1 =>
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var a1.fst, Arg.imm 8#64, ()) } fun a2 =>
  .store (t := i64) lArg (Arg.var a2.fst) k

private def ivecSlotExpr {rs : List Ty} (p : Val i64) (idx : BitVec 32) (dArg lArg : Arg Val i64)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm idx, ()) } fun s0 =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var s0.fst, Arg.imm 16#64, ()) } fun m0 =>
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p, Arg.var m0.fst, ()) } fun a0 =>
  .store (t := i64) dArg (Arg.var a0.fst) (ivecLenExpr p idx lArg k)

private theorem wp_ivec_len {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p off : BitVec 64) {idx : BitVec 32} {l : BitVec 64} {lArg : Arg Val i64}
    {old : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hoff : p + BitVec.signExtend 64 idx * 16#64 = off) (hl : lArg.val = l)
    (hm : (cell64 (off + 8#64) old ⋆ R) m)
    (hk : ∀ m', (cell64 (off + 8#64) l ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (ivecLenExpr p idx lArg k) m := by
  dsimp only [ivecLenExpr, wp, op1, op2, Op.wp, OpCode.wp, vals, lift1, lift2, i32]
  change storeOk m i64 (p + BitVec.signExtend 64 idx * 16#64 + 8#64) ∧
    wp Γ Q X k (storeMem m i64 (p + BitVec.signExtend 64 idx * 16#64 + 8#64) lArg.val)
  rw [hoff]; subst hl; obtain ⟨h1, hm1⟩ := store_cell64 lArg.val hm; exact ⟨h1, hk _ hm1⟩

private theorem wp_ivec_slot {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p off : BitVec 64) {idx : BitVec 32} {d l : BitVec 64} {dArg lArg : Arg Val i64}
    {o0 o1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hoff : p + BitVec.signExtend 64 idx * 16#64 = off)
    (hd : dArg.val = d) (hl : lArg.val = l)
    (hm : (cell64 off o0 ⋆ cell64 (off + 8#64) o1 ⋆ R) m)
    (hk : ∀ m', (cell64 off d ⋆ cell64 (off + 8#64) l ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (ivecSlotExpr p idx dArg lArg k) m := by
  dsimp only [ivecSlotExpr, wp, op1, op2, Op.wp, OpCode.wp, vals, lift1, lift2, i32]
  change storeOk m i64 (p + BitVec.signExtend 64 idx * 16#64) ∧
    wp Γ Q X (ivecLenExpr p idx lArg k)
      (storeMem m i64 (p + BitVec.signExtend 64 idx * 16#64) dArg.val)
  rw [hoff]; subst hd; subst hl
  obtain ⟨h1, hm1⟩ := store_cell64 dArg.val (by fperm hm : (cell64 off o0 ⋆ _) m)
  exact ⟨h1, wp_ivec_len p off hoff rfl (by fperm hm1) fun _ hm2 => hk _ (by fperm hm2)⟩

private theorem wp_fill_ivec3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p d0 l0 d1 l1 d2 l2 : BitVec 64) {d0A l0A d1A l1A d2A l2A : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hd0 : d0A.val = d0) (hl0 : l0A.val = l0) (hd1 : d1A.val = d1) (hl1 : l1A.val = l1)
    (hd2 : d2A.val = d2) (hl2 : l2A.val = l2) (hm : (region p 48 ⋆ R) m)
    (hk : ∀ m', (cell64 p d0 ⋆ cell64 (p + 8#64) l0 ⋆ cell64 (p + 16#64) d1 ⋆
      cell64 (p + 16#64 + 8#64) l1 ⋆ cell64 (p + 32#64) d2 ⋆
      cell64 (p + 32#64 + 8#64) l2 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (ivecSlotExpr p 0#32 d0A l0A (ivecSlotExpr p 1#32 d1A l1A
      (ivecSlotExpr p 2#32 d2A l2A k))) m := by
  obtain ⟨_, _, _, _, _, _, hIv0⟩ := region_to_ivec3Mem hm
  unfold ivec3Mem ivecMem at hIv0
  refine wp_ivec_slot p p (by simp [Base.bv64_signExtend_zero]) hd0 hl0 (by fperm hIv0)
    fun _ h1 => ?_
  refine wp_ivec_slot p (p + 16#64) (by simp [Base.bv64_signExtend_one]) hd1 hl1
    (by fperm h1) fun _ h2 => ?_
  refine wp_ivec_slot p (p + 32#64)
    (by rw [show (2#32 : BitVec 32) = (2 : BitVec 32) from rfl, Base.bv64_signExtend_two, bv_m2_16])
    hd2 hl2 (by fperm h2) fun _ h3 => hk _ (by fperm h3)

/-! ### Streaming `Sha512CtxState` Equivalence to Pure `sha512` -/

private structure Sha512AccInv (c : Sha512CtxState) (acc : List UInt8) : Prop where
  h_eq : c.h = sha512Chain acc
  p_eq : c.p = sha512Tail acc
  num_eq : c.num.toNat = c.p.length
  md_eq : c.mdLen = 64
  tot_eq : c.totalBytes = acc.length
  tot_lt : acc.length < 2 ^ 96

private theorem sha512AccInv_init : Sha512AccInv Sha512CtxState.init512 [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

private theorem sha512Chain_tail_append (acc data : List UInt8) :
    sha512Chain (acc ++ data) =
      sha512CompressBlocks ((sha512Tail acc ++ data).length / 128)
        (sha512Chain acc) (sha512Tail acc ++ data) 0 ∧
    sha512Tail (acc ++ data) =
      (sha512Tail acc ++ data).drop (128 * ((sha512Tail acc ++ data).length / 128)) := by
  let q := acc.length / 128; let full := acc.take (128 * q)
  have hfL : full.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
  have hacc : full ++ sha512Tail acc = acc := List.take_append_drop (128 * q) acc
  have hpref : sha512Chain full = sha512Chain acc := by
    have hsp := sha512CompressBlocks_split q 0 initState512 full (sha512Tail acc) 0 (by omega)
    dsimp only [sha512CompressBlocks, sha512Chain] at hsp ⊢
    rw [Nat.add_zero, hacc] at hsp; rw [hfL, Nat.mul_div_right q (by decide)]; exact hsp.symm
  have hal := sha512Chain_append_aligned full (sha512Tail acc ++ data) (by omega)
  rwa [← List.append_assoc, hacc, hpref] at hal

private theorem sha512AddLen_totalBytes (c : Sha512CtxState) (len : Nat)
    (hlen64 : len < 2 ^ 64) (hlt : c.totalBytes + len < 2 ^ 96) :
    let p := c.addLen (UInt64.ofNat len); p.1.toNat * 2 ^ 64 + p.2.toNat = c.totalBytes + len := by
  dsimp only [Sha512CtxState.addLen, Sha512CtxState.totalBytes] at hlt ⊢
  have hloLt : c.bytesLow.toNat < 2 ^ 64 := c.bytesLow.toBitVec.isLt
  have hhiLt : c.bytesHigh.toNat < 2 ^ 32 := c.bytesHigh.toBitVec.isLt
  have hlenEq : (UInt64.ofNat len).toNat = len := by simp [Nat.mod_eq_of_lt hlen64]
  have haddNat : (c.bytesLow + UInt64.ofNat len).toNat = (c.bytesLow.toNat + len) % 2 ^ 64 := by
    rw [UInt64.toNat_add, hlenEq]
  by_cases hc : c.bytesLow.toNat + len < 2 ^ 64
  · have hf : ¬ (c.bytesLow + UInt64.ofNat len < UInt64.ofNat len) := by
      rw [UInt64.lt_iff_toNat_lt, haddNat, hlenEq, Nat.mod_eq_of_lt hc]; omega
    simp only [hf, ↓reduceIte, haddNat, Nat.mod_eq_of_lt hc]; omega
  · have ht : c.bytesLow + UInt64.ofNat len < UInt64.ofNat len := by
      rw [UInt64.lt_iff_toNat_lt, haddNat, hlenEq]; omega
    have hhi1 : (c.bytesHigh + 1).toNat = c.bytesHigh.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : c.bytesHigh.toNat + 1 < 2 ^ 32)]
    simp only [ht, ↓reduceIte, hhi1, haddNat]; omega

private theorem sha512AccInv_update {c : Sha512CtxState} {acc data : List UInt8}
    (h : Sha512AccInv c acc) (hlen64 : data.length < 2 ^ 64)
    (hlt : acc.length + data.length < 2 ^ 96) : Sha512AccInv (c.update data) (acc ++ data) := by
  by_cases he : data.isEmpty
  · have hnil : data = [] := List.isEmpty_iff.mp he; subst hnil
    simpa [Sha512CtxState.update] using h
  · have hct := sha512Chain_tail_append acc data
    have hadd := sha512AddLen_totalBytes c data.length hlen64 (h.tot_eq.symm ▸ hlt)
    dsimp only [Sha512CtxState.update]; rw [ite_eq_right he]
    exact ⟨by dsimp only; rw [h.h_eq, h.p_eq, hct.1], by dsimp only; rw [h.p_eq, hct.2],
      by dsimp only; simp [UInt16.toNat_ofNat']; omega, h.md_eq,
      by have htot := h.tot_eq; dsimp only [Sha512CtxState.totalBytes] at hadd htot ⊢
         rw [hadd, htot, List.length_append],
      by rw [List.length_append]; exact hlt⟩

private theorem sha512AccInv_final {c : Sha512CtxState} {acc : List UInt8}
    (h : Sha512AccInv c acc) : c.final = sha512 acc := by
  dsimp only [Sha512CtxState.final, sha512FinalizeTail]; rw [h.h_eq, h.p_eq, h.tot_eq, h.md_eq]
  have hl : (if (sha512Tail acc).length < 112 then
      sha512Compress (sha512Chain acc)
        ((packPaddedBlock (sha512Tail acc) 0x80).withBitLen
          (BitVec.ofNat 64 (8 * acc.length / 2 ^ 64)) (BitVec.ofNat 64 (8 * acc.length)))
    else
      sha512Compress (sha512Compress (sha512Chain acc) (packPaddedBlock (sha512Tail acc) 0x80))
        (lenOnlyBlock (BitVec.ofNat 64 (8 * acc.length / 2 ^ 64))
          (BitVec.ofNat 64 (8 * acc.length)))).toBytesBE.length = 64 := by
    simp [State512.toBytesBE, u64ToBytesBE]
  rw [show (64 : UInt16).toNat = 64 from rfl, List.take_of_length_le (by omega)]
  exact sha512_eq_stream_final acc

/-! ## 1. DOIT Safety, `asym_load_u64_le`, & RFC 8032 Ed25519 Scalar Canonicality -/

public section

/-- All 22 functions in `bssl_asym_fns` pass static DOIT hardware safety (`fnIsDoitSafe`). -/
public theorem bssl_asym_fns_doit : bssl_asym_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- `bssl_ed25519_scalar_is_canonical` passes static DOIT hardware safety. -/
public theorem bssl_ed25519_scalar_is_canonical_doit :
    fnIsDoitSafe ⟨"bssl_ed25519_scalar_is_canonical", [i64], [i32],
      bssl_ed25519_scalar_is_canonical_body⟩ = true := by t_kernel_rfl

/-- `bssl_ed25519_sign` passes static DOIT hardware safety. -/
public theorem bssl_ed25519_sign_doit :
    fnIsDoitSafe ⟨"bssl_ed25519_sign", [i64, i64, i64, i64], [i32],
      bssl_ed25519_sign_body⟩ = true := by t_kernel_rfl

private theorem leBytesToNat_append (a b : List UInt8) :
    leBytesToNat (a ++ b) = leBytesToNat a + 2 ^ (8 * a.length) * leBytesToNat b := by
  induction a with
  | nil => simp [leBytesToNat]
  | cons x xs ih =>
    simp only [List.cons_append, leBytesToNat, List.length_cons, ih]
    rw [show 2 ^ (8 * (xs.length + 1)) = 256 * 2 ^ (8 * xs.length) by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm], Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private theorem leBytesToNat_step (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    leBytesToNat (bs.take (i + 1)) =
      leBytesToNat (bs.take i) + 2 ^ (8 * i) * (bs[i]'hi).toNat := by
  rw [List.take_succ_eq_append_getElem hi, leBytesToNat_append,
    List.length_take_of_le (by omega), leBytesToNat, leBytesToNat, Nat.mul_zero, Nat.add_zero]

private theorem bv64_or_byte_shl (acc : Nat) (b : UInt8) (i : Nat)
    (hi : i < 8) (hacc : acc < 2 ^ (8 * i)) :
    (BitVec.ofNat 64 acc |||
      BitVec.setWidth 64 b.toBitVec <<< ((BitVec.ofNat 64 i * 8#64).toNat % 64)) =
      BitVec.ofNat 64 (acc + 2 ^ (8 * i) * b.toNat) := by
  apply BitVec.eq_of_toNat_eq; have hb : b.toNat < 256 := b.toBitVec.isLt
  have hsh : (BitVec.ofNat 64 i * 8#64).toNat % 64 = 8 * i := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), show (8 : Nat) % 2 ^ 64 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : i * 8 < 2 ^ 64), Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega : 8 * i < 64)]
  have hpow : 2 ^ (8 * i) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : b.toNat * 2 ^ (8 * i) < 2 ^ 64 := by
    have := Nat.mul_le_mul (by omega : b.toNat ≤ 255) hpow
    have : 255 * 2 ^ 56 < 2 ^ 64 := by decide
    omega
  have hsum : acc + 2 ^ (8 * i) * b.toNat < 2 ^ 64 := by
    have h2 := Nat.mul_le_mul hpow (by omega : b.toNat + 1 ≤ 256)
    have : 2 ^ 56 * 256 = 2 ^ 64 := by decide
    rw [Nat.mul_add, Nat.mul_one] at h2; omega
  have hbw : (BitVec.setWidth 64 b.toBitVec).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, hsh, hbw, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt hprod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hsum, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hacc,
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

/-- `asym_load_u64_le(p)` loads an 8-byte little-endian `u64` matching `leBytesToNat bs`
(`Func.wpRoInd`). -/
public theorem asym_load_u64_le_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p : BitVec 64) (bs : List UInt8) (m : Mem 64)
    (hlen : bs.length = 8) (hb : memHasBytes p bs m)
    (Q : Post [i64]) (X : XPost) (hQ : Q (BitVec.ofNat 64 (leBytesToNat bs), ()) m) :
    Func.wpRoInd ro Γ Ψ asym_load_u64_le_body (p, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, asym_load_u64_le_body]
  refine wp_while_record_pure (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 (leBytesToNat (bs.take i)), BitVec.ofNat 64 i, ()))
    (μ := fun i => 8 - i) (Inv := fun i => i ≤ 8)
    (hentry := fun J hJ => by sym => fsteps_nogrp; tactic => exact hJ 0 (Nat.zero_le 8))
    (hbody := fun J i hi ih => by
      sym =>
        fsteps_nogrp
        · tactic =>
            have h8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl; have hilt : i < 8 := by omega
            refine ⟨(bs[i]'(by omega)).toBitVec,
              load_byte_of_memHasBytes hb (i := i) (by omega) (by omega), ?_⟩
            dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i64]
            have hacc : leBytesToNat (bs.take i) < 2 ^ (8 * i) := by
              have := leBytesToNat_lt (bs.take i); rwa [List.length_take_of_le (by omega)] at this
            have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
            have hgoal := ih (i + 1) (by omega) (by omega)
            rw [leBytesToNat_step bs i (by omega),
              ← bv64_or_byte_shl _ (bs[i]'(by omega)) i hilt hacc, ← hadd1] at hgoal
            simpa using hgoal
        · tactic =>
            have h8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl; have hieq : i = 8 := by omega
            subst hieq; rw [← hlen, List.take_length]; exact hQ)

/-- `asym_load_u64_le(p)` is DOIT constant-time (`Func.IsCTRo`) with trace independent of secret
loaded bytes. -/
public theorem asym_load_u64_le_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ asym_load_u64_le_body
      (Pub := BitVec 64) (Sec := List UInt8 × Mem 64)
      (fun p _ => (p, ())) (fun _ sec => sec.2)
      (fun p sec => sec.1.length = 8 ∧ memHasBytes p sec.1 sec.2)
      (fun p => (List.range 8).flatMap (fun k =>
        [.branch true, .load i8 (p + BitVec.ofNat 64 k)]) ++ [.branch false]) := by
  intro p ⟨bs, m⟩ tr₀ ⟨hlen, hb⟩; dsimp only at hlen hb
  dsimp only [Func.wpGenRo, asym_load_u64_le_body, wpGenRo]
  let stepEv : Nat → LeakTrace := fun k => [.branch true, .load i8 (p + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → LeakTrace → Prop := fun rem (_, i, ()) m' tr =>
    m' = m ∧ i.toNat ≤ 8 ∧ rem = 8 - i.toNat ∧ tr = tr₀ ++ (List.range i.toNat).flatMap stepEv
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro (v, i, ⟨⟩) m' tr hInv; obtain ⟨rfl, hile, hrem, rfl⟩ := hInv
      refine hc.1 (v, i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hilt : i.toNat < 8 := by
          change i.ult 8#64 = true at hlt
          simp only [BitVec.ult, show (8#64 : BitVec 64).toNat = 8 from rfl,
            decide_eq_true_eq] at hlt; exact hlt
        have hld := loadVal_roLoadMem_of_mem (ro := ro.mem)
          (load_byte_of_memHasBytes hb (i := i.toNat) (by omega) (by omega))
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof] at hld; refine ⟨(bs[i.toNat]'(by omega)).toBitVec, hld, ?_⟩
        have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one, BitVec.toNat_add,
            show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        refine ih (8 - (i.toNat + 1)) (by omega) _ _ _ ⟨rfl, by omega, by rw [hi1], ?_⟩
        rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hlt]
        simp only [stepEv, hof, List.append_assoc, List.cons_append, List.nil_append]
      · intro hge
        have hieq : i.toNat = 8 := by
          change i.ult 8#64 = false at hge
          simp only [BitVec.ult, show (8#64 : BitVec 64).toNat = 8 from rfl,
            decide_eq_false_iff_not] at hge; omega
        rw [List.append_assoc, hieq, hge]
  exact hJ 8 (0#64, 0#64, ()) m tr₀ ⟨rfl, Nat.zero_le 8, rfl, by simp⟩

/-- Compositional spec for `asym_load_u64_le`. -/
@[expose] public def asymLoadU64LeSpec : Spec [i64] [i64] :=
  fun (p, ()) m Q _ => ∃ bs : List UInt8, bs.length = 8 ∧ memHasBytes p bs m ∧
    Q (BitVec.ofNat 64 (leBytesToNat bs), ()) m

private theorem leBytesToNat_32_limbs (s : List UInt8) (hl : s.length = 32) :
    leBytesToNat s = leBytesToNat (s.take 8) + 2 ^ 64 * leBytesToNat ((s.drop 8).take 8) +
      2 ^ 128 * leBytesToNat ((s.drop 16).take 8) +
      2 ^ 192 * leBytesToNat ((s.drop 24).take 8) := by
  have hs0 : s = s.take 8 ++ (s.drop 8).take 8 ++ (s.drop 16).take 8 ++ (s.drop 24).take 8 := by
    have h1 := List.take_append_drop 8 s; have h2 := List.take_append_drop 8 (s.drop 8)
    have h3 := List.take_append_drop 8 (s.drop 16)
    have h4 : (s.drop 24).take 8 = s.drop 24 := List.take_of_length_le (by simp [hl])
    rw [List.drop_drop] at h2 h3
    rw [h4, List.append_assoc, List.append_assoc, h3, ← List.append_assoc,
      List.append_assoc (s.take 8), h2, h1]
  have hres := congrArg leBytesToNat hs0
  rw [leBytesToNat_append, leBytesToNat_append, leBytesToNat_append] at hres
  simpa [List.length_append, hl] using hres

private theorem ed25519_lex4_lt_iff (s0 s1 s2 s3 : Nat)
    (h0 : s0 < 2 ^ 64) (h1 : s1 < 2 ^ 64) (h2 : s2 < 2 ^ 64) (h3 : s3 < 2 ^ 64) :
    (if s3 ≠ 0x1000000000000000 then s3 < 0x1000000000000000
     else if s2 ≠ 0 then s2 < 0
     else if s1 ≠ 0x14def9dea2f79cd6 then s1 < 0x14def9dea2f79cd6
     else s0 < 0x5812631a5cf5d3ed) ↔
    s0 + 2 ^ 64 * s1 + 2 ^ 128 * s2 + 2 ^ 192 * s3 < edL := by
  rw [show edL = 0x5812631a5cf5d3ed + 2 ^ 64 * 0x14def9dea2f79cd6 +
      2 ^ 128 * 0 + 2 ^ 192 * 0x1000000000000000 by decide]
  by_cases c3 : s3 ≠ 0x1000000000000000
  · rw [ite_eq_left c3]; constructor <;> intro h
    · have := Nat.mul_le_mul_left (2 ^ 192) (by omega : s3 + 1 ≤ 0x1000000000000000); omega
    · rcases Nat.lt_or_ge s3 0x1000000000000000 with hlt | hge
      · exact hlt
      · have := Nat.mul_le_mul_left (2 ^ 192) (by omega : 0x1000000000000000 + 1 ≤ s3)
        have : 0x5812631a5cf5d3ed + 2 ^ 64 * 0x14def9dea2f79cd6 < 2 ^ 192 := by decide
        omega
  · rw [ite_eq_right c3]
    have e3 : s3 = 0x1000000000000000 := by omega
    subst e3
    by_cases c2 : s2 ≠ 0
    · rw [ite_eq_left c2]; constructor <;> intro h
      · omega
      · have := Nat.mul_le_mul_left (2 ^ 128) (by omega : 1 ≤ s2)
        have : 0x5812631a5cf5d3ed + 2 ^ 64 * 0x14def9dea2f79cd6 < 2 ^ 128 := by decide
        omega
    · rw [ite_eq_right c2]
      have e2 : s2 = 0 := by omega
      subst e2
      by_cases c1 : s1 ≠ 0x14def9dea2f79cd6
      · rw [ite_eq_left c1]; constructor <;> intro h
        · have := Nat.mul_le_mul_left (2 ^ 64) (by omega : s1 + 1 ≤ 0x14def9dea2f79cd6); omega
        · rcases Nat.lt_or_ge s1 0x14def9dea2f79cd6 with hlt | hge
          · exact hlt
          · have := Nat.mul_le_mul_left (2 ^ 64) (by omega : 0x14def9dea2f79cd6 + 1 ≤ s1)
            have : (0x5812631a5cf5d3ed : Nat) < 2 ^ 64 := by decide
            omega
      · rw [ite_eq_right c1]
        have e1 : s1 = 0x14def9dea2f79cd6 := by omega
        subst e1; omega

/-- `bssl_ed25519_scalar_is_canonical(s32)` returns `1#32` iff `leBytesToNat s32 < Ed25519.edL`
and `0#32` otherwise (rejecting non-canonical `S >= L` per RFC 8032 §5.1.7, `Func.wpRoInd`). -/
public theorem bssl_ed25519_scalar_is_canonical_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLoad : Γ.Has "asym_load_u64_le" asymLoadU64LeSpec)
    (sPtr : BitVec 64) (s32 : List UInt8) (m : Mem 64)
    (hlen : s32.length = 32) (hb : memHasBytes sPtr s32 m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) →
      (rc = 1#32 ↔ leBytesToNat s32 < edL) → Q (rc, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_ed25519_scalar_is_canonical_body (sPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_ed25519_scalar_is_canonical_body]
  let b0 := s32.take 8; let b1 := (s32.drop 8).take 8
  let b2 := (s32.drop 16).take 8; let b3 := (s32.drop 24).take 8
  have hb0 : memHasBytes sPtr b0 m := by
    simpa [b0] using memHasBytes_slice hb (off := 0) (len := 8) (by omega) (by omega)
  have hb1 : memHasBytes (sPtr + 8#64) b1 m :=
    memHasBytes_slice hb (off := 8) (len := 8) (by omega) (by omega)
  have hb2 : memHasBytes (sPtr + 16#64) b2 m :=
    memHasBytes_slice hb (off := 16) (len := 8) (by omega) (by omega)
  have hb3 : memHasBytes (sPtr + 24#64) b3 m :=
    memHasBytes_slice hb (off := 24) (len := 8) (by omega) (by omega)
  have hl0 : b0.length = 8 := by simp [b0, hlen]
  have hl1 : b1.length = 8 := by simp [b1, hlen]
  have hl2 : b2.length = 8 := by simp [b2, hlen]
  have hl3 : b3.length = 8 := by simp [b3, hlen]
  have hn0 : leBytesToNat b0 < 2 ^ 64 := by have h := leBytesToNat_lt b0; rwa [hl0] at h
  have hn1 : leBytesToNat b1 < 2 ^ 64 := by have h := leBytesToNat_lt b1; rwa [hl1] at h
  have hn2 : leBytesToNat b2 < 2 ^ 64 := by have h := leBytesToNat_lt b2; rwa [hl2] at h
  have hn3 : leBytesToNat b3 < 2 ^ 64 := by have h := leBytesToNat_lt b3; rwa [hl3] at h
  have hlex := ed25519_lex4_lt_iff _ _ _ _ hn0 hn1 hn2 hn3
  rw [← leBytesToNat_32_limbs s32 hlen] at hlex
  have htoN : ∀ n, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  sym =>
    ftactic =>
      refine wp_call_has hLoad (fun r m' => r.1 = BitVec.ofNat 64 (leBytesToNat b0) ∧ m' = m)
        ⟨b0, hl0, hb0, rfl, rfl⟩ fun ⟨_, ⟨⟩⟩ m0 ⟨hw, hm0⟩ => ?_; subst hw; subst m0
    fsteps_nogrp
    ftactic =>
      refine wp_call_has hLoad (fun r m' => r.1 = BitVec.ofNat 64 (leBytesToNat b1) ∧ m' = m)
        ⟨b1, hl1, hb1, rfl, rfl⟩ fun ⟨_, ⟨⟩⟩ m1 ⟨hw, hm1⟩ => ?_; subst hw; subst m1
    fsteps_nogrp
    ftactic =>
      refine wp_call_has hLoad (fun r m' => r.1 = BitVec.ofNat 64 (leBytesToNat b2) ∧ m' = m)
        ⟨b2, hl2, hb2, rfl, rfl⟩ fun ⟨_, ⟨⟩⟩ m2 ⟨hw, hm2⟩ => ?_; subst hw; subst m2
    fsteps_nogrp
    ftactic =>
      refine wp_call_has hLoad (fun r m' => r.1 = BitVec.ofNat 64 (leBytesToNat b3) ∧ m' = m)
        ⟨b3, hl3, hb3, rfl, rfl⟩ fun ⟨_, ⟨⟩⟩ m3 ⟨hw, hm3⟩ => ?_; subst hw; subst m3
    fsteps
    all_goals tactic =>
      first | exact Or.inl rfl | exact Or.inr rfl |
        (have hs := hlex.symm; dsimp only [b0, b1, b2, b3] at *
         have h0' := htoN _ hn0; have h1' := htoN _ hn1
         have h2' := htoN _ hn2; have h3' := htoN _ hn3
         have c0 : BitVec.toNat (0x5812631a5cf5d3ed : BitVec 64) = 0x5812631a5cf5d3ed := rfl
         have c1 : BitVec.toNat (0x14def9dea2f79cd6 : BitVec 64) = 0x14def9dea2f79cd6 := rfl
         have c2 : BitVec.toNat (0 : BitVec 64) = 0 := rfl
         have c3 : BitVec.toNat (0x1000000000000000 : BitVec 64) = 0x1000000000000000 := rfl
         have hbEq : ∀ x y : BitVec 64, (x = y) ↔ (x.toNat = y.toNat) :=
           fun _ _ => ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
         try simp only [hbEq] at *
         by_cases k3 : leBytesToNat ((s32.drop 24).take 8) ≠ 0x1000000000000000
         · rw [ite_eq_left k3] at hs
           constructor <;> intro h <;>
             first | rfl | exact absurd h (by decide) |
               exact hs.mpr (by omega) | (have := hs.mp h; exfalso; omega)
         · rw [ite_eq_right k3] at hs
           by_cases k2 : leBytesToNat ((s32.drop 16).take 8) ≠ 0
           · rw [ite_eq_left k2] at hs
             constructor <;> intro h <;>
               first | rfl | exact absurd h (by decide) |
                 exact hs.mpr (by omega) | (have := hs.mp h; exfalso; omega)
           · rw [ite_eq_right k2] at hs
             by_cases k1 : leBytesToNat ((s32.drop 8).take 8) ≠ 0x14def9dea2f79cd6
             · rw [ite_eq_left k1] at hs
               constructor <;> intro h <;>
                 first | rfl | exact absurd h (by decide) |
                   exact hs.mpr (by omega) | (have := hs.mp h; exfalso; omega)
             · rw [ite_eq_right k1] at hs
               constructor <;> intro h <;>
                 first | rfl | exact absurd h (by decide) |
                   exact hs.mpr (by omega) | (have := hs.mp h; exfalso; omega))

/-- Compositional spec for `bssl_ed25519_scalar_is_canonical`. -/
@[expose] public def ed25519ScalarCanonSpec : Spec [i64] [i32] :=
  fun (sPtr, ()) m Q _ =>
    ∃ s32 : List UInt8, s32.length = 32 ∧ memHasBytes sPtr s32 m ∧
      Q (if leBytesToNat s32 < edL then 1#32 else 0#32, ()) m

/-! ## 2. 3-Part Streaming SHA-512 (`asym_sha512_3part`) with Unconditional Zeroization -/

private theorem sha512_3part_update_call {Γ : Env} {X : XPost}
    {kPtr wPtr ctxPtr : BitVec 64} {c : Sha512CtxState} {acc bs : List UInt8}
    {dPtr : BitVec 64} {A : Mem 64 → Prop} {m0 m : Mem 64}
    (hUpd : Γ.Has "SHA512_Update" sha512CtxUpdate208Spec)
    (hInv : Sha512AccInv c acc) (hlen64 : bs.length < 2 ^ 64)
    (hlt96 : acc.length + bs.length < 2 ^ 96)
    (hm : ((Sha512Ctx208Mem c ctxPtr ⋆ array64 kPtr k512Words ⋆ region wPtr 128 ⋆ A) ⋆ Eq m0) m)
    (hmem : bs.length > 0 → memHasBytes dPtr bs m0) :
    Γ "SHA512_Update" [i64, i64, i64, i64, i64] [i32]
      (ctxPtr, dPtr, BitVec.ofNat 64 bs.length, kPtr, wPtr, ()) m
      (fun r m' => r.1 = 1#32 ∧
        ((Sha512Ctx208Mem (c.update bs) ctxPtr ⋆ array64 kPtr k512Words ⋆ region wPtr 128 ⋆ A) ⋆
          Eq m0) m') X := by
  have hnumLt : c.num.toNat < 128 := by rw [hInv.num_eq, hInv.p_eq, sha512Tail_length]; omega
  refine hUpd _ m _ X ?_; dsimp only [sha512CtxUpdate208Spec]
  by_cases h0 : bs.length = 0
  · have hnil : bs = [] := List.eq_nil_of_length_eq_zero h0; subst hnil
    refine ⟨c, array64 kPtr k512Words ⋆ region wPtr 128 ⋆ A ⋆ Eq m0, ?_⟩
    rw [ite_eq_right (by omega)]; refine ⟨hInv.num_eq, ?_⟩
    simp only [List.length_nil, ↓reduceIte]
    exact ⟨by fperm hm, trivial, by simpa [Sha512CtxState.update] using hm⟩
  · have hpos : bs.length > 0 := Nat.pos_of_ne_zero h0
    have hne : BitVec.ofNat 64 bs.length ≠ 0#64 := fun heq => h0 (by
      have h1 := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at h1)
    have hlt' : c.totalBytes + (BitVec.ofNat 64 bs.length).toNat < 2 ^ 96 := by
      rw [hInv.tot_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; exact hlt96
    obtain ⟨m_rb, hsplit, hrejoin⟩ := sep_eq_memHasBytes_split hm (hmem hpos)
    refine ⟨c, A ⋆ Eq m_rb, ?_⟩; rw [ite_eq_right (by omega)]; refine ⟨hInv.num_eq, ?_⟩
    rw [ite_eq_right hne, ite_eq_left hlt']
    exact ⟨bs, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64], by fperm hsplit,
      fun m' hm' => ⟨rfl, hrejoin _ m' (by fperm hm')⟩⟩

private theorem load_ivec3_fields {p d0 l0 d1 l1 d2 l2 : BitVec 64} {A : Mem 64 → Prop}
    {m0 m : Mem 64} (hm : (A ⋆ Eq m0) m) (hv : memHasIvec3 p d0 l0 d1 l1 d2 l2 m0) :
    loadVal m i64 p = some d0 ∧ loadVal m i64 (p + 8#64) = some l0 ∧
    loadVal m i64 (p + 16#64) = some d1 ∧ loadVal m i64 (p + 16#64 + 8#64) = some l1 ∧
    loadVal m i64 (p + 32#64) = some d2 ∧ loadVal m i64 (p + 32#64 + 8#64) = some l2 := by
  obtain ⟨Rv, hRv⟩ := hv
  have h1 : ((ivec3Mem p d0 l0 d1 l1 d2 l2 ⋆ Rv) ⋆ A) m := sep_subst_eq_l (by fperm hm) hRv
  unfold ivec3Mem ivecMem at h1
  exact ⟨load_cell64_of_sep (by fperm h1), load_cell64_of_sep (by fperm h1),
    load_cell64_of_sep (by fperm h1), load_cell64_of_sep (by fperm h1),
    load_cell64_of_sep (by fperm h1), load_cell64_of_sep (by fperm h1)⟩

private theorem sha512_3part_zero4 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pOut pK pW pCtx : BitVec 64} {rc : BitVec 32} {H' : Mem 64 → Prop} {mC : Mem 64}
    {dOut : Cont [i32]}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hmC : (region pOut 64 ⋆ region pK 640 ⋆ region pW 128 ⋆ region pCtx 208 ⋆ H') mC)
    (hRet : ∀ mZ, (bytes pOut (List.replicate 64 0) ⋆ bytes pK (List.replicate 640 0) ⋆
      bytes pW (List.replicate 128 0) ⋆ bytes pCtx (List.replicate 208 0) ⋆ H') mZ →
      dOut (rc, ()) mZ) :
    wp Γ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pOut, Arg.var q1.fst, ()) } fun q2 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q2.fst, Arg.imm 64#64, ()) fun _ =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q3 =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var q3.fst, Arg.imm 8#64, ()) } fun q4 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pK, Arg.var q4.fst, ()) } fun q5 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q5.fst, Arg.imm 640#64, ()) fun _ =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q6 =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var q6.fst, Arg.imm 8#64, ()) } fun q7 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pW, Arg.var q7.fst, ()) } fun q8 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q8.fst, Arg.imm 128#64, ()) fun _ =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q9 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pCtx, Arg.var q9.fst, ()) } fun q10 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q10.fst, Arg.imm 208#64, ()) fun _ =>
       .jump dOut (Arg.var rc, ())) mC := by
  step_addr; refine wp_call_memzero pOut hZero rfl (by decide) (by fperm hmC) fun _ h1 => ?_
  step_addr; refine wp_call_memzero pK hZero rfl (by decide) (by fperm h1) fun _ h2 => ?_
  step_addr; refine wp_call_memzero pW hZero rfl (by decide) (by fperm h2) fun _ h3 => ?_
  step_addr; refine wp_call_memzero pCtx hZero rfl (by decide) (by fperm h3) fun mZ hZ =>
    hRet mZ (by fperm hZ)

/-- `asym_sha512_3part(out64, vecs)` computes `sha512 (b0 ++ b1 ++ b2)` into `out64`, returns
`1#32`, and unconditionally zeroes stack buffers `out_loc`, `k512`, `w128`, `sha_ctx`
(`Func.wpRoInd`). -/
public theorem asym_sha512_3part_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hInit : Γ.Has "SHA512_Init" sha512CtxInitSpec)
    (hUpd : Γ.Has "SHA512_Update" sha512CtxUpdate208Spec)
    (hFin : Γ.Has "SHA512_Final" sha512CtxFinal208Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (outPtr vecsPtr d0 d1 d2 : BitVec 64) (b0 b1 b2 : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hl0 : b0.length < 2 ^ 64) (hl1 : b1.length < 2 ^ 64) (hl2 : b2.length < 2 ^ 64)
    (hmOut : (region outPtr 64 ⋆ R) m)
    (hVecs : memHasIvec3 vecsPtr d0 (BitVec.ofNat 64 b0.length)
      d1 (BitVec.ofNat 64 b1.length) d2 (BitVec.ofNat 64 b2.length) m)
    (hb0 : b0.length > 0 → memHasBytes d0 b0 m)
    (hb1 : b1.length > 0 → memHasBytes d1 b1 m)
    (hb2 : b2.length > 0 → memHasBytes d2 b2 m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (bytes outPtr (sha512 (b0 ++ b1 ++ b2)) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ asym_sha512_3part_body (outPtr, vecsPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, asym_sha512_3part_body]
  have hlt0 : ([] : List UInt8).length + b0.length < 2 ^ 96 := by simp; omega
  have hlt1 : b0.length + b1.length < 2 ^ 96 := by omega
  have hlt2 : (b0 ++ b1).length + b2.length < 2 ^ 96 := by simp; omega
  let c0 := Sha512CtxState.init512; let c1 := c0.update b0
  let c2 := c1.update b1; let c3 := c2.update b2
  have hi0 : Sha512AccInv c0 [] := sha512AccInv_init
  have hi1 : Sha512AccInv c1 b0 := by simpa [c1] using sha512AccInv_update hi0 hl0 hlt0
  have hi2 : Sha512AccInv c2 (b0 ++ b1) := sha512AccInv_update hi1 hl1 hlt1
  have hi3 : Sha512AccInv c3 (b0 ++ b1 ++ b2) := sha512AccInv_update hi2 hl2 hlt2
  have hfinEq : c3.final = sha512 (b0 ++ b1 ++ b2) := sha512AccInv_final hi3
  refine wp_sa_region (rfl : Eq m m) ⟨by decide, ⟨2, rfl⟩, by decide⟩ fun pK _ hmK0 dK hdK => ?_
  refine wp_zero_bytes_loop_reg (by decide) hmK0 fun _ hmK => ?_
  refine wp_sa_z8 128 15 hmK fun pW _ hW dW hdW => wp_sa_z1 208 25 hW fun pCtx _ hCtx dCtx hdCtx =>
    wp_sa_z1 64 7 hCtx fun pOut mS hmS dOut hdOut => ?_
  step_addr
  refine wp_call_has hInitK (fun () m2 => (array64 pK k512Words ⋆ region pW 128 ⋆
      region pCtx 208 ⋆ region pOut 64 ⋆ Eq m) m2)
    (by dsimp only [sha512InitKSpec, vals, Arg.val]
        exact ⟨region pW 128 ⋆ region pCtx 208 ⋆ region pOut 64 ⋆ Eq m,
          by fperm hmS, fun _ h => by fperm h⟩)
    fun () m2 hm2 => ?_
  step_addr
  refine wp_call_has hInit (fun r m3 => r.1 = 1#32 ∧ (Sha512Ctx208Mem c0 pCtx ⋆
      array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m) m3)
    (by dsimp only [sha512CtxInitSpec, vals, Arg.val]
        exact ⟨array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m, by fperm hm2,
          fun _ h => ⟨rfl, by fperm h⟩⟩) fun ⟨rc0, ⟨⟩⟩ m3 ⟨hrc0, hm3⟩ => ?_
  subst hrc0
  refine wp_join_group (fun (rc, ()) mJ => rc = 1#32 ∧ (Sha512Ctx208Mem c3 pCtx ⋆
      array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m) mJ)
    (fun _ ⟨rc, ⟨⟩⟩ mJ ⟨hrc, hmJ⟩ => by
      subst hrc
      refine wp_join_group (fun (rcF, ()) mC => rcF = 1#32 ∧ (region pOut 64 ⋆ region pK 640 ⋆
          region pW 128 ⋆ region pCtx 208 ⋆ (bytes outPtr (sha512 (b0 ++ b1 ++ b2)) ⋆ R)) mC)
        (fun _ ⟨rcF, ⟨⟩⟩ mC ⟨hrcF, hmC⟩ => by
          subst hrcF
          refine sha512_3part_zero4 hZero hmC fun mZ hmZ => ?_
          have r1 := bytes_to_region_sep (p := pOut)
            (@List.length_replicate UInt8 64 0) (by fperm hmZ)
          refine hdOut (1#32, ()) mZ _ (by fperm r1) fun _ h1 => ?_
          have r2 := bytes_to_region_sep (p := pCtx)
            (@List.length_replicate UInt8 208 0) (by fperm h1)
          refine hdCtx (1#32, ()) _ _ (by fperm r2) fun _ h2 => ?_
          have r3 := bytes_to_region_sep (p := pW)
            (@List.length_replicate UInt8 128 0) (by fperm h2)
          refine hdW (1#32, ()) _ _ (by fperm r3) fun _ h3 => ?_
          have r4 := bytes_to_region_sep (p := pK)
            (@List.length_replicate UInt8 640 0) (by fperm h3)
          exact hdK (1#32, ()) _ _ (by fperm r4) hQ)
        fun C _ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              have hnumLt3 : c3.num.toNat < 128 := by
                rw [hi3.num_eq, hi3.p_eq, sha512Tail_length]; omega
              have hmd64 : c3.mdLen.toNat = 64 := by rw [hi3.md_eq]; rfl
              refine wp_call_has hFin (fun r mF => r.1 = 1#32 ∧ (bytes pOut c3.final ⋆
                  bytes pCtx (List.replicate 208 0) ⋆ array64 pK k512Words ⋆
                  region pW 128 ⋆ Eq m) mF) ?_ fun ⟨rf, ⟨⟩⟩ mF ⟨hrf, hmF⟩ => ?_
              · dsimp only [sha512CtxFinal208Spec, vals, Arg.val]
                simp only [BitVec.add_zero, BitVec.zero_mul]; refine ⟨c3, Eq m, ?_⟩
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                exact ⟨hi3.num_eq, by rw [hi3.p_eq, sha512Tail_length]; omega,
                  by rw [hmd64]; fperm hmJ, fun _ h => ⟨trivial, h⟩⟩
              · subst hrf
                have hlenFin : c3.final.length = 64 := by rw [hfinEq]; exact sha512_length _
                have hmF' : (region outPtr 64 ⋆ (bytes pOut c3.final ⋆
                    bytes pCtx (List.replicate 208 0) ⋆ array64 pK k512Words ⋆
                    region pW 128 ⋆ R)) mF := by
                  have h2 := sep_subst_eq_l (by fperm hmF) hmOut; fperm h2
                sym =>
                  fsteps
                  ftactic =>
                    simp only [BitVec.add_zero]
                    refine wp_call_memcpy outPtr pOut hCpy rfl rfl hlenFin (by decide) hmF'
                      (memHasBytes_of_sep (by fperm hmF)) fun _ hmCp => ?_
                  fsteps_nogrp
                  tactic =>
                    have ha := bytes_to_region_sep (p := pOut) hlenFin (by fperm hmCp)
                    have hb := array64_to_region_sep (n := 640)
                      (by fperm ha) (by decide) (by decide)
                    have hc := bytes_to_region_sep (p := pCtx) (@List.length_replicate UInt8 208 0)
                      (by fperm hb)
                    rw [hfinEq] at hc; exact ⟨rfl, by fperm hc⟩)
    fun J1 hJ1 => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun (rc, ()) mB => rc = 1#32 ∧ (Sha512Ctx208Mem c3 pCtx ⋆
              array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m) mB)
            (fun _ xs mB hB => hJ1 xs mB hB) fun B _ => ?_
          let stCtx : Nat → Sha512CtxState | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
          refine wp_while_record (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
            (μ := fun i => 3 - i) (Inv := fun i => i ≤ 3)
            (MemPred := fun i => Sha512Ctx208Mem (stCtx i) pCtx ⋆ array64 pK k512Words ⋆
              region pW 128 ⋆ region pOut 64 ⋆ Eq m) (R := emp)
            (hentry := fun L hL => by
              dsimp only [wp, vals, Arg.val]
              exact hL 0 m3 (Nat.zero_le 3) (by rw [sep_emp]; exact hm3))
            (hbody := fun L i ml hi hml ih => by
              rw [sep_emp] at hml
              have hlds := load_ivec3_fields (by fperm hml) hVecs
              sym =>
                fsteps_nogrp
                · tactic =>
                    have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
                    have hilt : i < 3 := by omega
                    obtain ⟨cCur, acc, bs, dP, hEq1, hEq2, hInvB, hlenB, hltB, hmb, hldL, hldD⟩ :
                        ∃ (cCur : Sha512CtxState) (acc bs : List UInt8) (dP : BitVec 64),
                          cCur = stCtx i ∧ stCtx (i + 1) = cCur.update bs ∧
                          Sha512AccInv cCur acc ∧ bs.length < 2 ^ 64 ∧
                          acc.length + bs.length < 2 ^ 96 ∧
                          (bs.length > 0 → memHasBytes dP bs m) ∧
                          loadVal ml i64 (vecsPtr + BitVec.ofNat 64 i * 16#64 + 8#64) =
                            some (BitVec.ofNat 64 bs.length) ∧
                          loadVal ml i64 (vecsPtr + BitVec.ofNat 64 i * 16#64) = some dP := by
                      rcases i with _ | _ | _ | _
                      · exact ⟨c0, [], b0, d0, rfl, rfl, hi0, hl0, hlt0, hb0,
                          by simpa using hlds.2.1, by simpa using hlds.1⟩
                      · exact ⟨c1, b0, b1, d1, rfl, rfl, hi1, hl1, hlt1, hb1,
                          by simpa using hlds.2.2.2.1, by simpa using hlds.2.2.1⟩
                      · exact ⟨c2, b0 ++ b1, b2, d2, rfl, rfl, hi2, hl2, hlt2, hb2,
                          by simpa using hlds.2.2.2.2.2, by simpa using hlds.2.2.2.2.1⟩
                      · omega
                    refine wp_join_group (fun () m' =>
                        (Sha512Ctx208Mem (stCtx (i + 1)) pCtx ⋆ array64 pK k512Words ⋆
                          region pW 128 ⋆ region pOut 64 ⋆ Eq m) m')
                      (fun _ () m' hm' => by
                        have htoI : (BitVec.ofNat 64 i).toNat = i := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        have hto1 : (1#64 : BitVec 64).toNat = 1 := rfl
                        sym =>
                          fsteps_nogrp
                          all_goals tactic => first | omega | (rw [sep_emp, htoI, hto1]; exact hm'))
                      fun Jstep hJstep => by
                        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
                          CmpOp.evalBits, i64]
                        refine ⟨BitVec.ofNat 64 bs.length, hldL, ?_⟩; constructor
                        · intro _
                          refine ⟨dP, hldD, BitVec.ofNat 64 bs.length, hldL, ?_⟩
                          simp only [show (0 : BitVec 32) = 0#32 from rfl,
                            Base.bv64_signExtend_zero, BitVec.zero_mul, BitVec.add_zero]
                          rw [← hEq1] at hml
                          refine ⟨_, _, sha512_3part_update_call hUpd hInvB hlenB hltB
                            (by fperm hml) hmb, ?_, fun _ _ _ _ h => h⟩
                          rintro ⟨ru, ⟨⟩⟩ m' ⟨hru, hm'⟩; subst hru
                          refine ⟨fun hf => absurd hf (by decide), fun _ => ?_⟩
                          rw [← hEq2] at hm'; exact hJstep () m' (by fperm hm')
                        · intro hzero
                          have hbs0 : bs.length = 0 := by
                            change (0#64 : BitVec 64).ult
                              (BitVec.ofNat 64 bs.length) = false at hzero
                            simp only [BitVec.ult, BitVec.toNat_ofNat,
                              show (0 : Nat) % 2 ^ 64 = 0 from rfl, Nat.mod_eq_of_lt hlenB,
                              decide_eq_false_iff_not] at hzero; omega
                          have hnil : bs = [] := List.eq_nil_of_length_eq_zero hbs0; subst hnil
                          rw [← (show stCtx (i + 1) = stCtx i by rw [hEq2, ← hEq1]; rfl)] at hml
                          exact hJstep () ml hml
                · tactic =>
                    have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
                    have hieq : i = 3 := by omega
                    subst hieq; exact ⟨rfl, hml⟩)

/-- Error-path zeroization for `asym_sha512_3part`: when `SHA512_Init` returns `0#32`,
`asym_sha512_3part` leaves caller heap `m` untouched, returns `0#32`, and unconditionally zeroes
all 4 stack buffers (`out_loc` 64B, `k512` 640B, `w128` 128B, `sha_ctx` 208B). -/
public theorem asym_sha512_3part_error_zeroize_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hInitFail : Γ.Has "SHA512_Init" (fun (args : Tup Val [i64]) m (Q : Post [i32]) _ =>
      ∃ R, (region args.1 208 ⋆ R) m ∧ ∀ m', (region args.1 208 ⋆ R) m' → Q (0#32, ()) m'))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (outPtr vecsPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost) (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ asym_sha512_3part_body (outPtr, vecsPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, asym_sha512_3part_body]
  refine wp_sa_region (rfl : Eq m m) ⟨by decide, ⟨2, rfl⟩, by decide⟩ fun pK _ hmK0 dK hdK => ?_
  refine wp_zero_bytes_loop_reg (by decide) hmK0 fun _ hmK => ?_
  refine wp_sa_z8 128 15 hmK fun pW _ hW dW hdW => wp_sa_z1 208 25 hW fun pCtx _ hCtx dCtx hdCtx =>
    wp_sa_z1 64 7 hCtx fun pOut mS hmS dOut hdOut => ?_
  step_addr
  refine wp_call_has hInitK (fun () m2 => (array64 pK k512Words ⋆ region pW 128 ⋆
      region pCtx 208 ⋆ region pOut 64 ⋆ Eq m) m2)
    (by dsimp only [sha512InitKSpec, vals, Arg.val]
        exact ⟨region pW 128 ⋆ region pCtx 208 ⋆ region pOut 64 ⋆ Eq m,
          by fperm hmS, fun _ h => by fperm h⟩)
    fun () m2 hm2 => ?_
  step_addr
  refine wp_call_has hInitFail (fun r m3 => r.1 = 0#32 ∧ (region pCtx 208 ⋆
      array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m) m3)
    (by dsimp only [vals, Arg.val]
        exact ⟨array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m, by fperm hm2,
          fun _ h => ⟨rfl, by fperm h⟩⟩) fun ⟨rc0, ⟨⟩⟩ m3 ⟨hrc0, hm3⟩ => ?_
  subst hrc0
  refine wp_join_group (fun (rc, ()) mJ => rc = 0#32 ∧ (region pCtx 208 ⋆
      array64 pK k512Words ⋆ region pW 128 ⋆ region pOut 64 ⋆ Eq m) mJ)
    (fun _ ⟨rc, ⟨⟩⟩ mJ ⟨hrc, hmJ⟩ => by
      subst hrc
      refine wp_join_group (fun (rcF, ()) mC => rcF = 0#32 ∧ (region pOut 64 ⋆ region pK 640 ⋆
          region pW 128 ⋆ region pCtx 208 ⋆ Eq m) mC)
        (fun _ ⟨rcF, ⟨⟩⟩ mC ⟨hrcF, hmC⟩ => by
          subst hrcF
          refine sha512_3part_zero4 hZero hmC fun mZ hmZ => ?_
          have r1 := bytes_to_region_sep (p := pOut)
            (@List.length_replicate UInt8 64 0) (by fperm hmZ)
          refine hdOut (0#32, ()) mZ _ (by fperm r1) fun _ h1 => ?_
          have r2 := bytes_to_region_sep (p := pCtx)
            (@List.length_replicate UInt8 208 0) (by fperm h1)
          refine hdCtx (0#32, ()) _ _ (by fperm r2) fun _ h2 => ?_
          have r3 := bytes_to_region_sep (p := pW)
            (@List.length_replicate UInt8 128 0) (by fperm h2)
          refine hdW (0#32, ()) _ _ (by fperm r3) fun _ h3 => ?_
          have r4 := bytes_to_region_sep (p := pK)
            (@List.length_replicate UInt8 640 0) (by fperm h3)
          exact hdK (0#32, ()) _ _ (by fperm r4) fun _ h4 => by rw [← h4]; exact hQ)
        fun _ _ => by
          sym => fsteps_nogrp; tactic =>
            have hK := array64_to_region_sep (n := 640) (by fperm hmJ) (by decide) (by decide)
            exact ⟨rfl, by fperm hK⟩)
    fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, hm3⟩

/-- Compositional spec for `asym_sha512_3part(out64, vecs)`. -/
@[expose] public def asymSha5123PartSpec : Spec [i64, i64] [i32] :=
  fun (outPtr, vecsPtr, ()) m Q _ =>
    ∃ (d0 d1 d2 : BitVec 64) (b0 b1 b2 : List UInt8) (R : Mem 64 → Prop),
      b0.length < 2 ^ 64 ∧ b1.length < 2 ^ 64 ∧ b2.length < 2 ^ 64 ∧
      (region outPtr 64 ⋆ R) m ∧
      memHasIvec3 vecsPtr d0 (BitVec.ofNat 64 b0.length)
        d1 (BitVec.ofNat 64 b1.length) d2 (BitVec.ofNat 64 b2.length) m ∧
      (b0.length > 0 → memHasBytes d0 b0 m) ∧
      (b1.length > 0 → memHasBytes d1 b1 m) ∧
      (b2.length > 0 → memHasBytes d2 b2 m) ∧
      ∀ m', (bytes outPtr (sha512 (b0 ++ b1 ++ b2)) ⋆ R) m' → Q (1#32, ()) m'

/-! ## 3. RFC 8032 Ed25519 Verify, Sign, & `SmoothCTAlloc` Noninterference -/

private theorem edPointAdd_bounds (P Q : ExtPoint) : pointBounds (edPointAdd P Q) := by
  have hp : 0 < p25519 := by decide
  exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

private theorem edPointDouble_bounds (P : ExtPoint) : pointBounds (edPointDouble P) := by
  have hp : 0 < p25519 := by decide
  exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

private theorem edScalarmult_bounds (k : Nat) (P : ExtPoint) : pointBounds (edScalarmult k P) := by
  suffices ∀ rem Q, pointBounds Q → pointBounds (edScalarmultAux rem k P Q) from
    this 256 edPointNeutral edPointNeutral_bounds
  intro rem; induction rem with
  | zero => exact fun _ h => h
  | succ _ ih => intro Q _; dsimp only [edScalarmultAux]; split
                 · exact ih _ (edPointAdd_bounds _ _)
                 · exact ih _ (edPointDouble_bounds _)

private theorem edPointDecode_bounds {bs : List UInt8} {P : ExtPoint}
    (h : edPointDecode bs = some P) : pointBounds P := by
  have hv := (edPointDecode_valid h).1.1; exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩

private theorem extPointBytes_decode_eq {P : ExtPoint} (hb : pointBounds P) :
    let bs := extPointBytes P
    (⟨leBytesToNat (bs.take 32), leBytesToNat ((bs.drop 32).take 32),
      leBytesToNat ((bs.drop 64).take 32),
      leBytesToNat ((bs.drop 96).take 32)⟩ : ExtPoint) = P := by
  have ⟨hx, hy, hz, ht⟩ := list_take_drop_pt hb (bs := extPointBytes P) rfl
  rcases P with ⟨X, Y, Z, T⟩; simp only [hx, hy, hz, ht]

/-- Pure RFC 8032 §5.1.7 Ed25519 verification check: canonical `S < L`, valid decoded points
`A = decode(pub32)` and `R = decode(sig64[0..32))`, and `[S]B = R + [H(R || A || M) mod L]A`. -/
@[expose] public def ed25519VerifyCheck (pub32 msg sig64 : List UInt8) : Bool :=
  if pub32.length ≠ 32 ∨ sig64.length ≠ 64 then false
  else
    let rBytes := sig64.take 32; let sBytes := sig64.drop 32
    if leBytesToNat sBytes ≥ edL then false
    else match edPointDecode pub32, edPointDecode rBytes with
      | some ptA, some ptR =>
        let k := edScalarReduceBytes (sha512 (rBytes ++ pub32 ++ msg))
        let lhs := edScalarmultBaseSpec sBytes
        let rhs := edPointEncode (edPointAdd ptR (edScalarmult (leBytesToNat k) ptA))
        decide (lhs = rhs)
      | _, _ => false

/-- Pure RFC 8032 §5.1.6 deterministic Ed25519 signing specification (`R || S`). -/
@[expose] public def ed25519SignSpec (seed32 msg : List UInt8) : List UInt8 :=
  let az := sha512 seed32; let a := clampScalarBytes (az.take 32)
  let pub := edDerivePubkeySpec (az.take 32)
  let r := edScalarReduceBytes (sha512 (az.drop 32 ++ msg))
  let sigR := edScalarmultBaseSpec r
  let k := edScalarReduceBytes (sha512 (sigR ++ pub ++ msg))
  sigR ++ edScalarMulAddBytes k a r

/-- RFC 8032 §5.1.6 `ed25519SignSpec` always produces a 64-byte signature (`R || S`). -/
public theorem ed25519SignSpec_length (seed32 msg : List UInt8) :
    (ed25519SignSpec seed32 msg).length = 64 := by
  dsimp only [ed25519SignSpec]
  rw [List.length_append, edScalarmultBaseSpec, edPointEncode, natToLEBytes_length,
    edScalarMulAddBytes_length]

/-- RFC 8032 §5.1.7 `ed25519VerifyCheck` rejects any non-canonical scalar `S ≥ Ed25519.edL`. -/
public theorem ed25519VerifyCheck_rejects_noncanonical (pub32 msg sig64 : List UInt8)
    (hge : edL ≤ leBytesToNat (sig64.drop 32)) :
    ed25519VerifyCheck pub32 msg sig64 = false := by
  unfold ed25519VerifyCheck
  by_cases hbad : pub32.length ≠ 32 ∨ sig64.length ≠ 64
  · rw [ite_eq_left hbad]
  · rw [ite_eq_right hbad]; dsimp only; rw [ite_eq_left hge]

/-- RFC 8032 §5.1.7 `ed25519VerifyCheck` rejects malformed key (`≠ 32B`) or sig (`≠ 64B`). -/
public theorem ed25519VerifyCheck_rejects_bad_len (pub32 msg sig64 : List UInt8)
    (hbad : pub32.length ≠ 32 ∨ sig64.length ≠ 64) :
    ed25519VerifyCheck pub32 msg sig64 = false := by
  unfold ed25519VerifyCheck; rw [ite_eq_left hbad]

private theorem clampScalarBytes_eq_set (bs : List UInt8) (hl : bs.length = 32) :
    ((bs.set 0 ((bs[0]'(by omega)) &&& 0xf8)).set 31
      (((bs[31]'(by omega)) &&& 0x7f) ||| 0x40)) = clampScalarBytes bs := by
  apply List.ext_getElem
  · simp [clampScalarBytes, hl]
  · intro i hi1 _; have hi32 : i < 32 := by simp [hl] at hi1; exact hi1
    simp only [clampScalarBytes, List.take_of_length_le (by omega : bs.length ≤ 32), hl,
      List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < bs.length), Option.getD_some]
    by_cases h31 : i = 31
    · subst h31; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      by_cases h0 : i = 0
      · subst h0; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]; simp [h0, h31]

private theorem ed25519VerifyCheck_of_valid {pubBs msgBs sigBs : List UInt8}
    {ptA ptR : ExtPoint} (hp : pubBs.length = 32) (hs : sigBs.length = 64)
    (hcan : leBytesToNat (sigBs.drop 32) < edL)
    (hA : edPointDecode pubBs = some ptA) (hR : edPointDecode (sigBs.take 32) = some ptR) :
    ed25519VerifyCheck pubBs msgBs sigBs =
      decide (edScalarmultBaseSpec (sigBs.drop 32) =
        edPointEncode (edPointAdd ptR (edScalarmult
          (leBytesToNat (edScalarReduceBytes (sha512 (sigBs.take 32 ++ pubBs ++ msgBs))))
          ptA))) := by
  have hlen : ¬ (pubBs.length ≠ 32 ∨ sigBs.length ≠ 64) := by simp [hp, hs]
  have hge : ¬ (leBytesToNat (sigBs.drop 32) ≥ edL) := Nat.not_le.mpr hcan
  have hm : ∀ (o1 o2 : Option ExtPoint) (f : ExtPoint → ExtPoint → Bool),
      o1 = some ptA → o2 = some ptR →
      (match o1, o2 with | some a, some r => f a r | _, _ => false) = f ptA ptR := by
    rintro _ _ f rfl rfl; rfl
  change (if pubBs.length ≠ 32 ∨ sigBs.length ≠ 64 then false else
    if leBytesToNat (sigBs.drop 32) ≥ edL then false else
    match edPointDecode pubBs, edPointDecode (sigBs.take 32) with
    | some a, some r =>
      (fun a r => decide (edScalarmultBaseSpec (sigBs.drop 32) =
        edPointEncode (edPointAdd r (edScalarmult
          (leBytesToNat (edScalarReduceBytes (sha512 (sigBs.take 32 ++ pubBs ++ msgBs))))
          a)))) a r
    | _, _ => false) = _
  rw [ite_eq_right hlen, ite_eq_right hge]
  exact hm _ _ _ hA hR

private theorem edPointEncode_length (P : ExtPoint) : (edPointEncode P).length = 32 :=
  natToLEBytes_length 32 _

private theorem edScalarmultBaseSpec_length (s : List UInt8) :
    (edScalarmultBaseSpec s).length = 32 := edPointEncode_length _

/-- `bssl_ed25519_verify(pub32, msg, msg_len, sig64)` fails closed (`0#32`) on null inputs,
non-canonical `S >= L`, or invalid point encodings (`A` or `R`), and returns `1#32` iff exact
RFC 8032 §5.1.7 verification `ed25519VerifyCheck pubBs msgBs sigBs = true` holds
(`Func.wpRoInd`). -/
public theorem bssl_ed25519_verify_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCanon : Γ.Has "bssl_ed25519_scalar_is_canonical" ed25519ScalarCanonSpec)
    (hDec : Γ.Has "ed25519_point_decode_bytes" ed25519PointDecodeBytesSpec)
    (hSha : Γ.Has "asym_sha512_3part" asymSha5123PartSpec)
    (hRed : Γ.Has "ed25519_scalar_reduce_bytes" ed25519ScalarReduceBytesSpec)
    (hSmB : Γ.Has "ed25519_scalarmult_base_bytes" ed25519ScalarmultBaseBytesSpec)
    (hSm : Γ.Has "ed25519_scalarmult_bytes" ed25519ScalarmultBytesSpec)
    (hAdd : Γ.Has "ed25519_point_add_bytes" ed25519PointAddBytesSpec)
    (hEnc : Γ.Has "ed25519_encode_point_bytes" ed25519EncodePointBytesSpec)
    (hEq : Γ.Has "bssl_ct_memeq" bsslCtMemeqSpec)
    (pubPtr msgPtr msgLen sigPtr : BitVec 64) (pubBs msgBs sigBs : List UInt8) (m : Mem 64)
    (hValid : (pubPtr ≠ 0#64 ∧ sigPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)) →
      pubBs.length = 32 ∧ sigBs.length = 64 ∧ msgBs.length = msgLen.toNat ∧
      memHasBytes pubPtr pubBs m ∧ memHasBytes sigPtr sigBs m ∧
      (msgBs.length > 0 → memHasBytes msgPtr msgBs m))
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if pubPtr ≠ 0#64 ∧ sigPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64) ∧
        ed25519VerifyCheck pubBs msgBs sigBs = true then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_ed25519_verify_body (pubPtr, msgPtr, msgLen, sigPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_ed25519_verify_body]
  by_cases hNN : pubPtr ≠ 0#64 ∧ sigPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)
  · obtain ⟨hpubL, hsigL, hmsgL, hpubM, hsigM, hmsgM⟩ := hValid hNN
    obtain ⟨hpNe, hsNe, hmOk⟩ := hNN
    have hmsgLt : msgBs.length < 2 ^ 64 := hmsgL ▸ msgLen.isLt
    have hmsgBv : BitVec.ofNat 64 msgBs.length = msgLen := by rw [hmsgL]; simp
    have hQ' : Q (if ed25519VerifyCheck pubBs msgBs sigBs = true then 1#32 else 0#32, ()) m := by
      simpa [hpNe, hsNe, hmOk] using hQ
    let rBs := sigBs.take 32; let sBs := sigBs.drop 32
    have hrL : rBs.length = 32 := by simp [rBs, hsigL]
    have hsL : sBs.length = 32 := by simp [sBs, hsigL]
    have hrM : memHasBytes sigPtr rBs m := by
      simpa [rBs] using memHasBytes_slice hsigM (off := 0) (len := 32) (by omega) (by omega)
    have hsM : memHasBytes (sigPtr + 32#64) sBs m := by
      have h := memHasBytes_slice hsigM (off := 32) (len := 32) (by omega) (by omega)
      rwa [List.take_of_length_le (by simp [hsigL])] at h
    refine wp_jnz_eq0_ne hpNe (wp_jnz_eq0_ne hsNe ?_)
    refine wp_join_group (fun () m1 => m1 = m) (fun _ () m1 hm1 => ?_) fun _ hJ => by
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
      exact ⟨fun hgt => ⟨fun heq => by
          rcases hmOk with rfl | hne
          · exact absurd hgt (by decide)
          · exact absurd (beq_iff_eq.mp heq) hne,
        fun _ => hJ () m rfl⟩, fun _ => hJ () m rfl⟩
    subst m1; step_addr
    refine wp_call_has hCanon (fun r m1 =>
        r.1 = (if leBytesToNat sBs < edL then 1#32 else 0#32) ∧ m1 = m)
      ⟨sBs, hsL, hsM, rfl, rfl⟩ fun ⟨rcC, ⟨⟩⟩ m2 ⟨hrcC, hm2⟩ => ?_
    subst hrcC; subst m2
    by_cases hCan : leBytesToNat sBs < edL
    · have hCan' : leBytesToNat (sigBs.drop 32) < edL := hCan
      rw [ite_eq_left hCan]; refine wp_jnz_eq0_1 ?_
      have hm0 : Eq m m := rfl
      refine wp_sa_z1 128 15 hm0 fun pA _ h1 dA hdA => wp_sa_z1 128 15 h1 fun pR _ h2 dR hdR =>
        wp_sa_z1 128 15 h2 fun pKA _ h3 dKA hdKA => wp_sa_z1 128 15 h3 fun pRhs _ h4 dRhs hdRhs =>
        wp_sa_z1 64 7 h4 fun pH _ h5 dH hdH => wp_sa_z1 32 3 h5 fun pK _ h6 dK hdK =>
        wp_sa_z1 32 3 h6 fun pLhs _ h7 dLhs hdLhs => wp_sa_z1 32 3 h7 fun pRE _ h8 dRE hdRE => ?_
      refine wp_sa_region h8 ⟨by decide, ⟨16, rfl⟩, by decide⟩ fun pDum _ hmD dDum hdDum => ?_
      refine wp_zero_u8_0 hmD (by decide) (by decide) fun _ hmS => ?_
      have hRet : ∀ (rc : BitVec 32) (mOut : Mem 64),
          (Eq m ⋆ region pA 128 ⋆ region pR 128 ⋆ region pKA 128 ⋆ region pRhs 128 ⋆
            region pH 64 ⋆ region pK 32 ⋆ region pLhs 32 ⋆ region pRE 32 ⋆
            region pDum 1) mOut → Q (rc, ()) m → dDum (rc, ()) mOut := fun rc mOut hreg hq =>
        hdDum (rc, ()) mOut _ hreg fun _ h1 => hdRE (rc, ()) _ _ h1 fun _ h2 =>
        hdLhs (rc, ()) _ _ h2 fun _ h3 => hdK (rc, ()) _ _ h3 fun _ h4 =>
        hdH (rc, ()) _ _ h4 fun _ h5 => hdRhs (rc, ()) _ _ h5 fun _ h6 =>
        hdKA (rc, ()) _ _ h6 fun _ h7 => hdR (rc, ()) _ _ h7 fun _ h8 =>
        hdA (rc, ()) _ _ h8 fun _ h9 => by rw [← h9]; exact hq
      step_addr
      refine wp_call_ed_decode pubPtr pA hDec rfl rfl hpubL hpubM (by fperm hmS)
        (fun ptA _ hDecA hm1 => ?_) (fun m1 hDecA hm1 => by
          have hF : ed25519VerifyCheck pubBs msgBs sigBs = false := by
            unfold ed25519VerifyCheck; rw [ite_eq_right (by omega), ite_eq_right (by omega), hDecA]
          rw [hF] at hQ'; simp only [Bool.false_eq_true, ↓reduceIte] at hQ'
          dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
            CmpOp.evalBits, i64]
          exact ⟨fun _ => hRet 0#32 m1 (by fperm hm1) hQ', fun hf => absurd hf (by decide)⟩)
      refine wp_jnz_ne1_ok ?_; step_addr
      refine wp_call_ed_decode sigPtr pR hDec rfl rfl hrL hrM (by fperm hm1)
        (fun ptR _ hDecR hm2 => ?_) (fun m2 hDecR hm2 => by
          have hF : ed25519VerifyCheck pubBs msgBs sigBs = false := by
            unfold ed25519VerifyCheck
            rw [ite_eq_right (by omega), ite_eq_right (by omega), hDecA, hDecR]
          rw [hF] at hQ'; simp only [Bool.false_eq_true, ↓reduceIte] at hQ'
          have rA := bytes_to_region_sep (extPointBytes_length ptA) (by fperm hm2)
          dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
            CmpOp.evalBits, i64]
          exact ⟨fun _ => hRet 0#32 m2 (by fperm rA) hQ', fun hf => absurd hf (by decide)⟩)
      have hptAb := edPointDecode_bounds hDecA; have hptRb := edPointDecode_bounds hDecR
      refine wp_jnz_ne1_ok ?_
      refine wp_sa_z8 48 5 hm2 fun pHv mHv0 hmHv0 dHv hdHv => ?_
      refine wp_fill_ivec3 pHv sigPtr 32#64 pubPtr 32#64 msgPtr msgLen
        rfl rfl rfl rfl rfl rfl hmHv0 fun mHvF hmHvF => ?_
      step_addr
      have hHvM : memHasIvec3 pHv sigPtr 32#64 pubPtr 32#64 msgPtr msgLen mHvF :=
        ⟨_, by unfold ivec3Mem ivecMem; fperm hmHvF⟩
      have hmLift : (Eq m ⋆ (cell64 pHv sigPtr ⋆ cell64 (pHv + 8#64) 32#64 ⋆
          cell64 (pHv + 16#64) pubPtr ⋆ cell64 (pHv + 16#64 + 8#64) 32#64 ⋆
          cell64 (pHv + 32#64) msgPtr ⋆ cell64 (pHv + 32#64 + 8#64) msgLen ⋆
          bytes pR (extPointBytes ptR) ⋆ bytes pA (extPointBytes ptA) ⋆
          region pKA 128 ⋆ region pRhs 128 ⋆ region pH 64 ⋆ region pK 32 ⋆
          region pLhs 32 ⋆ region pRE 32 ⋆ region pDum 1)) mHvF := by fperm hmHvF
      refine wp_call_has hSha (fun r m3 => r.1 = 1#32 ∧
          (bytes pH (sha512 (rBs ++ pubBs ++ msgBs)) ⋆
            ivec3Mem pHv sigPtr 32#64 pubPtr 32#64 msgPtr msgLen ⋆
            bytes pR (extPointBytes ptR) ⋆ bytes pA (extPointBytes ptA) ⋆
            region pKA 128 ⋆ region pRhs 128 ⋆ region pK 32 ⋆
            region pLhs 32 ⋆ region pRE 32 ⋆ region pDum 1 ⋆ Eq m) m3)
        (by dsimp only [asymSha5123PartSpec, vals, Arg.val]
            exact ⟨sigPtr, pubPtr, msgPtr, rBs, pubBs, msgBs, _, by omega, by omega, hmsgLt,
              by fperm hmHvF, by rw [hrL, hpubL, hmsgBv]; exact hHvM,
              fun _ => memHasBytes_lift hmLift hrM, fun _ => memHasBytes_lift hmLift hpubM,
              fun h => memHasBytes_lift hmLift (hmsgM h),
              fun _ h => ⟨rfl, by unfold ivec3Mem ivecMem; fperm h⟩⟩)
        fun ⟨rs, ⟨⟩⟩ m3 ⟨hrs, hm3⟩ => ?_
      subst hrs; refine wp_jnz_eq0_1 ?_
      have hhL : (sha512 (rBs ++ pubBs ++ msgBs)).length = 64 := sha512_length _
      step_addr
      refine wp_call_bytes6_1in pH pK hRed rfl rfl hhL (by decide) (by decide) trivial
        (by fperm hm3) fun _ hm4 => ?_
      refine wp_jnz_ne1_ok ?_; step_addr
      obtain ⟨m_rs, hspS, hrejS⟩ := sep_eq_memHasBytes_split (by fperm hm4) hsM
      refine wp_call_bytes6_1in (sigPtr + 32#64) pLhs hSmB rfl rfl hsL (by decide) (by decide)
        trivial (by fperm hspS) fun m5 hm5 => ?_
      have hm5' := hrejS _ m5 (by fperm hm5); refine wp_jnz_ne1_ok ?_
      let kBs := edScalarReduceBytes (sha512 (rBs ++ pubBs ++ msgBs))
      have hkL : kBs.length = 32 := edScalarReduceBytes_length _
      step_addr
      refine wp_call_bytes6_2in pK pA pKA hSm rfl rfl rfl hkL (extPointBytes_length ptA)
        (by decide) (by decide) (by decide) (fun _ => ⟨ptA, hptAb, rfl⟩) (by fperm hm5')
        fun _ hm6 => ?_
      rw [extPointBytes_decode_eq hptAb] at hm6; dsimp only at hm6; refine wp_jnz_ne1_ok ?_
      let ptKA := edScalarmult (leBytesToNat kBs) ptA
      have hptKAb := edScalarmult_bounds (leBytesToNat kBs) ptA
      step_addr
      refine wp_call_bytes6_2in pR pKA pRhs hAdd rfl rfl rfl (extPointBytes_length ptR)
        (extPointBytes_length ptKA) (by decide) (by decide) (by decide)
        ⟨fun _ => ⟨ptR, hptRb, rfl⟩, fun _ => ⟨ptKA, hptKAb, rfl⟩⟩ (by fperm hm6) fun _ hm7 => ?_
      rw [extPointBytes_decode_eq hptRb, extPointBytes_decode_eq hptKAb] at hm7
      dsimp only at hm7; refine wp_jnz_ne1_ok ?_
      let ptRhs := edPointAdd ptR ptKA; have hptRhsb := edPointAdd_bounds ptR ptKA
      step_addr
      refine wp_call_bytes6_1in pRhs pRE hEnc rfl rfl (extPointBytes_length ptRhs) (by decide)
        (by decide) (fun _ => ⟨ptRhs, hptRhsb, rfl⟩) (by fperm hm7) fun m8 hm8 => ?_
      rw [extPointBytes_length ptRhs] at hm8; dsimp only at hm8
      rw [extPointBytes_decode_eq hptRhsb] at hm8; refine wp_jnz_ne1_ok ?_
      let lhsBs := edScalarmultBaseSpec sBs; let rhsBs := edPointEncode ptRhs
      have hm8' : (bytes pRE rhsBs ⋆ bytes pRhs (extPointBytes ptRhs) ⋆
          bytes pR (extPointBytes ptR) ⋆ bytes pKA (extPointBytes ptKA) ⋆
          bytes pK kBs ⋆ bytes pA (extPointBytes ptA) ⋆ bytes pLhs lhsBs ⋆
          bytes pH (sha512 (rBs ++ pubBs ++ msgBs)) ⋆
          ivec3Mem pHv sigPtr 32#64 pubPtr 32#64 msgPtr msgLen ⋆
          region pDum 1 ⋆ Eq m) m8 := by dsimp only [rhsBs, ptRhs] at hm8 ⊢; fperm hm8
      step_addr
      refine wp_call_ct_memeq pLhs pRE (xs := lhsBs) (ys := rhsBs) hEq rfl rfl
        (edScalarmultBaseSpec_length sBs) (edPointEncode_length ptRhs) (by decide)
        (memHasBytes_of_sep (by fperm hm8')) (memHasBytes_of_sep (by fperm hm8')) ?_
      have hDone : ∀ rc, Q (rc, ()) m → dHv (rc, ()) m8 := fun rc hq => by
        have r1 := ivec3Mem_to_region (by fperm hm8')
        refine hdHv (rc, ()) m8 _ (by fperm r1) fun m9 hm9 => hRet rc m9 ?_ hq
        have r2 := bytes_to_region_sep (extPointBytes_length ptA) (by fperm hm9)
        have r3 := bytes_to_region_sep (extPointBytes_length ptR) (by fperm r2)
        have r4 := bytes_to_region_sep (extPointBytes_length ptKA) (by fperm r3)
        have r5 := bytes_to_region_sep (extPointBytes_length ptRhs) (by fperm r4)
        have r6 := bytes_to_region_sep hhL (by fperm r5)
        have r7 := bytes_to_region_sep hkL (by fperm r6)
        have r8 := bytes_to_region_sep (bs := lhsBs) (edScalarmultBaseSpec_length sBs) (by fperm r7)
        have r9 := bytes_to_region_sep (bs := rhsBs) (edPointEncode_length ptRhs) (by fperm r8)
        fperm r9
      rw [ed25519VerifyCheck_of_valid hpubL hsigL hCan' hDecA hDecR] at hQ'
      dsimp only [lhsBs, rhsBs, ptRhs, ptKA, kBs, rBs, sBs] at hDone ⊢
      by_cases hEqB : edScalarmultBaseSpec (sigBs.drop 32) =
          edPointEncode (edPointAdd ptR (edScalarmult
            (leBytesToNat (edScalarReduceBytes (sha512 (sigBs.take 32 ++ pubBs ++ msgBs)))) ptA))
      · rw [ite_eq_left hEqB]; rw [decide_eq_true hEqB] at hQ'; simp only [↓reduceIte] at hQ'
        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
        intro ⟨J, ⟨⟩⟩ hJ
        exact ⟨fun _ => hJ.1 (1#32, ()) m8 (hDone 1#32 hQ'), fun hf => absurd hf (by decide)⟩
      · rw [ite_eq_right hEqB]; rw [decide_eq_false hEqB] at hQ'
        simp only [Bool.false_eq_true, ↓reduceIte] at hQ'
        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
        intro ⟨J, ⟨⟩⟩ hJ
        exact ⟨fun hf => absurd hf (by decide), fun _ => hJ.1 (0#32, ()) m8 (hDone 0#32 hQ')⟩
    · rw [ite_eq_right hCan]
      have hF : ed25519VerifyCheck pubBs msgBs sigBs = false := by
        dsimp only [sBs] at hCan
        unfold ed25519VerifyCheck; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hF] at hQ'; simp only [Bool.false_eq_true, ↓reduceIte] at hQ'
      sym => fsteps_nogrp; tactic => exact hQ'
  · have hQ0 : Q (0#32, ()) m := by
      have hff : ¬ (pubPtr ≠ 0#64 ∧ sigPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64) ∧
          ed25519VerifyCheck pubBs msgBs sigBs = true) := fun h => hNN ⟨h.1, h.2.1, h.2.2.1⟩
      simpa [hff] using hQ
    sym =>
      fsteps_nogrp
      · tactic => exact hQ0
      · tactic => exact hQ0
      · ftactic =>
          refine wp_join_group (fun () _ => False) (fun _ _ _ h => False.elim h)
            fun _ _ => by
              sym =>
                fsteps_nogrp
                all_goals tactic =>
                  first | exact hQ0 | exact absurd ‹_› (fun _ => hNN ⟨‹_›, ‹_›, Or.inr ‹_›⟩) |
                    (have h0 : BitVec.toNat (0 : BitVec 64) = 0 := rfl
                     exact hNN ⟨‹_›, ‹_›, Or.inl (BitVec.eq_of_toNat_eq (by omega))⟩)

/-- Compositional spec for `bssl_ed25519_verify(pub32, msg, msg_len, sig64)`. -/
@[expose] public def ed25519VerifySpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (pubPtr, msgPtr, msgLen, sigPtr, ()) m Q _ =>
    ∃ pubBs msgBs sigBs : List UInt8,
      ((pubPtr ≠ 0#64 ∧ sigPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)) →
        pubBs.length = 32 ∧ sigBs.length = 64 ∧ msgBs.length = msgLen.toNat ∧
        memHasBytes pubPtr pubBs m ∧ memHasBytes sigPtr sigBs m ∧
        (msgBs.length > 0 → memHasBytes msgPtr msgBs m)) ∧
      Q (if pubPtr ≠ 0#64 ∧ sigPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64) ∧
          ed25519VerifyCheck pubBs msgBs sigBs = true then 1#32 else 0#32, ()) m

private theorem edDerivePubkeySpec_length (h : List UInt8) :
    (edDerivePubkeySpec h).length = 32 := edPointEncode_length _

private theorem clampScalarBytes_length32 {bs : List UInt8} (hl : bs.length = 32) :
    (clampScalarBytes bs).length = 32 := by simp [clampScalarBytes, hl]

private theorem wp_abs_qx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64}
    (h : ∀ (Q' : Post rs) (X' : XPost), Q' = Q → X' = X → wp Γ Q' X' e m) :
    wp Γ Q X e m := h Q X rfl rfl

private theorem wp_let_eval {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs}
    (h : op.wp (fun vs => wp Γ Q X (k vs) m)) : wp Γ Q X (.let_ op k) m := h

private theorem wp_memzero_0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p : BitVec 64) {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) (hn : n < 2 ^ 64)
    (hm : (region p n ⋆ R) m) (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p, Arg.var q1.fst, ()) } fun q2 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q2.fst, Arg.imm (BitVec.ofNat 64 n), ()) k) m :=
  wp_sext0 (wp_let_add_0 rfl (wp_call_memzero p hZero rfl hn hm fun m' hm' =>
    hk m' (bytes_to_region_sep (@List.length_replicate UInt8 n 0) hm')))

/-- `bssl_ed25519_sign(priv_seed32, msg, msg_len, out_sig64)` fails closed (`0#32`, heap
untouched) on null inputs; otherwise computes exact RFC 8032 §5.1.6 `ed25519SignSpec` (`R || S`)
into `out_sig64`, returns `1#32`, and unconditionally zeroes all 10 secret stack buffers via
`bssl_memzero_u8` (`Func.wpRoInd`). -/
public theorem bssl_ed25519_sign_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSha : Γ.Has "asym_sha512_3part" asymSha5123PartSpec)
    (hDer : Γ.Has "ed25519_derive_pubkey_bytes" ed25519DerivePubkeyBytesSpec)
    (hRed : Γ.Has "ed25519_scalar_reduce_bytes" ed25519ScalarReduceBytesSpec)
    (hSmB : Γ.Has "ed25519_scalarmult_base_bytes" ed25519ScalarmultBaseBytesSpec)
    (hMul : Γ.Has "ed25519_scalar_muladd_bytes" ed25519ScalarMuladdBytesSpec)
    (hCpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (seedPtr msgPtr msgLen outPtr : BitVec 64) (seedBs msgBs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hValid : (seedPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)) →
      seedBs.length = 32 ∧ msgBs.length = msgLen.toNat ∧ (region outPtr 64 ⋆ R) m ∧
      memHasBytes seedPtr seedBs m ∧ (msgBs.length > 0 → memHasBytes msgPtr msgBs m))
    (Q : Post [i32]) (X : XPost)
    (hQNull : ¬ (seedPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)) →
      Q (0#32, ()) m)
    (hQOk : (seedPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)) →
      ∀ m', (bytes outPtr (ed25519SignSpec seedBs msgBs) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_ed25519_sign_body (seedPtr, msgPtr, msgLen, outPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_ed25519_sign_body]
  by_cases hNN : seedPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)
  · obtain ⟨hseedL, hmsgL, hmOut, hseedM, hmsgM⟩ := hValid hNN
    obtain ⟨hsNe, hoNe, hmOk⟩ := hNN
    have hQOk' := hQOk ⟨hsNe, hoNe, hmOk⟩
    have hmsgLt : msgBs.length < 2 ^ 64 := hmsgL ▸ msgLen.isLt
    have hmsgBv : BitVec.ofNat 64 msgBs.length = msgLen := by rw [hmsgL]; simp
    refine wp_jnz_eq0_ne hsNe (wp_jnz_eq0_ne hoNe ?_)
    refine wp_join_group (fun () m1 => m1 = m) (fun _ () m1 hm1 => ?_) fun _ hJ => by
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
      exact ⟨fun hgt => ⟨fun heq => by
          rcases hmOk with rfl | hne
          · exact absurd hgt (by decide)
          · exact absurd (beq_iff_eq.mp heq) hne,
        fun _ => hJ () m rfl⟩, fun _ => hJ () m rfl⟩
    subst m1; have hm0 : Eq m m := rfl
    refine wp_sa_z1 64 7 hm0 fun pAz _ h1 dAz hdAz => wp_sa_z1 32 3 h1 fun pA32 _ h2 dA32 hdA32 =>
      wp_sa_z1 32 3 h2 fun pPub _ h3 dPub hdPub => wp_sa_z1 64 7 h3 fun pRH _ h4 dRH hdRH =>
      wp_sa_z1 32 3 h4 fun pR32 _ h5 dR32 hdR32 => wp_sa_z1 64 7 h5 fun pKH _ h6 dKH hdKH =>
      wp_sa_z1 64 7 h6 fun pBc _ h7 dBc hdBc => wp_sa_z1 32 3 h7 fun pK32 _ h8 dK32 hdK32 =>
      wp_sa_z1 32 3 h8 fun pSigR _ h9 dSigR hdSigR =>
      wp_sa_z1 32 3 h9 fun pSigS _ h10 dSigS hdSigS => ?_
    refine wp_sa_region h10 ⟨by decide, ⟨16, rfl⟩, by decide⟩ fun pDum _ hmD dDum hdDum => ?_
    refine wp_zero_u8_0 hmD (by decide) (by decide) fun _ hmD0 => ?_
    refine wp_sa_z8 48 5 hmD0 fun pAzv mS0 hmS0 dAzv hdAzv => ?_
    refine wp_fill_ivec3 pAzv seedPtr 32#64 pDum 0#64 pDum 0#64
      rfl rfl rfl rfl rfl rfl hmS0 fun mS1 hmS1 => ?_
    obtain ⟨azBs, hazBs⟩ : ∃ x, x = sha512 seedBs := ⟨_, rfl⟩
    obtain ⟨az0, haz0⟩ : ∃ x, x = azBs.take 32 := ⟨_, rfl⟩
    obtain ⟨az1, haz1⟩ : ∃ x, x = azBs.drop 32 := ⟨_, rfl⟩
    obtain ⟨aBs, haBs⟩ : ∃ x, x = clampScalarBytes az0 := ⟨_, rfl⟩
    obtain ⟨pubBs, hpubBs⟩ : ∃ x, x = edDerivePubkeySpec az0 := ⟨_, rfl⟩
    obtain ⟨rHash, hrHash⟩ : ∃ x, x = sha512 (az1 ++ msgBs) := ⟨_, rfl⟩
    obtain ⟨rBs, hrBs⟩ : ∃ x, x = edScalarReduceBytes rHash := ⟨_, rfl⟩
    obtain ⟨sigR, hsigR⟩ : ∃ x, x = edScalarmultBaseSpec rBs := ⟨_, rfl⟩
    obtain ⟨kHash, hkHash⟩ : ∃ x, x = sha512 (sigR ++ pubBs ++ msgBs) := ⟨_, rfl⟩
    obtain ⟨kBs, hkBs⟩ : ∃ x, x = edScalarReduceBytes kHash := ⟨_, rfl⟩
    obtain ⟨sigS, hsigS⟩ : ∃ x, x = edScalarMulAddBytes kBs aBs rBs := ⟨_, rfl⟩
    have hSpecEq : ed25519SignSpec seedBs msgBs = sigR ++ sigS := by
      dsimp only [ed25519SignSpec]
      rw [← hazBs, ← haz0, ← haz1, ← haBs, ← hpubBs, ← hrHash, ← hrBs, ← hsigR,
        ← hkHash, ← hkBs, ← hsigS]
    have hazL : azBs.length = 64 := hazBs ▸ sha512_length _
    have haz0L : az0.length = 32 := by rw [haz0]; simp [hazL]
    have haz1L : az1.length = 32 := by rw [haz1]; simp [hazL]
    have haL : aBs.length = 32 := haBs ▸ clampScalarBytes_length32 haz0L
    have hpubL : pubBs.length = 32 := hpubBs ▸ edDerivePubkeySpec_length _
    have hrHL : rHash.length = 64 := hrHash ▸ sha512_length _
    have hrL : rBs.length = 32 := hrBs ▸ edScalarReduceBytes_length _
    have hsRL : sigR.length = 32 := hsigR ▸ edScalarmultBaseSpec_length _
    have hkHL : kHash.length = 64 := hkHash ▸ sha512_length _
    have hkL : kBs.length = 32 := hkBs ▸ edScalarReduceBytes_length _
    have hsSL : sigS.length = 32 := hsigS ▸ edScalarMulAddBytes_length _ _ _
    let F0 : Mem 64 → Prop :=
      region pDum 1 ⋆ ivec3Mem pAzv seedPtr 32#64 pDum 0#64 pDum 0#64
    let RRest : Mem 64 → Prop :=
      region pRH 64 ⋆ region pR32 32 ⋆ region pKH 64 ⋆ region pBc 64 ⋆
      region pK32 32 ⋆ region pSigR 32 ⋆ region pSigS 32
    let FAz : Mem 64 → Prop :=
      bytes pAz az0 ⋆ bytes (pAz + 32#64) az1 ⋆ bytes pA32 aBs ⋆ bytes pPub pubBs
    let FR : Mem 64 → Prop :=
      bytes pRH rHash ⋆ bytes pR32 rBs ⋆ bytes pSigR sigR
    let FK : Mem 64 → Prop :=
      bytes pKH kHash ⋆ bytes pBc (aBs ++ rBs) ⋆ bytes pK32 kBs ⋆ bytes pSigS sigS
    refine wp_abs_qx fun Q' X' _ _ => ?_
    -- Join 1: after SHA-512(seed)
    refine wp_join_group (fun (ok, ()) m1 => ok = 1#32 ∧
        (bytes pAz azBs ⋆ region pA32 32 ⋆ region pPub 32 ⋆ RRest ⋆ F0 ⋆ Eq m) m1) ?_ ?_
    · rintro _ ⟨ok1, ⟨⟩⟩ m1 ⟨hok1, hm1⟩; subst hok1
      -- Join 2: after clamping a32 & deriving pub32
      refine wp_join_group (fun (ok, ()) m2 => ok = 1#32 ∧
          (FAz ⋆ RRest ⋆ F0 ⋆ Eq m) m2) ?_ ?_
      · rintro _ ⟨ok2, ⟨⟩⟩ m2 ⟨hok2, hm2⟩; subst hok2
        -- Join 3: after r_hash, r32, sig_r
        refine wp_join_group (fun (ok, ()) m3 => ok = 1#32 ∧
            (FAz ⋆ FR ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
              region pSigS 32 ⋆ F0 ⋆ Eq m) m3) ?_ ?_
        · rintro _ ⟨ok3, ⟨⟩⟩ m3 ⟨hok3, hm3⟩; subst hok3
          -- Join 4: after k_hash
          refine wp_join_group (fun (ok, ()) m4 => ok = 1#32 ∧
              (FAz ⋆ FR ⋆ bytes pKH kHash ⋆ region pBc 64 ⋆ region pK32 32 ⋆
                region pSigS 32 ⋆ F0 ⋆ Eq m) m4) ?_ ?_
          · rintro _ ⟨ok4, ⟨⟩⟩ m4 ⟨hok4, hm4⟩; subst hok4
            -- Join 5: after bc64, k32, sig_s
            refine wp_join_group (fun (ok, ()) m5 => ok = 1#32 ∧
                (FAz ⋆ FR ⋆ FK ⋆ F0 ⋆ Eq m) m5) ?_ ?_
            · rintro _ ⟨ok5, ⟨⟩⟩ m5 ⟨hok5, hm5⟩; subst hok5
              -- Join 6: after copying sig_r || sig_s to out_sig64
              refine wp_join_group (fun () m6 =>
                  (region pSigR 32 ⋆ region pSigS 32 ⋆ region pAz 64 ⋆ region pA32 32 ⋆
                    region pPub 32 ⋆ region pRH 64 ⋆ region pR32 32 ⋆ region pKH 64 ⋆
                    region pBc 64 ⋆ region pK32 32 ⋆ (region pDum 1 ⋆ region pAzv 48 ⋆
                    bytes outPtr (ed25519SignSpec seedBs msgBs) ⋆ R)) m6) ?_ ?_
              · -- Unconditional zeroization of all 10 secret stack buffers & stack unwind
                rintro _ ⟨⟩ m6 hm6
                refine wp_memzero_0 pSigR hZero (by decide) (by fperm hm6) fun _ z1 => ?_
                refine wp_memzero_0 pSigS hZero (by decide) (by fperm z1) fun _ z2 => ?_
                refine wp_memzero_0 pAz hZero (by decide) (by fperm z2) fun _ z3 => ?_
                refine wp_memzero_0 pA32 hZero (by decide) (by fperm z3) fun _ z4 => ?_
                refine wp_memzero_0 pPub hZero (by decide) (by fperm z4) fun _ z5 => ?_
                refine wp_memzero_0 pRH hZero (by decide) (by fperm z5) fun _ z6 => ?_
                refine wp_memzero_0 pR32 hZero (by decide) (by fperm z6) fun _ z7 => ?_
                refine wp_memzero_0 pKH hZero (by decide) (by fperm z7) fun _ z8 => ?_
                refine wp_memzero_0 pBc hZero (by decide) (by fperm z8) fun _ z9 => ?_
                refine wp_memzero_0 pK32 hZero (by decide) (by fperm z9) fun mZ hmZ => ?_
                have hReg : ((bytes outPtr (ed25519SignSpec seedBs msgBs) ⋆ R) ⋆ region pAz 64 ⋆
                    region pA32 32 ⋆ region pPub 32 ⋆ region pRH 64 ⋆ region pR32 32 ⋆
                    region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆ region pSigR 32 ⋆
                    region pSigS 32 ⋆ region pDum 1 ⋆ region pAzv 48) mZ := by fperm hmZ
                exact hdAzv (1#32, ()) mZ _ hReg fun _ u1 =>
                  hdDum (1#32, ()) _ _ u1 fun _ u2 =>
                  hdSigS (1#32, ()) _ _ u2 fun _ u3 =>
                  hdSigR (1#32, ()) _ _ u3 fun _ u4 =>
                  hdK32 (1#32, ()) _ _ u4 fun _ u5 =>
                  hdBc (1#32, ()) _ _ u5 fun _ u6 =>
                  hdKH (1#32, ()) _ _ u6 fun _ u7 =>
                  hdR32 (1#32, ()) _ _ u7 fun _ u8 =>
                  hdRH (1#32, ()) _ _ u8 fun _ u9 =>
                  hdPub (1#32, ()) _ _ u9 fun _ u10 =>
                  hdA32 (1#32, ()) _ _ u10 fun _ u11 =>
                  hdAz (1#32, ()) _ _ u11 hQOk'
              · -- Stage 6 body: write sig_r || sig_s to out_sig64
                intro J6 hJ6; refine wp_jnz_ne0_1 ?_
                have hmOut' := sep_subst_eq_l (by fperm hm5) hmOut
                have hOutSp := region_split_sep (p := outPtr) (a := 32) (b := 32) (by decide)
                  (by fperm hmOut')
                step_addr
                refine wp_call_memcpy outPtr pSigR hCpy rfl rfl hsRL (by decide)
                  (by fperm hOutSp)
                  (memHasBytes_of_sep (by dsimp only [FR] at hOutSp; fperm hOutSp))
                  fun _ hc1 => ?_
                step_addr
                refine wp_call_memcpy (outPtr + 32#64) pSigS hCpy rfl rfl hsSL (by decide)
                  (by fperm hc1)
                  (memHasBytes_of_sep (by dsimp only [FK] at hc1; fperm hc1)) fun _ hc2 => ?_
                have hOutM := bytes_append_sep (p := outPtr) (a := sigR) (b := sigS)
                  (by omega) (by rw [hsRL]; fperm hc2)
                rw [← hSpecEq] at hOutM
                dsimp only [FAz, FR, FK, F0] at hOutM
                have hAzM := bytes_append_sep (p := pAz) (a := az0) (b := az1)
                  (by omega) (by rw [haz0L]; fperm hOutM)
                have hAzEq : az0 ++ az1 = azBs := by rw [haz0, haz1, List.take_append_drop]
                rw [hAzEq] at hAzM
                have g1 := bytes_to_region_sep (p := pSigR) hsRL (by fperm hAzM)
                have g2 := bytes_to_region_sep (p := pSigS) hsSL (by fperm g1)
                have g3 := bytes_to_region_sep (p := pAz) hazL (by fperm g2)
                have g4 := bytes_to_region_sep (p := pA32) haL (by fperm g3)
                have g5 := bytes_to_region_sep (p := pPub) hpubL (by fperm g4)
                have g6 := bytes_to_region_sep (p := pRH) hrHL (by fperm g5)
                have g7 := bytes_to_region_sep (p := pR32) hrL (by fperm g6)
                have g8 := bytes_to_region_sep (p := pKH) hkHL (by fperm g7)
                have g9 := bytes_to_region_sep (p := pBc)
                  (show (aBs ++ rBs).length = 64 by rw [List.length_append, haL, hrL])
                  (by fperm g8)
                have g10 := bytes_to_region_sep (p := pK32) hkL (by fperm g9)
                have g11 := ivec3Mem_to_region (by fperm g10)
                exact hJ6 () _ (by fperm g11)
            · -- Stage 5 body: bc64 = a32 || r32, k32 = reduce(k_hash), sig_s = muladd(k32, bc64)
              intro J5 hJ5; refine wp_jnz_ne0_1 ?_
              have hBcSp := region_split_sep (p := pBc) (a := 32) (b := 32) (by decide)
                (by fperm hm4)
              step_addr
              refine wp_call_memcpy pBc pA32 hCpy rfl rfl haL (by decide)
                (by fperm hBcSp) (memHasBytes_of_sep (by dsimp only [FAz] at hBcSp; fperm hBcSp))
                fun _ hbc1 => ?_
              step_addr
              refine wp_call_memcpy (pBc + 32#64) pR32 hCpy rfl rfl hrL (by decide)
                (by fperm hbc1) (memHasBytes_of_sep (by dsimp only [FR] at hbc1; fperm hbc1))
                fun _ hbc2 => ?_
              have hBcM := bytes_append_sep (p := pBc) (a := aBs) (b := rBs)
                (by omega) (by rw [haL]; fperm hbc2)
              refine wp_join_group (fun (ok, ()) m5 => ok = 1#32 ∧ (FAz ⋆ FR ⋆ FK ⋆ F0 ⋆ Eq m) m5)
                (fun _ xs m5 h5 => hJ5 xs m5 h5) fun J5i hJ5i => ?_
              step_addr
              refine wp_call_bytes6_1in pKH pK32 hRed rfl rfl hkHL (by decide) (by decide)
                trivial (by fperm hBcM) fun _ hmK32 => ?_
              rw [← hkBs] at hmK32
              refine wp_jnz_ne1_ok ?_; step_addr
              have hBcL : (aBs ++ rBs).length = 64 := by rw [List.length_append, haL, hrL]
              refine wp_call_bytes6_2in pK32 pBc pSigS (in1Bs := aBs ++ rBs) hMul rfl rfl rfl
                hkL hBcL (by decide) (by decide) (by decide) trivial
                (by fperm hmK32) fun _ hmSS => ?_
              rw [List.take_left' haL, List.drop_left' haL, ← hsigS] at hmSS
              refine wp_jnz_ne1_ok ?_
              exact hJ5i (1#32, ()) _ ⟨rfl, by dsimp only [FK]; fperm hmSS⟩
          · -- Stage 4 body: k_hash = sha512(sig_r || pub32 || msg)
            intro J4 hJ4; refine wp_jnz_ne0_1 ?_
            refine wp_sa_z8 48 5 hm3 fun pKv mK0 hmK0 dKv hdKv => ?_
            obtain ⟨_, _, _, _, _, _, hKv0⟩ := region_to_ivec3Mem hmK0
            unfold ivec3Mem ivecMem at hKv0
            step_addr; refine wp_store_cell64_at pKv pSigR rfl rfl (by fperm hKv0) fun _ hKv1 => ?_
            refine wp_ivec_len pKv pKv (by simp [Base.bv64_signExtend_zero]) (l := 32#64) rfl
              (by fperm hKv1) fun _ hKv2 => ?_
            step_addr
            refine wp_store_cell64_at (pKv + 16#64) pPub rfl rfl (by fperm hKv2) fun _ hKv3 => ?_
            refine wp_ivec_len pKv (pKv + 16#64) (by simp [Base.bv64_signExtend_one]) (l := 32#64)
              rfl (by fperm hKv3) fun _ hKv4 => ?_
            refine wp_ivec_slot pKv (pKv + 32#64)
              (by rw [Base.bv64_signExtend_two, bv_m2_16]) (d := msgPtr) (l := msgLen)
              rfl rfl (by fperm hKv4) fun mK1 hmK1 => ?_
            refine wp_join_group (fun (ok, ()) m4 => ok = 1#32 ∧
                (FAz ⋆ FR ⋆ bytes pKH kHash ⋆ region pBc 64 ⋆ region pK32 32 ⋆
                  region pSigS 32 ⋆ F0 ⋆ region pKv 48 ⋆ Eq m) m4)
              (fun _ ⟨ok4, ⟨⟩⟩ m4 ⟨hok4, hm4⟩ => by
                subst hok4
                exact hdKv (1#32, ()) m4 _ (by fperm hm4) fun _ hu =>
                  hJ4 (1#32, ()) _ ⟨rfl, by fperm hu⟩)
              fun J4i hJ4i => ?_
            step_addr
            have hKvM : memHasIvec3 pKv pSigR 32#64 pPub 32#64 msgPtr msgLen mK1 :=
              ⟨_, by unfold ivec3Mem ivecMem; fperm hmK1⟩
            have hmK1' : (region pKH 64 ⋆
                (ivec3Mem pKv pSigR 32#64 pPub 32#64 msgPtr msgLen ⋆ FAz ⋆ FR ⋆
                  region pBc 64 ⋆ region pK32 32 ⋆ region pSigS 32 ⋆ F0 ⋆ Eq m)) mK1 := by
              unfold ivec3Mem ivecMem; fperm hmK1
            have hLift4 : (Eq m ⋆ (region pKH 64 ⋆
                ivec3Mem pKv pSigR 32#64 pPub 32#64 msgPtr msgLen ⋆ FAz ⋆ FR ⋆
                region pBc 64 ⋆ region pK32 32 ⋆ region pSigS 32 ⋆ F0)) mK1 := by fperm hmK1'
            have hSigRM : memHasBytes pSigR sigR mK1 :=
              ⟨_, by dsimp only [FR] at hmK1'; fperm hmK1'⟩
            have hPubM : memHasBytes pPub pubBs mK1 :=
              ⟨_, by dsimp only [FAz] at hmK1'; fperm hmK1'⟩
            refine wp_call_has hSha (fun r m4 => r.1 = 1#32 ∧ (bytes pKH kHash ⋆
                ivec3Mem pKv pSigR 32#64 pPub 32#64 msgPtr msgLen ⋆ FAz ⋆ FR ⋆
                region pBc 64 ⋆ region pK32 32 ⋆ region pSigS 32 ⋆ F0 ⋆ Eq m) m4)
              (by dsimp only [asymSha5123PartSpec, vals, Arg.val]
                  exact ⟨pSigR, pPub, msgPtr, sigR, pubBs, msgBs, _, by omega, by omega, hmsgLt,
                    hmK1', by rw [hsRL, hpubL, hmsgBv]; exact hKvM,
                    fun _ => hSigRM, fun _ => hPubM,
                    fun h => memHasBytes_lift hLift4 (hmsgM h),
                    fun _ h => ⟨rfl, by rw [← hkHash] at h; fperm h⟩⟩)
              fun ⟨rk, ⟨⟩⟩ m4 ⟨hrk, hm4⟩ => ?_
            subst hrk; refine wp_jnz_eq0_1 ?_
            have hKvR := ivec3Mem_to_region (by fperm hm4)
            exact hJ4i (1#32, ()) _ ⟨rfl, by fperm hKvR⟩
        · -- Stage 3 body: r_hash = sha512(az[32..64) || msg), r32 = reduce, sig_r = [r32]B
          intro J3 hJ3; refine wp_jnz_ne0_1 ?_
          refine wp_sa_z8 48 5 hm2 fun pRv mR0 hmR0 dRv hdRv => ?_
          obtain ⟨_, _, _, _, _, _, hRv0⟩ := region_to_ivec3Mem hmR0
          unfold ivec3Mem ivecMem at hRv0
          step_addr
          refine wp_store_cell64_at pRv (pAz + 32#64) rfl rfl (by fperm hRv0) fun _ hRv1 => ?_
          refine wp_ivec_len pRv pRv (by simp [Base.bv64_signExtend_zero]) (l := 32#64) rfl
            (by fperm hRv1) fun _ hRv2 => ?_
          refine wp_ivec_slot pRv (pRv + 16#64) (by simp [Base.bv64_signExtend_one])
            (d := msgPtr) (l := msgLen) rfl rfl (by fperm hRv2) fun _ hRv3 => ?_
          refine wp_ivec_slot pRv (pRv + 32#64)
            (by rw [Base.bv64_signExtend_two, bv_m2_16]) (d := pDum) (l := 0#64)
            rfl rfl (by fperm hRv3) fun mR1 hmR1 => ?_
          refine wp_join_group (fun (ok, ()) m3 => ok = 1#32 ∧
              (FAz ⋆ FR ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
                region pSigS 32 ⋆ F0 ⋆ region pRv 48 ⋆ Eq m) m3)
            (fun _ ⟨ok3, ⟨⟩⟩ m3 ⟨hok3, hm3⟩ => by
              subst hok3
              exact hdRv (1#32, ()) m3 _ (by fperm hm3) fun _ hu =>
                hJ3 (1#32, ()) _ ⟨rfl, by fperm hu⟩)
            fun J3i hJ3i => ?_
          step_addr
          have hRvM : memHasIvec3 pRv (pAz + 32#64) 32#64 msgPtr msgLen pDum 0#64 mR1 :=
            ⟨_, by unfold ivec3Mem ivecMem; fperm hmR1⟩
          have hmR1' : (region pRH 64 ⋆
              (ivec3Mem pRv (pAz + 32#64) 32#64 msgPtr msgLen pDum 0#64 ⋆ FAz ⋆
                region pR32 32 ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
                region pSigR 32 ⋆ region pSigS 32 ⋆ F0 ⋆ Eq m)) mR1 := by
            unfold ivec3Mem ivecMem RRest at *; fperm hmR1
          have hLift3 : (Eq m ⋆ (region pRH 64 ⋆
              ivec3Mem pRv (pAz + 32#64) 32#64 msgPtr msgLen pDum 0#64 ⋆ FAz ⋆
              region pR32 32 ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
              region pSigR 32 ⋆ region pSigS 32 ⋆ F0)) mR1 := by fperm hmR1'
          have hAz1M : memHasBytes (pAz + 32#64) az1 mR1 :=
            ⟨_, by dsimp only [FAz] at hmR1'; fperm hmR1'⟩
          refine wp_call_has hSha (fun r m3 => r.1 = 1#32 ∧ (bytes pRH rHash ⋆
              ivec3Mem pRv (pAz + 32#64) 32#64 msgPtr msgLen pDum 0#64 ⋆ FAz ⋆
              region pR32 32 ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
              region pSigR 32 ⋆ region pSigS 32 ⋆ F0 ⋆ Eq m) m3)
            (by dsimp only [asymSha5123PartSpec, vals, Arg.val]
                exact ⟨pAz + 32#64, msgPtr, pDum, az1, msgBs, [], _, by omega, hmsgLt, by decide,
                  hmR1', by rw [haz1L, hmsgBv]; exact hRvM,
                  fun _ => hAz1M,
                  fun h => memHasBytes_lift hLift3 (hmsgM h), (fun h => nomatch h),
                  fun _ h => ⟨rfl, by simp only [List.append_nil, ← hrHash] at h; fperm h⟩⟩)
            fun ⟨rr, ⟨⟩⟩ m3 ⟨hrr, hm3⟩ => ?_
          subst hrr; refine wp_jnz_eq0_1 ?_; step_addr
          refine wp_call_bytes6_1in pRH pR32 hRed rfl rfl hrHL (by decide) (by decide)
            trivial (by fperm hm3) fun _ hmR32 => ?_
          rw [← hrBs] at hmR32
          refine wp_jnz_ne1_ok ?_; step_addr
          refine wp_call_bytes6_1in pR32 pSigR hSmB rfl rfl hrL (by decide) (by decide)
            trivial (by fperm hmR32) fun _ hmSR => ?_
          rw [← hsigR] at hmSR
          refine wp_jnz_ne1_ok ?_
          have hRvR := ivec3Mem_to_region (by fperm hmSR)
          exact hJ3i (1#32, ()) _ ⟨rfl, by dsimp only [FR]; fperm hRvR⟩
      · -- Stage 2 body: copy & clamp a32, derive pub32
        intro J2 hJ2; refine wp_jnz_ne0_1 ?_
        have hAzSp := bytes_split_sep (p := pAz) (bs := azBs) (k := 32)
          (by omega) (by omega) (by fperm hm1)
        rw [← haz0, ← haz1] at hAzSp
        step_addr
        refine wp_call_memcpy pA32 pAz hCpy rfl rfl haz0L (by decide)
          (by fperm hAzSp) (memHasBytes_of_sep (by fperm hAzSp)) fun _ hmC1 => ?_
        step_addr
        have hld0 := load_byte_of_memHasBytes (memHasBytes_of_sep hmC1)
          (i := 0) (by omega) (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hld0
        refine ⟨(az0[0]'(by omega)).toBitVec, hld0, ?_⟩
        refine wp_let_eval (wp_let_eval (wp_let_eval ?_))
        dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        have hst0 := store_byte_in_bytes (p := pA32) (bs := az0) 0
          ((BitVec.setWidth 32 (az0[0]'(by omega)).toBitVec &&& 248#32).setWidth 8)
          (by omega) (by omega) hmC1
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst0
        refine ⟨hst0.1, ?_⟩
        have hmC2 := hst0.2; rw [bv_u8_clamp0] at hmC2
        let az0' := az0.set 0 ((az0[0]'(by omega)) &&& 0xf8)
        have haz0'L : az0'.length = 32 := by simp [az0', haz0L]
        have haz0'31 : az0'[31]'(by omega) = az0[31]'(by omega) := by simp [az0']
        change (bytes pA32 az0' ⋆ _) _ at hmC2
        step_addr
        have hld31 := load_byte_of_memHasBytes (memHasBytes_of_sep hmC2)
          (i := 31) (by omega) (by omega)
        refine ⟨(az0'[31]'(by omega)).toBitVec, hld31, ?_⟩
        refine wp_let_eval (wp_let_eval (wp_let_eval (wp_let_eval ?_)))
        dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        have hst31 := store_byte_in_bytes (p := pA32) (bs := az0') 31
          (((BitVec.setWidth 32 (az0'[31]'(by omega)).toBitVec &&& 127#32) ||| 64#32).setWidth 8)
          (by omega) (by omega) hmC2
        have hset31 : az0'.set 31 (UInt8.ofBitVec
            (((BitVec.setWidth 32 (az0'[31]'(by omega)).toBitVec &&& 127#32) |||
              64#32).setWidth 8)) = aBs := by
          rw [bv_u8_clamp31, haz0'31]; dsimp only [az0']
          rw [clampScalarBytes_eq_set az0 haz0L, ← haBs]
        refine ⟨hst31.1, ?_⟩; dsimp only [lift1, lift2, Arg.val]
        have hmC3 := hst31.2; rw [hset31] at hmC3
        refine wp_join_group (fun (ok, ()) m2 => ok = 1#32 ∧ (FAz ⋆ RRest ⋆ F0 ⋆ Eq m) m2)
          (fun _ xs m2 h2 => hJ2 xs m2 h2) fun J2i hJ2i => ?_
        step_addr
        refine wp_call_bytes6_1in pAz pPub hDer rfl rfl haz0L (by decide) (by decide)
          trivial (by fperm hmC3) fun _ hmPub => ?_
        rw [← hpubBs] at hmPub
        refine wp_jnz_ne1_ok ?_; exact hJ2i (1#32, ()) _ ⟨rfl, by dsimp only [FAz]; fperm hmPub⟩
    · -- Stage 1 body: az = sha512(seed32)
      intro J1 hJ1; step_addr
      have hAzvM : memHasIvec3 pAzv seedPtr 32#64 pDum 0#64 pDum 0#64 mS1 :=
        ⟨_, by unfold ivec3Mem ivecMem; fperm hmS1⟩
      have hmS1' : (region pAz 64 ⋆
          (region pA32 32 ⋆ region pPub 32 ⋆ RRest ⋆ F0 ⋆ Eq m)) mS1 := by
        dsimp only [RRest, F0]; unfold ivec3Mem ivecMem; fperm hmS1
      have hLift1 : (Eq m ⋆ (region pAz 64 ⋆ region pA32 32 ⋆ region pPub 32 ⋆ RRest ⋆ F0)) mS1 :=
        by fperm hmS1'
      refine wp_call_has hSha (fun r m1 => r.1 = 1#32 ∧
          (bytes pAz azBs ⋆ region pA32 32 ⋆ region pPub 32 ⋆ RRest ⋆ F0 ⋆ Eq m) m1)
        (by dsimp only [asymSha5123PartSpec, vals, Arg.val]
            exact ⟨seedPtr, pDum, pDum, seedBs, [], [], _, by omega, by decide, by decide,
              hmS1', by rw [hseedL]; exact hAzvM,
              fun _ => memHasBytes_lift hLift1 hseedM, (fun h => nomatch h), (fun h => nomatch h),
              fun _ h => ⟨rfl, by simp only [List.append_nil, ← hazBs] at h; fperm h⟩⟩)
        fun ⟨r1, ⟨⟩⟩ m1 ⟨hr1, hm1⟩ => ?_
      subst hr1; refine wp_jnz_eq0_1 ?_; exact hJ1 (1#32, ()) _ ⟨rfl, hm1⟩
  · have hQ0 : Q (0#32, ()) m := hQNull hNN
    by_cases hs0 : seedPtr = 0#64
    · subst hs0; exact wp_jnz_eq0_zero hQ0
    · refine wp_jnz_eq0_ne hs0 ?_
      by_cases ho0 : outPtr = 0#64
      · subst ho0; exact wp_jnz_eq0_zero hQ0
      · refine wp_jnz_eq0_ne ho0 ?_
        by_cases hmp : msgPtr = 0#64
        · subst hmp
          have hml : msgLen ≠ 0#64 := fun h => hNN ⟨hs0, ho0, Or.inl h⟩
          refine wp_join_group (fun () _ => False) (fun _ _ _ h => False.elim h) fun _ _ =>
            wp_jnz_ugt0_pos hml (wp_jnz_eq0_zero hQ0)
        · exact absurd ⟨hs0, ho0, Or.inr hmp⟩ hNN

/-- Compositional spec for `bssl_ed25519_sign(priv_seed32, msg, msg_len, out_sig64)`. -/
@[expose] public def ed25519SignEnvSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (seedPtr, msgPtr, msgLen, outPtr, ()) m Q _ =>
    ∃ (seedBs msgBs : List UInt8) (R : Mem 64 → Prop),
      ((seedPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)) →
        seedBs.length = 32 ∧ msgBs.length = msgLen.toNat ∧ (region outPtr 64 ⋆ R) m ∧
        memHasBytes seedPtr seedBs m ∧ (msgBs.length > 0 → memHasBytes msgPtr msgBs m)) ∧
      (¬ (seedPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)) → Q (0#32, ()) m) ∧
      ((seedPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ (msgLen = 0#64 ∨ msgPtr ≠ 0#64)) →
        ∀ m', (bytes outPtr (ed25519SignSpec seedBs msgBs) ⋆ R) m' → Q (1#32, ()) m')

/-! ## 4. X.509 Fail-Closed Null-CA Security & Concrete Non-Vacuous Witnesses -/

/-- **CRITICAL X.509 SECURITY (Leaf)**: `bssl_x509_verify_ed25519_der` fails closed (`0#32`)
whenever `trusted_ca_pk32 == 0#64` (NEVER self-signs!) or `out_pub32 == 0#64`, leaving heap `m`
untouched (`Func.wpRoInd`). -/
public theorem bssl_x509_verify_ed25519_der_null_ca_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (certPtr certLen caPtr outPtr : BitVec 64) (m : Mem 64)
    (hNull : caPtr = 0#64 ∨ outPtr = 0#64) (Q : Post [i32]) (X : XPost) (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_ed25519_der_body
      (certPtr, certLen, caPtr, outPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_x509_verify_ed25519_der_body]
  rcases hNull with rfl | rfl
  · dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
    exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩
  · by_cases hca : caPtr = 0#64
    · subst hca
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
      exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩
    · refine wp_jnz_eq0_ne hca ?_
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
      exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩

/-- **CRITICAL X.509 SECURITY (CA + Depth)**: `bssl_x509_verify_ed25519_ca_depth_der` fails closed
(`0#32`) whenever `trusted_ca_pk32 == 0#64` or `out_pub32 == 0#64`, leaving heap `m` untouched
(`Func.wpRoInd`). -/
public theorem bssl_x509_verify_ed25519_ca_depth_der_null_ca_wp (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv) (certPtr certLen caPtr outPtr depthBelow : BitVec 64) (m : Mem 64)
    (hNull : caPtr = 0#64 ∨ outPtr = 0#64) (Q : Post [i32]) (X : XPost) (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_ed25519_ca_depth_der_body
      (certPtr, certLen, caPtr, outPtr, depthBelow, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_x509_verify_ed25519_ca_depth_der_body]
  rcases hNull with rfl | rfl
  · dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
    exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩
  · by_cases hca : caPtr = 0#64
    · subst hca
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
      exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩
    · refine wp_jnz_eq0_ne hca ?_
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
      exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩

/-- **CRITICAL X.509 SECURITY (CA)**: `bssl_x509_verify_ed25519_ca_der` delegates to
`bssl_x509_verify_ed25519_ca_depth_der(..., 0ULL)` and fails closed (`0#32`) on null
`trusted_ca_pk32` or `out_pub32` (`Func.wpRoInd`). -/
public theorem bssl_x509_verify_ed25519_ca_der_null_ca_wp (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv)
    (hDepth : Γ.Has "bssl_x509_verify_ed25519_ca_depth_der"
      (fun (a : Tup Val [i64, i64, i64, i64, i64]) m (Q : Post [i32]) _ =>
        (a.2.2.1 = 0#64 ∨ a.2.2.2.1 = 0#64) ∧ Q (0#32, ()) m))
    (certPtr certLen caPtr outPtr : BitVec 64) (m : Mem 64)
    (hNull : caPtr = 0#64 ∨ outPtr = 0#64) (Q : Post [i32]) (X : XPost) (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_ed25519_ca_der_body
      (certPtr, certLen, caPtr, outPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_x509_verify_ed25519_ca_der_body]
  refine wp_call_has hDepth (fun r m' => r.1 = 0#32 ∧ m' = m) ⟨hNull, rfl, rfl⟩
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hQ

/-- Concrete non-vacuous witness: `bssl_ed25519_scalar_is_canonical` accepts canonical scalar `0`
with `1#32` and rejects non-canonical scalar `S = Ed25519.edL` with `0#32`. -/
public theorem bssl_ed25519_scalar_is_canonical_nonvacuous :
    let Γ : Env := fun f as bs =>
      match f, as, bs with
      | "asym_load_u64_le", [Ty.bits 64], [Ty.bits 64] => asymLoadU64LeSpec
      | _, _, _ => fun _ _ _ _ => False
    let Ψ : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
    let sZero : List UInt8 := List.replicate 32 0
    let sEdL : List UInt8 := natToLEBytes 32 edL
    Func.wpRoInd RoState.empty Γ Ψ bssl_ed25519_scalar_is_canonical_body
      (0x1000#64, ()) (sZero.At 0x1000#64) (fun r _ => r.1 = 1#32) (fun _ _ _ _ => False) ∧
    Func.wpRoInd RoState.empty Γ Ψ bssl_ed25519_scalar_is_canonical_body
      (0x1000#64, ()) (sEdL.At 0x1000#64) (fun r _ => r.1 = 0#32) (fun _ _ _ _ => False) := by
  intro Γ Ψ sZero sEdL
  have hLoad : Γ.Has "asym_load_u64_le" asymLoadU64LeSpec := fun _ _ _ _ h => h
  have hLt0 : leBytesToNat sZero < edL := by decide
  have hGeL : ¬ leBytesToNat sEdL < edL := by decide
  constructor
  · refine bssl_ed25519_scalar_is_canonical_wp RoState.empty Γ Ψ hLoad
      0x1000#64 sZero (sZero.At 0x1000#64) rfl ⟨emp, by rw [sep_emp]; rfl⟩ _ _ fun rc _ hiff =>
      hiff.mpr hLt0
  · refine bssl_ed25519_scalar_is_canonical_wp RoState.empty Γ Ψ hLoad
      0x1000#64 sEdL (sEdL.At 0x1000#64) (natToLEBytes_length 32 edL)
      ⟨emp, by rw [sep_emp]; rfl⟩ _ _ fun rc hor hiff =>
      hor.elim id fun h1 => absurd (hiff.mp h1) hGeL

/-- Concrete non-vacuous witness: null `trusted_ca_pk32 = 0#64` fails closed with `0#32` on leaf
and CA-depth X.509 Ed25519 DER verification. -/
public theorem bssl_x509_null_ca_nonvacuous :
    let Γ : Env := fun _ _ _ _ _ _ _ => False
    let Ψ : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
    Func.wpRoInd RoState.empty Γ Ψ bssl_x509_verify_ed25519_der_body
      (0x2000#64, 128#64, 0#64, 0x3000#64, ()) ∅ (fun r m' => r.1 = 0#32 ∧ m' = ∅)
      (fun _ _ _ _ => False) ∧
    Func.wpRoInd RoState.empty Γ Ψ bssl_x509_verify_ed25519_ca_depth_der_body
      (0x2000#64, 128#64, 0#64, 0x3000#64, 0#64, ()) ∅ (fun r m' => r.1 = 0#32 ∧ m' = ∅)
      (fun _ _ _ _ => False) :=
  ⟨bssl_x509_verify_ed25519_der_null_ca_wp RoState.empty _ _
      0x2000#64 128#64 0#64 0x3000#64 ∅ (Or.inl rfl) _ _ ⟨rfl, rfl⟩,
   bssl_x509_verify_ed25519_ca_depth_der_null_ca_wp RoState.empty _ _
      0x2000#64 128#64 0#64 0x3000#64 0#64 ∅ (Or.inl rfl) _ _ ⟨rfl, rfl⟩⟩

#assert_std3 bssl_asym_fns_doit
#assert_std3 bssl_ed25519_scalar_is_canonical_doit
#assert_std3 bssl_ed25519_sign_doit
#assert_std3 asym_load_u64_le_wp
#assert_std3 asym_load_u64_le_ct
#assert_std3 bssl_ed25519_scalar_is_canonical_wp
#assert_std3 asym_sha512_3part_wp
#assert_std3 asym_sha512_3part_error_zeroize_wp
#assert_std3 ed25519SignSpec_length
#assert_std3 ed25519VerifyCheck_rejects_noncanonical
#assert_std3 ed25519VerifyCheck_rejects_bad_len
#assert_std3 bssl_ed25519_verify_wp
#assert_std3 bssl_ed25519_sign_wp
#assert_std3 bssl_x509_verify_ed25519_der_null_ca_wp
#assert_std3 bssl_x509_verify_ed25519_ca_depth_der_null_ca_wp
#assert_std3 bssl_x509_verify_ed25519_ca_der_null_ca_wp
#assert_std3 bssl_ed25519_scalar_is_canonical_nonvacuous
#assert_std3 bssl_x509_null_ca_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric

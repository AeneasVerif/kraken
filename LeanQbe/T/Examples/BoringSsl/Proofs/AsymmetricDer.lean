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
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL ASN.1 DER TLV & X.509 Helper Proofs (`Proofs.AsymmetricDer`)

FrameCalc V2.9 weakest-precondition (`Func.wpRoInd`) verification for the ASN.1 DER parser and
X.509 helper functions in `LeanQbe.T.Examples.BoringSsl.Asymmetric`, refining
`LeanQbe.T.Examples.BoringSsl.Spec` (`<= std3`, `0` ISA imports):
1. Shared FrameCalc memory, BitVec, and stack-allocation helpers for `AsymmetricDer` and
   `AsymmetricX509`.
2. Strict canonical ASN.1 DER TLV parser (`bssl_der_get_tlv`) refining `Spec.derGetTlv`.
3. AlgorithmIdentifier & X.509 DER helpers (`asym_is_ed25519_alg_seq`, `asym_oid_eq3`,
   `asym_is_valid_der_integer`, `asym_is_valid_bitstring`, `asym_time14_le`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricDer

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.Asymmetric
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric
open scoped LeanQbe.T.FC

/-! ## 0. Shared FrameCalc V2.9 Memory, BitVec, & Stack Helpers -/

public section

public theorem sep_exists_split {A B : Mem 64 → Prop} {m_out : Mem 64} (h : (A ⋆ B) m_out) :
    ∃ m', (Eq m' ⋆ B) m_out ∧ A m' := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h
  exact ⟨ml, sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr⟩, hml⟩

public theorem sep_subst_eq_l {A B : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h1 : (Eq m0 ⋆ A) m1) (h2 : B m0) : (B ⋆ A) m1 := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨ml, mr, hu, hd, hml ▸ h2, hmr⟩

public theorem bytes_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (bytes p bs ⋆ R) m) :
    (region p n ⋆ R) m := sep_mono (fun _ h => hl ▸ bytes_to_region h) hm

public theorem memHasBytes_lift {p : BitVec 64} {bs : List UInt8} {A : Mem 64 → Prop}
    {m0 m1 : Mem 64} (hm : (Eq m0 ⋆ A) m1) (hb : memHasBytes p bs m0) :
    memHasBytes p bs m1 := by
  obtain ⟨Rb, hRb⟩ := hb; exact ⟨Rb ⋆ A, by have h := sep_subst_eq_l hm hRb; fperm h⟩

public theorem memHasBytes_slice {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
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

public theorem load_byte_of_memHasBytes {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hb : memHasBytes p bs m) {i : Nat} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  have hs := memHasBytes_slice hb (off := i) (len := 1) (by omega) hfit
  rw [show (bs.drop i).take 1 = [bs[i]'hi] by rw [List.drop_eq_getElem_cons hi]; rfl] at hs
  obtain ⟨R, hm⟩ := hs
  have hld := Mem.loadInt_sep [bs[i]'hi] (p + BitVec.ofNat 64 i) 1 R m hm rfl (by decide)
  simp only [loadVal, Ty.bytes, Ty.size, i8, hld, Option.bind_some, ofBits]; congr 1
  rw [show Int.ofBytes [bs[i]'hi] = ((bs[i]'hi).toNat : Int) by simp [Int.ofBytes]]
  apply BitVec.eq_of_toNat_eq; simp [UInt8.toNat_toBitVec]

public theorem load_cell64_of_sep {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : loadVal m i64 p = some v := by
  rw [cell64_eq_cell] at hm; exact loadVal_cell (t := i64) (by decide) hm

public theorem region_to_cbsMem {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) : ∃ d l : BitVec 64, (cbsMem p d l ⋆ R) m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := p) (by decide)] at hm
  obtain ⟨d, hd⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hm : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ R)) m))
  have hd' : (cell64 p d ⋆ (region (p + 8#64) 8 ⋆ R)) m := by simpa only [← cell64_eq_cell] using hd
  obtain ⟨l, hl⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hd' : (region (p + 8#64) 8 ⋆ (cell64 p d ⋆ R)) m))
  have hl' : (cell64 (p + 8#64) l ⋆ (cell64 p d ⋆ R)) m := by simpa only [← cell64_eq_cell] using hl
  exact ⟨d, l, by unfold cbsMem; fperm hl'⟩

public theorem cbsMem_to_region {p d l : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cbsMem p d l ⋆ R) m) : (region p 16 ⋆ R) m := by
  unfold cbsMem at hm; rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := p) (by decide)]
  have h1 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm hm : (cell64 p d ⋆ (cell64 (p + 8#64) l ⋆ R)) m)
  have h2 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm h1 : (cell64 (p + 8#64) l ⋆ (region p 8 ⋆ R)) m)
  fperm h2

public theorem region_ne_null_of_mem0 {m m_cur : Mem 64} {p : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} (h0 : (0#64 : BitVec 64) ∈ m) (hm : (region p n ⋆ Eq m ⋆ R) m_cur)
    (hpos : 0 < n) : p ≠ 0#64 := by
  intro hp; subst hp
  have hm' : (region 0#64 n ⋆ (Eq m ⋆ R)) m_cur := by fperm hm
  obtain ⟨m1, m23, _, hd1, ⟨bs, hl, rfl⟩, h23⟩ := sep_iff.mp hm'
  obtain ⟨m2, m3, hu23, _, rfl, _⟩ := sep_iff.mp h23
  have hmem1 : (0#64 : BitVec 64) ∈ bs.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩
  have hmem2 : (0#64 : BitVec 64) ∈ m23 := by
    rw [← hu23, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h0
  have hinter : (0#64 : BitVec 64) ∈ (bs.At 0#64).inter m23 := by
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hmem1, hmem2⟩
  rw [hd1] at hinter; exact absurd hinter (by simp)

public theorem wp_sa_region {Γ : Env} {rs ts : List Ty} {size align : Nat}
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

private theorem bv8_zext32_eq_iff (a b : UInt8) :
    BitVec.setWidth 32 a.toBitVec = BitVec.setWidth 32 b.toBitVec ↔ a = b := by
  constructor
  · intro h
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rwa [bv_zext_toNat (by decide), bv_zext_toNat (by decide)] at h1
  · rintro rfl; rfl

private theorem bv8_zext64_toNat (b : UInt8) :
    (BitVec.setWidth 64 b.toBitVec).toNat = b.toNat := by
  rw [bv_zext_toNat (by decide), UInt8.toNat_toBitVec]

private theorem bv_u16be_or_shl64 (hi lo : UInt8) :
    ((BitVec.setWidth 64 hi.toBitVec <<< 8) ||| BitVec.setWidth 64 lo.toBitVec) =
      BitVec.ofNat 64 (hi.toNat * 256 + lo.toNat) := by
  have hhi : hi.toNat < 256 := hi.toBitVec.isLt
  have hlo : lo.toNat < 256 := lo.toBitVec.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv8_zext64_toNat, bv8_zext64_toNat,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : hi.toNat * 2 ^ 8 < 2 ^ 64),
    show hi.toNat * 2 ^ 8 = hi.toNat <<< 8 from (Nat.shiftLeft_eq hi.toNat 8).symm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.toNat < 2 ^ 8),
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv_se3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := by decide

public theorem wp_jnz_eq0_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {t e : Expr Val Cont rs} (hne : v ≠ 0#64) (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var v, Arg.imm 0#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun hf => absurd (beq_iff_eq.mp hf) hne, fun _ => he⟩

public theorem wp_jnz_eq0_zero {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var 0#64, Arg.imm 0#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun _ => ht, fun hf => absurd hf (by decide)⟩

public theorem wp_jnz_ne0_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var 1#32, Arg.imm 0#32, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun _ => ht, fun hf => absurd hf (by decide)⟩

public theorem wp_jnz_ne0_0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var 0#32, Arg.imm 0#32, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun ht => absurd ht (by decide), fun _ => he⟩

public theorem wp_call_has {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    (hHas : Γ.Has f S) (P : Post bs) (hPre : S (vals args) m P X)
    (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f args k) m :=
  ⟨P, X, hHas _ _ _ _ hPre, hk, fun _ _ _ _ hx => hx⟩

public theorem wp_sa_cbs_init {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {H : Mem 64 → Prop} {m : Mem 64} {dArg lArg : Arg Val i64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64), (cbsMem p dArg.val lArg.val ⋆ H) m1 →
      (∀ {m0 : Mem 64} {R0 : Mem 64 → Prop}, (0#64 : BitVec 64) ∈ m0 →
        (cbsMem p dArg.val lArg.val ⋆ Eq m0 ⋆ R0) m1 → p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 16) m_out →
          (∀ m', H' m' → wp Γ Q X (k res) m') → done res m_out) →
        wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 16) m_out) (body p done) m1) :
    wp Γ Q X (.stackalloc 16 8 (fun p done =>
      .store (t := i64) dArg (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
          fun q => .store (t := i64) lArg (Arg.var q.fst) (body p done))) k) m := by
  refine wp_sa_region hm ⟨by decide, ⟨2, rfl⟩, by decide⟩ fun p m1 hm1 done hdone => ?_
  obtain ⟨a0, a1, hm1c⟩ := region_to_cbsMem hm1
  unfold cbsMem at hm1c
  obtain ⟨hs1, hm2⟩ := store_cell64 dArg.val
    (by fperm hm1c : (cell64 p a0 ⋆ (cell64 (p + 8#64) a1 ⋆ H)) m1)
  refine ⟨hs1, ?_⟩
  obtain ⟨hs2, hm3⟩ := store_cell64 lArg.val
    (by fperm hm2 : (cell64 (p + 8#64) a1 ⋆ (cell64 p dArg.val ⋆ H)) _)
  refine ⟨hs2, ?_⟩
  have hm3c : (cbsMem p dArg.val lArg.val ⋆ H)
      (storeMem (storeMem m1 i64 p dArg.val) i64 (p + 8#64) lArg.val) := by
    unfold cbsMem; fperm hm3
  refine hbody p _ hm3c (fun {m0} {R0} h0 hsep => ?_) done hdone
  have hr := cbsMem_to_region (by fperm hsep : (cbsMem p dArg.val lArg.val ⋆ (Eq m0 ⋆ R0)) _)
  exact region_ne_null_of_mem0 h0 (by fperm hr) (by decide)

/-! ## 1. Strict Canonical ASN.1 DER TLV Parser (`bssl_der_get_tlv`) -/


/-- Pure structural slice invariant for `Spec.derGetTlv`: whenever
`derGetTlv bs tag = some (val, rem)`, there is a unique canonical header length `hdr ∈ {2, 3, 4}`
with `hdr + val.length + rem.length = bs.length`, `val = (bs.drop hdr).take val.length`, and
`rem = bs.drop (hdr + val.length)`. -/
public theorem derGetTlv_some_slice {bs val rem : List UInt8} {tag : UInt8}
    (h : Spec.derGetTlv bs tag = some (val, rem)) :
    let hdr := bs.length - (val.length + rem.length)
    (hdr = 2 ∨ hdr = 3 ∨ hdr = 4) ∧
    hdr + val.length + rem.length = bs.length ∧
    val = (bs.drop hdr).take val.length ∧
    rem = bs.drop (hdr + val.length) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp [Spec.derGetTlv] at h
  · simp [Spec.derGetTlv] at h
  · unfold Spec.derGetTlv at h
    by_cases ht : (b0 != tag) = true
    · simp [ht] at h
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h80 : b1.toNat < 0x80
      · simp only [h80, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i hge; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hl1 : (rest.take b1.toNat).length = b1.toNat := List.length_take_of_le (by omega)
          have hl2 : (rest.drop b1.toNat).length = rest.length - b1.toNat := List.length_drop
          have hhdr : (b0 :: b1 :: rest).length -
              ((rest.take b1.toNat).length + (rest.drop b1.toNat).length) = 2 := by
            simp only [List.length_cons, hl1, hl2]; omega
          refine ⟨Or.inl hhdr, by simp only [List.length_cons, hl1, hl2]; omega, ?_, ?_⟩
          · rw [hhdr, hl1]; rfl
          · rw [hhdr, hl1, Nat.add_comm]; simp
      · simp only [h80, ↓reduceIte] at h
        by_cases h81 : (b1 == 0x81) = true
        · simp only [h81, ↓reduceIte] at h
          rcases rest with _ | ⟨l1, body⟩
          · simp at h
          · dsimp only at h
            by_cases hbad : (decide (l1.toNat < 0x80) || decide (body.length < l1.toNat)) = true
            · simp [hbad] at h
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at h
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
              rcases h with ⟨rfl, rfl⟩
              have hl1 : (body.take l1.toNat).length = l1.toNat := List.length_take_of_le (by omega)
              have hl2 : (body.drop l1.toNat).length = body.length - l1.toNat := List.length_drop
              have hhdr : (b0 :: b1 :: l1 :: body).length -
                  ((body.take l1.toNat).length + (body.drop l1.toNat).length) = 3 := by
                simp only [List.length_cons, hl1, hl2]; omega
              refine ⟨Or.inr (Or.inl hhdr), by simp only [List.length_cons, hl1, hl2]; omega,
                ?_, ?_⟩
              · rw [hhdr, hl1]; rfl
              · rw [hhdr, hl1, Nat.add_comm]; simp
        · simp only [h81, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h82 : (b1 == 0x82) = true
          · simp only [h82, ↓reduceIte] at h
            rcases rest with _ | ⟨hi, _ | ⟨lo, body⟩⟩
            · simp at h
            · simp at h
            · dsimp only at h
              let n := hi.toNat * 256 + lo.toNat
              by_cases hbad : (decide (n < 256) || decide (body.length < n)) = true
              · simp [n, hbad] at h
              · simp only [n, hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at h
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
                rcases h with ⟨rfl, rfl⟩
                have hl1 : (body.take (hi.toNat * 256 + lo.toNat)).length =
                    hi.toNat * 256 + lo.toNat := List.length_take_of_le (by omega)
                have hl2 : (body.drop (hi.toNat * 256 + lo.toNat)).length =
                    body.length - (hi.toNat * 256 + lo.toNat) := List.length_drop
                have hhdr : (b0 :: b1 :: hi :: lo :: body).length -
                    ((body.take (hi.toNat * 256 + lo.toNat)).length +
                     (body.drop (hi.toNat * 256 + lo.toNat)).length) = 4 := by
                  simp only [List.length_cons, hl1, hl2]; omega
                refine ⟨Or.inr (Or.inr hhdr),
                  by simp only [List.length_cons, hl1, hl2]; omega, ?_, ?_⟩
                · rw [hhdr, hl1]; rfl
                · rw [hhdr, hl1]
                  exact List.drop_drop (l := b0 :: b1 :: hi :: lo :: body)
                    (i := hi.toNat * 256 + lo.toNat) (j := 4)
          · simp [h82] at h

/-- Strict canonical ASN.1 DER TLV parser (`bssl_der_get_tlv`) refines `Spec.derGetTlv`:
rejects null pointers, tag mismatch, indefinite length (`0x80`), non-minimal `0x81 < 0x80`,
non-minimal `0x82 < 256`, length-of-length `>= 0x83`, and truncated inputs with `0#32` leaving
heap `m` untouched; on valid canonical DER TLV writes `out = (data + hdr, val.length)` and
advances `cbs = (data + hdr + val.length, rem.length)`, returning `1#32` (`Func.wpRoInd`). -/
public theorem bssl_der_get_tlv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (cbsPtr : BitVec 64) (expTag : UInt8) (outPtr : BitVec 64)
    (data cbsLen outD0 outL0 : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hMem : (cbsPtr ≠ 0#64 ∧ outPtr ≠ 0#64) →
      (cbsMem cbsPtr data cbsLen ⋆ cbsMem outPtr outD0 outL0 ⋆ R) m ∧
      (data ≠ 0#64 → bs.length = cbsLen.toNat ∧ memHasBytes data bs m))
    (Q : Post [i32]) (X : XPost)
    (hQFail : (cbsPtr = 0#64 ∨ outPtr = 0#64 ∨ data = 0#64 ∨
      Spec.derGetTlv bs expTag = none) → Q (0#32, ()) m)
    (hQOk : cbsPtr ≠ 0#64 → outPtr ≠ 0#64 → data ≠ 0#64 →
      ∀ val rem, Spec.derGetTlv bs expTag = some (val, rem) →
        let hdr := bs.length - (val.length + rem.length)
        ∀ m', (cbsMem cbsPtr (data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length)
                (BitVec.ofNat 64 rem.length) ⋆
               cbsMem outPtr (data + BitVec.ofNat 64 hdr) (BitVec.ofNat 64 val.length) ⋆ R) m' →
          Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_der_get_tlv_body (cbsPtr, expTag.toBitVec, outPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_der_get_tlv_body]
  by_cases hc0 : cbsPtr = 0#64
  · subst hc0; exact wp_jnz_eq0_zero (hQFail (Or.inl rfl))
  refine wp_jnz_eq0_ne hc0 ?_
  by_cases ho0 : outPtr = 0#64
  · subst ho0; exact wp_jnz_eq0_zero (hQFail (Or.inr (Or.inl rfl)))
  refine wp_jnz_eq0_ne ho0 ?_
  obtain ⟨hmCbs, hData⟩ := hMem ⟨hc0, ho0⟩
  have hLdData : loadVal m i64 cbsPtr = some data :=
    load_cell64_of_sep (by unfold cbsMem at hmCbs; fperm hmCbs)
  have hLdLen : loadVal m i64 (cbsPtr + 8#64) = some cbsLen :=
    load_cell64_of_sep (by unfold cbsMem at hmCbs; fperm hmCbs)
  refine ⟨data, hLdData, ?_⟩
  by_cases hd0 : data = 0#64
  · subst hd0; exact wp_jnz_eq0_zero (hQFail (Or.inr (Or.inr (Or.inl rfl))))
  refine wp_jnz_eq0_ne hd0 ?_
  obtain ⟨hbsLen, hbsMem⟩ := hData hd0
  have hbsFit : bs.length ≤ 2 ^ 64 := hbsLen ▸ Nat.le_of_lt cbsLen.isLt
  have hLdByte : ∀ (i : Nat) (hi : i < bs.length),
      loadVal m i8 (data + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec :=
    fun i hi => load_byte_of_memHasBytes hbsMem hi hbsFit
  refine ⟨cbsLen, hLdLen, ?_⟩
  by_cases hlt2 : bs.length < 2
  · have hNone : Spec.derGetTlv bs expTag = none := by
      rcases bs with _ | ⟨_, _ | ⟨_, _⟩⟩
      · rfl
      · rfl
      · simp at hlt2; omega
    have hBvLt : cbsLen.ult 2#64 = true := by
      simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_true_eq]; omega
    exact ⟨fun _ => hQFail (Or.inr (Or.inr (Or.inr hNone))),
      fun hf => absurd (hBvLt.symm.trans hf) (by decide)⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp at hlt2
  · simp at hlt2
  have hBvGe2 : cbsLen.ult 2#64 = false := by
    simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_false_iff_not]
    simp only [List.length_cons] at hbsLen; omega
  refine ⟨fun ht => absurd (hBvGe2.symm.trans ht) (by decide), fun _ => ?_⟩
  refine ⟨data, hLdData, ?_⟩
  have hb0 := hLdByte 0 (by simp)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb0
  refine ⟨b0.toBitVec, by
    dsimp only [Arg.val, lift2, i64]
    rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero, BitVec.add_zero]; exact hb0,
    ?_⟩
  by_cases htag : b0 ≠ expTag
  · have hNone : Spec.derGetTlv (b0 :: b1 :: rest) expTag = none := by
      simp [Spec.derGetTlv, htag]
    have hNe : (BitVec.setWidth 32 b0.toBitVec != BitVec.setWidth 32 expTag.toBitVec) = true := by
      rw [bne_iff_ne]; intro heq; exact htag ((bv8_zext32_eq_iff b0 expTag).mp heq)
    exact ⟨fun _ => hQFail (Or.inr (Or.inr (Or.inr hNone))),
      fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
  have htagEq : b0 = expTag := Classical.not_not.mp htag
  subst htagEq
  have hEqT : (BitVec.setWidth 32 b0.toBitVec != BitVec.setWidth 32 b0.toBitVec) = false := by
    simp
  refine ⟨fun ht => absurd (hEqT.symm.trans ht) (by decide), fun _ => ?_⟩
  refine ⟨data, hLdData, ?_⟩
  have hb1 := hLdByte 1 (by simp)
  refine ⟨b1.toBitVec, by
    dsimp only [Arg.val, lift2, i64]
    rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]; exact hb1, ?_⟩
  -- Join block `J(hdr, len)`: check truncation, write `out` and advance `cbs`, return `1#32`
  let PJoin : Tup Val [i64, i64] → Mem 64 → Prop := fun (hdr, vlen, ()) mj =>
    mj = m ∧ hdr.toNat ≤ (b0 :: b1 :: rest).length ∧
    ((cbsLen.toNat - hdr.toNat < vlen.toNat ∧ Spec.derGetTlv (b0 :: b1 :: rest) b0 = none) ∨
     (vlen.toNat ≤ cbsLen.toNat - hdr.toNat ∧
      Spec.derGetTlv (b0 :: b1 :: rest) b0 =
        some (((b0 :: b1 :: rest).drop hdr.toNat).take vlen.toNat,
              (b0 :: b1 :: rest).drop (hdr.toNat + vlen.toNat))))
  refine wp_join_group PJoin ?_ ?_
  · rintro _ ⟨hdr, vlen, ⟨⟩⟩ mj ⟨hmj, hHdrLe, hCases⟩; subst mj
    dsimp only [Blocks.get, wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
      CmpOp.evalBits, i64]
    refine ⟨cbsLen, hLdLen, ?_⟩
    have hSubNat : (cbsLen - hdr).toNat = cbsLen.toNat - hdr.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    rcases hCases with ⟨hTrunc, hNone⟩ | ⟨hFitV, hSome⟩
    · have hUlt : (cbsLen - hdr).ult vlen = true := by
        simp only [BitVec.ult, hSubNat, decide_eq_true_eq]; exact hTrunc
      exact ⟨fun _ => hQFail (Or.inr (Or.inr (Or.inr hNone))),
        fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
    · have hUlt : (cbsLen - hdr).ult vlen = false := by
        simp only [BitVec.ult, hSubNat, decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hUlt.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨data, hLdData, ?_⟩
      unfold cbsMem at hmCbs
      obtain ⟨hs1, hm1⟩ := store_cell64 (data + hdr) (by fperm hmCbs :
        (cell64 outPtr outD0 ⋆ (cell64 (outPtr + 8#64) outL0 ⋆
          cell64 cbsPtr data ⋆ cell64 (cbsPtr + 8#64) cbsLen ⋆ R)) m)
      refine ⟨hs1, ?_⟩
      obtain ⟨hs2, hm2⟩ := store_cell64 vlen (by fperm hm1 :
        (cell64 (outPtr + 8#64) outL0 ⋆ (cell64 outPtr (data + hdr) ⋆
          cell64 cbsPtr data ⋆ cell64 (cbsPtr + 8#64) cbsLen ⋆ R)) _)
      refine ⟨hs2, ?_⟩
      have hLdData2 : loadVal _ i64 cbsPtr = some data :=
        load_cell64_of_sep (by fperm hm2)
      refine ⟨data, hLdData2, ?_⟩
      obtain ⟨hs3, hm3⟩ := store_cell64 (data + hdr + vlen) (by fperm hm2 :
        (cell64 cbsPtr data ⋆ (cell64 (cbsPtr + 8#64) cbsLen ⋆
          cell64 outPtr (data + hdr) ⋆ cell64 (outPtr + 8#64) vlen ⋆ R)) _)
      refine ⟨hs3, ?_⟩
      have hLdLen3 : loadVal _ i64 (cbsPtr + 8#64) = some cbsLen :=
        load_cell64_of_sep (by fperm hm3)
      refine ⟨cbsLen, hLdLen3, ?_⟩
      obtain ⟨hs4, hm4⟩ := store_cell64 (cbsLen - (hdr + vlen)) (by fperm hm3 :
        (cell64 (cbsPtr + 8#64) cbsLen ⋆ (cell64 cbsPtr (data + hdr + vlen) ⋆
          cell64 outPtr (data + hdr) ⋆ cell64 (outPtr + 8#64) vlen ⋆ R)) _)
      refine ⟨hs4, ?_⟩
      let val := ((b0 :: b1 :: rest).drop hdr.toNat).take vlen.toNat
      let rem := (b0 :: b1 :: rest).drop (hdr.toNat + vlen.toNat)
      have hValL : val.length = vlen.toNat := by
        dsimp only [val]; rw [List.length_take, List.length_drop]; omega
      have hRemL : rem.length = cbsLen.toNat - (hdr.toNat + vlen.toNat) := by
        dsimp only [rem]; rw [List.length_drop]; omega
      have hHdrEq : BitVec.ofNat 64 ((b0 :: b1 :: rest).length - (val.length + rem.length)) =
          hdr := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hVlenEq : BitVec.ofNat 64 val.length = vlen := by rw [hValL]; simp
      have hRemEq : BitVec.ofNat 64 rem.length = cbsLen - (hdr + vlen) := by
        apply BitVec.eq_of_toNat_eq
        have hSumLt : hdr.toNat + vlen.toNat ≤ cbsLen.toNat := by omega
        have hAddNat : (hdr + vlen).toNat = hdr.toNat + vlen.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := cbsLen.isLt; omega)]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cbsLen.isLt; omega),
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hAddNat]; omega), hAddNat, hRemL]
      refine hQOk hc0 ho0 hd0 val rem hSome _ ?_
      dsimp only [Arg.val, lift2, i64]
      unfold cbsMem; rw [hHdrEq, hVlenEq, hRemEq]; fperm hm4
  · -- Branch on `len0 = b1`: short `< 0x80`, `0x81`, `0x82`, or invalid
    intro J hJ
    by_cases hShort : b1.toNat < 0x80
    · have hUlt : (BitVec.setWidth 32 b1.toBitVec).ult 128#32 = true := by
        simp only [BitVec.ult, bv_zext_toNat (m := 8) (n := 32) (by decide),
          show (128#32 : BitVec 32).toNat = 128 from rfl, decide_eq_true_eq]; exact hShort
      refine ⟨fun _ => hJ (2#64, BitVec.setWidth 64 b1.toBitVec, ()) m ⟨rfl, by simp, ?_⟩,
        fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
      rw [bv8_zext64_toNat]
      have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
      rw [h2, show 2 + b1.toNat = b1.toNat + 2 from Nat.add_comm 2 _]
      by_cases hTr : rest.length < b1.toNat
      · left; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
          by simp [Spec.derGetTlv, hShort, hTr]⟩
      · right; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
          by simp [Spec.derGetTlv, hShort, hTr]⟩
    · have hUlt : (BitVec.setWidth 32 b1.toBitVec).ult 128#32 = false := by
        simp only [BitVec.ult, bv_zext_toNat (m := 8) (n := 32) (by decide),
          show (128#32 : BitVec 32).toNat = 128 from rfl, decide_eq_false_iff_not]; exact hShort
      refine ⟨fun ht => absurd (hUlt.symm.trans ht) (by decide), fun _ => ?_⟩
      -- Inner join group for `0x81` / `0x82` -> jumps directly to `J`
      refine wp_join_group PJoin (fun _ xs mj hP => hJ xs mj hP) fun J1 hJ1 => ?_
      dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      by_cases h81 : b1 = 0x81
      · subst h81
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        refine ⟨cbsLen, hLdLen, ?_⟩
        rcases rest with _ | ⟨l1, body⟩
        · have hLt3 : cbsLen.ult 3#64 = true := by
            simp only [List.length_cons, List.length_nil] at hbsLen
            simp only [BitVec.ult, show (3#64 : BitVec 64).toNat = 3 from rfl, decide_eq_true_eq]
            omega
          exact ⟨fun _ => hQFail (Or.inr (Or.inr (Or.inr (by simp [Spec.derGetTlv])))),
            fun hf => absurd (hLt3.symm.trans hf) (by decide)⟩
        · have hGe3 : cbsLen.ult 3#64 = false := by
            simp only [List.length_cons] at hbsLen
            simp only [BitVec.ult, show (3#64 : BitVec 64).toNat = 3 from rfl,
              decide_eq_false_iff_not]; omega
          refine ⟨fun ht => absurd (hGe3.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨data, hLdData, ?_⟩
          rw [bv64_signExtend_two]
          refine ⟨l1.toBitVec, hLdByte 2 (by simp), ?_⟩
          by_cases hNonMin : l1.toNat < 0x80
          · have hLt80 : (BitVec.setWidth 32 l1.toBitVec).ult 128#32 = true := by
              simp only [BitVec.ult, bv_zext_toNat (m := 8) (n := 32) (by decide),
                show (128#32 : BitVec 32).toNat = 128 from rfl, decide_eq_true_eq]; exact hNonMin
            exact ⟨fun _ => hQFail (Or.inr (Or.inr (Or.inr (by simp [Spec.derGetTlv, hNonMin])))),
              fun hf => absurd (hLt80.symm.trans hf) (by decide)⟩
          · have hGe80 : (BitVec.setWidth 32 l1.toBitVec).ult 128#32 = false := by
              simp only [BitVec.ult, bv_zext_toNat (m := 8) (n := 32) (by decide),
                show (128#32 : BitVec 32).toNat = 128 from rfl, decide_eq_false_iff_not]
              exact hNonMin
            refine ⟨fun ht => absurd (hGe80.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨data, hLdData, ?_⟩
            refine ⟨l1.toBitVec, hLdByte 2 (by simp), ?_⟩
            refine hJ1 (3#64, BitVec.setWidth 64 l1.toBitVec, ()) m ⟨rfl, by simp, ?_⟩
            rw [bv8_zext64_toNat]
            have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
            rw [h3, show 3 + l1.toNat = l1.toNat + 3 from Nat.add_comm 3 _]
            by_cases hTr : body.length < l1.toNat
            · left; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                by simp [Spec.derGetTlv, hNonMin, hTr]⟩
            · right; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                by simp [Spec.derGetTlv, hNonMin, hTr]⟩
      · have hNe81 : (BitVec.setWidth 32 b1.toBitVec == 129#32) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          exact h81 ((bv8_zext32_eq_iff b1 0x81).mp heq)
        refine ⟨fun ht => absurd (hNe81.symm.trans ht) (by decide), fun _ => ?_⟩
        by_cases h82 : b1 = 0x82
        · subst h82
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          refine ⟨cbsLen, hLdLen, ?_⟩
          rcases rest with _ | ⟨hi, _ | ⟨lo, body⟩⟩
          · have hLt4 : cbsLen.ult 4#64 = true := by
              simp only [List.length_cons, List.length_nil] at hbsLen
              simp only [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]
              omega
            exact ⟨fun _ => hQFail (Or.inr (Or.inr (Or.inr (by simp [Spec.derGetTlv])))),
              fun hf => absurd (hLt4.symm.trans hf) (by decide)⟩
          · have hLt4 : cbsLen.ult 4#64 = true := by
              simp only [List.length_cons, List.length_nil] at hbsLen
              simp only [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]
              omega
            exact ⟨fun _ => hQFail (Or.inr (Or.inr (Or.inr (by simp [Spec.derGetTlv])))),
              fun hf => absurd (hLt4.symm.trans hf) (by decide)⟩
          · have hGe4 : cbsLen.ult 4#64 = false := by
              simp only [List.length_cons] at hbsLen
              simp only [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl,
                decide_eq_false_iff_not]; omega
            refine ⟨fun ht => absurd (hGe4.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨data, hLdData, ?_⟩
            rw [bv64_signExtend_two]
            refine ⟨hi.toBitVec, hLdByte 2 (by simp), ?_⟩
            refine ⟨data, hLdData, ?_⟩
            rw [bv_se3]
            refine ⟨lo.toBitVec, hLdByte 3 (by simp), ?_⟩
            have hShift8 : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by decide
            rw [show (BitVec.setWidth 64 hi.toBitVec <<<
                  ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64) |||
                BitVec.setWidth 64 lo.toBitVec) =
                BitVec.ofNat 64 (hi.toNat * 256 + lo.toNat) by
              rw [hShift8]; exact bv_u16be_or_shl64 hi lo]
            let n := hi.toNat * 256 + lo.toNat
            have hnLt : n < 2 ^ 64 := by
              have := hi.toNat_lt; have := lo.toNat_lt; dsimp only [n]; omega
            by_cases hNonMin : n < 256
            · have hLt256 : (BitVec.ofNat 64 n).ult 256#64 = true := by
                simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
                  show (256#64 : BitVec 64).toNat = 256 from rfl, decide_eq_true_eq]; exact hNonMin
              exact ⟨fun _ =>
                  hQFail (Or.inr (Or.inr (Or.inr (by simp [Spec.derGetTlv, n, hNonMin])))),
                fun hf => absurd (hLt256.symm.trans hf) (by decide)⟩
            · have hGe256 : (BitVec.ofNat 64 n).ult 256#64 = false := by
                simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
                  show (256#64 : BitVec 64).toNat = 256 from rfl, decide_eq_false_iff_not]
                exact hNonMin
              refine ⟨fun ht => absurd (hGe256.symm.trans ht) (by decide), fun _ => ?_⟩
              refine hJ1 (4#64, BitVec.ofNat 64 n, ()) m ⟨rfl, by simp, ?_⟩
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
                show (4 : Nat) % 2 ^ 64 = 4 from rfl]
              rw [Nat.add_comm 4 n]
              by_cases hTr : body.length < n
              · left; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                  by simp [Spec.derGetTlv, n, hNonMin, hTr]⟩
              · right; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                  by simp [Spec.derGetTlv, n, hNonMin, hTr]⟩
        · have hNe82 : (BitVec.setWidth 32 b1.toBitVec == 130#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            exact h82 ((bv8_zext32_eq_iff b1 0x82).mp heq)
          have hNone : Spec.derGetTlv (b0 :: b1 :: rest) b0 = none := by
            simp [Spec.derGetTlv, hShort, h81, h82]
          exact ⟨fun ht => absurd (hNe82.symm.trans ht) (by decide),
            fun _ => hQFail (Or.inr (Or.inr (Or.inr hNone)))⟩

/-- Compositional spec for `bssl_der_get_tlv(cbs, expected_tag, out)`. -/
@[expose] public def bsslDerGetTlvSpec : Spec [i64, i8, i64] [i32] :=
  fun (cbsPtr, expTag, outPtr, ()) m Q _ =>
    ∃ (data cbsLen outD0 outL0 : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop),
      ((cbsPtr ≠ 0#64 ∧ outPtr ≠ 0#64) →
        (cbsMem cbsPtr data cbsLen ⋆ cbsMem outPtr outD0 outL0 ⋆ R) m ∧
        (data ≠ 0#64 → bs.length = cbsLen.toNat ∧ memHasBytes data bs m)) ∧
      ((cbsPtr = 0#64 ∨ outPtr = 0#64 ∨ data = 0#64 ∨
        Spec.derGetTlv bs (UInt8.ofBitVec expTag) = none) → Q (0#32, ()) m) ∧
      (cbsPtr ≠ 0#64 → outPtr ≠ 0#64 → data ≠ 0#64 →
        ∀ val rem, Spec.derGetTlv bs (UInt8.ofBitVec expTag) = some (val, rem) →
          let hdr := bs.length - (val.length + rem.length)
          ∀ m', (cbsMem cbsPtr (data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length)
                  (BitVec.ofNat 64 rem.length) ⋆
                 cbsMem outPtr (data + BitVec.ofNat 64 hdr) (BitVec.ofNat 64 val.length) ⋆ R) m' →
            Q (1#32, ()) m')

/-! ## 2. AlgorithmIdentifier & X.509 DER Helper Proofs -/

/-- `Spec.isEd25519AlgSeq bs = true` iff `bs` is the exact 5-byte DER AlgorithmIdentifier body
`06 03 2b 65 70` (OID `1.3.101.112`, Ed25519). -/
public theorem isEd25519AlgSeq_iff (bs : List UInt8) :
    Spec.isEd25519AlgSeq bs = true ↔ bs = [0x06, 0x03, 0x2b, 0x65, 0x70] := by
  constructor
  · intro h; unfold Spec.isEd25519AlgSeq at h
    cases hd : Spec.derGetTlv bs 0x06 with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨oid, rem⟩; cases rem with
      | cons _ _ => simp [hd] at h
      | nil =>
        simp only [hd, beq_iff_eq] at h; subst h
        rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
        · simp [Spec.derGetTlv] at hd
        · simp [Spec.derGetTlv] at hd
        · unfold Spec.derGetTlv at hd
          by_cases ht : (b0 != 0x06) = true
          · simp [ht] at hd
          · have hb0 : b0 = 0x06 := by simpa using ht
            subst hb0; simp only [ht, Bool.false_eq_true, ↓reduceIte] at hd
            by_cases h80 : b1.toNat < 0x80
            · simp only [h80, ↓reduceIte] at hd
              split at hd
              · cases hd
              · simp only [Option.some.injEq, Prod.mk.injEq] at hd
                have hrest : rest = [0x2b, 0x65, 0x70] := by
                  rw [← List.take_append_drop b1.toNat rest, hd.1, hd.2, List.append_nil]
                have hb1 : b1 = 0x03 := by
                  have hl := congrArg List.length hd.1
                  rw [List.length_take_of_le (by omega)] at hl
                  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  simpa using hl
                rw [hrest, hb1]
            · simp only [h80, ↓reduceIte] at hd
              by_cases h81 : (b1 == 0x81) = true
              · simp only [h81, ↓reduceIte] at hd
                rcases rest with _ | ⟨l1, body⟩
                · simp at hd
                · dsimp only at hd; split at hd
                  · cases hd
                  · rename_i hok; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
                    simp only [Option.some.injEq, Prod.mk.injEq] at hd
                    have hl := congrArg List.length hd.1
                    rw [List.length_take_of_le (by omega)] at hl; simp at hl; omega
              · simp only [h81, Bool.false_eq_true, ↓reduceIte] at hd
                by_cases h82 : (b1 == 0x82) = true
                · simp only [h82, ↓reduceIte] at hd
                  rcases rest with _ | ⟨hi, _ | ⟨lo, body⟩⟩
                  · simp at hd
                  · simp at hd
                  · dsimp only at hd; split at hd
                    · cases hd
                    · rename_i hok; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
                      simp only [Option.some.injEq, Prod.mk.injEq] at hd
                      have hl := congrArg List.length hd.1
                      rw [List.length_take_of_le (by omega)] at hl; simp at hl; omega
                · simp [h82] at hd
  · rintro rfl; decide

/-- `asym_is_ed25519_alg_seq(alg)` returns `1#32` iff `alg.data ≠ 0#64` and `Spec.isEd25519AlgSeq`
holds (i.e., exact DER bytes `06 03 2b 65 70`), leaving heap `m` untouched (`Func.wpRoInd`). -/
public theorem asym_is_ed25519_alg_seq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" bsslDerGetTlvSpec)
    (algData algLen : BitVec 64) (algBs : List UInt8) (m : Mem 64)
    (h0 : (0#64 : BitVec 64) ∈ m)
    (hValid : algData ≠ 0#64 → algBs.length = algLen.toNat ∧ memHasBytes algData algBs m)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if algData ≠ 0#64 ∧ Spec.isEd25519AlgSeq algBs = true then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ asym_is_ed25519_alg_seq_body (algData, algLen, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, asym_is_ed25519_alg_seq_body]
  have hm0 : Eq m m := rfl
  refine wp_sa_cbs_init hm0 fun pAlg _ hmAlg hAlgNz dAlg hdAlg => ?_
  have hpAlgNe : pAlg ≠ 0#64 := hAlgNz h0 (by rw [sep_emp]; exact hmAlg)
  refine wp_sa_cbs_init hmAlg fun pOid m6 hm6c hOidNz dOid hdOid => ?_
  have hpOidNe : pOid ≠ 0#64 := hOidNz h0 (by fperm hm6c)
  have hm6c' : (cbsMem pAlg algData algLen ⋆ cbsMem pOid 0#64 0#64 ⋆ Eq m) m6 := by fperm hm6c
  have hUnwind : ∀ (rc : BitVec 32) (m_out : Mem 64),
      (Eq m ⋆ region pAlg 16 ⋆ region pOid 16) m_out → Q (rc, ()) m → dOid (rc, ()) m_out :=
    fun rc m_out hmOut hQrc =>
      hdOid (rc, ()) m_out (Eq m ⋆ region pAlg 16) (by fperm hmOut) fun _ h1 =>
        hdAlg (rc, ()) _ (Eq m) h1 fun _ heq => heq ▸ hQrc
  have hUnwindCbs : ∀ (rc : BitVec 32) (dA lA dO lO : BitVec 64) (m_out : Mem 64),
      (cbsMem pAlg dA lA ⋆ cbsMem pOid dO lO ⋆ Eq m) m_out → Q (rc, ()) m → dOid (rc, ()) m_out :=
    fun rc dA lA dO lO m_out hmOut hQrc => by
      have r1 := cbsMem_to_region (p := pAlg) (d := dA) (l := lA) (by fperm hmOut)
      have r2 := cbsMem_to_region (p := pOid) (d := dO) (l := lO) (by fperm r1)
      exact hUnwind rc m_out (by fperm r2) hQrc
  have hRet0 : ∀ (dA lA dO lO : BitVec 64) (m_out : Mem 64),
      (cbsMem pAlg dA lA ⋆ cbsMem pOid dO lO ⋆ Eq m) m_out →
      ¬ (algData ≠ 0#64 ∧ Spec.isEd25519AlgSeq algBs = true) → dOid (0#32, ()) m_out :=
    fun dA lA dO lO m_out hmOut hNot =>
      hUnwindCbs 0#32 dA lA dO lO m_out hmOut (by simpa [hNot] using hQ)
  -- Call `bssl_der_get_tlv(&alg, 0x06, &oid)`
  have hTag6 : UInt8.ofBitVec ((6 : BitVec 32).setWidth 8) = 0x06 := rfl
  let PostDer : Post [i32] := fun r m' =>
    if algData ≠ 0#64 then
      match Spec.derGetTlv algBs 0x06 with
      | none => r.1 = 0#32 ∧ (cbsMem pAlg algData algLen ⋆ cbsMem pOid 0#64 0#64 ⋆ Eq m) m'
      | some (val, rem) =>
        let hdr := algBs.length - (val.length + rem.length)
        r.1 = 1#32 ∧
        (cbsMem pAlg (algData + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length)
            (BitVec.ofNat 64 rem.length) ⋆
         cbsMem pOid (algData + BitVec.ofNat 64 hdr) (BitVec.ofNat 64 val.length) ⋆ Eq m) m'
    else r.1 = 0#32 ∧ (cbsMem pAlg algData algLen ⋆ cbsMem pOid 0#64 0#64 ⋆ Eq m) m'
  refine wp_call_has hDer PostDer ?_ ?_
  · dsimp only [bsslDerGetTlvSpec, vals, Arg.val, lift1, i32, i8]
    rw [hTag6]
    refine ⟨algData, algLen, 0#64, 0#64, algBs, Eq m, ?_, ?_, ?_⟩
    · intro _; refine ⟨hm6c', fun hd => ?_⟩
      obtain ⟨hl, hb⟩ := hValid hd
      exact ⟨hl, memHasBytes_lift (by fperm hm6c') hb⟩
    · intro hFail
      dsimp only [PostDer]
      by_cases hd : algData ≠ 0#64
      · rw [ite_eq_left hd]
        have hNone : Spec.derGetTlv algBs 0x06 = none := by
          rcases hFail with h | h | h | h
          · exact absurd h hpAlgNe
          · exact absurd h hpOidNe
          · exact absurd h hd
          · exact h
        rw [hNone]; exact ⟨rfl, hm6c'⟩
      · rw [ite_eq_right hd]; exact ⟨rfl, hm6c'⟩
    · intro _ _ hd val rem hSome m' hm'
      dsimp only [PostDer]; rw [ite_eq_left hd, hSome]; exact ⟨rfl, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost
    dsimp only [PostDer] at hPost
    by_cases hd : algData ≠ 0#64
    · rw [ite_eq_left hd] at hPost
      cases hDerRes : Spec.derGetTlv algBs 0x06 with
      | none =>
        rw [hDerRes] at hPost; obtain ⟨rfl, hm'⟩ := hPost
        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
        refine ⟨fun hf => absurd hf (by decide), fun _ => hRet0 _ _ _ _ m' hm' ?_⟩
        intro ⟨_, hAlg⟩; unfold Spec.isEd25519AlgSeq at hAlg; simp [hDerRes] at hAlg
      | some p =>
        rcases p with ⟨val, rem⟩; rw [hDerRes] at hPost; obtain ⟨rfl, hm'⟩ := hPost
        obtain ⟨hbsLen, hbsMem⟩ := hValid hd
        obtain ⟨_, hSum, hValEq, _⟩ := derGetTlv_some_slice hDerRes
        let hdr := algBs.length - (val.length + rem.length)
        have hRemLt : rem.length < 2 ^ 64 := by have := algLen.isLt; omega
        have hValLt : val.length < 2 ^ 64 := by have := algLen.isLt; omega
        dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i8, i32, i64]
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        have hLdAlgLen : loadVal m' i64 (pAlg + 8#64) = some (BitVec.ofNat 64 rem.length) :=
          load_cell64_of_sep (by unfold cbsMem at hm'; fperm hm')
        refine ⟨BitVec.ofNat 64 rem.length, hLdAlgLen, ?_⟩
        cases rem with
        | cons r0 rs =>
          have hNe0 : (BitVec.ofNat 64 (r0 :: rs).length != 0#64) = true := by
            rw [bne_iff_ne]; intro heq
            have h0' := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at h0'; simp at h0'
          refine ⟨fun _ => hRet0 _ _ _ _ m' hm' ?_,
            fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
          intro ⟨_, hAlg⟩; unfold Spec.isEd25519AlgSeq at hAlg; simp [hDerRes] at hAlg
        | nil =>
          refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          have hLdOidLen : loadVal m' i64 (pOid + 8#64) = some (BitVec.ofNat 64 val.length) :=
            load_cell64_of_sep (by unfold cbsMem at hm'; fperm hm')
          refine ⟨BitVec.ofNat 64 val.length, hLdOidLen, ?_⟩
          by_cases hv3 : val.length ≠ 3
          · have hNe3 : (BitVec.ofNat 64 val.length != 3#64) = true := by
              rw [bne_iff_ne]; intro heq
              have h3 := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hValLt] at h3; exact hv3 h3
            refine ⟨fun _ => hRet0 _ _ _ _ m' hm' ?_,
              fun hf => absurd (hNe3.symm.trans hf) (by decide)⟩
            intro ⟨_, hAlg⟩; unfold Spec.isEd25519AlgSeq at hAlg
            simp only [hDerRes, beq_iff_eq] at hAlg; exact hv3 (by rw [hAlg]; rfl)
          · have hvEq3 : val.length = 3 := Classical.not_not.mp hv3
            rcases val with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> try (simp at hvEq3; done)
            refine ⟨fun ht => absurd ht (by simp), fun _ => ?_⟩
            have hLdOidData : loadVal m' i64 pOid = some (algData + BitVec.ofNat 64 hdr) :=
              load_cell64_of_sep (by unfold cbsMem at hm'; fperm hm')
            have hValSlice : memHasBytes (algData + BitVec.ofNat 64 hdr) [v0, v1, v2] m' := by
              have hs := memHasBytes_slice (memHasBytes_lift (by fperm hm') hbsMem)
                (off := hdr) (len := 3)
                (by simp only [List.length_cons, List.length_nil] at hSum; omega)
                (hbsLen ▸ Nat.le_of_lt algLen.isLt)
              exact hValEq.symm ▸ hs
            have hLdV : ∀ (i : Nat) (hi : i < 3),
                loadVal m' i8 (algData + BitVec.ofNat 64 hdr + BitVec.ofNat 64 i) =
                  some (([v0, v1, v2] : List UInt8)[i]'hi).toBitVec :=
              fun i hi => load_byte_of_memHasBytes hValSlice hi (by simp)
            refine ⟨algData + BitVec.ofNat 64 hdr, hLdOidData, ?_⟩
            rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero, BitVec.add_zero]
            have h0b := hLdV 0 (by decide)
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0b
            refine ⟨v0.toBitVec, h0b, ?_⟩
            by_cases hc0 : v0 ≠ 0x2b
            · have hNe : (BitVec.setWidth 32 v0.toBitVec != 43#32) = true := by
                rw [bne_iff_ne]; intro heq; exact hc0 ((bv8_zext32_eq_iff v0 0x2b).mp heq)
              refine ⟨fun _ => hRet0 _ _ _ _ m' hm' ?_,
                fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
              intro ⟨_, hAlg⟩; unfold Spec.isEd25519AlgSeq at hAlg
              simp only [hDerRes, beq_iff_eq, List.cons.injEq] at hAlg; exact hc0 hAlg.1
            · have hv0 : v0 = 0x2b := Classical.not_not.mp hc0; subst hv0
              refine ⟨fun ht => absurd ht (by simp), fun _ => ?_⟩
              refine ⟨algData + BitVec.ofNat 64 hdr, hLdOidData, ?_⟩
              rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
              refine ⟨v1.toBitVec, hLdV 1 (by decide), ?_⟩
              by_cases hc1 : v1 ≠ 0x65
              · have hNe : (BitVec.setWidth 32 v1.toBitVec != 101#32) = true := by
                  rw [bne_iff_ne]; intro heq; exact hc1 ((bv8_zext32_eq_iff v1 0x65).mp heq)
                refine ⟨fun _ => hRet0 _ _ _ _ m' hm' ?_,
                  fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
                intro ⟨_, hAlg⟩; unfold Spec.isEd25519AlgSeq at hAlg
                simp only [hDerRes, beq_iff_eq, List.cons.injEq] at hAlg; exact hc1 hAlg.2.1
              · have hv1 : v1 = 0x65 := Classical.not_not.mp hc1; subst hv1
                refine ⟨fun ht => absurd ht (by simp), fun _ => ?_⟩
                refine ⟨algData + BitVec.ofNat 64 hdr, hLdOidData, ?_⟩
                rw [bv64_signExtend_two]
                refine ⟨v2.toBitVec, hLdV 2 (by decide), ?_⟩
                by_cases hc2 : v2 ≠ 0x70
                · have hNe : (BitVec.setWidth 32 v2.toBitVec != 112#32) = true := by
                    rw [bne_iff_ne]; intro heq; exact hc2 ((bv8_zext32_eq_iff v2 0x70).mp heq)
                  refine ⟨fun _ => hRet0 _ _ _ _ m' hm' ?_,
                    fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
                  intro ⟨_, hAlg⟩; unfold Spec.isEd25519AlgSeq at hAlg
                  simp only [hDerRes, beq_iff_eq, List.cons.injEq] at hAlg; exact hc2 hAlg.2.2.1
                · have hv2 : v2 = 0x70 := Classical.not_not.mp hc2; subst hv2
                  refine ⟨fun ht => absurd ht (by simp), fun _ => ?_⟩
                  have hOk : Spec.isEd25519AlgSeq algBs = true := by
                    unfold Spec.isEd25519AlgSeq; simp [hDerRes]
                  exact hUnwindCbs 1#32 _ _ _ _ m' hm' (by simpa [hd, hOk] using hQ)
    · rw [ite_eq_right hd] at hPost; obtain ⟨rfl, hm'⟩ := hPost
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
      exact ⟨fun hf => absurd hf (by decide), fun _ => hRet0 _ _ _ _ m' hm' (fun h => hd h.1)⟩

/-- Compositional spec for `asym_is_ed25519_alg_seq(alg)`. -/
@[expose] public def asymIsEd25519AlgSeqSpec : Spec [i64, i64] [i32] :=
  fun (algData, algLen, ()) m Q _ =>
    ∃ algBs : List UInt8, (0#64 : BitVec 64) ∈ m ∧
      (algData ≠ 0#64 → algBs.length = algLen.toNat ∧ memHasBytes algData algBs m) ∧
      Q (if algData ≠ 0#64 ∧ Spec.isEd25519AlgSeq algBs = true then 1#32 else 0#32, ()) m

/-- `asym_oid_eq3(oid, b0, b1, b2)` returns `1#32` iff `oid.len = 3` and the 3 OID bytes match
`[b0, b1, b2]` exactly, leaving heap `m` untouched (`Func.wpRoInd`). -/
public theorem asym_oid_eq3_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (oidData oidLen : BitVec 64) (b0 b1 b2 : UInt8) (oidBs : List UInt8) (m : Mem 64)
    (hValid : oidLen = 3#64 → oidBs.length = 3 ∧ memHasBytes oidData oidBs m)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if oidLen = 3#64 ∧ oidBs = [b0, b1, b2] then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ asym_oid_eq3_body
      (oidData, oidLen, b0.toBitVec, b1.toBitVec, b2.toBitVec, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, asym_oid_eq3_body]
  refine wp_join_group (fun r mj => mj = m ∧ r.1 = if oidLen = 3#64 ∧ oidBs = [b0, b1, b2]
      then 1#32 else 0#32)
    (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by subst mj; subst hrc; exact hQ) fun J hJ => ?_
  dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i8, i32, i64]
  by_cases hl3 : oidLen = 3#64
  · subst hl3
    obtain ⟨hbsL, hbsM⟩ := hValid rfl
    rcases oidBs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> try (simp at hbsL; done)
    have hLd : ∀ (i : Nat) (hi : i < 3),
        loadVal m i8 (oidData + BitVec.ofNat 64 i) =
          some (([x0, x1, x2] : List UInt8)[i]'hi).toBitVec :=
      fun i hi => load_byte_of_memHasBytes hbsM hi (by simp)
    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero, BitVec.add_zero]
    have hx0 := hLd 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hx0
    refine ⟨x0.toBitVec, hx0, ?_⟩
    by_cases h0 : x0 = b0
    · subst h0
      refine ⟨fun _ => ?_, fun hf => absurd hf (by simp)⟩
      rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      refine ⟨x1.toBitVec, hLd 1 (by decide), ?_⟩
      by_cases h1 : x1 = b1
      · subst h1
        refine ⟨fun _ => ?_, fun hf => absurd hf (by simp)⟩
        rw [bv64_signExtend_two]; refine ⟨x2.toBitVec, hLd 2 (by decide), ?_⟩
        by_cases h2 : x2 = b2
        · subst h2
          exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp⟩, fun hf => absurd hf (by simp)⟩
        · have hNe : (BitVec.setWidth 32 x2.toBitVec ==
              BitVec.setWidth 32 b2.toBitVec) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact h2 ((bv8_zext32_eq_iff x2 b2).mp heq)
          exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
            fun _ => hJ (0#32, ()) m ⟨rfl, by simp [h2]⟩⟩
      · have hNe : (BitVec.setWidth 32 x1.toBitVec == BitVec.setWidth 32 b1.toBitVec) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; exact h1 ((bv8_zext32_eq_iff x1 b1).mp heq)
        exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
          fun _ => hJ (0#32, ()) m ⟨rfl, by simp [h1]⟩⟩
    · have hNe : (BitVec.setWidth 32 x0.toBitVec == BitVec.setWidth 32 b0.toBitVec) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact h0 ((bv8_zext32_eq_iff x0 b0).mp heq)
      exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
        fun _ => hJ (0#32, ()) m ⟨rfl, by simp [h0]⟩⟩
  · have hNe : (oidLen == 3#64) = false := beq_eq_false_iff_ne.mpr hl3
    exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
      fun _ => hJ (0#32, ()) m ⟨rfl, by simp [hl3]⟩⟩

/-- Pure ITU-T X.690 §8.3.2 minimal signed DER INTEGER check matching
`asym_is_valid_der_integer`. -/
@[expose] public def derIntegerValid (bs : List UInt8) (requireNonneg : Bool) : Bool :=
  match bs with
  | [] => false
  | [b0] => !(requireNonneg && (b0 &&& 0x80) != 0)
  | b0 :: b1 :: _ =>
    !(requireNonneg && (b0 &&& 0x80) != 0) &&
    !(b0 == 0x00 && (b1 &&& 0x80) == 0) &&
    !(b0 == 0xff && (b1 &&& 0x80) != 0)

private theorem bv8_zext32_and_zero_iff (a b : UInt8) :
    (BitVec.setWidth 32 a.toBitVec &&& BitVec.setWidth 32 b.toBitVec) = 0#32 ↔ (a &&& b) = 0 := by
  constructor
  · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, show i < 32 by omega,
      show (0#32 : BitVec 32).getLsbD i = false by simp] at h1
    simpa [UInt8.toBitVec_and, BitVec.getLsbD_and, hi] using h1
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · have h1 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) h
      simp only [UInt8.toBitVec_and, BitVec.getLsbD_and,
        show (0 : UInt8).toBitVec.getLsbD i = false by simp] at h1
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        show (0#32 : BitVec 32).getLsbD i = false by simp]
      simpa using h1
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        BitVec.getLsbD_of_ge a.toBitVec i (by omega),
        show (0#32 : BitVec 32).getLsbD i = false by simp, Bool.false_and, Bool.and_false]

/-- `asym_is_valid_der_integer(in, require_nonneg)` returns `1#32` iff `in ≠ 0#64` and its bytes
form a non-empty minimal signed DER integer satisfying `derIntegerValid` (`Func.wpRoInd`). -/
public theorem asym_is_valid_der_integer_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (inPtr : BitVec 64) (reqNonneg : BitVec 32)
    (data len : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hMem : inPtr ≠ 0#64 → (cbsMem inPtr data len ⋆ R) m ∧
      bs.length = len.toNat ∧ (len ≠ 0#64 → memHasBytes data bs m))
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if inPtr ≠ 0#64 ∧ derIntegerValid bs (decide (reqNonneg ≠ 0#32)) = true
      then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ asym_is_valid_der_integer_body (inPtr, reqNonneg, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, asym_is_valid_der_integer_body]
  by_cases hp0 : inPtr = 0#64
  · subst hp0; exact wp_jnz_eq0_zero (by simpa using hQ)
  refine wp_jnz_eq0_ne hp0 ?_
  obtain ⟨hmCbs, hbsLen, hbsMem⟩ := hMem hp0
  have hLdData : loadVal m i64 inPtr = some data :=
    load_cell64_of_sep (by unfold cbsMem at hmCbs; fperm hmCbs)
  have hLdLen : loadVal m i64 (inPtr + 8#64) = some len :=
    load_cell64_of_sep (by unfold cbsMem at hmCbs; fperm hmCbs)
  refine ⟨len, hLdLen, ?_⟩
  by_cases hl0 : len = 0#64
  · subst hl0
    have hNil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hbsLen)
    subst hNil
    exact wp_jnz_eq0_zero (by simpa [derIntegerValid] using hQ)
  refine wp_jnz_eq0_ne hl0 ?_
  have hbsM : memHasBytes data bs m := hbsMem hl0
  have hbsFit : bs.length ≤ 2 ^ 64 := hbsLen ▸ Nat.le_of_lt len.isLt
  have hPos : 0 < bs.length := by
    have : len.toNat ≠ 0 := fun hz => hl0 (BitVec.eq_of_toNat_eq hz); omega
  rcases bs with _ | ⟨b0, rest⟩
  · simp at hPos
  have hLdByte : ∀ (i : Nat) (hi : i < (b0 :: rest).length),
      loadVal m i8 (data + BitVec.ofNat 64 i) = some ((b0 :: rest)[i]'hi).toBitVec :=
    fun i hi => load_byte_of_memHasBytes hbsM hi hbsFit
  refine ⟨data, hLdData, ?_⟩
  have hb0 := hLdByte 0 (by simp)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb0
  refine ⟨b0.toBitVec, by
    dsimp only [Arg.val, lift2, i64]
    rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero, BitVec.add_zero]; exact hb0,
    ?_⟩
  -- Join 1: after non-negativity check
  refine wp_join_group (fun () mj => mj = m ∧ ¬ (reqNonneg ≠ 0#32 ∧ (b0 &&& 0x80) ≠ 0)) ?_ ?_
  · rintro _ ⟨⟩ mj ⟨hmj, hNnOk⟩; subst mj
    -- Join 2: returns `1#32` when minimal DER checks pass
    refine wp_join_group (fun () mj => mj = m ∧
        derIntegerValid (b0 :: rest) (decide (reqNonneg ≠ 0#32)) = true)
      (fun _ ⟨⟩ mj ⟨hmj2, hValid⟩ => by
        subst mj; rw [ite_eq_left ⟨hp0, hValid⟩] at hQ; exact hQ) fun J2 hJ2 => ?_
    refine ⟨len, hLdLen, ?_⟩
    cases rest with
    | nil =>
      have hLen1 : len.toNat = 1 := by simpa using hbsLen.symm
      have hUge : (2#64 : BitVec 64).ule len = false := by
        simp only [BitVec.ule, show (2#64 : BitVec 64).toNat = 2 from rfl, hLen1,
          decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hUge.symm.trans ht) (by decide), fun _ => hJ2 () m ⟨rfl, ?_⟩⟩
      simp only [derIntegerValid, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        bne_eq_false_iff_eq]
      by_cases hr : reqNonneg = 0#32
      · exact Or.inl (by simp [hr])
      · exact Or.inr (Classical.not_not.mp fun hne => hNnOk ⟨hr, hne⟩)
    | cons b1 tail =>
      have hLenGe2 : 2 ≤ len.toNat := by simp only [List.length_cons] at hbsLen; omega
      have hUge : (2#64 : BitVec 64).ule len = true := by
        simp only [BitVec.ule, show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_true_eq]
        exact hLenGe2
      refine ⟨fun _ => ?_, fun hf => absurd (hUge.symm.trans hf) (by decide)⟩
      refine ⟨data, hLdData, ?_⟩
      refine ⟨b1.toBitVec,
        by dsimp only [Arg.val, lift2, i64]
           rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
           exact hLdByte 1 (by simp), ?_⟩
      -- Join 3: after checking `b0 == 0x00 && (b1 & 0x80) == 0`
      refine wp_join_group (fun () mj => mj = m ∧ ¬ (b0 = 0x00 ∧ (b1 &&& 0x80) = 0)) ?_ ?_
      · rintro _ ⟨⟩ mj ⟨hmj3, hNo00⟩; subst mj
        dsimp only [Blocks.get, wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i8, i32]
        by_cases hff : b0 = 0xff
        · subst hff
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          by_cases hb1 : (b1 &&& 0x80) = 0
          · have hz : (BitVec.setWidth 32 b1.toBitVec &&& 128#32) = 0#32 :=
              (bv8_zext32_and_zero_iff b1 0x80).mpr hb1
            have hNe : ((BitVec.setWidth 32 b1.toBitVec &&& 128#32) != 0#32) = false := by
              rw [hz]; rfl
            refine ⟨fun ht => absurd (hNe.symm.trans ht) (by decide), fun _ => hJ2 () m ⟨rfl, ?_⟩⟩
            have hr0 : reqNonneg = 0#32 := Classical.not_not.mp fun hr => hNnOk ⟨hr, by decide⟩
            simp [derIntegerValid, hr0, hb1]
          · have hnz : (BitVec.setWidth 32 b1.toBitVec &&& 128#32) ≠ 0#32 := fun h =>
              hb1 ((bv8_zext32_and_zero_iff b1 0x80).mp h)
            have hNe : ((BitVec.setWidth 32 b1.toBitVec &&& 128#32) != 0#32) = true :=
              bne_iff_ne.mpr hnz
            refine ⟨fun _ => ?_, fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
            have hF : derIntegerValid (0xff :: b1 :: tail) (decide (reqNonneg ≠ 0#32)) = false := by
              simp [derIntegerValid, hb1]
            rw [ite_eq_right (fun h => Bool.false_ne_true (hF.symm.trans h.2))] at hQ; exact hQ
        · have hNeFf : (BitVec.setWidth 32 b0.toBitVec == 255#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hff ((bv8_zext32_eq_iff b0 0xff).mp heq)
          refine ⟨fun ht => absurd (hNeFf.symm.trans ht) (by decide), fun _ => hJ2 () m ⟨rfl, ?_⟩⟩
          have hNnF : (decide (reqNonneg ≠ 0#32) && (b0 &&& 0x80) != 0) = false := by
            by_cases hr : reqNonneg = 0#32
            · simp [hr]
            · simp only [hr, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
                bne_eq_false_iff_eq]
              exact Classical.not_not.mp fun hne => hNnOk ⟨hr, hne⟩
          have h00F : (b0 == 0x00 && (b1 &&& 0x80) == 0) = false := by
            by_cases hz : b0 = 0x00
            · subst hz; simp only [beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne]
              exact fun hb1 => hNo00 ⟨rfl, hb1⟩
            · simp [hz]
          dsimp only [derIntegerValid]; rw [hNnF, h00F]; simp [hff]
      · intro J3 hJ3
        dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i8, i32]
        by_cases hz0 : b0 = 0x00
        · subst hz0
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          by_cases hb1 : (b1 &&& 0x80) = 0
          · have hEq0 : ((BitVec.setWidth 32 b1.toBitVec &&& 128#32) == 0#32) = true :=
              beq_iff_eq.mpr ((bv8_zext32_and_zero_iff b1 0x80).mpr hb1)
            refine ⟨fun _ => ?_, fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
            have hF : derIntegerValid (0x00 :: b1 :: tail) (decide (reqNonneg ≠ 0#32)) = false := by
              simp [derIntegerValid, hb1]
            rw [ite_eq_right (fun h => Bool.false_ne_true (hF.symm.trans h.2))] at hQ; exact hQ
          · have hNe0 : ((BitVec.setWidth 32 b1.toBitVec &&& 128#32) == 0#32) = false := by
              rw [beq_eq_false_iff_ne]; intro heq
              exact hb1 ((bv8_zext32_and_zero_iff b1 0x80).mp heq)
            exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide),
              fun _ => hJ3 () m ⟨rfl, fun h => hb1 h.2⟩⟩
        · have hNe0 : (BitVec.setWidth 32 b0.toBitVec == 0#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hz0 ((bv8_zext32_eq_iff b0 0x00).mp heq)
          exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide),
            fun _ => hJ3 () m ⟨rfl, fun h => hz0 h.1⟩⟩
  · intro J1 hJ1
    dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32]
    by_cases hr : reqNonneg = 0#32
    · subst hr
      exact ⟨fun ht => absurd ht (by decide), fun _ => hJ1 () m ⟨rfl, fun h => h.1 rfl⟩⟩
    · have hNeR : (reqNonneg != 0#32) = true := bne_iff_ne.mpr hr
      refine ⟨fun _ => ?_, fun hf => absurd (hNeR.symm.trans hf) (by decide)⟩
      by_cases hSign : (b0 &&& 0x80) = 0
      · have hz0 : (BitVec.setWidth 32 b0.toBitVec &&& 128#32) = 0#32 :=
          (bv8_zext32_and_zero_iff b0 0x80).mpr hSign
        have hNe0 : ((BitVec.setWidth 32 b0.toBitVec &&& 128#32) != 0#32) = false := by
          rw [hz0]; rfl
        exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide),
          fun _ => hJ1 () m ⟨rfl, fun h => h.2 hSign⟩⟩
      · have hNe0 : ((BitVec.setWidth 32 b0.toBitVec &&& 128#32) != 0#32) = true := by
          rw [bne_iff_ne]; intro heq; exact hSign ((bv8_zext32_and_zero_iff b0 0x80).mp heq)
        refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        have hF : derIntegerValid (b0 :: rest) (decide (reqNonneg ≠ 0#32)) = false := by
          cases rest <;> simp [derIntegerValid, hr, hSign]
        rw [ite_eq_right (fun h => Bool.false_ne_true (hF.symm.trans h.2))] at hQ; exact hQ

/-- Pure ITU-T X.690 §8.6 DER BIT STRING check matching `asym_is_valid_bitstring`:
non-empty, leading unused-bits count `u ≤ 7`, `u = 0` when length is 1, and zero trailing
unused bits `(last & ((1 << u) - 1)) = 0` otherwise. -/
@[expose] public def derBitstringValid (bs : List UInt8) : Bool :=
  match bs with
  | [] => false
  | [unused] => unused == 0
  | unused :: rest =>
    decide (unused.toNat ≤ 7) &&
    match rest.getLast? with
    | some last => (last &&& UInt8.ofNat (2 ^ unused.toNat - 1)) == 0
    | none => false

private theorem bv_bitstring_mask_eq (u : UInt8) (hu : u.toNat ≤ 7) :
    (((1 : BitVec 32) <<< ((BitVec.setWidth 32 u.toBitVec).toNat % 32)) - 1).setWidth 8 =
      (UInt8.ofNat (2 ^ u.toNat - 1)).toBitVec := by
  have hall : ∀ b : BitVec 8, b.toNat ≤ 7 →
      (((1 : BitVec 32) <<< ((BitVec.setWidth 32 b).toNat % 32)) - 1).setWidth 8 =
        BitVec.ofNat 8 (2 ^ b.toNat - 1) := by decide
  exact (hall u.toBitVec hu).trans rfl

/-- `asym_is_valid_bitstring(bs)` returns `1#32` iff `bs ≠ 0#64` and its bytes satisfy
`derBitstringValid`, leaving heap `m` untouched (`Func.wpRoInd`). -/
public theorem asym_is_valid_bitstring_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (bsPtr data len : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hMem : bsPtr ≠ 0#64 → (cbsMem bsPtr data len ⋆ R) m ∧
      bs.length = len.toNat ∧ (len ≠ 0#64 → memHasBytes data bs m))
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if bsPtr ≠ 0#64 ∧ derBitstringValid bs = true then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ asym_is_valid_bitstring_body (bsPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, asym_is_valid_bitstring_body]
  by_cases hp0 : bsPtr = 0#64
  · subst hp0; exact wp_jnz_eq0_zero (by simpa using hQ)
  refine wp_jnz_eq0_ne hp0 ?_
  obtain ⟨hmCbs, hbsLen, hbsMem⟩ := hMem hp0
  have hLdData : loadVal m i64 bsPtr = some data :=
    load_cell64_of_sep (by unfold cbsMem at hmCbs; fperm hmCbs)
  have hLdLen : loadVal m i64 (bsPtr + 8#64) = some len :=
    load_cell64_of_sep (by unfold cbsMem at hmCbs; fperm hmCbs)
  refine ⟨len, hLdLen, ?_⟩
  by_cases hl0 : len = 0#64
  · subst hl0
    have hNil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hbsLen)
    subst hNil
    exact wp_jnz_eq0_zero (by simpa [derBitstringValid] using hQ)
  refine wp_jnz_eq0_ne hl0 ?_
  have hbsM : memHasBytes data bs m := hbsMem hl0
  have hbsFit : bs.length ≤ 2 ^ 64 := hbsLen ▸ Nat.le_of_lt len.isLt
  have hPos : 0 < bs.length := by
    have : len.toNat ≠ 0 := fun hz => hl0 (BitVec.eq_of_toNat_eq hz); omega
  rcases bs with _ | ⟨unused, rest⟩
  · simp at hPos
  have hLdByte : ∀ (i : Nat) (hi : i < (unused :: rest).length),
      loadVal m i8 (data + BitVec.ofNat 64 i) = some ((unused :: rest)[i]'hi).toBitVec :=
    fun i hi => load_byte_of_memHasBytes hbsM hi hbsFit
  refine ⟨data, hLdData, ?_⟩
  have hb0 := hLdByte 0 (by simp)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb0
  refine ⟨unused.toBitVec,
    by dsimp only [Arg.val, lift2, i64]
       rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero, BitVec.add_zero]
       exact hb0, ?_⟩
  by_cases hu7 : unused.toNat > 7
  · have hGt : (7#32 : BitVec 32).ult (BitVec.setWidth 32 unused.toBitVec) = true := by
      simp only [BitVec.ult, bv_zext_toNat (m := 8) (n := 32) (by decide),
        show (7#32 : BitVec 32).toNat = 7 from rfl, decide_eq_true_eq]; exact hu7
    refine ⟨fun _ => ?_, fun hf => absurd (hGt.symm.trans hf) (by decide)⟩
    have hF : derBitstringValid (unused :: rest) = false := by
      cases rest with
      | nil =>
        have hnz : unused ≠ 0 := fun h => by subst h; simp at hu7
        simp [derBitstringValid, hnz]
      | cons _ _ =>
        simp only [derBitstringValid, show ¬ unused.toNat ≤ 7 by omega, decide_false,
          Bool.false_and]
    simpa [hp0, hF] using hQ
  have hUle7 : unused.toNat ≤ 7 := by omega
  have hNotGt : (7#32 : BitVec 32).ult (BitVec.setWidth 32 unused.toBitVec) = false := by
    simp only [BitVec.ult, bv_zext_toNat (m := 8) (n := 32) (by decide),
      show (7#32 : BitVec 32).toNat = 7 from rfl, decide_eq_false_iff_not]; exact hu7
  refine ⟨fun ht => absurd (hNotGt.symm.trans ht) (by decide), fun _ => ?_⟩
  refine ⟨len, hLdLen, ?_⟩
  cases rest with
  | nil =>
    have hLen1 : len = 1#64 := BitVec.eq_of_toNat_eq (by simpa using hbsLen.symm)
    subst hLen1
    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    refine wp_join_group (fun r mj => mj = m ∧
        r.1 = if unused = 0 then 1#32 else 0#32)
      (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by
        subst mj; subst hrc
        by_cases hz : unused = 0 <;> simp [hp0, derBitstringValid, hz] at hQ ⊢ <;> exact hQ)
      fun J hJ => ?_
    dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32]
    by_cases hz : unused = 0
    · subst hz; exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp⟩, fun hf => absurd hf (by decide)⟩
    · have hNe : (BitVec.setWidth 32 unused.toBitVec == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact hz ((bv8_zext32_eq_iff unused 0).mp heq)
      exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
        fun _ => hJ (0#32, ()) m ⟨rfl, by simp [hz]⟩⟩
  | cons r0 rs =>
    have hLenNe1 : len ≠ 1#64 := fun heq => by
      have h1 := congrArg BitVec.toNat heq
      have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
      simp only [List.length_cons] at hbsLen; omega
    have hEq1F : (len == 1#64) = false := beq_eq_false_iff_ne.mpr hLenNe1
    refine ⟨fun ht => absurd (hEq1F.symm.trans ht) (by decide), fun _ => ?_⟩
    refine ⟨data, hLdData, ?_⟩
    refine ⟨len, hLdLen, ?_⟩
    have hIdxEq : len - 1#64 = BitVec.ofNat 64 (r0 :: rs).length := by
      apply BitVec.eq_of_toNat_eq
      have hlt := len.isLt
      have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
      have hLenEq : len.toNat = rs.length + 2 := by simp only [List.length_cons] at hbsLen; omega
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1n]; omega), h1n,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)]
      simp only [List.length_cons]; omega
    have hLastIdx : (r0 :: rs).length < (unused :: r0 :: rs).length := by simp
    have hLastEq : (unused :: r0 :: rs)[(r0 :: rs).length]'hLastIdx =
        (r0 :: rs).getLast (List.cons_ne_nil r0 rs) := by
      simp only [List.length_cons, List.getElem_cons_succ, List.getLast_eq_getElem,
        Nat.add_sub_cancel]
    have hLdLast : loadVal m i8 (data + (len - 1#64)) =
        some ((r0 :: rs).getLast (List.cons_ne_nil r0 rs)).toBitVec := by
      rw [hIdxEq, ← hLastEq]; exact hLdByte _ hLastIdx
    let lastByte := (r0 :: rs).getLast (List.cons_ne_nil r0 rs)
    refine ⟨lastByte.toBitVec, by dsimp only [Arg.val, lift2, i64]; exact hLdLast, ?_⟩
    have hGetLast : (r0 :: rs).getLast? = some lastByte := List.getLast?_eq_some_getLast _
    let mask : UInt8 := UInt8.ofNat (2 ^ unused.toNat - 1)
    refine wp_join_group (fun r mj => mj = m ∧
        r.1 = if (lastByte &&& mask) = 0 then 1#32 else 0#32)
      (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by
        subst mj; subst hrc
        by_cases hZero : (lastByte &&& mask) = 0 <;>
          simp [hp0, derBitstringValid, hUle7, hGetLast, mask, hZero] at hQ ⊢ <;> exact hQ)
      fun J hJ => ?_
    dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32]
    rw [bv_bitstring_mask_eq unused hUle7]
    by_cases hZero : (lastByte &&& mask) = 0
    · have hAnd0 : ((BitVec.setWidth 32 lastByte.toBitVec &&&
          BitVec.setWidth 32 mask.toBitVec) == 0#32) = true :=
        beq_iff_eq.mpr ((bv8_zext32_and_zero_iff lastByte mask).mpr hZero)
      exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp [hZero]⟩,
        fun hf => absurd (hAnd0.symm.trans hf) (by decide)⟩
    · have hAndNz : ((BitVec.setWidth 32 lastByte.toBitVec &&&
          BitVec.setWidth 32 mask.toBitVec) == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        exact hZero ((bv8_zext32_and_zero_iff lastByte mask).mp heq)
      exact ⟨fun ht => absurd (hAndNz.symm.trans ht) (by decide),
        fun _ => hJ (0#32, ()) m ⟨rfl, by simp [hZero]⟩⟩

/-- Lexicographic `<=` on byte lists (used for 14-byte `YYYYMMDDHHMMSS` ASN.1 timestamps). -/
@[expose] public def bytesLexLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a > b then false else bytesLexLe as bs

private theorem bv8_zext32_slt_iff (a b : UInt8) :
    (BitVec.setWidth 32 a.toBitVec).slt (BitVec.setWidth 32 b.toBitVec) = decide (a < b) := by
  have haLt : 2 * (BitVec.setWidth 32 a.toBitVec).toNat < 2 ^ 32 := by
    rw [bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
    have := a.toNat_lt; omega
  have hbLt : 2 * (BitVec.setWidth 32 b.toBitVec).toNat < 2 ^ 32 := by
    rw [bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
    have := b.toNat_lt; omega
  have ha : (BitVec.setWidth 32 a.toBitVec).toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt haLt, bv_zext_toNat (m := 8) (n := 32) (by decide),
      UInt8.toNat_toBitVec]
  have hb : (BitVec.setWidth 32 b.toBitVec).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt hbLt, bv_zext_toNat (m := 8) (n := 32) (by decide),
      UInt8.toNat_toBitVec]
  simp only [BitVec.slt, ha, hb, UInt8.lt_iff_toNat_lt, Int.ofNat_lt]

/-- `asym_time14_le(a14, b14)` compares two 14-byte `YYYYMMDDHHMMSS` timestamps
lexicographically, returning `1#32` iff `bytesLexLe a14 b14 = true` (`Func.wpRoInd`). -/
public theorem asym_time14_le_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (aPtr bPtr : BitVec 64) (aBs bBs : List UInt8) (m : Mem 64)
    (haLen : aBs.length = 14) (hbLen : bBs.length = 14)
    (haMem : memHasBytes aPtr aBs m) (hbMem : memHasBytes bPtr bBs m)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if bytesLexLe aBs bBs = true then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ asym_time14_le_body (aPtr, bPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, asym_time14_le_body]
  refine wp_while_record_pure (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 i, ())) (μ := fun i => 14 - i)
    (Inv := fun i => i ≤ 14 ∧ bytesLexLe (aBs.drop i) (bBs.drop i) = bytesLexLe aBs bBs)
    (hentry := fun J hJ => hJ 0 ⟨Nat.zero_le 14, rfl⟩)
    (hbody := fun J i ⟨hi, hInv⟩ ih => by
      dsimp only [Blocks.get, wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64]
      by_cases hlt : i < 14
      · have hUlt : (BitVec.ofNat 64 i).ult 14#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (14#64 : BitVec 64).toNat = 14 from rfl, decide_eq_true_eq]; exact hlt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        have hLdA := load_byte_of_memHasBytes haMem (i := i) (by omega) (by omega)
        have hLdB := load_byte_of_memHasBytes hbMem (i := i) (by omega) (by omega)
        let ai := aBs[i]'(by omega); let bi := bBs[i]'(by omega)
        refine ⟨ai.toBitVec, hLdA, bi.toBitVec, hLdB, ?_⟩
        dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i8, i32, i64]
        have hDropA : aBs.drop i = ai :: aBs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
        have hDropB : bBs.drop i = bi :: bBs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
        rw [hDropA, hDropB, bytesLexLe] at hInv
        rw [bv8_zext32_slt_iff ai bi]
        by_cases hLtB : ai < bi
        · simp only [hLtB, ↓reduceIte] at hInv
          have hDecT : decide (ai < bi) = true := decide_eq_true hLtB
          exact ⟨fun _ => by simpa [← hInv] using hQ,
            fun hf => absurd (hDecT.symm.trans hf) (by decide)⟩
        · simp only [hLtB, ↓reduceIte] at hInv
          have hDecF : decide (ai < bi) = false := decide_eq_false hLtB
          refine ⟨fun ht => absurd (hDecF.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨ai.toBitVec, hLdA, bi.toBitVec, hLdB, ?_⟩
          rw [bv8_zext32_slt_iff bi ai]
          by_cases hGtB : bi < ai
          · simp only [show ai > bi from hGtB, ↓reduceIte] at hInv
            have hDecT : decide (bi < ai) = true := decide_eq_true hGtB
            exact ⟨fun _ => by simpa [← hInv] using hQ,
              fun hf => absurd (hDecT.symm.trans hf) (by decide)⟩
          · simp only [show ¬ ai > bi from hGtB, ↓reduceIte] at hInv
            have hDecF : decide (bi < ai) = false := decide_eq_false hGtB
            refine ⟨fun ht => absurd (hDecF.symm.trans ht) (by decide), fun _ => ?_⟩
            have hAdd : BitVec.ofNat 64 i + BitVec.signExtend 64 (1 : BitVec 32) =
                BitVec.ofNat 64 (i + 1) := by
              rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
            rw [hAdd]; exact ih (i + 1) (by omega) ⟨by omega, hInv⟩
      · have hieq : i = 14 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 14).ult 14#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [List.drop_eq_nil_of_le (by omega), bytesLexLe] at hInv
        simpa [← hInv] using hQ)


#assert_std3 sep_exists_split
#assert_std3 sep_subst_eq_l
#assert_std3 bytes_to_region_sep
#assert_std3 memHasBytes_lift
#assert_std3 memHasBytes_slice
#assert_std3 load_byte_of_memHasBytes
#assert_std3 load_cell64_of_sep
#assert_std3 region_to_cbsMem
#assert_std3 cbsMem_to_region
#assert_std3 region_ne_null_of_mem0
#assert_std3 wp_sa_region
#assert_std3 wp_jnz_eq0_ne
#assert_std3 wp_jnz_eq0_zero
#assert_std3 wp_jnz_ne0_1
#assert_std3 wp_jnz_ne0_0
#assert_std3 wp_call_has
#assert_std3 wp_sa_cbs_init
#assert_std3 derGetTlv_some_slice
#assert_std3 bssl_der_get_tlv_wp
#assert_std3 isEd25519AlgSeq_iff
#assert_std3 asym_is_ed25519_alg_seq_wp
#assert_std3 asym_oid_eq3_wp
#assert_std3 asym_is_valid_der_integer_wp
#assert_std3 asym_is_valid_bitstring_wp
#assert_std3 asym_time14_le_wp

end

end LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricDer

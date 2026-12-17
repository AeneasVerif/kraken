/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.PskMtls
import LeanQbe.T.FlatLemmas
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
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Proof Infrastructure & DOIT Certification (`Proofs.Ssl.Tls13PskMtls.Basic`)

Zero-`public section` (`set_option framecalc.check true`, `<= std3`, `#assert_std3`) foundation
for all Kissat-style per-function FrameCalc V2.9 proofs in `Proofs/Ssl/Tls13PskMtls/`:
1. **Whole-Module Static DOIT Safety (`fnIsDoitSafe = true`) & `Func.Wf`**:
   all `30` C++0 functions across `bssl_psk_prim`, `bssl_psk_wire`, and `bssl_mtls_hs`.
2. **`.rodata` Bundle (`Tls13PskMtlsRo`)**: string literals (`"res master"`, `"resumption"`,
   `"res binder"`, `"finished"`) and empty SHA-256/SHA-384 digest tables.
3. **Reusable FrameCalc V2.9 BitVec, Byte-Write, & `BSSL_SSL_SESSION` Helpers**.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Whole-Module Static DOIT Safety (`fnIsDoitSafe = true`, All `30` Fns) & `Func.Wf` -/

/-- All `15` functions in `bssl_psk_prim` are statically DOIT-safe (zero
`udiv`/`sdiv`/`urem`/`srem`).
-/
public theorem bssl_psk_prim_doit : bssl_psk_prim_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- All `9` functions in `bssl_psk_wire` are statically DOIT-safe. -/
public theorem bssl_psk_wire_doit : bssl_psk_wire_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- All `6` functions in `bssl_mtls_hs` are statically DOIT-safe. -/
public theorem bssl_mtls_hs_doit : bssl_mtls_hs_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- Combined static DOIT safety for all `30` M7-C2 PSK / `NewSessionTicket` / mTLS functions. -/
public theorem bssl_psk_mtls_all_doit :
    ∀ fn ∈ bssl_psk_mtls_all_fns, fnIsDoitSafe fn = true := by
  have hall : bssl_psk_mtls_all_fns.all fnIsDoitSafe = true := by
    have h1 := bssl_psk_prim_doit
    have h2 := bssl_psk_wire_doit
    have h3 := bssl_mtls_hs_doit
    simp only [bssl_psk_mtls_all_fns, List.all_append, Bool.and_eq_true]
    exact ⟨⟨h1, h2⟩, h3⟩
  exact List.all_eq_true.mp hall

/-- Combined `Func.Wf` for all `30` M7-C2 PSK / `NewSessionTicket` / mTLS functions. -/
public theorem bssl_psk_mtls_all_wf : ∀ fn ∈ bssl_psk_mtls_all_fns, fn.Wf := by
  intro fn hmem
  rcases List.mem_append.mp hmem with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · exact bssl_psk_prim_fns_wf fn h1
    · exact bssl_psk_wire_fns_wf fn h2
  · exact bssl_mtls_hs_fns_wf fn h3

/-! ## 2. `.rodata` Bundle for `bssl_psk_prim` -/

/-- Exact `.rodata` symbol presence predicate for `bssl_psk_prim` constants. -/
public def PmRoHasBytes (ro : RoState) (sym : Sym) (bs : List UInt8) : Prop :=
  ∃ p, ro.addr sym = some p ∧ p ≠ 0#64 ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem

/-- `.rodata` presence bundle for `bssl_psk_prim` string literals and empty SHA-256/384 digests. -/
public structure Tls13PskMtlsRo (ro : RoState) : Prop where
  lbl_res_master :
    PmRoHasBytes ro
      "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13PskMtls_bssl_psk_prim_9483aeac_str_0"
      (Tls13.labelResMaster ++ [0])
  lbl_resumption :
    PmRoHasBytes ro
      "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13PskMtls_bssl_psk_prim_9483aeac_str_1"
      (Ref.PskMtls.labelResumption ++ [0])
  lbl_res_binder :
    PmRoHasBytes ro
      "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13PskMtls_bssl_psk_prim_9483aeac_str_2"
      (Tls13.labelResBinder ++ [0])
  lbl_finished :
    PmRoHasBytes ro
      "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13PskMtls_bssl_psk_prim_9483aeac_str_3"
      (Tls13.labelFinished ++ [0])
  empty_sha256 : PmRoHasBytes ro "k_pm_empty_sha256" Tls13Hash.sha256.emptyHash
  empty_sha384 : PmRoHasBytes ro "k_pm_empty_sha384" Tls13Hash.sha384.emptyHash

/-! ## 3. Shared BitVec, Byte-Slice, & `BSSL_SSL_SESSION` Helpers -/

public theorem bv_byte_shr_and {w : Nat} (v : BitVec w) (k : Nat) (hk : 8 ≤ w) :
    (((v >>> k) &&& BitVec.ofNat w 255).setWidth 8).toNat = (v.toNat / 2 ^ k) % 256 := by
  have h256 : 255 < 2 ^ w := by
    have : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hk
    omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h256,
    show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mod_mod]

public theorem bv16_shr8_and_ff (v : BitVec 16) :
    (((v.setWidth 32).sshiftRight 8 &&& 255#32).setWidth 8).toNat = (v.toNat / 256) % 256 := by
  have hlt : v.toNat < 2 ^ 16 := v.isLt
  have h1 : (v.setWidth 32).sshiftRight 8 = v.setWidth 32 >>> 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sshiftRight, BitVec.toNat_ushiftRight]
    have hmsb : (v.setWidth 32).msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
      exact decide_eq_false (by omega)
    rw [hmsb]; rfl
  rw [h1]
  simpa [bv_zext_toNat (by decide : 16 ≤ 32)] using bv_byte_shr_and (v.setWidth 32) 8 (by decide)

public theorem write_1_eq (bs : List UInt8) (off : Nat) (v0 : BitVec 8)
    (hfit : off + 1 ≤ bs.length) :
    bs.set off (UInt8.ofBitVec v0) =
      bs.take off ++ [UInt8.ofBitVec v0] ++ bs.drop (off + 1) := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left (by omega)]
  simp [List.append_assoc]

public theorem write_2_eq (bs : List UInt8) (off : Nat) (v0 v1 : BitVec 8)
    (hfit : off + 2 ≤ bs.length) :
    ((bs.set off (UInt8.ofBitVec v0)).set (off + 1) (UInt8.ofBitVec v1)) =
      bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1] ++ bs.drop (off + 2) := by
  rw [write_1_eq bs off v0 (by omega),
    write_1_eq _ (off + 1) v1 (by simp; omega)]
  have htk : (bs.take off ++ [UInt8.ofBitVec v0] ++ bs.drop (off + 1)).take (off + 1) =
      bs.take off ++ [UInt8.ofBitVec v0] := by
    rw [List.take_append_of_le_length (by simp; omega)]
    exact List.take_of_length_le (by simp; omega)
  have hdr : (bs.take off ++ [UInt8.ofBitVec v0] ++ bs.drop (off + 1)).drop (off + 2) =
      bs.drop (off + 2) := by
    rw [List.drop_append]
    have hl : (bs.take off ++ [UInt8.ofBitVec v0]).length = off + 1 := by simp; omega
    rw [List.drop_of_length_le (by omega), List.nil_append, hl, List.drop_drop]
    congr 1; omega
  rw [htk, hdr]
  simp [List.append_assoc]

public theorem write_3_eq (bs : List UInt8) (off : Nat) (v0 v1 v2 : BitVec 8)
    (hfit : off + 3 ≤ bs.length) :
    (((bs.set off (UInt8.ofBitVec v0)).set (off + 1) (UInt8.ofBitVec v1)).set (off + 2)
      (UInt8.ofBitVec v2)) =
      bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1, UInt8.ofBitVec v2] ++
        bs.drop (off + 3) := by
  rw [write_2_eq bs off v0 v1 (by omega),
    write_1_eq _ (off + 2) v2 (by simp; omega)]
  have htk : (bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1] ++ bs.drop (off + 2)).take
      (off + 2) = bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1] := by
    rw [List.take_append_of_le_length (by simp; omega)]
    exact List.take_of_length_le (by simp; omega)
  have hdr : (bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1] ++ bs.drop (off + 2)).drop
      (off + 3) = bs.drop (off + 3) := by
    rw [List.drop_append]
    have hl : (bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1]).length = off + 2 := by
      simp; omega
    rw [List.drop_of_length_le (by omega), List.nil_append, hl, List.drop_drop]
    congr 1; omega
  rw [htk, hdr]
  simp [List.append_assoc]

public theorem write_4_eq (bs : List UInt8) (off : Nat) (v0 v1 v2 v3 : BitVec 8)
    (hfit : off + 4 ≤ bs.length) :
    ((((bs.set off (UInt8.ofBitVec v0)).set (off + 1) (UInt8.ofBitVec v1)).set (off + 2)
      (UInt8.ofBitVec v2)).set (off + 3) (UInt8.ofBitVec v3)) =
      bs.take off ++
        [UInt8.ofBitVec v0, UInt8.ofBitVec v1, UInt8.ofBitVec v2, UInt8.ofBitVec v3] ++
        bs.drop (off + 4) := by
  rw [write_3_eq bs off v0 v1 v2 (by omega),
    write_1_eq _ (off + 3) v3 (by simp; omega)]
  have htk : (bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1, UInt8.ofBitVec v2] ++
      bs.drop (off + 3)).take (off + 3) =
      bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1, UInt8.ofBitVec v2] := by
    rw [List.take_append_of_le_length (by simp; omega)]
    exact List.take_of_length_le (by simp; omega)
  have hdr : (bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1, UInt8.ofBitVec v2] ++
      bs.drop (off + 3)).drop (off + 4) = bs.drop (off + 4) := by
    rw [List.drop_append]
    have hl : (bs.take off ++ [UInt8.ofBitVec v0, UInt8.ofBitVec v1, UInt8.ofBitVec v2]).length =
        off + 3 := by simp; omega
    rw [List.drop_of_length_le (by omega), List.nil_append, hl, List.drop_drop]
    congr 1; omega
  rw [htk, hdr]
  simp [List.append_assoc]

public theorem sessionPtrValid_add_ne_null {p : BitVec 64} {off : Nat}
    (hv : SessionPtrValid p) (hoff : off < 336) :
    p + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero] at h1
  have hpnz : 0 < p.toNat := Nat.pos_of_ne_zero fun hz =>
    hv.1 (BitVec.eq_of_toNat_eq (by simpa using hz))
  have h2 := hv.2
  rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at h1
  omega

public theorem roHasBytes_to_ro_sep {ro : RoState} {sym : Sym} {bs pfx : List UInt8}
    (h : PmRoHasBytes ro sym bs) (hpfx : bs.take pfx.length = pfx)
    (hlen_le : bs.length ≤ 2 ^ 64) :
    ∃ p, ro.addr sym = some p ∧ p ≠ 0#64 ∧
      ∃ R_ro, (Eq (pfx.At p) ⋆ R_ro) ro.mem := by
  rcases h with ⟨p, ha, hnz, R0, hmem⟩
  have hsp : bs = pfx ++ bs.drop pfx.length := by
    have h1 := List.take_append_drop pfx.length bs
    rw [hpfx] at h1
    exact h1.symm
  have hlen : pfx.length + (bs.drop pfx.length).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← hsp]; exact hlen_le
  refine ⟨p, ha, hnz, Eq ((bs.drop pfx.length).At (p + BitVec.ofNat 64 pfx.length)) ⋆ R0, ?_⟩
  rw [hsp, Mem.At_append_sep _ _ p hlen] at hmem
  fperm hmem

public theorem sep_eq_target {P : Mem 64 → Prop} {p : BitVec 64} {bs1 bs2 : List UInt8}
    {m : Mem 64} (hm : (Eq (bs1.At p) ⋆ P) m) (heq : bs1 = bs2) :
    (Eq (bs2.At p) ⋆ P) m :=
  heq ▸ hm

public theorem toBytes1_bv8 (b : BitVec 8) : Int.toBytes 1 b.toInt = [UInt8.ofNat b.toNat] := by
  have hv := BitVec.ofInt_ofBytes_toBytes 8 1 rfl b
  have hl1 : (Int.toBytes 1 b.toInt).length = 1 := Int.toBytes_length 1 b.toInt
  rcases hcons : Int.toBytes 1 b.toInt with _ | ⟨x, _ | _⟩ <;> try (simp [hcons] at hl1; done)
  rw [hcons, show Int.ofBytes [x] = (x.toNat : Int) by simp [Int.ofBytes]] at hv
  have hx : x = UInt8.ofNat b.toNat := by
    apply UInt8.eq_of_toBitVec_eq
    have h1 : UInt8.toBitVec x = b := by
      rw [← hv]; apply BitVec.eq_of_toNat_eq; simp [UInt8.toNat_toBitVec]
    rw [h1]; apply BitVec.eq_of_toNat_eq; simp
  simp [hx]

public theorem region_to_cell_bits {w n : Nat} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : (Ty.bits w).bytes = n) (hw : 8 * n = w) (hm : (region p n ⋆ R) m) :
    ∃ v : BitVec w, (cell (t := .bits w) p v ⋆ R) m := by
  subst hw
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm
  let v : BitVec (8 * n) := BitVec.ofInt (8 * n) (Int.ofBytes bs)
  refine ⟨v, ?_⟩
  have hbytes : Int.toBytes n v.toInt = bs := by
    simpa [v] using toBytes_ofInt_ofBytes_eq n bs hbsL
  have hcell : cell (t := .bits (8 * n)) p v = Eq (bs.At p) := by
    funext m1
    dsimp only [cell, bytes, Ty.bytes, Ty.size] at *
    have hnb : (8 * n + 7) / 8 = n := hn
    have hti : (BitVec.setWidth (8 * n) v).toInt = v.toInt := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]; simp
    simp only [toBits]; rw [hnb, hti, hbytes]
  rw [hcell]; exact hm0

public theorem cipherIdToCipher?_none_ne {cid : BitVec 16}
    (h : cipherIdToCipher? cid = none) :
    ¬ (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) := by
  rintro (rfl | rfl | rfl) <;>
    exact absurd h (by decide)

public theorem cipherIdToCipher?_some_cases {cid : BitVec 16} {c : Tls13Cipher}
    (h : cipherIdToCipher? cid = some c) :
    (cid = 0x1301#16 ∧ c = .aes128GcmSha256) ∨
    (cid = 0x1302#16 ∧ c = .aes256GcmSha384) ∨
    (cid = 0x1303#16 ∧ c = .chacha20Poly1305Sha256) := by
  dsimp only [cipherIdToCipher?, cipherFromId?] at h
  cases h1 : (UInt16.ofBitVec cid == tlsCipherAes128GcmSha256)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (UInt16.ofBitVec cid == tlsCipherAes256GcmSha384)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : (UInt16.ofBitVec cid == tlsCipherChaCha20Poly1305Sha256)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; contradiction
      · simp only [h3, ↓reduceIte] at h
        exact Or.inr (Or.inr ⟨congrArg UInt16.toBitVec (eq_of_beq h3), (Option.some.inj h).symm⟩)
    · simp only [h2, ↓reduceIte] at h
      exact Or.inr (Or.inl ⟨congrArg UInt16.toBitVec (eq_of_beq h2), (Option.some.inj h).symm⟩)
  · simp only [h1, ↓reduceIte] at h
    exact Or.inl ⟨congrArg UInt16.toBitVec (eq_of_beq h1), (Option.some.inj h).symm⟩

public theorem pmKdf_deriveResumptionMasterSecret_eq (h : Tls13Hash)
    (masterSecret chCfHash : List UInt8) :
    deriveResumptionMasterSecret (pmKdf h) masterSecret chCfHash =
      Tls13.deriveSecret h masterSecret Tls13.labelResMaster chCfHash := by
  have hlbl : Ref.PskMtls.labelResMaster = Tls13.labelResMaster := by decide
  dsimp only [deriveResumptionMasterSecret, pskDeriveSecret, pskHkdfExpandLabel,
    pmKdf, Tls13.deriveSecret, Tls13.hkdfExpandLabel]
  rw [Proofs.Ref.PskMtls.encodeHkdfLabel_eq_cbsCbb, hlbl]

public theorem bv16_zext32_sge_iff (a b : BitVec 16) :
    (a.setWidth 32).sle (b.setWidth 32) = decide (a.toNat ≤ b.toNat) := by
  have ha : a.toNat < 2 ^ 16 := a.isLt
  have hb : b.toNat < 2 ^ 16 := b.isLt
  have ha32 : (a.setWidth 32).toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by rw [BitVec.toNat_setWidth]; omega)]
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32)]
  have hb32 : (b.setWidth 32).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by rw [BitVec.toNat_setWidth]; omega)]
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  simp only [BitVec.sle, ha32, hb32]
  by_cases h : a.toNat ≤ b.toNat
  · simp [h]
  · simp [h]

public theorem load_byte_of_bytesReadable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} (hbr : BytesReadable ro m p bs)
    (hlt : off < bs.length) (hmax : bs.length < 2 ^ 64) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) = some (bs[off]'hlt).toBitVec := by
  rcases hbr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact load_byte_off_ro ro p bs bs.length off R m rfl hlt hmax hm
  · exact load_byte_off_ro_mem ro p bs bs.length off R_ro m hdisj rfl hlt hmax hro

/-! ## 4. `#assert_std3` Axiom Audits -/

#assert_std3 bssl_psk_prim_doit
#assert_std3 bssl_psk_wire_doit
#assert_std3 bssl_mtls_hs_doit
#assert_std3 bssl_psk_mtls_all_doit
#assert_std3 bssl_psk_mtls_all_wf
#assert_std3 bv_byte_shr_and
#assert_std3 bv16_shr8_and_ff
#assert_std3 write_1_eq
#assert_std3 write_2_eq
#assert_std3 write_3_eq
#assert_std3 write_4_eq
#assert_std3 sessionPtrValid_add_ne_null
#assert_std3 roHasBytes_to_ro_sep
#assert_std3 sep_eq_target
#assert_std3 toBytes1_bv8
#assert_std3 region_to_cell_bits
#assert_std3 cipherIdToCipher?_none_ne
#assert_std3 cipherIdToCipher?_some_cases
#assert_std3 pmKdf_deriveResumptionMasterSecret_eq
#assert_std3 bv16_zext32_sge_iff
#assert_std3 load_byte_of_bytesReadable

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

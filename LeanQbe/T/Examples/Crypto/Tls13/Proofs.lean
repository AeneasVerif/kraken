/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.ProofsCore
public import LeanQbe.T.Examples.Crypto.Tls13.ProofsAes
public import LeanQbe.T.Examples.Crypto.Sha384.ProofsWp
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Full `tls13KeySched384Mod` WP, `ModuleOk`, & Unified TLS 1.3 Proof Umbrella (`Tls13.Proofs`)

Arch-free (`0` ISA imports, `<= std3`) verification of `tls13KeySched384Mod` (`24` functions)
and unified re-export of all 5 verified TLS 1.3 modules (`ProofsCore` + `ProofsAes` + `Proofs`):
1. Alias-tolerant `hmacSha384AliasSpec` / `hkdfExtract384AliasSpec` + WP proofs (`key = msg`,
   `48`-byte aliased Early-Secret extract).
2. `tls13DeriveSecret384Spec` / `tls13DeriveSecret384_wp` and `tls13DeriveKeyIv384Spec` /
   `tls13DeriveKeyIv384_wp`.
3. `tls13KeySched384Out` (`520`-byte serialized `TLS_AES_256_GCM_SHA384` key schedule),
   `tls13KeySched384EntrySpec` / `tls13KeySched384Entry_wp`, `tls13KeySched384Env`, and
   closed `tls13KeySched384Mod_ok : ModuleOk tls13KeySched384Env tls13KeySched384Mod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Tls13

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto

/-! ## 1. Shared SHA-384 Memory, Combinator, & Step Helpers -/

private theorem bytes_to_reg {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hn : bs.length = n) : ∀ f, Eq (bs.At a) f → region a n f := fun _ hf => ⟨bs, hn, hf.symm⟩
private theorem rep0_to_reg {a : BitVec 64} {n : Nat} :
    ∀ f, Eq ((List.replicate n (0 : UInt8)).At a) f → region a n f :=
  bytes_to_reg List.length_replicate
private theorem eq_append_off {base : BitVec 64} {off : Nat} {a b : List UInt8}
    (ha : a.length = off) (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 off))) = Eq ((a ++ b).At base) := by
  rw [eq_append_At base a b hfit, ha]
private theorem eq_append6_off {base : BitVec 64} {a b c d e f : List UInt8}
    {n0 n1 n2 n3 n4 n5 : Nat}
    (h0 : a.length = n0) (h1 : b.length = n1) (h2 : c.length = n2) (h3 : d.length = n3)
    (h4 : e.length = n4) (h5 : f.length = n5) (hfit : n0 + n1 + n2 + n3 + n4 + n5 ≤ 2 ^ 64) :
    Eq ((a ++ b ++ c ++ d ++ e ++ f).At base) =
      (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 n0)) ⋆
       Eq (c.At (base + BitVec.ofNat 64 (n0 + n1))) ⋆
       Eq (d.At (base + BitVec.ofNat 64 (n0 + n1 + n2))) ⋆
       Eq (e.At (base + BitVec.ofNat 64 (n0 + n1 + n2 + n3))) ⋆
       Eq (f.At (base + BitVec.ofNat 64 (n0 + n1 + n2 + n3 + n4)))) := by
  have l1 : (a ++ b).length = n0 + n1 := by rw [List.length_append, h0, h1]
  have l2 : (a ++ b ++ c).length = n0 + n1 + n2 := by rw [List.length_append, l1, h2]
  have l3 : (a ++ b ++ c ++ d).length = n0 + n1 + n2 + n3 := by rw [List.length_append, l2, h3]
  have l4 : (a ++ b ++ c ++ d ++ e).length = n0 + n1 + n2 + n3 + n4 := by
    rw [List.length_append, l3, h4]
  rw [← eq_append_off l4 (by omega), ← eq_append_off l3 (by omega), ← eq_append_off l2 (by omega),
    ← eq_append_off l1 (by omega), ← eq_append_off h0 (by omega)]
private theorem eq_append5_off {base : BitVec 64} {a b c d e : List UInt8}
    {n0 n1 n2 n3 n4 : Nat}
    (h0 : a.length = n0) (h1 : b.length = n1) (h2 : c.length = n2) (h3 : d.length = n3)
    (h4 : e.length = n4) (hfit : n0 + n1 + n2 + n3 + n4 ≤ 2 ^ 64) :
    Eq ((a ++ b ++ c ++ d ++ e).At base) =
      (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 n0)) ⋆
       Eq (c.At (base + BitVec.ofNat 64 (n0 + n1))) ⋆
       Eq (d.At (base + BitVec.ofNat 64 (n0 + n1 + n2))) ⋆
       Eq (e.At (base + BitVec.ofNat 64 (n0 + n1 + n2 + n3)))) := by
  have l1 : (a ++ b).length = n0 + n1 := by rw [List.length_append, h0, h1]
  have l2 : (a ++ b ++ c).length = n0 + n1 + n2 := by rw [List.length_append, l1, h2]
  have l3 : (a ++ b ++ c ++ d).length = n0 + n1 + n2 + n3 := by rw [List.length_append, l2, h3]
  rw [← eq_append_off l3 (by omega), ← eq_append_off l2 (by omega), ← eq_append_off l1 (by omega),
    ← eq_append_off h0 (by omega)]
private theorem rpeel {base : BitVec 64} (off sz nextOff nextRem : Nat) {rem : Nat}
    (h1 : off + sz = nextOff) (h2 : sz + nextRem = rem) (h3 : rem ≤ 2 ^ 64) :
    region (base + BitVec.ofNat 64 off) rem =
      (region (base + BitVec.ofNat 64 off) sz ⋆
        region (base + BitVec.ofNat 64 nextOff) nextRem) := by
  subst h1 h2
  have h := region_split (a := base + BitVec.ofNat 64 off) (n1 := sz) (n2 := nextRem) h3
  rwa [HmacHkdf.bv_add_ofNat_add] at h
private theorem encodeHkdfLabel_length (outLen : Nat) (lbl ctx : List UInt8) :
    (CbsCbb.encodeHkdfLabel outLen lbl ctx).length = 10 + lbl.length + ctx.length := by
  have hpfx : (CbsCbb.asciiBytes "tls13 ").length = 6 := by decide
  simp [CbsCbb.encodeHkdfLabel, CbsCbb.encodeU16BE, hpfx]; omega
private theorem storeBytesAtK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {k : Expr Val Cont rs} :
    ∀ (off : Nat) (bs : List UInt8) {R : Mem 64 → Prop} {m : Mem 64},
      bs.length ≤ 2 ^ 64 → (region (ptr + BitVec.ofNat 64 off) bs.length ⋆ R) m →
      (∀ m', (Eq (bs.At (ptr + BitVec.ofNat 64 off)) ⋆ R) m' → wp Γ Q X k m') →
      wp Γ Q X (storeBytesAtK ptr off bs k) m
  | off, [], _, m, _, hm, hk => by
    dsimp only [storeBytesAtK]
    rw [List.length_nil, region_zero, eq_nil_At (ptr + BitVec.ofNat 64 off)] at hm; exact hk m hm
  | off, b :: rest, R, m, hfit, hm, hk => by
    rw [show region (ptr + BitVec.ofNat 64 off) (b :: rest).length =
        (region (ptr + BitVec.ofNat 64 off) 1 ⋆
          region (ptr + BitVec.ofNat 64 (off + 1)) rest.length) by
      rw [show (b :: rest).length = 1 + rest.length by simp; omega,
        region_split (by simp at hfit; omega), HmacHkdf.bv_add_ofNat_add]] at hm
    obtain ⟨hok, hm1⟩ := HmacHkdf.store_region1_u8 b (sep_ac hm :
      (region (ptr + BitVec.ofNat 64 off) 1 ⋆
        (region (ptr + BitVec.ofNat 64 (off + 1)) rest.length ⋆ R)) m)
    dsimp only [storeBytesAtK]; by_cases h0 : off = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte]; t_wp_unfold
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hok hm1
      refine ⟨hok, storeBytesAtK_wp 1 rest (R := Eq ([b].At ptr) ⋆ R) (by simp at hfit; omega)
        (sep_ac hm1) fun m' hm' => ?_⟩
      have hm'' : ((Eq ([b].At ptr) ⋆ Eq (rest.At (ptr + 1#64))) ⋆ R) m' := sep_ac hm'
      rw [eq_append_off (a := [b]) (off := 1) rfl (by simp at hfit ⊢; omega)] at hm''
      exact hk m' (by simpa using hm'')
    · have hbeq : (off == 0) = false := Bool.eq_false_iff.mpr fun h => h0 (eq_of_beq h)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; t_wp_unfold
      refine ⟨hok, storeBytesAtK_wp (off + 1) rest
        (R := Eq ([b].At (ptr + BitVec.ofNat 64 off)) ⋆ R) (by simp at hfit; omega)
        (sep_ac hm1) fun m' hm' => ?_⟩
      have hm'' : ((Eq ([b].At (ptr + BitVec.ofNat 64 off)) ⋆
          Eq (rest.At (ptr + BitVec.ofNat 64 (off + 1)))) ⋆ R) m' := sep_ac hm'
      rw [show (Eq ([b].At (ptr + BitVec.ofNat 64 off)) ⋆
            Eq (rest.At (ptr + BitVec.ofNat 64 (off + 1)))) =
            Eq ((b :: rest).At (ptr + BitVec.ofNat 64 off)) by
          simpa [List.singleton_append, HmacHkdf.bv_add_ofNat_add] using
            (eq_append_At (ptr + BitVec.ofNat 64 off) [b] rest (by simp at hfit ⊢; omega)).symm]
        at hm''
      exact hk m' hm''
private theorem stepMemzero384Arg_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hZero : Γ.Has "sha384_memzero" Sha384.sha384MemzeroSpec)
    {buf : BitVec 64} {lenArg : Arg Val i64} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hn : lenArg.val.toNat = n) (hm : (region buf n ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha384_memzero" (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  Sha384.wp_call_has hZero (fun () m' => (Eq ((List.replicate n 0).At buf) ⋆ R) m')
    ⟨R, hn.symm ▸ hm, fun _ h => by dsimp only [bytes] at h; exact hn ▸ h⟩ (fun () => hk)
private theorem stepCopy384Arg_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCopy : Γ.Has "sha384_copy_bytes" Sha384.sha384CopyBytesSpec)
    {dst src : BitVec 64} {lenArg : Arg Val i64} {n : Nat} {sbs : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hn : lenArg.val.toNat = n) (hle : n ≤ sbs.length) (hfit : sbs.length ≤ 2 ^ 64)
    (hm : (region dst n ⋆ Eq (sbs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq ((sbs.take n).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha384_copy_bytes" (as := [i64, i64, i64]) (bs := [])
      (.var dst, .var src, lenArg, ()) k) m :=
  Sha384.wp_call_has hCopy (fun () m' => (Eq ((sbs.take n).At dst) ⋆ Eq (sbs.At src) ⋆ R) m')
    ⟨sbs, R, hn.symm ▸ hle, hfit, by dsimp only [bytes]; exact hn.symm ▸ hm,
      fun _ h => by dsimp only [bytes] at h; exact hn ▸ h⟩ (fun () => hk)

/-! ## 2. Alias-Tolerant `hmac_sha384` & `hkdf_extract_sha384` (`key = msg`, `48` B) -/

/-- Alias-tolerant extension of `Sha384.hmacSha384Spec` permitting `key = msg` (`48` B). -/
@[expose] public def hmacSha384AliasSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q X =>
    Sha384.hmacSha384Spec (out, key, klen, msg, mlen, work, ()) m Q X ∨
    (key = msg ∧ klen = 48#64 ∧ mlen = 48#64 ∧
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = 48 ∧
        (region out 48 ⋆ bytes key bs ⋆ region work Sha384.hmacSha384WorkBytes ⋆ R) m ∧
        ∀ m', (bytes out (Sha384.Spec.hmacSha384 bs bs) ⋆ bytes key bs ⋆
          bytes work (List.replicate Sha384.hmacSha384WorkBytes 0) ⋆ R) m' → Q (1#64, ()) m')

/-- Alias-tolerant extension of `Sha384.hkdfExtractSha384Spec` permitting `salt = ikm` (`48` B). -/
@[expose] public def hkdfExtract384AliasSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, work, ()) m Q X =>
    Sha384.hkdfExtractSha384Spec (prk, salt, slen, ikm, ilen, work, ()) m Q X ∨
    (salt = ikm ∧ slen = 48#64 ∧ ilen = 48#64 ∧
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = 48 ∧
        (region prk 48 ⋆ bytes salt bs ⋆ region work Sha384.hmacSha384WorkBytes ⋆ R) m ∧
        ∀ m', (bytes prk (Sha384.Spec.hkdfExtractSha384 bs bs) ⋆ bytes salt bs ⋆
          bytes work (List.replicate Sha384.hmacSha384WorkBytes 0) ⋆ R) m' → Q (1#64, ()) m')

private theorem wp_hmac_pad_compress384_ks {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hXor : Γ.Has "sha384_xor_pad128" Sha384.sha384XorPad128Spec)
    (hIv : Γ.Has "sha384_init_iv" Sha384.sha384InitIvSpec)
    (hCw : Γ.Has "sha512_compress_w" Sha384.sha512CompressWSpec)
    {wk : BitVec 64} (pad : UInt8) {k0 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hk0 : k0.length = 128)
    (hm : (region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes (wk + 960) k0 ⋆
      array64 wk Sha384.k512Words ⋆ R) m)
    {k : Unit → Expr Val Cont rs}
    (hk : ∀ s1 m', s1 = Sha512.Spec.sha512Compress Sha384.Spec.initState384
        (Sha512.Spec.Block512.ofBytesBE (Sha512.Spec.xorPad k0 pad)) →
      (array64 (wk + 640) s1.toList ⋆ region (wk + 704) 256 ⋆ bytes (wk + 960) k0 ⋆
        array64 wk Sha384.k512Words ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "sha384_xor_pad128"
        (.var (wk + 832), .var (wk + 960), .var (Sha512.Spec.repByteWord64 pad), ()) fun _ =>
      Expr.call (as := [i64]) (bs := []) "sha384_init_iv" (.var (wk + 640), ()) fun _ =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w"
        (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) k) m := by
  have hsp := Sha384.sep_region_split (a := wk + 704) (n1 := 128) (n2 := 128)
    (R := region (wk + 640) 64 ⋆ bytes (wk + 960) k0 ⋆ array64 wk Sha384.k512Words ⋆ R) (by decide)
    (by rw [show (128 + 128 : Nat) = 256 from rfl]; exact sep_ac hm)
  rw [show wk + 704 + BitVec.ofNat 64 128 = wk + 832 from by rw [BitVec.add_assoc]; rfl] at hsp
  let R1 := region (wk + 704) 128 ⋆ region (wk + 640) 64 ⋆ array64 wk Sha384.k512Words ⋆ R
  refine Sha384.wp_call_has hXor
    (fun () m1 => (bytes (wk + 832) (Sha512.Spec.xorPad k0 pad) ⋆ bytes (wk + 960) k0 ⋆ R1) m1)
    ⟨k0, pad, R1, rfl, hk0, by dsimp only [R1, vals, Arg.val]; exact sep_ac hsp,
      fun _ h => h⟩ fun () m1 hm1 => ?_
  let R2 := bytes (wk + 832) (Sha512.Spec.xorPad k0 pad) ⋆ region (wk + 704) 128 ⋆
    bytes (wk + 960) k0 ⋆ array64 wk Sha384.k512Words ⋆ R
  refine Sha384.wp_call_has hIv
    (fun () m2 => (array64 (wk + 640) Sha384.Spec.initState384.toList ⋆ R2) m2)
    ⟨R2, by dsimp only [R1] at hm1; dsimp only [R2]; exact sep_ac hm1, fun _ h => h⟩
    fun () m2 hm2 => ?_
  refine Sha384.wp_compressW_call hCw (wk + 640) (wk + 832) wk (wk + 704)
    Sha384.Spec.initState384 (Sha512.Spec.xorPad k0 pad) (bytes (wk + 960) k0 ⋆ R)
    (by simp [Sha512.Spec.xorPad, hk0]) (by dsimp only [R2] at hm2; exact sep_ac hm2)
    fun m3 hm3 => ?_
  have hm3_b := Sha384.sep_bytes_to_region (a := wk + 832) (bs := Sha512.Spec.xorPad k0 pad)
    (n := 128) (R := array64 (wk + 640)
        (Sha512.Spec.sha512Compress Sha384.Spec.initState384
          (Sha512.Spec.Block512.ofBytesBE (Sha512.Spec.xorPad k0 pad))).toList ⋆
      array64 wk Sha384.k512Words ⋆ region (wk + 704) 128 ⋆ bytes (wk + 960) k0 ⋆ R)
    (by simp [Sha512.Spec.xorPad, hk0]) (sep_ac hm3)
  have hm_m := Sha384.sep_region_merge (a := wk + 704) (n1 := 128) (n2 := 128)
    (R := array64 (wk + 640) _ ⋆ array64 wk Sha384.k512Words ⋆ bytes (wk + 960) k0 ⋆ R) (by decide)
    (by rw [show wk + 704 + BitVec.ofNat 64 128 = wk + 832 from by rw [BitVec.add_assoc]; rfl]
        exact sep_ac hm3_b)
  rw [show (128 + 128 : Nat) = 256 from rfl] at hm_m; exact hk _ m3 rfl (sep_ac hm_m)

private theorem hmac_teardown_wk384_ks {wk : BitVec 64} {stOut_xs : List (BitVec 64)}
    {k0 stIn_bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hstOut : stOut_xs.length = 8)
    (hk0 : k0.length = 128) (hin : stIn_bs.length = 48)
    (hm : (array64 wk Sha384.k512Words ⋆ region (wk + 704) 256 ⋆ array64 (wk + 640) stOut_xs ⋆
      bytes (wk + 960) k0 ⋆ bytes (wk + 1088) stIn_bs ⋆ region (wk + 1136) 16 ⋆ R) m) :
    (region wk Sha384.hmacSha384WorkBytes ⋆ R) m := by
  have hr0 := Sha384.sep_array64_to_region (a := wk) (n := 80) (R := region (wk + 704) 256 ⋆
    array64 (wk + 640) stOut_xs ⋆ bytes (wk + 960) k0 ⋆ bytes (wk + 1088) stIn_bs ⋆
    region (wk + 1136) 16 ⋆ R) Sha384.k512Words_length (by decide) (sep_ac hm)
  have hr1 := Sha384.sep_array64_to_region (a := wk + 640) (n := 8) (R := region wk 640 ⋆
    region (wk + 704) 256 ⋆ bytes (wk + 960) k0 ⋆ bytes (wk + 1088) stIn_bs ⋆
    region (wk + 1136) 16 ⋆ R) hstOut (by decide)
    (by rw [show (8 * 80 : Nat) = 640 from rfl] at hr0; exact sep_ac hr0)
  have hr2 := Sha384.sep_bytes_to_region (a := wk + 960) (n := 128) (R := region wk 640 ⋆
    region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes (wk + 1088) stIn_bs ⋆
    region (wk + 1136) 16 ⋆ R) hk0
    (by rw [show (8 * 8 : Nat) = 64 from rfl] at hr1; exact sep_ac hr1)
  have hr3 := Sha384.sep_bytes_to_region (a := wk + 1088) (n := 48) (R := region wk 640 ⋆
    region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆
    region (wk + 1136) 16 ⋆ R) hin (sep_ac hr2)
  rw [Sha384.Detail.region_hmacWorkBytes384 wk]; exact sep_ac hr3

private theorem hmacSha384Alias_wp {Γ : Env}
    (hInitK : Γ.Has "sha512_init_k" Sha384.sha512InitKSpec)
    (hNormK : Γ.Has "hmac_norm_key384" Sha384.hmacNormKey384Spec)
    (hXor : Γ.Has "sha384_xor_pad128" Sha384.sha384XorPad128Spec)
    (hIv : Γ.Has "sha384_init_iv" Sha384.sha384InitIvSpec)
    (hCw : Γ.Has "sha512_compress_w" Sha384.sha512CompressWSpec)
    (hBlk : Γ.Has "sha512_compress_blocks" Sha384.sha512CompressBlocksSpec)
    (hFin : Γ.Has "sha512_finalize_tail" Sha384.sha512FinalizeTailSpec)
    (hStore : Γ.Has "sha384_store_be" Sha384.sha384StoreBeSpec)
    (hZero : Γ.Has "sha384_memzero" Sha384.sha384MemzeroSpec) :
    ∀ xs m Q X, hmacSha384AliasSpec xs m Q X → Func.wp Γ Sha384.hmacSha384Fn.body xs m Q X := by
  rintro ⟨(out : BitVec 64), (key : BitVec 64), (klen : BitVec 64), (msg : BitVec 64),
    (mlen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X (hdisj | ⟨rfl, rfl, rfl, bs, R, hlen, hm, hQ⟩)
  · exact Sha384.hmacSha384_wp hInitK hNormK hXor hIv hCw hBlk hFin hStore hZero _ m Q X hdisj
  · dsimp only [Func.wp, Sha384.hmacSha384Fn]; t_wp_unfold
    rw [show (BitVec.ofNat 64 Sha512.maxMsgBytes).ule 48#64 = false by decide]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩⟩
    rw [Sha384.Detail.region_hmacWorkBytes384 work] at hm
    let R0 := region (work + 640) 64 ⋆ region (work + 704) 256 ⋆ region (work + 960) 128 ⋆
      region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key bs ⋆ R
    refine Sha384.wp_call_has hInitK (fun () m1 => (array64 work Sha384.k512Words ⋆ R0) m1)
      ⟨R0, by dsimp only [R0]; exact sep_ac hm, fun _ h => h⟩ fun () m1 hm1 => ?_
    t_wp_unfold; dsimp only [R0] at hm1
    let k0 := Sha384.Spec.hmacNormalizeKey384 bs
    have hk0L : k0.length = 128 := Sha384.Spec.hmacNormalizeKey384_length bs
    have hm1_320 := Sha384.sep_region_merge (a := work + 640) (n1 := 64) (n2 := 256)
      (R := region (work + 960) 128 ⋆ array64 work Sha384.k512Words ⋆ region (work + 1088) 48 ⋆
        region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key bs ⋆ R) (by decide)
      (by rw [show work + 640 + BitVec.ofNat 64 64 = work + 704 from by rw [BitVec.add_assoc]; rfl]
          exact sep_ac hm1)
    rw [show (64 + 256 : Nat) = 320 from rfl] at hm1_320
    let Rnorm := region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ R
    refine Sha384.wp_call_has hNormK (fun () m2 => (bytes (work + 960) k0 ⋆ bytes key bs ⋆
        array64 work Sha384.k512Words ⋆ region (work + 640) 320 ⋆ Rnorm) m2)
      ⟨bs, Rnorm, by rw [hlen]; rfl, by rw [hlen]; decide,
        by dsimp only [Rnorm]; exact sep_ac hm1_320, fun _ h => h⟩ fun () m2 hm2 => ?_
    dsimp only [Rnorm] at hm2
    have hm2_sp := Sha384.sep_region_split (a := work + 640) (n1 := 64) (n2 := 256)
      (R := bytes (work + 960) k0 ⋆ bytes key bs ⋆ array64 work Sha384.k512Words ⋆
        region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ R) (by decide)
      (by rw [show (64 + 256 : Nat) = 320 from rfl]; exact sep_ac hm2)
    rw [show work + 640 + BitVec.ofNat 64 64 = work + 704 from by rw [BitVec.add_assoc]; rfl]
      at hm2_sp
    rw [show (Sha512.ipadWord64 : BitVec 64) = Sha512.Spec.repByteWord64 0x36 by decide]
    refine wp_hmac_pad_compress384_ks hXor hIv hCw (pad := 0x36)
      (R := region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key bs ⋆ R)
      hk0L (sep_ac hm2_sp) fun sI m3 hsI hm3 => ?_
    t_wp_unfold
    have hm3_sp := Sha384.sep_region_split (a := work + 704) (n1 := 128) (n2 := 128)
      (R := array64 (work + 640) sI.toList ⋆ bytes key bs ⋆ array64 work Sha384.k512Words ⋆
        bytes (work + 960) k0 ⋆ region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆
        region out 48 ⋆ R) (by decide)
      (by rw [show (128 + 128 : Nat) = 256 from rfl]; exact sep_ac hm3)
    rw [show work + 704 + BitVec.ofNat 64 128 = work + 832 from by rw [BitVec.add_assoc]; rfl]
      at hm3_sp
    let Rblk := region (work + 832) 128 ⋆ bytes (work + 960) k0 ⋆ region (work + 1088) 48 ⋆
      region (work + 1136) 16 ⋆ region out 48 ⋆ R
    refine Sha384.stepCompB384_wp hBlk (q := 0) (by decide) (by omega) (by rw [hlen]; decide)
      (R := Rblk) (by dsimp only [Rblk]; exact sep_ac hm3_sp) fun m4 hm4 => ?_
    dsimp only [Rblk] at hm4
    have hm4_m := Sha384.sep_region_merge (a := work + 704) (n1 := 128) (n2 := 128)
      (R := array64 (work + 640) sI.toList ⋆ bytes key bs ⋆ array64 work Sha384.k512Words ⋆
        bytes (work + 960) k0 ⋆ region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆
        region out 48 ⋆ R) (by decide)
      (by rw [show work + 704 + BitVec.ofNat 64 128 = work + 832 from by rw [BitVec.add_assoc]; rfl]
          exact sep_ac hm4)
    rw [show (128 + 128 : Nat) = Sha384.finalizeWorkBytes from rfl] at hm4_m
    t_wp_unfold
    rw [show (48#64 : BitVec 64) &&& ~~~(127 : BitVec 64) = 0#64 by decide,
      BitVec.add_zero, show (48#64 : BitVec 64) &&& (127 : BitVec 64) = 48#64 by decide,
      show (48#64 : BitVec 64) + (128 : BitVec 64) = 176#64 by decide]
    let stIn := Sha512.Spec.sha512FinalizeTail sI bs 176
    let Rfin1 := bytes (work + 960) k0 ⋆ region (work + 1088) 48 ⋆ region (work + 1136) 16 ⋆
      region out 48 ⋆ R
    refine Sha384.wp_call_has hFin (fun () m5 => (array64 (work + 640) stIn.toList ⋆
        bytes key bs ⋆ array64 work Sha384.k512Words ⋆
        region (work + 704) Sha384.finalizeWorkBytes ⋆ Rfin1) m5)
      ⟨sI, bs, Rfin1, by rw [hlen]; rfl, by rw [hlen]; decide,
        by dsimp only [Rfin1]; exact sep_ac hm4_m, fun _ h => h⟩ fun () m5 hm5 => ?_
    dsimp only [Rfin1] at hm5
    let Rst1 := bytes key bs ⋆ array64 work Sha384.k512Words ⋆ region (work + 704) 256 ⋆
      bytes (work + 960) k0 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ R
    refine Sha384.wp_call_has hStore (fun () m6 => (bytes (work + 1088) stIn.toBytesBE48 ⋆
        array64 (work + 640) stIn.toList ⋆ Rst1) m6)
      ⟨stIn, Rst1, by
          dsimp only [Rst1, vals, Arg.val]; rw [show Sha384.finalizeWorkBytes = 256 from rfl] at hm5
          exact sep_ac hm5,
        fun _ h => h⟩ fun () m6 hm6 => ?_
    dsimp only [Rst1] at hm6
    have hm6_st := Sha384.sep_array64_to_region (a := work + 640) (xs := stIn.toList) (n := 8)
      (R := bytes (work + 1088) stIn.toBytesBE48 ⋆ bytes key bs ⋆ array64 work Sha384.k512Words ⋆
        region (work + 704) 256 ⋆ bytes (work + 960) k0 ⋆ region (work + 1136) 16 ⋆
        region out 48 ⋆ R) (by cases stIn; rfl) (by decide) (sep_ac hm6)
    rw [show (8 * 8 : Nat) = 64 by decide] at hm6_st
    rw [show (Sha512.opadWord64 : BitVec 64) = Sha512.Spec.repByteWord64 0x5c by decide]
    refine wp_hmac_pad_compress384_ks hXor hIv hCw (pad := 0x5c)
      (R := bytes (work + 1088) stIn.toBytesBE48 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆
        bytes key bs ⋆ R) hk0L (sep_ac hm6_st) fun sO m7 hsO hm7 => ?_
    have hinL : stIn.toBytesBE48.length = 48 := Sha384.Spec.State512.toBytesBE48_length stIn
    let stOut := Sha512.Spec.sha512FinalizeTail sO stIn.toBytesBE48 176
    let Rfin2 := bytes (work + 960) k0 ⋆ region (work + 1136) 16 ⋆ region out 48 ⋆ bytes key bs ⋆ R
    refine Sha384.wp_call_has hFin (fun () m8 => (array64 (work + 640) stOut.toList ⋆
        bytes (work + 1088) stIn.toBytesBE48 ⋆ array64 work Sha384.k512Words ⋆
        region (work + 704) Sha384.finalizeWorkBytes ⋆ Rfin2) m8)
      ⟨sO, stIn.toBytesBE48, Rfin2, by rw [hinL]; rfl, by rw [hinL]; decide, by
          dsimp only [Rfin2, vals, Arg.val]
          rw [show (256 : Nat) = Sha384.finalizeWorkBytes from rfl] at hm7
          exact sep_ac hm7,
        fun _ h => h⟩ fun () m8 hm8 => ?_
    dsimp only [Rfin2] at hm8
    let Rst2 := bytes (work + 1088) stIn.toBytesBE48 ⋆ array64 work Sha384.k512Words ⋆
      region (work + 704) 256 ⋆ bytes (work + 960) k0 ⋆ region (work + 1136) 16 ⋆ bytes key bs ⋆ R
    refine Sha384.wp_call_has hStore (fun () m9 => (bytes out stOut.toBytesBE48 ⋆
        array64 (work + 640) stOut.toList ⋆ Rst2) m9)
      ⟨stOut, Rst2, by dsimp only [Rst2]; exact sep_ac hm8, fun _ h => h⟩ fun () m9 hm9 => ?_
    dsimp only [Rst2] at hm9
    have hdigest : stOut.toBytesBE48 = Sha384.Spec.hmacSha384 bs bs := by
      have hin_s := Sha384.Spec.sha384Stream_eq (Sha512.Spec.xorPad k0 0x36) bs
        (by simp [Sha512.Spec.xorPad, hk0L])
      have hout_s := Sha384.Spec.sha384Stream_eq (Sha512.Spec.xorPad k0 0x5c) stIn.toBytesBE48
        (by simp [Sha512.Spec.xorPad, hk0L])
      dsimp only at hin_s hout_s
      rw [show (Sha512.Spec.xorPad k0 0x36).length = 128 by simp [Sha512.Spec.xorPad, hk0L],
        show (128 : Nat) / 128 = 1 by decide, hlen, show (48 : Nat) / 128 = 0 by decide,
        Nat.mul_zero, List.drop_zero] at hin_s
      rw [show (Sha512.Spec.xorPad k0 0x5c).length = 128 by simp [Sha512.Spec.xorPad, hk0L],
        show (128 : Nat) / 128 = 1 by decide, hinL, show (48 : Nat) / 128 = 0 by decide,
        Nat.mul_zero, List.drop_zero] at hout_s
      have hi : stIn.toBytesBE48 = Sha384.Spec.sha384 (Sha512.Spec.xorPad k0 0x36 ++ bs) := by
        dsimp only [stIn]
        rw [show sI = Sha512.Spec.sha512CompressBlocks 1 Sha384.Spec.initState384
            (Sha512.Spec.xorPad k0 0x36) 0 from hsI]
        exact hin_s
      have ho : stOut.toBytesBE48 =
          Sha384.Spec.sha384 (Sha512.Spec.xorPad k0 0x5c ++ stIn.toBytesBE48) := by
        dsimp only [stOut]
        rw [show sO = Sha512.Spec.sha512CompressBlocks 1 Sha384.Spec.initState384
            (Sha512.Spec.xorPad k0 0x5c) 0 from hsO]
        exact hout_s
      rw [ho, hi]; rfl
    rw [hdigest] at hm9
    have hm9_w := hmac_teardown_wk384_ks (wk := work) (stOut_xs := stOut.toList)
      (by cases stOut; rfl) hk0L hinL
      (R := bytes out (Sha384.Spec.hmacSha384 bs bs) ⋆ bytes key bs ⋆ R) (sep_ac hm9)
    refine Sha384.wp_call_has hZero (fun () m10 => (bytes work
        (List.replicate Sha384.hmacSha384WorkBytes 0) ⋆
        bytes out (Sha384.Spec.hmacSha384 bs bs) ⋆ bytes key bs ⋆ R) m10)
      ⟨bytes out (Sha384.Spec.hmacSha384 bs bs) ⋆ bytes key bs ⋆ R,
        by dsimp only [vals, Arg.val]; exact sep_ac hm9_w,
        fun _ h => by dsimp only [vals, Arg.val] at h; exact sep_ac h⟩ fun () m10 hm10 => ?_
    t_wp_unfold; exact hQ m10 (sep_ac hm10)

private theorem hkdfExtract384Alias_wp {Γ : Env}
    (hHmac : Γ.Has "hmac_sha384" hmacSha384AliasSpec) :
    ∀ xs m Q X, hkdfExtract384AliasSpec xs m Q X →
      Func.wp Γ Sha384.hkdfExtractSha384Fn.body xs m Q X := by
  rintro ⟨(prk : BitVec 64), (salt : BitVec 64), (slen : BitVec 64), (ikm : BitVec 64),
    (ilen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X
    (hdisj | ⟨rfl, rfl, rfl, bs, R, hlen, hm, hQ⟩)
  · exact Sha384.hkdfExtractSha384_wp (hHmac.of_le Spec.le_or_left) _ m Q X hdisj
  · dsimp only [Func.wp, Sha384.hkdfExtractSha384Fn]
    refine Sha384.wp_call_has hHmac Q (Or.inr ⟨rfl, rfl, rfl, bs, R, hlen, hm,
      fun m' hm' => hQ m' (by rwa [Sha384.Spec.hkdfExtractSha384_eq_hmacSha384])⟩)
      (fun ⟨_, ⟨⟩⟩ _ hm' => by t_wp_unfold; exact hm')

/-! ## 3. `tls13_derive_secret_sha384` & `tls13_derive_key_iv_aes256` -/

/-- Functional contract for `tls13_derive_secret_sha384`. -/
@[expose] public def tls13DeriveSecret384Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, secret, label, label_len, thash, thash_len, ()) m Q _ =>
    if label_len.toNat ≤ 249 ∧ thash_len.toNat ≤ 255 then
      ∃ (secBs lblBs thBs : List UInt8) (R : Mem 64 → Prop),
        secBs.length = 48 ∧ label_len.toNat = lblBs.length ∧ thash_len.toNat = thBs.length ∧
        (region out_ws tls13DeriveSecret384WorkBytes ⋆
          Eq (secBs.At secret) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R) m ∧
        ∀ m', (Eq ((deriveSecret .sha384 secBs lblBs thBs).At out_ws) ⋆
          region (out_ws + 48#64) (tls13DeriveSecret384WorkBytes - 48) ⋆
          Eq (secBs.At secret) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem split520 (p : BitVec 64) {encLen : Nat} (hle : encLen ≤ 520) :
    region p 520 = (region p encLen ⋆ region (p + BitVec.ofNat 64 encLen) (520 - encLen)) := by
  have h := region_split (a := p) (n1 := encLen) (n2 := 520 - encLen) (by omega)
  rwa [show encLen + (520 - encLen) = 520 by omega] at h

public theorem tls13DeriveSecret384_wp {Γ : Env}
    (hEnc : Γ.Has "tls13_encode_hkdf_label" tls13EncodeHkdfLabelSpec)
    (hExp : Γ.Has "hkdf_expand_sha384" Sha384.hkdfExpandSha384Spec)
    (hZero : Γ.Has "sha384_memzero" Sha384.sha384MemzeroSpec) :
    ∀ xs m Q X, tls13DeriveSecret384Spec xs m Q X →
      Func.wp Γ tls13DeriveSecret384Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (secret : BitVec 64), (label : BitVec 64),
    (label_len : BitVec 64), (thash : BitVec 64), (thash_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13DeriveSecret384Fn, tls13DeriveSecretBody, callHkdfExpandK,
    callHashMemzeroK]; t_wp_unfold; dsimp only [tls13DeriveSecret384Spec] at hspec
  by_cases hok : label_len.toNat ≤ 249 ∧ thash_len.toNat ≤ 255
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨secBs, lblBs, thBs, R, hsecLen, hllen, htlen, hm, hQ⟩
    let encLen := 10 + lblBs.length + thBs.length
    have hencLe : encLen ≤ 520 := by dsimp [encLen]; omega
    rw [show region out_ws tls13DeriveSecret384WorkBytes =
        (region out_ws 1408 ⋆ region (out_ws + 1408#64) encLen ⋆
          region (out_ws + 1408#64 + BitVec.ofNat 64 encLen) (520 - encLen)) by
      change region out_ws (1408 + 520) = _
      rw [region_split (by decide), split520 _ hencLe]; simp only [sep_assoc]] at hm
    let enc := CbsCbb.encodeHkdfLabel 48 lblBs thBs
    have hencL : enc.length = encLen := encodeHkdfLabel_length 48 lblBs thBs
    let Renc := region out_ws 1408 ⋆
      region (out_ws + 1408#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆ Eq (secBs.At secret) ⋆ R
    refine Sha384.wp_call_has hEnc (fun (r, ()) m1 => r = BitVec.ofNat 64 encLen ∧
        (Eq (enc.At (out_ws + 1408#64)) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ Renc) m1)
      (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
          rw [ite_eq_left ⟨by decide, hok.1, hok.2⟩]
          exact ⟨lblBs, thBs, Renc, hllen, htlen,
            by dsimp only [Renc, encLen] at hm ⊢; exact sep_ac hm, fun _ h => ⟨rfl, h⟩⟩)
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
    subst hr; dsimp only [Renc] at hm1; t_wp_unfold
    refine ⟨fun _ => ?_, fun hz => by
      have := (bv_eq_zero_iff (by dsimp [encLen]; omega)).mp hz; dsimp [encLen] at this; omega⟩
    have hencToNat : (BitVec.ofNat 64 encLen).toNat = encLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [encLen]; omega)]
    let Rexp := region (out_ws + 1408#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆
      Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R
    refine Sha384.wp_call_has hExp (fun (ok, ()) m2 => ok = 1#64 ∧
        (Eq ((deriveSecret .sha384 secBs lblBs thBs).At out_ws) ⋆
          Eq ((List.replicate Sha384.hkdfExpandWorkBytes384 0).At (out_ws + 48#64)) ⋆
          Eq (secBs.At secret) ⋆ Eq (enc.At (out_ws + 1408#64)) ⋆ Rexp) m2)
      (by dsimp only [Sha384.hkdfExpandSha384Spec, vals, Arg.val]
          rw [ite_eq_left ⟨by decide, by decide, by decide,
            by rw [hencToNat]; dsimp [Sha512.maxMsgBytes, encLen]; omega⟩]
          exact ⟨secBs, enc, Rexp, hsecLen, hencL.trans hencToNat.symm,
            by dsimp only [Rexp, bytes]
               rw [show (48#64 : BitVec 64).toNat + Sha384.hkdfExpandWorkBytes384 = 1408 from rfl]
               have hEq : (region out_ws 1408 ⋆ Eq (secBs.At secret) ⋆
                   Eq (enc.At (out_ws + 1408#64)) ⋆
                   (region (out_ws + 1408#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆
                    Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R)) =
                   (Eq (enc.At (out_ws + 1408#64)) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆
                   (region out_ws 1408 ⋆
                    region (out_ws + 1408#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆
                    Eq (secBs.At secret) ⋆ R)) := by ac_rfl
               rw [hEq]; exact hm1,
            fun _ h => ⟨rfl, by dsimp only [bytes] at h; exact h⟩⟩)
      fun ⟨ok, ⟨⟩⟩ m2 ⟨hok1, hm2⟩ => ?_
    subst hok1; dsimp only [Rexp] at hm2
    have hm2Z : (region (out_ws + 1408#64) encLen ⋆
        (Eq ((deriveSecret .sha384 secBs lblBs thBs).At out_ws) ⋆
         Eq ((List.replicate Sha384.hkdfExpandWorkBytes384 0).At (out_ws + 48#64)) ⋆
         region (out_ws + 1408#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆
         Eq (secBs.At secret) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R)) m2 :=
      sep_mono (bytes_to_reg hencL) (sep_ac hm2)
    refine stepMemzero384Arg_wp hZero hencToNat hm2Z fun m3 hm3 => ?_; t_wp_unfold
    have hm3' : (region (out_ws + 48#64) (tls13DeriveSecret384WorkBytes - 48) ⋆
        (Eq ((deriveSecret .sha384 secBs lblBs thBs).At out_ws) ⋆
         Eq (secBs.At secret) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R)) m3 := by
      rw [show region (out_ws + 48#64) (tls13DeriveSecret384WorkBytes - 48) =
          (region (out_ws + 48#64) 1360 ⋆ region (out_ws + 1408#64) encLen ⋆
           region (out_ws + 1408#64 + BitVec.ofNat 64 encLen) (520 - encLen)) by
        change region (out_ws + 48#64) (1360 + 520) = _
        rw [region_split (by decide), show out_ws + 48#64 + 1360#64 = out_ws + 1408#64 by
            rw [BitVec.add_assoc]; rfl,
          split520 _ hencLe]; simp only [sep_assoc]]
      exact sep_mono (sep_mono2 (sep_mono2 rep0_to_reg rep0_to_reg) (fun _ h => h)) (sep_ac hm3)
    exact hQ m3 (sep_ac hm3')
  · rw [ite_eq_right hok] at hspec
    refine Sha384.wp_call_has hEnc (fun (r, ()) m1 => r = 0#64 ∧ m1 = m)
      (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
          rw [ite_eq_right (fun h => hok ⟨h.2.1, h.2.2⟩)]; exact ⟨rfl, rfl⟩)
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr0, hm1⟩ => by
        subst hr0 hm1; t_wp_unfold; exact ⟨fun hne => absurd rfl hne, fun _ => hspec⟩

/-- Functional contract for `tls13_derive_key_iv_aes256`. -/
@[expose] public def tls13DeriveKeyIv384Spec : Spec [i64, i64] [i64] :=
  fun (out_ws, traffic, ()) m Q _ =>
    ∃ (trBs : List UInt8) (R : Mem 64 → Prop), trBs.length = 48 ∧
      (region out_ws tls13DeriveKeyIv384WorkBytes ⋆ Eq (trBs.At traffic) ⋆ R) m ∧
      let tk := deriveTrafficKeys .aes256GcmSha384 trBs
      ∀ m', (Eq ((tk.key ++ tk.iv).At out_ws) ⋆
        region (out_ws + 44#64) (tls13DeriveKeyIv384WorkBytes - 44) ⋆
        Eq (trBs.At traffic) ⋆ R) m' → Q (1#64, ()) m'

public theorem tls13DeriveKeyIv384_wp {Γ : Env}
    (hEnc : Γ.Has "tls13_encode_hkdf_label" tls13EncodeHkdfLabelSpec)
    (hExp : Γ.Has "hkdf_expand_sha384" Sha384.hkdfExpandSha384Spec)
    (hZero : Γ.Has "sha384_memzero" Sha384.sha384MemzeroSpec) :
    ∀ xs m Q X, tls13DeriveKeyIv384Spec xs m Q X →
      Func.wp Γ tls13DeriveKeyIv384Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (traffic : BitVec 64), ⟨⟩⟩ m Q X ⟨trBs, R, htrLen, hm, hQ⟩
  dsimp only [Func.wp, tls13DeriveKeyIv384Fn, tls13DeriveKeyIvBody, callHkdfExpandK,
    callHashMemzeroK]; t_wp_unfold
  obtain ⟨lbl_buf, hlblDef⟩ : ∃ x, x = out_ws + 1408#64 := ⟨_, rfl⟩
  obtain ⟨str_buf, hstrDef⟩ : ∃ x, x = lbl_buf + 32#64 := ⟨_, rfl⟩
  rw [show region out_ws tls13DeriveKeyIv384WorkBytes =
      (region out_ws 1408 ⋆ region lbl_buf 32 ⋆ region str_buf 8) by
    rw [show tls13DeriveKeyIv384WorkBytes = 1408 + (32 + 8) from rfl,
      region_split (by decide), region_split (by decide), hstrDef, hlblDef]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]] at hm
  have hlbl13 : region lbl_buf 32 = (region lbl_buf 13 ⋆ region (lbl_buf + 13#64) 19) :=
    region_split (a := lbl_buf) (n1 := 13) (n2 := 19) (by decide)
  have hstr35 : region str_buf 8 = (region str_buf 3 ⋆ region (str_buf + 3#64) 5) :=
    region_split (a := str_buf) (n1 := 3) (n2 := 5) (by decide)
  have hlkLen : labelKey.length = 3 := by decide
  have hliLen : labelIv.length = 2 := by decide
  rw [show out_ws + 1408#64 = lbl_buf from hlblDef.symm,
    show lbl_buf + (32 : BitVec 64) = str_buf from hstrDef.symm]
  rw [hstr35] at hm
  refine storeBytesAtK_wp 0 labelKey
    (R := region out_ws 1408 ⋆ region lbl_buf 32 ⋆ region (str_buf + 3#64) 5 ⋆
      Eq (trBs.At traffic) ⋆ R) (by rw [hlkLen]; decide)
    (by rw [hlkLen, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact sep_ac hm)
    fun m1 hm1 => ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hlbl13] at hm1
  let encK := CbsCbb.encodeHkdfLabel 32 labelKey []
  have hencKL : encK.length = 13 := by rw [encodeHkdfLabel_length, hlkLen]; rfl
  let R1 := region out_ws 1408 ⋆ region (lbl_buf + 13#64) 19 ⋆ region (str_buf + 3#64) 5 ⋆
    Eq (trBs.At traffic) ⋆ R
  refine Sha384.wp_call_has hEnc (fun (r, ()) m2 => r = 13#64 ∧
      (Eq (encK.At lbl_buf) ⋆ Eq (labelKey.At str_buf) ⋆ Eq (([] : List UInt8).At str_buf) ⋆ R1) m2)
    (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]; rw [ite_eq_left (by decide)]
        refine ⟨labelKey, [], R1, hlkLen.symm, rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
        rw [← eq_nil_At str_buf, hlkLen]; dsimp only [R1]; exact sep_ac hm1)
    fun ⟨r, ⟨⟩⟩ m2 ⟨hr13, hm2⟩ => ?_
  subst hr13; dsimp only [R1] at hm2
  rw [← eq_nil_At str_buf, region_split (a := out_ws) (n1 := 1392) (n2 := 16) (by decide)] at hm2
  let tk := deriveTrafficKeys .aes256GcmSha384 trBs
  let R2 := region (out_ws + 1392#64) 16 ⋆ region (lbl_buf + 13#64) 19 ⋆
    Eq (labelKey.At str_buf) ⋆ region (str_buf + 3#64) 5 ⋆ R
  refine Sha384.wp_call_has hExp (fun (ok1, ()) m3 => ok1 = 1#64 ∧
      (Eq (tk.key.At out_ws) ⋆ Eq ((List.replicate 1360 0).At (out_ws + 32#64)) ⋆
        Eq (trBs.At traffic) ⋆ Eq (encK.At lbl_buf) ⋆ R2) m3)
    (by dsimp only [Sha384.hkdfExpandSha384Spec, vals, Arg.val]; rw [ite_eq_left (by decide)]
        exact ⟨trBs, encK, R2, htrLen, by rw [hencKL]; rfl,
          by dsimp only [R2, bytes]; exact sep_ac hm2,
          fun _ h => ⟨rfl, by dsimp only [bytes] at h; exact h⟩⟩)
    fun ⟨ok1, ⟨⟩⟩ m3 ⟨hok1, hm3⟩ => ?_
  subst hok1; dsimp only [R2] at hm3
  let R3a := Eq (tk.key.At out_ws) ⋆ Eq ((List.replicate 1360 0).At (out_ws + 32#64)) ⋆
    Eq (trBs.At traffic) ⋆ region (out_ws + 1392#64) 16 ⋆ R
  have hm3S : (region str_buf 8 ⋆ (Eq (encK.At lbl_buf) ⋆
      region (lbl_buf + 13#64) 19 ⋆ R3a)) m3 := by
    rw [hstr35]; dsimp only [R3a]
    exact sep_mono (sep_mono2 (bytes_to_reg hlkLen) (fun _ h => h)) (sep_ac hm3)
  rw [region_split (a := str_buf) (n1 := 2) (n2 := 6) (by decide)] at hm3S
  refine storeBytesAtK_wp 0 labelIv
    (R := region (str_buf + 2#64) 6 ⋆ Eq (encK.At lbl_buf) ⋆ region (lbl_buf + 13#64) 19 ⋆ R3a)
    (by rw [hliLen]; decide)
    (by rw [hliLen, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact sep_ac hm3S)
    fun m4 hm4 => ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm4
  have hm4L32 : (region lbl_buf 32 ⋆ (Eq (labelIv.At str_buf) ⋆
      region (str_buf + 2#64) 6 ⋆ R3a)) m4 := by
    rw [hlbl13]; exact sep_mono (sep_mono2 (bytes_to_reg hencKL) (fun _ h => h)) (sep_ac hm4)
  rw [region_split (a := lbl_buf) (n1 := 12) (n2 := 20) (by decide)] at hm4L32
  let encI := CbsCbb.encodeHkdfLabel 12 labelIv []
  have hencIL : encI.length = 12 := by rw [encodeHkdfLabel_length, hliLen]; rfl
  let R3 := region (lbl_buf + 12#64) 20 ⋆ region (str_buf + 2#64) 6 ⋆ R3a
  refine Sha384.wp_call_has hEnc (fun (r, ()) m5 => r = 12#64 ∧
      (Eq (encI.At lbl_buf) ⋆ Eq (labelIv.At str_buf) ⋆ Eq (([] : List UInt8).At str_buf) ⋆ R3) m5)
    (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]; rw [ite_eq_left (by decide)]
        refine ⟨labelIv, [], R3, hliLen.symm, rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
        rw [← eq_nil_At str_buf, hliLen]; dsimp only [R3]; exact sep_ac hm4L32)
    fun ⟨r, ⟨⟩⟩ m5 ⟨hr12, hm5⟩ => ?_
  subst hr12; dsimp only [R3] at hm5; rw [← eq_nil_At str_buf] at hm5
  let R4a := Eq (labelIv.At str_buf) ⋆ region (lbl_buf + 12#64) 20 ⋆
    region (str_buf + 2#64) 6 ⋆ Eq (tk.key.At out_ws) ⋆ R
  have hm5W1376 : (region (out_ws + 32#64) 1376 ⋆
      (Eq (encI.At lbl_buf) ⋆ Eq (trBs.At traffic) ⋆ R4a)) m5 := by
    rw [rpeel 32 1360 1392 16 rfl rfl (by decide)]; dsimp only [R3a] at hm5; dsimp only [R4a]
    exact sep_mono (sep_mono2 rep0_to_reg (fun _ h => h)) (sep_ac hm5)
  rw [rpeel 32 1372 1404 4 rfl rfl (by decide)] at hm5W1376
  let R4 := region (out_ws + 1404#64) 4 ⋆ R4a
  refine Sha384.wp_call_has hExp (fun (ok2, ()) m6 => ok2 = 1#64 ∧
      (Eq (tk.iv.At (out_ws + 32#64)) ⋆ Eq ((List.replicate 1360 0).At (out_ws + 32#64 + 12#64)) ⋆
        Eq (trBs.At traffic) ⋆ Eq (encI.At lbl_buf) ⋆ R4) m6)
    (by dsimp only [Sha384.hkdfExpandSha384Spec, vals, Arg.val]; rw [ite_eq_left (by decide)]
        exact ⟨trBs, encI, R4, htrLen, by rw [hencIL]; rfl,
          by dsimp only [R4, bytes]; exact sep_ac hm5W1376,
          fun _ h => ⟨rfl, by dsimp only [bytes] at h; exact h⟩⟩)
    fun ⟨ok2, ⟨⟩⟩ m6 ⟨hok2, hm6⟩ => ?_
  subst hok2; dsimp only [R4, R4a] at hm6
  have hm6Z40 : (region lbl_buf 40 ⋆ (Eq (tk.iv.At (out_ws + 32#64)) ⋆
      Eq ((List.replicate 1360 0).At (out_ws + 32#64 + 12#64)) ⋆ Eq (trBs.At traffic) ⋆
      region (out_ws + 1404#64) 4 ⋆ Eq (tk.key.At out_ws) ⋆ R)) m6 := by
    rw [show region lbl_buf 40 = (region lbl_buf 12 ⋆ region (lbl_buf + 12#64) 20 ⋆
        region str_buf 2 ⋆ region (str_buf + 2#64) 6) by
      rw [show (40 : Nat) = 12 + (20 + (2 + 6)) from rfl, region_split (by decide),
        region_split (by decide), region_split (by decide), hstrDef]
      simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]]
    exact sep_mono (sep_mono2 (sep_mono2 (sep_mono2 (bytes_to_reg hencIL)
      (fun _ h => h)) (bytes_to_reg hliLen)) (fun _ h => h)) (sep_ac hm6)
  refine stepMemzero384Arg_wp hZero (n := 40) rfl hm6Z40 fun m7 hm7 => ?_
  t_wp_unfold; rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]
  have hlen := deriveTrafficKeys_lengths .aes256GcmSha384 trBs
  dsimp only [Tls13Cipher.keyLen, Tls13Cipher.ivLen] at hlen
  have hm7' : (region (out_ws + 44#64) (tls13DeriveKeyIv384WorkBytes - 44) ⋆
      (Eq ((tk.key ++ tk.iv).At out_ws) ⋆ Eq (trBs.At traffic) ⋆ R)) m7 := by
    rw [show region (out_ws + 44#64) (tls13DeriveKeyIv384WorkBytes - 44) =
        (region (out_ws + 32#64 + 12#64) 1360 ⋆ region (out_ws + 1404#64) 4 ⋆
         region lbl_buf 40) by
      rw [show tls13DeriveKeyIv384WorkBytes - 44 = 1360 + (4 + 40) from rfl,
        region_split (by decide), region_split (by decide), hlblDef]
      simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc],
      ← eq_append_off hlen.1 (by rw [hlen.1, hlen.2]; decide)]
    exact sep_mono (sep_mono2 (sep_mono2 rep0_to_reg (fun _ h => h)) rep0_to_reg) (sep_ac hm7)
  exact hQ m7 (sep_ac hm7')

/-! ## 4. `tls13_key_schedule_sha384` Combinators, WP, & `tls13KeySched384Mod_ok` -/

/-- Exact 520-byte serialized output of `tls13_key_schedule_sha384` (`out_ws[0..520)`). -/
@[expose] public def tls13KeySched384Out (ecdhe32 chSh48 chSf48 : List UInt8) : List UInt8 :=
  let ks := computeKeySchedule .aes256GcmSha384 none ecdhe32 chSh48 chSf48
  ks.earlySecret ++ ks.derivedEarly ++ ks.handshakeSecret ++
  ks.clientHsTraffic ++ ks.serverHsTraffic ++ ks.derivedHs ++ ks.masterSecret ++
  ks.clientAppTraffic ++ ks.serverAppTraffic ++
  (ks.clientAppKeys.key ++ ks.clientAppKeys.iv) ++ (ks.serverAppKeys.key ++ ks.serverAppKeys.iv)

public theorem tls13KeySched384Out_length (ecdhe32 chSh48 chSf48 : List UInt8) :
    (tls13KeySched384Out ecdhe32 chSh48 chSf48).length = 520 := by
  rcases computeKeySchedule_lengths .aes256GcmSha384 none ecdhe32 chSh48 chSf48 with
    ⟨h0, h1, h2, h3, h4, _, _, _, _, _, _, h9, h10, h11, h12, h13k, h13i, h14k, h14i⟩
  dsimp only [tls13KeySched384Out]
  simp only [List.length_append, h0, h1, h2, h3, h4, h9, h10, h11, h12, h13k, h13i, h14k, h14i]
  rfl

private theorem split_tmp2384_ext (tmpWork : BitVec 64) :
    region tmpWork 2384 = (region tmpWork 48 ⋆ region (tmpWork + 48#64) Sha384.hmacSha384WorkBytes ⋆
      region (tmpWork + 1200#64) 1184) := by
  rw [show (2384 : Nat) = 48 + (1152 + 1184) from rfl, region_split (by decide),
    region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; ac_rfl

private theorem collapse_tmp2384_ext {tmpWork : BitVec 64} {prkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : prkBs.length = 48)
    (hm : ((Eq (prkBs.At tmpWork) ⋆
      Eq ((List.replicate Sha384.hmacSha384WorkBytes 0).At (tmpWork + 48#64)) ⋆
      region (tmpWork + 1200#64) 1184) ⋆ R) m) : (region tmpWork 2384 ⋆ R) m := by
  rw [split_tmp2384_ext tmpWork]
  exact sep_mono (sep_mono2 (sep_mono2 (bytes_to_reg hp) rep0_to_reg) (fun _ h => h)) hm

private theorem extractSlotK384_core_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : Γ.Has "hkdf_extract_sha384" hkdfExtract384AliasSpec)
    (hCopy : Γ.Has "sha384_copy_bytes" Sha384.sha384CopyBytesSpec)
    {outBase tmpWork salt ikm : BitVec 64} {outOff ikmLen : Nat} {prkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hprkLen : prkBs.length = 48)
    (hCall : ∀ R1, (region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region tmpWork 48 ⋆
        region (tmpWork + 48#64) Sha384.hmacSha384WorkBytes ⋆
        region (tmpWork + 1200#64) 1184 ⋆ R) m →
      R1 = (region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region (tmpWork + 1200#64) 1184 ⋆ R) →
      hkdfExtract384AliasSpec (tmpWork, salt, 48#64, ikm, BitVec.ofNat 64 ikmLen,
          tmpWork + 48#64, ()) m
        (fun (r, ()) m1 => r = 1#64 ∧ (Eq (prkBs.At tmpWork) ⋆
          Eq ((List.replicate Sha384.hmacSha384WorkBytes 0).At (tmpWork + 48#64)) ⋆ R1) m1) X)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region tmpWork 2384 ⋆ R) m)
    (hk : ∀ m', (Eq (prkBs.At (outBase + BitVec.ofNat 64 outOff)) ⋆ region tmpWork 2384 ⋆ R) m' →
      wp Γ Q X (k 1#64) m') :
    wp Γ Q X (extractSlotK true outBase tmpWork salt ikm 1#64 outOff ikmLen k) m := by
  unfold extractSlotK callHkdfExtractK callHashCopyK; t_wp_unfold
  rw [split_tmp2384_ext tmpWork] at hm
  let R1 := region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region (tmpWork + 1200#64) 1184 ⋆ R
  refine HmacHkdf.stepCall (fun (r, ()) m1 => r = 1#64 ∧ (Eq (prkBs.At tmpWork) ⋆
      Eq ((List.replicate Sha384.hmacSha384WorkBytes 0).At (tmpWork + 48#64)) ⋆ R1) m1)
    (hExt _ m _ X (hCall R1 (sep_ac hm) rfl)) fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
  subst hr; dsimp only [R1] at hm1; t_wp_unfold
  let Rcp := Eq ((List.replicate Sha384.hmacSha384WorkBytes 0).At (tmpWork + 48#64)) ⋆
    region (tmpWork + 1200#64) 1184 ⋆ R
  refine stepCopy384Arg_wp hCopy (n := 48) (R := Rcp) rfl (by rw [hprkLen]; exact Nat.le_refl _)
    (by rw [hprkLen]; decide) (by dsimp only [Rcp]; exact sep_ac hm1) fun m2 hm2 => ?_
  rw [List.take_of_length_le (by rw [hprkLen]; exact Nat.le_refl _)] at hm2
  t_wp_unfold; rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]; dsimp only [Rcp] at hm2
  exact hk m2 (sep_ac (collapse_tmp2384_ext (tmpWork := tmpWork)
    (R := Eq (prkBs.At (outBase + BitVec.ofNat 64 outOff)) ⋆ R) hprkLen (sep_ac hm2)))

private theorem extractSlotK384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : Γ.Has "hkdf_extract_sha384" hkdfExtract384AliasSpec)
    (hCopy : Γ.Has "sha384_copy_bytes" Sha384.sha384CopyBytesSpec)
    {outBase tmpWork salt ikm : BitVec 64} {outOff ikmLen : Nat} {sbs ibs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hsLen : sbs.length = 48) (hiLen : ibs.length = ikmLen) (hiLe : ikmLen ≤ 64)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region tmpWork 2384 ⋆
      Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) m)
    (hk : ∀ m', (Eq ((Sha384.Spec.hkdfExtractSha384 sbs ibs).At (outBase + BitVec.ofNat 64 outOff))
      ⋆ region tmpWork 2384 ⋆ Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) m' →
      wp Γ Q X (k 1#64) m') :
    wp Γ Q X (extractSlotK true outBase tmpWork salt ikm 1#64 outOff ikmLen k) m :=
  extractSlotK384_core_wp (R := Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R)
    hExt hCopy (Sha384.Spec.hkdfExtractSha384_length sbs ibs)
    (fun R1 hm1 hR1 => Or.inl (by
      have hiBv : (BitVec.ofNat 64 ikmLen).toNat = ikmLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only [Sha384.hkdfExtractSha384Spec]
      rw [ite_eq_left ⟨by decide, by rw [hiBv]; dsimp [Sha512.maxMsgBytes]; omega⟩]
      let Rext := region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region (tmpWork + 1200#64) 1184 ⋆ R
      exact ⟨sbs, ibs, Rext, hsLen, hiLen.trans hiBv.symm,
        by dsimp only [Rext, bytes]; exact sep_ac hm1,
        fun _ h => ⟨rfl, by rw [hR1]; dsimp only [Rext, bytes] at h; exact sep_ac h⟩⟩))
    (sep_ac hm) (fun m' hm' => hk m' (sep_ac hm'))

private theorem extractSlotK384_alias_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : Γ.Has "hkdf_extract_sha384" hkdfExtract384AliasSpec)
    (hCopy : Γ.Has "sha384_copy_bytes" Sha384.sha384CopyBytesSpec)
    {outBase tmpWork buf : BitVec 64} {outOff : Nat} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs} (hLen : bs.length = 48)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region tmpWork 2384 ⋆
      Eq (bs.At buf) ⋆ R) m)
    (hk : ∀ m', (Eq ((Sha384.Spec.hkdfExtractSha384 bs bs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
      region tmpWork 2384 ⋆ Eq (bs.At buf) ⋆ R) m' → wp Γ Q X (k 1#64) m') :
    wp Γ Q X (extractSlotK true outBase tmpWork buf buf 1#64 outOff 48 k) m :=
  extractSlotK384_core_wp (R := Eq (bs.At buf) ⋆ R)
    hExt hCopy (Sha384.Spec.hkdfExtractSha384_length bs bs)
    (fun R1 hm1 hR1 => Or.inr (by
      let Rext := region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region (tmpWork + 1200#64) 1184 ⋆ R
      exact ⟨rfl, rfl, rfl, bs, Rext, hLen, by dsimp only [Rext, bytes]; exact sep_ac hm1,
        fun _ h => ⟨rfl, by rw [hR1]; dsimp only [Rext, bytes] at h; exact sep_ac h⟩⟩))
    (sep_ac hm) (fun m' hm' => hk m' (sep_ac hm'))

private theorem deriveSecretSlotK384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDer : Γ.Has "tls13_derive_secret_sha384" tls13DeriveSecret384Spec)
    (hCopy : Γ.Has "sha384_copy_bytes" Sha384.sha384CopyBytesSpec)
    {outBase tmpWork lblStr secret thash : BitVec 64} {outOff thashLen : Nat}
    {label secBs thBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hLblLe : label.length ≤ 64) (hSecLen : secBs.length = 48)
    (hThLen : thBs.length = thashLen) (hThLe : thashLen ≤ 255)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region tmpWork 2384 ⋆
      region lblStr 64 ⋆ Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((deriveSecret .sha384 secBs label thBs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        region tmpWork 2384 ⋆ region lblStr 64 ⋆ Eq (secBs.At secret) ⋆
        Eq (thBs.At thash) ⋆ R) m' → wp Γ Q X (k 1#64) m') :
    wp Γ Q X (deriveSecretSlotK true outBase tmpWork lblStr secret thash 1#64
      outOff label thashLen k) m := by
  unfold deriveSecretSlotK callDeriveSecretK callHashCopyK
  have hspLbl : region lblStr 64 = (region lblStr label.length ⋆
      region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length)) := by
    have h := region_split (a := lblStr) (n1 := label.length) (n2 := 64 - label.length) (by omega)
    rwa [show label.length + (64 - label.length) = 64 by omega] at h
  rw [hspLbl, region_split (a := tmpWork) (n1 := 1928) (n2 := 456) (by decide)] at hm
  refine storeBytesAtK_wp 0 label
    (R := region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length) ⋆
      region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region tmpWork tls13DeriveSecret384WorkBytes ⋆
      region (tmpWork + 1928#64) 456 ⋆ Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R) (by omega)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact sep_ac hm)
    fun m1 hm1 => ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm1; t_wp_unfold
  let R1 := region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length) ⋆
    region (outBase + BitVec.ofNat 64 outOff) 48 ⋆ region (tmpWork + 1928#64) 456 ⋆ R
  refine Sha384.wp_call_has hDer (fun (r, ()) m2 => r = 1#64 ∧
      (Eq ((deriveSecret .sha384 secBs label thBs).At tmpWork) ⋆
        region (tmpWork + 48#64) (tls13DeriveSecret384WorkBytes - 48) ⋆
        Eq (secBs.At secret) ⋆ Eq (label.At lblStr) ⋆ Eq (thBs.At thash) ⋆ R1) m2)
    (by dsimp only [tls13DeriveSecret384Spec, vals, Arg.val]
        have hlBv : (BitVec.ofNat 64 label.length).toNat = label.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have htBv : (BitVec.ofNat 64 thashLen).toNat = thashLen := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left ⟨by omega, by omega⟩]
        exact ⟨secBs, label, thBs, R1, hSecLen, hlBv, htBv.trans hThLen.symm,
          by dsimp only [R1]; exact sep_ac hm1, fun _ h => ⟨rfl, h⟩⟩)
    fun ⟨r, ⟨⟩⟩ m2 ⟨hr, hm2⟩ => ?_
  subst hr; dsimp only [R1] at hm2; t_wp_unfold
  have hdsLen : (deriveSecret .sha384 secBs label thBs).length = 48 :=
    deriveSecret_length .sha384 secBs label thBs
  let Rcp := region (tmpWork + 48#64) (tls13DeriveSecret384WorkBytes - 48) ⋆
    Eq (secBs.At secret) ⋆ Eq (label.At lblStr) ⋆ Eq (thBs.At thash) ⋆
    region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length) ⋆
    region (tmpWork + 1928#64) 456 ⋆ R
  refine stepCopy384Arg_wp hCopy (n := 48) (R := Rcp) rfl (by rw [hdsLen]; exact Nat.le_refl _)
    (by rw [hdsLen]; decide) (by dsimp only [Rcp]; exact sep_ac hm2) fun m3 hm3 => ?_
  dsimp only [Rcp] at hm3
  rw [List.take_of_length_le (by rw [hdsLen]; exact Nat.le_refl _)] at hm3
  t_wp_unfold; rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]
  have hm3' : ((region tmpWork 2384 ⋆ region lblStr 64) ⋆
      (Eq ((deriveSecret .sha384 secBs label thBs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R)) m3 := by
    rw [show region tmpWork 2384 =
        (region tmpWork 48 ⋆ region (tmpWork + 48#64) 1880 ⋆ region (tmpWork + 1928#64) 456) by
      rw [show (2384 : Nat) = 48 + (1880 + 456) from rfl, region_split (by decide),
        region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; ac_rfl,
      hspLbl]
    exact sep_mono (sep_mono2
      (sep_mono2 (sep_mono2 (bytes_to_reg hdsLen) (fun _ h => h)) (fun _ h => h))
      (sep_mono2 (bytes_to_reg rfl) (fun _ h => h))) (sep_ac hm3)
  exact hk m3 (sep_ac hm3')

private theorem deriveKeyIvSlotK384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hKv : Γ.Has "tls13_derive_key_iv_aes256" tls13DeriveKeyIv384Spec)
    (hCopy : Γ.Has "sha384_copy_bytes" Sha384.sha384CopyBytesSpec)
    {outBase tmpWork : BitVec 64} {outOff trOff : Nat} {trBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs} (htrLen : trBs.length = 48)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 44 ⋆ region tmpWork 2384 ⋆
      Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R) m)
    (hk : let tk := deriveTrafficKeys .aes256GcmSha384 trBs
      ∀ m', (Eq ((tk.key ++ tk.iv).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        region tmpWork 2384 ⋆ Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R) m' →
        wp Γ Q X (k 1#64) m') :
    wp Γ Q X (deriveKeyIvSlotK true outBase tmpWork 1#64 outOff trOff k) m := by
  unfold deriveKeyIvSlotK callDeriveKeyIvK callHashCopyK; t_wp_unfold
  rw [region_split (a := tmpWork) (n1 := 1448) (n2 := 936) (by decide)] at hm
  let tk := deriveTrafficKeys .aes256GcmSha384 trBs
  have htkL : (tk.key ++ tk.iv).length = 44 := by
    have h := deriveTrafficKeys_lengths .aes256GcmSha384 trBs
    rw [List.length_append, h.1, h.2]; rfl
  let R1 := region (outBase + BitVec.ofNat 64 outOff) 44 ⋆ region (tmpWork + 1448#64) 936 ⋆ R
  refine Sha384.wp_call_has hKv (fun (r, ()) m1 => r = 1#64 ∧
      (Eq ((tk.key ++ tk.iv).At tmpWork) ⋆
        region (tmpWork + 44#64) (tls13DeriveKeyIv384WorkBytes - 44) ⋆
        Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R1) m1)
    ⟨trBs, R1, htrLen, by dsimp only [R1, vals, Arg.val]; exact sep_ac hm,
      fun _ h => ⟨rfl, h⟩⟩ fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
  subst hr; dsimp only [R1] at hm1; t_wp_unfold
  let Rcp := region (tmpWork + 44#64) (tls13DeriveKeyIv384WorkBytes - 44) ⋆
    Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ region (tmpWork + 1448#64) 936 ⋆ R
  refine stepCopy384Arg_wp hCopy (n := 44) (R := Rcp) rfl (by rw [htkL]; exact Nat.le_refl _)
    (by rw [htkL]; decide) (by dsimp only [Rcp]; exact sep_ac hm1) fun m2 hm2 => ?_
  dsimp only [Rcp] at hm2; rw [List.take_of_length_le (by rw [htkL]; exact Nat.le_refl _)] at hm2
  t_wp_unfold; rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]
  have hTmpRe : region tmpWork 2384 =
      (region tmpWork 44 ⋆ region (tmpWork + 44#64) 1404 ⋆ region (tmpWork + 1448#64) 936) := by
    rw [show (2384 : Nat) = 44 + (1404 + 936) from rfl, region_split (by decide),
      region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; ac_rfl
  have hm2' : (region tmpWork 2384 ⋆ (Eq ((tk.key ++ tk.iv).At (outBase + BitVec.ofNat 64 outOff)) ⋆
      Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R)) m2 := by
    rw [hTmpRe]; exact sep_mono (sep_mono2 (sep_mono2 (bytes_to_reg htkL) (fun _ h => h))
      (fun _ h => h)) (sep_ac hm2)
  exact hk m2 (sep_ac hm2')

/-- Functional contract for `tls13_key_schedule_sha384`. -/
@[expose] public def tls13KeySched384EntrySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out_ws, ecdhe32, ch_sh48, ch_sf48, ()) m Q _ =>
    ∃ (ecdheBs chShBs chSfBs : List UInt8) (R : Mem 64 → Prop),
      ecdheBs.length = 32 ∧ chShBs.length = 48 ∧ chSfBs.length = 48 ∧
      (region out_ws tls13KeySched384WorkBytes ⋆
        Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh48) ⋆ Eq (chSfBs.At ch_sf48) ⋆ R) m ∧
      ∀ m', (Eq ((tls13KeySched384Out ecdheBs chShBs chSfBs).At out_ws) ⋆
        Eq ((List.replicate 8 0).At (out_ws + 520#64)) ⋆
        Eq ((List.replicate 2544 0).At (out_ws + 528#64)) ⋆
        Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh48) ⋆ Eq (chSfBs.At ch_sf48) ⋆ R) m' →
        Q (1#64, ()) m'

public theorem tls13KeySched384Entry_wp {Γ : Env}
    (hZero : Γ.Has "sha384_memzero" Sha384.sha384MemzeroSpec)
    (hCopy : Γ.Has "sha384_copy_bytes" Sha384.sha384CopyBytesSpec)
    (hHash : Γ.Has "sha384_hash" Sha384.sha384HashSpec)
    (hExt : Γ.Has "hkdf_extract_sha384" hkdfExtract384AliasSpec)
    (hDer : Γ.Has "tls13_derive_secret_sha384" tls13DeriveSecret384Spec)
    (hKv : Γ.Has "tls13_derive_key_iv_aes256" tls13DeriveKeyIv384Spec) :
    ∀ xs m Q X, tls13KeySched384EntrySpec xs m Q X →
      Func.wp Γ tls13KeySched384EntryFn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (ecdhe32 : BitVec 64), (ch_sh48 : BitVec 64),
    (ch_sf48 : BitVec 64), ⟨⟩⟩ m Q X
    ⟨ecdheBs, chShBs, chSfBs, R, hecdheL, hchShL, hchSfL, hm, hQ⟩
  obtain ⟨ks, hksDef⟩ :
      ∃ x, x = computeKeySchedule .aes256GcmSha384 none ecdheBs chShBs chSfBs := ⟨_, rfl⟩
  let z48 : List UInt8 := List.replicate 48 0
  have hksEqs : Sha384.Spec.hkdfExtractSha384 z48 z48 = ks.earlySecret ∧
      deriveSecret .sha384 ks.earlySecret labelDerived Tls13Hash.sha384.emptyHash =
        ks.derivedEarly ∧
      Sha384.Spec.hkdfExtractSha384 ks.derivedEarly ecdheBs = ks.handshakeSecret ∧
      deriveSecret .sha384 ks.handshakeSecret labelClientHsTraffic chShBs = ks.clientHsTraffic ∧
      deriveSecret .sha384 ks.handshakeSecret labelServerHsTraffic chShBs = ks.serverHsTraffic ∧
      deriveSecret .sha384 ks.handshakeSecret labelDerived Tls13Hash.sha384.emptyHash =
        ks.derivedHs ∧ Sha384.Spec.hkdfExtractSha384 ks.derivedHs z48 = ks.masterSecret ∧
      deriveSecret .sha384 ks.masterSecret labelClientAppTraffic chSfBs = ks.clientAppTraffic ∧
      deriveSecret .sha384 ks.masterSecret labelServerAppTraffic chSfBs = ks.serverAppTraffic ∧
      deriveTrafficKeys .aes256GcmSha384 ks.clientAppTraffic = ks.clientAppKeys ∧
      deriveTrafficKeys .aes256GcmSha384 ks.serverAppTraffic = ks.serverAppKeys := by
    subst hksDef; dsimp only [z48, computeKeySchedule, Tls13Cipher.hash, Tls13Hash.digestLen,
      Option.getD, Tls13Hash.hkdfExtract, deriveSecret]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hksEqs with ⟨hks0, hks1, hks2, hks3, hks4, hks5, hks6, hks7, hks8, hks9, hks10⟩
  rcases hksDef ▸ computeKeySchedule_lengths .aes256GcmSha384 none ecdheBs chShBs chSfBs with
    ⟨hl0, hl1, hl2, hl3, hl4, _, _, _, _, _, _, hl9, hl10, hl11, hl12, hl13k, hl13i, hl14k, hl14i⟩
  dsimp only [Tls13Cipher.hash, Tls13Hash.digestLen, Tls13Cipher.keyLen, Tls13Cipher.ivLen]
    at hl0 hl1 hl2 hl3 hl4 hl9 hl10 hl11 hl12 hl13k hl13i hl14k hl14i
  obtain ⟨zero48, empty_h, lbl_str, tmp, hzDef, hehDef, hlsDef, htmpDef⟩ :
      ∃ a b c d, a = out_ws + 528#64 ∧ b = out_ws + 576#64 ∧ c = out_ws + 624#64 ∧
        d = out_ws + 688#64 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  let Rext := region (out_ws + 520#64) 8 ⋆ Eq (ecdheBs.At ecdhe32) ⋆
    Eq (chShBs.At ch_sh48) ⋆ Eq (chSfBs.At ch_sf48) ⋆ R
  rw [show region out_ws tls13KeySched384WorkBytes =
      (region out_ws 520 ⋆ region (out_ws + 520#64) 8 ⋆ region zero48 2544) by
    rw [show tls13KeySched384WorkBytes = 520 + (8 + 2544) from rfl, region_split (by decide),
      region_split (by decide), hzDef]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc],
    show region zero48 2544 =
      (region zero48 48 ⋆ region empty_h 48 ⋆ region lbl_str 64 ⋆ region tmp 2384) by
    rw [show (2544 : Nat) = 48 + (48 + (64 + 2384)) from rfl, region_split (by decide),
      region_split (by decide), region_split (by decide), hzDef, hehDef, hlsDef, htmpDef]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]] at hm
  have hmA : (region out_ws 520 ⋆ region zero48 48 ⋆ region empty_h 48 ⋆ region lbl_str 64 ⋆
      region tmp 2384 ⋆ Rext) m := by dsimp only [Rext]; exact sep_ac hm
  dsimp only [Func.wp, tls13KeySched384EntryFn]; t_wp_unfold
  rw [show out_ws + (528 : BitVec 64) = zero48 from hzDef.symm,
    show out_ws + (576 : BitVec 64) = empty_h from hehDef.symm,
    show out_ws + (624 : BitVec 64) = lbl_str from hlsDef.symm,
    show out_ws + (688 : BitVec 64) = tmp from htmpDef.symm]
  refine stepMemzero384Arg_wp hZero (n := 48) rfl
    (R := region out_ws 520 ⋆ region empty_h 48 ⋆ region lbl_str 64 ⋆ region tmp 2384 ⋆ Rext)
    (sep_ac hmA) fun m0 hm0 => ?_
  have hspTmpH : region tmp 2384 =
      (region tmp Sha384.sha384HashWorkBytes ⋆ region (tmp + 960#64) 1424) :=
    region_split (a := tmp) (n1 := 960) (n2 := 1424) (by decide)
  rw [hspTmpH] at hm0
  let Rh := region (tmp + 960#64) 1424 ⋆ Eq (z48.At zero48) ⋆ region out_ws 520 ⋆
    region lbl_str 64 ⋆ Rext
  refine Sha384.wp_call_has hHash (fun (ok0, ()) m1 => ok0 = 1#64 ∧
      (Eq (Tls13Hash.sha384.emptyHash.At empty_h) ⋆ Eq (([] : List UInt8).At zero48) ⋆
        Eq ((List.replicate Sha384.sha384HashWorkBytes 0).At tmp) ⋆ Rh) m1)
    (by dsimp only [Sha384.sha384HashSpec, vals, Arg.val]; rw [ite_eq_left (by decide)]
        refine ⟨[], Rh, rfl, ?_, fun _ h => ⟨rfl, by dsimp only [bytes] at h; exact h⟩⟩
        dsimp only [bytes]; rw [← eq_nil_At zero48]; dsimp only [Rh, z48]; exact sep_ac hm0)
    fun ⟨ok0, ⟨⟩⟩ m1 ⟨hok0, hm1⟩ => ?_
  subst hok0; dsimp only [Rh] at hm1; rw [← eq_nil_At zero48] at hm1
  have hm1M : (region tmp 2384 ⋆ (Eq (Tls13Hash.sha384.emptyHash.At empty_h) ⋆ Eq (z48.At zero48) ⋆
      region out_ws 520 ⋆ region lbl_str 64 ⋆ Rext)) m1 := by
    rw [hspTmpH]; exact sep_mono (sep_mono2 rep0_to_reg (fun _ h => h)) (sep_ac hm1)
  rw [show region out_ws 520 = region (out_ws + 0#64) 520 by simp,
    rpeel 0 48 48 472 rfl rfl (by decide)] at hm1M
  refine extractSlotK384_alias_wp hExt hCopy (outOff := 0) (bs := z48)
    (R := region (out_ws + 48#64) 472 ⋆ region lbl_str 64 ⋆
      Eq (Tls13Hash.sha384.emptyHash.At empty_h) ⋆ Rext)
    List.length_replicate (sep_ac hm1M) fun m2 hm2 => ?_
  rw [hks0, show out_ws + 0#64 = out_ws from BitVec.add_zero out_ws,
    rpeel 48 48 96 424 rfl rfl (by decide)] at hm2
  refine deriveSecretSlotK384_wp hDer hCopy (outOff := 48) (thashLen := 48)
    (R := region (out_ws + 96#64) 424 ⋆ Eq (z48.At zero48) ⋆ Rext)
    (by decide) hl0 (Tls13Hash.emptyHash_length .sha384) (by decide) (sep_ac hm2) fun m3 hm3 => ?_
  rw [hks1, rpeel 96 48 144 376 rfl rfl (by decide)] at hm3; t_wp_unfold
  rw [show out_ws + (48 : BitVec 64) = out_ws + 48#64 from rfl]
  let R_p1 := Eq ((ks.earlySecret ++ ks.derivedEarly).At out_ws) ⋆
    region (out_ws + 520#64) 8 ⋆ Eq (ecdheBs.At ecdhe32) ⋆ R
  refine extractSlotK384_wp hExt hCopy (outOff := 96) (ikmLen := 32) (sbs := ks.derivedEarly)
    (ibs := ecdheBs)
    (R := region (out_ws + 144#64) 376 ⋆ region lbl_str 64 ⋆ Eq (ks.earlySecret.At out_ws) ⋆
      Eq (Tls13Hash.sha384.emptyHash.At empty_h) ⋆ Eq (z48.At zero48) ⋆
      region (out_ws + 520#64) 8 ⋆ Eq (chShBs.At ch_sh48) ⋆ Eq (chSfBs.At ch_sf48) ⋆ R)
    hl1 hecdheL (by decide) (by dsimp only [Rext] at hm3; exact sep_ac hm3) fun m4 hm4 => ?_
  rw [hks2] at hm4
  have hm4P : (Eq (ks.handshakeSecret.At (out_ws + 96#64)) ⋆ region (out_ws + 144#64) 376 ⋆
      region tmp 2384 ⋆ region lbl_str 64 ⋆ Eq (Tls13Hash.sha384.emptyHash.At empty_h) ⋆
      Eq (z48.At zero48) ⋆ Eq (chShBs.At ch_sh48) ⋆ Eq (chSfBs.At ch_sf48) ⋆ R_p1) m4 := by
    dsimp only [R_p1]; rw [← eq_append_off hl0 (by rw [hl0, hl1]; decide)]; exact sep_ac hm4
  rw [rpeel 144 48 192 328 rfl rfl (by decide)] at hm4P; t_wp_unfold
  rw [show out_ws + (96 : BitVec 64) = out_ws + 96#64 from rfl]
  let R_sh := Eq (Tls13Hash.sha384.emptyHash.At empty_h) ⋆ Eq (z48.At zero48) ⋆
    Eq (chSfBs.At ch_sf48) ⋆ R_p1
  refine deriveSecretSlotK384_wp hDer hCopy (outOff := 144) (thashLen := 48)
    (R := region (out_ws + 192#64) 328 ⋆ R_sh) (by decide) hl2 hchShL (by decide)
    (by dsimp only [R_sh]; exact sep_ac hm4P) fun m5 hm5 => ?_
  rw [hks3, rpeel 192 48 240 280 rfl rfl (by decide)] at hm5
  refine deriveSecretSlotK384_wp hDer hCopy (outOff := 192) (thashLen := 48)
    (R := region (out_ws + 240#64) 280 ⋆ Eq (ks.clientHsTraffic.At (out_ws + 144#64)) ⋆ R_sh)
    (by decide) hl2 hchShL (by decide) (sep_ac hm5) fun m6 hm6 => ?_
  rw [hks4, rpeel 240 48 288 232 rfl rfl (by decide)] at hm6
  let R_dhs := region (out_ws + 288#64) 232 ⋆ Eq (ks.clientHsTraffic.At (out_ws + 144#64)) ⋆
    Eq (ks.serverHsTraffic.At (out_ws + 192#64)) ⋆ Eq (chShBs.At ch_sh48) ⋆
    Eq (z48.At zero48) ⋆ Eq (chSfBs.At ch_sf48) ⋆ R_p1
  refine deriveSecretSlotK384_wp hDer hCopy (outOff := 240) (thashLen := 48) (R := R_dhs)
    (by decide) hl2 (Tls13Hash.emptyHash_length .sha384) (by decide)
    (by dsimp only [R_dhs, R_sh] at hm6 ⊢; exact sep_ac hm6) fun m7 hm7 => ?_
  rw [hks5] at hm7; dsimp only [R_dhs] at hm7
  let pfx0_5 := ks.earlySecret ++ ks.derivedEarly ++ ks.handshakeSecret ++ ks.clientHsTraffic ++
    ks.serverHsTraffic ++ ks.derivedHs
  have hP0_5 : Eq (pfx0_5.At out_ws) = (Eq ((ks.earlySecret ++ ks.derivedEarly).At out_ws) ⋆
      Eq (ks.handshakeSecret.At (out_ws + 96#64)) ⋆ Eq (ks.clientHsTraffic.At (out_ws + 144#64)) ⋆
      Eq (ks.serverHsTraffic.At (out_ws + 192#64)) ⋆ Eq (ks.derivedHs.At (out_ws + 240#64))) :=
    eq_append5_off (n0 := 96) (n1 := 48) (n2 := 48) (n3 := 48) (n4 := 48)
      (by rw [List.length_append, hl0, hl1]) hl2 hl3 hl4 hl9 (by decide)
  let R_p2 := Eq ((ks.earlySecret ++ ks.derivedEarly).At out_ws) ⋆
    Eq (ks.handshakeSecret.At (out_ws + 96#64)) ⋆ Eq (ks.clientHsTraffic.At (out_ws + 144#64)) ⋆
    Eq (ks.serverHsTraffic.At (out_ws + 192#64)) ⋆ Eq (Tls13Hash.sha384.emptyHash.At empty_h) ⋆
    region (out_ws + 520#64) 8 ⋆ Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh48) ⋆ R
  have hm7P : (Eq (ks.derivedHs.At (out_ws + 240#64)) ⋆ region (out_ws + 288#64) 232 ⋆
      region tmp 2384 ⋆ region lbl_str 64 ⋆ Eq (z48.At zero48) ⋆ Eq (chSfBs.At ch_sf48) ⋆
      R_p2) m7 := by dsimp only [R_p2, R_p1] at hm7 ⊢; exact sep_ac hm7
  rw [rpeel 288 48 336 184 rfl rfl (by decide)] at hm7P; t_wp_unfold
  rw [show out_ws + (240 : BitVec 64) = out_ws + 240#64 from rfl]
  refine extractSlotK384_wp hExt hCopy (outOff := 288) (ikmLen := 48) (sbs := ks.derivedHs)
    (ibs := z48)
    (R := region (out_ws + 336#64) 184 ⋆ region lbl_str 64 ⋆ Eq (chSfBs.At ch_sf48) ⋆ R_p2)
    hl9 List.length_replicate (by decide) (sep_ac hm7P) fun m8 hm8 => ?_
  rw [hks6, rpeel 336 48 384 136 rfl rfl (by decide)] at hm8; t_wp_unfold
  rw [show out_ws + (288 : BitVec 64) = out_ws + 288#64 from rfl]
  let R_sf := Eq (pfx0_5.At out_ws) ⋆ Eq (z48.At zero48) ⋆
    Eq (Tls13Hash.sha384.emptyHash.At empty_h) ⋆ region (out_ws + 520#64) 8 ⋆
    Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh48) ⋆ R
  have hm8P : (region (out_ws + 336#64) 48 ⋆ region tmp 2384 ⋆ region lbl_str 64 ⋆
      Eq (ks.masterSecret.At (out_ws + 288#64)) ⋆ Eq (chSfBs.At ch_sf48) ⋆
      (region (out_ws + 384#64) 136 ⋆ R_sf)) m8 := by
    dsimp only [R_sf]; rw [hP0_5]; dsimp only [R_p2] at hm8; exact sep_ac hm8
  refine deriveSecretSlotK384_wp hDer hCopy (outOff := 336) (thashLen := 48)
    (R := region (out_ws + 384#64) 136 ⋆ R_sf) (by decide) hl10 hchSfL (by decide)
    hm8P fun m9 hm9 => ?_
  rw [hks7, rpeel 384 48 432 88 rfl rfl (by decide)] at hm9
  refine deriveSecretSlotK384_wp hDer hCopy (outOff := 384) (thashLen := 48)
    (R := region (out_ws + 432#64) 88 ⋆ Eq (ks.clientAppTraffic.At (out_ws + 336#64)) ⋆ R_sf)
    (by decide) hl10 hchSfL (by decide) (sep_ac hm9) fun m10 hm10 => ?_
  rw [hks8, rpeel 432 44 476 44 rfl rfl (by decide)] at hm10
  let R_kv := region lbl_str 64 ⋆ Eq (ks.masterSecret.At (out_ws + 288#64)) ⋆
    Eq (chSfBs.At ch_sf48) ⋆ R_sf
  refine deriveKeyIvSlotK384_wp hKv hCopy (outOff := 432) (trOff := 336)
    (R := region (out_ws + 476#64) 44 ⋆ Eq (ks.serverAppTraffic.At (out_ws + 384#64)) ⋆ R_kv)
    hl11 (by dsimp only [R_kv]; exact sep_ac hm10) fun m11 hm11 => ?_
  rw [hks9] at hm11
  refine deriveKeyIvSlotK384_wp hKv hCopy (outOff := 476) (trOff := 384)
    (R := Eq (ks.clientAppTraffic.At (out_ws + 336#64)) ⋆
      Eq ((ks.clientAppKeys.key ++ ks.clientAppKeys.iv).At (out_ws + 432#64)) ⋆ R_kv)
    hl12 (sep_ac hm11) fun m12 hm12 => ?_
  rw [hks10] at hm12; dsimp only [R_kv, R_sf] at hm12; t_wp_unfold
  let sfx6_10 := ks.masterSecret ++ ks.clientAppTraffic ++ ks.serverAppTraffic ++
    (ks.clientAppKeys.key ++ ks.clientAppKeys.iv) ++ (ks.serverAppKeys.key ++ ks.serverAppKeys.iv)
  have hS6_10 : Eq (sfx6_10.At (out_ws + 288#64)) = (Eq (ks.masterSecret.At (out_ws + 288#64)) ⋆
      Eq (ks.clientAppTraffic.At (out_ws + 336#64)) ⋆
      Eq (ks.serverAppTraffic.At (out_ws + 384#64)) ⋆
      Eq ((ks.clientAppKeys.key ++ ks.clientAppKeys.iv).At (out_ws + 432#64)) ⋆
      Eq ((ks.serverAppKeys.key ++ ks.serverAppKeys.iv).At (out_ws + 476#64))) := by
    have h := eq_append5_off (base := out_ws + 288#64)
      (d := ks.clientAppKeys.key ++ ks.clientAppKeys.iv)
      (e := ks.serverAppKeys.key ++ ks.serverAppKeys.iv)
      (n0 := 48) (n1 := 48) (n2 := 48) (n3 := 44) (n4 := 44) hl10 hl11 hl12
      (by rw [List.length_append, hl13k, hl13i]) (by rw [List.length_append, hl14k, hl14i])
      (by decide)
    simpa only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd] using h
  let Rz8 := Eq (pfx0_5.At out_ws) ⋆ Eq (sfx6_10.At (out_ws + 288#64)) ⋆
    Eq (z48.At zero48) ⋆ Eq (Tls13Hash.sha384.emptyHash.At empty_h) ⋆ region lbl_str 64 ⋆
    region tmp 2384 ⋆ Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh48) ⋆ Eq (chSfBs.At ch_sf48) ⋆ R
  refine stepMemzero384Arg_wp hZero (n := 8) (R := Rz8) rfl
    (by dsimp only [Rz8]; rw [hS6_10, show out_ws + (520 : BitVec 64) = out_ws + 520#64 from rfl]
        exact sep_ac hm12) fun m13 hm13 => ?_
  dsimp only [Rz8] at hm13
  have hm13Scr : (region zero48 2544 ⋆ (Eq (pfx0_5.At out_ws) ⋆ Eq (sfx6_10.At (out_ws + 288#64)) ⋆
      Eq ((List.replicate 8 0).At (out_ws + 520#64)) ⋆ Eq (ecdheBs.At ecdhe32) ⋆
      Eq (chShBs.At ch_sh48) ⋆ Eq (chSfBs.At ch_sf48) ⋆ R)) m13 := by
    rw [show region zero48 2544 =
        (region zero48 48 ⋆ region empty_h 48 ⋆ region lbl_str 64 ⋆ region tmp 2384) by
      rw [show (2544 : Nat) = 48 + (48 + (64 + 2384)) from rfl, region_split (by decide),
        region_split (by decide), region_split (by decide), hzDef, hehDef, hlsDef, htmpDef]
      simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]]
    dsimp only [z48] at hm13
    exact sep_mono (sep_mono2 (sep_mono2 (sep_mono2 rep0_to_reg
      (bytes_to_reg (Tls13Hash.emptyHash_length .sha384))) (fun _ h => h)) (fun _ h => h))
      (sep_ac hm13)
  refine stepMemzero384Arg_wp hZero (n := 2544) rfl hm13Scr fun m14 hm14 => ?_
  t_wp_unfold; rw [hzDef] at hm14; refine hQ m14 ?_
  rw [show Eq ((tls13KeySched384Out ecdheBs chShBs chSfBs).At out_ws) =
      (Eq (pfx0_5.At out_ws) ⋆ Eq (sfx6_10.At (out_ws + 288#64))) by
    rw [show tls13KeySched384Out ecdheBs chShBs chSfBs = pfx0_5 ++ sfx6_10 by
        dsimp only [tls13KeySched384Out, pfx0_5, sfx6_10]
        rw [← hksDef]; simp only [List.append_assoc]]
    exact (eq_append_off (off := 288)
      (by simp [pfx0_5, hl0, hl1, hl2, hl3, hl4, hl9])
      (by simp [pfx0_5, sfx6_10, hl0, hl1, hl2, hl3, hl4, hl9, hl10, hl11, hl12,
        hl13k, hl13i, hl14k, hl14i])).symm]
  exact sep_ac hm14

/-- Canonical 24-entry specification table for `tls13KeySched384Mod`. -/
@[expose] public def tls13KeySched384SpecTbl : List SpecEntry :=
  [ .ofFn Sha512.sha512InitKFn Sha384.sha512InitKSpec false
  , .ofFn Sha512.sha512CompressWFn Sha384.sha512CompressWSpec false
  , .ofFn Sha512.sha512CompressBlocksFn Sha384.sha512CompressBlocksSpec false
  , .ofFn Sha512.sha512FinalizeTailFn Sha384.sha512FinalizeTailSpec false
  , .ofFn Sha384.sha384InitIvFn Sha384.sha384InitIvSpec false
  , .ofFn Sha384.sha384StoreBeFn Sha384.sha384StoreBeSpec false
  , .ofFn Sha384.ctEq48Fn Sha384.ctEq48Spec false
  , .ofFn Sha384.sha384MemzeroFn Sha384.sha384MemzeroSpec false
  , .ofFn Sha384.sha384CopyBytesFn Sha384.sha384CopyBytesSpec false
  , .ofFn Sha384.sha384XorPad128Fn Sha384.sha384XorPad128Spec false
  , .ofFn Sha384.sha384CtxUpdateFn Sha384.sha384CtxUpdateSpec false
  , .ofFn Sha384.sha384CtxFinalFn Sha384.sha384CtxFinalSpec false
  , .ofFn Sha384.sha384HashKFn Sha384.sha384HashKSpec false
  , .ofFn Sha384.sha384HashFn Sha384.sha384HashSpec false
  , .ofFn Sha384.hmacNormKey384Fn Sha384.hmacNormKey384Spec false
  , .ofFn Sha384.hmacOuterHash384Fn Sha384.hmacOuterHash384Spec false
  , .ofFn Sha384.hmacSha384Fn hmacSha384AliasSpec false
  , .ofFn Sha384.hmacSha384VerifyFn Sha384.hmacSha384VerifySpec false
  , .ofFn Sha384.hkdfExtractSha384Fn hkdfExtract384AliasSpec false
  , .ofFn Sha384.hkdfExpandSha384Fn Sha384.hkdfExpandSha384Spec false
  , .ofFn tls13EncodeHkdfLabelFn tls13EncodeHkdfLabelSpec false
  , .ofFn tls13DeriveSecret384Fn tls13DeriveSecret384Spec false
  , .ofFn tls13DeriveKeyIv384Fn tls13DeriveKeyIv384Spec false
  , .ofFn tls13KeySched384EntryFn tls13KeySched384EntrySpec false ]

/-- Complete functional contract environment for `tls13KeySched384Mod` (`24` functions). -/
@[expose] public def tls13KeySched384Env : Env := Env.ofTable tls13KeySched384SpecTbl

private theorem ks384_sat_has0 {Γ : Env} {e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (e :: es)) (hn : e.noExit = false) : Γ.Has e.name e.spec :=
  h.has_of_noExit_false (.head _) hn
private theorem ks384_sat_tail {Γ : Env} {e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (e :: es)) : Γ.Sat es := fun x hx => h x (.tail _ hx)
private theorem ks384_sat_drop5 {Γ : Env} {a b c d e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (a :: b :: c :: d :: e :: es)) : Γ.Sat es :=
  ks384_sat_tail (ks384_sat_tail (ks384_sat_tail (ks384_sat_tail (ks384_sat_tail h))))

private theorem tls13KeySched384Mod_fn_wf : AllFns Fn.Wf tls13KeySched384Mod.fns := by
  have hw := Sha384.sha384Mod_fn_wf
  rcases hw with ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
    w18, w19, _, _⟩
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19,
    tls13EncodeHkdfLabel_wf, tls13DeriveSecret384_wf, tls13DeriveKeyIv384_wf,
    tls13KeySched384Entry_wf, trivial⟩

/-- Closed `ModuleOk` certificate for all 24 functions in `tls13KeySched384Mod` (`<= std3`). -/
public theorem tls13KeySched384Mod_ok : ModuleOk tls13KeySched384Env tls13KeySched384Mod := by
  refine ModuleOk.ofCanonical tls13KeySched384Mod_acyclic tls13KeySched384Mod_fn_wf rfl
    fun Γ hsat => ?_
  let h0 := ks384_sat_has0 hsat rfl; let s1 := ks384_sat_tail hsat
  let h1 := ks384_sat_has0 s1 rfl; let s2 := ks384_sat_tail s1
  let h2 := ks384_sat_has0 s2 rfl; let s3 := ks384_sat_tail s2
  let h3 := ks384_sat_has0 s3 rfl; let s4 := ks384_sat_tail s3
  let h4 := ks384_sat_has0 s4 rfl; let s5 := ks384_sat_tail s4
  let h5 := ks384_sat_has0 s5 rfl; let s6 := ks384_sat_tail s5
  let h6 := ks384_sat_has0 s6 rfl; let s7 := ks384_sat_tail s6
  let h7 := ks384_sat_has0 s7 rfl; let s8 := ks384_sat_tail s7
  let h8 := ks384_sat_has0 s8 rfl; let s9 := ks384_sat_tail s8
  let h9 := ks384_sat_has0 s9 rfl; let s10 := ks384_sat_tail s9
  let h10 := ks384_sat_has0 s10 rfl; let s11 := ks384_sat_tail s10
  let h11 := ks384_sat_has0 s11 rfl; let s12 := ks384_sat_tail s11
  let h12 := ks384_sat_has0 s12 rfl; let s13 := ks384_sat_tail s12
  let h13 := ks384_sat_has0 s13 rfl; let s14 := ks384_sat_tail s13
  let h14 := ks384_sat_has0 s14 rfl; let s15 := ks384_sat_tail s14
  let h15 := ks384_sat_has0 s15 rfl; let s16 := ks384_sat_tail s15
  let h16 := ks384_sat_has0 s16 rfl; let s17 := ks384_sat_tail s16
  let s18 := ks384_sat_tail s17; let h18 := ks384_sat_has0 s18 rfl
  let s19 := ks384_sat_tail s18; let h19 := ks384_sat_has0 s19 rfl
  let s20 := ks384_sat_tail s19; let h20 := ks384_sat_has0 s20 rfl
  let s21 := ks384_sat_tail s20; let h21 := ks384_sat_has0 s21 rfl
  let s22 := ks384_sat_tail s21; let h22 := ks384_sat_has0 s22 rfl
  exact ⟨SpecEntry.Impl.of (Sha384.sha512InitK_wp Γ),
    SpecEntry.Impl.of (Sha384.sha512CompressW_wp Γ),
    SpecEntry.Impl.of (Sha384.sha512CompressBlocks_wp h1),
    SpecEntry.Impl.of (Sha384.sha512FinalizeTail_wp h1),
    SpecEntry.Impl.of (Sha384.sha384InitIv_wp Γ),
    SpecEntry.Impl.of (Sha384.sha384StoreBe_wp Γ),
    SpecEntry.Impl.of (Sha384.ctEq48_wp Γ),
    SpecEntry.Impl.of (Sha384.sha384Memzero_wp Γ),
    SpecEntry.Impl.of (Sha384.sha384CopyBytes_wp Γ),
    SpecEntry.Impl.of (Sha384.sha384XorPad128_wp Γ),
    SpecEntry.Impl.of (Sha384.sha384CtxUpdate_wp h8 h1 h2),
    SpecEntry.Impl.of (Sha384.sha384CtxFinal_wp h5 h7 h1),
    SpecEntry.Impl.of (Sha384.sha384HashK_wp h4 h2 h3 h5),
    SpecEntry.Impl.of (Sha384.sha384Hash_wp h0 h12 h7),
    SpecEntry.Impl.of (Sha384.hmacNormKey384_wp h7 h12 h8),
    SpecEntry.Impl.of (Sha384.hmacOuterHash384_wp h4 h10 h11),
    SpecEntry.Impl.of (hmacSha384Alias_wp h0 h14 h9 h4 h1 h2 h3 h5 h7),
    SpecEntry.Impl.of (Sha384.hmacSha384Verify_wp (h16.of_le Spec.le_or_left) h6 h7),
    SpecEntry.Impl.of (hkdfExtract384Alias_wp h16),
    SpecEntry.Impl.of (Sha384.hkdfExpandSha384_wp h0 h14 h9 h4 h10 h11 h15 h8 h7),
    SpecEntry.Impl.of (tls13EncodeHkdfLabel_wp Γ),
    SpecEntry.Impl.of (tls13DeriveSecret384_wp h20 h19 h7),
    SpecEntry.Impl.of (tls13DeriveKeyIv384_wp h20 h19 h7),
    SpecEntry.Impl.of (tls13KeySched384Entry_wp h7 h8 h13 h18 h21 h22), trivial⟩

public theorem tls13KeySched384Env_sat : tls13KeySched384Env.Sat tls13KeySched384SpecTbl :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic tls13KeySched384Mod_acyclic rfl)

public theorem tls13KeySched384Env_has_entry :
    tls13KeySched384Env.Has "tls13_key_schedule_sha384" tls13KeySched384EntrySpec :=
  ks384_sat_has0 (ks384_sat_tail (ks384_sat_tail (ks384_sat_tail
    (ks384_sat_drop5 (ks384_sat_drop5 (ks384_sat_drop5 (ks384_sat_drop5
      tls13KeySched384Env_sat))))))) rfl

end LeanQbe.T.Examples.Crypto.Tls13

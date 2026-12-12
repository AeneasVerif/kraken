/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Crypto.Sha512.Proofs
public import LeanQbe.T.Examples.Crypto.Sha512.ProofsFiCt
public import LeanQbe.T.Examples.Crypto.CtKit
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas
import Kraken.Mem

/-!
# Extended WP & Closed `ModuleOkG ObsSem.ct` Proofs (`Sha512.ProofsExt`)
Proves (`<= std3`, `0` sorry):
1. Functional `Func.wp` contracts for `sha512_copy_bytes`, `sha512_xor_pad128`, `ct_eq64`,
   `sha512_ctx_update`, `sha512_ctx_final`, `hmac_norm_key512`, `hmac_outer_hash512`,
   `hmac_sha512_verify`, `hkdf_extract_sha512_bssl`, and `hkdf_expand_sha512` (permitting ANY
   `prk_len < maxMsgBytes`, including `prk_len < 64`).
2. Deterministic `ObsSem.ct` contracts (`sha512CtEnvFull`), closed
   `sha512Mod_ct_ok : ModuleOkG ObsSem.ct sha512CtEnvFull sha512Mod`, `Func.IsCT`,
   2-run `ct_noninterference`, and `wp_and_ct` for `hmac_sha512_verify`,
   `hkdf_extract_sha512_bssl`, and `hkdf_expand_sha512`.
-/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open Std.ExtHashMap

/-! ## 1. Pure BitVec, Byte-Array, & Streaming Context Helpers -/
private theorem bv64_ule_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
private theorem bv64_sub_nat (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]; omega
private theorem bv64_add_nat (a b : Nat) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt hab]
private theorem bv64_lshr7_nat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> (7 : Nat)) = BitVec.ofNat 64 (n / 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n / 128 < 2 ^ 64)]
private theorem bv64_and127_nat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& (127 : BitVec 64)) = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (127 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n % 128 < 2 ^ 64)]
private theorem bv64_shl7_nat (q : Nat) (hq : 128 * q < 2 ^ 64) :
    (BitVec.ofNat 64 q <<< (7 : Nat)) = BitVec.ofNat 64 (128 * q) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, show (2 ^ 7 : Nat) = 128 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt hq]
private theorem store_region1_u8 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 8)
    (hm : (region a 1 ⋆ R) m) :
    storeOk m i8 a ∧ (bytes a [⟨v⟩] ⋆ R) (storeMem m i8 a v) := by
  obtain ⟨bs, hbs, hm'⟩ := sep_region_to_bytes (a := a) (n := 1) (R := R) hm
  rcases bs with _ | ⟨b0, _ | _⟩ <;> try (simp at hbs; done)
  have hst := store_bytes_u8 (base := a) (bs := [b0]) (i := 0) v (R := R) (by simp) (by simp) hm'
  simpa using hst
private theorem bytesOf_i64_inj : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length →
      bytesOf (t := i64) xs = bytesOf (t := i64) ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hEq => by
    change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) xs =
      Int.toBytes 8 y.toInt ++ bytesOf (t := i64) ys at hEq
    have hx8 : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length 8 x.toInt
    have hy8 : (Int.toBytes 8 y.toInt).length = 8 := Int.toBytes_length 8 y.toInt
    have hhd : Int.toBytes 8 x.toInt = Int.toBytes 8 y.toInt := by
      have ht := congrArg (List.take 8) hEq
      rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
    have htl : bytesOf (t := i64) xs = bytesOf (t := i64) ys := by
      have hd := congrArg (List.drop 8) hEq
      rwa [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append, List.nil_append] at hd
    rw [← BitVec.ofInt_ofBytes_toBytes 64 8 rfl x, ← BitVec.ofInt_ofBytes_toBytes 64 8 rfl y, hhd,
      bytesOf_i64_inj (by simp at hlen; exact hlen) htl]
private theorem bs_to_array64 {p : BitVec 64} {k : Nat} {bs : List UInt8}
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) :
    ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs ∧
      bytes p bs = array64 p ws := by
  obtain ⟨ws, hwlen, harr⟩ := region_to_array64 k hk ⟨bs, hlen, rfl⟩
  have hbytes : bytesOf (t := i64) ws = bs := by
    rw [array64_eq_bytesOf_At p ws (hwlen ▸ hk)] at harr
    have hw8 : (bytesOf (t := i64) ws).length = 8 * k := by rw [bytesOf_length, hwlen]; rfl
    have hl1 := loadBytes_sep_At (hw8 ▸ hk) (m := bs.At p) (R := emp) (by rw [sep_emp]; exact harr)
    have hl2 := loadBytes_sep_At (hlen ▸ hk) (m := bs.At p) (R := emp) (by rw [sep_emp])
    rw [hw8] at hl1; rw [hlen] at hl2; exact Option.some.inj (hl1.symm.trans hl2)
  exact ⟨ws, hwlen, hbytes, by rw [array64_eq_bytesOf_At p ws (hwlen ▸ hk), hbytes]⟩
private theorem store_u64_be_112_120_ext {buf : BitVec 64} {pfx sfx : List UInt8}
    (hp : pfx.length = 112) (hs : sfx.length = 16) (hi lo : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (bytes buf (pfx ++ sfx) ⋆ R) m) :
    let m1 := storeMem m i64 (buf + 112#64) (bswapBits hi)
    storeOk m i64 (buf + 112#64) ∧ storeOk m1 i64 (buf + 120#64) ∧
      (bytes buf (pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo) ⋆ R)
        (storeMem m1 i64 (buf + 120#64) (bswapBits lo)) := by
  have h128 : (pfx ++ sfx).length = 128 := by simp [hp, hs]
  have s1 := store_bytes_u64_be (base := buf) (bs := pfx ++ sfx) (off := 112) hi
    (by rw [h128]; decide) (by rw [h128]; decide) hm
  have h128_1 : ((pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++ (pfx ++ sfx).drop 120).length = 128 :=
    by simp [u64ToBytesBE_length, h128]
  have s2 := store_bytes_u64_be (base := buf) (off := 120) lo
    (by rw [h128_1]; decide) (by rw [h128_1]; decide) s1.2
  rw [store112_120_step pfx sfx hp hs hi lo] at s2
  exact ⟨s1.1, s2.1, s2.2⟩
/-- 320-byte streaming SHA-512 context memory predicate (`[0..63]` state, `[64..191]` buf,
`[192..319]` scratch schedule). -/
@[expose] public def Sha512CtxMem (acc : List UInt8) (ctx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 128
  array64 ctx (sha512Chain acc).toList ⋆ bytes (ctx + 64) (sha512Tail acc) ⋆
    region (ctx + 64 + BitVec.ofNat 64 r) (128 - r) ⋆ region (ctx + 192) 128
public theorem sha512CtxMem_aligned {acc : List UInt8} {ctx : BitVec 64}
    (hal : acc.length % 128 = 0) :
    Sha512CtxMem acc ctx =
      (array64 ctx (sha512Chain acc).toList ⋆ region (ctx + 64) 128 ⋆ region (ctx + 192) 128) := by
  have hnil : sha512Tail acc = [] :=
    List.eq_nil_of_length_eq_zero (by rw [sha512Tail_length]; exact hal)
  dsimp only [Sha512CtxMem]; rw [hal, hnil]; unfold bytes
  rw [← eq_nil_At (ctx + 64), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩
public theorem sha512CtxMem_nil (ctx : BitVec 64) :
    Sha512CtxMem [] ctx =
      (array64 ctx initState512.toList ⋆ region (ctx + 64) 128 ⋆ region (ctx + 192) 128) :=
  sha512CtxMem_aligned rfl

/-! ## 2. Base Helper WP Specs (`sha512_copy_bytes`, `sha512_xor_pad128`, `ct_eq64`) -/
@[expose] public def sha512CopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
    ∃ (sbs : List UInt8) (R : Mem 64 → Prop), len.toNat ≤ sbs.length ∧ sbs.length ≤ 2 ^ 64 ∧
      (region dst len.toNat ⋆ bytes src sbs ⋆ R) m ∧
      ∀ m', (bytes dst (sbs.take len.toNat) ⋆ bytes src sbs ⋆ R) m' → Q () m'
public theorem sha512CopyBytes_wp (Γ : Env) :
    ∀ xs m Q X, sha512CopyBytesSpec xs m Q X → Func.wp Γ sha512CopyBytesFn.body xs m Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m Q X ⟨sbs, R, hleS, hsFit, hm, hQ⟩
  have hlenFit : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  dsimp only [Func.wp, sha512CopyBytesFn]; t_wp_unfold
  by_cases h0 : len = 0#64
  · subst h0; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, region_zero, List.take_zero] at hm hQ
    unfold bytes at hQ; rw [← eq_nil_At dst] at hQ; exact hQ m hm
  · have hpos : 0 < len.toNat := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    obtain ⟨dbs0, hdbs0Len, hm0⟩ :=
      sep_region_to_bytes (a := dst) (n := len.toNat) (R := bytes src sbs ⋆ R) (sep_ac hm)
    refine ⟨fun heq => absurd heq h0, fun _ => ?_⟩
    refine wp_loop_break_group (fun () mEnd => (bytes dst (sbs.take len.toNat) ⋆ bytes src sbs ⋆ R)
        mEnd) (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧ iv =
        BitVec.ofNat 64 i ∧ (bytes dst (sbs.take i ++ dbs0.drop i) ⋆ bytes src sbs ⋆ R) mL) (fun _
        () mEnd hEnd => by dsimp only [Blocks.get_here]; t_wp_unfold; exact hQ mEnd hEnd) ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL len.toNat (0#64, ()) m ⟨0, hpos, by omega, rfl, by
          simpa using (sep_ac hm0 : (bytes dst dbs0 ⋆ bytes src sbs ⋆ R) m)⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
    dsimp only [Blocks.get_here]; t_wp_unfold; have his : i < sbs.length := by omega
    have hmSrc : (bytes src sbs ⋆ (bytes dst (sbs.take i ++ dbs0.drop i) ⋆ R)) mL := sep_ac hmL
    refine ⟨sbs[i].toBitVec, loadVal_bytes_u8 his hsFit hmSrc, ?_⟩
    have hcurLen : (sbs.take i ++ dbs0.drop i).length = len.toNat := by
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt his), List.length_drop,
        hdbs0Len]; omega
    obtain ⟨hok, hmNext⟩ := store_bytes_u8 (base := dst)
      (bs := sbs.take i ++ dbs0.drop i) (i := i) sbs[i].toBitVec (R := bytes src sbs ⋆ R)
      (by rw [hcurLen]; exact hilt) (by rw [hcurLen]; exact hlenFit) (sep_ac hmL)
    rw [show (⟨sbs[i].toBitVec⟩ : UInt8) = sbs[i] from rfl,
      list_copy_prefix_step dbs0 sbs i his (by omega)] at hmNext
    have hlt264 : i < 2 ^ 64 := Nat.lt_trans hilt len.isLt
    rw [bv64_add1_eq hlt264, show (BitVec.ofNat 64 (i + 1)).ult len = decide (i + 1 < len.toNat) by
      rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]]
    refine ⟨hok, fun hlt => hL (len.toNat - (i + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, sep_ac hmNext⟩, fun hge => ?_⟩
    have heq : i + 1 = len.toNat := by have := of_decide_eq_false hge; omega
    rw [heq, List.drop_of_length_le (by omega), List.append_nil] at hmNext
    exact hB () _ (sep_ac hmNext)
@[expose] public def sha512XorPad128Spec : Spec [i64, i64, i64] [] :=
  fun (dst, src, padWord, ()) m Q _ =>
    ∃ (sbs : List UInt8) (pad : UInt8) (R : Mem 64 → Prop),
      padWord = repByteWord64 pad ∧ sbs.length = 128 ∧
      (region dst 128 ⋆ bytes src sbs ⋆ R) m ∧
      ∀ m', (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) m' → Q () m'
public theorem sha512XorPad128_wp (Γ : Env) :
    ∀ xs m Q X, sha512XorPad128Spec xs m Q X → Func.wp Γ sha512XorPad128Fn.body xs m Q X := by
  rintro ⟨dst, src, padWord, ⟨⟩⟩ m Q X ⟨sbs, pad, R, rfl, hs, hm, hQ⟩
  obtain ⟨dbs, hd, hm0⟩ :=
    sep_region_to_bytes (a := dst) (n := 128) (R := bytes src sbs ⋆ R) (sep_ac hm)
  dsimp only [Func.wp, sha512XorPad128Fn]
  refine wp_join0 (fun ml => (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) ml)
    (fun _ ml hml => hQ ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => 16 - i) (fun i ml => i ≤ 16 ∧
      (bytes dst ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)) ⋆ bytes src sbs ⋆ R) ml)
    (fun J hJ => by
      t_wp_unfold
      exact hJ 0 m ⟨Nat.zero_le _, by
        simpa using (sep_ac hm0 : (bytes dst dbs ⋆ bytes src sbs ⋆ R) m)⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  t_wp_unfold; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi (by decide)
  have hult := bv64_ult_iff (c := (16 : BitVec 64)) hlt264; refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hlt : i < 16 := (show (16 : BitVec 64).toNat = 16 from rfl) ▸ hult.1 hc
    have hcur_len : ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)).length = 128 := by
      simp [List.length_take, List.length_drop, hs, hd]; omega
    rcases store_bytes_u64_xorPad (dst := dst) (src := src)
        (dbs := (sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)) (sbs := sbs)
        (off := 8 * i) pad (R := R) (by rw [hcur_len]; omega) (by rw [hs]; omega)
        (by rw [hcur_len]; decide) (by rw [hs]; decide) hml with ⟨v, hld, hok, hml'⟩
    rw [list_xorPad_prefix_step dbs sbs pad i hs hlt] at hml'
    rw [bv64_toNat_ofNat_lt hlt264, bv64_add1_eq hlt264]
    exact ⟨v, hld, hok, ih (i + 1) _ (by omega) ⟨by omega, hml'⟩⟩
  · obtain rfl : i = 16 := by
      have := hult.2 hc; rw [show (16 : BitVec 64).toNat = 16 from rfl] at this; omega
    rw [show (sbs.take 128).map (· ^^^ pad) ++ dbs.drop 128 = xorPad sbs pad by
      rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
      rfl] at hml
    exact hB ml hml
@[expose] public def ctEq64Spec : Spec [i64, i64] [i64] := fun (pa, pb, ()) m Q _ =>
  ∃ (bsA bsB : List UInt8) (R : Mem 64 → Prop),
    bsA.length = 64 ∧ bsB.length = 64 ∧ (bytes pa bsA ⋆ bytes pb bsB ⋆ R) m ∧
    Q (if bsA = bsB then 1#64 else 0#64, ()) m
public theorem ctEq64_wp (Γ : Env) :
    ∀ xs m Q X, ctEq64Spec xs m Q X → Func.wp Γ ctEq64Fn.body xs m Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m Q X ⟨bsA, bsB, R, hA, hB, hm, hQ⟩
  obtain ⟨wsA, hwALen, hwABytes, hwAEq⟩ := bs_to_array64 (p := pa) (k := 8) (by decide) hA
  obtain ⟨wsB, hwBLen, hwBBytes, hwBEq⟩ := bs_to_array64 (p := pb) (k := 8) (by decide) hB
  rcases wsA with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ |
      ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hwALen; done)
  rcases wsB with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ |
      ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hwBLen; done)
  rw [hwAEq, hwBEq] at hm
  have hmA : (array64 pa [a0, a1, a2, a3, a4, a5, a6, a7] ⋆
      (array64 pb [b0, b1, b2, b3, b4, b5, b6, b7] ⋆ R)) m := sep_ac hm
  have hmB : (array64 pb [b0, b1, b2, b3, b4, b5, b6, b7] ⋆
      (array64 pa [a0, a1, a2, a3, a4, a5, a6, a7] ⋆ R)) m := sep_ac hm
  dsimp only [Func.wp, ctEq64Fn]; t_wp_unfold
  refine ⟨a0, by simpa using (loadVal_array64 (i := 0) (by simp) hmA),
    a1, by simpa using (loadVal_array64 (i := 1) (by simp) hmA),
    a2, by simpa using (loadVal_array64 (i := 2) (by simp) hmA),
    a3, by simpa using (loadVal_array64 (i := 3) (by simp) hmA),
    a4, by simpa using (loadVal_array64 (i := 4) (by simp) hmA),
    a5, by simpa using (loadVal_array64 (i := 5) (by simp) hmA),
    a6, by simpa using (loadVal_array64 (i := 6) (by simp) hmA),
    a7, by simpa using (loadVal_array64 (i := 7) (by simp) hmA),
    b0, by simpa using (loadVal_array64 (i := 0) (by simp) hmB),
    b1, by simpa using (loadVal_array64 (i := 1) (by simp) hmB),
    b2, by simpa using (loadVal_array64 (i := 2) (by simp) hmB),
    b3, by simpa using (loadVal_array64 (i := 3) (by simp) hmB),
    b4, by simpa using (loadVal_array64 (i := 4) (by simp) hmB),
    b5, by simpa using (loadVal_array64 (i := 5) (by simp) hmB),
    b6, by simpa using (loadVal_array64 (i := 6) (by simp) hmB),
    b7, by simpa using (loadVal_array64 (i := 7) (by simp) hmB), ?_⟩
  have hiff : (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3))) |||
      (((a4 ^^^ b4) ||| (a5 ^^^ b5)) ||| ((a6 ^^^ b6) ||| (a7 ^^^ b7))) = 0 ↔ bsA = bsB := by
    refine ⟨fun hor => ?_, fun hEq => ?_⟩
    · have mk (k : Nat) := fun hk : k < 64 => congrArg (·.getLsbD k) hor
      have e0 : a0 = b0 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := mk i hi; simp [hi] at this; exact this.1.1.1
      have e1 : a1 = b1 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := mk i hi; simp [hi] at this; exact this.1.1.2
      have e2 : a2 = b2 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := mk i hi; simp [hi] at this; exact this.1.2.1
      have e3 : a3 = b3 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := mk i hi; simp [hi] at this; exact this.1.2.2
      have e4 : a4 = b4 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := mk i hi; simp [hi] at this; exact this.2.1.1
      have e5 : a5 = b5 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := mk i hi; simp [hi] at this; exact this.2.1.2
      have e6 : a6 = b6 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := mk i hi; simp [hi] at this; exact this.2.2.1
      have e7 : a7 = b7 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := mk i hi; simp [hi] at this; exact this.2.2.2
      rw [← hwABytes, ← hwBBytes, e0, e1, e2, e3, e4, e5, e6, e7]
    · have hwsEq : [a0, a1, a2, a3, a4, a5, a6, a7] = [b0, b1, b2, b3, b4, b5, b6, b7] :=
        bytesOf_i64_inj rfl (by rw [hwABytes, hwBBytes, hEq])
      simp only [List.cons.injEq, and_true] at hwsEq
      rcases hwsEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
  by_cases he : bsA = bsB
  · rw [ite_eq_left (hiff.mpr he)]; simpa [he] using hQ
  · rw [ite_eq_right (fun h => he (hiff.mp h))]; simpa [he] using hQ

/-! ## 3. Streaming Context, Key Norm, Outer Hash, Verify, & HKDF WP Proofs -/
private theorem sep_upd_compB {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (A ⋆ D ⋆ E ⋆ C ⋆ (B ⋆ F)) m := sep_ac h
private theorem sep_upd_copyA {A B1 B2 C D E1 E2 F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B1 ⋆ B2) ⋆ C ⋆ D ⋆ ((E1 ⋆ E2) ⋆ F)) m) :
    (E1 ⋆ B2 ⋆ (E2 ⋆ A ⋆ B1 ⋆ C ⋆ D ⋆ F)) m := sep_ac h
private theorem sep_upd_copyP {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) m) : (C ⋆ E ⋆ (A ⋆ B ⋆ D ⋆ F ⋆ G)) m := sep_ac h
private theorem sep_upd_compW {A B1 B2 D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (B2 ⋆ E ⋆ (A ⋆ B1 ⋆ D ⋆ F ⋆ G)) m) : (A ⋆ (B1 ⋆ B2) ⋆ F ⋆ D ⋆ (E ⋆ G)) m := sep_ac h
private theorem sep_upd_copyS {A B C1 C2 D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C1 ⋆ C2) ⋆ D ⋆ E ⋆ F ⋆ G) m) :
    (C1 ⋆ E ⋆ (C2 ⋆ A ⋆ B ⋆ D ⋆ F ⋆ G)) m := sep_ac h
private theorem sep_upd_finS {A B1 B2 C2 D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (B2 ⋆ E ⋆ (C2 ⋆ A ⋆ B1 ⋆ D ⋆ F ⋆ G)) m) :
    ((A ⋆ (B1 ⋆ B2) ⋆ C2 ⋆ D) ⋆ E ⋆ F ⋆ G) m := sep_ac h
private theorem sep_fin_z1 {B80 Out St Tail Z1 Sfx W K R : Mem 64 → Prop} {m : Mem 64}
    (h : (B80 ⋆ (Out ⋆ St ⋆ Tail ⋆ (Z1 ⋆ Sfx) ⋆ W ⋆ K ⋆ R)) m) :
    (Z1 ⋆ (Sfx ⋆ B80 ⋆ Tail ⋆ Out ⋆ St ⋆ W ⋆ K ⋆ R)) m := sep_ac h
private theorem sep_fin_s1 {Z1 Sfx B80 Tail Out St W K R : Mem 64 → Prop} {m : Mem 64}
    (h : (Z1 ⋆ (Sfx ⋆ B80 ⋆ Tail ⋆ Out ⋆ St ⋆ W ⋆ K ⋆ R)) m) :
    (Sfx ⋆ (Z1 ⋆ B80 ⋆ Tail ⋆ Out ⋆ St ⋆ W ⋆ K ⋆ R)) m := sep_ac h
private theorem sep_fin_z2 {B80 Out St Tail Z2 W K R : Mem 64 → Prop} {m : Mem 64}
    (h : (B80 ⋆ (Out ⋆ St ⋆ Tail ⋆ Z2 ⋆ W ⋆ K ⋆ R)) m) :
    (Z2 ⋆ (B80 ⋆ Tail ⋆ Out ⋆ St ⋆ W ⋆ K ⋆ R)) m := sep_ac h
private theorem sep_fin_b1 {Z2 B80 Tail Out St W K R : Mem 64 → Prop} {m : Mem 64}
    (h : (Z2 ⋆ (B80 ⋆ Tail ⋆ Out ⋆ St ⋆ W ⋆ K ⋆ R)) m) :
    (St ⋆ (Tail ⋆ B80 ⋆ Z2) ⋆ K ⋆ W ⋆ (Out ⋆ R)) m := sep_ac h
private theorem sep_fin_sp {B1 B2 St K W Out R : Mem 64 → Prop} {m : Mem 64}
    (h : ((B1 ⋆ B2) ⋆ (St ⋆ K ⋆ W ⋆ Out ⋆ R)) m) :
    (B1 ⋆ B2 ⋆ St ⋆ K ⋆ W ⋆ Out ⋆ R) m := sep_ac h
private theorem sep_fin_z112 {B1 B2 St K W Out R : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ B2 ⋆ St ⋆ K ⋆ W ⋆ Out ⋆ R) m) :
    (B1 ⋆ (B2 ⋆ St ⋆ K ⋆ W ⋆ Out ⋆ R)) m := sep_ac h
private theorem sep_hkdf_norm {K O Ctx K0 Pad T1 T2 Ctr Rem Prk Info R : Mem 64 → Prop}
    {m : Mem 64} (h : (K ⋆ (O ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    (K0 ⋆ Prk ⋆ K ⋆ Ctx ⋆ (O ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_hkdf_ctr {P1 P2 P3 P4 P5 P6 P7 P8 P9 Ctr P10 P11 P12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ Ctr ⋆ P10 ⋆ P11 ⋆ P12 ⋆ R) m) :
    (Ctr ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ R)) m := sep_ac h
private theorem sep_ct_upd_m2 {B1 D2 B2 St D1 K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ D2 ⋆ (B2 ⋆ St ⋆ D1 ⋆ K ⋆ W ⋆ R)) m) :
    ((St ⋆ (B1 ⋆ B2) ⋆ W) ⋆ (D1 ⋆ D2) ⋆ K ⋆ R) m := sep_ac h
private theorem sep_e1 {Ctr O1 O2 K Ctx K0 Pad T1 T2 Idig Rem Prk Info R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (Ctr ⋆ (O1 ⋆ O2 ⋆ K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Idig ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    (Pad ⋆ K0 ⋆ (Ctx ⋆ K ⋆ (T1 ⋆ T2) ⋆ Idig ⋆ (O1 ⋆ O2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R))) m := sep_ac h
private theorem sep_e2 {Pad K0 Ctx K Rtbuf Idig Rbase : Mem 64 → Prop} {m : Mem 64}
    (h : (Pad ⋆ K0 ⋆ (Ctx ⋆ K ⋆ Rtbuf ⋆ Idig ⋆ Rbase)) m) :
    (Ctx ⋆ (Pad ⋆ K ⋆ K0 ⋆ Rtbuf ⋆ Idig ⋆ Rbase)) m := sep_ac h
private theorem sep_e3 {Ctx Pad K K0 Rtbuf Idig Rbase : Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ (Pad ⋆ K ⋆ K0 ⋆ Rtbuf ⋆ Idig ⋆ Rbase)) m) :
    (Ctx ⋆ Pad ⋆ K ⋆ (K0 ⋆ Rtbuf ⋆ Idig ⋆ Rbase)) m := sep_ac h
private theorem sep_e4 {Ctx Pad K K0 T1 T2 Idig Rbase : Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ Pad ⋆ K ⋆ (K0 ⋆ (T1 ⋆ T2) ⋆ Idig ⋆ Rbase)) m) :
    (Ctx ⋆ T1 ⋆ K ⋆ (T2 ⋆ Pad ⋆ K0 ⋆ Idig ⋆ Rbase)) m := sep_ac h
private theorem sep_e5 {Ctx T1 K T2 Pad K0 Idig O1 O2 Ctr Rem Prk Info R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (Ctx ⋆ T1 ⋆ K ⋆ (T2 ⋆ Pad ⋆ K0 ⋆ Idig ⋆ (O1 ⋆ O2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R))) m) :
    (Ctx ⋆ Info ⋆ K ⋆ ((T1 ⋆ T2) ⋆ Pad ⋆ K0 ⋆ Idig ⋆ O1 ⋆ O2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ R)) m := sep_ac h
private theorem sep_e6 {Ctx Info K Rtbuf Pad K0 Idig O1 O2 Ctr Rem Prk R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (Ctx ⋆ Info ⋆ K ⋆ (Rtbuf ⋆ Pad ⋆ K0 ⋆ Idig ⋆ O1 ⋆ O2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ R)) m) :
    (Ctx ⋆ Ctr ⋆ K ⋆ (Rtbuf ⋆ Pad ⋆ K0 ⋆ Idig ⋆ O1 ⋆ O2 ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_e7 {Ctx Ctr K Rtbuf Pad K0 Idig O1 O2 Rem Prk Info R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (Ctx ⋆ Ctr ⋆ K ⋆ (Rtbuf ⋆ Pad ⋆ K0 ⋆ Idig ⋆ O1 ⋆ O2 ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    (Idig ⋆ Ctx ⋆ K ⋆ (Rtbuf ⋆ Pad ⋆ K0 ⋆ (O1 ⋆ O2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R))) m := sep_ac h
private theorem sep_e8 {Idig Ctx K Rtbuf Pad K0 Rbase : Mem 64 → Prop} {m : Mem 64}
    (h : (Idig ⋆ Ctx ⋆ K ⋆ (Rtbuf ⋆ Pad ⋆ K0 ⋆ Rbase)) m) :
    (Pad ⋆ (Idig ⋆ Ctx ⋆ K ⋆ Rtbuf ⋆ K0 ⋆ Rbase)) m := sep_ac h
private theorem sep_e9 {Pad Idig Ctx K Rtbuf K0 Rbase : Mem 64 → Prop} {m : Mem 64}
    (h : (Pad ⋆ (Idig ⋆ Ctx ⋆ K ⋆ Rtbuf ⋆ K0 ⋆ Rbase)) m) :
    (Pad ⋆ K0 ⋆ (Idig ⋆ Ctx ⋆ K ⋆ Rtbuf ⋆ Rbase)) m := sep_ac h
private theorem sep_e10 {Pad K0 Idig Ctx K T1 T2 Rbase : Mem 64 → Prop} {m : Mem 64}
    (h : (Pad ⋆ K0 ⋆ (Idig ⋆ Ctx ⋆ K ⋆ (T1 ⋆ T2) ⋆ Rbase)) m) :
    (T1 ⋆ (Pad ⋆ K0 ⋆ Idig ⋆ Ctx ⋆ K ⋆ T2 ⋆ Rbase)) m := sep_ac h
private theorem sep_e11 {T1 Pad K0 Idig Ctx K T2 Rbase : Mem 64 → Prop} {m : Mem 64}
    (h : (T1 ⋆ (Pad ⋆ K0 ⋆ Idig ⋆ Ctx ⋆ K ⋆ T2 ⋆ Rbase)) m) :
    ((T1 ⋆ T2) ⋆ (Pad ⋆ K0 ⋆ Idig ⋆ Ctx ⋆ K ⋆ Rbase)) m := sep_ac h
private theorem sep_e12 {T Pad K0 Idig Ctx K Rbase : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ (Pad ⋆ K0 ⋆ Idig ⋆ Ctx ⋆ K ⋆ Rbase)) m) :
    (T ⋆ Pad ⋆ Idig ⋆ K ⋆ Ctx ⋆ (K0 ⋆ Rbase)) m := sep_ac h
private theorem sep_e13 {T Pad Idig K Ctx K0 O1 O2a O2b Ctr Rem Prk Info R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (T ⋆ Pad ⋆ Idig ⋆ K ⋆ Ctx ⋆ (K0 ⋆ (O1 ⋆ (O2a ⋆ O2b) ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R))) m) :
    (O2a ⋆ T ⋆ (O1 ⋆ O2b ⋆ K0 ⋆ Pad ⋆ Idig ⋆ K ⋆ Ctx ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_e14 {O2a T O1 O2b K0 Pad Idig K Ctx Ctr Rem Prk Info R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (O2a ⋆ T ⋆ (O1 ⋆ O2b ⋆ K0 ⋆ Pad ⋆ Idig ⋆ K ⋆ Ctx ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    ((O1 ⋆ O2a) ⋆ O2b ⋆ K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T ⋆ Idig ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R) m := sep_ac h
private theorem stepCopy512_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCopy : Γ.Has "sha512_copy_bytes" sha512CopyBytesSpec) {dst src len : BitVec 64} {n : Nat}
    {sbs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs} (hn : len.toNat = n)
    (hle : n ≤ sbs.length) (hfit : sbs.length ≤ 2 ^ 64) (hm : (region dst n ⋆ bytes src sbs ⋆ R) m)
    (hk : ∀ m', (bytes dst (sbs.take n) ⋆ bytes src sbs ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha512_copy_bytes" (as := [i64, i64, i64]) (bs := [])
      (.var dst, .var src, .var len, ()) k) m :=
  wp_call_has hCopy (fun () m' => (bytes dst (sbs.take n) ⋆ bytes src sbs ⋆ R) m')
    ⟨sbs, R, hn.symm ▸ hle, hfit, hn.symm ▸ hm, fun _ h => hn ▸ h⟩ (fun () => hk)
private theorem stepCompB512_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCompB : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec)
    {st data nblk kptr wptr : BitVec 64} {q : Nat} {init : State512} {bs : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hq : nblk.toNat = q) (hle : 128 * q ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (array64 st init.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m)
    (hk : ∀ m', (array64 st (sha512CompressBlocks q init bs 0).toList ⋆ bytes data bs ⋆
      array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha512_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
      (.var st, .var data, .var nblk, .var kptr, .var wptr, ()) k) m :=
  wp_call_has hCompB (fun () m' => (array64 st (sha512CompressBlocks q init bs 0).toList ⋆
      bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m')
    ⟨init, bs, R, hq.symm ▸ hle, hfit, hm, fun _ h => hq ▸ h⟩ (fun () => hk)
private theorem stepCompW512_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCw : Γ.Has "sha512_compress_w" sha512CompressWSpec) {st blk kptr wptr : BitVec 64}
    (s : State512) (bs : List UInt8) (R : Mem 64 → Prop) (hbs : bs.length = 128)
    (hm : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ m', (array64 st (sha512Compress s (Block512.ofBytesBE bs)).toList ⋆ bytes blk bs ⋆
      array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
      (.var st, .var blk, .var kptr, .var wptr, ()) k) m :=
  wp_call_has hCw (fun () m' => (array64 st (sha512Compress s (Block512.ofBytesBE bs)).toList ⋆
      bytes blk bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m')
    ⟨s, bs, R, hbs, hm, fun wws hw m' hm' => by
      dsimp only [Arg.val] at hm'
      have hr := sep_array64_to_region (a := wptr) (n := 16)
        (R := array64 st (sha512Compress s (Block512.ofBytesBE bs)).toList ⋆ bytes blk bs ⋆
          array64 kptr k512Words ⋆ R) hw (by decide) (sep_ac hm')
      rw [show 8 * 16 = 128 from rfl] at hr
      dsimp only; exact sep_ac hr⟩ (fun () => hk)
private theorem stepXor512_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hXor : Γ.Has "sha512_xor_pad128" sha512XorPad128Spec) {dst src padW : BitVec 64}
    (pad : UInt8) {sbs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hpw : padW = repByteWord64 pad) (hs : sbs.length = 128)
    (hm : (region dst 128 ⋆ bytes src sbs ⋆ R) m)
    (hk : ∀ m', (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha512_xor_pad128" (as := [i64, i64, i64]) (bs := [])
      (.var dst, .var src, .var padW, ()) k) m :=
  wp_call_has hXor (fun () m' => (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) m')
    ⟨sbs, pad, R, hpw, hs, hm, fun _ h => h⟩ (fun () => hk)
@[expose] public def sha512CtxUpdateSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, total, data, len, kptr, ()) m Q _ =>
    ∃ (acc sbs : List UInt8) (R : Mem 64 → Prop),
      total.toNat = acc.length ∧ len.toNat ≤ sbs.length ∧ sbs.length ≤ 2 ^ 64 ∧
      acc.length + len.toNat < 2 ^ 61 ∧
      (Sha512CtxMem acc ctx ⋆ bytes data sbs ⋆ array64 kptr k512Words ⋆ R) m ∧
      ∀ m', (Sha512CtxMem (acc ++ sbs.take len.toNat) ctx ⋆
        bytes data sbs ⋆ array64 kptr k512Words ⋆ R) m' →
        Q (BitVec.ofNat 64 (acc.length + len.toNat), ()) m'
public theorem sha512CtxUpdate_wp {Γ : Env}
    (hCopy : Γ.Has "sha512_copy_bytes" sha512CopyBytesSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hCompB : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec) :
    ∀ xs m Q X, sha512CtxUpdateSpec xs m Q X → Func.wp Γ sha512CtxUpdateFn.body xs m Q X := by
  rintro ⟨ctx, total, data, len, kptr, ⟨⟩⟩ m Q X
    ⟨acc, sbs, R, htotEq, hlenLe, hsFit, htotBound, hm, hQ⟩
  let bs := sbs.take len.toNat; let sbsRest := sbs.drop len.toNat
  have hbsLen : bs.length = len.toNat := List.length_take_of_le hlenLe
  have htotBv : total = BitVec.ofNat 64 acc.length :=
    BitVec.eq_of_toNat_eq (by rw [htotEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hlenBv : len = BitVec.ofNat 64 bs.length :=
    BitVec.eq_of_toNat_eq (by rw [hbsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hEqSbs : bytes data sbs =
      (bytes data bs ⋆ bytes (data + BitVec.ofNat 64 bs.length) sbsRest) := by
    conv => lhs; rw [← List.take_append_drop len.toNat sbs]
    exact bytes_append_sep data bs sbsRest
      (by rw [← List.length_append]; dsimp only [bs, sbsRest]
          rw [List.take_append_drop]; exact hsFit)
  let R0 := bytes (data + BitVec.ofNat 64 bs.length) sbsRest ⋆ R
  have hm0 : (Sha512CtxMem acc ctx ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ R0) m := by
    rw [hEqSbs] at hm; dsimp only [R0]; exact sep_ac hm
  have hQ0 : ∀ m', (Sha512CtxMem (acc ++ bs) ctx ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ R0) m'
      → Q (BitVec.ofNat 64 (acc.length + bs.length), ()) m' := by
    intro m' hm'; have hmRe : (Sha512CtxMem (acc ++ bs) ctx ⋆ (bytes data bs ⋆ bytes (data +
      BitVec.ofNat 64 bs.length) sbsRest) ⋆ array64 kptr k512Words ⋆ R) m' := by
      dsimp only [R0] at hm'; exact sep_ac hm'
    rw [← hEqSbs] at hmRe; rw [hbsLen]; exact hQ m' hmRe
  rw [htotBv, hlenBv]; dsimp only [Func.wp, sha512CtxUpdateFn]; t_wp_unfold
  refine wp_join_group (fun (totA, datA, lenA, ()) mA => ∃ (accA bsA : List UInt8)
      (RA : Mem 64 → Prop), accA.length % 128 = 0 ∧ totA = BitVec.ofNat 64 accA.length ∧
      lenA = BitVec.ofNat 64 bsA.length ∧ bsA.length ≤ 2 ^ 64 ∧ accA.length + bsA.length =
      acc.length + bs.length ∧ accA ++ bsA = acc ++ bs ∧ (Sha512CtxMem accA ctx ⋆ bytes datA bsA ⋆
      array64 kptr k512Words ⋆ RA) mA ∧ (∀ m', (Sha512CtxMem (accA ++ bsA) ctx ⋆ bytes datA bsA ⋆
      array64 kptr k512Words ⋆ RA) m' → (Sha512CtxMem (acc ++ bs) ctx ⋆ bytes data bs ⋆
      array64 kptr k512Words ⋆ R0) m')) ?_ ?_
  · rintro _ ⟨totA, datA, lenA, ⟨⟩⟩ mA ⟨accA, bsA, RA, halA, rfl, rfl, hbsAFit, hsumA, _, hmA, hcA⟩
    dsimp only [Blocks.get_here]; t_wp_unfold; let q := bsA.length / 128; let rA := bsA.length % 128
    rw [bv64_lshr7_nat bsA.length (by omega), bv64_and127_nat bsA.length (by omega)]
    rw [sha512CtxMem_aligned halA] at hmA; let RB := region (ctx + 64) 128 ⋆ RA
    have hqbv : (BitVec.ofNat 64 q).toNat = q := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine stepCompB512_wp hCompB (init := sha512Chain accA) (bs := bsA) hqbv (by omega) hbsAFit
      (R := RB) (sep_upd_compB hmA) fun m1 hm1 => ?_
    t_wp_unfold; rw [bv64_shl7_nat q (by omega)]
    let fullA := bsA.take (128 * q); let tailA := bsA.drop (128 * q)
    have hfullALen : fullA.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
    have htailALen : tailA.length = rA := by dsimp [tailA, rA]; rw [List.length_drop]; omega
    have hEqBsA : bytes datA bsA =
        (bytes datA fullA ⋆ bytes (datA + BitVec.ofNat 64 (128 * q)) tailA) := by
      conv => lhs; rw [← List.take_append_drop (128 * q) bsA]
      rw [bytes_append_sep datA fullA tailA
        (by rw [← List.length_append]; dsimp only [fullA, tailA]
            rw [List.take_append_drop]; exact hbsAFit),
        hfullALen]
    have hreg128 : region (ctx + 64) 128 =
        (region (ctx + 64) rA ⋆ region (ctx + 64 + BitVec.ofNat 64 rA) (128 - rA)) := by
      have hs := region_split (a := ctx + 64) (n1 := rA) (n2 := 128 - rA) (by omega)
      rwa [show rA + (128 - rA) = 128 by omega] at hs
    let RC := region (ctx + 64 + BitVec.ofNat 64 rA) (128 - rA) ⋆ array64 ctx (sha512CompressBlocks
      q (sha512Chain accA) bsA 0).toList ⋆ bytes datA fullA ⋆ array64 kptr k512Words ⋆
      region (ctx + 192) 128 ⋆ RA
    have hrbv : (BitVec.ofNat 64 rA).toNat = rA := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine stepCopy512_wp hCopy hrbv (by rw [htailALen]; exact Nat.le_refl _) (by omega) (R := RC)
      (by dsimp only [RB] at hm1; rw [hEqBsA, hreg128] at hm1; exact sep_upd_copyA hm1)
      fun m2 hm2 => ?_
    t_wp_unfold; rw [List.take_of_length_le (by rw [htailALen]; exact Nat.le_refl _)] at hm2
    rw [bv64_add_nat accA.length bsA.length (by omega), hsumA]
    have ⟨hChainEq, hTailEq⟩ := sha512Chain_append_aligned accA bsA halA
    have hmodEq : (accA ++ bsA).length % 128 = rA := by rw [List.length_append]; dsimp [rA]; omega
    refine hQ0 m2 (hcA m2 ?_); dsimp only [Sha512CtxMem]; rw [hmodEq, hChainEq, hTailEq, hEqBsA]
    dsimp only [RC, tailA, q, rA] at hm2 ⊢; exact sep_ac hm2
  · intro JAligned hJ; t_wp_unfold; let r := acc.length % 128
    rw [bv64_and127_nat acc.length (by omega)]
    by_cases hr0 : r = 0
    · refine ⟨fun _ => ?_, fun hne => absurd (by dsimp [r] at hr0; rw [hr0]; rfl) hne⟩
      exact hJ (BitVec.ofNat 64 acc.length, data, BitVec.ofNat 64 bs.length, ()) m
        ⟨acc, bs, R0, hr0, rfl, rfl, by omega, rfl, rfl, hm0, fun _ h => h⟩
    · have hrNe : BitVec.ofNat 64 r ≠ 0 := fun h => hr0 (by
        have := congrArg BitVec.toNat h
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
      refine ⟨fun heq => absurd heq hrNe, fun _ => ?_⟩; let need := 128 - r
      rw [show (128 : BitVec 64) - BitVec.ofNat 64 r = BitVec.ofNat 64 need from
        bv64_sub_nat 128 r (by omega) (by decide)]
      by_cases hcan : need ≤ bs.length
      · rw [bv64_ule_nat need bs.length (by omega) (by omega), decide_eq_true hcan]
        refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
        have hneedBv : (BitVec.ofNat 64 need).toNat = need := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [Sha512CtxMem] at hm0
        let Rfill := array64 ctx (sha512Chain acc).toList ⋆ bytes (ctx + 64) (sha512Tail acc) ⋆
          region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R0
        refine stepCopy512_wp hCopy hneedBv hcan (by omega) (R := Rfill)
          (sep_upd_copyP hm0) fun m1 hm1 => ?_
        let fullBlk := sha512Tail acc ++ bs.take need
        have hfullBlkLen : fullBlk.length = 128 := by
          simp [fullBlk, sha512Tail_length, List.length_take_of_le hcan]; omega
        have hEqFull : bytes (ctx + 64) fullBlk = (bytes (ctx + 64) (sha512Tail acc) ⋆
            bytes (ctx + 64 + BitVec.ofNat 64 r) (bs.take need)) := by
          dsimp only [fullBlk]; rw [bytes_append_sep (ctx + 64) (sha512Tail acc) (bs.take need)
            (by rw [sha512Tail_length, List.length_take_of_le hcan]; omega), sha512Tail_length]
        have hmComp : (array64 ctx (sha512Chain acc).toList ⋆ bytes (ctx + 64) fullBlk ⋆
            array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ (bytes data bs ⋆ R0)) m1 := by
          rw [hEqFull]; exact sep_upd_compW hm1
        refine stepCompW512_wp hCompW (sha512Chain acc) fullBlk (bytes data bs ⋆ R0) hfullBlkLen
          hmComp fun m2 hm2 => ?_
        t_wp_unfold; let acc1 := acc ++ bs.take need; let bs1 := bs.drop need
        have ⟨hal1, hChain1, happ1⟩ := sha512Chain_fill_partial acc bs hcan
        have hacc1Len : acc1.length = acc.length + need := by
          simp [acc1, List.length_take_of_le hcan]
        have hbs1Len : bs1.length = bs.length - need := by simp [bs1]
        rw [bv64_add_nat acc.length need (by omega), bv64_sub_nat bs.length need hcan (by omega),
          ← hacc1Len, ← hbs1Len]
        have hEqBs1 : bytes data bs =
            (bytes data (bs.take need) ⋆ bytes (data + BitVec.ofNat 64 need) bs1) := by
          conv => lhs; rw [← List.take_append_drop need bs]
          rw [bytes_append_sep data (bs.take need) bs1
              (by rw [← List.length_append]; dsimp only [bs1]; rw [List.take_append_drop]; omega),
            List.length_take_of_le hcan]
        have hmReg := sep_bytes_to_region (a := ctx + 64) (n := 128) (R := array64 ctx
          (sha512Compress (sha512Chain acc) (Block512.ofBytesBE fullBlk)).toList ⋆
          array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ bytes data bs ⋆ R0)
          hfullBlkLen (sep_ac hm2)
        have hCh : sha512Chain acc1 =
            sha512Compress (sha512Chain acc) (Block512.ofBytesBE fullBlk 0) := by
          dsimp only [acc1, fullBlk, need, r]; exact hChain1
        have hmCtx1 : (Sha512CtxMem acc1 ctx ⋆ bytes (data + BitVec.ofNat 64 need) bs1 ⋆
            array64 kptr k512Words ⋆ (bytes data (bs.take need) ⋆ R0)) m2 := by
          rw [sha512CtxMem_aligned hal1, hCh]; rw [hEqBs1] at hmReg; exact sep_ac hmReg
        have happ' : acc1 ++ bs1 = acc ++ bs := by dsimp only [acc1, bs1, need, r]; exact happ1
        exact hJ _ m2 ⟨acc1, bs1, bytes data (bs.take need) ⋆ R0, hal1, rfl, rfl, by omega,
          by omega, happ', hmCtx1, fun m3 hm3 => by
            rw [← happ']
            have hm3' : (Sha512CtxMem (acc1 ++ bs1) ctx ⋆ (bytes data (bs.take need) ⋆
              bytes (data + BitVec.ofNat 64 need) bs1) ⋆ array64 kptr k512Words ⋆ R0) m3 :=
              sep_ac hm3
            rwa [← hEqBs1] at hm3'⟩
      · rw [bv64_ule_nat need bs.length (by omega) (by omega), decide_eq_false hcan]
        refine ⟨fun hfalse => Bool.noConfusion hfalse, fun _ => ?_⟩
        have hbsBv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [Sha512CtxMem] at hm0
        have hregSplit : region (ctx + 64 + BitVec.ofNat 64 r) (128 - r) = (region (ctx + 64 +
            BitVec.ofNat 64 r) bs.length ⋆ region (ctx + 64 + BitVec.ofNat 64 (r + bs.length))
            (128 - (r + bs.length))) := by
          have hs := region_split (a := ctx + 64 + BitVec.ofNat 64 r) (n1 := bs.length)
            (n2 := 128 - (r + bs.length)) (by omega)
          rw [show bs.length + (128 - (r + bs.length)) = 128 - r by omega,
            BitVec.add_assoc (ctx + 64), ← BitVec.ofNat_add] at hs; exact hs
        let Rshort := region (ctx + 64 + BitVec.ofNat 64 (r + bs.length)) (128 - (r + bs.length)) ⋆
          array64 ctx (sha512Chain acc).toList ⋆ bytes (ctx + 64) (sha512Tail acc) ⋆
          region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R0
        refine stepCopy512_wp hCopy (n := bs.length) hbsBv (Nat.le_refl _) (by omega) (R := Rshort)
          (by rw [show acc.length % 128 = r from rfl, hregSplit] at hm0; exact sep_upd_copyS hm0)
          fun m1 hm1 => ?_
        t_wp_unfold; rw [List.take_of_length_le (Nat.le_refl _)] at hm1
        rw [bv64_add_nat acc.length bs.length (by omega)]
        have ⟨hChainS, hTailS⟩ := sha512Chain_append_short acc bs (by omega)
        have hmodS : (acc ++ bs).length % 128 = r + bs.length := by
          rw [List.length_append]; dsimp [r] at *; omega
        have hEqTailS : bytes (ctx + 64) (sha512Tail (acc ++ bs)) = (bytes (ctx + 64)
            (sha512Tail acc) ⋆ bytes (ctx + 64 + BitVec.ofNat 64 r) bs) := by
          rw [hTailS,
            bytes_append_sep (ctx + 64) (sha512Tail acc) bs (by rw [sha512Tail_length]; omega),
            sha512Tail_length]
        refine hQ0 m1 ?_; dsimp only [Sha512CtxMem]; rw [hmodS, hChainS, hEqTailS]
        exact sep_upd_finS hm1
private theorem collapse_ctx320_512 {ctx : BitVec 64} {stW : List (BitVec 64)} {blkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hst : stW.length = 8) (hblk : blkBs.length = 128)
    (hm : (array64 ctx stW ⋆ bytes (ctx + 64) blkBs ⋆ region (ctx + 192) 128 ⋆ R) m) :
    (region ctx 320 ⋆ R) m := by
  have h1 := sep_array64_to_region (a := ctx) (n := 8)
    (R := bytes (ctx + 64) blkBs ⋆ region (ctx + 192) 128 ⋆ R) hst (by decide) (sep_ac hm)
  have h2 := sep_bytes_to_region (a := ctx + 64) (n := 128)
    (R := region ctx 64 ⋆ region (ctx + 192) 128 ⋆ R) hblk (sep_ac h1)
  have h3 := sep_region_merge (a := ctx) (n1 := 64) (n2 := 128) (R := region (ctx + 192) 128 ⋆ R)
    (by decide) (by rw [show BitVec.ofNat 64 64 = 64#64 from rfl]; exact sep_ac h2)
  rw [show (64 + 128 : Nat) = 192 from rfl] at h3
  exact sep_region_merge (a := ctx) (n1 := 192) (n2 := 128) (R := R) (by decide)
    (by rw [show BitVec.ofNat 64 192 = 192#64 from rfl]; exact sep_ac h3)
private theorem ctxFinal512_finish_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hStoreBe : Γ.Has "sha512_store_be" sha512StoreBeSpec)
    {out ctx kptr : BitVec 64} {s1 : State512} {pfx sfx : List UInt8}
    {hi lo : BitVec 64} {acc : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : pfx.length = 112) (hs : sfx.length = 16)
    (hfin : (sha512Compress s1 (Block512.ofBytesBE (pfx ++ u64ToBytesBE hi ++
      u64ToBytesBE lo))).toBytesBE = sha512 acc)
    (hm : (bytes (ctx + 64) (pfx ++ sfx) ⋆ (array64 ctx s1.toList ⋆ array64 kptr k512Words ⋆
      region (ctx + 192) 128 ⋆ region out 64 ⋆ R)) m)
    (hQ : ∀ m', (bytes out (sha512 acc) ⋆ region ctx 320 ⋆ array64 kptr k512Words ⋆ R) m' →
      Q () m') :
    let m1 := storeMem m i64 (ctx + 64#64 + 112#64) (bswapBits hi)
    storeOk m i64 (ctx + 64#64 + 112#64) ∧ storeOk m1 i64 (ctx + 64#64 + 120#64) ∧ wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w" (.var ctx, .var (ctx +
        64#64), .var kptr, .var (ctx + 192#64), ()) fun _ => .call (as := [i64, i64]) (bs := [])
        "sha512_store_be" (.var out, .var ctx, ()) fun _ => .ret ())
      (storeMem m1 i64 (ctx + 64#64 + 120#64) (bswapBits lo)) := by
  obtain ⟨hok1, hok2, hm3⟩ := store_u64_be_112_120_ext (buf := ctx + 64#64) hp hs hi lo hm
  let blk := pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo
  have hblkLen : blk.length = 128 := by simp [blk, hp, u64ToBytesBE_length]
  refine ⟨hok1, hok2, stepCompW512_wp hCompW s1 blk (region out 64 ⋆ R) hblkLen
    (by dsimp only [blk]; exact sep_ac hm3) fun m4 hm4 => ?_⟩
  let stFin := sha512Compress s1 (Block512.ofBytesBE blk)
  refine wp_call_has hStoreBe (fun () m5 => (bytes out stFin.toBytesBE ⋆ array64 ctx stFin.toList ⋆
      (bytes (ctx + 64) blk ⋆ region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R)) m5)
    ⟨stFin, bytes (ctx + 64) blk ⋆ region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R,
      by dsimp only [stFin, vals, Arg.val]; exact sep_ac hm4, fun _ h => h⟩ fun () m5 hm5 => ?_
  t_wp_unfold; rw [show stFin.toBytesBE = sha512 acc from hfin] at hm5
  exact hQ m5 (sep_ac (collapse_ctx320_512 (ctx := ctx) (stW := stFin.toList) (blkBs := blk)
    (state512_toList_length _) hblkLen (R := bytes out (sha512 acc) ⋆ array64 kptr k512Words ⋆ R)
    (sep_ac hm5)))
@[expose] public def sha512CtxFinalSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out, ctx, total, kptr, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop), total.toNat = acc.length ∧ acc.length < 2 ^ 61 ∧
      (region out 64 ⋆ Sha512CtxMem acc ctx ⋆ array64 kptr k512Words ⋆ R) m ∧
      ∀ m', (bytes out (sha512 acc) ⋆ region ctx 320 ⋆ array64 kptr k512Words ⋆ R) m' → Q () m'
public theorem sha512CtxFinal_wp {Γ : Env}
    (hStoreBe : Γ.Has "sha512_store_be" sha512StoreBeSpec)
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) :
    ∀ xs m Q X, sha512CtxFinalSpec xs m Q X → Func.wp Γ sha512CtxFinalFn.body xs m Q X := by
  rintro ⟨out, ctx, total, kptr, ⟨⟩⟩ m Q X ⟨acc, R, htotEq, haccLt, hm, hQ⟩
  rw [show total = BitVec.ofNat 64 acc.length from
    BitVec.eq_of_toNat_eq (by rw [htotEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
  let r := acc.length % 128; let tail := sha512Tail acc
  have htailLen : tail.length = r := sha512Tail_length acc
  have hrLt : r < 128 := Nat.mod_lt _ (by decide)
  let hi := BitVec.ofNat 64 (8 * acc.length / 2 ^ 64); let lo := BitVec.ofNat 64 (8 * acc.length)
  have hhi_eq : (BitVec.ofNat 64 acc.length >>> 61 : BitVec 64) = hi := by
    rw [bv64_ushiftRight61_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlo_eq : BitVec.ofNat 64 (8 * (BitVec.ofNat 64 acc.length).toNat) = lo := by
    simp only [lo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64)]
  dsimp only [Func.wp, sha512CtxFinalFn]; t_wp_unfold
  rw [bv64_and127_nat acc.length (by omega)]; dsimp only [Sha512CtxMem] at hm
  have hreg1 : region (ctx + 64 + BitVec.ofNat 64 r) (128 - r) = (region (ctx + 64 +
      BitVec.ofNat 64 r) 1 ⋆ region (ctx + 64 + BitVec.ofNat 64 r + 1) (127 - r)) := by
    have hs := region_split (a := ctx + 64 + BitVec.ofNat 64 r) (n1 := 1) (n2 := 127 - r) (by omega)
    rwa [show 1 + (127 - r) = 128 - r by omega] at hs
  rw [show acc.length % 128 = r from rfl, show sha512Tail acc = tail from rfl, hreg1] at hm
  obtain ⟨hok80, hm1⟩ := store_region1_u8 0x80 (sep_ac hm : (region (ctx + 64 + BitVec.ofNat 64 r) 1
    ⋆ (region out 64 ⋆ array64 ctx (sha512Chain acc).toList ⋆ bytes (ctx + 64) tail ⋆ region (ctx +
      64 + BitVec.ofNat 64 r + 1) (127 - r) ⋆ region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆
      R)) m)
  refine ⟨hok80, ?_⟩
  rw [show (BitVec.ofNat 64 r).ult 112 = decide (r < 112) by
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]]
  have hstream := sha512_eq_stream_final acc; dsimp only at hstream
  rw [show sha512Tail acc = tail from rfl, show tail.length = r from htailLen] at hstream
  have hpad80 : ∀ k, tail.length + 1 + k ≤ 128 → bytes (ctx + 64) (tail ++ [0x80] ++
      List.replicate k 0) = (bytes (ctx + 64) tail ⋆ bytes (ctx + 64 + BitVec.ofNat 64 r) [0x80] ⋆
      bytes (ctx + 64 + BitVec.ofNat 64 r + 1) (List.replicate k 0)) := fun k hk => by
    have hlen1 : (tail ++ [0x80]).length = r + 1 := by simp [htailLen]
    have haddr1 : ctx + 64 + BitVec.ofNat 64 (r + 1) = ctx + 64 + BitVec.ofNat 64 r + 1 := by
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc (ctx + 64),
        bv64_add_nat r 1 (by omega)]
    rw [bytes_append_sep (ctx + 64) (tail ++ [0x80]) (List.replicate k 0) (by simp; omega),
      hlen1, haddr1, bytes_append_sep (ctx + 64) tail [0x80] (by simp [htailLen]; omega), htailLen]
  rw [hhi_eq, hlo_eq]
  by_cases hr112 : r < 112
  · rw [decide_eq_true hr112]; refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
    rw [show (111 : BitVec 64) = BitVec.ofNat 64 111 from rfl, bv64_sub_nat 111 r (by omega)
      (by decide)]
    have hz1Bv : (BitVec.ofNat 64 (111 - r)).toNat = 111 - r := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hreg111 : region (ctx + 64 + BitVec.ofNat 64 r + 1) (127 - r) = (region (ctx + 64 +
        BitVec.ofNat 64 r + 1) (111 - r) ⋆ region (ctx + 64 + 112) 16) := by
      have hs := region_split (a := ctx + 64 + BitVec.ofNat 64 r + 1) (n1 := 111 - r) (n2 := 16)
        (by omega)
      have hp112 : ctx + 64 + BitVec.ofNat 64 r + 1 + BitVec.ofNat 64 (111 - r) =
          ctx + 64 + 112 := by
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc (ctx + 64),
          bv64_add_nat r 1 (by omega), BitVec.add_assoc (ctx + 64), bv64_add_nat (r + 1) (111 - r)
          (by omega), show r + 1 + (111 - r) = 112 by omega]; rfl
      rw [show (111 - r) + 16 = 127 - r by omega, hp112] at hs; exact hs
    rw [hreg111] at hm1
    let Rz1 := region (ctx + 64 + 112) 16 ⋆ bytes (ctx + 64 + BitVec.ofNat 64 r) [0x80] ⋆
      bytes (ctx + 64) tail ⋆ region out 64 ⋆ array64 ctx (sha512Chain acc).toList ⋆
      region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R
    refine stepMemzero512_wp hZero hz1Bv (R := Rz1) (sep_fin_z1 hm1)
      fun m2 hm2 => ?_
    obtain ⟨sfx, hsfxLen, hm2s⟩ := sep_region_to_bytes (a := ctx + 64 + 112) (n := 16)
      (R := bytes (ctx + 64 + BitVec.ofNat 64 r + 1) (List.replicate (111 - r) 0) ⋆
        bytes (ctx + 64 + BitVec.ofNat 64 r) [0x80] ⋆ bytes (ctx + 64) tail ⋆ region out 64 ⋆
        array64 ctx (sha512Chain acc).toList ⋆ region (ctx + 192) 128 ⋆ array64 kptr k512Words ⋆ R)
      (sep_fin_s1 hm2)
    let pfx := tail ++ [0x80] ++ List.replicate (111 - r) 0
    have hpfxLen : pfx.length = 112 := by simp [pfx, htailLen]; omega
    have hEqBlk : bytes (ctx + 64) (pfx ++ sfx) =
        (bytes (ctx + 64) pfx ⋆ bytes (ctx + 64 + 112) sfx) := by
      rw [bytes_append_sep (ctx + 64) pfx sfx (by omega), hpfxLen]; rfl
    have hm2b : (bytes (ctx + 64) (pfx ++ sfx) ⋆ (array64 ctx (sha512Chain acc).toList ⋆
        array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 64 ⋆ R)) m2 := by
      rw [hEqBlk, hpad80 (111 - r) (by omega)]; exact sep_ac hm2s
    have hfinEq : (sha512Compress (sha512Chain acc) (Block512.ofBytesBE (pfx ++ u64ToBytesBE hi ++
        u64ToBytesBE lo))).toBytesBE = sha512 acc := by
      rw [ite_eq_left hr112] at hstream
      rw [show pfx = tail ++ [0x80] ++ List.replicate (111 - tail.length) 0 by
        simp [pfx, htailLen], finalizeTail_bytes_short tail (htailLen ▸ hr112) hi lo]
      exact hstream
    exact ctxFinal512_finish_wp hCompW hStoreBe hpfxLen hsfxLen hfinEq hm2b hQ
  · rw [decide_eq_false hr112]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
    rw [show (127 : BitVec 64) = BitVec.ofNat 64 127 from rfl, bv64_sub_nat 127 r (by omega)
      (by decide)]
    have hz2Bv : (BitVec.ofNat 64 (127 - r)).toNat = 127 - r := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let Rz2 := bytes (ctx + 64 + BitVec.ofNat 64 r) [0x80] ⋆ bytes (ctx + 64) tail ⋆
      region out 64 ⋆ array64 ctx (sha512Chain acc).toList ⋆ region (ctx + 192) 128 ⋆
      array64 kptr k512Words ⋆ R
    refine stepMemzero512_wp hZero hz2Bv (R := Rz2) (sep_fin_z2 hm1)
      fun m2 hm2 => ?_
    let blk1 := tail ++ [0x80] ++ List.replicate (127 - r) 0
    have hblk1Len : blk1.length = 128 := by simp [blk1, htailLen]; omega
    have hm2b : (array64 ctx (sha512Chain acc).toList ⋆ bytes (ctx + 64) blk1 ⋆
        array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ (region out 64 ⋆ R)) m2 := by
      dsimp only [blk1]; rw [hpad80 (127 - r) (by omega)]; exact sep_fin_b1 hm2
    refine stepCompW512_wp hCompW (sha512Chain acc) blk1 (region out 64 ⋆ R) hblk1Len hm2b
      fun m3 hm3 => ?_
    have hblk1_eq : Block512.ofBytesBE blk1 = packPaddedBlock tail 0x80 := by
      dsimp only [blk1]; rw [← htailLen]; exact finalizeTail_bytes_long tail (htailLen ▸ hrLt)
    rw [hblk1_eq] at hm3
    let stMid := sha512Compress (sha512Chain acc) (packPaddedBlock tail 0x80)
    have hm3_sp : (region (ctx + 64) 112 ⋆ region (ctx + 64 + 112) 16 ⋆ array64 ctx stMid.toList ⋆
        array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 64 ⋆ R) m3 := by
      have hr := sep_bytes_to_region (a := ctx + 64) (n := 128) (R := array64 ctx stMid.toList ⋆
        array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 64 ⋆ R) hblk1Len (sep_ac hm3)
      have hsp := sep_region_split (a := ctx + 64) (n1 := 112) (n2 := 16) (by decide) hr
      exact sep_fin_sp hsp
    refine stepMemzero512_wp hZero (n := 112) rfl
      (R := region (ctx + 64 + 112) 16 ⋆ array64 ctx stMid.toList ⋆ array64 kptr k512Words ⋆
        region (ctx + 192) 128 ⋆ region out 64 ⋆ R) (sep_fin_z112 hm3_sp) fun m4 hm4 => ?_
    obtain ⟨sfx2, hsfx2Len, hm4s⟩ := sep_region_to_bytes (a := ctx + 64 + 112) (n := 16)
      (R := bytes (ctx + 64) (List.replicate 112 0) ⋆ array64 ctx stMid.toList ⋆
        array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 64 ⋆ R) (sep_ac hm4)
    have hEqBlk2 : bytes (ctx + 64) (List.replicate 112 0 ++ sfx2) =
        (bytes (ctx + 64) (List.replicate 112 0) ⋆ bytes (ctx + 64 + 112) sfx2) := by
      rw [bytes_append_sep (ctx + 64) (List.replicate 112 0) sfx2 (by simp [hsfx2Len]),
        List.length_replicate]; rfl
    have hm4b : (bytes (ctx + 64) (List.replicate 112 0 ++ sfx2) ⋆ (array64 ctx stMid.toList ⋆
        array64 kptr k512Words ⋆ region (ctx + 192) 128 ⋆ region out 64 ⋆ R)) m4 := by
      rw [hEqBlk2]; exact sep_ac hm4s
    have hfinEq2 : (sha512Compress stMid (Block512.ofBytesBE (List.replicate 112 0 ++
        u64ToBytesBE hi ++ u64ToBytesBE lo))).toBytesBE = sha512 acc := by
      rw [ite_eq_right hr112] at hstream
      rw [lenOnlyBlock_ofBytesBE hi lo]; exact hstream
    exact ctxFinal512_finish_wp hCompW hStoreBe List.length_replicate hsfx2Len hfinEq2 hm4b hQ
@[expose] public def hmacNormKey512Spec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (kblk, key, klen, kptr, work, ()) m Q _ =>
    ∃ (kbs : List UInt8) (R : Mem 64 → Prop),
      klen.toNat = kbs.length ∧ kbs.length < maxMsgBytes ∧
      (region kblk 128 ⋆ bytes key kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ R) m ∧
      ∀ m', (bytes kblk (hmacNormalizeKey kbs) ⋆ bytes key kbs ⋆ array64 kptr k512Words ⋆
        region work 320 ⋆ R) m' → Q () m'
public theorem hmacNormKey512_wp {Γ : Env}
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec)
    (hHashK : Γ.Has "sha512_hash_k" sha512HashKSpec)
    (hCopy : Γ.Has "sha512_copy_bytes" sha512CopyBytesSpec) :
    ∀ xs m Q X, hmacNormKey512Spec xs m Q X → Func.wp Γ hmacNormKey512Fn.body xs m Q X := by
  rintro ⟨kblk, key, klen, kptr, work, ⟨⟩⟩ m Q X ⟨kbs, R, hklen, hkok, hm, hQ⟩
  dsimp only [Func.wp, hmacNormKey512Fn]
  refine stepMemzero512_wp hZero (n := 128) rfl
    (R := bytes key kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ R) (sep_ac hm) fun m1 hm1 => ?_
  t_wp_unfold; have hugt := bv64_ugt_const klen (c := 128) (by decide)
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have h128 : 128 < kbs.length := hklen ▸ hugt.1 hgt
    have hsp := bytes_split_at kblk (List.replicate 128 0) 64
      (by rw [List.length_replicate]; decide) (by rw [List.length_replicate]; decide)
    rw [List.take_replicate, List.drop_replicate] at hsp
    have hm1' := hm1; rw [hsp] at hm1'
    have hm1r := sep_bytes_to_region (a := kblk) (n := 64)
      (R := bytes (kblk + 64) (List.replicate 64 0) ⋆ bytes key kbs ⋆ array64 kptr k512Words ⋆
        region work 320 ⋆ R) List.length_replicate (sep_ac hm1')
    refine wp_call_has hHashK (fun r m2 => r = (1#64, ()) ∧ (bytes kblk (sha512 kbs) ⋆
        bytes key kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆
        (bytes (kblk + 64) (List.replicate 64 0) ⋆ R)) m2)
      (by dsimp only [vals, Arg.val]; rw [sha512HashKSpec, ite_eq_left (hklen.symm ▸ hkok)]
          exact ⟨kbs, bytes (kblk + 64) (List.replicate 64 0) ⋆ R, hklen.symm, sep_ac hm1r,
            fun _ h => ⟨rfl, h⟩⟩) ?_
    rintro _ m2 ⟨rfl, hm2⟩; t_wp_unfold
    have hnorm : bytes kblk (hmacNormalizeKey kbs) =
        (bytes kblk (sha512 kbs) ⋆ bytes (kblk + 64) (List.replicate 64 0)) := by
      rw [show hmacNormalizeKey kbs = sha512 kbs ++ List.replicate 64 0 by
            dsimp only [hmacNormalizeKey]; rw [ite_eq_left h128, sha512_length],
        bytes_append_sep kblk _ _ (by simp [sha512_length]), sha512_length]; rfl
    exact hQ m2 (by rw [hnorm]; exact sep_ac hm2)
  · have hle128 : kbs.length ≤ 128 := by have := hugt.2 hle; omega
    have hsp := bytes_split_at kblk (List.replicate 128 0) kbs.length (by simp; omega) (by simp)
    rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left hle128] at hsp
    have hm1' := hm1; rw [hsp] at hm1'
    have hm1r := sep_bytes_to_region (a := kblk) (n := kbs.length)
      (R := bytes (kblk + BitVec.ofNat 64 kbs.length) (List.replicate (128 - kbs.length) 0) ⋆
        bytes key kbs ⋆ array64 kptr k512Words ⋆ region work 320 ⋆ R) List.length_replicate
      (sep_ac hm1')
    refine stepCopy512_wp hCopy hklen (Nat.le_refl _) (by omega)
      (R := bytes (kblk + BitVec.ofNat 64 kbs.length) (List.replicate (128 - kbs.length) 0) ⋆
        array64 kptr k512Words ⋆ region work 320 ⋆ R) (sep_ac hm1r) fun m2 hm2 => ?_
    t_wp_unfold; rw [List.take_length] at hm2
    have hnorm : bytes kblk (hmacNormalizeKey kbs) =
        (bytes kblk kbs ⋆ bytes (kblk + BitVec.ofNat 64 kbs.length)
          (List.replicate (128 - kbs.length) 0)) := by
      rw [show hmacNormalizeKey kbs = kbs ++ List.replicate (128 - kbs.length) 0 by
            dsimp only [hmacNormalizeKey]; rw [ite_eq_right (by omega)],
        bytes_append_sep kblk _ _ (by simp; omega)]
    exact hQ m2 (by rw [hnorm]; exact sep_ac hm2)
@[expose] public def hmacOuterHash512Spec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (out, opad, idig, kptr, ctx, ()) m Q _ =>
    ∃ (opadBs idigBs : List UInt8) (R : Mem 64 → Prop),
      opadBs.length = 128 ∧ idigBs.length = 64 ∧
      (region out 64 ⋆ bytes opad opadBs ⋆ bytes idig idigBs ⋆
        array64 kptr k512Words ⋆ region ctx 320 ⋆ R) m ∧
      ∀ m', (bytes out (sha512 (opadBs ++ idigBs)) ⋆ bytes opad opadBs ⋆
        bytes idig idigBs ⋆ array64 kptr k512Words ⋆ region ctx 320 ⋆ R) m' → Q () m'
private theorem stepInitCtx512_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hIv : Γ.Has "sha512_init_iv" sha512InitIvSpec) {ctx : BitVec 64} (R : Mem 64 → Prop)
    {k : Tup Val [] → Expr Val Cont rs} (hm : (region ctx 320 ⋆ R) m)
    (hk : ∀ m', (Sha512CtxMem [] ctx ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var ctx, ()) k) m := by
  have hm_sp := sep_region_split (a := ctx) (n1 := 64) (n2 := 256) (R := R) (by decide)
    (by rw [show (64 + 256 : Nat) = 320 from rfl]; exact hm)
  refine wp_call_has hIv (fun () m' => (array64 ctx initState512.toList ⋆
      region (ctx + BitVec.ofNat 64 64) 256 ⋆ R) m')
    ⟨region (ctx + BitVec.ofNat 64 64) 256 ⋆ R, by dsimp only [vals, Arg.val]; exact sep_ac hm_sp,
      by dsimp only [vals, Arg.val]; exact fun _ h => sep_ac h⟩ fun () m' hm' => ?_
  have hsp := region_split (a := ctx + BitVec.ofNat 64 64) (n1 := 128) (n2 := 128) (by decide)
  rw [show (128 + 128 : Nat) = 256 by decide, BitVec.add_assoc, ← BitVec.ofNat_add] at hsp
  rw [hsp] at hm'; exact hk m' (by rw [sha512CtxMem_nil]; exact sep_ac hm')
private theorem stepFinal512_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hFin : Γ.Has "sha512_ctx_final" sha512CtxFinalSpec) {out ctx tot kptr : BitVec 64}
    (acc : List UInt8) (R : Mem 64 → Prop) (htot : tot.toNat = acc.length)
    (hlt : acc.length < 2 ^ 61)
    (hm : (region out 64 ⋆ Sha512CtxMem acc ctx ⋆ array64 kptr k512Words ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ m', (bytes out (sha512 acc) ⋆ region ctx 320 ⋆ array64 kptr k512Words ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha512_ctx_final" (as := [i64, i64, i64, i64]) (bs := [])
      (.var out, .var ctx, .var tot, .var kptr, ()) k) m :=
  wp_call_has hFin (fun () m' => (bytes out (sha512 acc) ⋆ region ctx 320 ⋆ array64 kptr
      k512Words ⋆ R) m') ⟨acc, R, htot, hlt, hm, fun _ h => h⟩ (fun () => hk)
private theorem stepUpdate512_full_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hUpd : Γ.Has "sha512_ctx_update" sha512CtxUpdateSpec)
    {ctx tot data len kptr : BitVec 64} (acc sbs : List UInt8) (R : Mem 64 → Prop)
    (htot : tot.toNat = acc.length) (hlen : len.toNat = sbs.length) (hfit : sbs.length ≤ 2 ^ 64)
    (hbound : acc.length + sbs.length < 2 ^ 61)
    (hm : (Sha512CtxMem acc ctx ⋆ bytes data sbs ⋆ array64 kptr k512Words ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (Sha512CtxMem (acc ++ sbs) ctx ⋆ bytes data sbs ⋆ array64 kptr k512Words ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 (acc.length + sbs.length), ())) m') :
    wp Γ Q X (.call "sha512_ctx_update" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (.var ctx, .var tot, .var data, .var len, .var kptr, ()) k) m :=
  wp_call_has hUpd (fun r m' => r = (BitVec.ofNat 64 (acc.length + sbs.length), ()) ∧
      (Sha512CtxMem (acc ++ sbs) ctx ⋆ bytes data sbs ⋆ array64 kptr k512Words ⋆ R) m')
    ⟨acc, sbs, R, htot, Nat.le_of_eq hlen, hfit, hlen ▸ hbound, hm, fun m' hm' => by
      dsimp only [vals, Arg.val] at hm' ⊢
      rw [hlen] at hm' ⊢; rw [List.take_of_length_le (Nat.le_refl _)] at hm'; exact ⟨rfl, hm'⟩⟩
    fun ⟨_, ⟨⟩⟩ m' ⟨hr, hm'⟩ => hr ▸ hk m' hm'
public theorem hmacOuterHash512_wp {Γ : Env}
    (hInitIv : Γ.Has "sha512_init_iv" sha512InitIvSpec)
    (hUpdate : Γ.Has "sha512_ctx_update" sha512CtxUpdateSpec)
    (hFinal : Γ.Has "sha512_ctx_final" sha512CtxFinalSpec) :
    ∀ xs m Q X, hmacOuterHash512Spec xs m Q X → Func.wp Γ hmacOuterHash512Fn.body xs m Q X := by
  rintro ⟨out, opad, idig, kptr, ctx, ⟨⟩⟩ m Q X ⟨opadBs, idigBs, R, hopLen, hidLen, hm, hQ⟩
  dsimp only [Func.wp, hmacOuterHash512Fn]
  refine stepInitCtx512_wp hInitIv
    (bytes opad opadBs ⋆ bytes idig idigBs ⋆ array64 kptr k512Words ⋆ region out 64 ⋆ R)
    (sep_ac hm) fun m1 hm1 => ?_
  refine stepUpdate512_full_wp hUpdate [] opadBs (bytes idig idigBs ⋆ region out 64 ⋆ R) rfl
    (by simp [hopLen]) (by rw [hopLen]; decide) (by simp [hopLen]) (sep_ac hm1) _ fun m2 hm2 => ?_
  refine stepUpdate512_full_wp hUpdate opadBs idigBs (bytes opad opadBs ⋆ region out 64 ⋆ R)
    (by dsimp [Arg.val]; simp [hopLen]) (by simp [hidLen]) (by rw [hidLen]; decide)
    (by simp [hopLen, hidLen]) (sep_ac hm2) _ fun m3 hm3 => ?_
  refine stepFinal512_wp hFinal (opadBs ++ idigBs) (bytes opad opadBs ⋆ bytes idig idigBs ⋆ R)
    (by dsimp [Arg.val]; rw [List.length_append, hopLen, hidLen]; rfl)
    (by rw [List.length_append, hopLen, hidLen]; decide) (sep_ac hm3) fun m4 hm4 => ?_
  t_wp_unfold; exact hQ m4 (sep_ac hm4)
@[expose] public def hmacSha512VerifySpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (tag, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ (tbs kbs mbs : List UInt8) (R : Mem 64 → Prop),
        tbs.length = 64 ∧ klen.toNat = kbs.length ∧ mlen.toNat = mbs.length ∧
        (bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
          region work hmacSha512VerifyWorkBytes ⋆ R) m ∧
        ∀ m', (bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
          region work hmacSha512VerifyWorkBytes ⋆ R) m' →
          Q (if tbs = hmacSha512 kbs mbs then 1#64 else 0#64, ()) m'
    else Q (0#64, ()) m
public theorem hmacSha512Verify_wp {Γ : Env}
    (hHmac : Γ.Has "hmac_sha512" hmacSha512Spec)
    (hCtEq : Γ.Has "ct_eq64" ctEq64Spec)
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec) :
    ∀ xs m Q X, hmacSha512VerifySpec xs m Q X → Func.wp Γ hmacSha512VerifyFn.body xs m Q X := by
  rintro ⟨tag, key, klen, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hmacSha512VerifyFn]; t_wp_unfold; dsimp only [hmacSha512VerifySpec] at hspec
  by_cases hok : klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec; rcases hspec with ⟨tbs, kbs, mbs, R, htlen, hklen, hmlen, hm, hQ⟩
    have hsp := sep_region_split (a := work) (n1 := 64) (n2 := hmacWorkBytes)
      (R := bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) (by decide)
      (by rw [show (64 + hmacWorkBytes : Nat) = hmacSha512VerifyWorkBytes from rfl]
          exact sep_ac hm)
    refine wp_call_has hHmac (fun (ok, ()) m1 => ok = 1#64 ∧ (bytes work (hmacSha512 kbs mbs) ⋆
        bytes key kbs ⋆ bytes msg mbs ⋆ region (work + 64) hmacWorkBytes ⋆
        (bytes tag tbs ⋆ R)) m1)
      (by dsimp [hmacSha512Spec, vals, Arg.val]; rw [ite_eq_left hok]
          rw [show work + BitVec.ofNat 64 64 = work + 64 from rfl] at hsp
          exact ⟨kbs, mbs, bytes tag tbs ⋆ R, hklen.symm, hmlen.symm, sep_ac hsp,
            fun _ h => ⟨rfl, h⟩⟩) ?_
    rintro ⟨ok, ⟨⟩⟩ m1 ⟨hok1, hm1⟩; subst hok1; t_wp_unfold
    refine ⟨fun h10 => absurd h10 (by decide), fun _ => ?_⟩
    let Rcmp := bytes key kbs ⋆ bytes msg mbs ⋆ region (work + 64) hmacWorkBytes ⋆ R
    refine wp_call_has hCtEq (fun (eqv, ()) m2 => eqv = (if tbs = hmacSha512 kbs mbs then 1#64
        else 0#64) ∧ m2 = m1) ⟨tbs, hmacSha512 kbs mbs, Rcmp, htlen, hmacSha512_length _ _,
      by dsimp only [Rcmp, vals, Arg.val]; exact sep_ac hm1, ⟨rfl, rfl⟩⟩ ?_
    rintro ⟨eqv, ⟨⟩⟩ m2 ⟨heqv, hm2Eq⟩; subst m2
    have hmZ := sep_bytes_to_region (a := work) (n := 64) (R := bytes key kbs ⋆ bytes msg mbs ⋆
      region (work + 64) hmacWorkBytes ⋆ bytes tag tbs ⋆ R) (hmacSha512_length kbs mbs) (sep_ac hm1)
    refine stepMemzero512_wp hZero (n := 64) rfl hmZ fun m3 hm3 => ?_; t_wp_unfold
    have hr64 := sep_bytes_to_region (a := work) (n := 64) (R := bytes key kbs ⋆ bytes msg mbs ⋆
      region (work + 64) hmacWorkBytes ⋆ bytes tag tbs ⋆ R) List.length_replicate hm3
    have hm3m := sep_region_merge (a := work) (n1 := 64) (n2 := hmacWorkBytes)
      (R := bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) (by decide)
      (by rw [show work + BitVec.ofNat 64 64 = work + 64 from rfl]; exact sep_ac hr64)
    rw [heqv]; exact hQ m3 (sep_ac hm3m)
  · rw [ite_eq_right hok] at hspec
    refine wp_call_has hHmac (fun (ok, ()) m1 => ok = 0#64 ∧ m1 = m)
      (by dsimp [hmacSha512Spec, vals, Arg.val]; rw [ite_eq_right hok]; exact ⟨rfl, rfl⟩) ?_
    rintro ⟨ok, ⟨⟩⟩ m1 ⟨hok0, hm1Eq⟩; subst hok0 hm1Eq; t_wp_unfold
    exact ⟨fun _ => hspec, fun hne => absurd rfl hne⟩
/-- BoringSSL `(secret, salt)`-order specification for `hkdf_extract_sha512_bssl`. -/
@[expose] public def hkdfExtractSha512BsslSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, secret, seclen, salt, slen, wk, ()) m Q _ =>
    if slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes then
      ∃ secBs saltBs R, secBs.length = seclen.toNat ∧ saltBs.length = slen.toNat ∧
        (region prk 64 ⋆ bytes secret secBs ⋆ bytes salt saltBs ⋆ region wk hmacWorkBytes ⋆ R) m ∧
        ∀ m', (bytes prk (hkdfExtractSha512Bssl secBs saltBs) ⋆ bytes secret secBs ⋆
          bytes salt saltBs ⋆ region wk hmacWorkBytes ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem hkdfExtractSha512Bssl_wp {Γ : Env}
    (hHmac : Γ.Has "hmac_sha512" hmacSha512Spec) :
    ∀ xs m Q X, hkdfExtractSha512BsslSpec xs m Q X →
      Func.wp Γ hkdfExtractSha512BsslFn.body xs m Q X := by
  rintro ⟨prk, secret, seclen, salt, slen, wk, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExtractSha512BsslFn]
  refine wp_call_has hHmac Q ?_ (fun ⟨r, ⟨⟩⟩ m' hm' => by t_wp_unfold; exact hm')
  dsimp only [vals, Arg.val, hkdfExtractSha512BsslSpec, hmacSha512Spec, hkdfExtractSha512Bssl]
    at hspec ⊢
  split at hspec
  · next hok =>
    rw [ite_eq_left hok]; rcases hspec with ⟨secBs, saltBs, R, hsec, hsalt, hm, hQ⟩
    exact ⟨saltBs, secBs, R, hsalt, hsec, sep_ac hm, fun m' hm' => hQ m' (sep_ac hm')⟩
  · next hno => rwa [ite_eq_right hno]

/-! ## 4. RFC 5869 §2.3 `hkdf_expand_sha512` (Permitting `prk_len < 64`!) -/
/-- Valid length predicate for `hkdf_expand_sha512` (BoringSSL: NO `prk_len ≥ 64` floor!). -/
@[expose] public def hkdfExpandValid512 (okmLen prkLen infoLen : BitVec 64) : Prop :=
  okmLen.toNat ≤ hkdfMaxOkmBytes512 ∧ prkLen.toNat < maxMsgBytes ∧ infoLen.toNat < maxMsgBytes
public instance (okmLen prkLen infoLen : BitVec 64) :
    Decidable (hkdfExpandValid512 okmLen prkLen infoLen) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
@[expose] public def hkdfExpandSha512Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, okmLen, prk, prkLen, info, infoLen, ()) m Q _ =>
    if hkdfExpandValid512 okmLen prkLen infoLen then
      ∃ (pbs ibs : List UInt8) (R : Mem 64 → Prop),
        pbs.length = prkLen.toNat ∧ ibs.length = infoLen.toNat ∧
        (region outWs (okmLen.toNat + hkdfExpandWorkBytes512) ⋆ bytes prk pbs ⋆
          bytes info ibs ⋆ R) m ∧
        ∀ m', (bytes outWs (hkdfExpandSha512 pbs ibs okmLen.toNat) ⋆
          bytes (outWs + okmLen) (List.replicate hkdfExpandWorkBytes512 0) ⋆
          bytes prk pbs ⋆ bytes info ibs ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
private theorem split_work1392 (ws : BitVec 64) :
    region ws hkdfExpandWorkBytes512 =
      (region ws 640 ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆
        region (ws + 1088) 128 ⋆ region (ws + 1216) 64 ⋆ region (ws + 1280) 64 ⋆
        region (ws + 1344) 1 ⋆ region (ws + 1345) 47) := by
  rw [show hkdfExpandWorkBytes512 = 640 + (320 + (128 + (128 + (64 + (64 + (1 + 47)))))) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩
private theorem collapse_work1392 {ws : BitVec 64} {k0 padBs idigBs tbufBs ctrBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hk0 : k0.length = 128) (hpad : padBs.length = 128)
    (hidig : idigBs.length = 64) (htbuf : tbufBs.length = 64) (hctr : ctrBs.length = 1)
    (hm : (array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
      bytes (ws + 1088) padBs ⋆ bytes (ws + 1216) tbufBs ⋆ bytes (ws + 1280) idigBs ⋆
      bytes (ws + 1344) ctrBs ⋆ region (ws + 1345) 47 ⋆ R) m) :
    (region ws hkdfExpandWorkBytes512 ⋆ R) m := by
  have r0 := sep_array64_to_region (a := ws) (n := 80) (R := region (ws + 640) 320 ⋆
    bytes (ws + 960) k0 ⋆ bytes (ws + 1088) padBs ⋆ bytes (ws + 1216) tbufBs ⋆
    bytes (ws + 1280) idigBs ⋆ bytes (ws + 1344) ctrBs ⋆ region (ws + 1345) 47 ⋆ R)
    k512Words_length (by decide) (sep_ac hm)
  have r1 := sep_bytes_to_region (a := ws + 960) (n := 128) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ bytes (ws + 1088) padBs ⋆ bytes (ws + 1216) tbufBs ⋆
    bytes (ws + 1280) idigBs ⋆ bytes (ws + 1344) ctrBs ⋆ region (ws + 1345) 47 ⋆ R) hk0
    (by rw [show (8 * 80 : Nat) = 640 from rfl] at r0; exact sep_ac r0)
  have r2 := sep_bytes_to_region (a := ws + 1088) (n := 128) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆ bytes (ws + 1216) tbufBs ⋆
    bytes (ws + 1280) idigBs ⋆ bytes (ws + 1344) ctrBs ⋆ region (ws + 1345) 47 ⋆ R) hpad
    (sep_ac r1)
  have r3 := sep_bytes_to_region (a := ws + 1216) (n := 64) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆
    bytes (ws + 1280) idigBs ⋆ bytes (ws + 1344) ctrBs ⋆ region (ws + 1345) 47 ⋆ R) htbuf
    (sep_ac r2)
  have r4 := sep_bytes_to_region (a := ws + 1280) (n := 64) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆
    region (ws + 1216) 64 ⋆ bytes (ws + 1344) ctrBs ⋆ region (ws + 1345) 47 ⋆ R) hidig
    (sep_ac r3)
  have r5 := sep_bytes_to_region (a := ws + 1344) (n := 1) (R := region ws 640 ⋆
    region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆
    region (ws + 1216) 64 ⋆ region (ws + 1280) 64 ⋆ region (ws + 1345) 47 ⋆ R) hctr (sep_ac r4)
  rw [split_work1392 ws]; exact sep_ac r5
private theorem bv8_ctr_ofNat512 (i : Nat) (hi : i < 255) :
    (⟨BitVec.setWidth 8 (BitVec.ofNat 64 i + 1#64)⟩ : UInt8) = UInt8.ofNat (i + 1) := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 8 (BitVec.ofNat 64 i + 1#64)).toNat = (UInt8.ofNat (i + 1)).toBitVec.toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 8)]
  simp [UInt8.ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 256)]
private def expandLoopMem512 (outWs ws prk info : BitVec 64) (L i : Nat) (k0 st1 st2 pbs ibs :
    List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes outWs st1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i)) (L - 64 * i) ⋆ array64 ws k512Words ⋆
    region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ bytes (ws + 1216) st2 ⋆
    region (ws + 1216 + BitVec.ofNat 64 st2.length) (64 - st2.length) ⋆ region (ws + 1280) 64 ⋆
    region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R
public theorem hkdfExpandSha512_wp {Γ : Env}
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hNormK : Γ.Has "hmac_norm_key512" hmacNormKey512Spec)
    (hXor : Γ.Has "sha512_xor_pad128" sha512XorPad128Spec)
    (hIv : Γ.Has "sha512_init_iv" sha512InitIvSpec)
    (hUpd : Γ.Has "sha512_ctx_update" sha512CtxUpdateSpec)
    (hFin : Γ.Has "sha512_ctx_final" sha512CtxFinalSpec)
    (hOut : Γ.Has "hmac_outer_hash512" hmacOuterHash512Spec)
    (hCopy : Γ.Has "sha512_copy_bytes" sha512CopyBytesSpec)
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec) :
    ∀ xs m Q X, hkdfExpandSha512Spec xs m Q X → Func.wp Γ hkdfExpandSha512Fn.body xs m Q X := by
  rintro ⟨outWs, okmLen, prk, prkLen, info, infoLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExpandSha512Fn]; t_wp_unfold
  rw [show BitVec.ult 16320 okmLen = decide (16320 < okmLen.toNat) by
    simp [BitVec.ult, BitVec.toNat_ofNat]]
  refine ⟨fun hbad => ?_, fun hokm => ⟨fun hpb => ?_, fun hpl => ⟨fun hib => ?_, fun hil => ?_⟩⟩⟩
  · rwa [hkdfExpandSha512Spec, ite_eq_right (fun h => absurd h.1 (by
      have := of_decide_eq_true hbad; dsimp [hkdfMaxOkmBytes512]; omega))] at hspec
  · rwa [hkdfExpandSha512Spec, ite_eq_right (fun h => (bv64_ule_maxMsg prkLen).1 hpb h.2.1)]
      at hspec
  · rwa [hkdfExpandSha512Spec, ite_eq_right (fun h => (bv64_ule_maxMsg infoLen).1 hib h.2.2)]
      at hspec
  · have hLle : okmLen.toNat ≤ hkdfMaxOkmBytes512 := by
      have := of_decide_eq_false hokm; dsimp [hkdfMaxOkmBytes512]; omega
    have hvalid : hkdfExpandValid512 okmLen prkLen infoLen :=
      ⟨hLle, (bv64_ule_maxMsg prkLen).2 hpl, (bv64_ule_maxMsg infoLen).2 hil⟩
    rw [hkdfExpandSha512Spec, ite_eq_left hvalid] at hspec
    rcases hspec with ⟨pbs, ibs, R, hpbs, hibs, hm, hQ⟩
    by_cases hL0 : okmLen = 0#64
    · refine ⟨fun _ => ?_, fun hne => absurd hL0 hne⟩; subst hL0
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, BitVec.add_zero] at hm hQ
      rw [BitVec.add_zero]
      refine stepMemzero512_wp hZero (n := hkdfExpandWorkBytes512) rfl
        (R := bytes prk pbs ⋆ bytes info ibs ⋆ R) (sep_ac hm) fun m1 hm1 => ?_
      t_wp_unfold; rw [hkdfExpandSha512_zero] at hQ; refine hQ m1 ?_
      have h0 : bytes outWs ([] : List UInt8) = emp := by unfold bytes; rw [← eq_nil_At]
      rw [h0, sep_comm emp _, sep_emp]; exact sep_ac hm1
    · have hLpos : 0 < okmLen.toNat := by
        have : okmLen.toNat ≠ 0 := fun hz => hL0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
      refine ⟨fun heq => absurd heq hL0, fun _ => ?_⟩
      let L := okmLen.toNat; let nBlocks := (L + 63) / 64; let ws := outWs + okmLen
      let k0 := hmacNormalizeKey pbs
      have hk0L : k0.length = 128 := hmacNormalizeKey_length pbs
      have hnPos : 0 < nBlocks := by dsimp [nBlocks]; omega
      have hnLe : nBlocks ≤ 255 := by dsimp [nBlocks, L, hkdfMaxOkmBytes512] at *; omega
      have hsp := region_split (a := outWs) (n1 := L) (n2 := hkdfExpandWorkBytes512)
        (by dsimp [L, hkdfMaxOkmBytes512, hkdfExpandWorkBytes512] at *; omega)
      rw [BitVec.ofNat_toNat, show BitVec.setWidth 64 okmLen = okmLen from rfl] at hsp
      rw [hsp, split_work1392 ws] at hm
      let R0 := region outWs L ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆
        region (ws + 1088) 128 ⋆ region (ws + 1216) 64 ⋆ region (ws + 1280) 64 ⋆
        region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R
      refine wp_call_has hInitK (fun () m1 => (array64 ws k512Words ⋆ R0) m1)
        ⟨R0, by dsimp [R0]; exact sep_ac hm, fun _ h => h⟩ fun () m1 hm1 => ?_
      dsimp only [R0] at hm1
      let Rn := region outWs L ⋆ region (ws + 1088) 128 ⋆ region (ws + 1216) 64 ⋆
        region (ws + 1280) 64 ⋆ region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆ bytes info ibs ⋆ R
      refine wp_call_has hNormK (fun () m2 => (bytes (ws + 960) k0 ⋆ bytes prk pbs ⋆
          array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ Rn) m2)
        ⟨pbs, Rn, hpbs.symm, hpbs ▸ hvalid.2.1, sep_hkdf_norm hm1,
          fun _ h => h⟩ fun () m2 hm2 => ?_
      dsimp only [Rn] at hm2
      let Inv := fun (rem : Nat) (args : Tup Val [i64, i64, i64]) (mL : Mem 64) =>
        ∃ i : Nat, i < nBlocks ∧ rem = nBlocks - i ∧ args = (BitVec.ofNat 64 i,
          BitVec.ofNat 64 (64 * i), BitVec.ofNat 64 (if i = 0 then 0 else 64), ()) ∧
          let st := hkdfExpandLoopState512 pbs ibs L i
          expandLoopMem512 outWs ws prk info L i k0 st.1 st.2 pbs ibs R mL
      refine wp_loop_break_group (fun () mEnd => (bytes outWs (hkdfExpandSha512 pbs ibs L) ⋆
          region ws hkdfExpandWorkBytes512 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R) mEnd) Inv
        (fun _ () mEnd hEnd => by
          dsimp only [Blocks.get_here]
          exact stepMemzero512_wp hZero (n := hkdfExpandWorkBytes512) rfl
            (R := bytes outWs (hkdfExpandSha512 pbs ibs L) ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R)
            (sep_ac hEnd) fun mf hmf => by t_wp_unfold; exact hQ mf (sep_ac hmf))
        ?_ (fun _ Lbl _ hL => by
          t_wp_unfold; refine hL nBlocks (0#64, 0#64, 0#64, ()) m2 ⟨0, hnPos, by omega, rfl, ?_⟩
          dsimp only [expandLoopMem512, hkdfExpandLoopState512]
          have hnilA : bytes outWs ([] : List UInt8) = emp := by unfold bytes; rw [← eq_nil_At]
          have hnilB : bytes (ws + 1216) ([] : List UInt8) = emp := by
            unfold bytes; rw [← eq_nil_At]
          simp only [Nat.mul_zero, Nat.sub_zero, List.length_nil]
          rw [hnilA, hnilB, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          have hm2e : ((region outWs L ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
              bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ region (ws + 1216) 64 ⋆
              region (ws + 1280) 64 ⋆ region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆
              bytes prk pbs ⋆ bytes info ibs ⋆ R) ⋆ emp ⋆ emp) m2 := by
            rw [sep_emp, sep_emp]; exact sep_ac hm2
          exact sep_ac hm2e)
      rintro B Loop rem ⟨idx, written, plen, ⟨⟩⟩ mL hB hLoop ⟨i, hi, hrem, hargs, hmL⟩
      rcases hargs with ⟨rfl, rfl, rfl, -⟩
      dsimp only [Blocks.get_here]; t_wp_unfold; dsimp only [expandLoopMem512] at hmL
      let st := hkdfExpandLoopState512 pbs ibs L i
      have h64i : 64 * i < L := by dsimp [nBlocks] at hi; omega
      have hst1Len : st.1.length = 64 * i := by
        rw [hkdfExpandLoopState512_fst_length pbs ibs L i (by omega)]; omega
      have hst2Len : st.2.length = if i = 0 then 0 else 64 :=
        hkdfExpandLoopState512_snd_length _ _ _ _
      have hst2Le : st.2.length ≤ 64 := by rw [hst2Len]; split <;> omega
      obtain ⟨hokC, hmC⟩ := store_region1_u8 (BitVec.setWidth 8 (BitVec.ofNat 64 i + 1#64))
        (R := bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i)) (L - 64 * i) ⋆
          array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
          region (ws + 1088) 128 ⋆ bytes (ws + 1216) st.2 ⋆
          region (ws + 1216 + BitVec.ofNat 64 st.2.length) (64 - st.2.length) ⋆
          region (ws + 1280) 64 ⋆ region (ws + 1345) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R)
        (sep_hkdf_ctr hmL)
      rw [bv8_ctr_ofNat512 i (by omega)] at hmC; refine ⟨hokC, ?_⟩
      have hctr : BitVec.setWidth 8 (BitVec.ofNat 64 i + 1#64) = (UInt8.ofNat (i + 1)).toBitVec :=
        congrArg UInt8.toBitVec (bv8_ctr_ofNat512 i (by omega))
      rw [hctr] at hmC
      rw [show BitVec.setWidth 8 (BitVec.ofNat 64 i + 1) = (UInt8.ofNat (i + 1)).toBitVec from hctr]
      let Rbase := bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i)) (L - 64 * i) ⋆
        bytes (ws + 1344) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1345) 47 ⋆
        bytes prk pbs ⋆ bytes info ibs ⋆ R
      let Rtbuf := bytes (ws + 1216) st.2 ⋆ region (ws + 1216 + BitVec.ofNat 64 st.2.length)
        (64 - st.2.length)
      have hinfoLt : ibs.length < 2 ^ 56 := hibs.symm ▸ hvalid.2.2
      refine stepXor512_wp hXor 0x36 (by decide) hk0L (R := region (ws + 640) 320 ⋆
          array64 ws k512Words ⋆ Rtbuf ⋆ region (ws + 1280) 64 ⋆ Rbase)
        (sep_e1 hmC) fun m3 hm3 => ?_
      refine stepInitCtx512_wp hIv (bytes (ws + 1088) (xorPad k0 0x36) ⋆ array64 ws k512Words ⋆
          bytes (ws + 960) k0 ⋆ Rtbuf ⋆ region (ws + 1280) 64 ⋆ Rbase)
        (sep_e2 hm3) fun m4 hm4 => ?_
      have hpadLen : (xorPad k0 0x36).length = 128 := by simp [xorPad, hk0L]
      refine stepUpdate512_full_wp hUpd [] (xorPad k0 0x36)
          (bytes (ws + 960) k0 ⋆ Rtbuf ⋆ region (ws + 1280) 64 ⋆ Rbase) rfl (by simp [hpadLen])
          (by rw [hpadLen]; decide) (by rw [List.length_nil, hpadLen]; decide) (sep_e3 hm4)
          _ fun m5 hm5 => ?_
      have hplLen : (BitVec.ofNat 64 (if i = 0 then 0 else 64)).toNat = st.2.length := by
        rw [hst2Len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
      refine stepUpdate512_full_wp hUpd (xorPad k0 0x36) st.2
          (region (ws + 1216 + BitVec.ofNat 64 st.2.length) (64 - st.2.length) ⋆
            bytes (ws + 1088) (xorPad k0 0x36) ⋆ bytes (ws + 960) k0 ⋆ region (ws + 1280) 64 ⋆
            Rbase)
          (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hpadLen]; decide),
            hpadLen]) hplLen (by omega) (by rw [hpadLen]; omega)
          (by rw [List.nil_append] at hm5; exact sep_e4 hm5)
          _ fun m6 hm6 => ?_
      refine stepUpdate512_full_wp hUpd (xorPad k0 0x36 ++ st.2) ibs
          (Rtbuf ⋆ bytes (ws + 1088) (xorPad k0 0x36) ⋆ bytes (ws + 960) k0 ⋆ region (ws + 1280)
            64 ⋆ bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i)) (L - 64 * i) ⋆
            bytes (ws + 1344) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1345) 47 ⋆ bytes prk pbs ⋆ R)
          (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hpadLen]; omega),
            List.length_append, hpadLen]) hibs.symm (by omega)
          (by rw [List.length_append, hpadLen]; omega)
          (sep_e5 hm6) _ fun m7 hm7 => ?_
      refine stepUpdate512_full_wp hUpd (xorPad k0 0x36 ++ st.2 ++ ibs) [UInt8.ofNat (i + 1)]
          (Rtbuf ⋆ bytes (ws + 1088) (xorPad k0 0x36) ⋆ bytes (ws + 960) k0 ⋆ region (ws + 1280)
            64 ⋆ bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i)) (L - 64 * i) ⋆
            region (ws + 1345) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R)
          (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                (by simp only [List.length_append, hpadLen]; omega)]
              simp only [List.length_append, hpadLen])
          rfl (by simp)
          (by simp only [List.length_append, hpadLen, List.length_singleton]; omega)
          (sep_e6 hm7) _ fun m8 hm8 => ?_
      let accI := xorPad k0 0x36 ++ st.2 ++ ibs ++ [UInt8.ofNat (i + 1)]
      refine stepFinal512_wp hFin accI (Rtbuf ⋆ bytes (ws + 1088) (xorPad k0 0x36) ⋆
          bytes (ws + 960) k0 ⋆ Rbase)
          (by dsimp [Arg.val, accI]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                (by simp only [List.length_append, hpadLen]; omega)]
              simp only [List.length_append, List.length_singleton, hpadLen])
          (by dsimp [accI]; simp only [List.length_append, List.length_singleton, hpadLen]; omega)
          (sep_e7 hm8) fun m9 hm9 => ?_
      let idigBs := sha512 accI; have hidigLen : idigBs.length = 64 := sha512_length _
      have hm9r := sep_bytes_to_region (a := ws + 1088) (n := 128)
        (R := bytes (ws + 1280) idigBs ⋆ region (ws + 640) 320 ⋆ array64 ws k512Words ⋆ Rtbuf ⋆
          bytes (ws + 960) k0 ⋆ Rbase) hpadLen (sep_e8 hm9)
      refine stepXor512_wp hXor 0x5c (by decide) hk0L (R := bytes (ws + 1280) idigBs ⋆
          region (ws + 640) 320 ⋆ array64 ws k512Words ⋆ Rtbuf ⋆ Rbase)
        (sep_e9 hm9r) fun m10 hm10 => ?_
      have hm10t := sep_bytes_to_region (a := ws + 1216) (n := st.2.length)
        (R := bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 960) k0 ⋆ bytes (ws + 1280) idigBs ⋆
          region (ws + 640) 320 ⋆ array64 ws k512Words ⋆
          region (ws + 1216 + BitVec.ofNat 64 st.2.length) (64 - st.2.length) ⋆ Rbase) rfl
        (sep_e10 hm10)
      have hm10_64 := sep_region_merge (a := ws + 1216) (n1 := st.2.length) (n2 := 64 - st.2.length)
        (R := bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 960) k0 ⋆ bytes (ws + 1280) idigBs ⋆
          region (ws + 640) 320 ⋆ array64 ws k512Words ⋆ Rbase) (by omega) (sep_e11 hm10t)
      rw [show st.2.length + (64 - st.2.length) = 64 by omega] at hm10_64
      refine wp_call_has hOut (fun () m11 => (bytes (ws + 1216) (sha512 (xorPad k0 0x5c ++ idigBs))
          ⋆ bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 1280) idigBs ⋆ array64 ws k512Words ⋆
          region (ws + 640) 320 ⋆ (bytes (ws + 960) k0 ⋆ Rbase)) m11)
        ⟨xorPad k0 0x5c, idigBs, bytes (ws + 960) k0 ⋆ Rbase,
          by simp only [xorPad, List.length_map, hk0L], hidigLen, sep_e12 hm10_64, fun _ h => h⟩
        fun () m11 hm11 => ?_
      let ti := hmacSha512 pbs (st.2 ++ ibs ++ [UInt8.ofNat (i + 1)])
      have htiEq : sha512 (xorPad k0 0x5c ++ idigBs) = ti := by
        dsimp [idigBs, accI, ti, hmacSha512, k0]; simp only [List.append_assoc]
      have htiLen : ti.length = 64 := hmacSha512_length _ _; rw [htiEq] at hm11
      let takeLen := min 64 (L - 64 * i)
      t_wp_unfold
      rw [show okmLen - BitVec.ofNat 64 (64 * i) = BitVec.ofNat 64 (L - 64 * i) from by
          rw [show okmLen = BitVec.ofNat 64 L from BitVec.eq_of_toNat_eq (by simp [L]),
            bv64_sub_nat L (64 * i) (by omega) (by omega)],
        show (BitVec.ofNat 64 (L - 64 * i)).ult 64 = decide (L - 64 * i < 64) from by
          simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : L - 64 * i < 2 ^ 64)]]
      have hif : ∀ d, @ite (BitVec 64) (decide (L - 64 * i < 64) = true) d
          (BitVec.ofNat 64 (L - 64 * i)) 64 = BitVec.ofNat 64 takeLen := fun d => by
        by_cases hp : L - 64 * i < 64
        · rw [ite_eq_left (by simp [hp])]
          dsimp [takeLen]; rw [Nat.min_eq_right (Nat.le_of_lt hp)]
        · rw [ite_eq_right (by simp [hp])]
          dsimp [takeLen]; rw [Nat.min_eq_left (by omega : 64 ≤ L - 64 * i)]
      erw [hif]
      have hregOutSp : region (outWs + BitVec.ofNat 64 (64 * i)) (L - 64 * i) = (region (outWs +
          BitVec.ofNat 64 (64 * i)) takeLen ⋆ region (outWs + BitVec.ofNat 64 (64 * i + takeLen))
          (L - 64 * i - takeLen)) := by
        have hs := region_split (a := outWs + BitVec.ofNat 64 (64 * i)) (n1 := takeLen)
          (n2 := L - 64 * i - takeLen) (by dsimp [takeLen]; omega)
        rw [show takeLen + (L - 64 * i - takeLen) = L - 64 * i by dsimp [takeLen]; omega,
          BitVec.add_assoc, bv64_add_nat (64 * i) takeLen (by dsimp [takeLen]; omega)] at hs
        exact hs
      refine stepCopy512_wp hCopy (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            dsimp [takeLen]; omega)]) (by rw [htiLen]; dsimp [takeLen]; omega)
        (by rw [htiLen]; decide)
        (R := bytes outWs st.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i + takeLen))
          (L - 64 * i - takeLen) ⋆ bytes (ws + 960) k0 ⋆ bytes (ws + 1088) (xorPad k0 0x5c) ⋆
          bytes (ws + 1280) idigBs ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
          bytes (ws + 1344) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1345) 47 ⋆ bytes prk pbs ⋆
          bytes info ibs ⋆ R)
        (by dsimp only [Rbase] at hm11; rw [hregOutSp] at hm11; exact sep_e13 hm11)
        fun m12 hm12 => ?_
      t_wp_unfold
      let st' := hkdfExpandLoopState512 pbs ibs L (i + 1)
      have hm12' : (bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i + takeLen)) (L -
          64 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
          bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 1216) ti ⋆ bytes (ws + 1280) idigBs ⋆
          bytes (ws + 1344) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1345) 47 ⋆ bytes prk pbs ⋆ bytes
          info ibs ⋆ R) m12 := by
        rw [show st'.1 = st.1 ++ ti.take takeLen from rfl, bytes_append_sep outWs st.1 _ (by
          simp [List.length_take, hst1Len, htiLen]; omega), hst1Len]
        exact sep_e14 hm12
      rw [show BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) from bv64_add_nat i 1 (by omega),
        bv64_add_nat (64 * i) takeLen (by dsimp [takeLen]; omega),
        show (BitVec.ofNat 64 (64 * i + takeLen)).ult okmLen = decide (64 * i + takeLen < L) from by
          rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [takeLen]; omega)]]
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hmLt := of_decide_eq_true hmore
        have htk64 : takeLen = 64 := by dsimp [takeLen] at *; omega
        have r1 := sep_bytes_to_region (a := ws + 1088) (n := 128)
          (R := bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i + takeLen))
            (L - 64 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
            bytes (ws + 960) k0 ⋆ bytes (ws + 1216) ti ⋆ bytes (ws + 1280) idigBs ⋆
            bytes (ws + 1344) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1345) 47 ⋆ bytes prk pbs ⋆
            bytes info ibs ⋆ R)
          (show (xorPad k0 0x5c).length = 128 by simp [xorPad, hk0L]) (sep_ac hm12')
        have r2 := sep_bytes_to_region (a := ws + 1280) (n := 64)
          (R := bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i + takeLen))
            (L - 64 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
            bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ bytes (ws + 1216) ti ⋆
            bytes (ws + 1344) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1345) 47 ⋆ bytes prk pbs ⋆
            bytes info ibs ⋆ R) hidigLen (sep_ac r1)
        have r3 := sep_bytes_to_region (a := ws + 1344) (n := 1)
          (R := bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i + takeLen))
            (L - 64 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
            bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ bytes (ws + 1216) ti ⋆
            region (ws + 1280) 64 ⋆ region (ws + 1345) 47 ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R)
          (show ([UInt8.ofNat (i + 1)] : List UInt8).length = 1 from rfl) (sep_ac r2)
        have remp : (bytes outWs st'.1 ⋆
            region (outWs + BitVec.ofNat 64 (64 * i + takeLen)) (L - 64 * i - takeLen) ⋆
            array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
            region (ws + 1088) 128 ⋆ bytes (ws + 1216) ti ⋆
            region (ws + 1216 + BitVec.ofNat 64 ti.length) (64 - ti.length) ⋆
            region (ws + 1280) 64 ⋆ region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆
            bytes prk pbs ⋆ bytes info ibs ⋆ R) m12 := by
          rw [htiLen, show (64 - 64 : Nat) = 0 from rfl, region_zero]
          have r3e : ((bytes outWs st'.1 ⋆ region (outWs + BitVec.ofNat 64 (64 * i + takeLen))
              (L - 64 * i - takeLen) ⋆ array64 ws k512Words ⋆ region (ws + 640) 320 ⋆
              bytes (ws + 960) k0 ⋆ region (ws + 1088) 128 ⋆ bytes (ws + 1216) ti ⋆
              region (ws + 1280) 64 ⋆ region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆
              bytes prk pbs ⋆ bytes info ibs ⋆ R) ⋆ emp) m12 := by
            rw [sep_emp]; exact sep_ac r3
          exact sep_ac r3e
        have hmLt64 : 64 * i + 64 < L := htk64 ▸ hmLt
        refine hLoop (nBlocks - (i + 1)) _ _ (by omega) ⟨i + 1,
          by dsimp [nBlocks]; omega, rfl, by
          simp [show 64 * (i + 1) = 64 * i + takeLen by rw [htk64]; omega], ?_⟩
        dsimp only [expandLoopMem512]; rw [show st'.2 = ti from rfl,
          show 64 * (i + 1) = 64 * i + takeLen by rw [htk64]; omega,
          show L - (64 * i + takeLen) = L - 64 * i - takeLen by omega]
        exact sep_ac remp
      · have hmGe := of_decide_eq_false hdone
        have hfin : 64 * i + takeLen = L := by dsimp [takeLen] at *; omega
        have hiEnd : i + 1 = nBlocks := by dsimp [nBlocks, takeLen] at *; omega
        rw [show st'.1 = hkdfExpandSha512 pbs ibs L by dsimp [st']; rw [hiEnd,
          hkdfExpandLoopState512_eq_hkdfExpandSha512], show L - 64 * i - takeLen = 0 by omega,
          region_zero] at hm12'
        have hm12c : (array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
            bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 1216) ti ⋆ bytes (ws + 1280) idigBs ⋆
            bytes (ws + 1344) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1345) 47 ⋆
            (bytes outWs (hkdfExpandSha512 pbs ibs L) ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R))
            m12 := by
          have hm12e : (emp ⋆ (array64 ws k512Words ⋆ region (ws + 640) 320 ⋆ bytes (ws + 960) k0 ⋆
              bytes (ws + 1088) (xorPad k0 0x5c) ⋆ bytes (ws + 1216) ti ⋆ bytes (ws + 1280) idigBs ⋆
              bytes (ws + 1344) [UInt8.ofNat (i + 1)] ⋆ region (ws + 1345) 47 ⋆
              (bytes outWs (hkdfExpandSha512 pbs ibs L) ⋆ bytes prk pbs ⋆ bytes info ibs ⋆ R)))
              m12 := sep_ac hm12'
          rw [sep_comm emp _, sep_emp] at hm12e; exact hm12e
        have hm12w := collapse_work1392 (ws := ws) hk0L
          (by simp only [xorPad, List.length_map, hk0L]) hidigLen htiLen rfl hm12c
        exact hB () m12 (sep_ac hm12w)

/-! ## 5. Closed `ModuleOkG ObsSem.ct`, `sha512CtEnvFull`, `IsCT`, & `wp_and_ct` -/
/-- Generalized `ModuleOk` over an arbitrary observable semantics `S : ObsSem W`. -/
public structure ModuleOkG {W : Type} (S : ObsSem W) (Γ : WpEnvG W) (M : Module) : Prop where
  nodup : M.namesNodup
  fnsOk : ∀ pre fn post, M.fns = pre ++ fn :: post →
    fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
      ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X →
        Func.wpGen S Γ fn.body xs m w Q X
public theorem moduleOkG_of_checkAcyclic {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {M : Module}
    (hcheck : M.checkAcyclic = true) (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    ModuleOkG S Γ M := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hcheck
  refine ⟨Module.namesNodup_of_checkNamesNodup hcheck.1, fun pre fn post hsplit => ?_⟩
  have hmem : fn ∈ M.fns := hsplit ▸ by simp
  refine ⟨hwf fn hmem, ?_, hwp fn hmem⟩
  simpa using Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig)
    [] M.fns pre fn post hcheck.2 hsplit
@[expose] public def sha512CopyBytesLeak (dst src len : BitVec 64) : LeakTrace :=
  if len = 0#64 then [.branch true]
  else [.branch false] ++ doWhileLeak 0 len.toNat fun i =>
    [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)]
@[expose] public def sha512XorPad128Leak (dst src : BitVec 64) : LeakTrace := forLeak 16 fun i =>
  [.load i64 (src + BitVec.ofNat 64 (8 * i)), .store i64 (dst + BitVec.ofNat 64 (8 * i))]
@[expose] public def ctEq64Leak (pa pb : BitVec 64) : LeakTrace :=
  loads8 pa ++ loads8 pb
@[expose] public def sha512CtxAlignLeak (ctx data len kptr : BitVec 64) : LeakTrace :=
  [.call "sha512_compress_blocks"] ++
    sha512CompressBlocksLeak ctx data (len >>> (7 : Nat)) kptr (ctx + 192) ++
  [.call "sha512_copy_bytes"] ++
    sha512CopyBytesLeak (ctx + 64) (data + ((len >>> (7 : Nat)) <<< (7 : Nat))) (len &&& 127#64)
@[expose] public def sha512CtxUpdateLeak (ctx total data len kptr : BitVec 64) : LeakTrace :=
  let blen := total &&& 127#64
  if blen = 0#64 then [.branch true] ++ sha512CtxAlignLeak ctx data len kptr
  else
    let need := 128#64 - blen
    if need.ule len then
      [.branch false, .branch true, .call "sha512_copy_bytes"] ++
        sha512CopyBytesLeak (ctx + 64 + blen) data need ++
      [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx (ctx + 64) kptr (ctx + 192) ++
        sha512CtxAlignLeak ctx (data + need) (len - need) kptr
    else [.branch false, .branch false, .call "sha512_copy_bytes"] ++
      sha512CopyBytesLeak (ctx + 64 + blen) data len
@[expose] public def sha512CtxFinalLeak (out ctx total kptr : BitVec 64) : LeakTrace :=
  let buf := ctx + 64; let wptr := ctx + 192; let blen := total &&& 127#64
  let p80 := buf + blen; let zp := p80 + 1
  [.store i8 p80] ++ (if blen.toNat < 112 then
    [.branch true, .call "sha512_memzero"] ++ sha512MemzeroLeak zp (111#64 - blen) ++
    [.store i64 (buf + 112), .store i64 (buf + 120), .call "sha512_compress_w"] ++
      sha512CompressWLeak ctx buf kptr wptr ++
    [.call "sha512_store_be"] ++ sha512StoreBeLeak out ctx
  else
    [.branch false, .call "sha512_memzero"] ++ sha512MemzeroLeak zp (127#64 - blen) ++
    [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx buf kptr wptr ++
    [.call "sha512_memzero"] ++ sha512MemzeroLeak buf 112#64 ++
    [.store i64 (buf + 112), .store i64 (buf + 120), .call "sha512_compress_w"] ++
      sha512CompressWLeak ctx buf kptr wptr ++
    [.call "sha512_store_be"] ++ sha512StoreBeLeak out ctx)
@[expose] public def hmacNormKey512Leak (kblk key klen kptr work : BitVec 64) : LeakTrace :=
  [.call "sha512_memzero"] ++ sha512MemzeroLeak kblk 128#64 ++
  (if 128 < klen.toNat then
    [.branch true, .call "sha512_hash_k"] ++ sha512HashKLeak kblk key klen kptr work
  else [.branch false, .call "sha512_copy_bytes"] ++ sha512CopyBytesLeak kblk key klen)
@[expose] public def hmacOuterHash512Leak (out opad idig kptr ctx : BitVec 64) : LeakTrace :=
  [.call "sha512_init_iv"] ++ sha512InitIvLeak ctx ++
  [.call "sha512_ctx_update"] ++ sha512CtxUpdateLeak ctx 0#64 opad 128#64 kptr ++
  [.call "sha512_ctx_update"] ++ sha512CtxUpdateLeak ctx 128#64 idig 64#64 kptr ++
  [.call "sha512_ctx_final"] ++ sha512CtxFinalLeak out ctx 192#64 kptr
@[expose] public def hmacSha512VerifyLeak (tag key klen msg mlen work : BitVec 64) : LeakTrace :=
  [.call "hmac_sha512"] ++ hmacSha512Leak work key klen msg mlen (work + 64) ++
  (if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
    [.branch false, .call "ct_eq64"] ++ ctEq64Leak tag work ++
    [.call "sha512_memzero"] ++ sha512MemzeroLeak work 64#64
  else [.branch true])
@[expose] public def hkdfExtractSha512BsslLeak
    (prk secret seclen salt slen wk : BitVec 64) : LeakTrace :=
  [.call "hmac_sha512"] ++ hmacSha512Leak prk salt slen secret seclen wk
@[expose] public def hkdfExpandStep512Leak (outWs okmLen info infoLen : BitVec 64) (i : Nat) :
    LeakTrace :=
  let ws := outWs + okmLen
  let plen : BitVec 64 := if i = 0 then 0#64 else 64#64
  let written := BitVec.ofNat 64 (64 * i)
  let takeL := BitVec.ofNat 64 (min 64 (okmLen.toNat - 64 * i))
  [.store i8 (ws + 1344), .call "sha512_xor_pad128"] ++
    sha512XorPad128Leak (ws + 1088) (ws + 960) ++
  [.call "sha512_init_iv"] ++ sha512InitIvLeak (ws + 640) ++
  [.call "sha512_ctx_update"] ++ sha512CtxUpdateLeak (ws + 640) 0#64 (ws + 1088) 128#64 ws ++
  [.call "sha512_ctx_update"] ++ sha512CtxUpdateLeak (ws + 640) 128#64 (ws + 1216) plen ws ++
  [.call "sha512_ctx_update"] ++
    sha512CtxUpdateLeak (ws + 640) (128#64 + plen) info infoLen ws ++
  [.call "sha512_ctx_update"] ++
    sha512CtxUpdateLeak (ws + 640) (128#64 + plen + infoLen) (ws + 1344) 1#64 ws ++
  [.call "sha512_ctx_final"] ++
    sha512CtxFinalLeak (ws + 1280) (ws + 640) (128#64 + plen + infoLen + 1#64) ws ++
  [.call "sha512_xor_pad128"] ++ sha512XorPad128Leak (ws + 1088) (ws + 960) ++
  [.call "hmac_outer_hash512"] ++
    hmacOuterHash512Leak (ws + 1216) (ws + 1088) (ws + 1280) ws (ws + 640) ++
  [.call "sha512_copy_bytes"] ++ sha512CopyBytesLeak (outWs + written) (ws + 1216) takeL
@[expose] public def hkdfExpandSha512Leak
    (outWs okmLen prk prkLen info infoLen : BitVec 64) : LeakTrace :=
  if 16320 < okmLen.toNat then [.branch true]
  else if ¬ prkLen.toNat < maxMsgBytes then [.branch false, .branch true]
  else if ¬ infoLen.toNat < maxMsgBytes then [.branch false, .branch false, .branch true]
  else if okmLen = 0#64 then
    [.branch false, .branch false, .branch false, .branch true,
      .call "sha512_memzero"] ++ sha512MemzeroLeak (outWs + okmLen) 1392#64
  else
    let ws := outWs + okmLen
    [.branch false, .branch false, .branch false, .branch false,
      .call "sha512_init_k"] ++ sha512InitKLeak ws ++
    [.call "hmac_norm_key512"] ++ hmacNormKey512Leak (ws + 960) prk prkLen ws (ws + 640) ++
    doWhileLeak 0 ((okmLen.toNat + 63) / 64) (hkdfExpandStep512Leak outWs okmLen info infoLen) ++
    [.call "sha512_memzero"] ++ sha512MemzeroLeak ws 1392#64
@[expose] public def sha512CopyBytesCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m tr Q _ =>
    ∃ srcLen R, len.toNat ≤ srcLen ∧ srcLen ≤ 2 ^ 64 ∧
      (region dst len.toNat ⋆ region src srcLen ⋆ R) m ∧
      ∀ m', (region dst len.toNat ⋆ region src srcLen ⋆ R) m' →
        Q () m' (tr ++ sha512CopyBytesLeak dst src len)
@[expose] public def sha512XorPad128CtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (dst, src, _, ()) m tr Q _ =>
    ctSpec (region dst 128 ⋆ region src 128) (sha512XorPad128Leak dst src) Q m tr
@[expose] public def ctEq64CtSpec : SpecG LeakTrace [i64, i64] [i64] :=
  fun (pa, pb, ()) m tr Q _ =>
    ∃ R, (region pa 64 ⋆ region pb 64 ⋆ R) m ∧
      ∀ r m', (region pa 64 ⋆ region pb 64 ⋆ R) m' → Q (r, ()) m' (tr ++ ctEq64Leak pa pb)
@[expose] public def sha512CtxUpdateCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, total, data, len, kptr, ()) m tr Q _ =>
    ∃ dataLen R, len.toNat ≤ dataLen ∧ dataLen ≤ 2 ^ 64 ∧
      (region ctx 320 ⋆ region data dataLen ⋆ region kptr 640 ⋆ R) m ∧
      ∀ m', (region ctx 320 ⋆ region data dataLen ⋆ region kptr 640 ⋆ R) m' →
        Q (total + len, ()) m' (tr ++ sha512CtxUpdateLeak ctx total data len kptr)
@[expose] public def sha512CtxFinalCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (out, ctx, total, kptr, ()) m tr Q _ =>
    ctSpec (region out 64 ⋆ region ctx 320 ⋆ region kptr 640)
      (sha512CtxFinalLeak out ctx total kptr) Q m tr
@[expose] public def hmacNormKey512CtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (kblk, key, klen, kptr, work, ()) m tr Q _ =>
    klen.toNat < maxMsgBytes ∧
      ctSpec (region kblk 128 ⋆ region key klen.toNat ⋆ region kptr 640 ⋆ region work 320)
        (hmacNormKey512Leak kblk key klen kptr work) Q m tr
@[expose] public def hmacOuterHash512CtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (out, opad, idig, kptr, ctx, ()) m tr Q _ =>
    ctSpec (region out 64 ⋆ region opad 128 ⋆ region idig 64 ⋆ region kptr 640 ⋆ region ctx 320)
      (hmacOuterHash512Leak out opad idig kptr ctx) Q m tr
@[expose] public def hmacSha512VerifyCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (tag, key, klen, msg, mlen, work, ()) m tr Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ R, (region tag 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
          region work hmacSha512VerifyWorkBytes ⋆ R) m ∧
        ∀ r m', (region tag 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
          region work hmacSha512VerifyWorkBytes ⋆ R) m' →
          Q (r, ()) m' (tr ++ hmacSha512VerifyLeak tag key klen msg mlen work)
    else Q (0#64, ()) m (tr ++ hmacSha512VerifyLeak tag key klen msg mlen work)
@[expose] public def hkdfExtractSha512BsslCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, secret, seclen, salt, slen, wk, ()) m tr Q _ =>
    ctSpecCond (slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes)
      (region prk 64 ⋆ region secret seclen.toNat ⋆ region salt slen.toNat ⋆
        region wk hmacWorkBytes)
      (hkdfExtractSha512BsslLeak prk secret seclen salt slen wk) Q m tr
@[expose] public def hkdfExpandSha512CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, okmLen, prk, prkLen, info, infoLen, ()) m tr Q _ =>
    ctSpecCond (hkdfExpandValid512 okmLen prkLen infoLen)
      (region outWs (okmLen.toNat + hkdfExpandWorkBytes512) ⋆ region prk prkLen.toNat ⋆
        region info infoLen.toNat)
      (hkdfExpandSha512Leak outWs okmLen prk prkLen info infoLen) Q m tr
/-- Complete `ObsSem.ct` environment covering all 23 cryptographic procedures of `sha512Mod`. -/
@[expose] public def sha512CtEnvFull : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "sha512_copy_bytes", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512CopyBytesCtSpec
    | "sha512_xor_pad128", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512XorPad128CtSpec
    | "ct_eq64", [Ty.bits 64, Ty.bits 64], [Ty.bits 64] => ctEq64CtSpec
    | "sha512_ctx_update", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => sha512CtxUpdateCtSpec
    | "sha512_ctx_final", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CtxFinalCtSpec
    | "hmac_norm_key512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        hmacNormKey512CtSpec
    | "hmac_outer_hash512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        hmacOuterHash512CtSpec
    | "hmac_sha512_verify", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
        Ty.bits 64], [Ty.bits 64] => hmacSha512VerifyCtSpec
    | "hkdf_extract_sha512_bssl", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
        Ty.bits 64], [Ty.bits 64] => hkdfExtractSha512BsslCtSpec
    | "hkdf_expand_sha512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
        Ty.bits 64], [Ty.bits 64] => hkdfExpandSha512CtSpec
    | "sha512_fi_exec", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
        Ty.bits 64], [Ty.bits 64] => sha512FiExecCtSpec
    | f', as', bs' => sha512CtEnv.call f' as' bs'
public theorem sha512CtEnv_refines_full : sha512CtEnv.Refines sha512CtEnvFull := by
  intro f as bs xs m tr Q X h
  dsimp only [sha512CtEnvFull]
  split <;> try exact h
  all_goals simp [sha512CtEnv] at h
private theorem sha512CtEnvFull_call_compB :
    sha512CtEnvFull.call "sha512_compress_blocks" [i64, i64, i64, i64, i64] [] =
      sha512CompressBlocksCtSpec := rfl
private theorem sha512CtEnvFull_call_copy :
    sha512CtEnvFull.call "sha512_copy_bytes" [i64, i64, i64] [] = sha512CopyBytesCtSpec := rfl
private theorem sha512CtEnvFull_call_upd :
    sha512CtEnvFull.call "sha512_ctx_update" [i64, i64, i64, i64, i64] [i64] =
      sha512CtxUpdateCtSpec := rfl
private theorem sha512CtEnvFull_call_hmac :
    sha512CtEnvFull.call "hmac_sha512" [i64, i64, i64, i64, i64, i64] [i64] =
      hmacSha512CtSpec := rfl
private theorem sha512CtEnvFull_call_ctEq :
    sha512CtEnvFull.call "ct_eq64" [i64, i64] [i64] = ctEq64CtSpec := rfl
private theorem ctFull_upd {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {ctx tot dat len kptr : BitVec 64} {aTot aLen : Arg Val i64} {dLen : Nat}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (htot : aTot.val = tot) (hlen : aLen.val = len)
    (hle : len.toNat ≤ dLen) (hfit : dLen ≤ 2 ^ 64)
    (hm : (region ctx 320 ⋆ region dat dLen ⋆ region kptr 640 ⋆ R) m)
    (hk : ∀ m', (region ctx 320 ⋆ region dat dLen ⋆ region kptr 640 ⋆ R) m' →
      wpGen ObsSem.ct sha512CtEnvFull Q X (k (tot + len, ())) m'
        ((tr ++ [.call "sha512_ctx_update"]) ++ sha512CtxUpdateLeak ctx tot dat len kptr)) :
    wpGen ObsSem.ct sha512CtEnvFull Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "sha512_ctx_update" (.var ctx, aTot, .var dat, aLen, .var kptr, ()) k) m tr :=
  ⟨fun r m' tr' => r = (tot + len, ()) ∧
      (region ctx 320 ⋆ region dat dLen ⋆ region kptr 640 ⋆ R) m' ∧
      tr' = (tr ++ [.call "sha512_ctx_update"]) ++ sha512CtxUpdateLeak ctx tot dat len kptr,
    fun _ _ _ _ _ => False, by
      rw [sha512CtEnvFull_call_upd]; dsimp only [vals]; rw [htot, hlen]; dsimp only [Arg.val]
      exact ⟨dLen, R, hle, hfit, hm, fun _ h => ⟨rfl, h, rfl⟩⟩,
    fun _ m' _ ⟨hr, hm', htr'⟩ => hr ▸ htr' ▸ hk m' hm', fun _ _ _ _ _ hf => False.elim hf⟩
private theorem sep_cu1 {St B1 B2 W D K R : Mem 64 → Prop} {m : Mem 64}
    (h : ((St ⋆ (B1 ⋆ B2) ⋆ W) ⋆ D ⋆ K ⋆ R) m) : (B2 ⋆ D ⋆ (B1 ⋆ St ⋆ W ⋆ K ⋆ R)) m := sep_ac h
private theorem sep_cu2 {B2 D B1 St W K R : Mem 64 → Prop} {m : Mem 64}
    (h : (B2 ⋆ D ⋆ (B1 ⋆ St ⋆ W ⋆ K ⋆ R)) m) : (St ⋆ (B1 ⋆ B2) ⋆ K ⋆ W ⋆ (D ⋆ R)) m := sep_ac h
private theorem sep_cu3 {St B K W D1 D2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (St ⋆ B ⋆ K ⋆ W ⋆ ((D1 ⋆ D2) ⋆ R)) m) : ((St ⋆ B ⋆ W) ⋆ D2 ⋆ K ⋆ (D1 ⋆ R)) m := sep_ac h
private theorem sep_cu4 {St B1 B2a B2b W D K R : Mem 64 → Prop} {m : Mem 64}
    (h : ((St ⋆ (B1 ⋆ (B2a ⋆ B2b)) ⋆ W) ⋆ D ⋆ K ⋆ R) m) :
    (B2a ⋆ D ⋆ (B2b ⋆ B1 ⋆ St ⋆ W ⋆ K ⋆ R)) m := sep_ac h
private theorem sep_cu5 {B2a D B2b B1 St W K R : Mem 64 → Prop} {m : Mem 64}
    (h : (B2a ⋆ D ⋆ (B2b ⋆ B1 ⋆ St ⋆ W ⋆ K ⋆ R)) m) :
    ((St ⋆ (B1 ⋆ (B2a ⋆ B2b)) ⋆ W) ⋆ D ⋆ K ⋆ R) m := sep_ac h
private theorem sep_ce1 {Ctr O K Ctx K0 Pad T1 T2 Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (Ctr ⋆ (O ⋆ K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    (Pad ⋆ K0 ⋆ (O ⋆ K ⋆ Ctx ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce2 {Pad K0 O K C1 C2 T1 T2 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (Pad ⋆ K0 ⋆ (O ⋆ K ⋆ (C1 ⋆ C2) ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    (C1 ⋆ (C2 ⋆ Pad ⋆ K0 ⋆ O ⋆ K ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce3 {C1 C2 Pad K0 O K T1 T2 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (C1 ⋆ (C2 ⋆ Pad ⋆ K0 ⋆ O ⋆ K ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    ((C1 ⋆ C2) ⋆ Pad ⋆ K ⋆ (O ⋆ K0 ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce4 {Ctx Pad K O K0 T1 T2 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ Pad ⋆ K ⋆ (O ⋆ K0 ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    (Ctx ⋆ T1 ⋆ K ⋆ (O ⋆ K0 ⋆ Pad ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce5 {Ctx T1 K O K0 Pad T2 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ T1 ⋆ K ⋆ (O ⋆ K0 ⋆ Pad ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    (Ctx ⋆ Info ⋆ K ⋆ (O ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ R)) m := sep_ac h
private theorem sep_ce6 {Ctx Info K O K0 Pad T1 T2 Ctr Rem Prk R : Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ Info ⋆ K ⋆ (O ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ R)) m) :
    (Ctx ⋆ Ctr ⋆ K ⋆ (O ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce7 {Ctx Ctr K O K0 Pad T1 T2 Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ Ctr ⋆ K ⋆ (O ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    ((T2 ⋆ Ctx ⋆ K) ⋆ (O ⋆ K0 ⋆ Pad ⋆ T1 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce8 {T2 Ctx K O K0 Pad T1 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : ((T2 ⋆ Ctx ⋆ K) ⋆ (O ⋆ K0 ⋆ Pad ⋆ T1 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    ((Pad ⋆ K0) ⋆ (O ⋆ K ⋆ Ctx ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce9 {Pad K0 O K Ctx T1 T2 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : ((Pad ⋆ K0) ⋆ (O ⋆ K ⋆ Ctx ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    ((T1 ⋆ Pad ⋆ T2 ⋆ K ⋆ Ctx) ⋆ (O ⋆ K0 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce10 {T1 Pad T2 K Ctx O1 O2 O3 K0 Ctr Rem Prk Info R : Mem 64 → Prop}
    {m : Mem 64}
    (h : ((T1 ⋆ Pad ⋆ T2 ⋆ K ⋆ Ctx) ⋆ ((O1 ⋆ O2 ⋆ O3) ⋆ K0 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    (O2 ⋆ T1 ⋆ (O1 ⋆ O3 ⋆ Pad ⋆ T2 ⋆ K ⋆ Ctx ⋆ K0 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce11 {O2 T1 O1 O3 Pad T2 K Ctx K0 Ctr Rem Prk Info R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (O2 ⋆ T1 ⋆ (O1 ⋆ O3 ⋆ Pad ⋆ T2 ⋆ K ⋆ Ctx ⋆ K0 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    ((O1 ⋆ O2 ⋆ O3) ⋆ K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R) m := sep_ac h
private theorem sep_ce0a {O K Ctx K0 Pad T1 T2 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ (K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem) ⋆ Prk ⋆ Info ⋆ R) m) :
    (K ⋆ (O ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce0b {K O Ctx K0 Pad T1 T2 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (K ⋆ (O ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m) :
    ((K0 ⋆ Prk ⋆ K ⋆ Ctx) ⋆ (O ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce0c {K0 Prk K Ctx O Pad T1 T2 Ctr Rem Info R : Mem 64 → Prop} {m : Mem 64}
    (h : ((K0 ⋆ Prk ⋆ K ⋆ Ctx) ⋆ (O ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Info ⋆ R)) m) :
    (O ⋆ K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R) m := sep_ac h
private theorem sep_ce0d {O K Ctx K0 Pad T1 T2 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R) m) :
    (Ctr ⋆ (O ⋆ K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Rem ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sep_ce0e {O K Ctx K0 Pad T1 T2 Ctr Rem Prk Info R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem ⋆ Prk ⋆ Info ⋆ R) m) :
    ((K ⋆ Ctx ⋆ K0 ⋆ Pad ⋆ T1 ⋆ T2 ⋆ Ctr ⋆ Rem) ⋆ (O ⋆ Prk ⋆ Info ⋆ R)) m := sep_ac h
private theorem sha512CtEnvFull_call_hashK :
    sha512CtEnvFull.call "sha512_hash_k" [i64, i64, i64, i64, i64] [i64] = sha512HashKCtSpec := rfl
private theorem ctFull_call0 {rs as : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {f : Sym} {args : Tup (Arg Val) as} {k : Expr Val (ContG LeakTrace) rs} {P R : Mem 64 → Prop}
    {l : LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (hhas : ∀ Q0 X0, ctSpec P l Q0 m (tr ++ [.call f]) →
      sha512CtEnvFull.call f as [] (vals args) m (tr ++ [.call f]) Q0 X0)
    (hm : (P ⋆ R) m)
    (hk : ∀ m', (P ⋆ R) m' → wpGen ObsSem.ct sha512CtEnvFull Q X k m' ((tr ++ [.call f]) ++ l)) :
    wpGen ObsSem.ct sha512CtEnvFull Q X (.call (as := as) (bs := []) f args fun _ => k) m tr :=
  ⟨fun _ m' tr' => (P ⋆ R) m' ∧ tr' = (tr ++ [.call f]) ++ l, fun _ _ _ _ _ => False,
    hhas _ _ ⟨R, hm, fun _ hm' => ⟨hm', rfl⟩⟩, fun _ m' _ ⟨hm', htr'⟩ => htr' ▸ hk m' hm',
    fun _ _ _ _ _ hf => False.elim hf⟩
public theorem sha512CopyBytes_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha512CopyBytesCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha512CopyBytesFn.body xs m tr Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m tr Q X ⟨srcLen, R, hleS, hsFit, hm, hQ⟩
  dsimp only [Func.wpGen, sha512CopyBytesFn, sha512CopyBytesLeak]; t_ct_unfold_raw
  dsimp only [CmpOp.evalBits]; rw [show (0 : BitVec 64) = 0#64 from rfl]
  by_cases h0 : len = 0#64
  · subst h0; rw [decide_eq_true rfl]; refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
    simpa [sha512CopyBytesLeak] using hQ m hm
  · rw [decide_eq_false h0]; refine ⟨fun heq => Bool.noConfusion heq, fun _ => ?_⟩
    refine wpGen_ct_doWhile_u64 (Inv := region dst len.toNat ⋆ region src srcLen ⋆ R) len
      (fun _ => ()) (fun i => [.load i8 (src + BitVec.ofNat 64 i),
        .store i8 (dst + BitVec.ofNat 64 i)]) h0 hm
      (fun _ mEnd hmEnd => by
        dsimp only [Blocks.get_here]; t_ct_unfold_raw
        simpa [sha512CopyBytesLeak, h0, List.append_assoc] using hQ mEnd hmEnd)
      (fun _ _ hL => by t_ct_unfold_raw; exact hL)
      (fun _ _ i mL trL hilt hmL hNext => by
        dsimp only [Blocks.get_here]; t_ct_unfold_raw
        have ⟨v, hv⟩ := Detail.loadVal_region_u8 (a := src) (len := srcLen) (i := i)
          (R := region dst len.toNat ⋆ R) (by omega) hsFit (sep_ac hmL)
        have hst := Detail.store_region_u8 v (a := dst) (len := len.toNat) (i := i)
          (R := region src srcLen ⋆ R) hilt (Nat.le_of_lt len.isLt) (sep_ac hmL)
        exact ⟨v, hv, hst.1, hNext _ _ (sep_ac hst.2) (by simp [List.append_assoc])⟩)
public theorem sha512XorPad128_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha512XorPad128CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha512XorPad128Fn.body xs m tr Q X := by
  rintro ⟨dst, src, padW, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha512XorPad128Fn, sha512XorPad128Leak]
  refine wpGen_ct_join_group (fun _ m' tr' => (region dst 128 ⋆ region src 128 ⋆ R) m' ∧
      tr' = tr ++ sha512XorPad128Leak dst src)
    (fun _ _ m' tr' ⟨hm', htr'⟩ => by t_ct_unfold_raw; exact htr' ▸ hQ m' hm')
    fun Jd hJd => ?_
  let body : Nat → LeakTrace := fun i =>
    [.load i64 (src + BitVec.ofNat 64 (8 * i)), .store i64 (dst + BitVec.ofNat 64 (8 * i))]
  refine wpGen_ct_loop_group (fun n (idx, _) m' tr' => n ≤ 16 ∧
      idx = BitVec.ofNat 64 (16 - n) ∧ (region dst 128 ⋆ region src 128 ⋆ R) m' ∧
      tr' = tr ++ iterLeak 0 (16 - n) fun j => [.branch true] ++ body j) ?_ ?_
  · intro J n (idx, _) m' tr' ih ⟨hn, hidx, hm', htr'⟩; t_ct_unfold_raw
    dsimp only [CmpOp.evalBits]; let i := 16 - n
    have hult := bv64_ult_iff (i := i) (c := 16#64) (by omega); rw [← hidx] at hult
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hi : i < 16 := (show (16#64 : BitVec 64).toNat = 16 from rfl) ▸ hult.1 hc
      rw [hc, hidx, bv64_shl3_eq]
      have ⟨v, hv⟩ := Detail.loadVal_region_u64 (a := src) (len := 128) (off := 8 * i)
        (R := region dst 128 ⋆ R) (by omega) (by decide) (sep_ac hm')
      have hst := Detail.store_region_u64 (v ^^^ padW) (a := dst) (len := 128) (off := 8 * i)
        (R := region src 128 ⋆ R) (by omega) (by decide) (sep_ac hm')
      have hsub : 16 - (16 - (i + 1)) = i + 1 := by omega
      refine ⟨v, hv, hst.1, ih (16 - (i + 1)) _ _ _ (by omega)
        ⟨by omega, by rw [hsub, bv64_ofNat_add_one], sep_ac hst.2, ?_⟩⟩
      rw [hsub, htr']; simpa [body, List.append_assoc] using forLeak_step tr i body
    · have := hult.2 hc; have heq : i = 16 := by
        rw [show (16#64 : BitVec 64).toNat = 16 from rfl] at this; omega
      rw [hc]; refine hJd () _ _ ⟨hm', ?_⟩
      simp only [htr', i, heq, sha512XorPad128Leak, forLeak, body, List.append_assoc]
  · intro J hJ; t_ct_unfold_raw
    exact hJ 16 (0#64, ()) m tr ⟨Nat.le_refl _, by simp, hm, by simp [iterLeak]⟩
public theorem ctEq64_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, ctEq64CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ ctEq64Fn.body xs m tr Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, ctEq64Fn]; t_ct_unfold_raw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ :=
    load8_region_bits (b := 8) (R := region pb 64 ⋆ R) (by decide) (by decide) pa
      (by rw [show 8 * 8 = 64 from rfl]; exact sep_ac hm)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ :=
    load8_region_bits (b := 8) (R := region pa 64 ⋆ R) (by decide) (by decide) pb
      (by rw [show 8 * 8 = 64 from rfl]; exact sep_ac hm)
  refine ⟨a0, ha0, a1, ha1, a2, ha2, a3, ha3, a4, ha4, a5, ha5, a6, ha6, a7, ha7,
    b0, hb0, b1, hb1, b2, hb2, b3, hb3, b4, hb4, b5, hb5, b6, hb6, b7, hb7, ?_⟩
  simpa [ctEq64Leak, loads8, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ _ m hm
public theorem sha512CtxUpdate_ct :
    ∀ xs m tr Q X, sha512CtxUpdateCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnvFull sha512CtxUpdateFn.body xs m tr Q X := by
  rintro ⟨ctx, total, data, len, kptr, ⟨⟩⟩ m tr Q X ⟨dataLen, R, hlenLe, hdFit, hm, hQ⟩
  dsimp only [Func.wpGen, sha512CtxUpdateFn]; t_ct_unfold_raw
  have hctxSp : region ctx 320 =
      (region ctx 64 ⋆ region (ctx + 64) 128 ⋆ region (ctx + 192) 128) := by
    rw [show (320 : Nat) = (64 + 128) + 128 from rfl, region_split (by decide),
      region_split (by decide)]; rfl
  refine wpGen_ct_join_group (ts := [i64, i64, i64])
      (fun (totA, datA, lenA, ()) mA trA =>
        ∃ dLenA RA, lenA.toNat ≤ dLenA ∧ dLenA ≤ 2 ^ 64 ∧ totA + lenA = total + len ∧
          (region ctx 320 ⋆ region datA dLenA ⋆ region kptr 640 ⋆ RA) mA ∧
          ∀ m', (region ctx 320 ⋆ region datA dLenA ⋆ region kptr 640 ⋆ RA) m' →
            Q (total + len, ()) m' (trA ++ sha512CtxAlignLeak ctx datA lenA kptr)) ?_ ?_
  · rintro _ ⟨totA, datA, lenA, ⟨⟩⟩ mA trA ⟨dLenA, RA, hleA, hdFitA, hsumA, hmA, hQA⟩
    dsimp only [Blocks.get_here]; t_ct_unfold_raw
    have hmAs := hmA; rw [hctxSp] at hmAs
    have hmul : 128 * (lenA >>> (7 : Nat)).toNat ≤ dLenA := by
      have ⟨hq, _, _⟩ := bv64_stream_split lenA
      rw [hq]; have := Nat.mul_div_le lenA.toNat 128; omega
    refine wpGen_ct_call_has (fun _ m1 tr1 => (region ctx 64 ⋆ region datA dLenA ⋆
        region kptr 640 ⋆ region (ctx + 192) 128 ⋆ (region (ctx + 64) 128 ⋆ RA)) m1 ∧
        tr1 = trA ++ [.call "sha512_compress_blocks"] ++
          sha512CompressBlocksLeak ctx datA (lenA >>> (7 : Nat)) kptr (ctx + 192)) ?_ ?_
    · rw [sha512CtEnvFull_call_compB]; dsimp only [vals, Arg.val]
      exact ⟨dLenA, region (ctx + 64) 128 ⋆ RA, hmul, hdFitA, sep_upd_compB hmAs,
        fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩
    · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; t_ct_unfold_raw
      have ⟨hq, hrem, _⟩ := bv64_stream_split lenA
      have hoff : ((lenA >>> (7 : Nat)) <<< (7 : Nat)) =
          BitVec.ofNat 64 (128 * (lenA.toNat / 128)) := by
        rw [show (lenA >>> (7 : Nat)) = BitVec.ofNat 64 (lenA.toNat / 128) from
          BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
        exact bv64_shl7_nat _ (by have := Nat.mul_div_le lenA.toNat 128; omega)
      have hspD := region_split (a := datA) (n1 := 128 * (lenA.toNat / 128))
        (n2 := dLenA - 128 * (lenA.toNat / 128)) (by omega)
      rw [show 128 * (lenA.toNat / 128) + (dLenA - 128 * (lenA.toNat / 128)) = dLenA by omega]
        at hspD
      have hspB := region_split (a := ctx + 64) (n1 := (lenA &&& 127).toNat)
        (n2 := 128 - (lenA &&& 127).toNat) (by rw [hrem]; omega)
      rw [show (lenA &&& 127).toNat + (128 - (lenA &&& 127).toNat) = 128 by rw [hrem]; omega]
        at hspB
      rw [hspD, hspB] at hm1
      refine wpGen_ct_call_has (fun _ m2 tr2 => (region (ctx + 64) (lenA &&& 127).toNat ⋆
          region (datA + BitVec.ofNat 64 (128 * (lenA.toNat / 128)))
            (dLenA - 128 * (lenA.toNat / 128)) ⋆
          (region (ctx + 64 + BitVec.ofNat 64 (lenA &&& 127).toNat)
            (128 - (lenA &&& 127).toNat) ⋆ region ctx 64 ⋆
            region datA (128 * (lenA.toNat / 128)) ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆
            RA)) m2 ∧
          tr2 = trA ++ sha512CtxAlignLeak ctx datA lenA kptr) ?_ ?_
      · rw [sha512CtEnvFull_call_copy]; dsimp only [vals, Arg.val]
        refine ⟨dLenA - 128 * (lenA.toNat / 128),
          region (ctx + 64 + BitVec.ofNat 64 (lenA &&& 127).toNat) (128 - (lenA &&& 127).toNat) ⋆
            region ctx 64 ⋆ region datA (128 * (lenA.toNat / 128)) ⋆ region kptr 640 ⋆
            region (ctx + 192) 128 ⋆ RA,
          by rw [hrem]; omega, by omega,
          by rw [show BitVec.toNat (7 : BitVec 64) % 64 = 7 from rfl, hoff]
             exact sep_upd_copyA hm1,
          fun m2 hm2 => ⟨by rw [show BitVec.toNat (7 : BitVec 64) % 64 = 7 from rfl, hoff] at hm2
                            exact hm2, by simp [sha512CtxAlignLeak, List.append_assoc]⟩⟩
      · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩; t_ct_unfold_raw
        have hm2' : (region ctx 320 ⋆ region datA dLenA ⋆ region kptr 640 ⋆ RA) m2 := by
          rw [hctxSp, hspD, hspB]; exact sep_ct_upd_m2 hm2
        rw [hsumA]; exact hQA m2 hm2'
  · intro J hJ; t_ct_unfold_raw
    let blen := total &&& 127
    have hblenLt : blen.toNat < 128 := by
      have ⟨_, hr, _⟩ := bv64_stream_split total
      change (total &&& 127).toNat < 128; rw [hr]; exact Nat.mod_lt _ (by decide)
    dsimp only [CmpOp.evalBits]; rw [show (0 : BitVec 64) = 0#64 from rfl]
    by_cases h0 : blen = 0#64
    · rw [show (total &&& 127) = blen from rfl, h0, decide_eq_true rfl]
      refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
      refine hJ (total, data, len, ()) m _ ⟨dataLen, R, hlenLe, hdFit, rfl, hm, fun m' hm' => ?_⟩
      have h0' : total &&& 127#64 = 0#64 := h0
      simpa [sha512CtxUpdateLeak, h0', List.append_assoc] using hQ m' hm'
    · rw [show (total &&& 127) = blen from rfl, decide_eq_false h0]
      refine ⟨fun heq => Bool.noConfusion heq, fun _ => ?_⟩
      let need := 128 - blen
      have hneedNat : need.toNat = 128 - blen.toNat := by
        rw [show need = 128#64 - blen from rfl,
          BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
      have hspB : region (ctx + 64) 128 =
          (region (ctx + 64) blen.toNat ⋆ region (ctx + 64 + blen) need.toNat) := by
        have hs := region_split (a := ctx + 64) (n1 := blen.toNat) (n2 := need.toNat) (by omega)
        rw [show blen.toNat + need.toNat = 128 by omega, BitVec.ofNat_toNat] at hs; exact hs
      rw [show (128 - blen) = need from rfl]
      by_cases hcan : need.ule len = true
      · rw [hcan]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        have hneedLe : need.toNat ≤ len.toNat := of_decide_eq_true hcan
        have hmS := hm; rw [hctxSp, hspB] at hmS
        refine wpGen_ct_call_has (fun _ m1 tr1 => (region (ctx + 64 + blen) need.toNat ⋆
            region data dataLen ⋆ (region (ctx + 64) blen.toNat ⋆ region ctx 64 ⋆
              region (ctx + 192) 128 ⋆ region kptr 640 ⋆ R)) m1 ∧
            tr1 = tr ++ [.branch false, .branch true, .call "sha512_copy_bytes"] ++
              sha512CopyBytesLeak (ctx + 64 + blen) data need) ?_ ?_
        · rw [sha512CtEnvFull_call_copy]; dsimp only [vals, Arg.val]
          exact ⟨dataLen, region (ctx + 64) blen.toNat ⋆ region ctx 64 ⋆ region (ctx + 192) 128 ⋆
              region kptr 640 ⋆ R, by omega, hdFit, sep_cu1 hmS,
            fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩
        · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩
          have hm1' : (region ctx 64 ⋆ region (ctx + 64) 128 ⋆ region kptr 640 ⋆
              region (ctx + 192) 128 ⋆ (region data dataLen ⋆ R)) m1 := by
            rw [hspB]; exact sep_cu2 hm1
          refine ctFull_call0 (P := region ctx 64 ⋆ region (ctx + 64) 128 ⋆ region kptr 640 ⋆
              region (ctx + 192) 128) (R := region data dataLen ⋆ R)
            (l := sha512CompressWLeak ctx (ctx + 64) kptr (ctx + 192))
            (fun _ _ h => h) hm1' fun m2 hm2 => ?_
          t_ct_unfold_raw
          have hspD := region_split (a := data) (n1 := need.toNat) (n2 := dataLen - need.toNat)
            (by omega)
          rw [show need.toNat + (dataLen - need.toNat) = dataLen by omega, BitVec.ofNat_toNat]
            at hspD
          rw [hspD] at hm2
          have hlenSub : (len - need).toNat = len.toNat - need.toNat :=
            BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hneedLe])
          have hsum1 : total + need + (len - need) = total + len := by bv_omega
          refine hJ (total + need, data + need, len - need, ()) m2 _ ⟨dataLen - need.toNat,
            region data need.toNat ⋆ R, by omega, by omega, hsum1,
            by rw [hctxSp]; exact sep_cu3 hm2, fun m' hm' => ?_⟩
          have hm'' : (region ctx 320 ⋆ region data dataLen ⋆ region kptr 640 ⋆ R) m' := by
            rw [hspD]; exact sep_ac hm'
          have h0' : total &&& 127#64 ≠ 0#64 := h0
          have hcan' : (128#64 - (total &&& 127#64)).ule len = true := hcan
          simpa [sha512CtxUpdateLeak, h0', hcan', blen, need, List.append_assoc] using hQ m' hm''
      · have hcanF : need.ule len = false := Bool.eq_false_iff.mpr hcan
        rw [hcanF]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        have hlenLt : len.toNat < need.toNat := by
          have := of_decide_eq_false hcanF; omega
        have hspB2 := region_split (a := ctx + 64 + blen) (n1 := len.toNat)
          (n2 := need.toNat - len.toNat) (by omega)
        rw [show len.toNat + (need.toNat - len.toNat) = need.toNat by omega] at hspB2
        have hmS := hm; rw [hctxSp, hspB, hspB2] at hmS
        refine wpGen_ct_call_has (fun _ m1 tr1 => (region (ctx + 64 + blen) len.toNat ⋆
            region data dataLen ⋆ (region (ctx + 64 + blen + BitVec.ofNat 64 len.toNat)
              (need.toNat - len.toNat) ⋆ region (ctx + 64) blen.toNat ⋆ region ctx 64 ⋆
              region (ctx + 192) 128 ⋆ region kptr 640 ⋆ R)) m1 ∧
            tr1 = tr ++ sha512CtxUpdateLeak ctx total data len kptr) ?_ ?_
        · rw [sha512CtEnvFull_call_copy]; dsimp only [vals, Arg.val]
          have h0' : total &&& 127#64 ≠ 0#64 := h0
          have hcanF' : (128#64 - (total &&& 127#64)).ule len = false := hcanF
          exact ⟨dataLen, region (ctx + 64 + blen + BitVec.ofNat 64 len.toNat)
              (need.toNat - len.toNat) ⋆ region (ctx + 64) blen.toNat ⋆ region ctx 64 ⋆
              region (ctx + 192) 128 ⋆ region kptr 640 ⋆ R, hlenLe, hdFit, sep_cu4 hmS,
            fun _ h => ⟨h, by simp [sha512CtxUpdateLeak, h0', hcanF', blen, List.append_assoc]⟩⟩
        · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; t_ct_unfold_raw
          have hm1' : (region ctx 320 ⋆ region data dataLen ⋆ region kptr 640 ⋆ R) m1 := by
            rw [hctxSp, hspB, hspB2]; exact sep_cu5 hm1
          exact hQ m1 hm1'
public theorem sha512CtxFinal_ct :
    ∀ xs m tr Q X, sha512CtxFinalCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnvFull sha512CtxFinalFn.body xs m tr Q X := by
  rintro ⟨out, ctx, total, kptr, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha512CtxFinalFn]; t_ct_unfold_raw
  let buf := ctx + 64; let wptr := ctx + 192; let blen := total &&& 127
  have hblenLt : blen.toNat < 128 := by
    have ⟨_, hr, _⟩ := bv64_stream_split total
    change (total &&& 127).toNat < 128; rw [hr]; exact Nat.mod_lt _ (by decide)
  have hctxSp : region ctx 320 = (region ctx 64 ⋆ region buf 128 ⋆ region wptr 128) := by
    rw [show (320 : Nat) = (64 + 128) + 128 from rfl, region_split (by decide),
      region_split (by decide)]; rfl
  have hmS := hm; rw [hctxSp] at hmS
  have hst80 := Detail.store_region_u8 128#8 (a := buf) (len := 128) (i := blen.toNat)
    (R := region out 64 ⋆ region ctx 64 ⋆ region wptr 128 ⋆ region kptr 640 ⋆ R) hblenLt
    (by decide) (sep_ac hmS)
  rw [BitVec.ofNat_toNat] at hst80
  have hult := bv64_ult_const (x := blen) (c := 112) (by decide)
  dsimp only [CmpOp.evalBits]; refine ⟨hst80.1, fun hlt => ?_, fun hge => ?_⟩
  · have hlt112 := hult.1 hlt
    have hspZ := region_slice buf (off := blen.toNat + 1) (slice := 111 - blen.toNat) (len := 128)
      (by omega) (by decide)
    have hsub1 : (111#64 - blen).toNat = 111 - blen.toNat := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
    have hzp : buf + BitVec.ofNat 64 (blen.toNat + 1) = buf + blen + 1#64 := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, show BitVec.setWidth 64 blen = blen from rfl,
        ← BitVec.add_assoc]
    have hm1 := hst80.2; rw [hspZ, hzp, ← hsub1] at hm1
    let Rz1 := region buf (blen.toNat + 1) ⋆ region (buf + BitVec.ofNat 64 (blen.toNat + 1 +
      (111#64 - blen).toNat)) (128 - (blen.toNat + 1) - (111#64 - blen).toNat) ⋆
      region out 64 ⋆ region ctx 64 ⋆ region wptr 128 ⋆ region kptr 640 ⋆ R
    refine ctFull_call0 (P := region (buf + blen + 1#64) (111#64 - blen).toNat) (R := Rz1)
      (l := sha512MemzeroLeak (buf + blen + 1#64) (111#64 - blen)) (fun _ _ h => h)
      (by dsimp only [Rz1]; exact sep_ac hm1) fun m2 hm2 => ?_
    t_ct_unfold_raw
    have hm2b : (region buf 128 ⋆ (region out 64 ⋆ region ctx 64 ⋆ region wptr 128 ⋆
        region kptr 640 ⋆ R)) m2 := by
      rw [hspZ, hzp, ← hsub1]; dsimp only [Rz1] at hm2; exact sep_ac hm2
    have h112 := Detail.store_region_u64 (bswapBits (total >>> 61)) (a := buf) (len := 128)
      (off := 112) (by decide) (by decide) hm2b
    have h120 := Detail.store_region_u64 (bswapBits (total <<< 3)) (a := buf) (len := 128)
      (off := 120) (by decide) (by decide) h112.2
    refine ⟨h112.1, h120.1, ctFull_call0 (P := region ctx 64 ⋆ region buf 128 ⋆ region kptr 640 ⋆
        region wptr 128) (R := region out 64 ⋆ R) (l := sha512CompressWLeak ctx buf kptr wptr)
        (fun _ _ h => h) (sep_ac h120.2) fun m3 hm3 => ctFull_call0
        (P := region out 64 ⋆ region ctx 64)
        (R := region buf 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)
        (l := sha512StoreBeLeak out ctx) (fun _ _ h => h) (sep_ac hm3) fun m4 hm4 => by
          t_ct_unfold_raw
          have hm4' : (region out 64 ⋆ region ctx 320 ⋆ region kptr 640 ⋆ R) m4 := by
            rw [hctxSp]; exact sep_ac hm4
          have htr : tr ++ [LeakEvent.store i8 (ctx + 64 + (total &&& 127))] ++
              [LeakEvent.branch ((total &&& 127).ult 112)] ++ [LeakEvent.call "sha512_memzero"] ++
              sha512MemzeroLeak (buf + blen + 1#64) (111#64 - blen) ++
              [LeakEvent.store i64 (ctx + 64 + 112)] ++ [LeakEvent.store i64 (ctx + 64 + 120)] ++
              [LeakEvent.call "sha512_compress_w"] ++ sha512CompressWLeak ctx buf kptr wptr ++
              [LeakEvent.call "sha512_store_be"] ++ sha512StoreBeLeak out ctx =
              tr ++ sha512CtxFinalLeak out ctx total kptr := by
            simp only [sha512CtxFinalLeak, buf, wptr, blen, hlt, List.append_assoc,
              List.cons_append, List.nil_append]
            have h112' : (total &&& 127#64).toNat < 112 := hlt112
            rw [ite_eq_left h112']; rfl
          exact htr ▸ hQ m4 hm4'⟩
  · have hge112 : ¬ blen.toNat < 112 := by have := hult.2 hge; omega
    have hspZ := region_slice buf (off := blen.toNat + 1) (slice := 127 - blen.toNat) (len := 128)
      (by omega) (by decide)
    have hsub2 : (127#64 - blen).toNat = 127 - blen.toNat := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
    have hzp : buf + BitVec.ofNat 64 (blen.toNat + 1) = buf + blen + 1#64 := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, show BitVec.setWidth 64 blen = blen from rfl,
        ← BitVec.add_assoc]
    have hm1 := hst80.2; rw [hspZ, hzp, ← hsub2] at hm1
    let Rz2 := region buf (blen.toNat + 1) ⋆ region (buf + BitVec.ofNat 64 (blen.toNat + 1 +
      (127#64 - blen).toNat)) (128 - (blen.toNat + 1) - (127#64 - blen).toNat) ⋆
      region out 64 ⋆ region ctx 64 ⋆ region wptr 128 ⋆ region kptr 640 ⋆ R
    refine ctFull_call0 (P := region (buf + blen + 1#64) (127#64 - blen).toNat) (R := Rz2)
      (l := sha512MemzeroLeak (buf + blen + 1#64) (127#64 - blen)) (fun _ _ h => h)
      (by dsimp only [Rz2]; exact sep_ac hm1) fun m2 hm2 => ?_
    have hm2b : (region ctx 64 ⋆ region buf 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆
        (region out 64 ⋆ R)) m2 := by
      rw [hspZ, hzp, ← hsub2]; dsimp only [Rz2] at hm2; exact sep_ac hm2
    refine ctFull_call0 (P := region ctx 64 ⋆ region buf 128 ⋆ region kptr 640 ⋆ region wptr 128)
      (R := region out 64 ⋆ R) (l := sha512CompressWLeak ctx buf kptr wptr)
      (fun _ _ h => h) hm2b fun m3 hm3 => ?_
    have hsp112 := region_split (a := buf) (n1 := 112) (n2 := 16) (by decide)
    rw [show (112 + 16 : Nat) = 128 from rfl] at hsp112
    have hm3s := hm3; rw [hsp112] at hm3s
    refine ctFull_call0 (P := region buf 112)
      (R := region (buf + 112#64) 16 ⋆ region ctx 64 ⋆ region kptr 640 ⋆ region wptr 128 ⋆
        region out 64 ⋆ R) (l := sha512MemzeroLeak buf 112#64) (fun _ _ h => h)
      (sep_ac hm3s) fun m4 hm4 => ?_
    t_ct_unfold_raw
    have hm4b : (region buf 128 ⋆ (region ctx 64 ⋆ region kptr 640 ⋆ region wptr 128 ⋆
        region out 64 ⋆ R)) m4 := by rw [hsp112]; exact sep_ac hm4
    have h112 := Detail.store_region_u64 (bswapBits (total >>> 61)) (a := buf) (len := 128)
      (off := 112) (by decide) (by decide) hm4b
    have h120 := Detail.store_region_u64 (bswapBits (total <<< 3)) (a := buf) (len := 128)
      (off := 120) (by decide) (by decide) h112.2
    refine ⟨h112.1, h120.1, ctFull_call0 (P := region ctx 64 ⋆ region buf 128 ⋆ region kptr 640 ⋆
        region wptr 128) (R := region out 64 ⋆ R) (l := sha512CompressWLeak ctx buf kptr wptr)
        (fun _ _ h => h) (sep_ac h120.2) fun m5 hm5 => ctFull_call0
        (P := region out 64 ⋆ region ctx 64)
        (R := region buf 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)
        (l := sha512StoreBeLeak out ctx) (fun _ _ h => h) (sep_ac hm5) fun m6 hm6 => by
          t_ct_unfold_raw
          have hm6' : (region out 64 ⋆ region ctx 320 ⋆ region kptr 640 ⋆ R) m6 := by
            rw [hctxSp]; exact sep_ac hm6
          have htr : tr ++ [LeakEvent.store i8 (ctx + 64 + (total &&& 127))] ++
              [LeakEvent.branch ((total &&& 127).ult 112)] ++ [LeakEvent.call "sha512_memzero"] ++
              sha512MemzeroLeak (buf + blen + 1#64) (127#64 - blen) ++
              [LeakEvent.call "sha512_compress_w"] ++ sha512CompressWLeak ctx buf kptr wptr ++
              [LeakEvent.call "sha512_memzero"] ++ sha512MemzeroLeak buf 112#64 ++
              [LeakEvent.store i64 (ctx + 64 + 112)] ++ [LeakEvent.store i64 (ctx + 64 + 120)] ++
              [LeakEvent.call "sha512_compress_w"] ++ sha512CompressWLeak ctx buf kptr wptr ++
              [LeakEvent.call "sha512_store_be"] ++ sha512StoreBeLeak out ctx =
              tr ++ sha512CtxFinalLeak out ctx total kptr := by
            simp only [sha512CtxFinalLeak, buf, wptr, blen, hge, List.append_assoc,
              List.cons_append, List.nil_append]
            have hge112' : ¬ (total &&& 127#64).toNat < 112 := hge112
            rw [ite_eq_right hge112']; rfl
          exact htr ▸ hQ m6 hm6'⟩
public theorem hmacNormKey512_ct :
    ∀ xs m tr Q X, hmacNormKey512CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnvFull hmacNormKey512Fn.body xs m tr Q X := by
  rintro ⟨kblk, key, klen, kptr, work, ⟨⟩⟩ m tr Q X ⟨hkok, R, hm, hQ⟩
  dsimp only [Func.wpGen, hmacNormKey512Fn]
  refine ctFull_call0 (P := region kblk 128)
    (R := region key klen.toNat ⋆ region kptr 640 ⋆ region work 320 ⋆ R)
    (l := sha512MemzeroLeak kblk 128#64) (fun _ _ h => h) (sep_ac hm) fun m1 hm1 => ?_
  t_ct_unfold_raw; have hugt := bv64_ugt_const klen (c := 128) (by decide)
  dsimp only [CmpOp.evalBits]; refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have h128 := hugt.1 hgt
    have hsp := region_split (a := kblk) (n1 := 64) (n2 := 64) (by decide)
    rw [show (64 + 64 : Nat) = 128 from rfl] at hsp; rw [hsp] at hm1
    refine wpGen_ct_call_has (fun _ m2 tr2 => (region kblk 64 ⋆ region key klen.toNat ⋆
        region kptr 640 ⋆ region work 320 ⋆ (region (kblk + 64) 64 ⋆ R)) m2 ∧
        tr2 = tr ++ hmacNormKey512Leak kblk key klen kptr work) ?_ ?_
    · rw [sha512CtEnvFull_call_hashK]; dsimp only [vals, Arg.val]
      simp only [sha512HashKCtSpec, ctSpecCond, hkok, ite_true]
      exact ⟨region (kblk + 64) 64 ⋆ R, sep_ac hm1, fun m2 hm2 => ⟨hm2, by
        simp [hmacNormKey512Leak, h128, List.append_assoc]; exact hgt⟩⟩
    · rintro _ m2 tr2 ⟨hm2, rfl⟩; t_ct_unfold_raw
      exact hQ m2 (by rw [hsp]; exact sep_ac hm2)
  · have hle128 := hugt.2 hle
    have hsp := region_split (a := kblk) (n1 := klen.toNat) (n2 := 128 - klen.toNat) (by omega)
    rw [show klen.toNat + (128 - klen.toNat) = 128 by omega] at hsp; rw [hsp] at hm1
    refine wpGen_ct_call_has (fun _ m2 tr2 => (region kblk klen.toNat ⋆ region key klen.toNat ⋆
        (region (kblk + BitVec.ofNat 64 klen.toNat) (128 - klen.toNat) ⋆ region kptr 640 ⋆
          region work 320 ⋆ R)) m2 ∧ tr2 = tr ++ hmacNormKey512Leak kblk key klen kptr work) ?_ ?_
    · rw [sha512CtEnvFull_call_copy]; dsimp only [vals, Arg.val]
      exact ⟨klen.toNat, _, Nat.le_refl _, Nat.le_of_lt klen.isLt, sep_ac hm1,
        fun m2 hm2 => ⟨hm2, by simp [hmacNormKey512Leak, hle128, List.append_assoc]; exact hle⟩⟩
    · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩; t_ct_unfold_raw
      exact hQ m2 (by rw [hsp]; exact sep_ac hm2)
public theorem hmacOuterHash512_ct :
    ∀ xs m tr Q X, hmacOuterHash512CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnvFull hmacOuterHash512Fn.body xs m tr Q X := by
  rintro ⟨out, opad, idig, kptr, ctx, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, hmacOuterHash512Fn]
  have hctxSp := region_split (a := ctx) (n1 := 64) (n2 := 256) (by decide)
  rw [show (64 + 256 : Nat) = 320 from rfl] at hctxSp; rw [hctxSp] at hm
  refine ctFull_call0 (P := region ctx 64)
    (R := region (ctx + 64#64) 256 ⋆ region out 64 ⋆ region opad 128 ⋆ region idig 64 ⋆
      region kptr 640 ⋆ R) (l := sha512InitIvLeak ctx) (fun _ _ h => h)
    (sep_ac hm) fun m1 hm1 => ?_
  have hm1' : (region ctx 320 ⋆ region opad 128 ⋆ region kptr 640 ⋆
      (region out 64 ⋆ region idig 64 ⋆ R)) m1 := by rw [hctxSp]; exact sep_ac hm1
  refine wpGen_ct_call_has (fun r m2 tr2 => r = (128#64, ()) ∧ (region ctx 320 ⋆ region opad 128 ⋆
      region kptr 640 ⋆ (region out 64 ⋆ region idig 64 ⋆ R)) m2 ∧
      tr2 = tr ++ [.call "sha512_init_iv"] ++ sha512InitIvLeak ctx ++
        [.call "sha512_ctx_update"] ++ sha512CtxUpdateLeak ctx 0#64 opad 128#64 kptr) ?_ ?_
  · rw [sha512CtEnvFull_call_upd]
    exact ⟨128, region out 64 ⋆ region idig 64 ⋆ R, by decide, by decide, hm1',
      fun _ h => ⟨rfl, h, by simp [List.append_assoc]⟩⟩
  · rintro _ m2 tr2 ⟨rfl, hm2, rfl⟩
    refine wpGen_ct_call_has (fun r m3 tr3 => r = (192#64, ()) ∧ (region ctx 320 ⋆ region idig 64 ⋆
        region kptr 640 ⋆ (region out 64 ⋆ region opad 128 ⋆ R)) m3 ∧
        tr3 = tr ++ [.call "sha512_init_iv"] ++ sha512InitIvLeak ctx ++
          [.call "sha512_ctx_update"] ++ sha512CtxUpdateLeak ctx 0#64 opad 128#64 kptr ++
          [.call "sha512_ctx_update"] ++ sha512CtxUpdateLeak ctx 128#64 idig 64#64 kptr) ?_ ?_
    · rw [sha512CtEnvFull_call_upd]
      exact ⟨64, region out 64 ⋆ region opad 128 ⋆ R, by decide, by decide, sep_ac hm2,
        fun _ h => ⟨rfl, h, by simp [List.append_assoc]⟩⟩
    · rintro _ m3 tr3 ⟨rfl, hm3, rfl⟩
      refine ctFull_call0 (P := region out 64 ⋆ region ctx 320 ⋆ region kptr 640)
        (R := region opad 128 ⋆ region idig 64 ⋆ R)
        (l := sha512CtxFinalLeak out ctx 192#64 kptr) (fun _ _ h => h) (sep_ac hm3) fun m4 hm4 => by
        t_ct_unfold_raw
        simpa [hmacOuterHash512Leak, List.append_assoc] using hQ m4 (sep_ac hm4)
public theorem hmacSha512Verify_ct :
    ∀ xs m tr Q X, hmacSha512VerifyCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnvFull hmacSha512VerifyFn.body xs m tr Q X := by
  rintro ⟨tag, key, klen, msg, mlen, work, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hmacSha512VerifyFn]; t_ct_unfold_raw
  dsimp only [hmacSha512VerifyCtSpec] at hpre
  by_cases hok : klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    have hsp := region_split (a := work) (n1 := 64) (n2 := hmacWorkBytes) (by decide)
    rw [show (64 + hmacWorkBytes : Nat) = hmacSha512VerifyWorkBytes from rfl] at hsp; rw [hsp] at hm
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧ (region work 64 ⋆
        region key klen.toNat ⋆ region msg mlen.toNat ⋆ region (work + 64) hmacWorkBytes ⋆
        (region tag 64 ⋆ R)) m1 ∧ tr1 = tr ++ [.call "hmac_sha512"] ++
        hmacSha512Leak work key klen msg mlen (work + 64)) ?_ ?_
    · rw [sha512CtEnvFull_call_hmac]; dsimp only [vals, Arg.val]
      simp only [hmacSha512CtSpec, ctSpecCond, hok]
      exact ⟨region tag 64 ⋆ R, sep_ac hm, fun _ h => ⟨trivial, h, by simp⟩⟩
    · rintro _ m1 tr1 ⟨rfl, hm1, rfl⟩; t_ct_unfold_raw
      refine ⟨fun h10 => absurd h10 (by decide), fun _ => ?_⟩
      refine wpGen_ct_call_has (fun (r, ()) m2 tr2 => (region tag 64 ⋆ region work 64 ⋆
          (region key klen.toNat ⋆ region msg mlen.toNat ⋆ region (work + 64) hmacWorkBytes ⋆ R)) m2
          ∧ tr2 = tr ++ [.call "hmac_sha512"] ++
              hmacSha512Leak work key klen msg mlen (work + 64) ++
            [.branch false, .call "ct_eq64"] ++ ctEq64Leak tag work) ?_ ?_
      · rw [sha512CtEnvFull_call_ctEq]; dsimp only [vals, Arg.val]
        exact ⟨region key klen.toNat ⋆ region msg mlen.toNat ⋆
          region (work + 64) hmacWorkBytes ⋆ R, sep_ac hm1,
          fun _ _ h => ⟨h, by simp [CmpOp.evalBits, List.append_assoc]⟩⟩
      · rintro ⟨r, ⟨⟩⟩ m2 tr2 ⟨hm2, rfl⟩
        refine ctFull_call0 (P := region work 64)
          (R := region tag 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
            region (work + 64#64) hmacWorkBytes ⋆ R)
          (l := sha512MemzeroLeak work 64#64) (fun _ _ h => h) (sep_ac hm2) fun m3 hm3 => by
          t_ct_unfold_raw
          have hm3' : (region tag 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
              region work hmacSha512VerifyWorkBytes ⋆ R) m3 := by rw [hsp]; exact sep_ac hm3
          simpa [hmacSha512VerifyLeak, hok, List.append_assoc] using hQ r m3 hm3'
  · rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ m1 = m ∧
        tr1 = tr ++ [.call "hmac_sha512"] ++
          hmacSha512Leak work key klen msg mlen (work + 64)) ?_ ?_
    · rw [sha512CtEnvFull_call_hmac]; dsimp only [vals, Arg.val]
      simp only [hmacSha512CtSpec, ctSpecCond, hok, ite_false]
      exact ⟨trivial, trivial, by simp⟩
    · rintro _ m1 tr1 ⟨rfl, rfl, rfl⟩; t_ct_unfold_raw
      dsimp only [CmpOp.evalBits]; rw [show (0 : BitVec 64) = 0#64 from rfl, decide_eq_true rfl]
      refine ⟨fun _ => by simpa [hmacSha512VerifyLeak, hok, List.append_assoc] using hpre,
        fun hne => Bool.noConfusion hne⟩
public theorem hkdfExtractSha512Bssl_ct :
    ∀ xs m tr Q X, hkdfExtractSha512BsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnvFull hkdfExtractSha512BsslFn.body xs m tr Q X := by
  rintro ⟨prk, secret, seclen, salt, slen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExtractSha512BsslFn, hkdfExtractSha512BsslCtSpec, ctSpecCond]
    at hpre ⊢
  by_cases hok : slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧ Q (1#64, ()) m1 tr1 ∧
        tr1 = tr ++ hkdfExtractSha512BsslLeak prk secret seclen salt slen wk) ?_ ?_
    · rw [sha512CtEnvFull_call_hmac]; dsimp only [vals, Arg.val]
      simp only [hmacSha512CtSpec, ctSpecCond, hok]
      exact ⟨R, sep_ac hm, fun m1 hm1 => ⟨trivial,
        List.append_assoc _ _ _ ▸ hQ m1 (sep_ac hm1),
        by simp [hkdfExtractSha512BsslLeak, List.append_assoc]⟩⟩
    · rintro _ m1 tr1 ⟨rfl, hQ1, rfl⟩; t_ct_unfold_raw; exact hQ1
  · rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ Q (0#64, ()) m1 tr1 ∧
        tr1 = tr ++ hkdfExtractSha512BsslLeak prk secret seclen salt slen wk) ?_ ?_
    · rw [sha512CtEnvFull_call_hmac]; dsimp only [vals, Arg.val]
      simp only [hmacSha512CtSpec, ctSpecCond, hok, ite_false]
      exact ⟨trivial, List.append_assoc _ _ _ ▸ hpre,
        by simp [hkdfExtractSha512BsslLeak, List.append_assoc]⟩
    · rintro _ m1 tr1 ⟨rfl, hQ1, rfl⟩; t_ct_unfold_raw; exact hQ1
public theorem hkdfExpandSha512_ct :
    ∀ xs m tr Q X, hkdfExpandSha512CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnvFull hkdfExpandSha512Fn.body xs m tr Q X := by
  rintro ⟨outWs, okmLen, prk, prkLen, info, infoLen, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExpandSha512Fn]; t_ct_unfold_raw
  dsimp only [hkdfExpandSha512CtSpec, ctSpecCond] at hpre
  rw [show CmpOp.ugt.evalBits okmLen 16320 = decide (16320 < okmLen.toNat) by
    simp [CmpOp.evalBits, BitVec.ult, BitVec.toNat_ofNat]]
  refine ⟨fun hbad => ?_, fun hokm => ⟨fun hpb => ?_, fun hpl => ⟨fun hib => ?_, fun hil => ?_⟩⟩⟩
  · have hgt := of_decide_eq_true hbad
    rw [ite_eq_right (fun h => by
      dsimp [hkdfExpandValid512, hkdfMaxOkmBytes512] at h; omega)] at hpre
    simpa [hkdfExpandSha512Leak, hgt] using hpre
  · have hno := (bv64_ule_maxMsg prkLen).1 hpb
    have hle : ¬ 16320 < okmLen.toNat := of_decide_eq_false hokm
    rw [ite_eq_right (fun h => hno h.2.1)] at hpre
    simpa [hkdfExpandSha512Leak, hle, hno, hpb] using hpre
  · have hno := (bv64_ule_maxMsg infoLen).1 hib
    have hle : ¬ 16320 < okmLen.toNat := of_decide_eq_false hokm
    have hpok := (bv64_ule_maxMsg prkLen).2 hpl
    rw [ite_eq_right (fun h => hno h.2.2)] at hpre
    simpa [hkdfExpandSha512Leak, hle, hpok, hno, hpl, hib] using hpre
  · have hle : ¬ 16320 < okmLen.toNat := of_decide_eq_false hokm
    have hLle : okmLen.toNat ≤ hkdfMaxOkmBytes512 := by dsimp [hkdfMaxOkmBytes512]; omega
    have hpok := (bv64_ule_maxMsg prkLen).2 hpl
    have hiok := (bv64_ule_maxMsg infoLen).2 hil
    have hval : hkdfExpandValid512 okmLen prkLen infoLen := ⟨hLle, hpok, hiok⟩
    rw [ite_eq_left hval] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    dsimp only [CmpOp.evalBits]; rw [show (0 : BitVec 64) = 0#64 from rfl]
    by_cases hL0 : okmLen = 0#64
    · subst hL0; rw [decide_eq_true rfl]; refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add] at hm hQ
      rw [BitVec.add_zero]
      dsimp only [CmpOp.evalBits] at hpl hil
      refine ctFull_call0 (P := region outWs 1392)
        (R := region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R)
        (l := sha512MemzeroLeak outWs 1392#64) (fun _ _ h => h) (sep_ac hm) fun m1 hm1 => by
        t_ct_unfold_raw
        simpa [hkdfExpandSha512Leak, hle, hpok, hiok, hpl, hil, List.append_assoc] using
          hQ m1 (sep_ac hm1)
    · have hLpos : 0 < okmLen.toNat := by
        have : okmLen.toNat ≠ 0 := fun hz => hL0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
      rw [decide_eq_false hL0]; refine ⟨fun heq => Bool.noConfusion heq, fun _ => ?_⟩
      let L := okmLen.toNat; let nBlocks := (L + 63) / 64; let ws := outWs + okmLen
      have hsp := region_split (a := outWs) (n1 := L) (n2 := hkdfExpandWorkBytes512)
        (by dsimp [L, hkdfMaxOkmBytes512, hkdfExpandWorkBytes512] at *; omega)
      rw [BitVec.ofNat_toNat, show BitVec.setWidth 64 okmLen = okmLen from rfl] at hsp
      have hmS := hm; rw [hsp, split_work1392 ws] at hmS
      let Rk0 := region outWs L ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆
        region (ws + 1088) 128 ⋆ region (ws + 1216) 64 ⋆ region (ws + 1280) 64 ⋆
        region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆ region prk prkLen.toNat ⋆
        region info infoLen.toNat ⋆ R
      refine ctFull_call0 (P := region ws 640) (R := Rk0) (l := sha512InitKLeak ws) (fun _ _ h => h)
        (sep_ce0a hmS) fun m1 hm1 => ?_
      let Rnk := region outWs L ⋆ region (ws + 1088) 128 ⋆ region (ws + 1216) 64 ⋆
        region (ws + 1280) 64 ⋆ region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆
        region info infoLen.toNat ⋆ R
      refine ctFull_call0 (P := region (ws + 960) 128 ⋆ region prk prkLen.toNat ⋆ region ws 640 ⋆
          region (ws + 640) 320) (R := Rnk)
        (l := hmacNormKey512Leak (ws + 960) prk prkLen ws (ws + 640))
        (fun _ _ h => ⟨hpok, h⟩) (sep_ce0b hm1) fun m2 hm2 => ?_
      let InvMem : Mem 64 → Prop :=
        region outWs L ⋆ region ws 640 ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆
          region (ws + 1088) 128 ⋆ region (ws + 1216) 64 ⋆ region (ws + 1280) 64 ⋆
          region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆ region prk prkLen.toNat ⋆
          region info infoLen.toNat ⋆ R
      let stepL := hkdfExpandStep512Leak outWs okmLen info infoLen
      let tr0 := tr ++ [.branch false, .branch false, .branch false, .branch false,
        .call "sha512_init_k"] ++ sha512InitKLeak ws ++ [.call "hmac_norm_key512"] ++
        hmacNormKey512Leak (ws + 960) prk prkLen ws (ws + 640)
      have hnPos : 0 < nBlocks := by dsimp [nBlocks]; omega
      refine wpGen_ct_loop_break_group
        (fun () mEnd trEnd => InvMem mEnd ∧ trEnd = tr0 ++ doWhileLeak 0 nBlocks stepL)
        (fun rem (idx, written, plen, ()) mL trL => 1 ≤ rem ∧ rem ≤ nBlocks ∧
          let i := nBlocks - rem
          idx = BitVec.ofNat 64 i ∧ written = BitVec.ofNat 64 (64 * i) ∧
          plen = (if i = 0 then 0#64 else 64#64) ∧ InvMem mL ∧
          trL = tr0 ++ iterLeak 0 i fun j => stepL j ++ [.branch (decide (j + 1 < nBlocks))])
        (fun _ () mEnd trEnd ⟨hmE, htrE⟩ => by
          dsimp only [Blocks.get_here]
          have hmEw : (region ws hkdfExpandWorkBytes512 ⋆ (region outWs L ⋆ region prk prkLen.toNat
              ⋆ region info infoLen.toNat ⋆ R)) mEnd := by
            rw [split_work1392 ws]; exact sep_ce0e hmE
          refine ctFull_call0 (P := region ws 1392)
            (R := region outWs L ⋆ region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R)
            (l := sha512MemzeroLeak ws 1392#64) (fun _ _ h => h) hmEw fun mf hmf => by
            t_ct_unfold_raw
            have hmf' : (region outWs (L + hkdfExpandWorkBytes512) ⋆ region prk prkLen.toNat ⋆
                region info infoLen.toNat ⋆ R) mf := by rw [hsp]; exact sep_ac hmf
            rw [htrE]; simpa [hkdfExpandSha512Leak, tr0, stepL, nBlocks, L, ws, hle, hpok, hiok,
              hL0, List.append_assoc] using hQ mf hmf')
        ?_ (fun _ _ _ hL => by
          t_ct_unfold_raw
          dsimp only [CmpOp.evalBits] at hpl hil
          refine hL nBlocks (0#64, 0#64, 0#64, ()) m2 _ ⟨hnPos, Nat.le_refl _, by simp, by simp,
            by simp, sep_ce0c hm2, by
            simp [tr0, hle, hpl, hil, iterLeak, List.append_assoc]⟩)
      rintro B Loop rem ⟨idx, written, plen, ⟨⟩⟩ mL trL hB hLoop
        ⟨hr1, hrLe, rfl, rfl, rfl, hmL, htrL⟩
      dsimp only [Blocks.get_here]; t_ct_unfold_raw; let i := nBlocks - rem
      have hstC := Detail.store_region_u8 (BitVec.setWidth 8 (BitVec.ofNat 64 i + 1#64))
        (a := ws + 1344) (len := 1) (i := 0)
        (R := region outWs L ⋆ region ws 640 ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆
          region (ws + 1088) 128 ⋆ region (ws + 1216) 64 ⋆ region (ws + 1280) 64 ⋆
          region (ws + 1345) 47 ⋆ region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R)
        (by decide) (by decide) (sep_ce0d hmL)
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hstC
      refine ⟨hstC.1, ?_⟩
      let Rxor := region outWs L ⋆ region ws 640 ⋆ region (ws + 640) 320 ⋆ region (ws + 1216) 64 ⋆
        region (ws + 1280) 64 ⋆ region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆
        region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R
      refine ctFull_call0 (P := region (ws + 1088) 128 ⋆ region (ws + 960) 128) (R := Rxor)
        (l := sha512XorPad128Leak (ws + 1088) (ws + 960)) (fun _ _ h => h) (sep_ce1 hstC.2)
        fun m3 hm3 => ?_
      have hctxSp := region_split (a := ws + 640) (n1 := 64) (n2 := 256) (by decide)
      rw [show (64 + 256 : Nat) = 320 from rfl] at hctxSp
      dsimp only [Rxor] at hm3; rw [hctxSp] at hm3
      let Riv := region (ws + 640 + 64#64) 256 ⋆ region (ws + 1088) 128 ⋆ region (ws + 960) 128 ⋆
        region outWs L ⋆ region ws 640 ⋆ region (ws + 1216) 64 ⋆ region (ws + 1280) 64 ⋆
        region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆ region prk prkLen.toNat ⋆
        region info infoLen.toNat ⋆ R
      refine ctFull_call0 (P := region (ws + 640) 64) (R := Riv) (l := sha512InitIvLeak (ws + 640))
        (fun _ _ h => h) (sep_ce2 hm3) fun m4 hm4 => ?_
      have hm4c : (region (ws + 640) 320 ⋆ region (ws + 1088) 128 ⋆ region ws 640 ⋆
          (region outWs L ⋆ region (ws + 960) 128 ⋆ region (ws + 1216) 64 ⋆ region (ws + 1280) 64 ⋆
            region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆ region prk prkLen.toNat ⋆
            region info infoLen.toNat ⋆ R)) m4 := by rw [hctxSp]; exact sep_ce3 hm4
      refine ctFull_upd (tot := 0#64) (len := 128#64) (dLen := 128) rfl rfl (by decide)
        (by decide) hm4c fun m5 hm5 => ?_
      let pl : BitVec 64 := if i = 0 then 0#64 else 64#64
      have hplLe : pl.toNat ≤ 64 := by dsimp [pl]; split <;> decide
      refine ctFull_upd (tot := 128#64) (len := pl) (dLen := 64) rfl rfl hplLe (by decide)
        (sep_ce4 hm5) fun m6 hm6 => ?_
      refine ctFull_upd (tot := 128#64 + pl) (len := infoLen) (dLen := infoLen.toNat) rfl rfl
        (Nat.le_refl _) (Nat.le_of_lt infoLen.isLt) (sep_ce5 hm6) fun m7 hm7 => ?_
      refine ctFull_upd (tot := 128#64 + pl + infoLen) (len := 1#64) (dLen := 1) rfl rfl
        (by decide) (by decide) (sep_ce6 hm7) fun m8 hm8 => ?_
      let Rfin := region outWs L ⋆ region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆
        region (ws + 1216) 64 ⋆ region (ws + 1344) 1 ⋆ region (ws + 1345) 47 ⋆
        region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R
      refine ctFull_call0 (P := region (ws + 1280) 64 ⋆ region (ws + 640) 320 ⋆ region ws 640)
        (R := Rfin) (l := sha512CtxFinalLeak (ws + 1280) (ws + 640)
          (128#64 + pl + infoLen + 1#64) ws) (fun _ _ h => h) (sep_ce7 hm8) fun m9 hm9 => ?_
      refine ctFull_call0 (P := region (ws + 1088) 128 ⋆ region (ws + 960) 128) (R := Rxor)
        (l := sha512XorPad128Leak (ws + 1088) (ws + 960)) (fun _ _ h => h) (sep_ce8 hm9)
        fun m10 hm10 => ?_
      let Rout := region outWs L ⋆ region (ws + 960) 128 ⋆ region (ws + 1344) 1 ⋆
        region (ws + 1345) 47 ⋆ region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R
      refine ctFull_call0 (P := region (ws + 1216) 64 ⋆ region (ws + 1088) 128 ⋆
          region (ws + 1280) 64 ⋆ region ws 640 ⋆ region (ws + 640) 320) (R := Rout)
        (l := hmacOuterHash512Leak (ws + 1216) (ws + 1088) (ws + 1280) ws (ws + 640))
        (fun _ _ h => h) (sep_ce9 hm10) fun m11 hm11 => ?_
      t_ct_unfold_raw
      have hiLt : i < nBlocks := by dsimp [i]; omega
      have h64i : 64 * i < L := by dsimp [nBlocks] at hiLt; omega
      let takeLen := min 64 (L - 64 * i)
      have hremBv : okmLen - BitVec.ofNat 64 (64 * i) = BitVec.ofNat 64 (L - 64 * i) := by
        rw [show okmLen = BitVec.ofNat 64 L from BitVec.eq_of_toNat_eq (by simp [L]),
          bv64_sub_nat L (64 * i) (by omega) (by omega)]
      have hsel : (if CmpOp.ult.evalBits (okmLen - BitVec.ofNat 64 (64 * (nBlocks - rem))) 64 = true
          then okmLen - BitVec.ofNat 64 (64 * (nBlocks - rem)) else (64 : BitVec 64)) =
          BitVec.ofNat 64 takeLen := by
        have hrem' : okmLen - BitVec.ofNat 64 (64 * (nBlocks - rem)) =
            BitVec.ofNat 64 (L - 64 * i) := hremBv
        have hult' : CmpOp.ult.evalBits (okmLen - BitVec.ofNat 64 (64 * (nBlocks - rem))) 64 =
            decide (L - 64 * i < 64) := by
          rw [hrem']; simp [CmpOp.evalBits, BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : L - 64 * i < 2 ^ 64)]
        by_cases hp : L - 64 * i < 64
        · rw [ite_eq_left (by rw [hult', decide_eq_true hp]), hrem']
          dsimp [takeLen]; rw [Nat.min_eq_right (Nat.le_of_lt hp)]
        · rw [ite_eq_right (by rw [hult', decide_eq_false hp]; exact Bool.false_ne_true)]
          dsimp [takeLen]; rw [Nat.min_eq_left (by omega : 64 ≤ L - 64 * i)]
      refine (congrArg (fun tk : Val i64 => wpGen ObsSem.ct sha512CtEnvFull Q X
        (.call (as := [i64, i64, i64]) (bs := []) "sha512_copy_bytes"
          (.var (outWs + BitVec.ofNat 64 (64 * (nBlocks - rem))), .var (outWs + okmLen + 1216),
            .var tk, ()) fun _ =>
          .let_ { code := .add i64, args := (.var (BitVec.ofNat 64 (nBlocks - rem)), .imm 1, ()) }
            fun p =>
          .let_ { code := .add i64,
                  args := (.var (BitVec.ofNat 64 (64 * (nBlocks - rem))), .var tk, ()) } fun p_1 =>
          .let_ { code := .cmp .ult i64 .bool rfl, args := (.var p_1.fst, .var okmLen, ()) }
            fun p_2 =>
          .jnz (.var p_2.fst) (.jump Loop (.var p.fst, .var p_1.fst, .imm 64, ())) (.jump B ()))
        m11 _) hsel).mpr ?_
      have hspOut := region_slice outWs (off := 64 * i) (slice := takeLen) (len := L)
        (by dsimp [takeLen]; omega) (by dsimp [L, hkdfMaxOkmBytes512] at *; omega)
      have hm11o := hm11; dsimp only [Rout] at hm11o; rw [hspOut] at hm11o
      refine wpGen_ct_call_has (fun _ m12 tr12 => InvMem m12 ∧ tr12 = trL ++ stepL i) ?_ ?_
      · rw [sha512CtEnvFull_call_copy]; dsimp only [vals, Arg.val]
        refine ⟨64, region outWs (64 * i) ⋆ region (outWs + BitVec.ofNat 64 (64 * i + takeLen))
            (L - 64 * i - takeLen) ⋆ region (ws + 1088) 128 ⋆ region (ws + 1280) 64 ⋆
            region ws 640 ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆ region (ws + 1344) 1 ⋆
            region (ws + 1345) 47 ⋆ region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [takeLen]; omega)]
             dsimp [takeLen]; omega, by decide,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [takeLen]; omega)]
             exact sep_ce10 hm11o,
          fun m12 hm12 => ⟨by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [takeLen]; omega)] at hm12
            dsimp only [InvMem]; rw [hspOut]; exact sep_ce11 hm12,
            by dsimp only [stepL, hkdfExpandStep512Leak, pl, ws, takeLen, L]
               rw [show nBlocks - rem = i from rfl]
               simp only [List.append_assoc, List.cons_append, List.nil_append]⟩⟩
      · rintro ⟨⟩ m12 tr12 ⟨hm12, rfl⟩; t_ct_unfold_raw
        rw [show nBlocks - rem = i from rfl, show (1 : BitVec 64) = 1#64 from rfl,
          bv64_add_nat i 1 (by omega), bv64_add_nat (64 * i) takeLen (by dsimp [takeLen]; omega)]
        have hultM : CmpOp.ult.evalBits (BitVec.ofNat 64 (64 * i + takeLen)) okmLen =
            decide (64 * i + takeLen < L) := by
          simp only [CmpOp.evalBits, BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp [takeLen]; omega : 64 * i + takeLen < 2 ^ 64), L]
        rw [hultM]; refine ⟨fun hmore => ?_, fun hdone => ?_⟩
        · have hmLt := of_decide_eq_true hmore
          have htk64 : takeLen = 64 := by dsimp [takeLen] at *; omega
          have hi1Lt : i + 1 < nBlocks := by dsimp [nBlocks, takeLen] at *; omega
          have hsub : nBlocks - (nBlocks - (i + 1)) = i + 1 := by omega
          refine hLoop (nBlocks - (i + 1)) _ _ _ (by omega) ⟨by omega, by omega,
            by rw [hsub], by rw [hsub, htk64, show 64 * (i + 1) = 64 * i + 64 by omega],
            by rw [hsub, ite_eq_right (Nat.succ_ne_zero i)]; rfl, hm12, ?_⟩
          have hs := doWhileLeak_step tr0 0 i nBlocks stepL hi1Lt
          simp only [Nat.zero_add] at hs; rw [hsub, htrL, hmore]; exact hs
        · have hmGe := of_decide_eq_false hdone
          have hiEnd : i + 1 = nBlocks := by dsimp [nBlocks, takeLen] at *; omega
          refine hB () _ _ ⟨hm12, ?_⟩
          have hl := doWhileLeak_last tr0 0 i nBlocks stepL hiEnd
          simp only [Nat.zero_add] at hl; rw [htrL, hdone]; exact hl
public theorem sha512Mod_allWf : ∀ fn ∈ sha512Mod.fns, fn.Wf := by
  intro fn h
  simp only [sha512Mod, sha512Fns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals t_wf_reify
public theorem sha512Mod_acyclicExt : sha512Mod.checkAcyclic = true := by t_kernel_rfl
/-- Closed `ModuleOkG ObsSem.ct sha512CtEnvFull sha512Mod` certificate covering ALL 23 functions
of `sha512Mod` (`<= std3`, `0` sorry). -/
public theorem sha512Mod_ct_ok : ModuleOkG ObsSem.ct sha512CtEnvFull sha512Mod :=
  moduleOkG_of_checkAcyclic sha512Mod_acyclicExt sha512Mod_allWf fun fn h xs m tr Q X hc => by
    have lift {as rs : List Ty} {f : Func as rs} {xs' : Tup Val as} {Q' : PostG LeakTrace rs}
        (hwf : f.Wf) (hct : f.wpGen ObsSem.ct sha512CtEnv xs' m tr Q' X) :
        f.wpGen ObsSem.ct sha512CtEnvFull xs' m tr Q' X :=
      Func.wpGen_env_mono ObsSem.ct_mono sha512CtEnv_refines_full hwf hct
    simp only [sha512Mod, sha512Fns, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hc with ⟨R, hm, hQ⟩; exact sha512InitK_ct sha512CtEnvFull hm hQ
    · rcases hc with ⟨R, hm, hQ⟩; exact sha512InitIv_ct sha512CtEnvFull hm hQ
    · rcases hc with ⟨R, hm, hQ⟩; exact sha512StoreBe_ct sha512CtEnvFull hm hQ
    · exact sha512Memzero_ct sha512CtEnvFull xs m tr Q X hc
    · exact sha512CopyBytes_ct sha512CtEnvFull xs m tr Q X hc
    · exact sha512XorPad128_ct sha512CtEnvFull xs m tr Q X hc
    · exact ctEq64_ct sha512CtEnvFull xs m tr Q X hc
    · rcases hc with ⟨R, hm, hQ⟩; exact sha512CompressW_ct sha512CtEnvFull hm hQ
    · exact lift (by t_wf_reify) (sha512Compress_ct xs m tr Q X hc)
    · exact lift (by t_wf_reify) (sha512CompressBlocks_ct xs m tr Q X hc)
    · exact lift (by t_wf_reify) (sha512FinalizeTail_ct xs m tr Q X hc)
    · exact sha512CtxUpdate_ct xs m tr Q X hc
    · exact sha512CtxFinal_ct xs m tr Q X hc
    · exact lift (by t_wf_reify) (sha512HashK_ct xs m tr Q X hc)
    · exact lift (by t_wf_reify) (sha512Hash_ct xs m tr Q X hc)
    · exact hmacNormKey512_ct xs m tr Q X hc
    · exact hmacOuterHash512_ct xs m tr Q X hc
    · exact lift (by t_wf_reify) (hmacSha512_ct xs m tr Q X hc)
    · exact hmacSha512Verify_ct xs m tr Q X hc
    · exact lift (by t_wf_reify) (hkdfExtractSha512_ct xs m tr Q X hc)
    · exact hkdfExtractSha512Bssl_ct xs m tr Q X hc
    · exact hkdfExpandSha512_ct xs m tr Q X hc
    · exact lift (by t_wf_reify) (sha512FiExec_ct xs m tr Q X hc)

/-! ## 6. `Func.IsCT` & 2-Run Noninterference for Verify, Extract-BSSL, & Expand -/
public abbrev hmacVerify512CtPre (tag key klen msg mlen work : BitVec 64) (m : Mem 64) : Prop :=
  if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
    ∃ R, (region tag 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
      region work hmacSha512VerifyWorkBytes ⋆ R) m
  else True
public abbrev hkdfExpand512CtPre
    (outWs okmLen prk prkLen info infoLen : BitVec 64) (m : Mem 64) : Prop :=
  if hkdfExpandValid512 okmLen prkLen infoLen then
    ∃ R, (region outWs (okmLen.toNat + hkdfExpandWorkBytes512) ⋆ region prk prkLen.toNat ⋆
      region info infoLen.toNat ⋆ R) m
  else True
public theorem hmacSha512Verify_isCT :
    Func.IsCT sha512CtEnvFull hmacSha512VerifyFn.body
      (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m)
      (fun p m => hmacVerify512CtPre p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
      (fun p => hmacSha512VerifyLeak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  intro p m tr₀ hval; apply hmacSha512Verify_ct _ m tr₀
  dsimp only [hmacSha512VerifyCtSpec, hmacVerify512CtPre] at hval ⊢; split
  · next hok => simp only [hok] at hval; rcases hval with ⟨R, hm⟩; exact ⟨R, hm, fun _ _ _ => rfl⟩
  · exact rfl
public theorem hmacSha512Verify_noninterference
    {tag key klen msg mlen work : BitVec 64} {m₁ m₂ : Mem 64}
    (h1 : hmacVerify512CtPre tag key klen msg mlen work m₁)
    (h2 : hmacVerify512CtPre tag key klen msg mlen work m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtEnvFull hmacSha512VerifyFn.body
          (tag, key, klen, msg, mlen, work, ()) m₁ [] (fun _ _ tr => tr = L)
          (fun _ _ _ _ _ => False) ∧
        Func.wpGen ObsSem.ct sha512CtEnvFull hmacSha512VerifyFn.body
          (tag, key, klen, msg, mlen, work, ()) m₂ [] (fun _ _ tr => tr = L)
          (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hmacSha512Verify_isCT (pub := (tag, key, klen, msg, mlen, work)) h1 h2
public theorem hkdfExtractSha512Bssl_isCT :
    Func.IsCT sha512CtEnvFull hkdfExtractSha512BsslFn.body
      (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m)
      (fun p m => if p.2.2.2.2.1.toNat < maxMsgBytes ∧ p.2.2.1.toNat < maxMsgBytes then
        ∃ R, (region p.1 64 ⋆ region p.2.1 p.2.2.1.toNat ⋆ region p.2.2.2.1 p.2.2.2.2.1.toNat ⋆
          region p.2.2.2.2.2 hmacWorkBytes ⋆ R) m else True)
      (fun p => hkdfExtractSha512BsslLeak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  intro p m tr₀ hval; apply hkdfExtractSha512Bssl_ct _ m tr₀
  dsimp only [hkdfExtractSha512BsslCtSpec, ctSpecCond] at hval ⊢; split
  · next hok => simp only [hok] at hval; rcases hval with ⟨R, hm⟩; exact ⟨R, hm, fun _ _ => rfl⟩
  · exact rfl
public theorem hkdfExpandSha512_isCT :
    Func.IsCT sha512CtEnvFull hkdfExpandSha512Fn.body
      (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m)
      (fun p m => hkdfExpand512CtPre p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
      (fun p => hkdfExpandSha512Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  intro p m tr₀ hval; apply hkdfExpandSha512_ct _ m tr₀
  dsimp only [hkdfExpandSha512CtSpec, ctSpecCond, hkdfExpand512CtPre] at hval ⊢; split
  · next hok => simp only [hok] at hval; rcases hval with ⟨R, hm⟩; exact ⟨R, hm, fun _ _ => rfl⟩
  · exact rfl
public theorem hkdfExpandSha512_noninterference
    {outWs okmLen prk prkLen info infoLen : BitVec 64} {m₁ m₂ : Mem 64}
    (h1 : hkdfExpand512CtPre outWs okmLen prk prkLen info infoLen m₁)
    (h2 : hkdfExpand512CtPre outWs okmLen prk prkLen info infoLen m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtEnvFull hkdfExpandSha512Fn.body
          (outWs, okmLen, prk, prkLen, info, infoLen, ()) m₁ [] (fun _ _ tr => tr = L)
          (fun _ _ _ _ _ => False) ∧
        Func.wpGen ObsSem.ct sha512CtEnvFull hkdfExpandSha512Fn.body
          (outWs, okmLen, prk, prkLen, info, infoLen, ()) m₂ [] (fun _ _ tr => tr = L)
          (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hkdfExpandSha512_isCT
    (pub := (outWs, okmLen, prk, prkLen, info, infoLen)) h1 h2
end LeanQbe.T.Examples.Crypto.Sha512

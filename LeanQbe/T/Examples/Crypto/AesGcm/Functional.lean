/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesGcm.CoreProofs
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Functional Correctness (`<= std3`), Top-Level AEAD, & `ModuleOk` (`AesGcm.Functional`)

Re-exports `AesGcm.CoreProofs` (`0` incomplete proofs, `0` ISA imports) and completes:
1. `gcmTagCoreFn_wp` (`$gcm_tag_core`).
2. Shared key/IV/workspace combinators (`gcmInitWsK_spec`, `callExpandKeyK_spec`).
3. `aes128GcmSealFn_wp`, `aes128GcmOpenFn_wp`, `aes256GcmSealFn_wp`, `aes256GcmOpenFn_wp`.
4. Complete topological `aesGcmMod_ok : ModuleOk aesGcmEnv aesGcmMod`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Crypto.AesGcm

open Std.ExtHashMap LeanQbe.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.AesBitsliced
open scoped LeanQbe.T.FC

private theorem uint8_ofNat_div256_fn (m k : Nat) :
    UInt8.ofNat (((m : Int) / ((2 ^ (8 * k) : Nat) : Int) % 256).toNat) =
      UInt8.ofBitVec (BitVec.ofNat 8 (m >>> (8 * k))) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [← Int.natCast_ediv, show (256 : Int) = ((256 : Nat) : Int) from rfl,
    ← Int.natCast_emod, Int.toNat_natCast]
  change (UInt8.ofNat (m / 2 ^ (8 * k) % 256)).toNat = (BitVec.ofNat 8 (m >>> (8 * k))).toNat
  rw [UInt8.toNat_ofNat', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_mod]

private theorem int_toBytes8_bswap64 (n : Nat) (hn : n < 2 ^ 64) :
    Int.toBytes 8 (bswap64 (BitVec.ofNat 64 n)).toNat = u64ToBEBytes n := by
  let w := bswap64 (BitVec.ofNat 64 n)
  have h8 : Int.toBytes 8 w.toNat = List.ofFn (fun s : Fin 8 =>
      UInt8.ofBitVec (byteOfU64LE w s)) := by
    have e : ∀ i : Nat, UInt8.ofNat (((w.toNat : Int) / ((2 ^ (8 * i) : Nat) : Int) % 256).toNat) =
        UInt8.ofBitVec (byteOfU64LE w i) := fun i => by rw [uint8_ofNat_div256_fn]; rfl
    dsimp only [Int.toBytes, Int.take, Nat.toUInt8]
    have h28 : (2 : Int) ^ 8 = 256 := rfl
    have d2 : (w.toNat : Int) / 256 / 256 = (w.toNat : Int) / ((2 ^ (8 * 2) : Nat) : Int) := by
      omega
    have d3 : (w.toNat : Int) / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 3) : Nat) : Int) := by omega
    have d4 : (w.toNat : Int) / 256 / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 4) : Nat) : Int) := by omega
    have d5 : (w.toNat : Int) / 256 / 256 / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 5) : Nat) : Int) := by omega
    have d6 : (w.toNat : Int) / 256 / 256 / 256 / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 6) : Nat) : Int) := by omega
    have d7 : (w.toNat : Int) / 256 / 256 / 256 / 256 / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 7) : Nat) : Int) := by omega
    simp only [h28, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.zero_add, List.ofFn_zero,
      List.cons.injEq, and_true]
    exact ⟨by simpa using e 0, by simpa using e 1, d2 ▸ e 2, d3 ▸ e 3,
      d4 ▸ e 4, d5 ▸ e 5, d6 ▸ e 6, d7 ▸ e 7⟩
  have hbyte : ∀ s : Nat, s < 8 →
      UInt8.ofBitVec (byteOfU64LE w s) = UInt8.ofNat ((n >>> (8 * (7 - s))) % 256) := by
    intro s hs; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [UInt8.toBitVec_ofBitVec, byteOfU64LE_getLsbD _ s j hj,
      show w = bswap64 (BitVec.ofNat 64 n) from rfl, bswap64,
      packU64LE_getLsbD _ _ _ _ _ _ _ _ (8 * s + j) (by omega),
      show (8 * s + j) / 8 = s by omega, show (8 * s + j) % 8 = j by omega]
    have hm : ∀ k < 8, (byteOfU64LE (BitVec.ofNat 64 n) k).getLsbD j =
        (UInt8.ofNat ((n >>> (8 * k)) % 256)).toBitVec.getLsbD j := fun k _ => by
      rw [byteOfU64LE_getLsbD _ k j hj]
      change (BitVec.ofNat 64 n).getLsbD (8 * k + j) =
        (BitVec.ofNat 8 ((n >>> (8 * k)) % 256)).getLsbD j
      rw [BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and, Nat.add_comm]
    rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals (simp only; exact hm _ (by omega))
  simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.ofFn_zero] at h8
  rw [h8, hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]; rfl

private theorem eq_At_collapse3 {p : BitVec 64} {b1 b2 b3 : List UInt8}
    {n1 n2 n3 : Nat} (h1 : b1.length = n1) (h2 : b2.length = n2) (h3 : b3.length = n3)
    (hfit : n1 + n2 + n3 ≤ 2 ^ 64) :
    (Eq (b1.At p) ⋆ Eq (b2.At (p + BitVec.ofNat 64 n1)) ⋆
      Eq (b3.At (p + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2))) =
    Eq ((b1 ++ b2 ++ b3).At p) := by
  rw [eq_append_At p (b1 ++ b2) b3 (by simp [h1, h2, h3]; omega),
    eq_append_At p b1 b2 (by omega), h1, List.length_append, h1, h2,
    ← bv64_add_ofNat_nat, BitVec.add_assoc, sep_assoc]

/-- 16. `Func.wp` proof for `$gcm_tag_core`. -/
theorem gcmTagCoreFn_wp (Γ : Env)
    (hStep : ∀ args m Q X, gcmGhashStepSpec args m Q X →
      Γ "gcm_ghash_step" [i64, i64, i64, i64] [] args m Q X)
    (hFeed : ∀ args m Q X, gcmGhashFeedSpec args m Q X →
      Γ "gcm_ghash_feed" [i64, i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, gcmTagCoreSpec args m Q X → Func.wp Γ gcmTagCoreFn.body args m Q X := by
  rintro ⟨tag_out16, ws80, aad, aad_len, ct, ct_len, ⟨⟩⟩ m Q X
    ⟨oldTag, h, s0Bs, scr48, aadBs, ctBs, R,
     holdTagL, hs0L, hscrL, haadMax, hctMax, rfl, rfl, hm, hQ⟩
  let s0_16 := ws80 + 16; let acc16 := ws80 + 32; let tmp32 := ws80 + 48
  have haadLt : aadBs.length < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
  have hctLt : ctBs.length < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  have h8aadLt : 8 * aadBs.length < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
  have h8ctLt : 8 * ctBs.length < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  have hscrSplit := eq_At_split2 acc16 (bs := scr48) (k := 16) (by omega) (by omega)
  rw [show acc16 + BitVec.ofNat 64 16 = tmp32 by dsimp [acc16, tmp32]; rw [BitVec.add_assoc]; rfl]
    at hscrSplit
  obtain ⟨accW, haccWL, hmAcc'⟩ := region_to_word8Array_sep acc16 2 (by decide)
    (eq_At_to_region_sep (List.length_take_of_le (by omega))
      (show (Eq ((scr48.take 16).At acc16) ⋆ (Eq ((scr48.drop 16).At tmp32) ⋆
          Eq (oldTag.At tag_out16) ⋆ Eq (h.toBytes.At ws80) ⋆ Eq (s0Bs.At s0_16) ⋆
          Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R)) m by
        rw [hscrSplit] at hm; framecalc using hm))
  dsimp only [Func.wp, gcmTagCoreFn, gcmTagCoreBody]; t_wp_unfold
  obtain ⟨ok0, ok1, hm1⟩ := gcm_store_zero_ghash16 acc16 haccWL hmAcc'
  refine ⟨ok0, ok1, ?_⟩
  let y1 := ghashPadded h GhashBlock.zero aadBs; let y2 := ghashPadded h y1 ctBs
  let F := Eq (oldTag.At tag_out16) ⋆ Eq (s0Bs.At s0_16) ⋆ R
  have hmFeed1 : (Eq (GhashBlock.zero.toBytes.At acc16) ⋆ Eq (h.toBytes.At ws80) ⋆
      Eq (aadBs.At aad) ⋆ Eq ((scr48.drop 16).At tmp32) ⋆
      (F ⋆ Eq (ctBs.At ct)))
      (storeMem (storeMem m i64 acc16 0#64) i64 (acc16 + 8) 0#64) := by
    dsimp only [F]; framecalc using hm1
  refine wp_call5_void (fun m2 => ∃ l : List UInt8, l.length = 32 ∧
      (Eq (y1.toBytes.At acc16) ⋆ Eq (h.toBytes.At ws80) ⋆ Eq (aadBs.At aad) ⋆
       Eq (l.At tmp32) ⋆ (F ⋆ Eq (ctBs.At ct))) m2)
    (hFeed _ _ _ _ ⟨GhashBlock.zero, h, aadBs, scr48.drop 16, F ⋆ Eq (ctBs.At ct), haadLt,
      by rw [List.length_drop, hscrL], rfl, hmFeed1,
      fun tmp1 m2 htmp1L hm2 => ⟨tmp1, htmp1L, hm2⟩⟩)
    fun m2 ⟨tmp1, htmp1L, hm2⟩ => ?_
  have hmFeed2 : (Eq (y1.toBytes.At acc16) ⋆ Eq (h.toBytes.At ws80) ⋆
      Eq (ctBs.At ct) ⋆ Eq (tmp1.At tmp32) ⋆ (F ⋆ Eq (aadBs.At aad))) m2 := by
    framecalc using hm2
  refine wp_call5_void (fun m3 => ∃ l : List UInt8, l.length = 32 ∧
      (Eq (y2.toBytes.At acc16) ⋆ Eq (h.toBytes.At ws80) ⋆ Eq (ctBs.At ct) ⋆
       Eq (l.At tmp32) ⋆ (F ⋆ Eq (aadBs.At aad))) m3)
    (hFeed _ _ _ _ ⟨y1, h, ctBs, tmp1, F ⋆ Eq (aadBs.At aad), hctLt, htmp1L, rfl, hmFeed2,
      fun tmp2 m3 htmp2L hm3 => ⟨tmp2, htmp2L, hm3⟩⟩)
    fun m3 ⟨tmp2, htmp2L, hm3⟩ => ?_
  t_wp_unfold
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haadLt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hctLt, bswapBits64_eq_bswap64, bswapBits64_eq_bswap64]
  have htmp2Split := eq_At_split2 tmp32 (bs := tmp2) (k := 16) (by omega) (by omega)
  obtain ⟨tmpW, htmpWL, hmTmpW'⟩ := region_to_word8Array_sep tmp32 2 (by decide)
    (eq_At_to_region_sep (List.length_take_of_le (by omega))
      (show (Eq ((tmp2.take 16).At tmp32) ⋆ (Eq ((tmp2.drop 16).At (tmp32 + 16)) ⋆
          Eq (y2.toBytes.At acc16) ⋆ Eq (h.toBytes.At ws80) ⋆ F ⋆ Eq (aadBs.At aad) ⋆
          Eq (ctBs.At ct))) m3 by rw [htmp2Split] at hm3; framecalc using hm3))
  rcases tmpW with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩ <;> simp at htmpWL
  obtain ⟨okT0, hm4⟩ := store_word8Array (i := 0) (bswap64 (BitVec.ofNat 64 (8 * aadBs.length)))
    (by simp) hmTmpW'
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okT0 hm4
  obtain ⟨okT1, hm5⟩ := store_word8Array (i := 1) (bswap64 (BitVec.ofNat 64 (8 * ctBs.length)))
    (by simp) hm4
  simp only [List.set_cons_succ, List.set_cons_zero] at okT1 hm5
  refine ⟨okT0, okT1, ?_⟩
  let lenBlk := GhashBlock.ofBytes (gcmLenBlock aadBs.length ctBs.length)
  have hlenBlkEq : word8Array tmp32 [bswap64 (BitVec.ofNat 64 (8 * aadBs.length)),
      bswap64 (BitVec.ofNat 64 (8 * ctBs.length))] = Eq (lenBlk.toBytes.At tmp32) := by
    rw [word8Array_eq tmp32 _ (by simp)]
    have hb : bytesN 8 [bswap64 (BitVec.ofNat 64 (8 * aadBs.length)),
        bswap64 (BitVec.ofNat 64 (8 * ctBs.length))] = gcmLenBlock aadBs.length ctBs.length := by
      simp only [bytesN, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        int_toBytes8_bswap64 _ h8aadLt, int_toBytes8_bswap64 _ h8ctLt]; rfl
    rw [hb, GhashBlock.toBytes_ofBytes _ (gcmLenBlock_length _ _)]
  let m5 := storeMem (storeMem m3 i64 tmp32 (bswap64 (BitVec.ofNat 64 (8 * aadBs.length))))
    i64 (tmp32 + BitVec.ofNat 64 (8 * 1)) (bswap64 (BitVec.ofNat 64 (8 * ctBs.length)))
  have hmStep : (Eq (y2.toBytes.At acc16) ⋆ Eq (h.toBytes.At ws80) ⋆
      Eq (lenBlk.toBytes.At tmp32) ⋆ Eq ((tmp2.drop 16).At (tmp32 + 16)) ⋆
      (F ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct))) m5 := by
    dsimp only [m5]; rw [← hlenBlkEq]; framecalc using hm5
  let y3 := gf128Mul (y2.xor lenBlk) h
  refine wp_call4_void (fun m6 => (Eq (y3.toBytes.At acc16) ⋆ Eq (h.toBytes.At ws80) ⋆
      Eq (lenBlk.toBytes.At tmp32) ⋆ Eq ((y2.xor lenBlk).toBytes.At (tmp32 + 16)) ⋆
      (F ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct))) m6)
    (hStep _ m5 _ _ ⟨y2, h, lenBlk, tmp2.drop 16, F ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct),
      by rw [List.length_drop, htmp2L], hmStep, fun m6 hm6 => hm6⟩) fun m6 hm6 => ?_
  t_wp_unfold; let s0G := GhashBlock.ofBytes s0Bs; let tagB := AesBlock.ofBytes oldTag
  have hmY : (word8Array acc16 [y3.toWords64LE.1, y3.toWords64LE.2] ⋆
      (word8Array s0_16 [s0G.toWords64LE.1, s0G.toWords64LE.2] ⋆
       word8Array tag_out16 [tagB.toWords64LE.1, tagB.toWords64LE.2] ⋆
       Eq (h.toBytes.At ws80) ⋆ Eq (lenBlk.toBytes.At tmp32) ⋆
       Eq ((y2.xor lenBlk).toBytes.At (tmp32 + 16)) ⋆
       Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R)) m6 := by
    rw [ghashBlock_word8Array_eq_At, ghashBlock_word8Array_eq_At,
      GhashBlock.toBytes_ofBytes s0Bs hs0L,
      ← eq_At_to_word8Array_aes16 tag_out16 oldTag holdTagL]
    dsimp only [F] at hm6; framecalc using hm6
  have hmS0 : (word8Array s0_16 [s0G.toWords64LE.1, s0G.toWords64LE.2] ⋆
      (word8Array acc16 [y3.toWords64LE.1, y3.toWords64LE.2] ⋆
       word8Array tag_out16 [tagB.toWords64LE.1, tagB.toWords64LE.2] ⋆
       Eq (h.toBytes.At ws80) ⋆ Eq (lenBlk.toBytes.At tmp32) ⋆
       Eq ((y2.xor lenBlk).toBytes.At (tmp32 + 16)) ⋆
       Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R)) m6 := by framecalc using hmY
  have hmTag : (word8Array tag_out16 [tagB.toWords64LE.1, tagB.toWords64LE.2] ⋆
      (word8Array acc16 [y3.toWords64LE.1, y3.toWords64LE.2] ⋆
       word8Array s0_16 [s0G.toWords64LE.1, s0G.toWords64LE.2] ⋆
       Eq (h.toBytes.At ws80) ⋆ Eq (lenBlk.toBytes.At tmp32) ⋆
       Eq ((y2.xor lenBlk).toBytes.At (tmp32 + 16)) ⋆
       Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R)) m6 := by framecalc using hmY
  have ly0 := load_word8Array (i := 0) (by simp) hmY
  have ly1 := load_word8Array (i := 1) (by simp) hmY
  have ls0 := load_word8Array (i := 0) (by simp) hmS0
  have ls1 := load_word8Array (i := 1) (by simp) hmS0
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at ly0 ly1 ls0 ls1
  obtain ⟨okOut0, hm7⟩ :=
    store_word8Array (i := 0) (y3.toWords64LE.1 ^^^ s0G.toWords64LE.1) (by simp) hmTag
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okOut0 hm7
  obtain ⟨okOut1, hm8⟩ :=
    store_word8Array (i := 1) (y3.toWords64LE.2 ^^^ s0G.toWords64LE.2) (by simp) hm7
  simp only [List.set_cons_succ, List.set_cons_zero] at okOut1 hm8
  rw [show BitVec.ofNat 64 (8 * 1) = (8 : BitVec 64) from rfl] at okOut1 hm8
  refine ⟨y3.toWords64LE.1, ly0, y3.toWords64LE.2, ly1,
    s0G.toWords64LE.1, ls0, s0G.toWords64LE.2, ls1, okOut0, okOut1, ?_⟩
  have htagEq : word8Array tag_out16
      [y3.toWords64LE.1 ^^^ s0G.toWords64LE.1, y3.toWords64LE.2 ^^^ s0G.toWords64LE.2] =
      Eq ((xorBytes y3.toBytes s0Bs).At tag_out16) := by
    rw [word8Array_eq tag_out16 _ (by simp), bytesN8_xor_pair,
      ← GhashBlock.toBytes_eq_bytesN8 y3, ← GhashBlock.toBytes_eq_bytesN8 s0G,
      GhashBlock.toBytes_ofBytes s0Bs hs0L]
  let scr48' := y3.toBytes ++ lenBlk.toBytes ++ (y2.xor lenBlk).toBytes
  have hscr48'L : scr48'.length = 48 := by simp [scr48', GhashBlock.toBytes_length]
  have hscr48'Re : Eq (scr48'.At acc16) =
      (Eq (y3.toBytes.At acc16) ⋆ Eq (lenBlk.toBytes.At tmp32) ⋆
       Eq ((y2.xor lenBlk).toBytes.At (tmp32 + 16))) := by
    have hcoll := (eq_At_collapse3 (p := acc16) (GhashBlock.toBytes_length y3)
      (GhashBlock.toBytes_length lenBlk) (GhashBlock.toBytes_length (y2.xor lenBlk))
      (by decide)).symm
    rw [show acc16 + BitVec.ofNat 64 16 = tmp32 by dsimp [acc16, tmp32]; rw [BitVec.add_assoc]; rfl,
      show tmp32 + BitVec.ofNat 64 16 = tmp32 + 16 from rfl] at hcoll
    exact hcoll
  rw [htagEq, ghashBlock_word8Array_eq_At, ghashBlock_word8Array_eq_At,
    GhashBlock.toBytes_ofBytes s0Bs hs0L] at hm8
  exact hQ scr48' _ hscr48'L (by rw [hscr48'Re]; framecalc using hm8)

private theorem array_i32_eq_At (a : BitVec 64) (w : BitVec 32) :
    array (t := i32) a [w] = Eq ((bytesOf (t := i32) [w]).At a) := by
  have hfit : i32.bytes * ([w] : List (BitVec 32)).length ≤ 2 ^ 64 := by
    rw [show i32.bytes = 4 from rfl, List.length_singleton]; decide
  funext m; exact propext ⟨fun hm => (array_eq_bytesOf (t := i32) a [w] hfit hm).symm,
    fun heq => heq ▸ array_bytes (t := i32) a [w] hfit⟩

private theorem iv12_be32_words_eq (p : BitVec 64) {iv12 : List UInt8} (hivL : iv12.length = 12)
    {iv0_7 : BitVec 64} {iv8_11 : BitVec 32} (h0 : Int.toBytes 8 iv0_7.toNat = iv12.take 8)
    (h8 : Int.toBytes 4 iv8_11.toInt = iv12.drop 8) (be32 : BitVec 32) (c : BitVec 32)
    (hbe : bytesOf (t := i32) [be32] = u32ToBEBytes c.toNat) :
    (word8Array p [iv0_7] ⋆ array (t := i32) (p + 8) [iv8_11] ⋆ array (t := i32) (p + 12) [be32]) =
      Eq ((iv12 ++ u32ToBEBytes c.toNat).At p) := by
  rw [word8Array_eq p [iv0_7] (by simp), bytesN, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, h0, array_i32_eq_At (p + 8) iv8_11, bytesOf_i32_singleton, h8,
    array_i32_eq_At (p + 12) be32, hbe, eq_At_12_u32be_merge p hivL c]

private theorem gcmInitWsK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    {iv12_ptr rk_buf j0_ws tag_ws : BitVec 64} {rk0 rkFin : AesBlock} {mid : List AesBlock}
    {iv12 j0Bs tagWsBs : List UInt8} {R : Mem 64 → Prop}
    (hge1 : 1 ≤ mid.length) (hle32 : mid.length ≤ 32)
    (hivL : iv12.length = 12) (hj0L : j0Bs.length = 144) (htagL : tagWsBs.length = 80)
    (hm : (Eq (iv12.At iv12_ptr) ⋆ word8Array rk_buf (encodeRks (rk0 :: (mid ++ [rkFin]))) ⋆
      Eq (j0Bs.At j0_ws) ⋆ Eq (tagWsBs.At tag_ws) ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ (ws128 scr48 : List UInt8) m',
      ws128.length = 128 → scr48.length = 48 →
      let rks := rk0 :: (mid ++ [rkFin])
      let h := GhashBlock.ofBytes (aesEncryptWithRks rks AesBlock.zero).toBytes
      let s0Bs := (aesEncryptWithRks rks (inc32Block iv12 1#32)).toBytes
      (Eq (iv12.At iv12_ptr) ⋆ word8Array rk_buf (encodeRks rks) ⋆
        Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128.At (j0_ws + 16)) ⋆
        Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
        Eq (scr48.At (tag_ws + 32)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (gcmInitWsK iv12_ptr rk_buf j0_ws tag_ws (BitVec.ofNat 64 mid.length) k) m := by
  let rks := rk0 :: (mid ++ [rkFin]); let in64 := j0_ws + 16; let out64 := j0_ws + 80
  let R0 := Eq (iv12.At iv12_ptr) ⋆ word8Array rk_buf (encodeRks rks) ⋆ R
  obtain ⟨iv0_7, iv8_11, hiv0_7Bytes, hiv8_11Bytes, li0, li8⟩ := gcm_iv_load_elim hivL
    (by framecalc using hm : (Eq (iv12.At iv12_ptr) ⋆
      (word8Array rk_buf (encodeRks rks) ⋆ Eq (j0Bs.At j0_ws) ⋆ Eq (tagWsBs.At tag_ws) ⋆ R)) m)
  dsimp only [gcmInitWsK]; t_wp_unfold; refine ⟨iv0_7, li0, iv8_11, li8, ?_⟩
  have htagSplit := eq_At_split2 tag_ws (bs := tagWsBs) (k := 32) (by omega) (by omega)
  have hreg1 := eq_At_to_region_sep (List.length_take_of_le (by omega : 32 ≤ tagWsBs.length))
    (show (Eq ((tagWsBs.take 32).At tag_ws) ⋆ (Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆
        Eq (j0Bs.At j0_ws) ⋆ R0)) m by rw [htagSplit] at hm; dsimp only [R0]; framecalc using hm)
  have hreg2 := eq_At_to_region_sep hj0L (show (Eq (j0Bs.At j0_ws) ⋆ (region tag_ws 32 ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ R0)) m by framecalc using hreg1)
  have hj0Regs : region j0_ws 144 = (region j0_ws 16 ⋆ region in64 16 ⋆ region (in64 + 16) 16 ⋆
       region (in64 + 32) 32 ⋆ region out64 64) := by
    have s1 := region_split (a := j0_ws) (n1 := 16) (n2 := 128) (by decide)
    have s2 := region_split (a := in64) (n1 := 16) (n2 := 112) (by decide)
    have s3 := region_split (a := in64 + 16) (n1 := 16) (n2 := 96) (by decide)
    have s4 := region_split (a := in64 + 32) (n1 := 32) (n2 := 64) (by decide)
    rw [show (16 + 128 : Nat) = 144 from rfl, show BitVec.ofNat 64 16 = 16 from rfl] at s1
    rw [show (16 + 112 : Nat) = 128 from rfl, show BitVec.ofNat 64 16 = 16 from rfl] at s2
    rw [show (16 + 96 : Nat) = 112 from rfl, BitVec.add_assoc in64 16 16#64,
      show (16 : BitVec 64) + BitVec.ofNat 64 16 = 32 from rfl] at s3
    rw [show (32 + 64 : Nat) = 96 from rfl, BitVec.add_assoc in64 32 32#64,
      show (32 : BitVec 64) + BitVec.ofNat 64 32 = 64 from rfl,
      show in64 + 64 = out64 by dsimp [in64, out64]; rw [BitVec.add_assoc]; rfl] at s4
    rw [s1, show j0_ws + 16 = in64 from rfl, s2, s3, s4, ← sep_assoc, ← sep_assoc, ← sep_assoc]
  rw [hj0Regs] at hreg2
  let R_tag := Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ R0
  obtain ⟨j0w0, j0w8, j0w12, hmJ0⟩ := region16_to_split j0_ws
    (by dsimp only [R_tag, R0] at *; framecalc using hreg2 : (region j0_ws 16 ⋆ (region in64 16 ⋆
      region (in64 + 16) 16 ⋆ region (in64 + 32) 32 ⋆ region out64 64 ⋆ region tag_ws 32 ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆
      word8Array rk_buf (encodeRks rks) ⋆ R)) m)
  let J0A := word8Array j0_ws [j0w0] ⋆ array (t := i32) (j0_ws + 8) [j0w8] ⋆
    array (t := i32) (j0_ws + 12) [j0w12]
  obtain ⟨in0W, hin0L, hmIn0⟩ := region_to_word8Array_sep in64 2 (by decide)
    (by dsimp only [J0A, R_tag, R0] at *; framecalc using hmJ0 : (region in64 (8 * 2) ⋆
      ((word8Array j0_ws [j0w0] ⋆ array (t := i32) (j0_ws + 8) [j0w8] ⋆
        array (t := i32) (j0_ws + 12) [j0w12]) ⋆ region (in64 + 16) 16 ⋆
      region (in64 + 32) 32 ⋆ region out64 64 ⋆ region tag_ws 32 ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆
      word8Array rk_buf (encodeRks rks) ⋆ R)) m)
  obtain ⟨in16w0, in16w8, in16w12, hmIn16⟩ := region16_to_split (in64 + 16)
    (by dsimp only [J0A, R_tag, R0] at *; framecalc using hmIn0 : (region (in64 + 16) 16 ⋆
      ((word8Array j0_ws [j0w0] ⋆ array (t := i32) (j0_ws + 8) [j0w8] ⋆
        array (t := i32) (j0_ws + 12) [j0w12]) ⋆ word8Array in64 in0W ⋆
      region (in64 + 32) 32 ⋆ region out64 64 ⋆ region tag_ws 32 ⋆ R_tag)) m)
  let In16A := word8Array (in64 + 16) [in16w0] ⋆
    array (t := i32) (in64 + 16 + 8) [in16w8] ⋆ array (t := i32) (in64 + 16 + 12) [in16w12]
  obtain ⟨in32W, hin32L, hmIn32⟩ := region_to_word8Array_sep (in64 + 32) 4 (by decide)
    (by dsimp only [J0A, In16A] at *; framecalc using hmIn16 : (region (in64 + 32) (8 * 4) ⋆
      (J0A ⋆ word8Array in64 in0W ⋆
      (word8Array (in64 + 16) [in16w0] ⋆ array (t := i32) (in64 + 16 + 8) [in16w8] ⋆
        array (t := i32) (in64 + 16 + 12) [in16w12]) ⋆
      region out64 64 ⋆ region tag_ws 32 ⋆ R_tag)) m)
  obtain ⟨out64W, hout64L, hmOut64⟩ := region_to_word8Array_sep out64 8 (by decide)
    (by dsimp only [In16A] at *; framecalc using hmIn32 : (region out64 (8 * 8) ⋆
      (J0A ⋆ word8Array in64 in0W ⋆ In16A ⋆ word8Array (in64 + 32) in32W ⋆
       region tag_ws 32 ⋆ R_tag)) m)
  obtain ⟨tagW, htagWL, hmTag⟩ := region_to_word8Array_sep tag_ws 4 (by decide)
    (by framecalc using hmOut64 : (region tag_ws (8 * 4) ⋆ (J0A ⋆ word8Array in64 in0W ⋆
      In16A ⋆ word8Array (in64 + 32) in32W ⋆ word8Array out64 out64W ⋆ R_tag)) m)
  rcases tagW with _ | ⟨tw0, _ | ⟨tw1, _ | ⟨tw2, _ | ⟨tw3, _ | _⟩⟩⟩⟩ <;> simp at htagWL
  let T_fix := J0A ⋆ word8Array out64 out64W ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆ R_tag
  obtain ⟨ok0, ok1, hmS1⟩ := gcm_store_zero_aes16 in64 hin0L
    (by dsimp only [T_fix] at *; framecalc using hmTag : (word8Array in64 in0W ⋆
      (In16A ⋆ word8Array (in64 + 32) in32W ⋆
      (J0A ⋆ word8Array out64 out64W ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆ R_tag))) m)
  let mS1 := storeMem (storeMem m i64 in64 0#64) i64 (in64 + 8) 0#64
  have hmS1' : (word8Array (in64 + 16) [in16w0] ⋆
      (array (t := i32) (in64 + 16 + 8) [in16w8] ⋆ array (t := i32) (in64 + 16 + 12) [in16w12] ⋆
       Eq (AesBlock.zero.toBytes.At in64) ⋆ word8Array (in64 + 32) in32W ⋆ T_fix)) mS1 := by
    dsimp only [mS1, In16A, T_fix] at *; framecalc using hmS1
  obtain ⟨ok2, hmS2⟩ := store_word8Array (i := 0) iv0_7 (by simp) hmS1'
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok2 hmS2
  let mS2 := storeMem mS1 i64 (in64 + 16) iv0_7
  have hmS2' : (array (t := i32) (in64 + 24) [in16w8] ⋆
      (word8Array (in64 + 16) [iv0_7] ⋆ array (t := i32) (in64 + 16 + 12) [in16w12] ⋆
       Eq (AesBlock.zero.toBytes.At in64) ⋆ word8Array (in64 + 32) in32W ⋆ T_fix)) mS2 := by
    rw [BitVec.add_assoc in64 16 8, show (16 : BitVec 64) + 8 = 24 from rfl] at hmS2
    dsimp only [mS2]; framecalc using hmS2
  obtain ⟨ok3, hmS3⟩ := store_array (t := i32) (i := 0) iv8_11 (by decide) (by simp) hmS2'
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok3 hmS3
  let mS3 := storeMem mS2 i32 (in64 + 24) iv8_11
  have hmS3' : (array (t := i32) (in64 + 28) [in16w12] ⋆
      (word8Array (in64 + 16) [iv0_7] ⋆ array (t := i32) (in64 + 24) [iv8_11] ⋆
       Eq (AesBlock.zero.toBytes.At in64) ⋆ word8Array (in64 + 32) in32W ⋆ T_fix)) mS3 := by
    rw [BitVec.add_assoc in64 16 12, show (16 : BitVec 64) + 12 = 28 from rfl] at hmS3
    dsimp only [mS3]; framecalc using hmS3
  obtain ⟨ok4, hmS4⟩ := store_array (t := i32) (i := 0) 0x01000000#32 (by decide) (by simp) hmS3'
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok4 hmS4
  let mS4 := storeMem mS3 i32 (in64 + 28) 0x01000000#32
  have hmS4' : (word8Array (in64 + 32) in32W ⋆
      (Eq (AesBlock.zero.toBytes.At in64) ⋆ word8Array (in64 + 16) [iv0_7] ⋆
       array (t := i32) (in64 + 24) [iv8_11] ⋆ array (t := i32) (in64 + 28) [0x01000000#32] ⋆
       T_fix)) mS4 := by dsimp only [mS4]; framecalc using hmS4
  obtain ⟨ok5, ok6, ok7, ok8, hmS8⟩ := gcm_store_zero_aes32 (in64 + 32) hin32L hmS4'
  refine ⟨ok0, by simpa [in64, BitVec.add_assoc] using ok1, ok2,
    by simpa [mS2, mS1, in64, BitVec.add_assoc] using ok3,
    by simpa [mS3, mS2, mS1, in64, BitVec.add_assoc] using ok4, ok5,
    by simpa [mS4, mS3, mS2, mS1, in64, BitVec.add_assoc] using ok6,
    by simpa [mS4, mS3, mS2, mS1, in64, BitVec.add_assoc] using ok7,
    by simpa [mS4, mS3, mS2, mS1, in64, BitVec.add_assoc] using ok8, ?_⟩
  have hb1 := iv12_be32_words_eq (in64 + 16) hivL hiv0_7Bytes hiv8_11Bytes 0x01000000#32 1#32
    (by rw [bytesOf_i32_singleton]; decide)
  rw [← inc32Block_toBytes hivL 1#32] at hb1
  have hinEq : (Eq (AesBlock.zero.toBytes.At in64) ⋆
      Eq ((inc32Block iv12 1#32).toBytes.At (in64 + 16)) ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆ Eq (AesBlock.zero.toBytes.At (in64 + 48))) =
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) := by
    rw [blocks4_word8Array_to_bytes, eq_append_At (in64 + 32) AesBlock.zero.toBytes _
      (by simp [AesBlock.toBytes_length]), AesBlock.toBytes_length, BitVec.add_assoc in64 32 16#64,
      show (32 : BitVec 64) + BitVec.ofNat 64 16 = 48 by decide, sep_assoc]
  let mS8 := storeMem (storeMem (storeMem (storeMem mS4 i64 (in64 + 32) 0#64) i64
    (in64 + 32 + 8) 0#64) i64 (in64 + 32 + 16) 0#64) i64 (in64 + 32 + 24) 0#64
  have hmCall : (word8Array out64 out64W ⋆ word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      (J0A ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆
       Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mS8 := by
    have hmS8' : ((Eq (AesBlock.zero.toBytes.At in64) ⋆
          (word8Array (in64 + 16) [iv0_7] ⋆ array (t := i32) (in64 + 16 + 8) [iv8_11] ⋆
           array (t := i32) (in64 + 16 + 12) [0x01000000#32]) ⋆
          Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
          Eq (AesBlock.zero.toBytes.At (in64 + 48))) ⋆
        (word8Array out64 out64W ⋆ word8Array rk_buf (encodeRks rks) ⋆
         J0A ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆
         Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mS8 := by
      rw [show (in64 + 32) + 16 = in64 + 48 by rw [BitVec.add_assoc]; rfl] at hmS8
      rw [BitVec.add_assoc in64 16 8, BitVec.add_assoc in64 16 12,
        show (16 : BitVec 64) + 8 = 24 from rfl, show (16 : BitVec 64) + 12 = 28 from rfl]
      dsimp only [mS8, T_fix, R_tag, R0] at *; framecalc using hmS8
    rw [hb1, hinEq] at hmS8'; framecalc using hmS8'
  dsimp only [mS8, mS4, mS3, mS2, mS1, in64, out64, rks] at hmCall
  rw [show (j0_ws + 16 + 32) + 8 = j0_ws + 16 + 40 by rw [BitVec.add_assoc]; rfl,
    show (j0_ws + 16 + 32) + 16 = j0_ws + 16 + 48 by rw [BitVec.add_assoc]; rfl,
    show (j0_ws + 16 + 32) + 24 = j0_ws + 16 + 56 by rw [BitVec.add_assoc]; rfl] at hmCall
  refine wp_call4_void (fun m1 => (word8Array out64 (blocks4Words
        (aesEncryptWithRks rks AesBlock.zero) (aesEncryptWithRks rks (inc32Block iv12 1#32))
        (aesEncryptWithRks rks AesBlock.zero) (aesEncryptWithRks rks AesBlock.zero)) ⋆
      word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      (J0A ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆
       Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) m1)
    (hEnc _ _ _ _ ⟨rk0, rkFin, mid, AesBlock.zero, inc32Block iv12 1#32,
      AesBlock.zero, AesBlock.zero, out64W, _, hge1, hle32, rfl, hout64L, hmCall,
      fun m1 hm1 => hm1⟩) fun m1 hm1 => ?_
  t_wp_unfold
  let c0 := aesEncryptWithRks rks AesBlock.zero
  let c1 := aesEncryptWithRks rks (inc32Block iv12 1#32)
  simp only [sep_assoc] at hm1
  have hl0 := load_word8Array (i := 0) (by simp [blocks4Words_length]) hm1
  have hl1 := load_word8Array (i := 1) (by simp [blocks4Words_length]) hm1
  have hl2 := load_word8Array (i := 2) (by simp [blocks4Words_length]) hm1
  have hl3 := load_word8Array (i := 3) (by simp [blocks4Words_length]) hm1
  simp only [blocks4Words, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at hl0 hl1 hl2 hl3
  have hmTag1 : (word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆
      (word8Array out64 (blocks4Words c0 c1 c0 c0) ⋆ word8Array rk_buf (encodeRks rks) ⋆
       word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
         AesBlock.zero AesBlock.zero) ⋆
       J0A ⋆ Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) m1 := by
    framecalc using hm1
  obtain ⟨okT0, hmT0⟩ := store_word8Array (i := 0) c0.toWords64LE.1 (by simp) hmTag1
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okT0 hmT0
  obtain ⟨okT1, hmT1⟩ := store_word8Array (i := 1) c0.toWords64LE.2 (by simp) hmT0
  obtain ⟨okT2, hmT2⟩ := store_word8Array (i := 2) c1.toWords64LE.1 (by simp) hmT1
  obtain ⟨okT3, hmT3⟩ := store_word8Array (i := 3) c1.toWords64LE.2 (by simp) hmT2
  simp only [List.set_cons_succ, List.set_cons_zero] at okT1 okT2 okT3 hmT3
  let mT3 := storeMem (storeMem (storeMem (storeMem m1 i64 tag_ws c0.toWords64LE.1) i64
    (tag_ws + BitVec.ofNat 64 (8 * 1)) c0.toWords64LE.2) i64
    (tag_ws + BitVec.ofNat 64 (8 * 2)) c1.toWords64LE.1) i64
    (tag_ws + BitVec.ofNat 64 (8 * 3)) c1.toWords64LE.2
  have hmJ0Pre : (word8Array j0_ws [j0w0] ⋆ (array (t := i32) (j0_ws + 8) [j0w8] ⋆
      array (t := i32) (j0_ws + 12) [j0w12] ⋆
      word8Array out64 (blocks4Words c0 c1 c0 c0) ⋆ word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      word8Array tag_ws [c0.toWords64LE.1, c0.toWords64LE.2, c1.toWords64LE.1, c1.toWords64LE.2] ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mT3 := by
    dsimp only [mT3, J0A] at *; framecalc using hmT3
  obtain ⟨okJ0, hmJ0⟩ := store_word8Array (i := 0) iv0_7 (by simp) hmJ0Pre
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okJ0 hmJ0
  let mJ0 := storeMem mT3 i64 j0_ws iv0_7
  have hmJ8Pre : (array (t := i32) (j0_ws + 8) [j0w8] ⋆ (word8Array j0_ws [iv0_7] ⋆
      array (t := i32) (j0_ws + 12) [j0w12] ⋆
      word8Array out64 (blocks4Words c0 c1 c0 c0) ⋆ word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      word8Array tag_ws [c0.toWords64LE.1, c0.toWords64LE.2, c1.toWords64LE.1, c1.toWords64LE.2] ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mJ0 := by
    dsimp only [mJ0]; framecalc using hmJ0
  obtain ⟨okJ8, hmJ8⟩ := store_array (t := i32) (i := 0) iv8_11 (by decide) (by simp) hmJ8Pre
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okJ8 hmJ8
  let mJ8 := storeMem mJ0 i32 (j0_ws + 8) iv8_11
  have hmJ12Pre : (array (t := i32) (j0_ws + 12) [j0w12] ⋆ (word8Array j0_ws [iv0_7] ⋆
      array (t := i32) (j0_ws + 8) [iv8_11] ⋆
      word8Array out64 (blocks4Words c0 c1 c0 c0) ⋆ word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      word8Array tag_ws [c0.toWords64LE.1, c0.toWords64LE.2, c1.toWords64LE.1, c1.toWords64LE.2] ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mJ8 := by
    dsimp only [mJ8]; framecalc using hmJ8
  obtain ⟨okJ12, hmJ12⟩ := store_array (t := i32) (i := 0) 0x02000000#32 (by decide) (by simp)
    hmJ12Pre
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okJ12 hmJ12
  refine ⟨c0.toWords64LE.1, hl0, c0.toWords64LE.2, by simpa [out64, c0, BitVec.add_assoc] using hl1,
    c1.toWords64LE.1, by simpa [out64, c1, BitVec.add_assoc] using hl2,
    c1.toWords64LE.2, by simpa [out64, c1, BitVec.add_assoc] using hl3,
    okT0, okT1, okT2, okT3, okJ0, okJ8, okJ12, ?_⟩
  let h := GhashBlock.ofBytes c0.toBytes
  have htagRe : word8Array tag_ws [c0.toWords64LE.1, c0.toWords64LE.2,
      c1.toWords64LE.1, c1.toWords64LE.2] =
      (Eq (h.toBytes.At tag_ws) ⋆ Eq (c1.toBytes.At (tag_ws + 16))) := by
    rw [show [c0.toWords64LE.1, c0.toWords64LE.2, c1.toWords64LE.1, c1.toWords64LE.2] =
        [c0.toWords64LE.1, c0.toWords64LE.2] ++ [c1.toWords64LE.1, c1.toWords64LE.2] from rfl,
      word8Array_append tag_ws [c0.toWords64LE.1, c0.toWords64LE.2] _ (by simp),
      aesBlock_word8Array_eq_At, aesBlock_word8Array_eq_At,
      GhashBlock.toBytes_ofBytes _ (AesBlock.toBytes_length _),
      show BitVec.ofNat 64 (8 * [c0.toWords64LE.1, c0.toWords64LE.2].length) = 16 from rfl]
  have hj0Re := iv12_be32_words_eq j0_ws hivL hiv0_7Bytes hiv8_11Bytes 0x02000000#32 2#32
    (by rw [bytesOf_i32_singleton]; decide)
  let out64Bs := c0.toBytes ++ c1.toBytes ++ (c0.toBytes ++ c0.toBytes)
  let in64Bs := AesBlock.zero.toBytes ++ ((inc32Block iv12 1#32).toBytes ++
    (AesBlock.zero.toBytes ++ AesBlock.zero.toBytes))
  have hws128Re : (word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆ word8Array out64 (blocks4Words c0 c1 c0 c0)) =
      Eq ((in64Bs ++ out64Bs).At in64) := by
    have hinL : in64Bs.length = 64 := by simp [in64Bs, AesBlock.toBytes_length]
    have houtL : out64Bs.length = 64 := by simp [out64Bs, AesBlock.toBytes_length]
    rw [eq_append_At in64 in64Bs out64Bs (by rw [hinL, houtL]; decide), hinL,
      show in64 + BitVec.ofNat 64 64 = out64 by dsimp [in64, out64]; rw [BitVec.add_assoc]; rfl,
      word8Array_eq in64 _ (by simp [blocks4Words_length]), bytesN8_blocks4Words,
      word8Array_eq out64 _ (by simp [blocks4Words_length]), bytesN8_blocks4Words]
    simp only [in64Bs, out64Bs, List.append_assoc]
  rw [htagRe] at hmJ12
  exact hk (in64Bs ++ out64Bs) (tagWsBs.drop 32) _
    (by simp [in64Bs, out64Bs, AesBlock.toBytes_length]) (by rw [List.length_drop, htagL])
    (by rw [← hj0Re, ← hws128Re]; dsimp only [mJ8, mJ0, mT3, h, c0, c1] at hmJ12 ⊢
        framecalc using hmJ12)

private theorem callExpandKeyK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (is256 : Bool)
    (hExp128 : is256 = false → ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hExp256 : is256 = true → ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    {rk_buf key_ptr : BitVec 64} {rkBs keyBs : List UInt8} {R : Mem 64 → Prop}
    (hrkL : rkBs.length = if is256 then aes256GcmRkBytes else aes128GcmRkBytes)
    (hkeyL : keyBs.length = if is256 then 32 else 16)
    (hm : (Eq (rkBs.At rk_buf) ⋆ Eq (keyBs.At key_ptr) ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m',
      let rks := if is256 then
          expandKey256 ⟨AesBlock.ofBytes (keyBs.take 16), AesBlock.ofBytes (keyBs.drop 16)⟩
        else expandKey128 (AesBlock.ofBytes keyBs)
      (word8Array rk_buf (encodeRks rks) ⋆ Eq (keyBs.At key_ptr) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callExpandKeyK is256 rk_buf key_ptr k) m := by
  cases is256 <;> dsimp only [callExpandKeyK]
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrkL hkeyL ⊢
    obtain ⟨oldW, holdL, hmW⟩ := region_to_word8Array_sep rk_buf 88 (by decide)
      (eq_At_to_region_sep (p := rk_buf) (n := 8 * 88) hrkL
        (by framecalc using hm : (Eq (rkBs.At rk_buf) ⋆ (Eq (keyBs.At key_ptr) ⋆ R)) m))
    let key := AesBlock.ofBytes keyBs
    have hm' : (word8Array rk_buf oldW ⋆
        word8Array key_ptr [key.toWords64LE.1, key.toWords64LE.2] ⋆ R) m := by
      rw [← eq_At_to_word8Array_aes16 key_ptr keyBs hkeyL]; framecalc using hmW
    refine wp_call2_void _ (hExp128 rfl _ m _ _ ⟨key, oldW, R, holdL, hm', fun _ h => h⟩)
      fun m' hm' => ?_
    rw [← eq_At_to_word8Array_aes16 key_ptr keyBs hkeyL] at hm'; exact hk m' hm'
  · simp only [↓reduceIte] at hrkL hkeyL ⊢
    obtain ⟨oldW, holdL, hmW⟩ := region_to_word8Array_sep rk_buf 120 (by decide)
      (eq_At_to_region_sep (p := rk_buf) (n := 8 * 120) hrkL
        (by framecalc using hm : (Eq (rkBs.At rk_buf) ⋆ (Eq (keyBs.At key_ptr) ⋆ R)) m))
    let key : Aes256Key := ⟨AesBlock.ofBytes (keyBs.take 16), AesBlock.ofBytes (keyBs.drop 16)⟩
    have hm' : (word8Array rk_buf oldW ⋆ word8Array key_ptr [key.lo.toWords64LE.1,
        key.lo.toWords64LE.2, key.hi.toWords64LE.1, key.hi.toWords64LE.2] ⋆ R) m := by
      rw [← eq_At_to_word8Array_key32 key_ptr keyBs hkeyL]; framecalc using hmW
    refine wp_call2_void _ (hExp256 rfl _ m _ _ ⟨key, oldW, R, holdL, hm', fun _ h => h⟩)
      fun m' hm' => ?_
    rw [← eq_At_to_word8Array_key32 key_ptr keyBs hkeyL] at hm'; exact hk m' hm'

private theorem aesGcm_split5 {p : BitVec 64} {ws : List UInt8} {n1 rkBytes : Nat}
    (hlen : ws.length = n1 + 16 + rkBytes + 144 + 80)
    (hfit : n1 + 16 + rkBytes + 144 + 80 ≤ 2 ^ 64) :
    let p2 := p + BitVec.ofNat 64 n1
    let p3 := p2 + 16#64
    let p4 := p3 + BitVec.ofNat 64 rkBytes
    let p5 := p4 + 144#64
    (ws.take n1).length = n1 ∧ ((ws.drop n1).take 16).length = 16 ∧
    ((ws.drop (n1 + 16)).take rkBytes).length = rkBytes ∧
    ((ws.drop (n1 + 16 + rkBytes)).take 144).length = 144 ∧
    (ws.drop (n1 + 16 + rkBytes + 144)).length = 80 ∧
    Eq (ws.At p) = (Eq ((ws.take n1).At p) ⋆ Eq (((ws.drop n1).take 16).At p2) ⋆
      Eq (((ws.drop (n1 + 16)).take rkBytes).At p3) ⋆
      Eq (((ws.drop (n1 + 16 + rkBytes)).take 144).At p4) ⋆
      Eq ((ws.drop (n1 + 16 + rkBytes + 144)).At p5)) := by
  have h1 : (ws.take n1).length = n1 := List.length_take_of_le (by omega)
  have h2 : ((ws.drop n1).take 16).length = 16 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h3 : ((ws.drop (n1 + 16)).take rkBytes).length = rkBytes :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h4 : ((ws.drop (n1 + 16 + rkBytes)).take 144).length = 144 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h5 : (ws.drop (n1 + 16 + rkBytes + 144)).length = 80 := by rw [List.length_drop]; omega
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  conv => lhs; rw [← List.take_append_drop n1 ws,
    ← List.take_append_drop 16 (ws.drop n1), List.drop_drop,
    ← List.take_append_drop rkBytes (ws.drop (n1 + 16)), List.drop_drop,
    ← List.take_append_drop 144 (ws.drop (n1 + 16 + rkBytes)), List.drop_drop]
  rw [eq_append_At p _ _ (by simp [h1, h2, h3, h4, h5]; omega), h1,
    eq_append_At (p + BitVec.ofNat 64 n1) _ _ (by simp [h2, h3, h4, h5]; omega), h2,
    eq_append_At (p + BitVec.ofNat 64 n1 + 16#64) _ _ (by simp [h3, h4, h5]; omega), h3,
    eq_append_At (p + BitVec.ofNat 64 n1 + 16#64 + BitVec.ofNat 64 rkBytes) _ _
      (by simp [h4, h5]), h4]
  funext M; apply propext; constructor <;> (intro h'; framecalc using h')

private theorem aesGcm_maxAad_ult_iff (x : BitVec 64) :
    ((BitVec.ofNat 64 gcmMaxAadBytes).ult x = true) ↔ gcmMaxAadBytes < x.toNat := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold gcmMaxAadBytes; decide)]

private theorem aesGcm_maxPt_ult_iff (x : BitVec 64) :
    ((BitVec.ofNat 64 gcmMaxPtBytes).ult x = true) ↔ gcmMaxPtBytes < x.toNat := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold gcmMaxPtBytes; decide)]

private theorem aesGcm_maxAad_ult_false {n : Nat} (h : n ≤ gcmMaxAadBytes) :
    ((BitVec.ofNat 64 gcmMaxAadBytes).ult (BitVec.ofNat 64 n)) = false := by
  have hlt : n < 2 ^ 64 := by unfold gcmMaxAadBytes at h; omega
  apply Bool.eq_false_iff.mpr; intro ht
  rw [bv64_ofNat_ult_iff (by unfold gcmMaxAadBytes; decide) hlt] at ht; omega

private theorem aesGcm_maxPt_ult_false {n : Nat} (h : n ≤ gcmMaxPtBytes) :
    ((BitVec.ofNat 64 gcmMaxPtBytes).ult (BitVec.ofNat 64 n)) = false := by
  have hlt : n < 2 ^ 64 := by unfold gcmMaxPtBytes at h; omega
  apply Bool.eq_false_iff.mpr; intro ht
  rw [bv64_ofNat_ult_iff (by unfold gcmMaxPtBytes; decide) hlt] at ht; omega

private theorem aesGcm_ws3_collapse (is256 : Bool) (rk_buf : BitVec 64)
    {rk0 rkFin : AesBlock} {mid : List AesBlock}
    {iv12 ws128' s0Bs scr48' : List UInt8} {h : GhashBlock}
    (hrksLen : (rk0 :: (mid ++ [rkFin])).length = (if is256 then 13 else 9) + 2)
    (hivL : iv12.length = 12) (hws128'L : ws128'.length = 128) (hs0L : s0Bs.length = 16)
    (hscr48'L : scr48'.length = 48) :
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let j0_ws := rk_buf + BitVec.ofNat 64 rkBytes
    let tag_ws := j0_ws + 144#64
    let ws3 := bytesN 8 (encodeRks (rk0 :: (mid ++ [rkFin]))) ++
      ((iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128') ++ (h.toBytes ++ s0Bs ++ scr48')
    ws3.length = rkBytes + 144 + 80 ∧
    (word8Array rk_buf (encodeRks (rk0 :: (mid ++ [rkFin]))) ⋆
      Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
      Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32))) =
      Eq (ws3.At rk_buf) := by
  let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  let j0_ws := rk_buf + BitVec.ofNat 64 rkBytes; let tag_ws := j0_ws + 144#64
  let rkAll := bytesN 8 (encodeRks (rk0 :: (mid ++ [rkFin])))
  let j0All := (iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128'
  let tagAll := h.toBytes ++ s0Bs ++ scr48'
  have hrkAllL : rkAll.length = rkBytes := by
    dsimp only [rkAll]; rw [bytesN_length, encodeRks_length, hrksLen]
    cases is256 <;> decide
  have hj0AllL : j0All.length = 144 := by simp [j0All, hivL, u32ToBEBytes_length, hws128'L]
  have htagAllL : tagAll.length = 80 := by simp [tagAll, GhashBlock.toBytes_length, hs0L, hscr48'L]
  refine ⟨by
    change (rkAll ++ j0All ++ tagAll).length = _
    rw [List.length_append, List.length_append, hrkAllL, hj0AllL, htagAllL], ?_⟩
  rw [word8Array_eq rk_buf _ (by rw [encodeRks_length, hrksLen]; cases is256 <;> decide)]
  have hj0R : (Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
      Eq (ws128'.At (j0_ws + 16))) = Eq (j0All.At j0_ws) := by
    dsimp only [j0All]
    rw [eq_append_At j0_ws (iv12 ++ u32ToBEBytes (2#32).toNat) ws128'
        (by rw [List.length_append, hivL, u32ToBEBytes_length, hws128'L]; decide),
      List.length_append, hivL, u32ToBEBytes_length]; rfl
  have htagR : (Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
      Eq (scr48'.At (tag_ws + 32))) = Eq (tagAll.At tag_ws) := by
    have hcoll := eq_At_collapse3 (p := tag_ws) (GhashBlock.toBytes_length h) hs0L hscr48'L
      (by decide)
    rw [show BitVec.ofNat 64 16 = (16 : BitVec 64) from rfl,
      BitVec.add_assoc tag_ws 16 16, show (16 : BitVec 64) + 16 = 32 from rfl] at hcoll
    exact hcoll
  have hcoll := eq_At_collapse3 (p := rk_buf) hrkAllL hj0AllL htagAllL
    (by cases is256 <;> simp [rkBytes, aes128GcmRkBytes, aes256GcmRkBytes])
  rw [show rk_buf + BitVec.ofNat 64 rkBytes = j0_ws from rfl,
    show j0_ws + BitVec.ofNat 64 144 = tag_ws from rfl] at hcoll
  rw [← hcoll, ← hj0R, ← htagR]
  funext M; apply propext; constructor <;> (intro h'; framecalc using h')

private theorem gcm_rks_parts (is256 : Bool) (keyBs : List UInt8) :
    let midN := if is256 then 13 else 9
    let rks := if is256 then
        expandKey256 ⟨AesBlock.ofBytes (keyBs.take 16), AesBlock.ofBytes (keyBs.drop 16)⟩
      else expandKey128 (AesBlock.ofBytes keyBs)
    ∃ (rk0 rkFin : AesBlock) (mid : List AesBlock),
      1 ≤ mid.length ∧ mid.length ≤ 32 ∧ mid.length = midN ∧
      rks = rk0 :: (mid ++ [rkFin]) ∧
      rks.length = midN + 2 ∧
      (if is256 then 13#64 else 9#64) = BitVec.ofNat 64 mid.length := by
  cases is256
  · let rks := expandKey128 (AesBlock.ofBytes keyBs)
    have hl : rks.length = 11 := by simp [rks, expandKey128]
    refine ⟨rks[0]'(by omega), rks[10]'(by omega), rks.tail.dropLast,
      by simp [rks, expandKey128], by simp [rks, expandKey128], by simp [rks, expandKey128],
      rfl, hl, by simp [rks, expandKey128]⟩
  · let rks := expandKey256 ⟨AesBlock.ofBytes (keyBs.take 16), AesBlock.ofBytes (keyBs.drop 16)⟩
    have hl : rks.length = 15 := by simp [rks, expandKey256]
    refine ⟨rks[0]'(by omega), rks[14]'(by omega), rks.tail.dropLast,
      by simp [rks, expandKey256], by simp [rks, expandKey256], by simp [rks, expandKey256],
      rfl, hl, by simp [rks, expandKey256]⟩

private theorem aesGcmSeal_aux (is256 : Bool) (Γ : Env)
    (hExp128 : is256 = false → ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hExp256 : is256 = true → ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aesGcmSealSpec is256 args m Q X →
      Func.wp Γ (aesGcmSealBody is256) args m Q X := by
  rintro ⟨out_ws, key_iv, aad, aad_len, pt, pt_len, ⟨⟩⟩ m Q X
    (⟨hovf, hQ⟩ | ⟨ws0, keyIvBs, aadBs, ptBs, R, hwsL, hkivL, haadMax, hptMax, rfl, rfl, hm, hQ⟩)
  · dsimp only [Func.wp, aesGcmSealBody]; t_wp_unfold
    refine ⟨fun _ => hQ, fun hna => ⟨fun _ => hQ, fun hnp => ?_⟩⟩
    have hpt : gcmMaxPtBytes < pt_len.toNat := hovf.resolve_left fun h => by
      have := (aesGcm_maxAad_ult_iff aad_len).mpr h; rw [hna] at this; cases this
    have := (aesGcm_maxPt_ult_iff pt_len).mpr hpt; rw [hnp] at this; cases this
  · let keyBytes := if is256 then 32 else 16
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let workBytes := if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes
    have hptLt : ptBs.length < 2 ^ 64 := by unfold gcmMaxPtBytes at hptMax; omega
    dsimp only [Func.wp, aesGcmSealBody]; t_wp_unfold
    refine ⟨fun h => Bool.noConfusion ((aesGcm_maxAad_ult_false haadMax).symm.trans h),
      fun _ => ⟨fun h => Bool.noConfusion ((aesGcm_maxPt_ult_false hptMax).symm.trans h),
        fun _ => ?_⟩⟩
    let tag_p := out_ws + BitVec.ofNat 64 ptBs.length; let ws := tag_p + 16#64
    let iv12_ptr := key_iv + BitVec.ofNat 64 keyBytes; let j0_ws := ws + BitVec.ofNat 64 rkBytes
    let tag_ws := j0_ws + 144#64
    have hwb : workBytes = rkBytes + 144 + 80 := by cases is256 <;> decide
    have hfit5 : ptBs.length + 16 + rkBytes + 144 + 80 ≤ 2 ^ 64 := by
      unfold gcmMaxPtBytes at hptMax
      cases is256 <;> simp [rkBytes, aes128GcmRkBytes, aes256GcmRkBytes] <;> omega
    obtain ⟨h1, h2, h3, h4, h5, hwsSplit⟩ := aesGcm_split5 (p := out_ws) (ws := ws0)
      (by cases is256 <;> dsimp [rkBytes, aes128GcmWorkBytes, aes256GcmWorkBytes,
        aes128GcmRkBytes, aes256GcmRkBytes] at hwsL ⊢ <;> omega) hfit5
    have hkivSplit := eq_At_split2 key_iv (bs := keyIvBs) (k := keyBytes)
      (by cases is256 <;> dsimp [keyBytes] at hkivL ⊢ <;> omega)
      (by cases is256 <;> dsimp [keyBytes] at hkivL ⊢ <;> omega)
    let keyBs := keyIvBs.take keyBytes; let iv12 := keyIvBs.drop keyBytes
    have hivL : iv12.length = 12 := by rw [List.length_drop, hkivL]; omega
    let F0 := Eq (iv12.At iv12_ptr) ⋆ Eq ((ws0.take ptBs.length).At out_ws) ⋆
      Eq (((ws0.drop ptBs.length).take 16).At tag_p) ⋆
      Eq (((ws0.drop (ptBs.length + 16 + rkBytes)).take 144).At j0_ws) ⋆
      Eq ((ws0.drop (ptBs.length + 16 + rkBytes + 144)).At tag_ws) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R
    have hm0 : (Eq (((ws0.drop (ptBs.length + 16)).take rkBytes).At ws) ⋆
        Eq (keyBs.At key_iv) ⋆ F0) m := by
      rw [hwsSplit, hkivSplit] at hm; dsimp only [F0, keyBs, iv12]; framecalc using hm
    refine callExpandKeyK_spec is256 hExp128 hExp256 h3
      (List.length_take_of_le (by omega)) hm0 fun m1 hm1 => ?_
    obtain ⟨rk0, rkFin, mid, hmid1, hmid32, _, hrksEq, hrksLen, hmrEq⟩ :=
      gcm_rks_parts is256 keyBs
    let rks := rk0 :: (mid ++ [rkFin])
    let F_key := Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆
      Eq (ptBs.At pt) ⋆ R
    rw [show (if is256 = true then (32#64 : BitVec 64) else 16#64) =
        BitVec.ofNat 64 keyBytes by cases is256 <;> rfl, hmrEq]
    refine gcmInitWsK_spec hEnc hmid1 hmid32 hivL h4 h5
      (by rw [← hrksEq]; dsimp only [F0] at hm1; framecalc using hm1)
      fun ws128 scr48 m2 hws128L hscr48L hm2 => ?_
    t_wp_unfold
    let h := GhashBlock.ofBytes (aesEncryptWithRks rks AesBlock.zero).toBytes
    let s0Bs := (aesEncryptWithRks rks (inc32Block iv12 1#32)).toBytes
    let ct := gctrWithRks rks iv12 2#32 ptBs
    have hctL : ct.length = ptBs.length := gctrWithRks_length _ _ _ _
    refine wp_call6_void (fun m3 => ∃ l : List UInt8, l.length = 128 ∧
        (Eq (ct.At out_ws) ⋆ Eq (ptBs.At pt) ⋆ word8Array ws (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (l.At (j0_ws + 16)) ⋆
         Eq (((ws0.drop ptBs.length).take 16).At tag_p) ⋆ Eq (h.toBytes.At tag_ws) ⋆
         Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48.At (tag_ws + 32)) ⋆ Eq (keyBs.At key_iv) ⋆
         Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ R) m3)
      (hGctr _ m2 _ _ ⟨rk0, rkFin, mid, iv12, ws0.take ptBs.length, ptBs,
        ws128, 2#32, _, hmid1, hmid32, rfl, hivL, h1, hptLt, rfl, hws128L,
        (by framecalc using hm2 : (Eq ((ws0.take ptBs.length).At out_ws) ⋆ Eq (ptBs.At pt) ⋆
          word8Array ws (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
          Eq (ws128.At (j0_ws + 16)) ⋆ (Eq (((ws0.drop ptBs.length).take 16).At tag_p) ⋆
            Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
            Eq (scr48.At (tag_ws + 32)) ⋆ Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆
            Eq (aadBs.At aad) ⋆ R)) m2),
        fun ws128' m3 hws128'L hm3 => ⟨ws128', hws128'L, by framecalc using hm3⟩⟩)
      fun m3 ⟨ws128', hws128'L, hm3⟩ => ?_
    let tag16 := gcmTagWithRks rks iv12 aadBs ct
    have htag16L : tag16.length = 16 := gcmTagWithRks_length _ _ _ _
    refine wp_call6_void (fun m4 => ∃ l : List UInt8, l.length = 48 ∧
        (Eq (tag16.At tag_p) ⋆ Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
         Eq (l.At (tag_ws + 32)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ct.At out_ws) ⋆
         word8Array ws (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
         Eq (ws128'.At (j0_ws + 16)) ⋆ Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆
         Eq (ptBs.At pt) ⋆ R) m4)
      (hTag _ m3 _ _ ⟨(ws0.drop ptBs.length).take 16, h, s0Bs, scr48, aadBs, ct, _,
        h2, AesBlock.toBytes_length _, hscr48L, haadMax, hctL ▸ hptMax, rfl, by rw [hctL],
        (by framecalc using hm3 : (Eq (((ws0.drop ptBs.length).take 16).At tag_p) ⋆
          Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48.At (tag_ws + 32)) ⋆
          Eq (aadBs.At aad) ⋆ Eq (ct.At out_ws) ⋆ (word8Array ws (encodeRks rks) ⋆
            Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
            Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (ptBs.At pt) ⋆ R)) m3),
        fun scr48' m4 hscr48'L hm4 =>
          ⟨scr48', hscr48'L, by dsimp only [tag16, gcmTagWithRks, h, s0Bs]; framecalc using hm4⟩⟩)
      fun m4 ⟨scr48', hscr48'L, hm4⟩ => ?_
    obtain ⟨hwsAllL, hwsRe⟩ := aesGcm_ws3_collapse is256 ws (hrksEq ▸ hrksLen) hivL
      hws128'L (AesBlock.toBytes_length _) hscr48'L
    let ws3 := bytesN 8 (encodeRks rks) ++ ((iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128') ++
      (h.toBytes ++ s0Bs ++ scr48')
    have hmZero : (Eq (ws3.At ws) ⋆ (Eq (ct.At out_ws) ⋆ Eq (tag16.At tag_p) ⋆ F_key)) m4 := by
      dsimp only [ws3, rks]; rw [← hwsRe]; dsimp only [F_key]; framecalc using hm4
    refine wp_call2_void _
      (hZero _ m4 _ _ ⟨ws3, _, by
          rw [hwsAllL, ← hwb]; cases is256 <;>
            dsimp [workBytes, aes128GcmWorkBytes, aes256GcmWorkBytes] <;> decide,
        by rw [hwsAllL, ← hwb], hmZero, fun m5 hm5 => hm5⟩)
      fun m5 hm5 => ?_
    t_wp_unfold; rw [hwsAllL, ← hwb] at hm5
    have hresEq : (ct ++ tag16) = (if is256 then
        aes256GcmSealBytes (keyIvBs.take 32) (keyIvBs.drop 32) aadBs ptBs
      else aes128GcmSealBytes (keyIvBs.take 16) (keyIvBs.drop 16) aadBs ptBs) := by
      cases is256
      · simp only [Bool.false_eq_true, ↓reduceIte, aes128GcmSealBytes, aes128GcmSeal, ct, tag16,
          rks, ← hrksEq, keyBs, keyBytes, iv12]
      · simp only [↓reduceIte, aes256GcmSealBytes, aes256GcmSeal, ct, tag16, rks, ← hrksEq,
          keyBs, keyBytes, iv12, List.take_take]
    have hmOut : ((Eq (ct.At out_ws) ⋆ Eq (tag16.At tag_p) ⋆
        Eq ((List.replicate workBytes 0).At ws)) ⋆
        (Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr)) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m5 := by
      dsimp only [F_key] at hm5; framecalc using hm5
    have hfit : ptBs.length + 16 + workBytes ≤ 2 ^ 64 := by
      unfold gcmMaxPtBytes at hptMax
      cases is256 <;> simp [workBytes, aes128GcmWorkBytes, aes256GcmWorkBytes] <;> omega
    dsimp only [tag_p, ws] at hmOut
    rw [← hctL] at hmOut
    rw [eq_At_collapse3 rfl htag16L (List.length_replicate (n := workBytes))
        (by rw [hctL]; exact hfit),
      ← hkivSplit, hresEq] at hmOut
    exact hQ m5 (by framecalc using hmOut)

private theorem aesGcmOpen_aux (is256 : Bool) (Γ : Env)
    (hExp128 : is256 = false → ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hExp256 : is256 = true → ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hEq : ∀ args m Q X, gcmCtEq16Spec args m Q X →
      Γ "gcm_ct_eq16" [i64, i64] [i64] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hMask : ∀ args m Q X, gcmCtMaskBytesSpec args m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aesGcmOpenSpec is256 args m Q X →
      Func.wp Γ (aesGcmOpenBody is256) args m Q X := by
  rintro ⟨out_ws, key_iv, aad, aad_len, ct_tag, ct_tag_len, ⟨⟩⟩ m Q X
    (⟨hbad, hQ⟩ |
     ⟨ws0, keyIvBs, aadBs, ctTagBs, ctLen, R, hctTagL, hwsL, hkivL, haadMax, hctMax,
      rfl, rfl, hm, hQ⟩)
  · dsimp only [Func.wp, aesGcmOpenBody]; t_wp_unfold
    refine ⟨fun _ => hQ, fun hge => ⟨fun _ => hQ, fun hna => ⟨fun _ => hQ, fun hnc => ?_⟩⟩⟩
    have hge16 : 16 ≤ ct_tag_len.toNat := Nat.le_of_not_lt fun h => by
      have := (BitVec.ult_iff_toNat_lt (x := ct_tag_len) (y := 16)).mpr h
      rw [hge] at this; cases this
    have hsubToNat : (ct_tag_len - 16).toNat = ct_tag_len.toNat - 16 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hge16)),
        show BitVec.toNat (16 : BitVec 64) = 16 from rfl]
    have hna' : ¬ gcmMaxAadBytes < aad_len.toNat := fun h => by
      have := (aesGcm_maxAad_ult_iff aad_len).mpr h; rw [hna] at this; cases this
    have hct : gcmMaxPtBytes < ct_tag_len.toNat - 16 :=
      (hbad.resolve_left (by omega)).resolve_left hna'
    have := (aesGcm_maxPt_ult_iff (ct_tag_len - 16)).mpr (hsubToNat ▸ hct)
    rw [hnc] at this; cases this
  · let keyBytes := if is256 then 32 else 16
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let openWorkBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
    have hctLt : ctLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
    have hctTagLt : ctLen + 16 < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
    have hshortF : ((BitVec.ofNat 64 (ctLen + 16)).ult 16#64) = false := by
      apply Bool.eq_false_iff.mpr; intro ht
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        bv64_ofNat_ult_iff hctTagLt (by decide)] at ht; omega
    have hsub16 : BitVec.ofNat 64 (ctLen + 16) - (16 : BitVec 64) = BitVec.ofNat 64 ctLen := by
      rw [← bv64_add_ofNat_nat, show BitVec.ofNat 64 16 = (16 : BitVec 64) from rfl,
        BitVec.add_sub_cancel]
    dsimp only [Func.wp, aesGcmOpenBody]; t_wp_unfold
    refine ⟨fun h => Bool.noConfusion (hshortF.symm.trans h), fun _ => ?_⟩
    rw [hsub16]
    refine ⟨fun h => Bool.noConfusion ((aesGcm_maxAad_ult_false haadMax).symm.trans h),
      fun _ => ⟨fun h => Bool.noConfusion ((aesGcm_maxPt_ult_false hctMax).symm.trans h),
        fun _ => ?_⟩⟩
    let tag_in := ct_tag + BitVec.ofNat 64 ctLen; let ws := out_ws + BitVec.ofNat 64 ctLen
    let rk_buf := ws + 16#64; let iv12_ptr := key_iv + BitVec.ofNat 64 keyBytes
    let j0_ws := rk_buf + BitVec.ofNat 64 rkBytes; let tag_ws := j0_ws + 144#64
    have hwb : openWorkBytes = 16 + rkBytes + 144 + 80 := by cases is256 <;> decide
    have hfit5 : ctLen + 16 + rkBytes + 144 + 80 ≤ 2 ^ 64 := by
      unfold gcmMaxPtBytes at hctMax
      cases is256 <;> simp [rkBytes, aes128GcmRkBytes, aes256GcmRkBytes] <;> omega
    obtain ⟨h1, h2, h3, h4, h5, hwsSplit⟩ := aesGcm_split5 (p := out_ws) (ws := ws0)
      (by cases is256 <;> dsimp [rkBytes, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes,
        aes128GcmRkBytes, aes256GcmRkBytes] at hwsL ⊢ <;> omega) hfit5
    have hctSplit := eq_At_split2 ct_tag (bs := ctTagBs) (k := ctLen) (by omega) (by omega)
    have hkivSplit := eq_At_split2 key_iv (bs := keyIvBs) (k := keyBytes)
      (by cases is256 <;> dsimp [keyBytes] at hkivL ⊢ <;> omega)
      (by cases is256 <;> dsimp [keyBytes] at hkivL ⊢ <;> omega)
    let keyBs := keyIvBs.take keyBytes; let iv12 := keyIvBs.drop keyBytes
    let ctBs := ctTagBs.take ctLen; let tagInBs := ctTagBs.drop ctLen
    have hivL : iv12.length = 12 := by rw [List.length_drop, hkivL]; omega
    have hctBsL : ctBs.length = ctLen := List.length_take_of_le (by omega)
    have htagInL : tagInBs.length = 16 := by rw [List.length_drop, hctTagL]; omega
    have hm0 : (Eq (((ws0.drop (ctLen + 16)).take rkBytes).At rk_buf) ⋆
        Eq (keyBs.At key_iv) ⋆ (Eq (iv12.At iv12_ptr) ⋆ Eq ((ws0.take ctLen).At out_ws) ⋆
         Eq (((ws0.drop ctLen).take 16).At ws) ⋆
         Eq (((ws0.drop (ctLen + 16 + rkBytes)).take 144).At j0_ws) ⋆
         Eq ((ws0.drop (ctLen + 16 + rkBytes + 144)).At tag_ws) ⋆
         Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (tagInBs.At tag_in) ⋆ R)) m := by
      rw [hwsSplit, hctSplit, hkivSplit] at hm
      dsimp only [keyBs, iv12, ctBs, tagInBs]; framecalc using hm
    refine callExpandKeyK_spec is256 hExp128 hExp256 h3
      (List.length_take_of_le (by omega)) hm0 fun m1 hm1 => ?_
    obtain ⟨rk0, rkFin, mid, hmid1, hmid32, _, hrksEq, hrksLen, hmrEq⟩ :=
      gcm_rks_parts is256 keyBs
    let rks := rk0 :: (mid ++ [rkFin])
    let F_base := Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆
      Eq (ctBs.At ct_tag) ⋆ Eq (tagInBs.At tag_in) ⋆ R
    rw [show (if is256 = true then (32#64 : BitVec 64) else 16#64) =
        BitVec.ofNat 64 keyBytes by cases is256 <;> rfl, hmrEq]
    refine gcmInitWsK_spec hEnc hmid1 hmid32 hivL h4 h5
      (by rw [← hrksEq]; framecalc using hm1)
      fun ws128 scr48 m2 hws128L hscr48L hm2 => ?_
    let h := GhashBlock.ofBytes (aesEncryptWithRks rks AesBlock.zero).toBytes
    let s0Bs := (aesEncryptWithRks rks (inc32Block iv12 1#32)).toBytes
    let expectedTag := gcmTagWithRks rks iv12 aadBs ctBs
    have hexpTagL : expectedTag.length = 16 := gcmTagWithRks_length _ _ _ _
    refine wp_call6_void (fun m3 => ∃ l : List UInt8, l.length = 48 ∧
        (Eq (expectedTag.At ws) ⋆ Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
         Eq (l.At (tag_ws + 32)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆
         Eq ((ws0.take ctLen).At out_ws) ⋆ word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128.At (j0_ws + 16)) ⋆
         Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (tagInBs.At tag_in) ⋆ R) m3)
      (hTag _ m2 _ _ ⟨(ws0.drop ctLen).take 16, h, s0Bs, scr48, aadBs, ctBs,
        _, h2, AesBlock.toBytes_length _, hscr48L, haadMax, hctBsL ▸ hctMax, rfl, by rw [hctBsL],
        (by framecalc using hm2 : (Eq (((ws0.drop ctLen).take 16).At ws) ⋆
          Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48.At (tag_ws + 32)) ⋆
          Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ (Eq ((ws0.take ctLen).At out_ws) ⋆
            word8Array rk_buf (encodeRks rks) ⋆
            Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
            Eq (ws128.At (j0_ws + 16)) ⋆ Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆
            Eq (tagInBs.At tag_in) ⋆ R)) m2),
        fun scr48' m3 hscr48'L hm3 =>
          ⟨scr48', hscr48'L,
            by dsimp only [expectedTag, gcmTagWithRks, h, s0Bs]; framecalc using hm3⟩⟩)
      fun m3 ⟨scr48', hscr48'L, hm3⟩ => ?_
    let tagOk : Bool := tagInBs == expectedTag
    let okWord : BitVec 64 := if tagOk then 1#64 else 0#64
    refine wp_call2_ret1 (fun (rc, ()) m4 => rc = okWord ∧
        (Eq (tagInBs.At tag_in) ⋆ Eq (expectedTag.At ws) ⋆
         Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
         Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq ((ws0.take ctLen).At out_ws) ⋆
         word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128.At (j0_ws + 16)) ⋆
         Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆ R) m4)
      (hEq _ m3 _ _ ⟨tagInBs, expectedTag, _, htagInL, hexpTagL,
        (by framecalc using hm3 : (Eq (tagInBs.At tag_in) ⋆ Eq (expectedTag.At ws) ⋆
          (Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
           Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq ((ws0.take ctLen).At out_ws) ⋆
           word8Array rk_buf (encodeRks rks) ⋆
           Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128.At (j0_ws + 16)) ⋆
           Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) m3),
        fun m4 hm4 => ⟨rfl, by framecalc using hm4⟩⟩)
      fun ok m4 ⟨hokEq, hm4⟩ => ?_
    subst hokEq; t_wp_unfold
    let ptDec := gctrWithRks rks iv12 2#32 ctBs
    have hptDecL : ptDec.length = ctLen := (gctrWithRks_length _ _ _ _).trans hctBsL
    refine wp_call6_void (fun m5 => ∃ l : List UInt8, l.length = 128 ∧
        (Eq (ptDec.At out_ws) ⋆ Eq (ctBs.At ct_tag) ⋆ word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (l.At (j0_ws + 16)) ⋆
         Eq (tagInBs.At tag_in) ⋆ Eq (expectedTag.At ws) ⋆ Eq (h.toBytes.At tag_ws) ⋆
         Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆ Eq (aadBs.At aad) ⋆
         Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆ R) m5)
      (hGctr _ m4 _ _ ⟨rk0, rkFin, mid, iv12, ws0.take ctLen, ctBs, ws128,
        2#32, _, hmid1, hmid32, rfl, hivL, by rw [h1, hctBsL], by rw [hctBsL]; exact hctLt,
        by rw [hctBsL], hws128L,
        (by framecalc using hm4 : (Eq ((ws0.take ctLen).At out_ws) ⋆ Eq (ctBs.At ct_tag) ⋆
          word8Array rk_buf (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
          Eq (ws128.At (j0_ws + 16)) ⋆ (Eq (tagInBs.At tag_in) ⋆ Eq (expectedTag.At ws) ⋆
            Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
            Eq (scr48'.At (tag_ws + 32)) ⋆ Eq (aadBs.At aad) ⋆ Eq (keyBs.At key_iv) ⋆
            Eq (iv12.At iv12_ptr) ⋆ R)) m4),
        fun ws128' m5 hws128'L hm5 => ⟨ws128', hws128'L, by framecalc using hm5⟩⟩)
      fun m5 ⟨ws128', hws128'L, hm5⟩ => ?_
    t_wp_unfold
    rw [show (okWord == (1 : BitVec 64)) = tagOk by dsimp only [okWord]; cases tagOk <;> rfl]
    let ptOut := if tagOk then ptDec else List.replicate ptDec.length 0
    refine ⟨fun () m6 => (Eq (ptOut.At out_ws) ⋆ (Eq (ctBs.At ct_tag) ⋆
        word8Array rk_buf (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
        Eq (ws128'.At (j0_ws + 16)) ⋆ Eq (tagInBs.At tag_in) ⋆ Eq (expectedTag.At ws) ⋆
        Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
        Eq (aadBs.At aad) ⋆ Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) m6,
      fun _ _ _ _ => False,
      hMask (out_ws, BitVec.ofNat 64 ctLen, tagOk, ()) m5 _ _
        ⟨ptDec, _, by rw [hptDecL]; exact hctLt, by rw [hptDecL],
        (by framecalc using hm5 : (Eq (ptDec.At out_ws) ⋆ (Eq (ctBs.At ct_tag) ⋆
          word8Array rk_buf (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
          Eq (ws128'.At (j0_ws + 16)) ⋆ Eq (tagInBs.At tag_in) ⋆ Eq (expectedTag.At ws) ⋆
          Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
          Eq (aadBs.At aad) ⋆ Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) m5),
        fun m6 hm6 => hm6⟩,
      fun () m6 hm6 => ?_, fun _ _ _ _ hf => False.elim hf⟩
    obtain ⟨hws3L, hws3Re⟩ := aesGcm_ws3_collapse is256 rk_buf (hrksEq ▸ hrksLen) hivL
      hws128'L (AesBlock.toBytes_length _) hscr48'L
    let ws3 := bytesN 8 (encodeRks rks) ++ ((iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128') ++
      (h.toBytes ++ s0Bs ++ scr48')
    have hwsAllL : (expectedTag ++ ws3).length = openWorkBytes := by
      rw [List.length_append, hexpTagL, hws3L, hwb]; omega
    have hwsRe : (Eq (expectedTag.At ws) ⋆ word8Array rk_buf (encodeRks rks) ⋆
        Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
        Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32))) =
        Eq ((expectedTag ++ ws3).At ws) := by
      rw [eq_append_At ws expectedTag ws3 (by rw [hexpTagL, hws3L]; cases is256 <;>
          simp [aes128GcmRkBytes, aes256GcmRkBytes] <;> decide),
        hexpTagL, show ws + BitVec.ofNat 64 16 = rk_buf from rfl, ← hws3Re]
      funext M; apply propext; constructor <;> (intro h'; framecalc using h')
    have hmZero : (Eq ((expectedTag ++ ws3).At ws) ⋆ (Eq (ptOut.At out_ws) ⋆ F_base)) m6 := by
      rw [← hwsRe]; dsimp only [F_base]; exact sep_ac hm6
    refine wp_call2_void _
      (hZero _ m6 _ _ ⟨expectedTag ++ ws3, _, by
          rw [hwsAllL]; cases is256 <;>
            dsimp [openWorkBytes, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes] <;> decide,
        by rw [hwsAllL], hmZero, fun m7 hm7 => hm7⟩)
      fun m7 hm7 => ?_
    t_wp_unfold; rw [hwsAllL] at hm7
    let opened := if is256 then
        aes256GcmOpen (keyIvBs.take 32) (keyIvBs.drop 32) aadBs
          (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
      else aes128GcmOpen (keyIvBs.take 16) (keyIvBs.drop 16) aadBs
          (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
    have hopenedEq : opened = if tagOk then some ptDec else none := by
      cases is256
      · simp only [Bool.false_eq_true, ↓reduceIte, opened, aes128GcmOpen, tagOk, expectedTag,
          ptDec, ctBs, tagInBs, rks, ← hrksEq, keyBs, keyBytes, iv12]
      · simp only [↓reduceIte, opened, aes256GcmOpen, tagOk, expectedTag,
          ptDec, ctBs, tagInBs, rks, ← hrksEq, keyBs, keyBytes, iv12, List.take_take]
    have hrcEq : okWord = if opened.isSome then 1#64 else 0#64 := by
      rw [hopenedEq]; dsimp only [okWord]; cases tagOk <;> rfl
    have hptEq : ptOut = opened.getD (List.replicate ctLen 0) := by
      dsimp only [ptOut]; rw [hopenedEq, hptDecL]; cases tagOk <;> rfl
    have hptOutL : ptOut.length = ctLen := by dsimp only [ptOut]; cases tagOk <;> simp [hptDecL]
    have hfit : ctLen + openWorkBytes ≤ 2 ^ 64 := by
      unfold gcmMaxPtBytes at hctMax
      cases is256 <;> simp [openWorkBytes, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes] <;> omega
    have hmOut : ((Eq (ptOut.At out_ws) ⋆ Eq ((List.replicate openWorkBytes 0).At ws)) ⋆
        (Eq (keyBs.At key_iv) ⋆ Eq (iv12.At iv12_ptr)) ⋆
        Eq (aadBs.At aad) ⋆ (Eq (ctBs.At ct_tag) ⋆ Eq (tagInBs.At tag_in)) ⋆ R) m7 := by
      dsimp only [F_base] at hm7; framecalc using hm7
    dsimp only [ws] at hmOut
    rw [← hptOutL] at hmOut
    rw [← eq_append_At out_ws ptOut (List.replicate openWorkBytes 0)
        (by rw [List.length_replicate, hptOutL]; exact hfit),
      ← hkivSplit, ← hctSplit, hptEq] at hmOut
    rw [hrcEq]
    exact hQ m7 (by framecalc using hmOut)

/-- 17. `Func.wp` proof for `$aes128_gcm_seal`. -/
theorem aes128GcmSealFn_wp (Γ : Env)
    (hExp128 : ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aes128GcmSealSpec args m Q X → Func.wp Γ aes128GcmSealFn.body args m Q X :=
  aesGcmSeal_aux false Γ (fun _ => hExp128) (fun h => Bool.noConfusion h) hEnc hGctr hTag hZero

/-- 18. `Func.wp` proof for `$aes128_gcm_open`. -/
theorem aes128GcmOpenFn_wp (Γ : Env)
    (hExp128 : ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hEq : ∀ args m Q X, gcmCtEq16Spec args m Q X →
      Γ "gcm_ct_eq16" [i64, i64] [i64] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hMask : ∀ args m Q X, gcmCtMaskBytesSpec args m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aes128GcmOpenSpec args m Q X → Func.wp Γ aes128GcmOpenFn.body args m Q X :=
  aesGcmOpen_aux false Γ (fun _ => hExp128) (fun h => Bool.noConfusion h)
    hEnc hTag hEq hGctr hMask hZero

/-- 19. `Func.wp` proof for `$aes256_gcm_seal`. -/
theorem aes256GcmSealFn_wp (Γ : Env)
    (hExp256 : ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aes256GcmSealSpec args m Q X → Func.wp Γ aes256GcmSealFn.body args m Q X :=
  aesGcmSeal_aux true Γ (fun h => Bool.noConfusion h) (fun _ => hExp256) hEnc hGctr hTag hZero

/-- 20. `Func.wp` proof for `$aes256_gcm_open`. -/
theorem aes256GcmOpenFn_wp (Γ : Env)
    (hExp256 : ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hEq : ∀ args m Q X, gcmCtEq16Spec args m Q X →
      Γ "gcm_ct_eq16" [i64, i64] [i64] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hMask : ∀ args m Q X, gcmCtMaskBytesSpec args m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aes256GcmOpenSpec args m Q X → Func.wp Γ aes256GcmOpenFn.body args m Q X :=
  aesGcmOpen_aux true Γ (fun h => Bool.noConfusion h) (fun _ => hExp256)
    hEnc hTag hEq hGctr hMask hZero

/-! ## 5. Complete Topological `ModuleOk` (`aesGcmMod_ok`, `<= std3`) -/

private theorem aesBitsliced9_wp {fn : Fn} (hmem : fn ∈ aesBitslicedFns.take 9) :
    ∀ xs m Q X, aesGcmEnv fn.name fn.as fn.rs xs m Q X → Func.wp aesGcmEnv fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem
  have hfull : aesBitslicedMod.fns = pre ++ fn :: (post ++ aesBitslicedFns.drop 9) := by
    change aesBitslicedFns = _
    rw [← List.cons_append, ← List.append_assoc, ← hsplit, List.take_append_drop]
  have hpreSub : ∀ g ∈ pre, g ∈ aesBitslicedFns.take 9 := fun g hg =>
    hsplit ▸ List.mem_append_left _ hg
  have ⟨hwf, hcalls, hwp⟩ := aesBitslicedMod_ok.fnsOk pre fn _ hfull
  have hagree : ∀ f ∈ aesBitslicedFns.take 9, ∀ xs m Q X,
      (aesBitslicedEnv f.name f.as f.rs xs m Q X ↔ aesGcmEnv f.name f.as f.rs xs m Q X) := by
    intro f hf xs m Q X
    simp only [aesBitslicedFns, List.take, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Iff.rfl
  intro xs m Q X h
  refine wp_env_agree_of_callsOk (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units _))
    hcalls (fun f as bs hsig ys m' P E hs => ?_) m
    (hwp xs m Q X ((hagree fn hmem xs m Q X).mpr h))
  simp only [aesBitslicedMod, List.map_nil, List.append_nil, List.mem_map] at hsig
  rcases hsig with ⟨g, hg, hEq⟩
  simp only [Fn.sig, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl, rfl⟩
  exact (hagree g (hpreSub g hg) ys m' P E).mp hs

/-- All 20 functions in `aesGcmMod` are well-formed, acyclic, and satisfy `aesGcmEnv`. -/
theorem aesGcmMod_ok : ModuleOk aesGcmEnv aesGcmMod :=
  Module.moduleOk_of_checkAcyclic aesGcmMod_acyclic
    (fun fn hmem => by
      dsimp only [aesGcmMod, aesGcmFns] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact aesSboxBsFn_wf
      · exact aesSubWordCtFn_wf
      · exact aesStoreRkBsFn_wf
      · exact aes128ExpandKeyFn_wf
      · exact aes256ExpandKeyFn_wf
      · exact aesEncrypt4BlocksRoundsFn_wf
      · exact aes128Encrypt4BlocksFn_wf
      · exact aes256Encrypt4BlocksFn_wf
      · exact ghashBlocksFn_wf
      · exact gcmCtEq16Fn_wf
      · exact gcmMemzeroFn_wf
      · exact gcmCtMaskBytesFn_wf
      · exact gcmGhashStepFn_wf
      · exact gcmGhashFeedFn_wf
      · exact gcmGctrCoreFn_wf
      · exact gcmTagCoreFn_wf
      · exact aes128GcmSealFn_wf
      · exact aes128GcmOpenFn_wf
      · exact aes256GcmSealFn_wf
      · exact aes256GcmOpenFn_wf)
    (fun fn hmem => by
      have hsplit : aesGcmMod.fns = aesBitslicedFns.take 9 ++
          [gcmCtEq16Fn, gcmMemzeroFn, gcmCtMaskBytesFn, gcmGhashStepFn, gcmGhashFeedFn,
           gcmGctrCoreFn, gcmTagCoreFn, aes128GcmSealFn, aes128GcmOpenFn,
           aes256GcmSealFn, aes256GcmOpenFn] := rfl
      rw [hsplit, List.mem_append] at hmem
      rcases hmem with hBs | hGcm
      · exact aesBitsliced9_wp hBs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hGcm
        rcases hGcm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact gcmCtEq16Fn_wp aesGcmEnv
        · exact gcmMemzeroFn_wp aesGcmEnv
        · exact gcmCtMaskBytesFn_wp aesGcmEnv
        · exact gcmGhashStepFn_wp aesGcmEnv (fun _ _ _ _ h => h)
        · exact gcmGhashFeedFn_wp aesGcmEnv (fun _ _ _ _ h => h)
        · exact gcmGctrCoreFn_wp aesGcmEnv (fun _ _ _ _ h => h)
        · exact gcmTagCoreFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        · exact aes128GcmSealFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        · exact aes128GcmOpenFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        · exact aes256GcmSealFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        · exact aes256GcmOpenFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h))

end LeanQbe.T.Examples.Crypto.AesGcm

end

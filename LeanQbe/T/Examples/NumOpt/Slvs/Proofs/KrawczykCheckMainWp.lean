/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
public import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers

/-!
# `NumOpt.Slvs.Proofs.KrawczykCheckMainWp`: FrameCalc V2.8 WP for `slvs1_check_krawczyk_iv64`

Verifies the top-level byte-buffer entrypoint `slvs1_check_krawczyk_iv64` (fn 33) against
`slvs1CheckKrawczykIv64Spec` with 100% FrameCalc V2.8 (`fsteps`, `fsteps_nogrp`, `fperm`,
`wp_join_state0`, `wp_join_state_pure`, zero `bv_omega`, zero `sep_ac`, `<= std3`, `0 sorry`):
1. Raw `bytes` ↔ `array64` / `array (t := i32)` / `Slvs1ScrMem` slicing & reassembly helpers.
2. Exact `slvs1BytesToWords64` ↔ `BytesWord.wordsToBytes64` round-trip bridge.
3. Pure header, payload-decoding, residual-witness, and Krawczyk-witness assembly helpers.
4. Straight-line orchestration WP `slvs1_check_krawczyk_iv64_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.MainWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers.Kit (wp_join1_pure)

/-! ## 1. Private Join, Byte-Word Round-Trip & Scratch Slicing Helpers -/

public theorem slvs1LeBytes8_eq_packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    slvs1LeBytes8 b0 b1 b2 b3 b4 b5 b6 b7 = BytesWord.packU64LE b0 b1 b2 b3 b4 b5 b6 b7 := by
  let v := slvs1LeBytes8 b0 b1 b2 b3 b4 b5 b6 b7
  have h0 := b0.toBitVec.isLt; have h1 := b1.toBitVec.isLt
  have h2 := b2.toBitVec.isLt; have h3 := b3.toBitVec.isLt
  have h4 := b4.toBitVec.isLt; have h5 := b5.toBitVec.isLt
  have h6 := b6.toBitVec.isLt; have h7 := b7.toBitVec.isLt
  have hb : ∀ (k : Nat) (b : UInt8), (v.toNat / 2 ^ (8 * k)) % 256 = b.toNat →
      BytesWord.byteOf v k = b := fun k b heq => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    rw [BytesWord.byteOf_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    exact heq
  have hvN : v.toNat = b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
    dsimp only [v, slvs1LeBytes8]; rw [BitVec.toNat_ofNat]
    have hlt : b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
        b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 <
        2 ^ 64 := by
      simp only [UInt8.toNat] at *; c0_grind
    exact Nat.mod_eq_of_lt hlt
  have e0 : BytesWord.byteOf v 0 = b0 :=
    hb 0 b0 (by rw [hvN]; simp only [UInt8.toNat] at *; c0_grind)
  have e1 : BytesWord.byteOf v 1 = b1 :=
    hb 1 b1 (by rw [hvN]; simp only [UInt8.toNat] at *; c0_grind)
  have e2 : BytesWord.byteOf v 2 = b2 :=
    hb 2 b2 (by rw [hvN]; simp only [UInt8.toNat] at *; c0_grind)
  have e3 : BytesWord.byteOf v 3 = b3 :=
    hb 3 b3 (by rw [hvN]; simp only [UInt8.toNat] at *; c0_grind)
  have e4 : BytesWord.byteOf v 4 = b4 :=
    hb 4 b4 (by rw [hvN]; simp only [UInt8.toNat] at *; c0_grind)
  have e5 : BytesWord.byteOf v 5 = b5 :=
    hb 5 b5 (by rw [hvN]; simp only [UInt8.toNat] at *; c0_grind)
  have e6 : BytesWord.byteOf v 6 = b6 :=
    hb 6 b6 (by rw [hvN]; simp only [UInt8.toNat] at *; c0_grind)
  have e7 : BytesWord.byteOf v 7 = b7 :=
    hb 7 b7 (by rw [hvN]; simp only [UInt8.toNat] at *; c0_grind)
  have hp := BytesWord.packU64LE_byteOf v
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at hp
  exact hp.symm

private theorem slvs1BytesToWords64_eq_some {bs : List UInt8} (hmod : bs.length % 8 = 0) :
    slvs1BytesToWords64 bs = some (BytesWord.bytesToWords64 bs) := by
  unfold slvs1BytesToWords64 BytesWord.bytesToWords64 BytesWord.readU64LE
  simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  congr 1; funext i; exact slvs1LeBytes8_eq_packU64LE _ _ _ _ _ _ _ _

public theorem slvsKraw_bytesToWords64_wordsToBytes64 (ws : List (BitVec 64)) :
    slvs1BytesToWords64 (BytesWord.wordsToBytes64 ws) = some ws := by
  have hlen : (BytesWord.wordsToBytes64 ws).length = 8 * ws.length :=
    BytesWord.wordsToBytes64_length ws
  rw [slvs1BytesToWords64_eq_some (by rw [hlen]; exact Nat.mul_mod_right 8 _),
    BytesWord.bytesToWords64_wordsToBytes64]

public theorem decodeSlvs1OutBytes_of_words {outWs : List (BitVec 64)} {tail : List UInt8}
    (hL : outWs.length = 6) :
    decodeSlvs1OutBytes (BytesWord.wordsToBytes64 outWs ++ tail) =
      decodeSlvs1OutWords outWs := by
  have hwL : (BytesWord.wordsToBytes64 outWs).length = 48 := by
    rw [BytesWord.wordsToBytes64_length, hL]
  unfold decodeSlvs1OutBytes slvs1OutBytes
  rw [ite_eq_right (by simp [hwL]), List.take_left' hwL, slvsKraw_bytesToWords64_wordsToBytes64]

public theorem bytes_split_at (p : BitVec 64) (bs : List UInt8) (n : Nat)
    (hn : n ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    bytes p bs = (bytes p (bs.take n) ⋆ bytes (p + BitVec.ofNat 64 n) (bs.drop n)) := by
  have htk : (bs.take n).length = n := List.length_take_of_le hn
  have hsp := eq_append_At p (bs.take n) (bs.drop n) (by simp; c0_grind)
  rw [List.take_append_drop, htk] at hsp
  exact hsp

public theorem bytes_join_at {p : BitVec 64} {b1 b2 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h64 : b1.length + b2.length ≤ 2 ^ 64)
    (hm : (bytes p b1 ⋆ bytes (p + BitVec.ofNat 64 b1.length) b2 ⋆ R) m) :
    (bytes p (b1 ++ b2) ⋆ R) m := by
  have hm' : ((bytes p b1 ⋆ bytes (p + BitVec.ofNat 64 b1.length) b2) ⋆ R) m := by fperm hm
  have hsp := eq_append_At p b1 b2 h64
  dsimp only [bytes] at hm' ⊢
  rw [← hsp] at hm'; exact hm'

public theorem bytes_to_array64_prefix {p : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : 8 * k ≤ bs.length) (h60 : bs.length < 2 ^ 60)
    (hm : (bytes p bs ⋆ R) m) :
    ∃ ws : List (BitVec 64),
      ws.length = k ∧
      BytesWord.wordsToBytes64 ws = bs.take (8 * k) ∧
      (array64 p ws ⋆ bytes (p + BitVec.ofNat 64 (8 * k)) (bs.drop (8 * k)) ⋆ R) m := by
  rw [bytes_split_at p bs (8 * k) hk (Nat.le_of_lt (Nat.lt_trans h60 (by decide)))] at hm
  let ws := BytesWord.bytesToWords64 (bs.take (8 * k))
  have htk : (bs.take (8 * k)).length = 8 * k := List.length_take_of_le hk
  have hwsL : ws.length = k := by
    rw [BytesWord.bytesToWords64_length, htk, Nat.mul_div_right _ (by decide)]
  have hwsB : BytesWord.wordsToBytes64 ws = bs.take (8 * k) :=
    BytesWord.wordsToBytes64_bytesToWords64 (by rw [htk]; exact Nat.mul_mod_right 8 _)
  have ha : array64 p ws = bytes p (bs.take (8 * k)) := by
    rw [BytesWord.array64_eq_bytes_wordsToBytes64 p ws (by c0_grind), hwsB]
  rw [← ha] at hm
  exact ⟨ws, hwsL, hwsB, by fperm hm⟩

public theorem array64_prefix_to_bytes {p : BitVec 64} {ws : List (BitVec 64)} {tail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h60 : 8 * ws.length + tail.length < 2 ^ 60)
    (hm : (array64 p ws ⋆ bytes (p + BitVec.ofNat 64 (8 * ws.length)) tail ⋆ R) m) :
    (bytes p (BytesWord.wordsToBytes64 ws ++ tail) ⋆ R) m := by
  rw [BytesWord.array64_eq_bytes_wordsToBytes64 p ws (by c0_grind)] at hm
  have hwL : (BytesWord.wordsToBytes64 ws).length = 8 * ws.length :=
    BytesWord.wordsToBytes64_length ws
  rw [← hwL] at hm
  exact bytes_join_at (by rw [hwL]; c0_grind) hm

public theorem bytes_to_array64_full {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hmod : bs.length % 8 = 0) (h60 : bs.length < 2 ^ 60)
    (hm : (bytes p bs ⋆ R) m) :
    let ws := BytesWord.bytesToWords64 bs
    ws.length * 8 = bs.length ∧
    BytesWord.wordsToBytes64 ws = bs ∧
    slvs1BytesToWords64 bs = some ws ∧
    (array64 p ws ⋆ R) m := by
  intro ws
  have hwsL : ws.length * 8 = bs.length := by rw [BytesWord.bytesToWords64_length]; c0_grind
  have hwsB : BytesWord.wordsToBytes64 ws = bs :=
    BytesWord.wordsToBytes64_bytesToWords64 hmod
  have ha : array64 p ws = bytes p bs := by
    rw [BytesWord.array64_eq_bytes_wordsToBytes64 p ws (by c0_grind), hwsB]
  rw [← ha] at hm
  exact ⟨hwsL, hwsB, slvs1BytesToWords64_eq_some hmod, hm⟩

private theorem array_i32_to_bytes {p : BitVec 64} {xs : List (BitVec 32)} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hL : xs.length = 2 * k) (hk : k < 2 ^ 56)
    (hm : (array (t := i32) p xs ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 8 * k ∧ (bytes p bs ⋆ R) m := by
  have hev : xs.length % 2 = 0 := by rw [hL]; exact Nat.mul_mod_right 2 k
  rw [array_i32_eq_array64_pack p xs hev] at hm
  have hpL : (packU32ToU64 xs).length = k := by
    rw [packU32ToU64_length, hL, Nat.mul_div_right _ (by decide)]
  rw [BytesWord.array64_eq_bytes_wordsToBytes64 p (packU32ToU64 xs) (by c0_grind)] at hm
  exact ⟨BytesWord.wordsToBytes64 (packU32ToU64 xs),
    by rw [BytesWord.wordsToBytes64_length, hpL], hm⟩

public theorem slvsKraw_scr_bytes_to_v2f_split (tmpBytes : Nat) (htmp : tmpBytes ≤ 512)
    {scrPtr : BitVec 64} {scrBs : List UInt8}
    {nVars : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : tmpBytes + slvs1Align8 (4 * nVars) ≤ scrBs.length)
    (h60 : scrBs.length < 2 ^ 60) (hm : (bytes scrPtr scrBs ⋆ R) m) :
    ∃ (bTmp bRest : List UInt8) (v2fWs : List (BitVec 32)),
      bTmp.length = tmpBytes ∧
      v2fWs.length = 2 * (slvs1Align8 (4 * nVars) / 8) ∧
      bRest.length = scrBs.length - (tmpBytes + slvs1Align8 (4 * nVars)) ∧
      (bytes scrPtr bTmp ⋆ array (t := i32) (scrPtr + BitVec.ofNat 64 tmpBytes) v2fWs ⋆
        bytes (scrPtr + BitVec.ofNat 64 (tmpBytes + slvs1Align8 (4 * nVars))) bRest ⋆ R) m := by
  have _ := htmp
  have hTLe : tmpBytes ≤ scrBs.length := Nat.le_trans (Nat.le_add_right _ _) hLen
  rw [bytes_split_at scrPtr scrBs tmpBytes hTLe (by c0_grind)] at hm
  have hdropL : (scrBs.drop tmpBytes).length = scrBs.length - tmpBytes := List.length_drop
  let nvW := slvs1Align8 (4 * nVars) / 8
  have ha8 : 8 * nvW = slvs1Align8 (4 * nVars) := by
    have := slvs1Align8_div8_mul8 (4 * nVars); dsimp only [nvW]; c0_grind
  have hm1 : (bytes (scrPtr + BitVec.ofNat 64 tmpBytes) (scrBs.drop tmpBytes) ⋆
      (bytes scrPtr (scrBs.take tmpBytes) ⋆ R)) m := by fperm hm
  obtain ⟨vWs64, hv64L, _, hm2⟩ :=
    bytes_to_array64_prefix (k := nvW) (by c0_grind) (by simp; c0_grind) hm1
  rw [array64_eq_array_i32_unpack (scrPtr + BitVec.ofNat 64 tmpBytes) vWs64] at hm2
  have hptr : scrPtr + BitVec.ofNat 64 tmpBytes + BitVec.ofNat 64 (8 * nvW) =
      scrPtr + BitVec.ofNat 64 (tmpBytes + slvs1Align8 (4 * nVars)) := by
    rw [ha8, bv_add_ofNat_eq]
  rw [hptr] at hm2
  refine ⟨scrBs.take tmpBytes, (scrBs.drop tmpBytes).drop (8 * nvW), unpackU64ToU32 vWs64,
    List.length_take_of_le hTLe, by rw [unpackU64ToU32_length, hv64L],
    by rw [List.length_drop, hdropL, ha8]; c0_grind, by fperm hm2⟩

public theorem slvsKraw_scr_v2f_split_to_bytes (tmpBytes : Nat) (htmp : tmpBytes ≤ 512)
    {scrPtr : BitVec 64} {bTmp bRest : List UInt8}
    {v2fWs : List (BitVec 32)} {nVars scrLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnv : nVars ≤ slvs1MaxVars) (hbT : bTmp.length = tmpBytes)
    (hvL : v2fWs.length = 2 * (slvs1Align8 (4 * nVars) / 8))
    (hbR : bRest.length = scrLen - (tmpBytes + slvs1Align8 (4 * nVars)))
    (hLen : tmpBytes + slvs1Align8 (4 * nVars) ≤ scrLen) (h60 : scrLen < 2 ^ 60)
    (hm : (bytes scrPtr bTmp ⋆ array (t := i32) (scrPtr + BitVec.ofNat 64 tmpBytes) v2fWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (tmpBytes + slvs1Align8 (4 * nVars))) bRest ⋆ R) m) :
    ∃ scrBs' : List UInt8, scrBs'.length = scrLen ∧ (bytes scrPtr scrBs' ⋆ R) m := by
  have _ := htmp
  have ha8 := slvs1Align8_div8_mul8 (4 * nVars)
  have hnvB : slvs1Align8 (4 * nVars) / 8 < 2 ^ 56 := by
    unfold slvs1MaxVars slvs1Align8 at *; c0_grind
  obtain ⟨bV2f, hbVL, hm1⟩ := array_i32_to_bytes hvL hnvB
    (by fperm hm : (array (t := i32) (scrPtr + BitVec.ofNat 64 tmpBytes) v2fWs ⋆ _) m)
  have hptr : scrPtr + BitVec.ofNat 64 (tmpBytes + slvs1Align8 (4 * nVars)) =
      scrPtr + BitVec.ofNat 64 tmpBytes + BitVec.ofNat 64 bV2f.length := by
    rw [hbVL, bv_add_ofNat_eq]; congr 2; c0_grind
  have hm2 : (bytes (scrPtr + BitVec.ofNat 64 tmpBytes) bV2f ⋆
      bytes (scrPtr + BitVec.ofNat 64 tmpBytes + BitVec.ofNat 64 bV2f.length) bRest ⋆
      (bytes scrPtr bTmp ⋆ R)) m := by
    rw [← hptr]; fperm hm1
  have hm3 := bytes_join_at (by c0_grind) hm2
  have hm4 : (bytes scrPtr bTmp ⋆ bytes (scrPtr + BitVec.ofNat 64 bTmp.length)
      (bV2f ++ bRest) ⋆ R) m := by
    rw [hbT]; fperm hm3
  exact ⟨bTmp ++ (bV2f ++ bRest), by simp [hbT, hbVL, hbR]; c0_grind,
    bytes_join_at (by simp [hbT, hbVL, hbR]; c0_grind) hm4⟩

private theorem bytes_carve_fb64 {p : BitVec 64} {bs : List UInt8} {off n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hle : 16 * n ≤ bs.length) (h60 : bs.length < 2 ^ 60)
    (hm : (bytes (p + BitVec.ofNat 64 off) bs ⋆ R) m) :
    ∃ ws : List Fb64Word, ws.length = n ∧
      (Fb64ArrayAt (p + BitVec.ofNat 64 off) ws ⋆
        bytes (p + BitVec.ofNat 64 (off + 16 * n)) (bs.drop (16 * n)) ⋆ R) m := by
  rw [bytes_split_at _ bs (16 * n) hle (by c0_grind)] at hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm : (bytes _ (bs.take (16 * n)) ⋆ _) m)
  obtain ⟨ws, hwL, hmw⟩ := fb64ArrayAt_of_bytes n _ (bs.take (16 * n)) m1
    (List.length_take_of_le hle) (by c0_grind) hm1
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hmw, hm2⟩
  rw [bv_add_ofNat_eq] at h0; exact ⟨ws, hwL, by fperm h0⟩

private theorem fb64_join_bytes {p : BitVec 64} {ws : List Fb64Word} {bRest : List UInt8}
    {off n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hwL : ws.length = n) (h60 : 16 * n + bRest.length < 2 ^ 60)
    (hm : (Fb64ArrayAt (p + BitVec.ofNat 64 off) ws ⋆
      bytes (p + BitVec.ofNat 64 (off + 16 * n)) bRest ⋆ R) m) :
    ∃ b' : List UInt8, b'.length = 16 * n + bRest.length ∧
      (bytes (p + BitVec.ofNat 64 off) b' ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm : (Fb64ArrayAt _ ws ⋆ _) m)
  obtain ⟨b0, hb0L, hmb0⟩ := fb64ArrayAt_to_bytes _ ws m1 (by c0_grind) hm1
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hmb0, hm2⟩
  have hptr : p + BitVec.ofNat 64 (off + 16 * n) =
      p + BitVec.ofNat 64 off + BitVec.ofNat 64 b0.length := by
    rw [hb0L, hwL, bv_add_ofNat_eq]
  rw [hptr] at h0
  exact ⟨b0 ++ bRest, by simp [hb0L, hwL],
    bytes_join_at (by rw [hb0L, hwL]; c0_grind) (by fperm h0)⟩

private theorem scr_split_to_scrMem {scrPtr : BitVec 64} {P : Slvs1Problem}
    {bTmp bRest : List UInt8} {v2fWs : List (BitVec 32)} {scrLen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hbT : bTmp.length = 160)
    (hvL : v2fWs.length = 2 * (slvs1Align8 (4 * P.nVars) / 8))
    (hbR : bRest.length = scrLen - (160 + slvs1Align8 (4 * P.nVars)))
    (hNeed : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrLen)
    (h60 : scrLen < 2 ^ 60)
    (hm : (bytes scrPtr bTmp ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (160 + slvs1Align8 (4 * P.nVars))) bRest ⋆ R) m) :
    ∃ (tmps valWs resWs dWs jWs : List Fb64Word) (bTail : List UInt8),
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      bTail.length = scrLen - slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes ∧
      (Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
        bytes (scrPtr + BitVec.ofNat 64 (slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes))
          bTail ⋆ R) m := by
  have hNeedUnf : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes =
      160 + slvs1Align8 (4 * P.nVars) + 16 * P.nNodes + 16 * P.mEqs +
      (if P.resOnly then 0 else 16 * P.nNodes + 16 * P.mEqs * P.mEqs) := by
    unfold slvs1ScratchBytes slvs1TmpBytes; dsimp only; rw [← P.hflags.2.1]; split <;> c0_grind
  obtain ⟨mT, mRT, huT, hdT, hmT, hmRT⟩ := sep_iff.mp (by fperm hm : (bytes scrPtr bTmp ⋆ _) m)
  obtain ⟨tmps, htL, htm⟩ :=
    fb64ArrayAt_of_bytes 10 scrPtr bTmp mT (by rw [hbT]) (by decide) hmT
  have hm1 : (bytes (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) bRest ⋆
      (Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mT, mRT, huT, hdT, htm, hmRT⟩
    unfold slvs1OffVal slvs1TmpBytes; fperm h0
  obtain ⟨valWs, hvWsL, hm2⟩ := bytes_carve_fb64 (n := P.nNodes)
    (by rw [hbR]; rw [hNeedUnf] at hNeed; split at hNeed <;> c0_grind) (by c0_grind) hm1
  obtain ⟨resWs, hrWsL, hm3⟩ := bytes_carve_fb64 (p := scrPtr)
    (bs := bRest.drop (16 * P.nNodes)) (off := slvs1OffRes P.nVars P.nNodes) (n := P.mEqs)
    (by simp [hbR]; rw [hNeedUnf] at hNeed; split at hNeed <;> c0_grind)
    (by simp; c0_grind) (by unfold slvs1OffRes; fperm hm2)
  have hm3' : (bytes (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes))
      ((bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs)) ⋆
      (Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆ R)) m := by
    unfold slvs1OffD; fperm hm3
  by_cases hro : P.resOnly = true
  · have hOffEq : slvs1OffD P.nVars P.mEqs P.nNodes =
        slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes := by
      rw [hNeedUnf, ite_eq_left hro]; unfold slvs1OffD slvs1OffRes slvs1OffVal slvs1TmpBytes; rfl
    refine ⟨tmps, valWs, resWs, [], [], (bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs),
      ⟨htL, hvL, hvWsL, hrWsL, fun hf => absurd hro (by rw [hf]; decide)⟩,
      by simp [hbR, ← hOffEq]; unfold slvs1OffD slvs1OffRes slvs1OffVal slvs1TmpBytes; c0_grind,
      ?_⟩
    unfold Slvs1ScrMem; rw [ite_eq_left hro, ← hOffEq]; fperm hm3'
  · rw [ite_eq_right hro] at hNeedUnf
    obtain ⟨dWs, hdWsL, hm4⟩ := bytes_carve_fb64 (p := scrPtr)
      (bs := (bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs))
      (off := slvs1OffD P.nVars P.mEqs P.nNodes) (n := P.nNodes)
      (by simp [hbR]; c0_grind) (by simp; c0_grind) hm3'
    obtain ⟨jWs, hjWsL, hm5⟩ := bytes_carve_fb64 (p := scrPtr)
      (bs := ((bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs)).drop (16 * P.nNodes))
      (off := slvs1OffJ P.nVars P.mEqs P.nNodes) (n := P.mEqs * P.mEqs)
      (by simp [hbR, ← Nat.mul_assoc]; c0_grind) (by simp; c0_grind)
      (by unfold slvs1OffJ; fperm hm4)
    have hOffEnd : slvs1OffJ P.nVars P.mEqs P.nNodes + 16 * (P.mEqs * P.mEqs) =
        slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes := by
      rw [hNeedUnf]; unfold slvs1OffJ slvs1OffD slvs1OffRes slvs1OffVal slvs1TmpBytes
      rw [Nat.mul_assoc 16 P.mEqs P.mEqs]; c0_grind
    refine ⟨tmps, valWs, resWs, dWs, jWs,
      (((bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs)).drop (16 * P.nNodes)).drop
        (16 * (P.mEqs * P.mEqs)),
      ⟨htL, hvL, hvWsL, hrWsL, fun _ => ⟨hdWsL, hjWsL⟩⟩,
      by simp [hbR, hNeedUnf, Nat.mul_assoc 16 P.mEqs P.mEqs]; c0_grind, ?_⟩
    unfold Slvs1ScrMem; rw [ite_eq_right hro, ← hOffEnd]; fperm hm5

private theorem scrMem_to_bytes {scrPtr : BitVec 64} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {bTail : List UInt8} {scrLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLens : Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs)
    (hbTail : bTail.length = scrLen - slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)
    (hNeed : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrLen)
    (h60 : scrLen < 2 ^ 60)
    (hm : (Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes))
        bTail ⋆ R) m) :
    ∃ scrBs' : List UInt8, scrBs'.length = scrLen ∧ (bytes scrPtr scrBs' ⋆ R) m := by
  have hNeedUnf : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes =
      160 + slvs1Align8 (4 * P.nVars) + 16 * P.nNodes + 16 * P.mEqs +
      (if P.resOnly then 0 else 16 * P.nNodes + 16 * P.mEqs * P.mEqs) := by
    unfold slvs1ScratchBytes slvs1TmpBytes; dsimp only; rw [← P.hflags.2.1]; split <;> c0_grind
  unfold Slvs1ScrMem at hm
  obtain ⟨mT, mRT, huT, hdT, hmT, hmRT⟩ :=
    sep_iff.mp (by fperm hm : (Fb64ArrayAt scrPtr tmps ⋆ _) m)
  obtain ⟨bT, hbTL, hmbT⟩ := fb64ArrayAt_to_bytes scrPtr tmps mT (by rw [hLens.1]; decide) hmT
  have hm0 := sep_iff.mpr ⟨mT, mRT, huT, hdT, hmbT, hmRT⟩
  have hTail : ∃ bD : List UInt8,
      bD.length = scrLen - (160 + slvs1Align8 (4 * P.nVars) + 16 * P.nNodes + 16 * P.mEqs) ∧
      (bytes scrPtr bT ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
       bytes (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)) bD ⋆ R) m := by
    by_cases hro : P.resOnly = true
    · rw [ite_eq_left hro] at hm0
      have hOff : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes =
          slvs1OffD P.nVars P.mEqs P.nNodes := by
        rw [hNeedUnf, ite_eq_left hro]
        unfold slvs1OffD slvs1OffRes slvs1OffVal slvs1TmpBytes; rfl
      rw [hOff] at hm0 hbTail
      exact ⟨bTail, by rw [hbTail]; unfold slvs1OffD slvs1OffRes slvs1OffVal slvs1TmpBytes; rfl,
        by fperm hm0⟩
    · have hroF : P.resOnly = false := Bool.eq_false_iff.mpr hro
      rw [ite_eq_right hro] at hm0 hNeedUnf
      have hdL := (hLens.2.2.2.2 hroF).1; have hjL := (hLens.2.2.2.2 hroF).2
      have hOffEnd : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes =
          slvs1OffJ P.nVars P.mEqs P.nNodes + 16 * (P.mEqs * P.mEqs) := by
        rw [hNeedUnf]; unfold slvs1OffJ slvs1OffD slvs1OffRes slvs1OffVal slvs1TmpBytes
        rw [Nat.mul_assoc 16 P.mEqs P.mEqs]; c0_grind
      rw [hOffEnd] at hm0
      have hNeedM : 160 + slvs1Align8 (4 * P.nVars) + 16 * P.nNodes + 16 * P.mEqs +
          (16 * P.nNodes + 16 * (P.mEqs * P.mEqs)) ≤ scrLen := by
        rw [hNeedUnf, Nat.mul_assoc 16 P.mEqs P.mEqs] at hNeed; exact hNeed
      have hbTailM : bTail.length = scrLen - (160 + slvs1Align8 (4 * P.nVars) + 16 * P.nNodes +
          16 * P.mEqs + (16 * P.nNodes + 16 * (P.mEqs * P.mEqs))) := by
        rw [hbTail, hNeedUnf, Nat.mul_assoc 16 P.mEqs P.mEqs]
      obtain ⟨bJ, hbJL, hmJ⟩ := fb64_join_bytes (p := scrPtr) (bRest := bTail)
        (off := slvs1OffJ P.nVars P.mEqs P.nNodes) hjL (by c0_grind) (by fperm hm0)
      obtain ⟨bD, hbDL, hmD⟩ := fb64_join_bytes (p := scrPtr) (bRest := bJ)
        (off := slvs1OffD P.nVars P.mEqs P.nNodes) hdL (by c0_grind)
        (by unfold slvs1OffJ at hmJ; fperm hmJ)
      exact ⟨bD, by c0_grind, by fperm hmD⟩
  obtain ⟨bD, hbDL, hmD⟩ := hTail
  obtain ⟨bRD, hbRDL, hmRD⟩ := fb64_join_bytes hLens.2.2.2.1 (by rw [hbDL]; c0_grind)
    (by unfold slvs1OffD at hmD; fperm hmD)
  obtain ⟨bVRD, hbVRDL, hmVRD⟩ := fb64_join_bytes hLens.2.2.1 (by rw [hbRDL]; c0_grind)
    (by unfold slvs1OffRes at hmRD; fperm hmRD)
  refine slvsKraw_scr_v2f_split_to_bytes 160 (by decide) (bRest := bVRD)
    (nVars := P.nVars) (scrLen := scrLen)
    P.hnVars.2 (by rw [hbTL, hLens.1]; rfl) hLens.2.1
    (by rw [hbVRDL, hbRDL, hbDL]; rw [hNeedUnf] at hNeed; split at hNeed <;> c0_grind)
    (by rw [hNeedUnf] at hNeed; split at hNeed <;> c0_grind) h60 ?_
  unfold slvs1OffVal slvs1TmpBytes at hmVRD; fperm hmVRD

/-! ## 2. Pure Wire-Validation & Certification-Witness Assembly Lemmas -/

public theorem slvsKraw_expectedBytes_mod8_and_ge64 {fl nv me nn nc ng : Nat}
    (hne : slvs1ExpectedBytes fl nv me nn nc ng ≠ 0) :
    slvs1ValidDims fl nv me nn nc ng = true ∧
    64 ≤ slvs1ExpectedBytes fl nv me nn nc ng ∧
    slvs1ExpectedBytes fl nv me nn nc ng % 8 = 0 ∧
    slvs1ExpectedBytes fl nv me nn nc ng < 2 ^ 60 := by
  have hval : slvs1ValidDims fl nv me nn nc ng = true :=
    Classical.byContradiction fun h => by
      have hf : slvs1ValidDims fl nv me nn nc ng = false := Bool.eq_false_iff.mpr h
      unfold slvs1ExpectedBytes at hne; rw [hf] at hne; exact hne rfl
  refine ⟨hval, ?_, ?_, ?_⟩
  · unfold slvs1ExpectedBytes slvs1PayloadBytesRaw slvs1HdrBytes
    rw [ite_eq_left hval]; dsimp only; split <;> c0_grind
  · unfold slvs1ExpectedBytes slvs1PayloadBytesRaw slvs1HdrBytes slvs1Align8
    rw [ite_eq_left hval]; dsimp only
    have hm8 : 8 * me * me % 8 = 0 := by rw [Nat.mul_assoc]; exact Nat.mul_mod_right 8 _
    split <;> split <;> (try split) <;> c0_grind
  · unfold slvs1ExpectedBytes slvs1PayloadBytesRaw slvs1HdrBytes slvs1Align8
    rw [ite_eq_left hval]; dsimp only
    unfold slvs1ValidDims slvs1MaxVars slvs1MaxEqs slvs1MaxNodes slvs1MaxConsts slvs1MaxGuards
      at hval
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq] at hval
    have hngLe : ng ≤ 2048 := by
      have h1 := hval.2
      by_cases hbg : ((fl / 2) % 2 == 1) = true
      · rw [ite_eq_left hbg] at h1; simp only [decide_eq_false_iff_not] at h1; c0_grind
      · rw [ite_eq_right hbg] at h1; simp only [bne_eq_false_iff_eq] at h1; c0_grind
    have hm8 : 8 * me * me ≤ 8 * 2048 * 2048 := Nat.mul_le_mul (by c0_grind) (by c0_grind)
    split <;> split <;> (try split) <;> c0_grind

private theorem slvs1ScratchBytes_lt60 {fl nv me nn : Nat}
    (hnv : nv ≤ slvs1MaxVars) (hme : me ≤ slvs1MaxEqs) (hnn : nn ≤ slvs1MaxNodes) :
    slvs1ScratchBytes fl nv me nn < 2 ^ 60 := by
  unfold slvs1ScratchBytes slvs1TmpBytes slvs1Align8 slvs1MaxVars slvs1MaxEqs slvs1MaxNodes at *
  dsimp only
  have hmm : 16 * me * me ≤ 16 * 2048 * 2048 := Nat.mul_le_mul (by c0_grind) (by c0_grind)
  split <;> c0_grind

private theorem slvs1CheckBytesWitness_of_ne_ok {rc : BitVec 64} {inBs outBs : List UInt8}
    (hne1 : rc ≠ slvs1OkKrawczyk) (hne2 : rc ≠ slvs1OkResidual) :
    Slvs1CheckBytesWitness rc inBs outBs :=
  ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩

private theorem readU64LE_eq_bytesToWords64_getD {inBs : List UInt8} {k : Nat}
    (hk : k < (BytesWord.bytesToWords64 inBs).length) :
    BytesWord.readU64LE inBs (8 * k) = (BytesWord.bytesToWords64 inBs).getD k 0#64 := by
  have hk' : k < inBs.length / 8 := by rw [BytesWord.bytesToWords64_length] at hk; exact hk
  simp only [List.getD, BytesWord.bytesToWords64, List.getElem?_map,
    List.getElem?_range hk', Option.map_some, Option.getD_some]

public theorem ofInt64_ofBytes_eq_getD {inBs : List UInt8} {k : Nat}
    (hk : k < (BytesWord.bytesToWords64 inBs).length) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * k) inBs))) =
      (BytesWord.bytesToWords64 inBs).getD k 0#64 := by
  rw [BytesWord.ofInt64_ofBytes_take8_eq, readU64LE_eq_bytesToWords64_getD hk]

public theorem slvsKraw_ofInt32_ofBytes_eq_getU32 {inBs : List UInt8} {j : Nat}
    (hj : j / 2 < (BytesWord.bytesToWords64 inBs).length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop (4 * j) inBs))) =
      BitVec.ofNat 32 (slvs1GetU32 (BytesWord.bytesToWords64 inBs) 0 j) := by
  rw [BytesWord.ofInt32_ofBytes_take4_eq]
  have hget := (readU64LE_eq_bytesToWords64_getD hj).symm
  unfold slvs1GetU32; simp only [Nat.zero_add, hget]
  let w := BytesWord.readU64LE inBs (8 * (j / 2))
  have hb : ∀ (idx : Nat), idx < 8 →
      BytesWord.byteOf w idx = inBs.getD (8 * (j / 2) + idx) 0 := by
    intro idx hlt
    unfold w BytesWord.readU64LE
    have hbp := BytesWord.byteOf_packU64LE
      (inBs.getD (8 * (j / 2)) 0) (inBs.getD (8 * (j / 2) + 1) 0)
      (inBs.getD (8 * (j / 2) + 2) 0) (inBs.getD (8 * (j / 2) + 3) 0)
      (inBs.getD (8 * (j / 2) + 4) 0) (inBs.getD (8 * (j / 2) + 5) 0)
      (inBs.getD (8 * (j / 2) + 6) 0) (inBs.getD (8 * (j / 2) + 7) 0)
    rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7
        by c0_grind) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbp.1
    · exact hbp.2.1
    · exact hbp.2.2.1
    · exact hbp.2.2.2.1
    · exact hbp.2.2.2.2.1
    · exact hbp.2.2.2.2.2.1
    · exact hbp.2.2.2.2.2.2.1
    · exact hbp.2.2.2.2.2.2.2
  have hbLo : ∀ k : Nat, k < 4 → BytesWord.byteOf (w.setWidth 32) k = BytesWord.byteOf w k := by
    intro k hk; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [BytesWord.byteOf_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by c0_grind) with rfl | rfl | rfl | rfl <;> c0_grind
  have hbHi : ∀ k : Nat, k < 4 →
      BytesWord.byteOf ((w >>> 32).setWidth 32) k = BytesWord.byteOf w (k + 4) := by
    intro k hk; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [BytesWord.byteOf_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have hwL := w.isLt
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by c0_grind) with rfl | rfl | rfl | rfl <;> c0_grind
  rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    rw [show 4 * j = 8 * (j / 2) by c0_grind]
    have hp : BytesWord.readU32LE inBs (8 * (j / 2)) = w.setWidth 32 := by
      unfold BytesWord.readU32LE
      have h0 := hb 0 (by decide); rw [Nat.add_zero] at h0
      rw [← h0, ← hb 1 (by decide), ← hb 2 (by decide), ← hb 3 (by decide),
        ← hbLo 0 (by decide), ← hbLo 1 (by decide), ← hbLo 2 (by decide), ← hbLo 3 (by decide)]
      exact BytesWord.packU32LE_byteOf (w.setWidth 32)
    rw [hp]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod]
  · simp only [hodd, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [show 4 * j = 8 * (j / 2) + 4 by c0_grind]
    have hp : BytesWord.readU32LE inBs (8 * (j / 2) + 4) = (w >>> 32).setWidth 32 := by
      unfold BytesWord.readU32LE
      rw [show 8 * (j / 2) + 4 + 1 = 8 * (j / 2) + 5 by c0_grind,
          show 8 * (j / 2) + 4 + 2 = 8 * (j / 2) + 6 by c0_grind,
          show 8 * (j / 2) + 4 + 3 = 8 * (j / 2) + 7 by c0_grind,
          ← hb 4 (by decide), ← hb 5 (by decide), ← hb 6 (by decide), ← hb 7 (by decide),
          ← hbHi 0 (by decide), ← hbHi 1 (by decide), ← hbHi 2 (by decide), ← hbHi 3 (by decide)]
      exact BytesWord.packU32LE_byteOf ((w >>> 32).setWidth 32)
    rw [hp]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; c0_grind)]

private theorem slvs1_check_header_of_checks {ws : List (BitVec 64)}
    (h8 : 8 ≤ ws.length)
    (hMagic : slvs1GetU32 ws 0 0 = slvs1Magic)
    (hVer : slvs1GetU32 ws 0 1 = slvs1Version)
    (hRes : ws.getD 7 0#64 = 0#64)
    (hExpNe : slvs1ExpectedBytes (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 4)
      (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) ≠ 0)
    (hTotEq : (ws.getD 6 0#64).toNat = slvs1ExpectedBytes (slvs1GetU32 ws 0 2)
      (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5)
      (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7))
    (hLenEq : ws.length * 8 = slvs1ExpectedBytes (slvs1GetU32 ws 0 2)
      (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5)
      (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7))
    (hEps : slvs1F64IsNonneg (ws.getD 4 0#64) = true)
    (hKPos : (slvs1GetU32 ws 0 2 % 2 == 1) = false → slvs1F64IsPos (ws.getD 5 0#64) = true)
    (hKLt1 : slvs1F64LtOne (ws.getD 5 0#64) = true) :
    slvs1CheckHeader ws = true := by
  have hval := (slvsKraw_expectedBytes_mod8_and_ge64 hExpNe).1
  unfold slvs1ValidDims at hval
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq] at hval
  unfold slvs1CheckHeader
  rw [ite_eq_right (Nat.not_lt.mpr h8)]
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hMagic, hVer⟩, hRes⟩, by c0_grind⟩, by c0_grind⟩, by c0_grind⟩,
    by c0_grind⟩, by c0_grind⟩, ?_⟩, ⟨hExpNe, hTotEq, hLenEq⟩⟩, hEps⟩, ?_⟩, hKLt1⟩
  · by_cases hbg : (slvs1GetU32 ws 0 2 / 2) % 2 = 1
    · rw [ite_eq_left hbg]
      have h1 := hval.2; rw [ite_eq_left (beq_iff_eq.mpr hbg)] at h1
      simp only [decide_eq_false_iff_not] at h1; exact decide_eq_true (Nat.not_lt.mp h1)
    · rw [ite_eq_right hbg]
      have h1 := hval.2; rw [ite_eq_right (by intro h; exact hbg (beq_iff_eq.mp h))] at h1
      simp only [bne_eq_false_iff_eq] at h1; exact decide_eq_true h1
  · by_cases hro : slvs1GetU32 ws 0 2 % 2 = 1
    · rw [ite_eq_left hro]
    · rw [ite_eq_right hro]; exact hKPos (by simp [hro])

private theorem decode_problem_of_dag_and_vars {ws : List (BitVec 64)} {v2fWs : List (BitVec 32)}
    (hhdr : slvs1CheckHeader ws = true)
    (hvL : v2fWs.length = 2 * (slvs1Align8 (4 * slvs1GetU32 ws 0 3) / 8))
    (hNodes : (List.finRange (slvs1GetU32 ws 0 5)).all
      (fun i => slvs1CheckNodeWord ws (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 6) i.val) = true)
    (hConsts : (List.finRange (slvs1GetU32 ws 0 6)).all
      (fun k => f64BitsIsFinite (ws.getD (8 + 2 * slvs1GetU32 ws 0 5 + k.val) 0#64)) = true)
    (hEqR : (List.finRange (slvs1GetU32 ws 0 4)).all
      (fun r => decide (slvs1GetU32 ws (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6) r.val <
        slvs1GetU32 ws 0 5)) = true)
    (hGuardR : ((slvs1GetU32 ws 0 2 / 2) % 2 == 1) = true →
      (List.finRange (slvs1GetU32 ws 0 7)).all (fun g =>
        decide (slvs1GetU32 ws
          (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
            2 * (slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8) +
            slvs1GetU32 ws 0 3 + slvs1GetU32 ws 0 4 +
            (if (slvs1GetU32 ws 0 2 % 2 == 1) = true then 0
             else slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4) + slvs1GetU32 ws 0 3)
          g.val < slvs1GetU32 ws 0 5)) = true)
    (hFreeB : (List.finRange (slvs1GetU32 ws 0 4)).all (fun c =>
      decide (slvs1GetU32 ws
        (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
          slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8) c.val < slvs1GetU32 ws 0 3)) = true)
    (hFreeInj : (List.finRange (slvs1GetU32 ws 0 4)).all (fun c1 =>
      (List.finRange (slvs1GetU32 ws 0 4)).all (fun c2 =>
        decide (slvs1GetU32 ws
          (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
            slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8) c1.val =
          slvs1GetU32 ws
          (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
            slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8) c2.val → c1 = c2))) = true)
    (hBaseV : slvs1CheckPayloadBaseVecs ws (slvs1GetU32 ws 0 2 % 2 == 1)
      (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 4)
      (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
        slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8 +
        slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8) = true)
    (hGdtV : ((slvs1GetU32 ws 0 2 / 2) % 2 == 1) = true →
      (List.finRange (slvs1GetU32 ws 0 3)).all (fun k =>
        slvs1F64IsNonneg (ws.getD
          (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
            slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8 +
            slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8 +
            slvs1GetU32 ws 0 3 + slvs1GetU32 ws 0 4 +
            (if (slvs1GetU32 ws 0 2 % 2 == 1) = true then 0
             else slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4) + k.val) 0#64)) = true ∧
      (List.finRange (slvs1GetU32 ws 0 4)).all (fun c =>
        slvs1F64IsZero (ws.getD
          (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
            slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8 +
            slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8 +
            slvs1GetU32 ws 0 3 + slvs1GetU32 ws 0 4 +
            (if (slvs1GetU32 ws 0 2 % 2 == 1) = true then 0
             else slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4) +
            slvs1GetU32 ws (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
              slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8) c.val) 0#64)) = true)
    (hV2fFix : ∀ k : Nat, k < slvs1GetU32 ws 0 3 →
      (∀ c : Fin (slvs1GetU32 ws 0 4),
        slvs1GetU32 ws (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
          slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8) c.val ≠ k) →
        v2fWs.getD k 0#32 = 0xFFFFFFFF#32)
    (hV2fFree : ∀ c : Fin (slvs1GetU32 ws 0 4),
      v2fWs.getD (slvs1GetU32 ws (8 + 2 * slvs1GetU32 ws 0 5 + slvs1GetU32 ws 0 6 +
        slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8) c.val) 0#32 = BitVec.ofNat 32 c.val) :
    ∃ P : Slvs1Problem,
      Slvs1ValidInput ws P ∧ V2fMatches P v2fWs ∧
      P.flags = slvs1GetU32 ws 0 2 ∧ P.nVars = slvs1GetU32 ws 0 3 ∧
      P.mEqs = slvs1GetU32 ws 0 4 ∧ P.nNodes = slvs1GetU32 ws 0 5 ∧
      P.nConsts = slvs1GetU32 ws 0 6 ∧ P.nGuards = slvs1GetU32 ws 0 7 := by
  have hpay : slvs1CheckPayload ws (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 4)
      (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) = true := by
    unfold slvs1CheckPayload slvs1CheckPayloadCore slvs1CheckPayloadGdtVecs
    dsimp only; simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hNodes, hConsts⟩, hEqR⟩, hFreeB⟩, hFreeInj⟩, hBaseV⟩, ?_⟩
    by_cases hbg : ((slvs1GetU32 ws 0 2 / 2) % 2 == 1) = true
    · rw [ite_eq_left hbg]; simp only [Bool.and_eq_true]
      have h2m : slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8 +
          slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8 =
          2 * (slvs1Align8 (4 * slvs1GetU32 ws 0 4) / 8) := (Nat.two_mul _).symm
      have hG := hGdtV hbg
      have hGR := hGuardR hbg
      refine ⟨⟨hG.1, hG.2⟩, ?_⟩
      simpa [h2m, Nat.add_assoc] using hGR
    · rw [ite_eq_right hbg]
  have hdec : ∃ P : Slvs1Problem, decodeSlvs1Words ws = some P := by
    unfold decodeSlvs1Words; rw [dite_eq_left hhdr]; dsimp only; rw [dite_eq_left hpay]
    exact ⟨_, rfl⟩
  obtain ⟨P, hP⟩ := hdec
  have hE := validInput_extract hP
  have hFl := hE.2.2.1; have hNv := hE.2.2.2.1; have hMe := hE.2.2.2.2.1
  have hNn := hE.2.2.2.2.2.1; have hNc := hE.2.2.2.2.2.2.1; have hNg := hE.2.2.2.2.2.2.2.1
  have hFreeEq := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨P, hP, ⟨by rw [hNv]; exact hvL, fun k hfix => ?_, fun c => ?_⟩,
    hFl, hNv, hMe, hNn, hNc, hNg⟩
  · refine hV2fFix k.val (by rw [← hNv]; exact k.isLt) fun c hc => ?_
    let hc' : Fin P.mEqs := ⟨c.val, by rw [hMe]; exact c.isLt⟩
    have hf := hFreeEq hc'
    have hcv : hc'.val = c.val := rfl
    rw [hcv, hNn, hNc, hMe] at hf
    exact hfix hc' (Fin.ext (by change (P.freeIdx hc').val = k.val; rw [hf]; exact hc))
  · let hc' : Fin (slvs1GetU32 ws 0 4) := ⟨c.val, by rw [← hMe]; exact c.isLt⟩
    have hf := hFreeEq c
    have hcv : c.val = hc'.val := rfl
    rw [hcv, hNn, hNc, hMe] at hf
    rw [hf]; exact hV2fFree hc'

private theorem res_witness_of_eval_res_guard {inBs outTail : List UInt8}
    {ws outWs : List (BitVec 64)} {P : Slvs1Problem} {valWs : List Fb64Word}
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hV : Slvs1ValidInput ws P)
    (houtL : outWs.length = 6)
    (hMaxF : f64BitsIsFinite (outWs.getD 2 0#64) = true)
    (hMaxNN : 0 ≤ f64BitsToRat (outWs.getD 2 0#64))
    (hMaxLe : f64BitsToRat (outWs.getD 2 0#64) ≤ P.epsRes)
    (hDagOk : DagValIvOk P.toSlvsDag (P.boxXIv false) (fb64ListToKrawIv valWs))
    (hResBd : ∀ r : Fin P.mEqs,
      (fb64ToKrawIv (valWs.getD (P.eqRoots r).val fb64IndetWord)).absMax ≤
        f64BitsToRat (outWs.getD 2 0#64))
    (hGuard : P.boxGdt = true → ∀ g : Fin P.nGuards,
      (0 : Rat) < (fb64ListToKrawIv valWs (P.guardRoots g)).lo) :
    Slvs1CheckBytesWitness slvs1OkResidual inBs
      (BytesWord.wordsToBytes64 (outWs.set 0 slvs1OkResidual) ++ outTail) := by
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  have hDecIn : decodeSlvs1Bytes inBs = some P := by
    unfold decodeSlvs1Bytes; rw [← hInB, slvsKraw_bytesToWords64_wordsToBytes64]; exact hV
  let outWs' := outWs.set 0 slvs1OkResidual
  have hOutL' : outWs'.length = 6 := by rw [List.length_set, houtL]
  have hDecOut : decodeSlvs1OutBytes (BytesWord.wordsToBytes64 outWs' ++ outTail) =
      some { status := outWs'.getD 0 0#64, dof := (outWs'.getD 1 0#64).toNat,
             maxAbsResBits := outWs'.getD 2 0#64, kappaInfBits := outWs'.getD 3 0#64,
             certRadiusBits := outWs'.getD 4 0#64, reserved := outWs'.getD 5 0#64 } := by
    rw [decodeSlvs1OutBytes_of_words hOutL']; unfold decodeSlvs1OutWords
    rw [ite_eq_right (by rw [hOutL']; decide)]
  have hg0 : outWs'.getD 0 0#64 = slvs1OkResidual := by simp [outWs', List.getD, houtL]
  have hg2 : outWs'.getD 2 0#64 = outWs.getD 2 0#64 := by simp [outWs', List.getD, houtL]
  refine ⟨P, _, hDecIn, hDecOut, {
    statusEq := hg0
    maxResFin := by dsimp only; rw [hg2]; exact hMaxF
    maxResNonneg := by unfold Slvs1CertOut.maxAbsRes; dsimp only; rw [hg2]; exact hMaxNN
    maxResLeEps := by unfold Slvs1CertOut.maxAbsRes; dsimp only; rw [hg2]; exact hMaxLe
    hasValIv := ⟨fb64ListToKrawIv valWs, hDagOk, fun r => by
      unfold Slvs1CertOut.maxAbsRes fb64ListToKrawIv; dsimp only; rw [hg2]; exact hResBd r,
      hGuard⟩ }⟩

private theorem resWs_encl_of_res_check {P : Slvs1Problem} {valWs resWs : List Fb64Word}
    (hValOk : ValPrefixOk P false valWs P.nNodes)
    (hResEq : ∀ r : Fin P.mEqs,
      resWs.getD r.val fb64IndetWord = valWs.getD (P.eqRoots r).val fb64IndetWord) :
    ∀ k : Fin P.mEqs,
      let w := resWs.getD k.val fb64IndetWord
      w.Wf ∧ w.rad_m ≠ fb64IndetRad ∧
      ∀ (x : VecC P.nVars),
        (∀ j : Fin P.nVars, CReal.inIv (x j) (P.boxXIv false j)) →
        w.Encloses (evalDag P.toSlvsDag x (P.eqRoots k)) := by
  intro k
  have hok := hValOk (P.eqRoots k) (P.eqRoots k).isLt
  have hDag := valPrefixOk_full_to_dagValIvOk hValOk
  dsimp only; rw [hResEq k]
  refine ⟨hok.1, hok.2.1, fun x hx => ?_⟩
  have hev := (dag_iv_eval_sound P.toSlvsDag P.dagValid (P.boxXIv false)
    (fb64ListToKrawIv valWs) hDag hx).2 (P.eqRoots k)
  exact fb64_encloses_of_inIv hev

private theorem kraw_witness_of_all {inBs outTail : List UInt8}
    {ws outWs : List (BitVec 64)} {P : Slvs1Problem}
    {resValWs boxValWs resWs jWs : List Fb64Word}
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hV : Slvs1ValidInput ws P)
    (hroF : P.resOnly = false) (houtL : outWs.length = 6)
    (hMaxF : f64BitsIsFinite (outWs.getD 2 0#64) = true)
    (hMaxNN : 0 ≤ f64BitsToRat (outWs.getD 2 0#64))
    (hMaxLe : f64BitsToRat (outWs.getD 2 0#64) ≤ P.epsRes)
    (hResDagOk : DagValIvOk P.toSlvsDag (P.boxXIv false) (fb64ListToKrawIv resValWs))
    (hResBd : ∀ r : Fin P.mEqs,
      (fb64ToKrawIv (resValWs.getD (P.eqRoots r).val fb64IndetWord)).absMax ≤
        f64BitsToRat (outWs.getD 2 0#64))
    (hBoxStrict : DagStrictValIvOk P.toSlvsDag (P.boxXIv true) (fb64ListToKrawIv boxValWs))
    (hGuards : P.boxGdt = true → ∀ g : Fin P.nGuards,
      (0 : Rat) < (fb64ListToKrawIv boxValWs (P.guardRoots g)).lo)
    (slopeIv : Fin P.nNodes → Fin P.mEqs → KrawIv)
    (hSlopeOk : DagSlopeIvOk P.toSlvsDag P.freeIdx (fb64ListToKrawIv boxValWs) slopeIv)
    (hSlopeEq : ∀ row col : Fin P.mEqs,
      slopeIv (P.eqRoots row) col =
        fb64ToKrawIv (jWs.getD (row.val * P.mEqs + col.val) fb64IndetWord))
    (hKF : f64BitsIsFinite (outWs.getD 3 0#64) = true)
    (hKNN : 0 ≤ f64BitsToRat (outWs.getD 3 0#64))
    (hKLe : f64BitsToRat (outWs.getD 3 0#64) ≤ P.kappaMax)
    (hRF : f64BitsIsFinite (outWs.getD 4 0#64) = true)
    (hRGe : ∀ row : Fin P.mEqs, P.boxRad row ≤ f64BitsToRat (outWs.getD 4 0#64))
    (hRows : ∀ row : Fin P.mEqs,
      KrawRowWitness P resWs jWs row (f64BitsToRat (outWs.getD 3 0#64))) :
    let outWs' := (outWs.set 0 slvs1OkKrawczyk).set 1 (BitVec.ofNat 64 (P.nVars - P.mEqs))
    Slvs1CheckBytesWitness slvs1OkKrawczyk inBs
      (BytesWord.wordsToBytes64 outWs' ++ outTail) := by
  intro outWs'
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  have hDecIn : decodeSlvs1Bytes inBs = some P := by
    unfold decodeSlvs1Bytes; rw [← hInB, slvsKraw_bytesToWords64_wordsToBytes64]; exact hV
  have hOutL' : outWs'.length = 6 := by simp [outWs', houtL]
  have hDecOut : decodeSlvs1OutBytes (BytesWord.wordsToBytes64 outWs' ++ outTail) =
      some { status := outWs'.getD 0 0#64, dof := (outWs'.getD 1 0#64).toNat,
             maxAbsResBits := outWs'.getD 2 0#64, kappaInfBits := outWs'.getD 3 0#64,
             certRadiusBits := outWs'.getD 4 0#64, reserved := outWs'.getD 5 0#64 } := by
    rw [decodeSlvs1OutBytes_of_words hOutL']; unfold decodeSlvs1OutWords
    rw [ite_eq_right (by rw [hOutL']; decide)]
  have hg0 : outWs'.getD 0 0#64 = slvs1OkKrawczyk := by simp [outWs', List.getD, houtL]
  have hg1 : outWs'.getD 1 0#64 = BitVec.ofNat 64 (P.nVars - P.mEqs) := by
    simp [outWs', List.getD, houtL]
  have hg2 : outWs'.getD 2 0#64 = outWs.getD 2 0#64 := by simp [outWs', List.getD, houtL]
  have hg3 : outWs'.getD 3 0#64 = outWs.getD 3 0#64 := by simp [outWs', List.getD, houtL]
  have hg4 : outWs'.getD 4 0#64 = outWs.getD 4 0#64 := by simp [outWs', List.getD, houtL]
  have hnv := P.hnVars; unfold slvs1MaxVars at hnv
  have hDof : (outWs'.getD 1 0#64).toNat = P.nVars - P.mEqs := by
    rw [hg1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind)]
  let wIvFn : Fin P.mEqs → KrawIv := fun row => Classical.choose (hRows row)
  let eIvFn : Fin P.mEqs → Fin P.mEqs → KrawIv :=
    fun row => Classical.choose (Classical.choose_spec (hRows row))
  have hRowSpec : ∀ row : Fin P.mEqs,
      (∀ (x : VecC P.nVars), (∀ k : Fin P.nVars, CReal.inIv (x k) (P.boxXIv false k)) →
        CReal.inIv
          (finSumC fun k => CReal.ofRat (P.rMat row k) * evalDag P.toSlvsDag x (P.eqRoots k))
          (wIvFn row)) ∧
      (∀ (M : MatC P.mEqs P.mEqs),
        (∀ r c : Fin P.mEqs,
          CReal.inIv (M r c) (fb64ToKrawIv (jWs.getD (r.val * P.mEqs + c.val) fb64IndetWord))) →
        ∀ col : Fin P.mEqs,
          CReal.inIv
            ((if row = col then (1 : CReal) else 0) -
              finSumC fun k => CReal.ofRat (P.rMat row k) * M k col)
            (eIvFn row col)) ∧
      finSumRat (fun col => (eIvFn row col).absMax) ≤ f64BitsToRat (outWs.getD 3 0#64) ∧
      (wIvFn row).hi + finSumRat (fun col => (eIvFn row col).absMax * P.boxRad col) ≤ P.boxRad row ∧
      -(wIvFn row).lo + finSumRat (fun col => (eIvFn row col).absMax * P.boxRad col) ≤
        P.boxRad row :=
    fun row => by
      have hs := Classical.choose_spec (Classical.choose_spec (hRows row))
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  refine ⟨P, _, hDecIn, hDecOut,
    ⟨{ resValIv := fb64ListToKrawIv resValWs
       boxValIv := fb64ListToKrawIv boxValWs
       slopeIv := slopeIv
       wIv := wIvFn
       eIv := eIvFn },
     { notResOnly := hroF
       statusEq := hg0
       dofEq := hDof
       maxResFin := by dsimp only; rw [hg2]; exact hMaxF
       maxResNonneg := by unfold Slvs1CertOut.maxAbsRes; dsimp only; rw [hg2]; exact hMaxNN
       maxResLeEps := by unfold Slvs1CertOut.maxAbsRes; dsimp only; rw [hg2]; exact hMaxLe
       kappaFin := by dsimp only; rw [hg3]; exact hKF
       kappaNonneg := by unfold Slvs1CertOut.kappaInf; dsimp only; rw [hg3]; exact hKNN
       kappaLeMax := by unfold Slvs1CertOut.kappaInf; dsimp only; rw [hg3]; exact hKLe
       kappaLtOne := by
         unfold Slvs1CertOut.kappaInf; dsimp only; rw [hg3]
         have hlt := P.hkappaMax.2.2; grind
       certRadFin := by dsimp only; rw [hg4]; exact hRF
       certRadGe := fun r => by unfold Slvs1CertOut.certRadius; dsimp only; rw [hg4]; exact hRGe r
       resValOk := hResDagOk
       resBound := fun r => by
         unfold Slvs1CertOut.maxAbsRes fb64ListToKrawIv; dsimp only; rw [hg2]; exact hResBd r
       boxValOk := hBoxStrict
       guardsPos := hGuards
       slopeOk := hSlopeOk
       wEncl := fun x hx row => (hRowSpec row).1 x hx
       eEncl := fun M hM row col => (hRowSpec row).2.1 M
         (fun r c => by rw [← hSlopeEq r c]; exact hM r c) col
       rowKappaLe := fun row => by
         unfold Slvs1CertOut.kappaInf; dsimp only; rw [hg3]; exact (hRowSpec row).2.2.1
       krawHi := fun row => (hRowSpec row).2.2.2.1
       krawLo := fun row => (hRowSpec row).2.2.2.2 }⟩⟩

private theorem slvs1_guards_vacuous_of_zero {P : Slvs1Problem} {valWs : List Fb64Word}
    (h0 : P.nGuards = 0) : P.boxGdt = true →
      ∀ g : Fin P.nGuards, (0 : Rat) < (fb64ListToKrawIv valWs (P.guardRoots g)).lo :=
  fun _ g => absurd (Nat.lt_of_lt_of_eq g.isLt h0) (Nat.not_lt_zero _)

private theorem slvs1_guards_vacuous_of_false {P : Slvs1Problem} {valWs : List Fb64Word}
    (hbgF : P.boxGdt = false) : P.boxGdt = true →
      ∀ g : Fin P.nGuards, (0 : Rat) < (fb64ListToKrawIv valWs (P.guardRoots g)).lo :=
  fun hbgT => absurd hbgT (by rw [hbgF]; decide)

private theorem f64_isFinite_of_lt {u : BitVec 64}
    (hlt : (u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat) : f64BitsIsFinite u = true := by
  unfold f64BitsIsFinite f64ExpBits; exact decide_eq_true hlt

private theorem slvs1_isNonneg_of_bits {u : BitVec 64}
    (hfin : (u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat)
    (hnn : (u &&& 0x7FFFFFFFFFFFFFFF#64 = 0#64) ∨ (u >>> 63 = 0#64)) :
    slvs1F64IsNonneg u = true := by
  unfold slvs1F64IsNonneg
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨f64_isFinite_of_lt hfin, hnn⟩

private theorem slvs1_isPos_of_bits {u : BitVec 64}
    (hfin : (u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat)
    (hsgn : u >>> 63 = 0#64) (hne : u ≠ 0#64) : slvs1F64IsPos u = true := by
  unfold slvs1F64IsPos
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  exact ⟨⟨f64_isFinite_of_lt hfin, hsgn⟩, hne⟩

private theorem slvs1_ltOne_of_bits {u : BitVec 64}
    (hnn : slvs1F64IsNonneg u = true)
    (hsmall : (u &&& 0x7FFFFFFFFFFFFFFF#64 = 0#64) ∨
      u.toNat < (0x3FF0000000000000#64 : BitVec 64).toNat) :
    slvs1F64LtOne u = true := by
  unfold slvs1F64LtOne slvs1F64IsZero
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨hnn, hsmall.elim Or.inl fun hlt => Or.inr (BitVec.lt_def.mpr hlt)⟩

public theorem slvsKraw_validDims_of_expNe {fl nv me nn nc ng : Nat}
    (hne : slvs1ExpectedBytes fl nv me nn nc ng ≠ 0) :
    fl < 4 ∧ 1 ≤ nv ∧ nv ≤ slvs1MaxVars ∧ 1 ≤ me ∧ me ≤ slvs1MaxEqs ∧ me ≤ nv ∧
    1 ≤ nn ∧ nn ≤ slvs1MaxNodes ∧ nc ≤ slvs1MaxConsts := by
  have hval := (slvsKraw_expectedBytes_mod8_and_ge64 hne).1
  unfold slvs1ValidDims at hval
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq] at hval
  c0_grind

public theorem out_set0_to_bytes {inPtr scrPtr outPtr : BitVec 64}
    {inBs scrBs outBs : List UInt8} {ws outWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m' : Mem 64} (rc : BitVec 64)
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hIn60 : inBs.length < 2 ^ 60)
    (houtL : outWs.length = 6) (hOut48 : 48 ≤ outBs.length) (hOut60 : outBs.length < 2 ^ 60)
    (hm : (array64 inPtr ws ⋆ bytes scrPtr scrBs ⋆
      array64 outPtr (outWs.set 0 rc) ⋆ bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R) m') :
    let outBs' := BytesWord.wordsToBytes64 (outWs.set 0 rc) ++ outBs.drop 48
    outBs'.length = outBs.length ∧
    (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆ bytes outPtr outBs' ⋆ R) m' := by
  have hwsL : 8 * ws.length = inBs.length := by
    have := congrArg List.length hInB; rw [BytesWord.wordsToBytes64_length] at this; exact this
  have hOutL' : (outWs.set 0 rc).length = 6 := by rw [List.length_set, houtL]
  have hm1 : (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆ array64 outPtr (outWs.set 0 rc) ⋆
      bytes (outPtr + BitVec.ofNat 64 (8 * (outWs.set 0 rc).length)) (outBs.drop 48) ⋆ R) m' := by
    rw [BytesWord.array64_eq_bytes_wordsToBytes64 inPtr ws (by c0_grind), hInB] at hm
    rw [hOutL']; fperm hm
  have hm2 := array64_prefix_to_bytes (by rw [hOutL']; simp; c0_grind)
    (by fperm hm1 : (array64 outPtr (outWs.set 0 rc) ⋆
      bytes (outPtr + BitVec.ofNat 64 (8 * (outWs.set 0 rc).length)) (outBs.drop 48) ⋆ _) m')
  exact ⟨by simp [BytesWord.wordsToBytes64_length, hOutL']; c0_grind, by fperm hm2⟩

public theorem out_set01_to_bytes {inPtr scrPtr outPtr : BitVec 64}
    {inBs scrBs outBs : List UInt8} {ws outWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m' : Mem 64} (rc dof : BitVec 64)
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hIn60 : inBs.length < 2 ^ 60)
    (houtL : outWs.length = 6) (hOut48 : 48 ≤ outBs.length) (hOut60 : outBs.length < 2 ^ 60)
    (hm : (array64 inPtr ws ⋆ bytes scrPtr scrBs ⋆
      array64 outPtr ((outWs.set 0 rc).set 1 dof) ⋆
      bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R) m') :
    let outBs' := BytesWord.wordsToBytes64 ((outWs.set 0 rc).set 1 dof) ++ outBs.drop 48
    outBs'.length = outBs.length ∧
    (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆ bytes outPtr outBs' ⋆ R) m' := by
  have hwsL : 8 * ws.length = inBs.length := by
    have := congrArg List.length hInB; rw [BytesWord.wordsToBytes64_length] at this; exact this
  have hOutL' : ((outWs.set 0 rc).set 1 dof).length = 6 := by simp [houtL]
  have hm1 : (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆
      array64 outPtr ((outWs.set 0 rc).set 1 dof) ⋆
      bytes (outPtr + BitVec.ofNat 64 (8 * ((outWs.set 0 rc).set 1 dof).length))
        (outBs.drop 48) ⋆ R) m' := by
    rw [BytesWord.array64_eq_bytes_wordsToBytes64 inPtr ws (by c0_grind), hInB] at hm
    rw [hOutL']; fperm hm
  have hm2 := array64_prefix_to_bytes (by rw [hOutL']; simp; c0_grind)
    (by fperm hm1 : (array64 outPtr ((outWs.set 0 rc).set 1 dof) ⋆
      bytes (outPtr + BitVec.ofNat 64 (8 * ((outWs.set 0 rc).set 1 dof).length))
        (outBs.drop 48) ⋆ _) m')
  exact ⟨by simp [BytesWord.wordsToBytes64_length, hOutL']; c0_grind, by fperm hm2⟩

private theorem wp_group0_seq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (Inv : Mem 64 → Prop)
    (hcont : ∀ m', Inv m' → wp Γ Q X cont m')
    (hentry : ∀ J : Cont [], (∀ m', Inv m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) entry) m :=
  wp_join_state0 (α := Unit) (Inv := fun _ m' => Inv m')
    (fun _ _ m' h => hcont m' h) (fun J hJ => hentry J fun m' h => hJ () m' h)

private theorem slvs1_f64_isNonneg_false_of_not_lt {u : BitVec 64}
    (h : ¬(u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat) :
    slvs1F64IsNonneg u = false := by
  unfold slvs1F64IsNonneg f64BitsIsFinite f64ExpBits
  have h' : ¬(u >>> 52 &&& 2047#64).toNat < 2047 := h
  rw [decide_eq_false h']; rfl

private theorem slvs1_f64_isNonneg_false_of_neg {u : BitVec 64}
    (hz : u &&& 0x7FFFFFFFFFFFFFFF#64 ≠ 0#64) (hs : u >>> 63 ≠ 0#64) :
    slvs1F64IsNonneg u = false := by
  unfold slvs1F64IsNonneg
  simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact Or.inr ⟨hz, hs⟩

private theorem slvs1_f64_isPos_false_of_not_lt {u : BitVec 64}
    (h : ¬(u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat) :
    slvs1F64IsPos u = false := by
  unfold slvs1F64IsPos f64BitsIsFinite f64ExpBits
  have h' : ¬(u >>> 52 &&& 2047#64).toNat < 2047 := h
  rw [decide_eq_false h']; rfl

private theorem slvs1_f64_isPos_false_of_neg {u : BitVec 64} (hs : u >>> 63 ≠ 0#64) :
    slvs1F64IsPos u = false := by
  unfold slvs1F64IsPos
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact Or.inl (Or.inr hs)

private theorem slvs1_f64_isPos_false_of_zero {u : BitVec 64} (hz : u = 0#64) :
    slvs1F64IsPos u = false := by
  unfold slvs1F64IsPos; rw [hz]; decide

private theorem slvs1_f64_ltOne_false_of_not_nn {u : BitVec 64} (h : slvs1F64IsNonneg u = false) :
    slvs1F64LtOne u = false := by
  unfold slvs1F64LtOne; rw [h]; rfl

private theorem slvs1_f64_ltOne_false_of_ge {u : BitVec 64}
    (hz : u &&& 0x7FFFFFFFFFFFFFFF#64 ≠ 0#64)
    (hge : ¬u.toNat < (0x3FF0000000000000#64 : BitVec 64).toNat) :
    slvs1F64LtOne u = false := by
  unfold slvs1F64LtOne slvs1F64IsZero
  simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, BitVec.lt_def]
  exact Or.inr ⟨hz, hge⟩

private theorem scrMem_err_ret_Q {inPtr scrPtr outPtr : BitVec 64}
    {inBs scrBs outBs bTail : List UInt8} {ws outWs : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]} (rc : BitVec 64)
    (hQ : ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
      scrBs'.length = scrBs.length → outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
      Slvs1CheckBytesWitness rc inBs outBs' → Q (rc, ()) m')
    (hNe1 : rc ≠ slvs1OkKrawczyk) (hNe2 : rc ≠ slvs1OkResidual)
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hIn60 : inBs.length < 2 ^ 60)
    (hScr60 : scrBs.length < 2 ^ 60) (hOut48 : 48 ≤ outBs.length) (hOut60 : outBs.length < 2 ^ 60)
    (houtL : outWs.length = 6) (hLens : Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs)
    (hNeed : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrBs.length)
    (hbTail : bTail.length = scrBs.length - slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)) bTail ⋆
      array64 outPtr (outWs.set 0 rc) ⋆ bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R) m') :
    Q (rc, ()) m' := by
  obtain ⟨scrBs', hScrL', hm1⟩ := scrMem_to_bytes hLens hbTail hNeed hScr60
    (by fperm hm : (Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes))
        bTail ⋆ _) m')
  obtain ⟨hOutL', hm2⟩ := out_set0_to_bytes rc hInB hIn60 houtL hOut48 hOut60
    (by fperm hm1 : (array64 inPtr ws ⋆ bytes scrPtr scrBs' ⋆
      array64 outPtr (outWs.set 0 rc) ⋆ bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R) m')
  exact hQ rc scrBs' _ m' hScrL' hOutL' hm2 (slvs1CheckBytesWitness_of_ne_ok hNe1 hNe2)

private theorem wp_wr_u64_err_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr : BitVec 64} {outWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (rc : BitVec 64) (houtL : outWs.length = 6)
    (hm : (array64 outPtr outWs ⋆ R) m)
    (hcont : ∀ m', (array64 outPtr (outWs.set 0 rc) ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var rc, ())) Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var outPtr, Arg.imm 0, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.mul i64, (Arg.imm 0, Arg.imm 8, ())⟩ fun p1 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p1.fst, ())⟩ fun p =>
      Expr.store (Arg.var (t := i64) rc) (Arg.var p.fst) (Expr.jump Js.fst ())) m := by
  sym =>
    fsteps
    tactic =>
      rename_i mE pk hpk _ hmE; rw [hpk] at hmE; exact hmE

private theorem wp_wr_u64_err_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr : BitVec 64} {outWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (rc : BitVec 64) (houtL : outWs.length = 6)
    (hm : (array64 outPtr outWs ⋆ R) m)
    (hcont : ∀ m', (array64 outPtr (outWs.set 0 rc) ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm rc, ())) Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var outPtr, Arg.imm 0, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.mul i64, (Arg.imm 0, Arg.imm 8, ())⟩ fun p1 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p1.fst, ())⟩ fun p =>
      Expr.store (Arg.imm (t := i64) rc) (Arg.var p.fst) (Expr.jump Js.fst ())) m := by
  sym =>
    fsteps
    tactic =>
      rename_i mE pk hpk _ hmE; rw [hpk] at hmE; exact hmE

private theorem wp_wr_u64_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr : BitVec 64} {outWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {cont : Expr Val Cont [i64]} (idx : Nat) (val : BitVec 64)
    (houtL : outWs.length = 6) (hidx : idx < 6)
    (hm : (array64 outPtr outWs ⋆ R) m)
    (hcont : ∀ m', (array64 outPtr (outWs.set idx val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var outPtr, Arg.imm (BitVec.ofNat 64 (8 * idx)), ())⟩ fun p =>
      Expr.let_ ⟨OpCode.mul i64, (Arg.imm 0, Arg.imm 8, ())⟩ fun p1 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p1.fst, ())⟩ fun p =>
      Expr.store (Arg.imm (t := i64) val) (Arg.var p.fst) (Expr.jump Js.fst ())) m := by
  refine wp_group0_seq (fun m' => (array64 outPtr (outWs.set idx val) ⋆ R) m') hcont
    (fun J hJ => ?_)
  rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 by c0_grind) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (sym => fsteps_nogrp; tactic => rename_i m' pk hpk _ hmS; rw [hpk] at hmS; exact hmS)

private theorem wp_opt_check_guards {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inPtr scrPtr outPtr boxGdtBV ngBV rcPrev : BitVec 64}
    {inBs scrBs outBs bTail : List UInt8} {ws outWs : List (BitVec 64)}
    {P : Slvs1Problem} {useBoxRad : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {cont : Expr Val Cont [i64]}
    (hChkGuard : Γ.Has "slvs1_check_guards" slvs1CheckGuardsSpec)
    (hQ : ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
      scrBs'.length = scrBs.length → outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
      Slvs1CheckBytesWitness rc inBs outBs' → Q (rc, ()) m')
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hIn60 : inBs.length < 2 ^ 60)
    (hScr60 : scrBs.length < 2 ^ 60) (hOut48 : 48 ≤ outBs.length) (hOut60 : outBs.length < 2 ^ 60)
    (houtL : outWs.length = 6) (hV : Slvs1ValidInput ws P)
    (hLens : Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs)
    (hNeed : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrBs.length)
    (hbTail : bTail.length = scrBs.length - slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)
    (hValOk : ValPrefixOk P useBoxRad valWs P.nNodes)
    (hBgEq : boxGdtBV = if P.boxGdt = true then 1#64 else 0#64)
    (hNgEq : ngBV.toNat = P.nGuards) (hRc0 : rcPrev = 0#64)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      array64 outPtr outWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)) bTail ⋆
      bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R) m)
    (hcont : (P.boxGdt = true →
      ∀ g : Fin P.nGuards, (0 : Rat) < (fb64ListToKrawIv valWs (P.guardRoots g)).lo) →
      wp Γ Q X cont m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.cmp .ne i64 Ty.bool (by decide), (Arg.var boxGdtBV, Arg.imm 0, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ ⟨OpCode.cmp .ugt i64 Ty.bool (by decide), (Arg.var ngBV, Arg.imm 0, ())⟩ fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64, i64]) (bs := [i64]) "slvs1_check_guards"
            (Arg.var inPtr, Arg.var scrPtr, ()) fun p =>
            Expr.let_ ⟨OpCode.cmp .ne i64 Ty.bool (by decide), (Arg.var p.fst, Arg.imm 0, ())⟩
              fun p1 =>
            Expr.jnz (Arg.var p1.fst)
              (Expr.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var outPtr, Arg.imm 0, ())⟩ fun p2 =>
                Expr.let_ ⟨OpCode.mul i64, (Arg.imm 0, Arg.imm 8, ())⟩ fun p3 =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var p2.fst, Arg.var p3.fst, ())⟩ fun p4 =>
                Expr.store (Arg.var (t := i64) p.fst) (Arg.var p4.fst) (Expr.jump Js.fst ()))
              (Expr.jump Js.fst (Arg.var p.fst, ())))
          (Expr.jump Js.fst (Arg.var rcPrev, ())))
        (Expr.jump Js.fst (Arg.var rcPrev, ()))) m := by
  refine wp_join_state_pure (ts := [i64]) (α := Unit) (fun _ => (0#64, ()))
    (fun _ => P.boxGdt = true →
      ∀ g : Fin P.nGuards, (0 : Rat) < (fb64ListToKrawIv valWs (P.guardRoots g)).lo)
    (fun _ _ hG => hcont hG) (fun Jg hJg => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hbgT : P.boxGdt = true := by
          have hne : boxGdtBV ≠ 0#64 := by assumption
          rw [hBgEq] at hne; exact bool_of_flagBV_ne hne
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hChkGuard _ m _ X ⟨ws, P, useBoxRad, tmps, valWs, resWs, dWs, jWs, v2fWs, _,
          by fperm hm, hV, hLens, hbgT, hValOk, fun rcG hNe1G hNe2G hGOk => ?_⟩
      fsteps_nogrp
      · tactic =>
          exact wp_wr_u64_err_var rcG houtL (by fperm hm) fun mE hmE =>
            scrMem_err_ret_Q rcG hQ hNe1G hNe2G hInB hIn60 hScr60 hOut48 hOut60 houtL hLens hNeed
              hbTail (by fperm hmE)
      · tactic => rw [hc]; exact hJg () fun _ => hGOk hc
    · tactic =>
        have hNg0 : P.nGuards = 0 := by
          have hle : ¬0 < ngBV.toNat := hc
          rw [hNgEq] at hle; exact Nat.eq_zero_of_not_pos hle
        rw [hRc0]; exact hJg () (slvs1_guards_vacuous_of_zero hNg0)
    · tactic =>
        have hbgF : P.boxGdt = false := by
          rw [hBgEq] at hc; exact bool_of_flagBV_eq hc
        rw [hRc0]; exact hJg () (slvs1_guards_vacuous_of_false hbgF)

private theorem slvsKraw_wp_f64_is_nonneg_bool {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (u : BitVec 64) (J : Cont [Ty.bool]) (hJ : J (slvs1F64IsNonneg u, ()) m) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.lshr i64, (Arg.var u, Arg.imm 52, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.and i64, (Arg.var p.fst, Arg.imm 2047, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool (by decide),
        (Arg.var p.fst, Arg.imm 2047, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.group (sig := [[Ty.bool]])
          (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.fst, ())) Blocks.nil) fun Js =>
          Expr.let_ ⟨OpCode.and i64, (Arg.var u, Arg.imm 9223372036854775807, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.cmp .eq i64 Ty.bool (by decide),
            (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
            (Expr.let_ ⟨OpCode.lshr i64, (Arg.var u, Arg.imm 63, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.cmp .eq i64 Ty.bool (by decide),
              (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
              (Expr.jump Js.fst (Arg.imm false, ()))))
        (Expr.jump J (Arg.imm false, ()))) m := by
  sym =>
    fsteps
    · tactic => rw [slvs1_isNonneg_of_bits (by assumption) (Or.inl (by assumption))] at hJ; exact hJ
    · tactic => rw [slvs1_isNonneg_of_bits (by assumption) (Or.inr (by assumption))] at hJ; exact hJ
    · tactic => rw [slvs1_f64_isNonneg_false_of_neg (by assumption) (by assumption)] at hJ; exact hJ
    · tactic => rw [slvs1_f64_isNonneg_false_of_not_lt hc] at hJ; exact hJ

private theorem slvsKraw_wp_f64_is_pos_bool {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (u : BitVec 64) (J : Cont [Ty.bool]) (hJ : J (slvs1F64IsPos u, ()) m) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.lshr i64, (Arg.var u, Arg.imm 52, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.and i64, (Arg.var p.fst, Arg.imm 2047, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool (by decide),
        (Arg.var p.fst, Arg.imm 2047, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.group (sig := [[Ty.bool]])
          (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.fst, ())) Blocks.nil) fun Js =>
          Expr.let_ ⟨OpCode.lshr i64, (Arg.var u, Arg.imm 63, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.cmp .eq i64 Ty.bool (by decide),
            (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ ⟨OpCode.cmp .ne i64 Ty.bool (by decide),
              (Arg.var u, Arg.imm 0, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
              (Expr.jump Js.fst (Arg.imm false, ())))
            (Expr.jump Js.fst (Arg.imm false, ())))
        (Expr.jump J (Arg.imm false, ()))) m := by
  sym =>
    fsteps
    · tactic =>
        rw [slvs1_isPos_of_bits (by assumption) (by assumption) (by assumption)] at hJ; exact hJ
    · tactic => rw [slvs1_f64_isPos_false_of_zero (by assumption)] at hJ; exact hJ
    · tactic => rw [slvs1_f64_isPos_false_of_neg (by assumption)] at hJ; exact hJ
    · tactic => rw [slvs1_f64_isPos_false_of_not_lt hc] at hJ; exact hJ

private theorem slvsKraw_wp_f64_lt_one_bool {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (u : BitVec 64) (J : Cont [Ty.bool]) (hJ : J (slvs1F64LtOne u, ()) m) :
    wp Γ Q X
      (Expr.group (sig := [[Ty.bool]])
        (fun _ => Blocks.cons (fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ ⟨OpCode.and i64, (Arg.var u, Arg.imm 9223372036854775807, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.cmp .eq i64 Ty.bool (by decide),
              (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.jump J (Arg.imm true, ()))
              (Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool (by decide),
                (Arg.var u, Arg.imm 4607182418800017408, ())⟩ fun p =>
              Expr.jump J (Arg.var p.fst, ())))
            (Expr.jump J (Arg.imm false, ()))) Blocks.nil)
        fun Js =>
          Expr.let_ ⟨OpCode.lshr i64, (Arg.var u, Arg.imm 52, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.and i64, (Arg.var p.fst, Arg.imm 2047, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool (by decide),
            (Arg.var p.fst, Arg.imm 2047, ())⟩ fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.group (sig := [[Ty.bool]])
              (fun _ => Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
              fun Js =>
              Expr.let_ ⟨OpCode.and i64, (Arg.var u, Arg.imm 9223372036854775807, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.cmp .eq i64 Ty.bool (by decide),
                (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
              Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
                (Expr.let_ ⟨OpCode.lshr i64, (Arg.var u, Arg.imm 63, ())⟩ fun p =>
                Expr.let_ ⟨OpCode.cmp .eq i64 Ty.bool (by decide),
                  (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
                Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
                  (Expr.jump Js.fst (Arg.imm false, ()))))
            (Expr.jump Js.fst (Arg.imm false, ()))) m := by
  refine wp_join1_pure (t := Ty.bool) (slvs1F64IsNonneg u) ?_
    (fun Jnn hJnn => slvsKraw_wp_f64_is_nonneg_bool u Jnn hJnn)
  intro _
  sym =>
    fsteps
    · tactic => rw [slvs1_ltOne_of_bits (by assumption) (Or.inl hc)] at hJ; exact hJ
    · tactic =>
        have hnn : slvs1F64IsNonneg u = true := by assumption
        by_cases hlt : u.toNat < (0x3FF0000000000000#64).toNat
        · have hu : u.ult 4607182418800017408 = true := by
            rw [BitVec.ult]; exact decide_eq_true hlt
          rw [slvs1_ltOne_of_bits hnn (Or.inr hlt)] at hJ; rw [hu]; exact hJ
        · have hu : u.ult 4607182418800017408 = false := by
            rw [BitVec.ult]; exact decide_eq_false hlt
          rw [slvs1_f64_ltOne_false_of_ge hc hlt] at hJ; rw [hu]; exact hJ
    · tactic => rw [slvs1_f64_ltOne_false_of_not_nn hc] at hJ; exact hJ

/-! ## 3. `slvs1_check_krawczyk_iv64_wp` (fn 33) -/

private theorem slvs1ScratchBytes_ge_v2f {fl nv me nn scrLen : Nat}
    (h : slvs1ScratchBytes fl nv me nn ≤ scrLen) :
    160 + slvs1Align8 (4 * nv) ≤ scrLen := by
  unfold slvs1ScratchBytes slvs1TmpBytes at h; dsimp only at h
  split at h <;> c0_grind

private theorem ret_bad_wire_of_outInit {Q : Post [i64]} {inPtr scrPtr outPtr : BitVec 64}
    {inBs scrBs outBs : List UInt8} {outWsInit : List (BitVec 64)} {R : Mem 64 → Prop}
    {mOutInit : Mem 64}
    (hOutInitL : outWsInit.length = 6) (hOut48 : 48 ≤ outBs.length)
    (hOut60 : outBs.length < 2 ^ 60)
    (hmOutI : (array64 outPtr outWsInit ⋆ bytes (outPtr + 48#64) (outBs.drop 48) ⋆
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆ R)) mOutInit)
    (hQ : ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
      scrBs'.length = scrBs.length → outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
      Slvs1CheckBytesWitness rc inBs outBs' → Q (rc, ()) m') :
    Q (3#64, ()) mOutInit := by
  have hmB := array64_prefix_to_bytes (by rw [hOutInitL]; simp; c0_grind)
    (by rw [hOutInitL]; fperm hmOutI : (array64 outPtr outWsInit ⋆
      bytes (outPtr + BitVec.ofNat 64 (8 * outWsInit.length)) (outBs.drop 48) ⋆ _) _)
  exact hQ 3#64 scrBs (BytesWord.wordsToBytes64 outWsInit ++ outBs.drop 48) mOutInit rfl
    (by rw [List.length_append, BytesWord.wordsToBytes64_length, hOutInitL, List.length_drop]
        c0_grind)
    (by fperm hmB) (slvs1CheckBytesWitness_of_ne_ok (by decide) (by decide))

private theorem wp_scrMem_err_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inPtr scrPtr outPtr : BitVec 64} {inBs scrBs outBs bTail : List UInt8}
    {ws outWs : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} (rc : BitVec 64)
    (hQ : ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
      scrBs'.length = scrBs.length → outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
      Slvs1CheckBytesWitness rc inBs outBs' → Q (rc, ()) m')
    (hNe1 : rc ≠ slvs1OkKrawczyk) (hNe2 : rc ≠ slvs1OkResidual)
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hIn60 : inBs.length < 2 ^ 60)
    (hScr60 : scrBs.length < 2 ^ 60) (hOut48 : 48 ≤ outBs.length) (hOut60 : outBs.length < 2 ^ 60)
    (houtL : outWs.length = 6) (hLens : Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs)
    (hNeed : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrBs.length)
    (hbTail : bTail.length = scrBs.length - slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)
    (hm : (array64 outPtr outWs ⋆ (array64 inPtr ws ⋆
      Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)) bTail ⋆
      bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R)) m) :
    wp Γ Q X (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var rc, ())) Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var outPtr, Arg.imm 0, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.mul i64, (Arg.imm 0, Arg.imm 8, ())⟩ fun p1 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p1.fst, ())⟩ fun p =>
      Expr.store (Arg.var (t := i64) rc) (Arg.var p.fst) (Expr.jump Js.fst ())) m :=
  wp_wr_u64_err_var rc houtL hm fun mE hmE =>
    scrMem_err_ret_Q rc hQ hNe1 hNe2 hInB hIn60 hScr60 hOut48 hOut60 houtL hLens hNeed hbTail
      (by fperm hmE)

private theorem finish_resOnly_ok {Γ : Env} {Q : Post [i64]} {X : XPost} {mR : Mem 64}
    {inPtr scrPtr outPtr : BitVec 64} {inBs scrBs outBs bTail : List UInt8}
    {ws outWs1 : List (BitVec 64)} {P : Slvs1Problem}
    {tmps2 valWs1 resWs1 dWs0 jWs0 : List Fb64Word} {v2fWs' : List (BitVec 32)}
    {R : Mem 64 → Prop}
    (hQ : ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
      scrBs'.length = scrBs.length → outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
      Slvs1CheckBytesWitness rc inBs outBs' → Q (rc, ()) m')
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hIn60 : inBs.length < 2 ^ 60)
    (hScr60 : scrBs.length < 2 ^ 60) (hOut48 : 48 ≤ outBs.length) (hOut60 : outBs.length < 2 ^ 60)
    (houtL1 : outWs1.length = 6) (hV : Slvs1ValidInput ws P)
    (hLens : Slvs1ScrLens P tmps2 v2fWs' valWs1 resWs1 dWs0 jWs0)
    (hNeed : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrBs.length)
    (hbTail : bTail.length = scrBs.length - slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)
    (hMaxF : f64BitsIsFinite (outWs1.getD 2 0#64) = true)
    (hMaxNN : (0 : Rat) ≤ f64BitsToRat (outWs1.getD 2 0#64))
    (hMaxLe : f64BitsToRat (outWs1.getD 2 0#64) ≤ P.epsRes)
    (hDagOk0 : DagValIvOk P.toSlvsDag (P.boxXIv false) (fb64ListToKrawIv valWs1))
    (hResBd : ∀ r : Fin P.mEqs,
      (fb64ToKrawIv (valWs1.getD (P.eqRoots r).val fb64IndetWord)).absMax ≤
        f64BitsToRat (outWs1.getD 2 0#64))
    (hGrd0 : P.boxGdt = true →
      ∀ g : Fin P.nGuards, (0 : Rat) < (fb64ListToKrawIv valWs1 (P.guardRoots g)).lo)
    (hmR : (array64 outPtr outWs1 ⋆ (array64 inPtr ws ⋆
      Slvs1ScrMem scrPtr P tmps2 v2fWs' valWs1 resWs1 dWs0 jWs0 ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)) bTail ⋆
      bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R)) mR) :
    wp Γ Q X (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm slvs1OkResidual, ())) Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var outPtr, Arg.imm 0, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.mul i64, (Arg.imm 0, Arg.imm 8, ())⟩ fun p1 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p1.fst, ())⟩ fun p =>
      Expr.store (Arg.imm (t := i64) slvs1OkResidual) (Arg.var p.fst) (Expr.jump Js.fst ())) mR :=
  wp_wr_u64_err_imm slvs1OkResidual houtL1 hmR fun mE hmE => by
    obtain ⟨scrBs', hScrL', hmS1⟩ := scrMem_to_bytes hLens hbTail hNeed hScr60 (by fperm hmE)
    obtain ⟨hOL, hmB⟩ := out_set0_to_bytes slvs1OkResidual hInB hIn60 houtL1 hOut48 hOut60
      (by fperm hmS1)
    exact hQ slvs1OkResidual scrBs' _ mE hScrL' hOL hmB
      (res_witness_of_eval_res_guard hInB hV houtL1 hMaxF hMaxNN hMaxLe hDagOk0 hResBd hGrd0)

private theorem finish_krawczyk_ok {Q : Post [i64]} {mE : Mem 64}
    {inPtr scrPtr outPtr : BitVec 64} {inBs scrBs outBs bTail : List UInt8}
    {ws outWs2 : List (BitVec 64)} {P : Slvs1Problem}
    {tmps5 valWs1 valWs2 resWs1 dWs1 jWs1 : List Fb64Word} {v2fWs' : List (BitVec 32)}
    {R : Mem 64 → Prop}
    (hQ : ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
      scrBs'.length = scrBs.length → outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
      Slvs1CheckBytesWitness rc inBs outBs' → Q (rc, ()) m')
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hIn60 : inBs.length < 2 ^ 60)
    (hScr60 : scrBs.length < 2 ^ 60) (hOut48 : 48 ≤ outBs.length) (hOut60 : outBs.length < 2 ^ 60)
    (houtL2 : outWs2.length = 6) (hV : Slvs1ValidInput ws P) (hroF : P.resOnly = false)
    (hLens : Slvs1ScrLens P tmps5 v2fWs' valWs2 resWs1 dWs1 jWs1)
    (hNeed : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrBs.length)
    (hbTail : bTail.length = scrBs.length - slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)
    (hMaxF : f64BitsIsFinite (outWs2.getD 2 0#64) = true)
    (hMaxNN : (0 : Rat) ≤ f64BitsToRat (outWs2.getD 2 0#64))
    (hMaxLe : f64BitsToRat (outWs2.getD 2 0#64) ≤ P.epsRes)
    (hDagOk0 : DagValIvOk P.toSlvsDag (P.boxXIv false) (fb64ListToKrawIv valWs1))
    (hResBd : ∀ r : Fin P.mEqs,
      (fb64ToKrawIv (valWs1.getD (P.eqRoots r).val fb64IndetWord)).absMax ≤
        f64BitsToRat (outWs2.getD 2 0#64))
    (hBoxStrict : DagStrictValIvOk P.toSlvsDag (P.boxXIv true) (fb64ListToKrawIv valWs2))
    (hGrd1 : P.boxGdt = true →
      ∀ g : Fin P.nGuards, (0 : Rat) < (fb64ListToKrawIv valWs2 (P.guardRoots g)).lo)
    (slopeIv : Fin P.nNodes → Fin P.mEqs → KrawIv)
    (hSlopeOk : DagSlopeIvOk P.toSlvsDag P.freeIdx (fb64ListToKrawIv valWs2) slopeIv)
    (hSlopeEq : ∀ row col : Fin P.mEqs,
      slopeIv (P.eqRoots row) col =
        fb64ToKrawIv (jWs1.getD (row.val * P.mEqs + col.val) fb64IndetWord))
    (hKF : f64BitsIsFinite (outWs2.getD 3 0#64) = true)
    (hKNN : (0 : Rat) ≤ f64BitsToRat (outWs2.getD 3 0#64))
    (hKLe : f64BitsToRat (outWs2.getD 3 0#64) ≤ P.kappaMax)
    (hRF : f64BitsIsFinite (outWs2.getD 4 0#64) = true)
    (hRGe : ∀ r : Fin P.mEqs, P.boxRad r ≤ f64BitsToRat (outWs2.getD 4 0#64))
    (hRows : ∀ row : Fin P.mEqs,
      KrawRowWitness P resWs1 jWs1 row (f64BitsToRat (outWs2.getD 3 0#64)))
    (hmE : (Slvs1ScrMem scrPtr P tmps5 v2fWs' valWs2 resWs1 dWs1 jWs1 ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes)) bTail ⋆
      (array64 inPtr ws ⋆
        array64 outPtr ((outWs2.set 0 slvs1OkKrawczyk).set 1 (BitVec.ofNat 64 (P.nVars - P.mEqs))) ⋆
        bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R)) mE) :
    Q (slvs1OkKrawczyk, ()) mE := by
  obtain ⟨scrBs', hScrL', hmS1⟩ := scrMem_to_bytes hLens hbTail hNeed hScr60 hmE
  obtain ⟨hOL, hmB⟩ := out_set01_to_bytes slvs1OkKrawczyk
    (BitVec.ofNat 64 (P.nVars - P.mEqs)) hInB hIn60 houtL2 hOut48 hOut60
    (by unfold slvs1OkKrawczyk at hmS1 ⊢; fperm hmS1)
  exact hQ slvs1OkKrawczyk scrBs' _ mE hScrL' hOL hmB
    (kraw_witness_of_all hInB hV hroF houtL2 hMaxF hMaxNN hMaxLe hDagOk0 hResBd hBoxStrict hGrd1
      slopeIv hSlopeOk hSlopeEq hKF hKNN hKLe hRF hRGe hRows)

public theorem slvs1_check_krawczyk_iv64_wp (Γ : Env)
    (hExpBytes : Γ.Has "slvs1_expected_bytes" slvs1ExpectedBytesSpec)
    (hScrBytes : Γ.Has "slvs1_scratch_bytes" slvs1ScratchBytesSpec)
    (hValDag : Γ.Has "slvs1_validate_dag" slvs1ValidateDagSpec)
    (hValVars : Γ.Has "slvs1_validate_vars" slvs1ValidateVarsSpec)
    (hEvalDag : Γ.Has "slvs1_eval_dag" slvs1EvalDagSpec)
    (hChkRes : Γ.Has "slvs1_check_residuals" slvs1CheckResidualsSpec)
    (hChkGuard : Γ.Has "slvs1_check_guards" slvs1CheckGuardsSpec)
    (hAdJac : Γ.Has "slvs1_ad_jacobian" slvs1AdJacobianSpec)
    (hKrawVer : Γ.Has "slvs1_krawczyk_verify" slvs1KrawczykVerifySpec) :
    ∀ xs m Q X, slvs1CheckKrawczykIv64Spec xs m Q X →
      Func.wp Γ slvs1_check_krawczyk_iv64.body xs m Q X := by
  dsimp [slvs1_check_krawczyk_iv64]
  rintro ⟨inPtr, inLen, scrPtr, scrLen, outPtr, outLen, ⟨⟩⟩ m Q X
    ⟨inBs, scrBs, outBs, R, hm, hInL, hScrL, hOutL, hIn60, hScr60, hOut60, hQ⟩
  dsimp only [Func.wp, slvs1_check_krawczyk_iv64_body]
  sym =>
    -- Step 0a: `out_buf == NULL || out_len < 48`
    fsteps_nogrp
    · tactic =>
        exact hQ 3#64 scrBs outBs m rfl rfl hm
          (slvs1CheckBytesWitness_of_ne_ok (by decide) (by decide))
    · tactic =>
        exact hQ 3#64 scrBs outBs m rfl rfl hm
          (slvs1CheckBytesWitness_of_ne_ok (by decide) (by decide))
    ftactic =>
      have hOut48 : 48 ≤ outBs.length := by
        have h : ¬ outLen.toNat < (48 : BitVec 64).toNat := by assumption
        rw [hOutL] at h; exact Nat.not_lt.mp h
      let ws := BytesWord.bytesToWords64 inBs
      obtain ⟨outWs0, houtL0, _, hmOut0⟩ := bytes_to_array64_prefix (k := 6) hOut48 hOut60
        (by fperm hm : (bytes outPtr outBs ⋆ (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆ R)) m)
      clear hm
      -- Step 0b: 6 `slvs1_wr_u64` stores initializing `out_buf[0..5]`
      let outRest : Mem 64 → Prop :=
        bytes (outPtr + 48#64) (outBs.drop 48) ⋆ (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆ R)
      have hmOut0' : (array64 outPtr outWs0 ⋆ outRest) m := by dsimp only [outRest]; fperm hmOut0
      clear hmOut0
      refine wp_wr_u64_step 0 3#64 houtL0 (by decide) hmOut0' fun m1 hm1 => ?_; clear hmOut0'
      refine wp_wr_u64_step 1 0#64 (by simp [houtL0]) (by decide) hm1 fun m2 hm2 => ?_; clear hm1
      refine wp_wr_u64_step 2 0#64 (by simp [houtL0]) (by decide) hm2 fun m3 hm3 => ?_; clear hm2
      refine wp_wr_u64_step 3 0#64 (by simp [houtL0]) (by decide) hm3 fun m4 hm4 => ?_; clear hm3
      refine wp_wr_u64_step 4 0#64 (by simp [houtL0]) (by decide) hm4 fun m5 hm5 => ?_; clear hm4
      let outWsInit : List (BitVec 64) :=
        (((((outWs0.set 0 3#64).set 1 0#64).set 2 0#64).set 3 0#64).set 4 0#64).set 5 0#64
      refine wp_wr_u64_step 5 0#64 (by simp [houtL0]) (by decide) hm5 fun mOutInit hmOutI => ?_
      clear hm5
      have hOutInitL : outWsInit.length = 6 := by simp [outWsInit, houtL0]
      have hOutInit3 : outWsInit.getD 3 0#64 = 0#64 := by simp [outWsInit, List.getD, houtL0]
      have hOutInit4 : outWsInit.getD 4 0#64 = 0#64 := by simp [outWsInit, List.getD, houtL0]
      dsimp only [outRest] at hmOutI
      have hRetBadWire : Q (3#64, ()) mOutInit :=
        ret_bad_wire_of_outInit hOutInitL hOut48 hOut60 (by fperm hmOutI) hQ
    -- Step 0c + Step 1: `in_buf == NULL || in_len < 64`, 12 header loads, magic/version/reserved
    fsteps_nogrp
    · tactic => exact hRetBadWire
    · tactic => exact hRetBadWire
    · tactic => exact hRetBadWire
    · tactic => exact hRetBadWire
    · tactic => exact hRetBadWire
    ftactic =>
      rename_i ldMag ldVer ldFl ldNv ldMe ldNn ldNc ldNg ldEps ldKmax ldTot ldRes hcMag hcVer
      have hcRes : ldRes = 0#64 := hc
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hExpBytes _ mOutInit _ X ?_; unfold slvs1ExpectedBytesSpec; dsimp only
    fsteps_nogrp
    · tactic => exact hRetBadWire
    · tactic => exact hRetBadWire
    · tactic => exact hRetBadWire
    ftactic =>
      rename_i hcExpNe hcTotEq
      have hcInEq : inLen = BitVec.ofNat 64 (slvs1ExpectedBytes (ldFl.toNat % 2 ^ 64)
          (ldNv.toNat % 2 ^ 64) (ldMe.toNat % 2 ^ 64) (ldNn.toNat % 2 ^ 64)
          (ldNc.toNat % 2 ^ 64) (ldNg.toNat % 2 ^ 64)) := hc
      have hExpNe : slvs1ExpectedBytes (ldFl.toNat % 2 ^ 64) (ldNv.toNat % 2 ^ 64)
          (ldMe.toNat % 2 ^ 64) (ldNn.toNat % 2 ^ 64) (ldNc.toNat % 2 ^ 64)
          (ldNg.toNat % 2 ^ 64) ≠ 0 := fun hz => by rw [hz] at hcExpNe; exact hcExpNe rfl
      have hExpP := slvsKraw_expectedBytes_mod8_and_ge64 hExpNe
      have hInEqExp : inBs.length = slvs1ExpectedBytes (ldFl.toNat % 2 ^ 64) (ldNv.toNat % 2 ^ 64)
          (ldMe.toNat % 2 ^ 64) (ldNn.toNat % 2 ^ 64) (ldNc.toNat % 2 ^ 64)
          (ldNg.toNat % 2 ^ 64) := by
        have h1 := congrArg BitVec.toNat hcInEq
        rw [hInL, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hExpP.2.2.2 (by decide))] at h1
        exact h1
      have hInMod8 : inBs.length % 8 = 0 := by rw [hInEqExp]; exact hExpP.2.2.1
      obtain ⟨hwsL8, hInB, hInWords, hmInWs⟩ := bytes_to_array64_full hInMod8 hIn60
        (by fperm hmOutI : (bytes inPtr inBs ⋆ _) mOutInit)
      have hWs8 : 8 ≤ ws.length :=
        Nat.le_of_mul_le_mul_left
          (by rw [Nat.mul_comm 8 ws.length, hwsL8, hInEqExp]; exact hExpP.2.1)
          (by decide : 0 < 8)
      have hMagEq : ldMag = BitVec.ofNat 32 (slvs1GetU32 ws 0 0) := by
        change BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 0 inBs))) = _
        exact slvsKraw_ofInt32_ofBytes_eq_getU32 (j := 0) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hVerEq : ldVer = BitVec.ofNat 32 (slvs1GetU32 ws 0 1) :=
        slvsKraw_ofInt32_ofBytes_eq_getU32 (j := 1) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hFlEq : ldFl = BitVec.ofNat 32 (slvs1GetU32 ws 0 2) :=
        slvsKraw_ofInt32_ofBytes_eq_getU32 (j := 2) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hNvEq : ldNv = BitVec.ofNat 32 (slvs1GetU32 ws 0 3) :=
        slvsKraw_ofInt32_ofBytes_eq_getU32 (j := 3) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hMeEq : ldMe = BitVec.ofNat 32 (slvs1GetU32 ws 0 4) :=
        slvsKraw_ofInt32_ofBytes_eq_getU32 (j := 4) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hNnEq : ldNn = BitVec.ofNat 32 (slvs1GetU32 ws 0 5) :=
        slvsKraw_ofInt32_ofBytes_eq_getU32 (j := 5) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hNcEq : ldNc = BitVec.ofNat 32 (slvs1GetU32 ws 0 6) :=
        slvsKraw_ofInt32_ofBytes_eq_getU32 (j := 6) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hNgEq : ldNg = BitVec.ofNat 32 (slvs1GetU32 ws 0 7) :=
        slvsKraw_ofInt32_ofBytes_eq_getU32 (j := 7) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hEpsEq : ldEps = ws.getD 4 0#64 :=
        ofInt64_ofBytes_eq_getD (k := 4) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hKmaxEq : ldKmax = ws.getD 5 0#64 :=
        ofInt64_ofBytes_eq_getD (k := 5) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hTotEq : ldTot = ws.getD 6 0#64 :=
        ofInt64_ofBytes_eq_getD (k := 6) (Nat.lt_of_lt_of_le (by decide) hWs8)
      have hResEq : ldRes = ws.getD 7 0#64 :=
        ofInt64_ofBytes_eq_getD (k := 7) (Nat.lt_of_lt_of_le (by decide) hWs8)
      rw [hMagEq] at hcMag; rw [hVerEq] at hcVer; rw [hResEq] at hcRes; rw [hTotEq] at hcTotEq
      rw [hFlEq, hNvEq, hMeEq, hNnEq, hNcEq, hNgEq] at hExpNe hExpP hInEqExp hcTotEq
      rw [hFlEq, hNvEq, hMeEq, hNnEq, hNgEq, hEpsEq, hKmaxEq]
      have hU32Lt : ∀ j : Nat, slvs1GetU32 ws 0 j < 2 ^ 32 := fun j => by
        unfold slvs1GetU32; dsimp only; split
        · exact Nat.mod_lt _ (by decide)
        · exact Nat.div_lt_of_lt_mul (ws.getD (0 + j / 2) 0#64).isLt
      have hSW : ∀ j : Nat,
          ((BitVec.ofNat 32 (slvs1GetU32 ws 0 j)).setWidth 64).toNat = slvs1GetU32 ws 0 j :=
        fun j => by
          rw [bv32_setWidth64_ofNat _ (hU32Lt j), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_trans (hU32Lt j) (by decide))]
      have hMod64 : ∀ j : Nat,
          (BitVec.ofNat 32 (slvs1GetU32 ws 0 j)).toNat % 2 ^ 64 = slvs1GetU32 ws 0 j := fun j => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hU32Lt j),
          Nat.mod_eq_of_lt (Nat.lt_trans (hU32Lt j) (by decide))]
      rw [hMod64 2, hMod64 3, hMod64 4, hMod64 5, hMod64 6, hMod64 7]
        at hExpNe hExpP hInEqExp hcTotEq
      have hDims := slvsKraw_validDims_of_expNe hExpNe
      have hFlLt4 : slvs1GetU32 ws 0 2 < 4 := hDims.1
      have hNvLe : slvs1GetU32 ws 0 3 ≤ slvs1MaxVars := hDims.2.2.1
      have hMeLe : slvs1GetU32 ws 0 4 ≤ slvs1MaxEqs := hDims.2.2.2.2.1
      have hNnLe : slvs1GetU32 ws 0 5 ≤ slvs1MaxNodes := hDims.2.2.2.2.2.2.2.1
      have hMagicN : slvs1GetU32 ws 0 0 = slvs1Magic := by
        have h2 := congrArg BitVec.toNat hcMag
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hU32Lt 0)] at h2; exact h2
      have hVerN : slvs1GetU32 ws 0 1 = slvs1Version := by
        have h2 := congrArg BitVec.toNat hcVer
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hU32Lt 1)] at h2; exact h2
      have hTotN : (ws.getD 6 0#64).toNat = slvs1ExpectedBytes (slvs1GetU32 ws 0 2)
          (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5)
          (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) := by
        have h2 := congrArg BitVec.toNat hcTotEq
        rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hExpP.2.2.2 (by decide))] at h2
        exact h2
      -- Step 2: `!slvs1_f64_is_nonneg(eps_bits)` + `res_only`/`box_gdt` flags
      refine wp_join1_pure (t := Ty.bool) (slvs1F64IsNonneg (ws.getD 4 0#64)) ?_
        (fun Jeps hJeps => slvsKraw_wp_f64_is_nonneg_bool (ws.getD 4 0#64) Jeps hJeps)
      intro _
    fsteps_nogrp
    ftactic =>
      have hEpsNN : slvs1F64IsNonneg (ws.getD 4 0#64) = true := by assumption
      let resOnlyBV : BitVec 64 := if (slvs1GetU32 ws 0 2 % 2 == 1) = true then 1#64 else 0#64
      let boxGdtBV : BitVec 64 := if (slvs1GetU32 ws 0 2 / 2 % 2 == 1) = true then 1#64 else 0#64
      refine wp_join1_pure (t := i64) resOnlyBV ?_ (fun Jro hJro => by
        sym =>
          fsteps
          · tactic => rw [(flag_bit1_resOnly hFlLt4).1 hc]; exact hJro
          · tactic => rw [(flag_bit1_resOnly hFlLt4).2 hc]; exact hJro)
      intro _
    fsteps_nogrp
    ftactic =>
      refine wp_join1_pure (t := i64) boxGdtBV ?_ (fun Jbg hJbg => by
        sym =>
          fsteps
          · tactic => rw [(flag_bit2_boxGdt hFlLt4).1 hc]; exact hJbg
          · tactic => rw [(flag_bit2_boxGdt hFlLt4).2 hc]; exact hJbg)
      intro _
    fsteps_nogrp
    ftactic =>
      -- Step 3: `kmax` checks (`res_only == 0` vs `res_only != 0`)
      refine wp_join_state0 (α := Unit)
        (Inv := fun _ ml => ml = mOutInit ∧
          ((slvs1GetU32 ws 0 2 % 2 == 1) = false → slvs1F64IsPos (ws.getD 5 0#64) = true) ∧
          slvs1F64LtOne (ws.getD 5 0#64) = true) ?_ (fun Jkm hJkm => by
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join1_pure (t := Ty.bool) (slvs1F64IsPos (ws.getD 5 0#64)) ?_
                (fun Jkp hJkp => slvsKraw_wp_f64_is_pos_bool (ws.getD 5 0#64) Jkp hJkp)
              intro _
            fsteps_nogrp
            · ftactic =>
                have hKPos : slvs1F64IsPos (ws.getD 5 0#64) = true := by assumption
                refine wp_join1_pure (t := Ty.bool) (slvs1F64LtOne (ws.getD 5 0#64)) ?_
                  (fun Jk1 hJk1 => slvsKraw_wp_f64_lt_one_bool (ws.getD 5 0#64) Jk1 hJk1)
                intro _
              fsteps_nogrp
              · tactic => exact hJkm () mOutInit ⟨rfl, fun _ => hKPos, by assumption⟩
              · tactic => exact hRetBadWire
            · tactic => exact hRetBadWire
          · ftactic =>
              have hroT : (slvs1GetU32 ws 0 2 % 2 == 1) = true := bool_of_flagBV_ne hc
              refine wp_join1_pure (t := Ty.bool) (slvs1F64LtOne (ws.getD 5 0#64)) ?_
                (fun Jk1 hJk1 => slvsKraw_wp_f64_lt_one_bool (ws.getD 5 0#64) Jk1 hJk1)
              intro _
            fsteps_nogrp
            · tactic =>
                exact hJkm () mOutInit
                  ⟨rfl, fun hf => absurd hroT (by rw [hf]; decide), by assumption⟩
            · tactic => exact hRetBadWire)
      rintro _ ml _ ⟨hml, hKPos, hKLt1⟩; rw [hml]
      have hHdrOk : slvs1CheckHeader ws = true :=
        slvs1_check_header_of_checks hWs8 hMagicN hVerN hcRes hExpNe hTotN
          (hwsL8.trans hInEqExp) hEpsNN hKPos hKLt1
    -- Step 4: `slvs1_scratch_bytes` + `scr_buf == NULL || scr_len < scr_needed`
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hScrBytes _ mOutInit _ X ?_; unfold slvs1ScratchBytesSpec; dsimp only
      refine ⟨by rw [hSW 3]; exact hNvLe, by rw [hSW 4]; exact hMeLe,
        by rw [hSW 5]; exact hNnLe, ?_⟩
      rw [hSW 2, hSW 3, hSW 4, hSW 5]
      refine wp_group0_seq (fun m' => m' = mOutInit)
        (fun m' hm' => by
          rw [hm']
          refine wp_wr_u64_err_imm 8#64 hOutInitL (by fperm hmInWs) fun mE hmE => ?_
          obtain ⟨hOL, hmB⟩ := out_set0_to_bytes 8#64 hInB hIn60 hOutInitL hOut48 hOut60
            (by fperm hmE)
          exact hQ 8#64 scrBs _ mE rfl hOL hmB
            (slvs1CheckBytesWitness_of_ne_ok (by decide) (by decide)))
        (fun Jscr hJscr => ?_)
    fsteps_nogrp
    · tactic => rfl
    · tactic => rfl
    ftactic =>
      have hScrNeedLt := slvs1ScratchBytes_lt60 (fl := slvs1GetU32 ws 0 2) hNvLe hMeLe hNnLe
      have hScrGe : slvs1ScratchBytes (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3)
          (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5) ≤ scrBs.length := by
        have hnot : ¬scrLen.toNat < (BitVec.ofNat 64 (slvs1ScratchBytes (slvs1GetU32 ws 0 2)
          (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5))).toNat := by assumption
        rw [hScrL, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hScrNeedLt (by decide))] at hnot
        exact Nat.not_lt.mp hnot
      -- Step 5: `slvs1_validate_dag`
      clear hmOutI
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hValDag _ mOutInit _ X ⟨ws, _, hmInWs, hHdrOk, fun rcDag hNe1D hNe2D hDagOk => ?_⟩
    fsteps_nogrp
    · tactic =>
        refine wp_wr_u64_err_var rcDag hOutInitL (by fperm hmInWs) fun mE hmE => ?_
        obtain ⟨hOL, hmB⟩ := out_set0_to_bytes rcDag hInB hIn60 hOutInitL hOut48 hOut60
          (by fperm hmE)
        exact hQ rcDag scrBs _ mE rfl hOL hmB (slvs1CheckBytesWitness_of_ne_ok hNe1D hNe2D)
    ftactic =>
      obtain ⟨hDagNodes, hDagConsts, hDagEqR, hDagGuardR⟩ := hDagOk hc
      have hScrV2f : 160 + slvs1Align8 (4 * slvs1GetU32 ws 0 3) ≤ scrBs.length :=
        slvs1ScratchBytes_ge_v2f hScrGe
      obtain ⟨bTmp, bRest, v2fWs0, hbTL, hvL0, hbRL, hmV2f⟩ :=
        slvsKraw_scr_bytes_to_v2f_split 160 (by decide) hScrV2f hScr60
          (by fperm hmInWs : (bytes scrPtr scrBs ⋆ _) _)
      clear hmInWs
      -- Step 5b: `slvs1_validate_vars`
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hValVars _ mOutInit _ X ⟨ws, v2fWs0, _, by fperm hmV2f, hHdrOk, hvL0,
        fun rcV v2fWs' mV hNe1V hNe2V hvL' hmV hVarsOk => ?_⟩
    fsteps_nogrp
    · tactic =>
        obtain ⟨scrBs', hScrL', hmVb⟩ := slvsKraw_scr_v2f_split_to_bytes 160 (by decide)
          hNvLe hbTL (hvL'.trans hvL0) hbRL hScrV2f hScr60 (by fperm hmV)
        refine wp_wr_u64_err_var rcV hOutInitL (by fperm hmVb) fun mE hmE => ?_
        obtain ⟨hOL, hmB⟩ := out_set0_to_bytes rcV hInB hIn60 hOutInitL hOut48 hOut60 (by fperm hmE)
        exact hQ rcV scrBs' _ mE hScrL' hOL hmB (slvs1CheckBytesWitness_of_ne_ok hNe1V hNe2V)
    tactic =>
      have hVarsP := hVarsOk hc
      obtain ⟨P, hV, hv2f, hPFl, hPNv, hPMe, hPNn, _, hPNg⟩ :=
        decode_problem_of_dag_and_vars hHdrOk (hvL'.trans hvL0) hDagNodes hDagConsts hDagEqR
          hDagGuardR hVarsP.1 hVarsP.2.1 hVarsP.2.2.1 hVarsP.2.2.2.1 hVarsP.2.2.2.2.1
          hVarsP.2.2.2.2.2
      have hScrNeedP : slvs1ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrBs.length := by
        rw [hPFl, hPNv, hPMe, hPNn]; exact hScrGe
      obtain ⟨tmps0, valWs0, resWs0, dWs0, jWs0, bTail,
        ⟨htL0, hv2fL, hvalL0, hresL0, hdjL0⟩, hbTail, hmScr0⟩ :=
        scr_split_to_scrMem (P := P) hbTL (by rw [hPNv, hvL', hvL0]) (by rw [hPNv]; exact hbRL)
          hScrNeedP hScr60 (by rw [hPNv]; fperm hmV)
      clear hExpBytes hScrBytes hValDag hValVars hInL hScrL hOutL houtL0 hRetBadWire hcMag hcVer
        hcRes hcExpNe hcTotEq hcInEq hExpNe hInEqExp hInMod8 hwsL8 hInWords hWs8 hMagEq hVerEq
        hFlEq hNvEq hMeEq hNnEq hNcEq hNgEq hEpsEq hKmaxEq hTotEq hResEq hU32Lt hMod64 hFlLt4
        hNvLe hMeLe hNnLe hMagicN hVerN hTotN hEpsNN hHdrOk hScrNeedLt hScrGe hScrV2f hbTL hvL0
        hbRL hDagNodes hDagConsts hDagEqR hDagGuardR hVarsP hmV hmV2f hvL'
      sym =>
        -- Step 6: `slvs1_eval_dag(in_buf, scr_buf, 0)`
        ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hEvalDag _ mV _ X ⟨ws, P, tmps0, valWs0, resWs0, dWs0, jWs0, v2fWs', _,
            by fperm hmScr0, hV, ⟨htL0, hv2fL, hvalL0, hresL0, hdjL0⟩, hv2f,
            fun rcE0 tmps1 valWs1 mE0 hNe1E0 hNe2E0 htL1 hvL1 hmE0 hEval0Ok => ?_⟩
          clear hmScr0 tmps0 valWs0 htL0 hvalL0
        fsteps_nogrp
        · tactic =>
            exact wp_scrMem_err_var rcE0 hQ hNe1E0 hNe2E0 hInB hIn60 hScr60 hOut48 hOut60 hOutInitL
              ⟨htL1, hv2fL, hvL1, hresL0, hdjL0⟩ hScrNeedP hbTail (by fperm hmE0)
        ftactic =>
          obtain ⟨hValOk0, hDagOk0⟩ := hEval0Ok hc
          -- Step 7: `slvs1_check_residuals`
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hChkRes _ mE0 _ X ⟨ws, outWsInit, P, tmps1, valWs1, resWs0, dWs0, jWs0, v2fWs', _,
            by fperm hmE0, hV, ⟨htL1, hv2fL, hvL1, hresL0, hdjL0⟩, hOutInitL, hValOk0,
            fun rcR tmps2 resWs1 outWs1 mR hNe1R hNe2R htL2 hrL1 houtL1 _ _ ho3 ho4 _
              hmR hResOk => ?_⟩
          clear hmE0 tmps1 resWs0 htL1 hresL0
        fsteps_nogrp
        · tactic =>
            exact wp_scrMem_err_var rcR hQ hNe1R hNe2R hInB hIn60 hScr60 hOut48 hOut60 houtL1
              ⟨htL2, hv2fL, hvL1, hrL1, hdjL0⟩ hScrNeedP hbTail (by fperm hmR)
        · tactic => -- Step 8 (`res_only != 0`): optional guards + return `SLVS1_OK_RESIDUAL` (2)
            have hRcR0 : rcR = 0#64 := by assumption
            obtain ⟨hMaxF, _, hMaxNN, hMaxLe, hResAll⟩ := hResOk hRcR0
            refine wp_opt_check_guards hChkGuard hQ hInB hIn60 hScr60 hOut48 hOut60 houtL1 hV
              ⟨htL2, hv2fL, hvL1, hrL1, hdjL0⟩ hScrNeedP hbTail hValOk0
              (by dsimp only [boxGdtBV]; rw [P.hflags.2.2, hPFl])
              ((hSW 7).trans hPNg.symm) hRcR0 (by fperm hmR) fun hGrd0 =>
                finish_resOnly_ok hQ hInB hIn60 hScr60 hOut48 hOut60 houtL1 hV
                  ⟨htL2, hv2fL, hvL1, hrL1, hdjL0⟩ hScrNeedP hbTail hMaxF hMaxNN hMaxLe hDagOk0
                  (fun r => (hResAll r).2) hGrd0 (by fperm hmR)
        ftactic =>
          -- `res_only == 0`: full Krawczyk verification!
          have hRcR0 : rcR = 0#64 := by assumption
          obtain ⟨hMaxF, _, hMaxNN, hMaxLe, hResAll⟩ := hResOk hRcR0
          have hroF : P.resOnly = false := by
            rw [P.hflags.2.1, hPFl]; exact bool_of_flagBV_eq hc
          -- Step 9: `slvs1_eval_dag(in_buf, scr_buf, 1)`
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hEvalDag _ mR _ X ⟨ws, P, tmps2, valWs1, resWs1, dWs0, jWs0, v2fWs', _,
            by fperm hmR, hV, ⟨htL2, hv2fL, hvL1, hrL1, hdjL0⟩, hv2f,
            fun rcE1 tmps3 valWs2 mE1 hNe1E1 hNe2E1 htL3 hvL2 hmE1 hEval1Ok => ?_⟩
          clear hmR tmps2 htL2
        fsteps_nogrp
        · tactic =>
            exact wp_scrMem_err_var rcE1 hQ hNe1E1 hNe2E1 hInB hIn60 hScr60 hOut48 hOut60 houtL1
              ⟨htL3, hv2fL, hvL2, hrL1, hdjL0⟩ hScrNeedP hbTail (by fperm hmE1)
        ftactic =>
          have hRcE10 : rcE1 = 0#64 := hc
          obtain ⟨hValOk1, _⟩ := hEval1Ok hRcE10
          -- Step 10: optional `slvs1_check_guards` on box
          refine wp_opt_check_guards hChkGuard hQ hInB hIn60 hScr60 hOut48 hOut60 houtL1 hV
            ⟨htL3, hv2fL, hvL2, hrL1, hdjL0⟩ hScrNeedP hbTail hValOk1
            (by dsimp only [boxGdtBV]; rw [P.hflags.2.2, hPFl])
            ((hSW 7).trans hPNg.symm) hRcE10 (by fperm hmE1) fun hGrd1 => ?_
          -- Step 11: `slvs1_ad_jacobian`
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hAdJac _ mE1 _ X ⟨ws, P, tmps3, valWs2, resWs1, dWs0, jWs0, v2fWs', _,
            by fperm hmE1, hV, hroF, ⟨htL3, hv2fL, hvL2, hrL1, hdjL0⟩, hValOk1,
            fun rcJ tmps4 dWs1 jWs1 mJ hNe1J hNe2J htL4 hdL1 hjL1 hmJ hJacOk => ?_⟩
          clear hmE1 tmps3 dWs0 jWs0 htL3 hdjL0
        fsteps_nogrp
        · tactic =>
            exact wp_scrMem_err_var rcJ hQ hNe1J hNe2J hInB hIn60 hScr60 hOut48 hOut60 houtL1
              ⟨htL4, hv2fL, hvL2, hrL1, fun _ => ⟨hdL1, hjL1⟩⟩ hScrNeedP hbTail (by fperm hmJ)
        ftactic =>
          obtain ⟨hJac, hBoxStrict, slopeIv, hSlopeOk, hSlopeEq⟩ := hJacOk hc
          -- Step 12: `slvs1_krawczyk_verify`
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hKrawVer _ mJ _ X ⟨ws, outWs1, P, tmps4, valWs2, resWs1, dWs1, jWs1, v2fWs', _,
            by fperm hmJ, hV, hroF, ⟨htL4, hv2fL, hvL2, hrL1, fun _ => ⟨hdL1, hjL1⟩⟩, houtL1,
            ho3.trans hOutInit3, ho4.trans hOutInit4,
            resWs_encl_of_res_check hValOk0 (fun r => (hResAll r).1), fun r c => hJac.1 r c c.isLt,
            fun rcK tmps5 outWs2 mK hNe2K htL5 houtL2 _ _ ho2K _ hmK hKOk => ?_⟩
          clear hmJ tmps4 htL4
        fsteps_nogrp
        · tactic =>
            exact wp_scrMem_err_var rcK hQ hc hNe2K hInB hIn60 hScr60 hOut48 hOut60 houtL2
              ⟨htL5, hv2fL, hvL2, hrL1, fun _ => ⟨hdL1, hjL1⟩⟩ hScrNeedP hbTail (by fperm hmK)
        ftactic =>
          obtain ⟨hKF, _, hKNN, hKLe, hRF, _, hRGe, hRows⟩ := hKOk hc
        fsteps
        tactic =>
          rename_i _ _ hpk1 _ _ mE _ hpk2 _ hmE; rw [hpk2, hpk1] at hmE
          have hDof := dof_bv_eq (Nat.lt_of_le_of_lt P.hnVars.2 (by decide))
            P.hmEqs.2.2
          rw [← hPNv, ← hPMe, hDof, show (0 / 8 : Nat) = 0 from rfl,
            show (8 / 8 : Nat) = 1 from rfl] at hmE
          exact finish_krawczyk_ok hQ hInB hIn60 hScr60 hOut48 hOut60 houtL2 hV hroF
            ⟨htL5, hv2fL, hvL2, hrL1, fun _ => ⟨hdL1, hjL1⟩⟩ hScrNeedP hbTail
            (by rw [ho2K]; exact hMaxF) (by rw [ho2K]; exact hMaxNN) (by rw [ho2K]; exact hMaxLe)
            hDagOk0 (fun r => by rw [ho2K]; exact (hResAll r).2) hBoxStrict hGrd1 slopeIv hSlopeOk
            hSlopeEq hKF hKNN hKLe hRF hRGe hRows (by unfold slvs1OkKrawczyk; fperm hmE)
    tactic => exact hRetBadWire

#assert_std3 slvs1_check_krawczyk_iv64_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.MainWp

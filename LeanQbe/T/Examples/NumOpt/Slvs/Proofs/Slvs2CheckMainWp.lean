/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2KrawczykMath
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
import LeanQbe.T.Logic.BytesWord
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
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckMainWp`: FrameCalc V2.10 WPs for `slvs2_check_header` &
  `slvs2_check_krawczyk_iv64`

Verifies the `2` top-level byte-buffer entrypoints of `slvs2KrawczykMod` (`slvs2_check_header` and
`slvs2_check_krawczyk_iv64`) against `slvs2CheckHeaderSpec` and `slvs2CheckKrawczykIv64Spec`
(`<= std3`, `0 sorry`, zero `bv_omega`, zero `sep_ac`, 100% backward-compatible with `SLVS1` v1
and `SLVS2` v2).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2MainWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Join, Byte-Word Round-Trip & `512`-Byte Scratch Slicing Helpers -/

private theorem wp_join1_pure_main {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem bv32_setWidth64_ofNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem slvs1LeBytes8_eq_packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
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
      simp only [UInt8.toNat] at *; omega
    exact Nat.mod_eq_of_lt hlt
  have e0 : BytesWord.byteOf v 0 = b0 := hb 0 b0 (by rw [hvN]; simp only [UInt8.toNat] at *; omega)
  have e1 : BytesWord.byteOf v 1 = b1 := hb 1 b1 (by rw [hvN]; simp only [UInt8.toNat] at *; omega)
  have e2 : BytesWord.byteOf v 2 = b2 := hb 2 b2 (by rw [hvN]; simp only [UInt8.toNat] at *; omega)
  have e3 : BytesWord.byteOf v 3 = b3 := hb 3 b3 (by rw [hvN]; simp only [UInt8.toNat] at *; omega)
  have e4 : BytesWord.byteOf v 4 = b4 := hb 4 b4 (by rw [hvN]; simp only [UInt8.toNat] at *; omega)
  have e5 : BytesWord.byteOf v 5 = b5 := hb 5 b5 (by rw [hvN]; simp only [UInt8.toNat] at *; omega)
  have e6 : BytesWord.byteOf v 6 = b6 := hb 6 b6 (by rw [hvN]; simp only [UInt8.toNat] at *; omega)
  have e7 : BytesWord.byteOf v 7 = b7 := hb 7 b7 (by rw [hvN]; simp only [UInt8.toNat] at *; omega)
  have hp := BytesWord.packU64LE_byteOf v
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at hp
  exact hp.symm

private theorem slvs2BytesToWords64_eq_some {bs : List UInt8} (hmod : bs.length % 8 = 0) :
    slvs2BytesToWords64 bs = some (BytesWord.bytesToWords64 bs) := by
  unfold slvs2BytesToWords64 BytesWord.bytesToWords64 BytesWord.readU64LE
  simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  congr 1; funext i; exact slvs1LeBytes8_eq_packU64LE _ _ _ _ _ _ _ _

private theorem slvs2BytesToWords64_wordsToBytes64 (ws : List (BitVec 64)) :
    slvs2BytesToWords64 (BytesWord.wordsToBytes64 ws) = some ws := by
  have hlen : (BytesWord.wordsToBytes64 ws).length = 8 * ws.length :=
    BytesWord.wordsToBytes64_length ws
  rw [slvs2BytesToWords64_eq_some (by rw [hlen]; omega), BytesWord.bytesToWords64_wordsToBytes64]

private theorem wordsToBytes64_of_slvs2BytesToWords64 {inBs : List UInt8} {ws : List (BitVec 64)}
    (h : slvs2BytesToWords64 inBs = some ws) :
    BytesWord.wordsToBytes64 ws = inBs := by
  unfold slvs2BytesToWords64 at h
  by_cases hmod : inBs.length % 8 = 0
  · rw [show (inBs.length % 8 != 0) = false by simp [hmod]] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    have hEq : ws = BytesWord.bytesToWords64 inBs := by
      rw [← h]; unfold BytesWord.bytesToWords64 BytesWord.readU64LE
      congr 1; funext i; exact slvs1LeBytes8_eq_packU64LE _ _ _ _ _ _ _ _
    rw [hEq]; exact BytesWord.wordsToBytes64_bytesToWords64 hmod
  · rw [show (inBs.length % 8 != 0) = true by simp [hmod]] at h; cases h

private theorem decodeSlvs1OutBytes_of_words {outWs : List (BitVec 64)} {tail : List UInt8}
    (hL : outWs.length = 6) :
    decodeSlvs1OutBytes (BytesWord.wordsToBytes64 outWs ++ tail) =
      decodeSlvs1OutWords outWs := by
  have hwL : (BytesWord.wordsToBytes64 outWs).length = 48 := by
    rw [BytesWord.wordsToBytes64_length, hL]
  unfold decodeSlvs1OutBytes slvs1OutBytes
  rw [ite_eq_right (by simp [hwL]), List.take_left' hwL]
  have h1 : slvs1BytesToWords64 (BytesWord.wordsToBytes64 outWs) = some outWs :=
    slvs2BytesToWords64_wordsToBytes64 outWs
  rw [h1]

private theorem bytes_split_at (p : BitVec 64) (bs : List UInt8) (n : Nat)
    (hn : n ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    bytes p bs = (bytes p (bs.take n) ⋆ bytes (p + BitVec.ofNat 64 n) (bs.drop n)) := by
  have htk : (bs.take n).length = n := List.length_take_of_le hn
  have hsp := eq_append_At p (bs.take n) (bs.drop n) (by simp; omega)
  rw [List.take_append_drop, htk] at hsp
  exact hsp

private theorem bytes_join_at {p : BitVec 64} {b1 b2 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h64 : b1.length + b2.length ≤ 2 ^ 64)
    (hm : (bytes p b1 ⋆ bytes (p + BitVec.ofNat 64 b1.length) b2 ⋆ R) m) :
    (bytes p (b1 ++ b2) ⋆ R) m := by
  have hm' : ((bytes p b1 ⋆ bytes (p + BitVec.ofNat 64 b1.length) b2) ⋆ R) m := by fperm hm
  have hsp := eq_append_At p b1 b2 h64
  dsimp only [bytes] at hm' ⊢
  rw [← hsp] at hm'; exact hm'

private theorem bytes_to_array64_prefix {p : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : 8 * k ≤ bs.length) (h60 : bs.length < 2 ^ 60)
    (hm : (bytes p bs ⋆ R) m) :
    ∃ ws : List (BitVec 64),
      ws.length = k ∧
      BytesWord.wordsToBytes64 ws = bs.take (8 * k) ∧
      (array64 p ws ⋆ bytes (p + BitVec.ofNat 64 (8 * k)) (bs.drop (8 * k)) ⋆ R) m := by
  rw [bytes_split_at p bs (8 * k) hk (by omega)] at hm
  let ws := BytesWord.bytesToWords64 (bs.take (8 * k))
  have htk : (bs.take (8 * k)).length = 8 * k := List.length_take_of_le hk
  have hwsL : ws.length = k := by rw [BytesWord.bytesToWords64_length, htk]; omega
  have hwsB : BytesWord.wordsToBytes64 ws = bs.take (8 * k) :=
    BytesWord.wordsToBytes64_bytesToWords64 (by rw [htk]; omega)
  have ha : array64 p ws = bytes p (bs.take (8 * k)) := by
    rw [BytesWord.array64_eq_bytes_wordsToBytes64 p ws (by omega), hwsB]
  rw [← ha] at hm
  exact ⟨ws, hwsL, hwsB, by fperm hm⟩

private theorem array64_prefix_to_bytes {p : BitVec 64} {ws : List (BitVec 64)} {tail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h60 : 8 * ws.length + tail.length < 2 ^ 60)
    (hm : (array64 p ws ⋆ bytes (p + BitVec.ofNat 64 (8 * ws.length)) tail ⋆ R) m) :
    (bytes p (BytesWord.wordsToBytes64 ws ++ tail) ⋆ R) m := by
  rw [BytesWord.array64_eq_bytes_wordsToBytes64 p ws (by omega)] at hm
  have hwL : (BytesWord.wordsToBytes64 ws).length = 8 * ws.length :=
    BytesWord.wordsToBytes64_length ws
  rw [← hwL] at hm
  exact bytes_join_at (by rw [hwL]; omega) hm

private theorem bytes_to_array64_full {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hmod : bs.length % 8 = 0) (h60 : bs.length < 2 ^ 60)
    (hm : (bytes p bs ⋆ R) m) :
    let ws := BytesWord.bytesToWords64 bs
    ws.length * 8 = bs.length ∧
    BytesWord.wordsToBytes64 ws = bs ∧
    slvs2BytesToWords64 bs = some ws ∧
    (array64 p ws ⋆ R) m := by
  intro ws
  have hwsL : ws.length * 8 = bs.length := by rw [BytesWord.bytesToWords64_length]; omega
  have hwsB : BytesWord.wordsToBytes64 ws = bs :=
    BytesWord.wordsToBytes64_bytesToWords64 hmod
  have ha : array64 p ws = bytes p bs := by
    rw [BytesWord.array64_eq_bytes_wordsToBytes64 p ws (by omega), hwsB]
  rw [← ha] at hm
  exact ⟨hwsL, hwsB, slvs2BytesToWords64_eq_some hmod, hm⟩

private theorem array_i32_to_bytes {p : BitVec 64} {xs : List (BitVec 32)} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hL : xs.length = 2 * k) (hk : k < 2 ^ 56)
    (hm : (array (t := i32) p xs ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 8 * k ∧ (bytes p bs ⋆ R) m := by
  have hev : xs.length % 2 = 0 := by omega
  rw [array_i32_eq_array64_pack p xs hev] at hm
  have hpL : (packU32ToU64 xs).length = k := by rw [packU32ToU64_length]; omega
  rw [BytesWord.array64_eq_bytes_wordsToBytes64 p (packU32ToU64 xs) (by omega)] at hm
  exact ⟨BytesWord.wordsToBytes64 (packU32ToU64 xs),
    by rw [BytesWord.wordsToBytes64_length, hpL], hm⟩

private theorem scr_bytes_to_v2f_split {scrPtr : BitVec 64} {scrBs : List UInt8}
    {nVars : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : slvs2TmpBytes + slvs2Align8 (4 * nVars) ≤ scrBs.length)
    (h60 : scrBs.length < 2 ^ 60) (hm : (bytes scrPtr scrBs ⋆ R) m) :
    ∃ (bTmp bRest : List UInt8) (v2fWs : List (BitVec 32)),
      bTmp.length = 512 ∧
      v2fWs.length = 2 * (slvs2Align8 (4 * nVars) / 8) ∧
      bRest.length = scrBs.length - (512 + slvs2Align8 (4 * nVars)) ∧
      (bytes scrPtr bTmp ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
        bytes (scrPtr + BitVec.ofNat 64 (512 + slvs2Align8 (4 * nVars))) bRest ⋆ R) m := by
  have h512 : 512 ≤ scrBs.length := by unfold slvs2TmpBytes at hLen; omega
  rw [bytes_split_at scrPtr scrBs 512 h512 (by omega)] at hm
  have hdropL : (scrBs.drop 512).length = scrBs.length - 512 := List.length_drop
  let nvW := slvs2Align8 (4 * nVars) / 8
  have ha8 : 8 * nvW = slvs2Align8 (4 * nVars) := by
    have := slvs1Align8_div8_mul8 (4 * nVars); dsimp only [nvW]; unfold slvs2Align8; omega
  have hm1 : (bytes (scrPtr + 512#64) (scrBs.drop 512) ⋆ (bytes scrPtr (scrBs.take 512) ⋆ R)) m :=
    by fperm hm
  obtain ⟨vWs64, hv64L, _, hm2⟩ :=
    bytes_to_array64_prefix (k := nvW) (by unfold slvs2TmpBytes at hLen; omega) (by omega) hm1
  rw [array64_eq_array_i32_unpack (scrPtr + 512#64) vWs64] at hm2
  have hptr : scrPtr + 512#64 + BitVec.ofNat 64 (8 * nvW) =
      scrPtr + BitVec.ofNat 64 (512 + slvs2Align8 (4 * nVars)) := by
    rw [ha8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr] at hm2
  refine ⟨scrBs.take 512, (scrBs.drop 512).drop (8 * nvW), unpackU64ToU32 vWs64,
    List.length_take_of_le h512, by rw [unpackU64ToU32_length, hv64L],
    by rw [List.length_drop, hdropL, ha8]; omega, by fperm hm2⟩

private theorem scr_v2f_split_to_bytes {scrPtr : BitVec 64} {bTmp bRest : List UInt8}
    {v2fWs : List (BitVec 32)} {nVars scrLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnv : nVars ≤ slvs2MaxVars) (hbT : bTmp.length = 512)
    (hvL : v2fWs.length = 2 * (slvs2Align8 (4 * nVars) / 8))
    (hbR : bRest.length = scrLen - (512 + slvs2Align8 (4 * nVars)))
    (hLen : 512 + slvs2Align8 (4 * nVars) ≤ scrLen) (h60 : scrLen < 2 ^ 60)
    (hm : (bytes scrPtr bTmp ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (512 + slvs2Align8 (4 * nVars))) bRest ⋆ R) m) :
    ∃ scrBs' : List UInt8, scrBs'.length = scrLen ∧ (bytes scrPtr scrBs' ⋆ R) m := by
  have ha8 : slvs2Align8 (4 * nVars) / 8 * 8 = slvs2Align8 (4 * nVars) :=
    slvs1Align8_div8_mul8 (4 * nVars)
  have hnvB : slvs2Align8 (4 * nVars) / 8 < 2 ^ 56 := by
    unfold slvs2MaxVars slvs2Align8 at *; omega
  obtain ⟨bV2f, hbVL, hm1⟩ := array_i32_to_bytes hvL hnvB
    (by fperm hm : (array (t := i32) (scrPtr + 512#64) v2fWs ⋆ _) m)
  have hptr : scrPtr + BitVec.ofNat 64 (512 + slvs2Align8 (4 * nVars)) =
      scrPtr + 512#64 + BitVec.ofNat 64 bV2f.length := by
    rw [hbVL, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  have hm2 : (bytes (scrPtr + 512#64) bV2f ⋆
      bytes (scrPtr + 512#64 + BitVec.ofNat 64 bV2f.length) bRest ⋆ (bytes scrPtr bTmp ⋆ R)) m := by
    rw [← hptr]; fperm hm1
  have hm3 := bytes_join_at (by omega) hm2
  have hm4 : (bytes scrPtr bTmp ⋆ bytes (scrPtr + BitVec.ofNat 64 bTmp.length)
      (bV2f ++ bRest) ⋆ R) m := by
    rw [hbT]; fperm hm3
  exact ⟨bTmp ++ (bV2f ++ bRest), by simp [hbT, hbVL, hbR]; omega,
    bytes_join_at (by simp [hbT, hbVL, hbR]; omega) hm4⟩

private theorem bv_add_ofNat_eq (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bytes_carve_fb64 {p : BitVec 64} {bs : List UInt8} {off n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hle : 16 * n ≤ bs.length) (h60 : bs.length < 2 ^ 60)
    (hm : (bytes (p + BitVec.ofNat 64 off) bs ⋆ R) m) :
    ∃ ws : List Fb64Word, ws.length = n ∧
      (Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 off) ws ⋆
        bytes (p + BitVec.ofNat 64 (off + 16 * n)) (bs.drop (16 * n)) ⋆ R) m := by
  rw [bytes_split_at _ bs (16 * n) hle (by omega)] at hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm : (bytes _ (bs.take (16 * n)) ⋆ _) m)
  obtain ⟨ws, hwL, hmw⟩ := slvs2Fb64ArrayAt_of_bytes n _ (bs.take (16 * n)) m1
    (List.length_take_of_le hle) (by omega) hm1
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hmw, hm2⟩
  rw [bv_add_ofNat_eq] at h0; exact ⟨ws, hwL, by fperm h0⟩

private theorem fb64_join_bytes {p : BitVec 64} {ws : List Fb64Word} {bRest : List UInt8}
    {off n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hwL : ws.length = n) (h60 : 16 * n + bRest.length < 2 ^ 60)
    (hm : (Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 off) ws ⋆
      bytes (p + BitVec.ofNat 64 (off + 16 * n)) bRest ⋆ R) m) :
    ∃ b' : List UInt8, b'.length = 16 * n + bRest.length ∧
      (bytes (p + BitVec.ofNat 64 off) b' ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm : (Slvs2Fb64ArrayAt _ ws ⋆ _) m)
  obtain ⟨b0, hb0L, hmb0⟩ := slvs2Fb64ArrayAt_to_bytes _ ws m1 (by omega) hm1
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hmb0, hm2⟩
  have hptr : p + BitVec.ofNat 64 (off + 16 * n) =
      p + BitVec.ofNat 64 off + BitVec.ofNat 64 b0.length := by
    rw [hb0L, hwL, bv_add_ofNat_eq]
  rw [hptr] at h0
  exact ⟨b0 ++ bRest, by simp [hb0L, hwL], bytes_join_at (by rw [hb0L, hwL]; omega) (by fperm h0)⟩

private theorem scr_split_to_scrMem {scrPtr : BitVec 64} {P : Slvs2Problem} (hPV : P.Valid)
    {bTmp bRest : List UInt8} {v2fWs : List (BitVec 32)} {scrLen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hbT : bTmp.length = 512)
    (hvL : v2fWs.length = 2 * (slvs2Align8 (4 * P.nVars) / 8))
    (hbR : bRest.length = scrLen - (512 + slvs2Align8 (4 * P.nVars)))
    (hNeed : slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrLen)
    (h60 : scrLen < 2 ^ 60)
    (hm : (bytes scrPtr bTmp ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (512 + slvs2Align8 (4 * P.nVars))) bRest ⋆ R) m) :
    ∃ (tmps valWs resWs dWs jWs : List Fb64Word) (bTail : List UInt8),
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      bTail.length = scrLen - slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes ∧
      (Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
        bytes (scrPtr + BitVec.ofNat 64 (slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes))
          bTail ⋆ R) m := by
  have hNeedUnf : slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes =
      512 + slvs2Align8 (4 * P.nVars) + 16 * P.nNodes + 16 * P.mEqs +
      (if P.resOnly then 0 else 16 * P.nNodes + 16 * P.mEqs * P.mEqs) := by
    unfold slvs2ScratchBytes slvs2TmpBytes; dsimp only; rw [← hPV.hflags.2.1]; split <;> omega
  obtain ⟨mT, mRT, huT, hdT, hmT, hmRT⟩ := sep_iff.mp (by fperm hm : (bytes scrPtr bTmp ⋆ _) m)
  obtain ⟨tmps, htL, htm⟩ := slvs2Fb64ArrayAt_of_bytes 32 scrPtr bTmp mT (by omega) (by decide) hmT
  have hm1 : (bytes (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) bRest ⋆
      (Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mT, mRT, huT, hdT, htm, hmRT⟩
    unfold slvs2OffVal slvs2TmpBytes; fperm h0
  obtain ⟨valWs, hvWsL, hm2⟩ := bytes_carve_fb64 (n := P.nNodes)
    (by rw [hbR]; rw [hNeedUnf] at hNeed; split at hNeed <;> omega) (by omega) hm1
  obtain ⟨resWs, hrWsL, hm3⟩ := bytes_carve_fb64 (p := scrPtr)
    (bs := bRest.drop (16 * P.nNodes)) (off := slvs2OffRes P.nVars P.nNodes) (n := P.mEqs)
    (by simp [hbR]; rw [hNeedUnf] at hNeed; split at hNeed <;> omega)
    (by simp; omega) (by unfold slvs2OffRes; fperm hm2)
  have hm3' : (bytes (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes))
      ((bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs)) ⋆
      (Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       R)) m := by
    unfold slvs2OffD; fperm hm3
  by_cases hro : P.resOnly = true
  · have hOffEq : slvs2OffD P.nVars P.mEqs P.nNodes =
        slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes := by
      rw [hNeedUnf, ite_eq_left hro]; unfold slvs2OffD slvs2OffRes slvs2OffVal slvs2TmpBytes; omega
    refine ⟨tmps, valWs, resWs, [], [], (bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs),
      ⟨htL, hvL, hvWsL, hrWsL, fun hf => absurd hro (by rw [hf]; decide)⟩,
      by simp [hbR, ← hOffEq]; unfold slvs2OffD slvs2OffRes slvs2OffVal slvs2TmpBytes; omega, ?_⟩
    unfold Slvs2ScrMem; rw [ite_eq_left hro, ← hOffEq]; fperm hm3'
  · rw [ite_eq_right hro] at hNeedUnf
    obtain ⟨dWs, hdWsL, hm4⟩ := bytes_carve_fb64 (p := scrPtr)
      (bs := (bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs))
      (off := slvs2OffD P.nVars P.mEqs P.nNodes) (n := P.nNodes)
      (by simp [hbR]; omega) (by simp; omega) hm3'
    obtain ⟨jWs, hjWsL, hm5⟩ := bytes_carve_fb64 (p := scrPtr)
      (bs := ((bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs)).drop (16 * P.nNodes))
      (off := slvs2OffJ P.nVars P.mEqs P.nNodes) (n := P.mEqs * P.mEqs)
      (by simp [hbR, ← Nat.mul_assoc]; omega) (by simp; omega)
      (by unfold slvs2OffJ; fperm hm4)
    have hOffEnd : slvs2OffJ P.nVars P.mEqs P.nNodes + 16 * (P.mEqs * P.mEqs) =
        slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes := by
      rw [hNeedUnf]; unfold slvs2OffJ slvs2OffD slvs2OffRes slvs2OffVal slvs2TmpBytes
      rw [Nat.mul_assoc 16 P.mEqs P.mEqs]; omega
    refine ⟨tmps, valWs, resWs, dWs, jWs,
      (((bRest.drop (16 * P.nNodes)).drop (16 * P.mEqs)).drop (16 * P.nNodes)).drop
        (16 * (P.mEqs * P.mEqs)),
      ⟨htL, hvL, hvWsL, hrWsL, fun _ => ⟨hdWsL, hjWsL⟩⟩,
      by simp [hbR, hNeedUnf, Nat.mul_assoc 16 P.mEqs P.mEqs]; omega, ?_⟩
    unfold Slvs2ScrMem; rw [ite_eq_right hro, ← hOffEnd]; fperm hm5

private theorem scrMem_to_bytes {scrPtr : BitVec 64} {P : Slvs2Problem} (hPV : P.Valid)
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {bTail : List UInt8} {scrLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLens : Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs)
    (hbTail : bTail.length = scrLen - slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes)
    (hNeed : slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrLen)
    (h60 : scrLen < 2 ^ 60)
    (hm : (Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes))
        bTail ⋆ R) m) :
    ∃ scrBs' : List UInt8, scrBs'.length = scrLen ∧ (bytes scrPtr scrBs' ⋆ R) m := by
  have hNeedUnf : slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes =
      512 + slvs2Align8 (4 * P.nVars) + 16 * P.nNodes + 16 * P.mEqs +
      (if P.resOnly then 0 else 16 * P.nNodes + 16 * P.mEqs * P.mEqs) := by
    unfold slvs2ScratchBytes slvs2TmpBytes; dsimp only; rw [← hPV.hflags.2.1]; split <;> omega
  unfold Slvs2ScrMem at hm
  obtain ⟨mT, mRT, huT, hdT, hmT, hmRT⟩ :=
    sep_iff.mp (by fperm hm : (Slvs2Fb64ArrayAt scrPtr tmps ⋆ _) m)
  obtain ⟨bT, hbTL, hmbT⟩ := slvs2Fb64ArrayAt_to_bytes scrPtr tmps mT (by rw [hLens.1]; decide) hmT
  have hm0 := sep_iff.mpr ⟨mT, mRT, huT, hdT, hmbT, hmRT⟩
  have hTail : ∃ bD : List UInt8,
      bD.length = scrLen - (512 + slvs2Align8 (4 * P.nVars) + 16 * P.nNodes + 16 * P.mEqs) ∧
      (bytes scrPtr bT ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       bytes (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) bD ⋆ R) m := by
    by_cases hro : P.resOnly = true
    · rw [ite_eq_left hro] at hm0
      have hOff : slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes =
          slvs2OffD P.nVars P.mEqs P.nNodes := by
        rw [hNeedUnf, ite_eq_left hro]
        unfold slvs2OffD slvs2OffRes slvs2OffVal slvs2TmpBytes; omega
      rw [hOff] at hm0 hbTail
      exact ⟨bTail, by rw [hbTail]; unfold slvs2OffD slvs2OffRes slvs2OffVal slvs2TmpBytes; omega,
        by fperm hm0⟩
    · have hroF : P.resOnly = false := Bool.eq_false_iff.mpr hro
      rw [ite_eq_right hro] at hm0 hNeedUnf
      have hdL := (hLens.2.2.2.2 hroF).1; have hjL := (hLens.2.2.2.2 hroF).2
      have hOffEnd : slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes =
          slvs2OffJ P.nVars P.mEqs P.nNodes + 16 * (P.mEqs * P.mEqs) := by
        rw [hNeedUnf]; unfold slvs2OffJ slvs2OffD slvs2OffRes slvs2OffVal slvs2TmpBytes
        rw [Nat.mul_assoc 16 P.mEqs P.mEqs]; omega
      rw [hOffEnd] at hm0
      have hNeedM : 512 + slvs2Align8 (4 * P.nVars) + 16 * P.nNodes + 16 * P.mEqs +
          (16 * P.nNodes + 16 * (P.mEqs * P.mEqs)) ≤ scrLen := by
        rw [hNeedUnf, Nat.mul_assoc 16 P.mEqs P.mEqs] at hNeed; exact hNeed
      have hbTailM : bTail.length = scrLen - (512 + slvs2Align8 (4 * P.nVars) + 16 * P.nNodes +
          16 * P.mEqs + (16 * P.nNodes + 16 * (P.mEqs * P.mEqs))) := by
        rw [hbTail, hNeedUnf, Nat.mul_assoc 16 P.mEqs P.mEqs]
      obtain ⟨bJ, hbJL, hmJ⟩ := fb64_join_bytes (p := scrPtr) (bRest := bTail)
        (off := slvs2OffJ P.nVars P.mEqs P.nNodes) hjL (by omega) (by fperm hm0)
      obtain ⟨bD, hbDL, hmD⟩ := fb64_join_bytes (p := scrPtr) (bRest := bJ)
        (off := slvs2OffD P.nVars P.mEqs P.nNodes) hdL (by omega)
        (by unfold slvs2OffJ at hmJ; fperm hmJ)
      exact ⟨bD, by omega, by fperm hmD⟩
  obtain ⟨bD, hbDL, hmD⟩ := hTail
  obtain ⟨bRD, hbRDL, hmRD⟩ := fb64_join_bytes hLens.2.2.2.1 (by rw [hbDL]; omega)
    (by unfold slvs2OffD at hmD; fperm hmD)
  obtain ⟨bVRD, hbVRDL, hmVRD⟩ := fb64_join_bytes hLens.2.2.1 (by rw [hbRDL]; omega)
    (by unfold slvs2OffRes at hmRD; fperm hmRD)
  refine scr_v2f_split_to_bytes (bRest := bVRD) (nVars := P.nVars) (scrLen := scrLen)
    hPV.hnVars.2 (by rw [hbTL, hLens.1]; rfl) hLens.2.1
    (by rw [hbVRDL, hbRDL, hbDL]; rw [hNeedUnf] at hNeed; split at hNeed <;> omega)
    (by rw [hNeedUnf] at hNeed; split at hNeed <;> omega) h60 ?_
  unfold slvs2OffVal slvs2TmpBytes at hmVRD; fperm hmVRD

/-! ## 2. Pure Wire-Validation & Certification-Witness Assembly Lemmas -/

private theorem slvs2ExpectedBytes_mod8_and_ge64 {fl nv me nn nc ng : Nat}
    (hne : slvs2ExpectedBytes fl nv me nn nc ng ≠ 0) :
    slvs2ValidDims fl nv me nn nc ng = true ∧
    64 ≤ slvs2ExpectedBytes fl nv me nn nc ng ∧
    slvs2ExpectedBytes fl nv me nn nc ng % 8 = 0 ∧
    slvs2ExpectedBytes fl nv me nn nc ng < 2 ^ 60 := by
  have hval : slvs2ValidDims fl nv me nn nc ng = true :=
    Classical.byContradiction fun h => by
      have hf : slvs2ValidDims fl nv me nn nc ng = false := Bool.eq_false_iff.mpr h
      unfold slvs2ExpectedBytes at hne; rw [hf] at hne; exact hne rfl
  refine ⟨hval, ?_, ?_, ?_⟩
  · unfold slvs2ExpectedBytes slvs2PayloadBytesRaw slvs2HdrBytes
    rw [ite_eq_left hval]; dsimp only; split <;> omega
  · unfold slvs2ExpectedBytes slvs2PayloadBytesRaw slvs2HdrBytes slvs2Align8
    rw [ite_eq_left hval]; dsimp only
    have hm8 : 8 * me * me % 8 = 0 := by rw [Nat.mul_assoc]; exact Nat.mul_mod_right 8 _
    split <;> split <;> (try split) <;> omega
  · unfold slvs2ExpectedBytes slvs2PayloadBytesRaw slvs2HdrBytes slvs2Align8
    rw [ite_eq_left hval]; dsimp only
    unfold slvs2ValidDims slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts slvs2MaxGuards
      at hval
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq] at hval
    have hngLe : ng ≤ 2048 := by
      have h1 := hval.2
      by_cases hbg : ((fl / 2) % 2 == 1) = true
      · rw [ite_eq_left hbg] at h1; simp only [decide_eq_false_iff_not] at h1; omega
      · rw [ite_eq_right hbg] at h1; simp only [bne_eq_false_iff_eq] at h1; omega
    have hm8 : 8 * me * me ≤ 8 * 2048 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    split <;> split <;> (try split) <;> omega

private theorem slvs2ScratchBytes_lt60 {fl nv me nn : Nat}
    (hnv : nv ≤ slvs2MaxVars) (hme : me ≤ slvs2MaxEqs) (hnn : nn ≤ slvs2MaxNodes) :
    slvs2ScratchBytes fl nv me nn < 2 ^ 60 := by
  unfold slvs2ScratchBytes slvs2TmpBytes slvs2Align8
    slvs2MaxVars slvs2MaxEqs slvs2MaxNodes at *
  dsimp only
  have hmm : 16 * me * me ≤ 16 * 2048 * 2048 := Nat.mul_le_mul (by omega) (by omega)
  split <;> omega

private theorem slvs2CheckBytesWitness_of_ne_ok {rc : BitVec 64} {inBs outBs : List UInt8}
    (hne1 : rc ≠ slvs1OkKrawczyk) (hne2 : rc ≠ slvs1OkResidual) :
    Slvs2CheckBytesWitness rc inBs outBs :=
  ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩

private theorem readU64LE_eq_bytesToWords64_getD {inBs : List UInt8} {k : Nat}
    (hk : k < (BytesWord.bytesToWords64 inBs).length) :
    BytesWord.readU64LE inBs (8 * k) = (BytesWord.bytesToWords64 inBs).getD k 0#64 := by
  have hk' : k < inBs.length / 8 := by rw [BytesWord.bytesToWords64_length] at hk; exact hk
  simp only [List.getD, BytesWord.bytesToWords64, List.getElem?_map,
    List.getElem?_range hk', Option.map_some, Option.getD_some]

private theorem ofInt64_ofBytes_eq_getD {inBs : List UInt8} {k : Nat}
    (hk : k < (BytesWord.bytesToWords64 inBs).length) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * k) inBs))) =
      (BytesWord.bytesToWords64 inBs).getD k 0#64 := by
  rw [BytesWord.ofInt64_ofBytes_take8_eq, readU64LE_eq_bytesToWords64_getD hk]

private theorem ofInt32_ofBytes_eq_getU32 {inBs : List UInt8} {j : Nat}
    (hj : j / 2 < (BytesWord.bytesToWords64 inBs).length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop (4 * j) inBs))) =
      BitVec.ofNat 32 (slvs2GetU32 (BytesWord.bytesToWords64 inBs) 0 j) := by
  rw [BytesWord.ofInt32_ofBytes_take4_eq]
  have hget := (readU64LE_eq_bytesToWords64_getD hj).symm
  unfold slvs2GetU32; simp only [Nat.zero_add, hget]
  let w := BytesWord.readU64LE inBs (8 * (j / 2))
  have hb : ∀ (idx : Nat), idx < 8 →
      BytesWord.byteOf w idx = inBs.getD (8 * (j / 2) + idx) 0 := by
    intro idx hlt; unfold w BytesWord.readU64LE
    have hbp := BytesWord.byteOf_packU64LE
      (inBs.getD (8 * (j / 2)) 0) (inBs.getD (8 * (j / 2) + 1) 0)
      (inBs.getD (8 * (j / 2) + 2) 0) (inBs.getD (8 * (j / 2) + 3) 0)
      (inBs.getD (8 * (j / 2) + 4) 0) (inBs.getD (8 * (j / 2) + 5) 0)
      (inBs.getD (8 * (j / 2) + 6) 0) (inBs.getD (8 * (j / 2) + 7) 0)
    rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7
        by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
  have hbHi : ∀ k : Nat, k < 4 →
      BytesWord.byteOf ((w >>> 32).setWidth 32) k = BytesWord.byteOf w (k + 4) := by
    intro k hk; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [BytesWord.byteOf_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have hwL := w.isLt
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
  rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    rw [show 4 * j = 8 * (j / 2) by omega]
    have hp : BytesWord.readU32LE inBs (8 * (j / 2)) = w.setWidth 32 := by
      unfold BytesWord.readU32LE
      have h0 := hb 0 (by decide); rw [Nat.add_zero] at h0
      rw [← h0, ← hb 1 (by decide), ← hb 2 (by decide), ← hb 3 (by decide),
        ← hbLo 0 (by decide), ← hbLo 1 (by decide), ← hbLo 2 (by decide), ← hbLo 3 (by decide)]
      exact BytesWord.packU32LE_byteOf (w.setWidth 32)
    rw [hp]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod]
  · simp only [hodd, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [show 4 * j = 8 * (j / 2) + 4 by omega]
    have hp : BytesWord.readU32LE inBs (8 * (j / 2) + 4) = (w >>> 32).setWidth 32 := by
      unfold BytesWord.readU32LE
      rw [show 8 * (j / 2) + 4 + 1 = 8 * (j / 2) + 5 by omega,
          show 8 * (j / 2) + 4 + 2 = 8 * (j / 2) + 6 by omega,
          show 8 * (j / 2) + 4 + 3 = 8 * (j / 2) + 7 by omega,
          ← hb 4 (by decide), ← hb 5 (by decide), ← hb 6 (by decide), ← hb 7 (by decide),
          ← hbHi 0 (by decide), ← hbHi 1 (by decide), ← hbHi 2 (by decide), ← hbHi 3 (by decide)]
      exact BytesWord.packU32LE_byteOf ((w >>> 32).setWidth 32)
    rw [hp]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]

private theorem slvs2_check_header_of_checks {ws : List (BitVec 64)}
    (h8 : 8 ≤ ws.length)
    (hMagVer : (slvs2GetU32 ws 0 0 = slvs2MagicV1 ∧ slvs2GetU32 ws 0 1 = slvs2VersionV1) ∨
      (slvs2GetU32 ws 0 0 = slvs2Magic ∧ slvs2GetU32 ws 0 1 = slvs2Version))
    (hRes : ws.getD 7 0#64 = 0#64)
    (hExpNe : slvs2ExpectedBytes (slvs2GetU32 ws 0 2) (slvs2GetU32 ws 0 3) (slvs2GetU32 ws 0 4)
      (slvs2GetU32 ws 0 5) (slvs2GetU32 ws 0 6) (slvs2GetU32 ws 0 7) ≠ 0)
    (hTotEq : (ws.getD 6 0#64).toNat = slvs2ExpectedBytes (slvs2GetU32 ws 0 2)
      (slvs2GetU32 ws 0 3) (slvs2GetU32 ws 0 4) (slvs2GetU32 ws 0 5)
      (slvs2GetU32 ws 0 6) (slvs2GetU32 ws 0 7))
    (hLenEq : ws.length * 8 = slvs2ExpectedBytes (slvs2GetU32 ws 0 2)
      (slvs2GetU32 ws 0 3) (slvs2GetU32 ws 0 4) (slvs2GetU32 ws 0 5)
      (slvs2GetU32 ws 0 6) (slvs2GetU32 ws 0 7))
    (hEps : slvs2F64IsNonneg (ws.getD 4 0#64) = true)
    (hKPos : (slvs2GetU32 ws 0 2 % 2 == 1) = false → slvs2F64IsPos (ws.getD 5 0#64) = true)
    (hKLt1 : slvs2F64LtOne (ws.getD 5 0#64) = true) :
    slvs2CheckHeader ws = true := by
  have hval := (slvs2ExpectedBytes_mod8_and_ge64 hExpNe).1
  unfold slvs2ValidDims slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts slvs2MaxGuards
    at hval
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq] at hval
  unfold slvs2CheckHeader slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts slvs2MaxGuards
  rw [ite_eq_right (by omega)]
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hMagVer, hRes⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
    ?_⟩, ⟨hExpNe, hTotEq, hLenEq⟩⟩, hEps⟩, ?_⟩, hKLt1⟩
  · by_cases hbg : (slvs2GetU32 ws 0 2 / 2) % 2 = 1
    · rw [ite_eq_left hbg]
      have h1 := hval.2; rw [ite_eq_left (beq_iff_eq.mpr hbg)] at h1
      simp only [decide_eq_false_iff_not] at h1; exact decide_eq_true (by omega)
    · rw [ite_eq_right hbg]
      have h1 := hval.2; rw [ite_eq_right (by intro h; exact hbg (beq_iff_eq.mp h))] at h1
      simp only [bne_eq_false_iff_eq] at h1; exact decide_eq_true h1
  · by_cases hro : slvs2GetU32 ws 0 2 % 2 = 1
    · rw [ite_eq_left hro]
    · rw [ite_eq_right hro]; exact hKPos (by simp [hro])

private theorem hdr_dims_of_checkHeader {ws : List (BitVec 64)}
    (hhdr : slvs2CheckHeader ws = true) :
    8 ≤ ws.length ∧
    slvs2GetU32 ws 0 2 < 4 ∧
    1 ≤ slvs2GetU32 ws 0 3 ∧ slvs2GetU32 ws 0 3 ≤ slvs2MaxVars ∧
    1 ≤ slvs2GetU32 ws 0 4 ∧ slvs2GetU32 ws 0 4 ≤ slvs2MaxEqs ∧
    slvs2GetU32 ws 0 4 ≤ slvs2GetU32 ws 0 3 ∧
    1 ≤ slvs2GetU32 ws 0 5 ∧ slvs2GetU32 ws 0 5 ≤ slvs2MaxNodes ∧
    slvs2GetU32 ws 0 6 ≤ slvs2MaxConsts := by
  have h8 : 8 ≤ ws.length := by
    unfold slvs2CheckHeader at hhdr
    by_cases hlt : ws.length < 8
    · rw [ite_eq_left hlt] at hhdr; cases hhdr
    · omega
  have h := slvs2CheckHeader_sound hhdr
  exact ⟨h8, h.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.1.1, h.2.2.2.1.2.1, h.2.2.2.1.2.2,
    h.2.2.2.2.1.1, h.2.2.2.2.1.2, h.2.2.2.2.2.1⟩

private theorem decode_problem_of_dag_and_vars {ws : List (BitVec 64)} {v2fWs : List (BitVec 32)}
    (hhdr : slvs2CheckHeader ws = true)
    (hvL : v2fWs.length = 2 * (slvs2Align8 (4 * slvs2GetU32 ws 0 3) / 8))
    (hNodes : (List.finRange (slvs2GetU32 ws 0 5)).all
      (fun i => slvs2CheckNodeWord ws (slvs2MaxOpOfWords ws)
        (slvs2GetU32 ws 0 3) (slvs2GetU32 ws 0 6) i.val) = true)
    (hConsts : (List.finRange (slvs2GetU32 ws 0 6)).all
      (fun k => f64BitsIsFinite (ws.getD (8 + 2 * slvs2GetU32 ws 0 5 + k.val) 0#64)) = true)
    (hEqR : (List.finRange (slvs2GetU32 ws 0 4)).all
      (fun r => decide (slvs2GetU32 ws (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6) r.val <
        slvs2GetU32 ws 0 5)) = true)
    (hGuardR : ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = true →
      (List.finRange (slvs2GetU32 ws 0 7)).all (fun g =>
        decide (slvs2GetU32 ws
          (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
            2 * (slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) +
            slvs2GetU32 ws 0 3 + slvs2GetU32 ws 0 4 +
            (if (slvs2GetU32 ws 0 2 % 2 == 1) = true then 0
             else slvs2GetU32 ws 0 4 * slvs2GetU32 ws 0 4) + slvs2GetU32 ws 0 3)
          g.val < slvs2GetU32 ws 0 5)) = true)
    (hFreeB : (List.finRange (slvs2GetU32 ws 0 4)).all (fun c =>
      decide (slvs2GetU32 ws
        (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
          slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) c.val < slvs2GetU32 ws 0 3)) = true)
    (hFreeInj : (List.finRange (slvs2GetU32 ws 0 4)).all (fun c1 =>
      (List.finRange (slvs2GetU32 ws 0 4)).all (fun c2 =>
        decide (slvs2GetU32 ws
          (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
            slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) c1.val =
          slvs2GetU32 ws
          (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
            slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) c2.val → c1 = c2))) = true)
    (hBaseV : slvs2CheckPayloadBaseVecs ws (slvs2GetU32 ws 0 2 % 2 == 1)
      (slvs2GetU32 ws 0 3) (slvs2GetU32 ws 0 4)
      (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
        slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8 +
        slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) = true)
    (hGdtV : ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = true →
      (List.finRange (slvs2GetU32 ws 0 3)).all (fun k =>
        slvs2F64IsNonneg (ws.getD
          (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
            slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8 +
            slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8 +
            slvs2GetU32 ws 0 3 + slvs2GetU32 ws 0 4 +
            (if (slvs2GetU32 ws 0 2 % 2 == 1) = true then 0
             else slvs2GetU32 ws 0 4 * slvs2GetU32 ws 0 4) + k.val) 0#64)) = true ∧
      (List.finRange (slvs2GetU32 ws 0 4)).all (fun c =>
        slvs2F64IsZero (ws.getD
          (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
            slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8 +
            slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8 +
            slvs2GetU32 ws 0 3 + slvs2GetU32 ws 0 4 +
            (if (slvs2GetU32 ws 0 2 % 2 == 1) = true then 0
             else slvs2GetU32 ws 0 4 * slvs2GetU32 ws 0 4) +
            slvs2GetU32 ws (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
              slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) c.val) 0#64)) = true)
    (hV2fFix : ∀ k : Nat, k < slvs2GetU32 ws 0 3 →
      (∀ c : Fin (slvs2GetU32 ws 0 4),
        slvs2GetU32 ws (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
          slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) c.val ≠ k) →
        v2fWs.getD k 0#32 = 0xFFFFFFFF#32)
    (hV2fFree : ∀ c : Fin (slvs2GetU32 ws 0 4),
      v2fWs.getD (slvs2GetU32 ws (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
        slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) c.val) 0#32 = BitVec.ofNat 32 c.val) :
    ∃ P : Slvs2Problem,
      Slvs2ValidInput ws P ∧ P.Valid ∧ Slvs2V2fMatches P v2fWs ∧
      P.flags = slvs2GetU32 ws 0 2 ∧ P.nVars = slvs2GetU32 ws 0 3 ∧
      P.mEqs = slvs2GetU32 ws 0 4 ∧ P.nNodes = slvs2GetU32 ws 0 5 ∧
      P.nConsts = slvs2GetU32 ws 0 6 ∧ P.nGuards = slvs2GetU32 ws 0 7 := by
  have hdims := hdr_dims_of_checkHeader hhdr
  have hpay : slvs2CheckPayload ws (slvs2MaxOpOfWords ws) (slvs2GetU32 ws 0 2) (slvs2GetU32 ws 0 3)
      (slvs2GetU32 ws 0 4) (slvs2GetU32 ws 0 5) (slvs2GetU32 ws 0 6) (slvs2GetU32 ws 0 7) =
      true := by
    unfold slvs2CheckPayload slvs2CheckPayloadCore slvs2CheckPayloadGdtVecs
    dsimp only; simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hNodes, hConsts⟩, hEqR⟩, hFreeB⟩, hFreeInj⟩, hBaseV⟩, ?_⟩
    by_cases hbg : ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = true
    · rw [ite_eq_left hbg]; simp only [Bool.and_eq_true]
      have h2m : slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8 +
          slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8 =
          2 * (slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) := by omega
      have hG := hGdtV hbg
      have hGR := hGuardR hbg
      refine ⟨⟨hG.1, hG.2⟩, ?_⟩
      simpa [h2m, Nat.add_assoc] using hGR
    · rw [ite_eq_right hbg]
  have hdec : ∃ P : Slvs2Problem, decodeSlvs2Words ws = some P := by
    unfold decodeSlvs2Words
    rw [ite_eq_left hhdr]
    have hnnPos : 0 < slvs2GetU32 ws 0 5 := by omega
    have hnvPos : 0 < slvs2GetU32 ws 0 3 := by omega
    rw [dite_eq_left hnnPos, dite_eq_left hnvPos]
    have hmaxEq : (if (slvs2GetU32 ws 0 0 == slvs2Magic) = true then 12 else 8) =
        slvs2MaxOpOfWords ws := rfl
    rw [hmaxEq, ite_eq_left hpay]
    exact ⟨_, rfl⟩
  obtain ⟨P, hP⟩ := hdec
  obtain ⟨hPV, hE⟩ := decodeSlvs2Words_valid_and_extract hP
  have hFl := hE.2.2.2.1; have hNv := hE.2.2.2.2.1; have hMe := hE.2.2.2.2.2.1
  have hNn := hE.2.2.2.2.2.2.1; have hNc := hE.2.2.2.2.2.2.2.1; have hNg := hE.2.2.2.2.2.2.2.2.1
  have hFreeEq := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨P, hP, hPV, ⟨by rw [hNv]; exact hvL, fun k hfix => ?_, fun c => ?_⟩,
    hFl, hNv, hMe, hNn, hNc, hNg⟩
  · refine hV2fFix k.val (by rw [← hNv]; exact k.isLt) fun c hc => ?_
    let hc' : Fin P.mEqs := ⟨c.val, by rw [hMe]; exact c.isLt⟩
    have hf := hFreeEq hc'
    have hcv : hc'.val = c.val := rfl
    rw [hcv, hNn, hNc, hMe] at hf
    exact hfix hc' (Fin.ext (by change (P.freeIdx hc').val = k.val; rw [hf]; exact hc))
  · let hc' : Fin (slvs2GetU32 ws 0 4) := ⟨c.val, by rw [← hMe]; exact c.isLt⟩
    have hf := hFreeEq c
    have hcv : c.val = hc'.val := rfl
    rw [hcv, hNn, hNc, hMe] at hf
    rw [hf]; exact hV2fFree hc'

private theorem res_witness_of_eval_res_guard {inBs outTail : List UInt8}
    {ws outWs : List (BitVec 64)} {P : Slvs2Problem} (hPV : P.Valid) {valWs : List Fb64Word}
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hV : Slvs2ValidInput ws P)
    (houtL : outWs.length = 6)
    (hMaxF : f64BitsIsFinite (outWs.getD 2 0#64) = true)
    (hMaxNN : 0 ≤ f64BitsToRat (outWs.getD 2 0#64))
    (hMaxLe : f64BitsToRat (outWs.getD 2 0#64) ≤ P.epsRes)
    (hDagOk : Slvs2DagValIvOk P.toSlvs2Dag (slvs2BoxXIv P false) (slvs2Fb64ListToKrawIv valWs))
    (hResBd : ∀ r : Fin P.mEqs,
      (fb64ToKrawIv (valWs.getD (P.eqRoots r).val slvs2Fb64IndetWord)).absMax ≤
        f64BitsToRat (outWs.getD 2 0#64))
    (hGuard : P.boxGdt = true → ∀ g : Fin P.nGuards,
      (0 : Rat) < (slvs2Fb64ListToKrawIv valWs (P.guardRoots g)).lo) :
    Slvs2CheckBytesWitness slvs1OkResidual inBs
      (BytesWord.wordsToBytes64 (outWs.set 0 slvs1OkResidual) ++ outTail) := by
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  have hDecIn : decodeSlvs2Bytes inBs = some P := by
    unfold decodeSlvs2Bytes; rw [← hInB, slvs2BytesToWords64_wordsToBytes64]; exact hV
  let outWs' := outWs.set 0 slvs1OkResidual
  have hOutL' : outWs'.length = 6 := by rw [List.length_set, houtL]
  have hDecOut : decodeSlvs1OutBytes (BytesWord.wordsToBytes64 outWs' ++ outTail) =
      some { status := outWs'.getD 0 0#64, dof := (outWs'.getD 1 0#64).toNat,
             maxAbsResBits := outWs'.getD 2 0#64, kappaInfBits := outWs'.getD 3 0#64,
             certRadiusBits := outWs'.getD 4 0#64, reserved := outWs'.getD 5 0#64 } := by
    rw [decodeSlvs1OutBytes_of_words hOutL']; unfold decodeSlvs1OutWords
    rw [ite_eq_right (by omega)]
  have hg0 : outWs'.getD 0 0#64 = slvs1OkResidual := by simp [outWs', List.getD, houtL]
  have hg2 : outWs'.getD 2 0#64 = outWs.getD 2 0#64 := by simp [outWs', List.getD, houtL]
  refine ⟨P, _, hDecIn, hDecOut, {
    valid := hPV
    statusEq := hg0
    maxResFin := by dsimp only; rw [hg2]; exact hMaxF
    maxResNonneg := by unfold Slvs1CertOut.maxAbsRes; dsimp only; rw [hg2]; exact hMaxNN
    maxResLeEps := by unfold Slvs1CertOut.maxAbsRes; dsimp only; rw [hg2]; exact hMaxLe
    hasValIv := ⟨slvs2Fb64ListToKrawIv valWs, hDagOk, fun r => by
      unfold Slvs1CertOut.maxAbsRes slvs2Fb64ListToKrawIv; dsimp only; rw [hg2]; exact hResBd r,
      hGuard⟩ }⟩

private theorem resWs_encl_of_res_check {P : Slvs2Problem} (hPV : P.Valid)
    {valWs resWs : List Fb64Word} (hValOk : Slvs2ValPrefixOk P false valWs P.nNodes)
    (hResEq : ∀ r : Fin P.mEqs,
      resWs.getD r.val slvs2Fb64IndetWord = valWs.getD (P.eqRoots r).val slvs2Fb64IndetWord) :
    ∀ k : Fin P.mEqs,
      let w := resWs.getD k.val slvs2Fb64IndetWord
      w.Wf ∧ w.rad_m ≠ fb64IndetRad ∧
      ∀ (x : VecC P.nVars),
        (∀ j : Fin P.nVars, CReal.inIv (x j) (slvs2BoxXIv P false j)) →
        w.Encloses (evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k)) := by
  intro k
  have hok := hValOk (P.eqRoots k) (P.eqRoots k).isLt
  have hDag := slvs2ValPrefixOk_full_to_dagValIvOk hValOk
  dsimp only; rw [hResEq k]
  refine ⟨hok.1, hok.2.1, fun x hx => ?_⟩
  have hev := (slvs2Dag_iv_eval_sound P.toSlvs2Dag (slvs2Problem_dagValid hPV)
    (slvs2BoxXIv P false) (slvs2Fb64ListToKrawIv valWs) hDag hx).2 (P.eqRoots k)
  exact fb64_encloses_of_inIv hev

private theorem kraw_witness_of_all {inBs outTail : List UInt8}
    {ws outWs : List (BitVec 64)} {P : Slvs2Problem} (hPV : P.Valid)
    {resValWs boxValWs resWs jWs : List Fb64Word}
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hV : Slvs2ValidInput ws P)
    (hroF : P.resOnly = false) (houtL : outWs.length = 6)
    (hMaxF : f64BitsIsFinite (outWs.getD 2 0#64) = true)
    (hMaxNN : 0 ≤ f64BitsToRat (outWs.getD 2 0#64))
    (hMaxLe : f64BitsToRat (outWs.getD 2 0#64) ≤ P.epsRes)
    (hResDagOk : Slvs2DagValIvOk P.toSlvs2Dag (slvs2BoxXIv P false)
      (slvs2Fb64ListToKrawIv resValWs))
    (hResBd : ∀ r : Fin P.mEqs,
      (fb64ToKrawIv (resValWs.getD (P.eqRoots r).val slvs2Fb64IndetWord)).absMax ≤
        f64BitsToRat (outWs.getD 2 0#64))
    (hBoxStrict : Slvs2DagStrictValIvOk P.toSlvs2Dag (slvs2BoxXIv P true)
      (slvs2Fb64ListToKrawIv boxValWs))
    (hGuards : P.boxGdt = true → ∀ g : Fin P.nGuards,
      (0 : Rat) < (slvs2Fb64ListToKrawIv boxValWs (P.guardRoots g)).lo)
    (slopeIv : Fin P.nNodes → Fin P.mEqs → KrawIv)
    (hSlopeOk : Slvs2DagSlopeIvOk P.toSlvs2Dag P.freeIdx (slvs2Fb64ListToKrawIv boxValWs) slopeIv)
    (hSlopeEq : ∀ row col : Fin P.mEqs,
      slopeIv (P.eqRoots row) col =
        fb64ToKrawIv (jWs.getD (row.val * P.mEqs + col.val) slvs2Fb64IndetWord))
    (hKF : f64BitsIsFinite (outWs.getD 3 0#64) = true)
    (hKNN : 0 ≤ f64BitsToRat (outWs.getD 3 0#64))
    (hKLe : f64BitsToRat (outWs.getD 3 0#64) ≤ P.kappaMax)
    (hRF : f64BitsIsFinite (outWs.getD 4 0#64) = true)
    (hRGe : ∀ row : Fin P.mEqs, P.boxRad row ≤ f64BitsToRat (outWs.getD 4 0#64))
    (hRows : ∀ row : Fin P.mEqs,
      Slvs2KrawRowWitness P resWs jWs row (f64BitsToRat (outWs.getD 3 0#64))) :
    let outWs' := (outWs.set 0 slvs1OkKrawczyk).set 1 (BitVec.ofNat 64 (P.nVars - P.mEqs))
    Slvs2CheckBytesWitness slvs1OkKrawczyk inBs
      (BytesWord.wordsToBytes64 outWs' ++ outTail) := by
  intro outWs'
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  have hDecIn : decodeSlvs2Bytes inBs = some P := by
    unfold decodeSlvs2Bytes; rw [← hInB, slvs2BytesToWords64_wordsToBytes64]; exact hV
  have hOutL' : outWs'.length = 6 := by simp [outWs', houtL]
  have hDecOut : decodeSlvs1OutBytes (BytesWord.wordsToBytes64 outWs' ++ outTail) =
      some { status := outWs'.getD 0 0#64, dof := (outWs'.getD 1 0#64).toNat,
             maxAbsResBits := outWs'.getD 2 0#64, kappaInfBits := outWs'.getD 3 0#64,
             certRadiusBits := outWs'.getD 4 0#64, reserved := outWs'.getD 5 0#64 } := by
    rw [decodeSlvs1OutBytes_of_words hOutL']; unfold decodeSlvs1OutWords
    rw [ite_eq_right (by omega)]
  have hg0 : outWs'.getD 0 0#64 = slvs1OkKrawczyk := by simp [outWs', List.getD, houtL]
  have hg1 : outWs'.getD 1 0#64 = BitVec.ofNat 64 (P.nVars - P.mEqs) := by
    simp [outWs', List.getD, houtL]
  have hg2 : outWs'.getD 2 0#64 = outWs.getD 2 0#64 := by simp [outWs', List.getD, houtL]
  have hg3 : outWs'.getD 3 0#64 = outWs.getD 3 0#64 := by simp [outWs', List.getD, houtL]
  have hg4 : outWs'.getD 4 0#64 = outWs.getD 4 0#64 := by simp [outWs', List.getD, houtL]
  have hnv := hPV.hnVars; unfold slvs2MaxVars at hnv
  have hDof : (outWs'.getD 1 0#64).toNat = P.nVars - P.mEqs := by
    rw [hg1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let wIvFn : Fin P.mEqs → KrawIv := fun row => Classical.choose (hRows row)
  let eIvFn : Fin P.mEqs → Fin P.mEqs → KrawIv :=
    fun row => Classical.choose (Classical.choose_spec (hRows row))
  have hRowSpec : ∀ row : Fin P.mEqs,
      (∀ (x : VecC P.nVars), (∀ k : Fin P.nVars, CReal.inIv (x k) (slvs2BoxXIv P false k)) →
        CReal.inIv
          (finSumC fun k => CReal.ofRat (P.rMat row k) * evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))
          (wIvFn row)) ∧
      (∀ (M : MatC P.mEqs P.mEqs),
        (∀ r c : Fin P.mEqs,
          CReal.inIv (M r c)
            (fb64ToKrawIv (jWs.getD (r.val * P.mEqs + c.val) slvs2Fb64IndetWord))) →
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
    ⟨{ resValIv := slvs2Fb64ListToKrawIv resValWs
       boxValIv := slvs2Fb64ListToKrawIv boxValWs
       slopeIv := slopeIv
       wIv := wIvFn
       eIv := eIvFn },
     { valid := hPV
       notResOnly := hroF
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
         have hlt := hPV.hkappaMax.2.2; grind
       certRadFin := by dsimp only; rw [hg4]; exact hRF
       certRadGe := fun r => by unfold Slvs1CertOut.certRadius; dsimp only; rw [hg4]; exact hRGe r
       resValOk := hResDagOk
       resBound := fun r => by
         unfold Slvs1CertOut.maxAbsRes slvs2Fb64ListToKrawIv; dsimp only; rw [hg2]; exact hResBd r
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

private theorem slvs2_guards_vacuous_of_zero {P : Slvs2Problem} {valWs : List Fb64Word}
    (h0 : P.nGuards = 0) : P.boxGdt = true →
      ∀ g : Fin P.nGuards, (0 : Rat) < (slvs2Fb64ListToKrawIv valWs (P.guardRoots g)).lo :=
  fun _ g => absurd (by have := g.isLt; omega : g.val < 0) (Nat.not_lt_zero _)

private theorem slvs2_guards_vacuous_of_false {P : Slvs2Problem} {valWs : List Fb64Word}
    (hbgF : P.boxGdt = false) : P.boxGdt = true →
      ∀ g : Fin P.nGuards, (0 : Rat) < (slvs2Fb64ListToKrawIv valWs (P.guardRoots g)).lo :=
  fun hbgT => absurd hbgT (by rw [hbgF]; decide)

private theorem f64_isFinite_of_lt {u : BitVec 64}
    (hlt : (u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat) : f64BitsIsFinite u = true := by
  unfold f64BitsIsFinite f64ExpBits; exact decide_eq_true hlt

private theorem slvs2_isNonneg_of_bits {u : BitVec 64}
    (hfin : (u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat)
    (hnn : (u &&& 0x7FFFFFFFFFFFFFFF#64 = 0#64) ∨ (u >>> 63 = 0#64)) :
    slvs2F64IsNonneg u = true := by
  unfold slvs2F64IsNonneg
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨f64_isFinite_of_lt hfin, hnn⟩

private theorem slvs2_isPos_of_bits {u : BitVec 64}
    (hfin : (u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat)
    (hsgn : u >>> 63 = 0#64) (hne : u ≠ 0#64) : slvs2F64IsPos u = true := by
  unfold slvs2F64IsPos
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  exact ⟨⟨f64_isFinite_of_lt hfin, hsgn⟩, hne⟩

private theorem slvs2_ltOne_of_bits {u : BitVec 64}
    (hnn : slvs2F64IsNonneg u = true)
    (hsmall : (u &&& 0x7FFFFFFFFFFFFFFF#64 = 0#64) ∨
      u.toNat < (0x3FF0000000000000#64 : BitVec 64).toNat) :
    slvs2F64LtOne u = true := by
  unfold slvs2F64LtOne slvs2F64IsZero
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨hnn, hsmall.elim Or.inl fun hlt => Or.inr (BitVec.lt_def.mpr hlt)⟩

private theorem flag_bit1_resOnly {fl : Nat} (hfl : fl < 4) :
    ((BitVec.ofNat 32 fl).setWidth 64 &&& 1#64 ≠ 0 →
      (1 : BitVec 64) = if (fl % 2 == 1) = true then 1#64 else 0#64) ∧
    ((BitVec.ofNat 32 fl).setWidth 64 &&& 1#64 = 0 →
      (0 : BitVec 64) = if (fl % 2 == 1) = true then 1#64 else 0#64) := by
  rw [bv32_setWidth64_ofNat fl (by omega)]
  rcases (show fl = 0 ∨ fl = 1 ∨ fl = 2 ∨ fl = 3 by omega) with rfl | rfl | rfl | rfl <;>
    exact ⟨fun h => by revert h; decide, fun h => by revert h; decide⟩

private theorem flag_bit2_boxGdt {fl : Nat} (hfl : fl < 4) :
    ((BitVec.ofNat 32 fl).setWidth 64 &&& 2#64 ≠ 0 →
      (1 : BitVec 64) = if (fl / 2 % 2 == 1) = true then 1#64 else 0#64) ∧
    ((BitVec.ofNat 32 fl).setWidth 64 &&& 2#64 = 0 →
      (0 : BitVec 64) = if (fl / 2 % 2 == 1) = true then 1#64 else 0#64) := by
  rw [bv32_setWidth64_ofNat fl (by omega)]
  rcases (show fl = 0 ∨ fl = 1 ∨ fl = 2 ∨ fl = 3 by omega) with rfl | rfl | rfl | rfl <;>
    exact ⟨fun h => by revert h; decide, fun h => by revert h; decide⟩

private theorem validDims_of_expNe {fl nv me nn nc ng : Nat}
    (hne : slvs2ExpectedBytes fl nv me nn nc ng ≠ 0) :
    fl < 4 ∧ 1 ≤ nv ∧ nv ≤ slvs2MaxVars ∧ 1 ≤ me ∧ me ≤ slvs2MaxEqs ∧ me ≤ nv ∧
    1 ≤ nn ∧ nn ≤ slvs2MaxNodes ∧ nc ≤ slvs2MaxConsts := by
  have hval := (slvs2ExpectedBytes_mod8_and_ge64 hne).1
  unfold slvs2ValidDims slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at hval
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq] at hval
  omega

private theorem out_set0_to_bytes {inPtr scrPtr outPtr : BitVec 64}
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
    rw [BytesWord.array64_eq_bytes_wordsToBytes64 inPtr ws (by omega), hInB] at hm
    rw [hOutL']; fperm hm
  have hm2 := array64_prefix_to_bytes (by rw [hOutL']; simp; omega)
    (by fperm hm1 : (array64 outPtr (outWs.set 0 rc) ⋆
      bytes (outPtr + BitVec.ofNat 64 (8 * (outWs.set 0 rc).length)) (outBs.drop 48) ⋆ _) m')
  exact ⟨by simp [BytesWord.wordsToBytes64_length, hOutL']; omega, by fperm hm2⟩

private theorem out_set01_to_bytes {inPtr scrPtr outPtr : BitVec 64}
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
    rw [BytesWord.array64_eq_bytes_wordsToBytes64 inPtr ws (by omega), hInB] at hm
    rw [hOutL']; fperm hm
  have hm2 := array64_prefix_to_bytes (by rw [hOutL']; simp; omega)
    (by fperm hm1 : (array64 outPtr ((outWs.set 0 rc).set 1 dof) ⋆
      bytes (outPtr + BitVec.ofNat 64 (8 * ((outWs.set 0 rc).set 1 dof).length))
        (outBs.drop 48) ⋆ _) m')
  exact ⟨by simp [BytesWord.wordsToBytes64_length, hOutL']; omega, by fperm hm2⟩

private theorem wp_group0_seq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (Inv : Mem 64 → Prop)
    (hcont : ∀ m', Inv m' → wp Γ Q X cont m')
    (hentry : ∀ J : Cont [], (∀ m', Inv m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) entry) m :=
  wp_join_state0 (α := Unit) (Inv := fun _ m' => Inv m')
    (fun _ _ m' h => hcont m' h) (fun J hJ => hentry J fun m' h => hJ () m' h)

private theorem slvs2_f64_isNonneg_false_of_not_lt {u : BitVec 64}
    (h : ¬(u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat) :
    slvs2F64IsNonneg u = false := by
  unfold slvs2F64IsNonneg f64BitsIsFinite f64ExpBits
  have h' : ¬(u >>> 52 &&& 2047#64).toNat < 2047 := h
  rw [decide_eq_false h']; rfl

private theorem slvs2_f64_isNonneg_false_of_neg {u : BitVec 64}
    (hz : u &&& 0x7FFFFFFFFFFFFFFF#64 ≠ 0#64) (hs : u >>> 63 ≠ 0#64) :
    slvs2F64IsNonneg u = false := by
  unfold slvs2F64IsNonneg
  simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact Or.inr ⟨hz, hs⟩

private theorem slvs2_f64_isPos_false_of_not_lt {u : BitVec 64}
    (h : ¬(u >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat) :
    slvs2F64IsPos u = false := by
  unfold slvs2F64IsPos f64BitsIsFinite f64ExpBits
  have h' : ¬(u >>> 52 &&& 2047#64).toNat < 2047 := h
  rw [decide_eq_false h']; rfl

private theorem slvs2_f64_isPos_false_of_neg {u : BitVec 64} (hs : u >>> 63 ≠ 0#64) :
    slvs2F64IsPos u = false := by
  unfold slvs2F64IsPos
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact Or.inl (Or.inr hs)

private theorem slvs2_f64_isPos_false_of_zero {u : BitVec 64} (hz : u = 0#64) :
    slvs2F64IsPos u = false := by
  unfold slvs2F64IsPos; rw [hz]; decide

private theorem slvs2_f64_ltOne_false_of_not_nn {u : BitVec 64} (h : slvs2F64IsNonneg u = false) :
    slvs2F64LtOne u = false := by
  unfold slvs2F64LtOne; rw [h]; rfl

private theorem slvs2_f64_ltOne_false_of_ge {u : BitVec 64}
    (hz : u &&& 0x7FFFFFFFFFFFFFFF#64 ≠ 0#64)
    (hge : ¬u.toNat < (0x3FF0000000000000#64 : BitVec 64).toNat) :
    slvs2F64LtOne u = false := by
  unfold slvs2F64LtOne slvs2F64IsZero
  simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, BitVec.lt_def]
  exact Or.inr ⟨hz, hge⟩

private theorem scrMem_err_ret_Q {inPtr scrPtr outPtr : BitVec 64}
    {inBs scrBs outBs bTail : List UInt8} {ws outWs : List (BitVec 64)}
    {P : Slvs2Problem} (hPV : P.Valid)
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]} (rc : BitVec 64)
    (hQ : ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
      scrBs'.length = scrBs.length → outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
      Slvs2CheckBytesWitness rc inBs outBs' → Q (rc, ()) m')
    (hNe1 : rc ≠ slvs1OkKrawczyk) (hNe2 : rc ≠ slvs1OkResidual)
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hIn60 : inBs.length < 2 ^ 60)
    (hScr60 : scrBs.length < 2 ^ 60) (hOut48 : 48 ≤ outBs.length) (hOut60 : outBs.length < 2 ^ 60)
    (houtL : outWs.length = 6) (hLens : Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs)
    (hNeed : slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrBs.length)
    (hbTail : bTail.length = scrBs.length - slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes)) bTail ⋆
      array64 outPtr (outWs.set 0 rc) ⋆ bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R) m') :
    Q (rc, ()) m' := by
  obtain ⟨scrBs', hScrL', hm1⟩ := scrMem_to_bytes hPV hLens hbTail hNeed hScr60
    (by fperm hm : (Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes))
        bTail ⋆ _) m')
  obtain ⟨hOutL', hm2⟩ := out_set0_to_bytes rc hInB hIn60 houtL hOut48 hOut60
    (by fperm hm1 : (array64 inPtr ws ⋆ bytes scrPtr scrBs' ⋆
      array64 outPtr (outWs.set 0 rc) ⋆ bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R) m')
  exact hQ rc scrBs' _ m' hScrL' hOutL' hm2 (slvs2CheckBytesWitness_of_ne_ok hNe1 hNe2)

private theorem dof_bv_eq {nVars mEqs : Nat} (hNv : nVars < 2 ^ 32) (hMe : mEqs ≤ nVars) :
    (BitVec.ofNat 32 nVars).setWidth 64 - (BitVec.ofNat 32 mEqs).setWidth 64 =
      BitVec.ofNat 64 (nVars - mEqs) := by
  rw [bv32_setWidth64_ofNat nVars hNv, bv32_setWidth64_ofNat mEqs (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bool_of_flagBV_ne {b : Bool}
    (hne : (if b = true then 1#64 else 0#64) ≠ 0#64) : b = true :=
  Classical.byContradiction fun hb => by rw [ite_eq_right hb] at hne; exact hne rfl

private theorem bool_of_flagBV_eq {b : Bool}
    (hz : (if b = true then 1#64 else 0#64) = 0#64) : b = false :=
  Bool.eq_false_iff.mpr fun hb => by
    rw [ite_eq_left hb] at hz; exact (by decide : (1#64 : BitVec 64) ≠ 0#64) hz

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
  rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (sym => fsteps_nogrp; tactic => rename_i m' pk hpk _ hmS; rw [hpk] at hmS; exact hmS)

private theorem wp_opt_check_guards {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inPtr scrPtr outPtr boxGdtBV ngBV rcPrev : BitVec 64}
    {inBs scrBs outBs bTail : List UInt8} {ws outWs : List (BitVec 64)}
    {P : Slvs2Problem} (hPV : P.Valid) {useBoxRad : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {cont : Expr Val Cont [i64]}
    (hChkGuard : Γ.Has "slvs2_check_guards" slvs2CheckGuardsSpec)
    (hQ : ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
      scrBs'.length = scrBs.length → outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
      Slvs2CheckBytesWitness rc inBs outBs' → Q (rc, ()) m')
    (hInB : BytesWord.wordsToBytes64 ws = inBs) (hIn60 : inBs.length < 2 ^ 60)
    (hScr60 : scrBs.length < 2 ^ 60) (hOut48 : 48 ≤ outBs.length) (hOut60 : outBs.length < 2 ^ 60)
    (houtL : outWs.length = 6) (hV : Slvs2ValidInput ws P)
    (hLens : Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs)
    (hNeed : slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrBs.length)
    (hbTail : bTail.length = scrBs.length - slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes)
    (hValOk : Slvs2ValPrefixOk P useBoxRad valWs P.nNodes)
    (hBgEq : boxGdtBV = if P.boxGdt = true then 1#64 else 0#64)
    (hNgEq : ngBV.toNat = P.nGuards) (hRc0 : rcPrev = 0#64)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      array64 outPtr outWs ⋆
      bytes (scrPtr + BitVec.ofNat 64 (slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes)) bTail ⋆
      bytes (outPtr + 48#64) (outBs.drop 48) ⋆ R) m)
    (hcont : (P.boxGdt = true →
      ∀ g : Fin P.nGuards, (0 : Rat) < (slvs2Fb64ListToKrawIv valWs (P.guardRoots g)).lo) →
      wp Γ Q X cont m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.cmp .ne i64 Ty.bool (by decide), (Arg.var boxGdtBV, Arg.imm 0, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ ⟨OpCode.cmp .ugt i64 Ty.bool (by decide), (Arg.var ngBV, Arg.imm 0, ())⟩ fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64, i64]) (bs := [i64]) "slvs2_check_guards"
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
      ∀ g : Fin P.nGuards, (0 : Rat) < (slvs2Fb64ListToKrawIv valWs (P.guardRoots g)).lo)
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
            scrMem_err_ret_Q hPV rcG hQ hNe1G hNe2G hInB hIn60 hScr60 hOut48 hOut60 houtL hLens
              hNeed hbTail (by fperm hmE)
      · tactic => rw [hc]; exact hJg () fun _ => hGOk hc
    · tactic =>
        have hNg0 : P.nGuards = 0 := by
          have hle : ¬0 < ngBV.toNat := hc
          rw [hNgEq] at hle; omega
        rw [hRc0]; exact hJg () (slvs2_guards_vacuous_of_zero hNg0)
    · tactic =>
        have hbgF : P.boxGdt = false := by
          rw [hBgEq] at hc; exact bool_of_flagBV_eq hc
        rw [hRc0]; exact hJg () (slvs2_guards_vacuous_of_false hbgF)

private theorem wp_f64_is_nonneg_bool {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (u : BitVec 64) (J : Cont [Ty.bool]) (hJ : J (slvs2F64IsNonneg u, ()) m) :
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
    · tactic => rw [slvs2_isNonneg_of_bits (by assumption) (Or.inl (by assumption))] at hJ; exact hJ
    · tactic => rw [slvs2_isNonneg_of_bits (by assumption) (Or.inr (by assumption))] at hJ; exact hJ
    · tactic => rw [slvs2_f64_isNonneg_false_of_neg (by assumption) (by assumption)] at hJ; exact hJ
    · tactic => rw [slvs2_f64_isNonneg_false_of_not_lt hc] at hJ; exact hJ

private theorem wp_f64_is_pos_bool {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (u : BitVec 64) (J : Cont [Ty.bool]) (hJ : J (slvs2F64IsPos u, ()) m) :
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
        rw [slvs2_isPos_of_bits (by assumption) (by assumption) (by assumption)] at hJ; exact hJ
    · tactic => rw [slvs2_f64_isPos_false_of_zero (by assumption)] at hJ; exact hJ
    · tactic => rw [slvs2_f64_isPos_false_of_neg (by assumption)] at hJ; exact hJ
    · tactic => rw [slvs2_f64_isPos_false_of_not_lt hc] at hJ; exact hJ

private theorem wp_f64_lt_one_bool {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (u : BitVec 64) (J : Cont [Ty.bool]) (hJ : J (slvs2F64LtOne u, ()) m) :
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
  refine wp_join1_pure_main (t := Ty.bool) (slvs2F64IsNonneg u) ?_
    (fun Jnn hJnn => wp_f64_is_nonneg_bool u Jnn hJnn)
  intro _
  sym =>
    fsteps
    · tactic => rw [slvs2_ltOne_of_bits (by assumption) (Or.inl hc)] at hJ; exact hJ
    · tactic =>
        have hnn : slvs2F64IsNonneg u = true := by assumption
        by_cases hlt : u.toNat < (0x3FF0000000000000#64).toNat
        · have hu : u.ult 4607182418800017408 = true := by
            rw [BitVec.ult]; exact decide_eq_true hlt
          rw [slvs2_ltOne_of_bits hnn (Or.inr hlt)] at hJ; rw [hu]; exact hJ
        · have hu : u.ult 4607182418800017408 = false := by
            rw [BitVec.ult]; exact decide_eq_false hlt
          rw [slvs2_f64_ltOne_false_of_ge hc hlt] at hJ; rw [hu]; exact hJ
    · tactic => rw [slvs2_f64_ltOne_false_of_not_nn hc] at hJ; exact hJ

/-! ## 3. `slvs2_check_header_wp` (fn 55) -/

public theorem slvs2_check_header_wp (Γ : Env)
    (hExpBytes : Γ.Has "slvs2_expected_bytes" slvs2ExpectedBytesSpec) :
    ∀ xs m Q X, slvs2CheckHeaderSpec xs m Q X → Func.wp Γ slvs2_check_header.body xs m Q X := by
  dsimp [slvs2_check_header]
  rintro ⟨inPtr, inLen, ⟨⟩⟩ m Q X ⟨inBs, R, hm, hInL, hIn60, hQ⟩
  unfold Func.wp slvs2_check_header_body
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd rfl h)
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0
    · tactic => exact hRet0
    ftactic =>
      rename_i ldMag ldVer ldFl ldNv ldMe ldNn ldNc ldNg ldEps ldKmax ldTot ldRes
      let maxOpBV : BitVec 64 :=
        if ldMag = BitVec.ofNat 32 slvs2MagicV1 ∧ ldVer = BitVec.ofNat 32 slvs2VersionV1
        then 8#64 else 12#64
      refine wp_join_state_pure (ts := [i64]) (α := Unit) (proj := fun _ => (maxOpBV, ()))
        (Inv := fun _ =>
          (ldMag = BitVec.ofNat 32 slvs2MagicV1 ∧ ldVer = BitVec.ofNat 32 slvs2VersionV1) ∨
          (ldMag = BitVec.ofNat 32 slvs2Magic ∧ ldVer = BitVec.ofNat 32 slvs2Version))
        (fun _ _ hMagVer => ?_) (fun Jmax hJmax => by
          sym =>
            fsteps
            all_goals tactic =>
              first
              | exact hRet0
              | (have h1 : (8#64 : BitVec 64) = maxOpBV := by
                   dsimp only [maxOpBV]; rw [ite_eq_left ⟨by assumption, by assumption⟩]
                 rw [h1]; exact hJmax () (Or.inl ⟨by assumption, by assumption⟩))
              | (have hne : ¬(ldMag = BitVec.ofNat 32 slvs2MagicV1 ∧
                     ldVer = BitVec.ofNat 32 slvs2VersionV1) := fun ⟨hm1, _⟩ => by
                   have hm2 : ldMag = BitVec.ofNat 32 slvs2Magic := by assumption
                   exact (by decide : BitVec.ofNat 32 slvs2Magic ≠ BitVec.ofNat 32 slvs2MagicV1)
                     (hm2.symm.trans hm1)
                 have h2 : (12#64 : BitVec 64) = maxOpBV := by
                   dsimp only [maxOpBV]; rw [ite_eq_right hne]
                 rw [h2]; exact hJmax () (Or.inr ⟨by assumption, by assumption⟩)))
      sym =>
        fsteps_nogrp
        · tactic => exact hRet0
        ftactic =>
          have hcRes : ldRes = 0#64 := hc
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hExpBytes _ m _ X ?_; unfold slvs2ExpectedBytesSpec; dsimp only
        fsteps_nogrp
        · tactic => exact hRet0
        · tactic => exact hRet0
        · tactic => exact hRet0
        ftactic =>
          rename_i hcExpNe hcTotEq
          have hcInEq : inLen = BitVec.ofNat 64 (slvs2ExpectedBytes (ldFl.toNat % 2 ^ 64)
              (ldNv.toNat % 2 ^ 64) (ldMe.toNat % 2 ^ 64) (ldNn.toNat % 2 ^ 64)
              (ldNc.toNat % 2 ^ 64) (ldNg.toNat % 2 ^ 64)) := hc
          have hExpNe : slvs2ExpectedBytes (ldFl.toNat % 2 ^ 64) (ldNv.toNat % 2 ^ 64)
              (ldMe.toNat % 2 ^ 64) (ldNn.toNat % 2 ^ 64) (ldNc.toNat % 2 ^ 64)
              (ldNg.toNat % 2 ^ 64) ≠ 0 := fun hz => by rw [hz] at hcExpNe; exact hcExpNe rfl
          have hExpP := slvs2ExpectedBytes_mod8_and_ge64 hExpNe
          have hInEqExp : inBs.length = slvs2ExpectedBytes (ldFl.toNat % 2 ^ 64)
              (ldNv.toNat % 2 ^ 64) (ldMe.toNat % 2 ^ 64) (ldNn.toNat % 2 ^ 64)
              (ldNc.toNat % 2 ^ 64) (ldNg.toNat % 2 ^ 64) := by
            have h1 := congrArg BitVec.toNat hcInEq
            rw [hInL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
          have hInMod8 : inBs.length % 8 = 0 := by rw [hInEqExp]; exact hExpP.2.2.1
          let ws := BytesWord.bytesToWords64 inBs
          obtain ⟨hwsL8, _, hInWords, hmInWs⟩ := bytes_to_array64_full hInMod8 hIn60 hm
          have hWs8 : 8 ≤ ws.length := by dsimp only [ws]; omega
          have hMagEq : ldMag = BitVec.ofNat 32 (slvs2GetU32 ws 0 0) := by
            change BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 0 inBs))) = _
            exact ofInt32_ofBytes_eq_getU32 (j := 0) (by omega)
          have hVerEq : ldVer = BitVec.ofNat 32 (slvs2GetU32 ws 0 1) :=
            ofInt32_ofBytes_eq_getU32 (j := 1) (by omega)
          have hFlEq : ldFl = BitVec.ofNat 32 (slvs2GetU32 ws 0 2) :=
            ofInt32_ofBytes_eq_getU32 (j := 2) (by omega)
          have hNvEq : ldNv = BitVec.ofNat 32 (slvs2GetU32 ws 0 3) :=
            ofInt32_ofBytes_eq_getU32 (j := 3) (by omega)
          have hMeEq : ldMe = BitVec.ofNat 32 (slvs2GetU32 ws 0 4) :=
            ofInt32_ofBytes_eq_getU32 (j := 4) (by omega)
          have hNnEq : ldNn = BitVec.ofNat 32 (slvs2GetU32 ws 0 5) :=
            ofInt32_ofBytes_eq_getU32 (j := 5) (by omega)
          have hNcEq : ldNc = BitVec.ofNat 32 (slvs2GetU32 ws 0 6) :=
            ofInt32_ofBytes_eq_getU32 (j := 6) (by omega)
          have hNgEq : ldNg = BitVec.ofNat 32 (slvs2GetU32 ws 0 7) :=
            ofInt32_ofBytes_eq_getU32 (j := 7) (by omega)
          have hEpsEq : ldEps = ws.getD 4 0#64 := ofInt64_ofBytes_eq_getD (k := 4) (by omega)
          have hKmaxEq : ldKmax = ws.getD 5 0#64 := ofInt64_ofBytes_eq_getD (k := 5) (by omega)
          have hTotEq : ldTot = ws.getD 6 0#64 := ofInt64_ofBytes_eq_getD (k := 6) (by omega)
          have hResEq : ldRes = ws.getD 7 0#64 := ofInt64_ofBytes_eq_getD (k := 7) (by omega)
          rw [hResEq] at hcRes; rw [hTotEq] at hcTotEq
          rw [hFlEq, hNvEq, hMeEq, hNnEq, hNcEq, hNgEq] at hExpNe hExpP hInEqExp hcTotEq
          rw [hFlEq, hEpsEq, hKmaxEq]
          have hU32Lt : ∀ j : Nat, slvs2GetU32 ws 0 j < 2 ^ 32 := fun j => by
            unfold slvs2GetU32; dsimp only
            split <;> (have := (ws.getD (0 + j / 2) 0#64).isLt; omega)
          have hMod64 : ∀ j : Nat,
              (BitVec.ofNat 32 (slvs2GetU32 ws 0 j)).toNat % 2 ^ 64 = slvs2GetU32 ws 0 j :=
            fun j => by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hU32Lt j),
                Nat.mod_eq_of_lt (by have := hU32Lt j; omega)]
          rw [hMod64 2, hMod64 3, hMod64 4, hMod64 5, hMod64 6, hMod64 7]
            at hExpNe hExpP hInEqExp hcTotEq
          have hFlLt4 : slvs2GetU32 ws 0 2 < 4 := (validDims_of_expNe hExpNe).1
          have hMagVerN :
              (slvs2GetU32 ws 0 0 = slvs2MagicV1 ∧ slvs2GetU32 ws 0 1 = slvs2VersionV1) ∨
              (slvs2GetU32 ws 0 0 = slvs2Magic ∧ slvs2GetU32 ws 0 1 = slvs2Version) := by
            rw [hMagEq, hVerEq] at hMagVer
            rcases hMagVer with ⟨hm1, hv1⟩ | ⟨hm2, hv2⟩
            · left
              have hm1' := congrArg BitVec.toNat hm1; have hv1' := congrArg BitVec.toNat hv1
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hU32Lt 0)] at hm1'
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hU32Lt 1)] at hv1'
              exact ⟨hm1', hv1'⟩
            · right
              have hm2' := congrArg BitVec.toNat hm2; have hv2' := congrArg BitVec.toNat hv2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hU32Lt 0)] at hm2'
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hU32Lt 1)] at hv2'
              exact ⟨hm2', hv2'⟩
          have hTotN : (ws.getD 6 0#64).toNat = slvs2ExpectedBytes (slvs2GetU32 ws 0 2)
              (slvs2GetU32 ws 0 3) (slvs2GetU32 ws 0 4) (slvs2GetU32 ws 0 5)
              (slvs2GetU32 ws 0 6) (slvs2GetU32 ws 0 7) := by
            have h2 := congrArg BitVec.toNat hcTotEq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2; exact h2
          refine wp_join1_pure_main (t := Ty.bool) (slvs2F64IsNonneg (ws.getD 4 0#64)) ?_
            (fun Jeps hJeps => wp_f64_is_nonneg_bool (ws.getD 4 0#64) Jeps hJeps)
          intro _
        fsteps_nogrp
        ftactic =>
          have hEpsNN : slvs2F64IsNonneg (ws.getD 4 0#64) = true := by assumption
          let resOnlyBV : BitVec 64 := if (slvs2GetU32 ws 0 2 % 2 == 1) = true then 1#64 else 0#64
          refine wp_join1_pure_main (t := i64) resOnlyBV ?_ (fun Jro hJro => by
            sym =>
              fsteps
              · tactic => rw [(flag_bit1_resOnly hFlLt4).1 hc]; exact hJro
              · tactic => rw [(flag_bit1_resOnly hFlLt4).2 hc]; exact hJro)
          intro _
        fsteps_nogrp
        ftactic =>
          refine wp_join_state0 (α := Unit)
            (Inv := fun _ ml => ml = m ∧
              ((slvs2GetU32 ws 0 2 % 2 == 1) = false → slvs2F64IsPos (ws.getD 5 0#64) = true) ∧
              slvs2F64LtOne (ws.getD 5 0#64) = true) ?_ (fun Jkm hJkm => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join1_pure_main (t := Ty.bool) (slvs2F64IsPos (ws.getD 5 0#64)) ?_
                    (fun Jkp hJkp => wp_f64_is_pos_bool (ws.getD 5 0#64) Jkp hJkp)
                  intro _
                fsteps_nogrp
                · ftactic =>
                    have hKPos : slvs2F64IsPos (ws.getD 5 0#64) = true := by assumption
                    refine wp_join1_pure_main (t := Ty.bool) (slvs2F64LtOne (ws.getD 5 0#64)) ?_
                      (fun Jk1 hJk1 => wp_f64_lt_one_bool (ws.getD 5 0#64) Jk1 hJk1)
                    intro _
                  fsteps_nogrp
                  · tactic => exact hJkm () m ⟨rfl, fun _ => hKPos, by assumption⟩
                  · tactic => exact hRet0
                · tactic => exact hRet0
              · ftactic =>
                  have hroT : (slvs2GetU32 ws 0 2 % 2 == 1) = true := bool_of_flagBV_ne hc
                  refine wp_join1_pure_main (t := Ty.bool) (slvs2F64LtOne (ws.getD 5 0#64)) ?_
                    (fun Jk1 hJk1 => wp_f64_lt_one_bool (ws.getD 5 0#64) Jk1 hJk1)
                  intro _
                fsteps_nogrp
                · tactic =>
                    exact hJkm () m
                      ⟨rfl, fun hf => absurd hroT (by rw [hf]; decide), by assumption⟩
                · tactic => exact hRet0)
          rintro _ ml _ ⟨hml, hKPos, hKLt1⟩; rw [hml]
          have hHdrOk : slvs2CheckHeader ws = true :=
            slvs2_check_header_of_checks hWs8 hMagVerN hcRes hExpNe hTotN
              (hwsL8.trans hInEqExp) hEpsNN hKPos hKLt1
          have hMaxOpEq : maxOpBV.toNat = slvs2MaxOpOfWords ws ∧
              (maxOpBV = 0#64 ∨ maxOpBV = 8#64 ∨ maxOpBV = 12#64) := by
            unfold slvs2MaxOpOfWords; dsimp only [maxOpBV]; rw [hMagEq, hVerEq]
            rcases hMagVerN with ⟨hm1, hv1⟩ | ⟨hm2, hv2⟩
            · rw [hm1, hv1, ite_eq_left ⟨rfl, rfl⟩]
              exact ⟨by decide, Or.inr (Or.inl rfl)⟩
            · rw [hm2, hv2, ite_eq_right (fun ⟨h, _⟩ =>
                (by decide : BitVec.ofNat 32 slvs2Magic ≠ BitVec.ofNat 32 slvs2MagicV1) h)]
              exact ⟨by decide, Or.inr (Or.inr rfl)⟩
          exact hQ maxOpBV hMaxOpEq.2 fun _ => ⟨ws, hInWords, hHdrOk, hMaxOpEq.1, hmInWs⟩
        tactic => exact hRet0

/-! ## 4. `slvs2_check_krawczyk_iv64_wp` (fn 56) -/

public theorem slvs2_check_krawczyk_iv64_wp (Γ : Env)
    (hChkHdr : Γ.Has "slvs2_check_header" slvs2CheckHeaderSpec)
    (hScrBytes : Γ.Has "slvs2_scratch_bytes" slvs2ScratchBytesSpec)
    (hValDag : Γ.Has "slvs2_validate_dag" slvs2ValidateDagSpec)
    (hValVars : Γ.Has "slvs2_validate_vars" slvs2ValidateVarsSpec)
    (hEvalDag : Γ.Has "slvs2_eval_dag" slvs2EvalDagSpec)
    (hChkRes : Γ.Has "slvs2_check_residuals" slvs2CheckResidualsSpec)
    (hChkGuard : Γ.Has "slvs2_check_guards" slvs2CheckGuardsSpec)
    (hAdJac : Γ.Has "slvs2_ad_jacobian" slvs2AdJacobianSpec)
    (hKrawVer : Γ.Has "slvs2_krawczyk_verify" slvs2KrawczykVerifySpec) :
    ∀ xs m Q X, slvs2CheckKrawczykIv64Spec xs m Q X →
      Func.wp Γ slvs2_check_krawczyk_iv64.body xs m Q X := by
  dsimp [slvs2_check_krawczyk_iv64]
  rintro ⟨inPtr, inLen, scrPtr, scrLen, outPtr, outLen, ⟨⟩⟩ m Q X
    ⟨inBs, scrBs, outBs, R, hm, hInL, hScrL, hOutL, hIn60, hScr60, hOut60, hQ⟩
  unfold Func.wp slvs2_check_krawczyk_iv64_body
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hQ 3#64 scrBs outBs m rfl rfl hm
          (slvs2CheckBytesWitness_of_ne_ok (by decide) (by decide))
    · tactic =>
        exact hQ 3#64 scrBs outBs m rfl rfl hm
          (slvs2CheckBytesWitness_of_ne_ok (by decide) (by decide))
    ftactic =>
      have hOut48 : 48 ≤ outBs.length := by have h48 : (48 : BitVec 64).toNat = 48 := rfl; omega
      obtain ⟨outWs0, houtL0, _, hmOut0⟩ := bytes_to_array64_prefix (k := 6) hOut48 hOut60
        (by fperm hm : (bytes outPtr outBs ⋆ (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆ R)) m)
      clear hm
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
      have hRetBadWire : Q (3#64, ()) mOutInit := by
        have hmB := array64_prefix_to_bytes (by rw [hOutInitL]; simp; omega)
          (by rw [hOutInitL]; fperm hmOutI : (array64 outPtr outWsInit ⋆
            bytes (outPtr + BitVec.ofNat 64 (8 * outWsInit.length)) (outBs.drop 48) ⋆ _) _)
        exact hQ 3#64 scrBs (BytesWord.wordsToBytes64 outWsInit ++ outBs.drop 48) mOutInit rfl
          (by rw [List.length_append, BytesWord.wordsToBytes64_length, hOutInitL, List.length_drop]
              omega)
          (by fperm hmB) (slvs2CheckBytesWitness_of_ne_ok (by decide) (by decide))
      -- Step 1: `max_op = slvs2_check_header(in_buf, in_len)`
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hChkHdr _ mOutInit _ X ⟨inBs, _, by fperm hmOutI, hInL, hIn60,
        fun maxOp _ hHdrCall => ?_⟩
    fsteps_nogrp
    · tactic => exact hRetBadWire
    ftactic =>
      obtain ⟨ws, hInWords, hHdrOk, hMaxOp, hmInWs⟩ := hHdrCall hc
      have hInB := wordsToBytes64_of_slvs2BytesToWords64 hInWords
      have hdims := hdr_dims_of_checkHeader hHdrOk
      have hWs8 : 8 ≤ ws.length := hdims.1
      have hFlLt4 : slvs2GetU32 ws 0 2 < 4 := hdims.2.1
      have hNvLe : slvs2GetU32 ws 0 3 ≤ slvs2MaxVars := hdims.2.2.2.1
      have hMeLe : slvs2GetU32 ws 0 4 ≤ slvs2MaxEqs := hdims.2.2.2.2.2.1
      have hNnLe : slvs2GetU32 ws 0 5 ≤ slvs2MaxNodes := hdims.2.2.2.2.2.2.2.2.1
      have hU32Lt : ∀ j : Nat, slvs2GetU32 ws 0 j < 2 ^ 32 := fun j => by
        unfold slvs2GetU32; dsimp only
        split <;> (have := (ws.getD (0 + j / 2) 0#64).isLt; omega)
      have hSW : ∀ j : Nat,
          ((BitVec.ofNat 32 (slvs2GetU32 ws 0 j)).setWidth 64).toNat = slvs2GetU32 ws 0 j :=
        fun j => by
          rw [bv32_setWidth64_ofNat _ (hU32Lt j), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := hU32Lt j; omega)]
      have hU32Lo : ∀ (k j : Nat) (hw : k < ws.length), k = j / 2 → j % 2 = 0 →
          BitVec.ofInt 32 (Int.ofBytes (List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt))) =
            BitVec.ofNat 32 (slvs2GetU32 ws 0 j) := fun k j hw hk hev => by
        have htk : List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt) =
            Int.toBytes 4 (ws[k]'hw).toInt := rfl
        rw [htk]
        have hmod : Int.toBytes 4 (ws[k]'hw).toInt =
            Int.toBytes 4 (BitVec.ofInt 32 (ws[k]'hw).toInt).toInt := by
          have hb : ∀ a b : Int, a % 256 = b % 256 → UInt8.ofInt a = UInt8.ofInt b := fun a b h =>
            by unfold UInt8.ofInt; congr 1; omega
          have hd : (BitVec.ofInt 32 (ws[k]'hw).toInt).toInt % (2 ^ 32 : Int) =
              (ws[k]'hw).toInt % (2 ^ 32 : Int) := by
            rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
            have : ((ws[k]'hw).toInt % ((2 ^ 32 : Nat) : Int)).toNat < 2 ^ 32 := by omega
            split <;> omega
          simp only [Int.toBytes, List.cons.injEq, and_true]
          exact ⟨hb _ _ (by omega), hb _ _ (by omega), hb _ _ (by omega), hb _ _ (by omega)⟩
        rw [hmod, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]
        have hgetD : ws.getD (0 + j / 2) 0#64 = ws[k]'hw := by subst hk; simp [List.getD, hw]
        unfold slvs2GetU32; simp only [hev, beq_self_eq_true, ↓reduceIte, hgetD]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
        have := (ws[k]'hw).isLt; split <;> omega
      have hU32Hi : ∀ (k j : Nat) (hw : k < ws.length), k = j / 2 → j % 2 = 1 →
          BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 4
            (Int.toBytes 8 (ws[k]'hw).toInt)))) =
            BitVec.ofNat 32 (slvs2GetU32 ws 0 j) := fun k j hw hk hod => by
        have hdr : List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)) =
            Int.toBytes 4 ((ws[k]'hw).toInt / 256 / 256 / 256 / 256) := rfl
        rw [hdr]
        have hmod : Int.toBytes 4 ((ws[k]'hw).toInt / 256 / 256 / 256 / 256) =
            Int.toBytes 4 (BitVec.ofInt 32 ((ws[k]'hw).toInt / 256 / 256 / 256 / 256)).toInt := by
          have hb : ∀ a b : Int, a % 256 = b % 256 → UInt8.ofInt a = UInt8.ofInt b := fun a b h =>
            by unfold UInt8.ofInt; congr 1; omega
          have hd : (BitVec.ofInt 32 ((ws[k]'hw).toInt / 256 / 256 / 256 / 256)).toInt %
              (2 ^ 32 : Int) = ((ws[k]'hw).toInt / 256 / 256 / 256 / 256) % (2 ^ 32 : Int) := by
            rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
            have : (((ws[k]'hw).toInt / 256 / 256 / 256 / 256) % ((2 ^ 32 : Nat) : Int)).toNat <
                2 ^ 32 := by omega
            split <;> omega
          simp only [Int.toBytes, List.cons.injEq, and_true]
          exact ⟨hb _ _ (by omega), hb _ _ (by omega), hb _ _ (by omega), hb _ _ (by omega)⟩
        rw [hmod, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]
        have hgetD : ws.getD (0 + j / 2) 0#64 = ws[k]'hw := by subst hk; simp [List.getD, hw]
        unfold slvs2GetU32
        simp only [hod, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hgetD]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
        have := (ws[k]'hw).isLt; split <;> omega
      clear hmOutI
      sym => fsteps_nogrp; ftactic =>
      rename_i ldFl ldNv ldMe ldNn ldNg
      rw [show ldFl = BitVec.ofNat 32 (slvs2GetU32 ws 0 2) from hU32Lo 1 2 (by omega) rfl rfl,
          show ldNv = BitVec.ofNat 32 (slvs2GetU32 ws 0 3) from hU32Hi 1 3 (by omega) rfl rfl,
          show ldMe = BitVec.ofNat 32 (slvs2GetU32 ws 0 4) from hU32Lo 2 4 (by omega) rfl rfl,
          show ldNn = BitVec.ofNat 32 (slvs2GetU32 ws 0 5) from hU32Hi 2 5 (by omega) rfl rfl,
          show ldNg = BitVec.ofNat 32 (slvs2GetU32 ws 0 7) from hU32Hi 3 7 (by omega) rfl rfl]
      clear ldFl ldNv ldMe ldNn ldNg hU32Lo hU32Hi
      let resOnlyBV : BitVec 64 := if (slvs2GetU32 ws 0 2 % 2 == 1) = true then 1#64 else 0#64
      let boxGdtBV : BitVec 64 := if (slvs2GetU32 ws 0 2 / 2 % 2 == 1) = true then 1#64 else 0#64
      refine wp_join1_pure_main (t := i64) resOnlyBV (fun _ => ?_) (fun Jro hJro => by
        sym =>
          fsteps
          · tactic => rw [(flag_bit1_resOnly hFlLt4).1 hc]; exact hJro
          · tactic => rw [(flag_bit1_resOnly hFlLt4).2 hc]; exact hJro)
      sym => fsteps_nogrp; ftactic =>
      refine wp_join1_pure_main (t := i64) boxGdtBV (fun _ => ?_) (fun Jbg hJbg => by
        sym =>
          fsteps
          · tactic => rw [(flag_bit2_boxGdt hFlLt4).1 hc]; exact hJbg
          · tactic => rw [(flag_bit2_boxGdt hFlLt4).2 hc]; exact hJbg)
      sym => fsteps_nogrp; ftactic =>
      -- Step 2: `slvs2_scratch_bytes` + `scr_buf == NULL || scr_len < scr_needed`
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hScrBytes _ mOutInit _ X ?_; unfold slvs2ScratchBytesSpec; dsimp only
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
            (slvs2CheckBytesWitness_of_ne_ok (by decide) (by decide)))
        (fun Jscr hJscr => ?_)
      sym =>
        fsteps_nogrp
        · tactic => rfl
        · tactic => rfl
        ftactic =>
          have hScrNeedLt := slvs2ScratchBytes_lt60 (fl := slvs2GetU32 ws 0 2) hNvLe hMeLe hNnLe
          have hScrGe : slvs2ScratchBytes (slvs2GetU32 ws 0 2) (slvs2GetU32 ws 0 3)
              (slvs2GetU32 ws 0 4) (slvs2GetU32 ws 0 5) ≤ scrBs.length := by
            have hnot : ¬scrLen.toNat < (BitVec.ofNat 64 (slvs2ScratchBytes (slvs2GetU32 ws 0 2)
              (slvs2GetU32 ws 0 3) (slvs2GetU32 ws 0 4) (slvs2GetU32 ws 0 5))).toNat := by
              assumption
            rw [hScrL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnot; omega
          -- Step 3: `slvs2_validate_dag`
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hValDag _ mOutInit _ X ⟨ws, _, hmInWs, hHdrOk, hMaxOp,
            fun rcDag hNe1D hNe2D hDagOk => ?_⟩
        fsteps_nogrp
        · tactic =>
            refine wp_wr_u64_err_var rcDag hOutInitL (by fperm hmInWs) fun mE hmE => ?_
            obtain ⟨hOL, hmB⟩ := out_set0_to_bytes rcDag hInB hIn60 hOutInitL hOut48 hOut60
              (by fperm hmE)
            exact hQ rcDag scrBs _ mE rfl hOL hmB (slvs2CheckBytesWitness_of_ne_ok hNe1D hNe2D)
        ftactic =>
          obtain ⟨hDagNodes, hDagConsts, hDagEqR, hDagGuardR⟩ := hDagOk hc
          rw [hMaxOp] at hDagNodes
          have hScrV2f : slvs2TmpBytes + slvs2Align8 (4 * slvs2GetU32 ws 0 3) ≤ scrBs.length := by
            unfold slvs2ScratchBytes at hScrGe; dsimp only at hScrGe; split at hScrGe <;> omega
          obtain ⟨bTmp, bRest, v2fWs0, hbTL, hvL0, hbRL, hmV2f⟩ :=
            scr_bytes_to_v2f_split hScrV2f hScr60 (by fperm hmInWs : (bytes scrPtr scrBs ⋆ _) _)
          clear hmInWs
          -- Step 4: `slvs2_validate_vars`
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hValVars _ mOutInit _ X ⟨ws, v2fWs0, _, by fperm hmV2f, hHdrOk, hvL0,
            fun rcV v2fWs' mV hNe1V hNe2V hvL' hmV hVarsOk => ?_⟩
        fsteps_nogrp
        · tactic =>
            obtain ⟨scrBs', hScrL', hmVb⟩ := scr_v2f_split_to_bytes hNvLe hbTL (hvL'.trans hvL0)
              hbRL (by unfold slvs2TmpBytes at hScrV2f; omega) hScr60 (by fperm hmV)
            refine wp_wr_u64_err_var rcV hOutInitL (by fperm hmVb) fun mE hmE => ?_
            obtain ⟨hOL, hmB⟩ := out_set0_to_bytes rcV hInB hIn60 hOutInitL hOut48 hOut60
              (by fperm hmE)
            exact hQ rcV scrBs' _ mE hScrL' hOL hmB (slvs2CheckBytesWitness_of_ne_ok hNe1V hNe2V)
        tactic =>
          have hVarsP := hVarsOk hc
          obtain ⟨P, hV, hPV, hv2f, hPFl, hPNv, hPMe, hPNn, _, hPNg⟩ :=
            decode_problem_of_dag_and_vars hHdrOk (hvL'.trans hvL0) hDagNodes hDagConsts hDagEqR
              hDagGuardR hVarsP.1 hVarsP.2.1 hVarsP.2.2.1 hVarsP.2.2.2.1 hVarsP.2.2.2.2.1
              hVarsP.2.2.2.2.2
          have hScrNeedP : slvs2ScratchBytes P.flags P.nVars P.mEqs P.nNodes ≤ scrBs.length := by
            rw [hPFl, hPNv, hPMe, hPNn]; exact hScrGe
          obtain ⟨tmps0, valWs0, resWs0, dWs0, jWs0, bTail,
            ⟨htL0, hv2fL, hvalL0, hresL0, hdjL0⟩, hbTail, hmScr0⟩ :=
            scr_split_to_scrMem hPV hbTL (by rw [hPNv, hvL', hvL0]) (by rw [hPNv]; exact hbRL)
              hScrNeedP hScr60 (by rw [hPNv]; fperm hmV)
          clear hChkHdr hScrBytes hValDag hValVars hInL hScrL hOutL houtL0 hRetBadWire hInWords
            hHdrOk hMaxOp hdims hWs8 hFlLt4 hNvLe hMeLe hNnLe hU32Lt
            hScrNeedLt hScrGe hScrV2f hbTL hvL0 hbRL hDagNodes hDagConsts hDagEqR hDagGuardR
            hVarsP hmV hmV2f hvL'
          sym =>
            -- Step 5: `slvs2_eval_dag(in_buf, scr_buf, 0)`
            ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hEvalDag _ mV _ X ⟨ws, P, tmps0, valWs0, resWs0, dWs0, jWs0, v2fWs', _,
                by fperm hmScr0, hV, ⟨htL0, hv2fL, hvalL0, hresL0, hdjL0⟩, hv2f,
                fun rcE0 tmps1 valWs1 mE0 hNe1E0 hNe2E0 htL1 hvL1 hmE0 hEval0Ok => ?_⟩
              clear hmScr0 tmps0 valWs0 htL0 hvalL0
            fsteps_nogrp
            · tactic =>
                exact wp_wr_u64_err_var rcE0 hOutInitL (by fperm hmE0) fun mE hmE =>
                  scrMem_err_ret_Q hPV rcE0 hQ hNe1E0 hNe2E0 hInB hIn60 hScr60 hOut48 hOut60
                    hOutInitL ⟨htL1, hv2fL, hvL1, hresL0, hdjL0⟩ hScrNeedP hbTail (by fperm hmE)
            ftactic =>
              obtain ⟨hValOk0, hDagOk0⟩ := hEval0Ok hc
              -- Step 6: `slvs2_check_residuals`
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hChkRes _ mE0 _ X ⟨ws, outWsInit, P, tmps1, valWs1, resWs0, dWs0, jWs0,
                v2fWs', _, by fperm hmE0, hV, ⟨htL1, hv2fL, hvL1, hresL0, hdjL0⟩, hOutInitL,
                hValOk0, fun rcR tmps2 resWs1 outWs1 mR hNe1R hNe2R htL2 hrL1 houtL1 _ _ ho3 ho4 _
                  hmR hResOk => ?_⟩
              clear hmE0 tmps1 resWs0 htL1 hresL0
            fsteps_nogrp
            · tactic =>
                exact wp_wr_u64_err_var rcR houtL1 (by fperm hmR) fun mE hmE =>
                  scrMem_err_ret_Q hPV rcR hQ hNe1R hNe2R hInB hIn60 hScr60 hOut48 hOut60 houtL1
                    ⟨htL2, hv2fL, hvL1, hrL1, hdjL0⟩ hScrNeedP hbTail (by fperm hmE)
            · tactic => -- Step 7 (`res_only != 0`): optional guards + return `SLVS1_OK_RESIDUAL`
                have hRcR0 : rcR = 0#64 := by assumption
                obtain ⟨hMaxF, _, hMaxNN, hMaxLe, hResAll⟩ := hResOk hRcR0
                refine wp_opt_check_guards hPV hChkGuard hQ hInB hIn60 hScr60 hOut48 hOut60 houtL1
                  hV ⟨htL2, hv2fL, hvL1, hrL1, hdjL0⟩ hScrNeedP hbTail hValOk0
                  (by dsimp only [boxGdtBV]; rw [hPV.hflags.2.2, hPFl])
                  ((hSW 7).trans hPNg.symm) hRcR0 (by fperm hmR) fun hGrd0 => ?_
                refine wp_wr_u64_err_imm slvs1OkResidual houtL1 (by fperm hmR) fun mE hmE => ?_
                obtain ⟨scrBs', hScrL', hmS1⟩ := scrMem_to_bytes hPV
                  ⟨htL2, hv2fL, hvL1, hrL1, hdjL0⟩ hbTail hScrNeedP hScr60 (by fperm hmE)
                obtain ⟨hOL, hmB⟩ := out_set0_to_bytes slvs1OkResidual hInB hIn60 houtL1 hOut48
                  hOut60 (by fperm hmS1)
                exact hQ slvs1OkResidual scrBs' _ mE hScrL' hOL hmB
                  (res_witness_of_eval_res_guard hPV hInB hV houtL1 hMaxF hMaxNN hMaxLe hDagOk0
                    (fun r => (hResAll r).2) hGrd0)
            ftactic =>
              have hRcR0 : rcR = 0#64 := by assumption
              obtain ⟨hMaxF, _, hMaxNN, hMaxLe, hResAll⟩ := hResOk hRcR0
              have hroF : P.resOnly = false := by
                rw [hPV.hflags.2.1, hPFl]; exact bool_of_flagBV_eq hc
              -- Step 8: `slvs2_eval_dag(in_buf, scr_buf, 1)`
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hEvalDag _ mR _ X ⟨ws, P, tmps2, valWs1, resWs1, dWs0, jWs0, v2fWs', _,
                by fperm hmR, hV, ⟨htL2, hv2fL, hvL1, hrL1, hdjL0⟩, hv2f,
                fun rcE1 tmps3 valWs2 mE1 hNe1E1 hNe2E1 htL3 hvL2 hmE1 hEval1Ok => ?_⟩
              clear hmR tmps2 htL2
            fsteps_nogrp
            · tactic =>
                exact wp_wr_u64_err_var rcE1 houtL1 (by fperm hmE1) fun mE hmE =>
                  scrMem_err_ret_Q hPV rcE1 hQ hNe1E1 hNe2E1 hInB hIn60 hScr60 hOut48 hOut60 houtL1
                    ⟨htL3, hv2fL, hvL2, hrL1, hdjL0⟩ hScrNeedP hbTail (by fperm hmE)
            ftactic =>
              have hRcE10 : rcE1 = 0#64 := hc
              obtain ⟨hValOk1, _⟩ := hEval1Ok hRcE10
              -- Step 9: optional `slvs2_check_guards` on box
              refine wp_opt_check_guards hPV hChkGuard hQ hInB hIn60 hScr60 hOut48 hOut60 houtL1 hV
                ⟨htL3, hv2fL, hvL2, hrL1, hdjL0⟩ hScrNeedP hbTail hValOk1
                (by dsimp only [boxGdtBV]; rw [hPV.hflags.2.2, hPFl])
                ((hSW 7).trans hPNg.symm) hRcE10 (by fperm hmE1) fun hGrd1 => ?_
              -- Step 10: `slvs2_ad_jacobian`
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hAdJac _ mE1 _ X ⟨ws, P, tmps3, valWs2, resWs1, dWs0, jWs0, v2fWs', _,
                by fperm hmE1, hV, hroF, ⟨htL3, hv2fL, hvL2, hrL1, hdjL0⟩, hValOk1,
                fun rcJ tmps4 dWs1 jWs1 mJ hNe1J hNe2J htL4 hdL1 hjL1 hmJ hJacOk => ?_⟩
              clear hmE1 tmps3 dWs0 jWs0 htL3 hdjL0
            fsteps_nogrp
            · tactic =>
                exact wp_wr_u64_err_var rcJ houtL1 (by fperm hmJ) fun mE hmE =>
                  scrMem_err_ret_Q hPV rcJ hQ hNe1J hNe2J hInB hIn60 hScr60 hOut48 hOut60 houtL1
                    ⟨htL4, hv2fL, hvL2, hrL1, fun _ => ⟨hdL1, hjL1⟩⟩ hScrNeedP hbTail (by fperm hmE)
            ftactic =>
              obtain ⟨hJac, hBoxStrict, slopeIv, hSlopeOk, hSlopeEq⟩ := hJacOk hc
              -- Step 11: `slvs2_krawczyk_verify`
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hKrawVer _ mJ _ X ⟨ws, outWs1, P, tmps4, valWs2, resWs1, dWs1, jWs1, v2fWs', _,
                by fperm hmJ, hV, hroF, ⟨htL4, hv2fL, hvL2, hrL1, fun _ => ⟨hdL1, hjL1⟩⟩, houtL1,
                ho3.trans hOutInit3, ho4.trans hOutInit4,
                resWs_encl_of_res_check hPV hValOk0 (fun r => (hResAll r).1),
                fun r c => hJac.1 r c c.isLt,
                fun rcK tmps5 outWs2 mK hNe2K htL5 houtL2 _ _ ho2K _ hmK hKOk => ?_⟩
              clear hmJ tmps4 htL4
            fsteps_nogrp
            · tactic =>
                exact wp_wr_u64_err_var rcK houtL2 (by fperm hmK) fun mE hmE =>
                  scrMem_err_ret_Q hPV rcK hQ hc hNe2K hInB hIn60 hScr60 hOut48 hOut60 houtL2
                    ⟨htL5, hv2fL, hvL2, hrL1, fun _ => ⟨hdL1, hjL1⟩⟩ hScrNeedP hbTail (by fperm hmE)
            ftactic =>
              obtain ⟨hKF, _, hKNN, hKLe, hRF, _, hRGe, hRows⟩ := hKOk hc
            fsteps
            tactic =>
              rename_i _ _ hpk1 _ _ mE _ hpk2 _ hmE; rw [hpk2, hpk1] at hmE
              have hDof := dof_bv_eq (by have := hPV.hnVars.2; unfold slvs2MaxVars at this; omega)
                hPV.hmEqs.2.2
              rw [← hPNv, ← hPMe, hDof, show (0 / 8 : Nat) = 0 from rfl,
                show (8 / 8 : Nat) = 1 from rfl] at hmE
              obtain ⟨scrBs', hScrL', hmS1⟩ := scrMem_to_bytes hPV
                ⟨htL5, hv2fL, hvL2, hrL1, fun _ => ⟨hdL1, hjL1⟩⟩ hbTail hScrNeedP hScr60
                (by fperm hmE)
              obtain ⟨hOL, hmB⟩ := out_set01_to_bytes slvs1OkKrawczyk
                (BitVec.ofNat 64 (P.nVars - P.mEqs)) hInB hIn60 houtL2 hOut48 hOut60
                (by unfold slvs1OkKrawczyk; fperm hmS1)
              exact hQ slvs1OkKrawczyk scrBs' _ mE hScrL' hOL hmB
                (kraw_witness_of_all hPV hInB hV hroF houtL2 (by rw [ho2K]; exact hMaxF)
                  (by rw [ho2K]; exact hMaxNN) (by rw [ho2K]; exact hMaxLe) hDagOk0
                  (fun r => by rw [ho2K]; exact (hResAll r).2) hBoxStrict hGrd1 slopeIv hSlopeOk
                  hSlopeEq hKF hKNN hKLe hRF hRGe hRows)

#assert_std3 slvs2_check_header_wp
#assert_std3 slvs2_check_krawczyk_iv64_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2MainWp

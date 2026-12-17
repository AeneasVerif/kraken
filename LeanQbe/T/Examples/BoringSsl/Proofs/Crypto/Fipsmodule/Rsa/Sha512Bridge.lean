/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.CtxProofs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Streaming `BsslSha512CtxMem` ↔ `Sha512.Ctx.Sha512Ctx208Mem` Bridge

Connects the `[P-Spec]` pure `BsslSha512CtxMem acc rawCtx` predicate in
`Spec.Crypto.Fipsmodule.Rsa.RsaPss` to the verified 208-byte `Sha512.Ctx.Sha512Ctx208Mem`
representation in `LeanQbe.T.Examples.Crypto.Sha512.CtxProofs` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha512.Ctx
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

/-- Canonical `Sha512CtxState` corresponding to accumulated SHA-512 message `acc`. -/
@[expose] public def sha512CtxStateOfAcc (acc : List UInt8) : Sha512CtxState where
  h := Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Chain acc
  num := UInt16.ofNat (acc.length % 128)
  mdLen := 64
  bytesHigh := UInt32.ofNat (acc.length / 2 ^ 64)
  bytesLow := UInt64.ofNat acc.length
  p := Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail acc

public theorem sha512CtxStateOfAcc_nil :
    sha512CtxStateOfAcc [] = Sha512CtxState.init512 := rfl

public theorem sha512CtxStateOfAcc_num_toNat (acc : List UInt8) :
    (sha512CtxStateOfAcc acc).num.toNat = acc.length % 128 := by
  dsimp only [sha512CtxStateOfAcc]
  change (acc.length % 128) % 2 ^ 16 = acc.length % 128
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

public theorem sha512CtxStateOfAcc_p_length (acc : List UInt8) :
    (sha512CtxStateOfAcc acc).p.length = acc.length % 128 := by
  dsimp only [sha512CtxStateOfAcc, Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail]
  rw [List.length_drop]
  have h := Nat.div_add_mod acc.length 128
  omega

public theorem sha512CtxStateOfAcc_totalBytes (acc : List UInt8) (h96 : acc.length < 2 ^ 96) :
    (sha512CtxStateOfAcc acc).totalBytes = acc.length := by
  dsimp only [Sha512CtxState.totalBytes, sha512CtxStateOfAcc]
  have hhi : (UInt32.ofNat (acc.length / 2 ^ 64)).toNat = acc.length / 2 ^ 64 := by
    change (acc.length / 2 ^ 64) % 2 ^ 32 = acc.length / 2 ^ 64
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      have hpow : 2 ^ 64 * 2 ^ 32 = 2 ^ 96 := by decide
      rw [hpow]; exact h96))
  have hlo : (UInt64.ofNat acc.length).toNat = acc.length % 2 ^ 64 := rfl
  rw [hhi, hlo, Nat.mul_comm, Nat.div_add_mod]

private theorem packSha512CtxMeta_toNat {r md hi : Nat} (hr : r < 65536) (hmd : md < 65536)
    (hhi : hi < 2 ^ 32) :
    (packSha512CtxMeta r md hi).toNat = r + md * 2 ^ 16 + hi * 2 ^ 32 := by
  dsimp only [packSha512CtxMeta]
  have hmod1 : r % 65536 = r := Nat.mod_eq_of_lt hr
  have hmod2 : md % 65536 = md := Nat.mod_eq_of_lt hmd
  have hmod3 : hi % 2 ^ 32 = hi := Nat.mod_eq_of_lt hhi
  rw [hmod1, hmod2, hmod3]
  have h16 : (BitVec.ofNat 64 md <<< 16).toNat = md * 2 ^ 16 := by
    have hmd64 : md < 2 ^ 64 := Nat.lt_trans hmd (by decide)
    have hmul64 : md * 2 ^ 16 < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hmd (by decide : 0 < 2 ^ 16)) (by decide)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hmd64, Nat.mod_eq_of_lt hmul64]
  have h32 : (BitVec.ofNat 64 hi <<< 32).toNat = hi * 2 ^ 32 := by
    have hhi64 : hi < 2 ^ 64 := Nat.lt_trans hhi (by decide)
    have hmul64 : hi * 2 ^ 32 < 2 ^ 64 := by
      have hpow : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      exact hpow ▸ Nat.mul_lt_mul_of_pos_right hhi (by decide : 0 < 2 ^ 32)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hhi64, Nat.mod_eq_of_lt hmul64]
  have hor1 : (BitVec.ofNat 64 r ||| (BitVec.ofNat 64 md <<< 16)).toNat =
      r + md * 2 ^ 16 := by
    have hr64 : r < 2 ^ 64 := Nat.lt_trans hr (by decide)
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, h16, Nat.mod_eq_of_lt hr64,
      Nat.or_comm, show md * 2 ^ 16 = md <<< 16 from (Nat.shiftLeft_eq _ _).symm,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : r < 2 ^ 16), Nat.shiftLeft_eq, Nat.add_comm]
  rw [BitVec.toNat_or, hor1, h32, Nat.or_comm,
    show hi * 2 ^ 32 = hi <<< 32 from (Nat.shiftLeft_eq _ _).symm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by
      have hm1 : md * 2 ^ 16 ≤ 65535 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      have hlt : 65536 + 65535 * 2 ^ 16 ≤ 2 ^ 32 := by decide
      omega),
    Nat.shiftLeft_eq, Nat.add_comm]

private theorem toBytes_bv_eq_toNat {w b : Nat} (hb : 8 * b = w) (v : BitVec w) :
    Int.toBytes b v.toInt = Int.toBytes b (v.toNat : Int) := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (v.toNat : Int))]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_toNat_cond, hb]
  split
  · rfl
  · exact Int.sub_emod_right _ _

private theorem toBytes_nat_eq_u8s (n : Nat) (x : Nat) :
    Int.toBytes n (x : Int) =
      (List.range n).map (fun i => UInt8.ofNat ((x / 256 ^ i) % 256)) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Int.toBytes, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · change UInt8.ofNat (((x : Int) % 256).toNat) = UInt8.ofNat ((x / 256 ^ 0) % 256)
      congr 1; omega
    · have hdiv : (x : Int) / 256 = ((x / 256 : Nat) : Int) := rfl
      rw [hdiv, ih (x / 256)]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.pow_succ', Nat.div_div_eq_div_mul]

private theorem toBytes8_packMeta (r md hi : Nat) (hr : r < 65536) (hmd : md < 65536)
    (hhi : hi < 2 ^ 32) :
    Int.toBytes 8 (packSha512CtxMeta r md hi).toInt =
      Int.toBytes 2 (BitVec.ofNat 16 r).toInt ++
      Int.toBytes 2 (BitVec.ofNat 16 md).toInt ++
      Int.toBytes 4 (BitVec.ofNat 32 hi).toInt := by
  rw [toBytes_bv_eq_toNat rfl, toBytes_bv_eq_toNat rfl, toBytes_bv_eq_toNat rfl,
    toBytes_bv_eq_toNat rfl, packSha512CtxMeta_toNat hr hmd hhi]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmd,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]
  rw [toBytes_nat_eq_u8s, toBytes_nat_eq_u8s, toBytes_nat_eq_u8s, toBytes_nat_eq_u8s]
  have hL8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hL4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hL2 : List.range 2 = [0, 1] := rfl
  rw [hL8, hL4, hL2]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega

/-- Exact spatial equality between `BsslSha512CtxMem acc rawCtx` and
`Sha512.Ctx.Sha512Ctx208Mem (sha512CtxStateOfAcc acc) rawCtx`. -/
public theorem bsslSha512CtxMem_eq_ctx208 (acc : List UInt8) (rawCtx : BitVec 64)
    (h96 : acc.length < 2 ^ 96) :
    BsslSha512CtxMem acc rawCtx = Sha512Ctx208Mem (sha512CtxStateOfAcc acc) rawCtx := by
  dsimp only [BsslSha512CtxMem, Sha512Ctx208Mem, sha512CtxStateOfAcc]
  have hr : acc.length % 128 < 65536 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hhi : acc.length / 2 ^ 64 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by
    have hpow : 2 ^ 64 * 2 ^ 32 = 2 ^ 96 := by decide
    rw [hpow]; exact h96)
  have htailLen : (Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail acc).length = acc.length % 128 :=
    sha512CtxStateOfAcc_p_length acc
  rw [htailLen, ← bytes_eq_eq_At (rawCtx + 80#64)]
  have h80 : (80#64 : BitVec 64) = (80 : BitVec 64) := rfl
  rw [h80]
  have hmeta : array64 (rawCtx + 64#64)
      [packSha512CtxMeta (acc.length % 128) 64 (acc.length / 2 ^ 64),
        BitVec.ofNat 64 acc.length] =
      (bytes (rawCtx + 64) (Int.toBytes 2 (UInt16.ofNat (acc.length % 128)).toBitVec.toInt) ⋆
       bytes (rawCtx + 66) (Int.toBytes 2 (64 : UInt16).toBitVec.toInt) ⋆
       bytes (rawCtx + 68) (Int.toBytes 4 (UInt32.ofNat (acc.length / 2 ^ 64)).toBitVec.toInt) ⋆
       bytes (rawCtx + 72) (Int.toBytes 8 (UInt64.ofNat acc.length).toBitVec.toInt)) := by
    simp only [array64, sep_emp, cell64_eq_bytes]
    have haddr72 : rawCtx + 64#64 + (8 : BitVec 64) = rawCtx + (72 : BitVec 64) := by
      rw [BitVec.add_assoc]; rfl
    rw [haddr72]
    have htb := toBytes8_packMeta (acc.length % 128) 64 (acc.length / 2 ^ 64) hr (by decide) hhi
    rw [htb, bytes_eq_eq_At, eq_append_At _ _ _ (by simp [Int.toBytes_length]),
      eq_append_At _ _ _ (by simp [Int.toBytes_length]),
      List.length_append, Int.toBytes_length, Int.toBytes_length]
    simp only [← bytes_eq_eq_At]
    have ha64 : (64#64 : BitVec 64) = (64 : BitVec 64) := rfl
    have ha66 : rawCtx + (64 : BitVec 64) + BitVec.ofNat 64 2 = rawCtx + (66 : BitVec 64) := by
      rw [BitVec.add_assoc]; rfl
    have ha68 : rawCtx + (64 : BitVec 64) + BitVec.ofNat 64 (2 + 2) =
        rawCtx + (68 : BitVec 64) := by
      rw [BitVec.add_assoc]; rfl
    rw [ha64, ha66, ha68]
    ac_rfl
  rw [hmeta]
  ac_rfl

/-- Streaming update homomorphism:
`(sha512CtxStateOfAcc acc).update bs = sha512CtxStateOfAcc (acc ++ bs)`. -/
public theorem sha512CtxStateOfAcc_update (acc bs : List UInt8)
    (hbs64 : bs.length < 2 ^ 64) (h96 : acc.length + bs.length < 2 ^ 96) :
    (sha512CtxStateOfAcc acc).update bs = sha512CtxStateOfAcc (acc ++ bs) := by
  by_cases hemp : bs.isEmpty = true
  · have hbs : bs = [] := List.isEmpty_iff.mp hemp
    subst hbs
    simp [Sha512CtxState.update]
  · have hne : bs.isEmpty = false := Bool.eq_false_iff.mpr hemp
    dsimp only [Sha512CtxState.update]
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hlenEq : (acc ++ bs).length = acc.length + bs.length := List.length_append
    have hadd : (sha512CtxStateOfAcc acc).addLen (UInt64.ofNat bs.length) =
        (UInt32.ofNat ((acc ++ bs).length / 2 ^ 64), UInt64.ofNat (acc ++ bs).length) := by
      dsimp only [Sha512CtxState.addLen, sha512CtxStateOfAcc]
      have hloEq : UInt64.ofNat acc.length + UInt64.ofNat bs.length =
          UInt64.ofNat (acc ++ bs).length := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        simp [hlenEq, Nat.add_mod]
      have hloLt : (UInt64.ofNat acc.length + UInt64.ofNat bs.length < UInt64.ofNat bs.length) ↔
          acc.length % 2 ^ 64 + bs.length ≥ 2 ^ 64 := by
        rw [UInt64.lt_iff_toNat_lt]
        have haM : (UInt64.ofNat acc.length).toNat = acc.length % 2 ^ 64 := rfl
        have hbM : (UInt64.ofNat bs.length).toNat = bs.length := Nat.mod_eq_of_lt hbs64
        change ((UInt64.ofNat acc.length).toNat + (UInt64.ofNat bs.length).toNat) % 2 ^ 64 <
          (UInt64.ofNat bs.length).toNat ↔ _
        rw [haM, hbM]
        have hm := Nat.mod_lt acc.length (by decide : 0 < 2 ^ 64)
        by_cases hc : acc.length % 2 ^ 64 + bs.length ≥ 2 ^ 64
        · rw [show (acc.length % 2 ^ 64 + bs.length) % 2 ^ 64 =
              acc.length % 2 ^ 64 + bs.length - 2 ^ 64 by
            have := Nat.mod_eq_sub_mod (by omega : 2 ^ 64 ≤ acc.length % 2 ^ 64 + bs.length)
            rw [this, Nat.mod_eq_of_lt (by omega)]]
          constructor <;> intro _ <;> omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          constructor <;> intro _ <;> omega
      have hdivEq : (acc.length + bs.length) / 2 ^ 64 =
          acc.length / 2 ^ 64 + (if acc.length % 2 ^ 64 + bs.length ≥ 2 ^ 64 then 1 else 0) := by
        have hdm := Nat.div_add_mod acc.length (2 ^ 64)
        have hrew : acc.length + bs.length =
            2 ^ 64 * (acc.length / 2 ^ 64) + (acc.length % 2 ^ 64 + bs.length) := by omega
        rw [hrew, Nat.mul_add_div (by decide : 0 < 2 ^ 64)]
        congr 1
        have hm := Nat.mod_lt acc.length (by decide : 0 < 2 ^ 64)
        by_cases hc : acc.length % 2 ^ 64 + bs.length ≥ 2 ^ 64
        · rw [ite_eq_left hc]
          have h1 : 1 * 2 ^ 64 ≤ acc.length % 2 ^ 64 + bs.length := by omega
          have h2 : acc.length % 2 ^ 64 + bs.length < 2 * 2 ^ 64 := by omega
          omega
        · rw [ite_eq_right hc, Nat.div_eq_of_lt (by omega)]
      apply Prod.ext
      · rw [hlenEq, hdivEq]
        by_cases hc : acc.length % 2 ^ 64 + bs.length ≥ 2 ^ 64
        · rw [ite_eq_left (hloLt.mpr hc), ite_eq_left hc]
          apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
          simp
        · rw [ite_eq_right (fun h => hc (hloLt.mp h)), ite_eq_right hc, Nat.add_zero]
      · exact hloEq
    have hstream :
        sha512CompressBlocks ((Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail acc ++ bs).length / 128)
          (Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Chain acc)
          (Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail acc ++ bs) 0 =
          Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Chain (acc ++ bs) ∧
        (Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail acc ++ bs).drop
          (128 * ((Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail acc ++ bs).length / 128)) =
          Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail (acc ++ bs) := by
      let q := acc.length / 128
      let tail := acc.drop (128 * q)
      let buf := tail ++ bs
      let m := buf.length / 128
      have hlenAcc : 128 * q ≤ acc.length := Nat.mul_div_le acc.length 128
      have hbufLen : buf.length = acc.length % 128 + bs.length := by
        dsimp only [buf, tail]; rw [List.length_append, List.length_drop]; omega
      have hqTot : (acc ++ bs).length / 128 = q + m := by
        rw [List.length_append, (Nat.div_add_mod acc.length 128).symm, Nat.add_assoc,
          Nat.mul_add_div (by decide : 0 < 128)]
        dsimp only [m]; rw [hbufLen]
      have hsp := sha512CompressBlocks_split q m initState512 acc bs 0 (by omega)
      rw [Nat.zero_add] at hsp
      have hdropEq : (acc ++ bs).drop (128 * q) = buf := by
        dsimp only [buf, tail]; rw [List.drop_append_of_le_length hlenAcc]
      constructor
      · dsimp only [Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Chain,
          Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail]
        rw [hqTot, hsp]
        change sha512CompressBlocks m (sha512CompressBlocks q initState512 acc 0) buf 0 = _
        rw [← hdropEq]
        -- Shift block offset 128 * q in (acc ++ bs) to offset 0 in (acc ++ bs).drop (128 * q):
        have hshift : ∀ (n : Nat) (st : State512) (xs : List UInt8) (off k : Nat),
            sha512CompressBlocks n st xs (off + k) =
              sha512CompressBlocks n st (xs.drop off) k := by
          intro n; induction n with
          | zero => intro _ _ _ _; rfl
          | succ n ih =>
            intro st xs off k
            simp only [sha512CompressBlocks]
            have hblk : Block512.ofBytesBE xs (off + k) =
                Block512.ofBytesBE (xs.drop off) k := by
              unfold Block512.ofBytesBE
              have hw : ∀ j, readU64BE xs (off + k + j) = readU64BE (xs.drop off) (k + j) := by
                intro j; unfold readU64BE
                have hb : ∀ d, xs.getD (off + k + j + d) 0 =
                    (xs.drop off).getD (k + j + d) 0 := by
                  intro d; simp only [List.getD, List.getElem?_drop]
                  rw [show off + k + j + d = off + (k + j + d) by omega]
                have hb0 : xs.getD (off + k + j) 0 = (xs.drop off).getD (k + j) 0 := by
                  simpa only [Nat.add_zero] using hb 0
                simp only [hb0, hb]
              simp only [hw]
            rw [hblk, show off + k + 128 = off + (k + 128) by omega, ih]
        simpa only [Nat.add_zero] using (hshift m _ (acc ++ bs) (128 * q) 0).symm
      · dsimp only [Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail]
        rw [hqTot, Nat.mul_add, ← List.drop_drop, hdropEq]
    rw [hadd]
    dsimp only [sha512CtxStateOfAcc] at hstream ⊢
    rcases hstream with ⟨hch, htl⟩
    rw [hch, htl]
    have htlLen : (Spec.Crypto.Fipsmodule.Rsa.RsaPss.sha512Tail (acc ++ bs)).length =
        (acc ++ bs).length % 128 := sha512CtxStateOfAcc_p_length (acc ++ bs)
    rw [htlLen]

/-- Finalization homomorphism: `(sha512CtxStateOfAcc acc).final = Sha512.Spec.sha512 acc`. -/
public theorem sha512CtxStateOfAcc_final (acc : List UInt8) (h96 : acc.length < 2 ^ 96) :
    (sha512CtxStateOfAcc acc).final = Sha512.Spec.sha512 acc := by
  dsimp only [Sha512CtxState.final]
  rw [sha512CtxStateOfAcc_totalBytes acc h96]
  have h64 : (sha512CtxStateOfAcc acc).mdLen.toNat = 64 := rfl
  rw [h64, List.take_of_length_le (by rw [State512.toBytesBE_length]; exact Nat.le_refl _)]
  exact sha512_eq_stream_final acc

#assert_std3 sha512CtxStateOfAcc_nil
#assert_std3 bsslSha512CtxMem_eq_ctx208
#assert_std3 sha512CtxStateOfAcc_update
#assert_std3 sha512CtxStateOfAcc_final

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

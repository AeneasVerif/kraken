/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.Program
public import LeanQbe.T.Examples.Codecs.ProofsLz4
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Codecs.ProofKit
import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64

/-!
# Verified Codec Kernels — LZ4 Block Compression Proof (`<= std3`)

Full FrameCalc WP verification of `lz4_compress_block` matching `lz4CompressBlockSpec` and
establishing `Lz4Encodes [] (src.take srcLen.toNat) (dst'.take outLen.toNat)`.
-/

set_option autoImplicit false
set_option framecalc.check true

public section

namespace LeanQbe.T.Examples.Codecs

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64
open ProofKit (take_add1_splice toBytes1_bv8)

private abbrev lz4ExtBytes (n : Nat) : List UInt8 :=
  if 15 ≤ n then lz4WriteExtLen (n - 15) else []

private theorem nat_div_add_le {a b d : Nat} (hd : 0 < d) : a / d + b / d ≤ (a + b) / d :=
  (Nat.le_div_iff_mul_le hd).mpr
    (by rw [Nat.add_mul]; exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d))

private theorem nat_add_div255_le {a b : Nat} :
    a + a / 255 + (b + b / 255) ≤ a + b + (a + b) / 255 := by
  rw [Nat.add_assoc a (a / 255), ← Nat.add_assoc (a / 255), Nat.add_comm (a / 255) b,
    Nat.add_assoc b (a / 255), ← Nat.add_assoc a b]
  exact Nat.add_le_add_left (nat_div_add_le (by decide)) (a + b)

private theorem lz4_max_lt64 {n : Nat} (hn : n ≤ 2113929216) :
    lz4MaxCompressedSize n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.add_le_add hn (Nat.div_le_div_right hn)) 16) (by decide)

private theorem bv32_hash_shr20_lt4096 (v : BitVec 32) :
    ((BitVec.setWidth 64 ((v * 2654435761#32) >>> 20#32))).toNat < 4096 := by
  rw [LeanQbe.T.FC.bv32_setWidth64_toNat, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (v * 2654435761#32).isLt

private theorem u32OfBytesLE_inj_step {a b : UInt8} {x y : Nat}
    (h : a.toNat + 256 * x = b.toNat + 256 * y) : a = b ∧ x = y := by
  have hm := congrArg (· % 256) h
  have hd := congrArg (· / 256) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt a.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt] at hm
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt a.toNat_lt, Nat.div_eq_of_lt b.toNat_lt, Nat.zero_add, Nat.zero_add] at hd
  exact ⟨UInt8.toNat_inj.mp hm, hd⟩

private theorem bv32_ofInt_ofBytes_take4_eq {src : List UInt8} {a b : Nat}
    (ha : a + 4 ≤ src.length) (hb : b + 4 ≤ src.length)
    (heq : BitVec.ofInt 32 (Int.ofBytes ((src.drop a).take 4)) =
      BitVec.ofInt 32 (Int.ofBytes ((src.drop b).take 4))) :
    ∀ k < 4, src[a + k]? = src[b + k]? := by
  have hu := congrArg BitVec.toNat heq
  rw [BytesU32.toNat_ofInt32_ofBytes_take4_zero_eq,
    BytesU32.toNat_ofInt32_ofBytes_take4_zero_eq] at hu
  dsimp only [BytesU32.u32AtBytes, BytesU32.u32OfBytesLE] at hu
  simp only [Nat.mul_zero, Nat.zero_add, FC.getD_drop, Nat.add_zero] at hu
  obtain ⟨h0, hu⟩ := u32OfBytesLE_inj_step hu
  obtain ⟨h1, hu⟩ := u32OfBytesLE_inj_step hu
  obtain ⟨h2, hu⟩ := u32OfBytesLE_inj_step hu
  have h3 : src.getD (a + 3) 0 = src.getD (b + 3) 0 := UInt8.toNat_inj.mp hu
  have hge (p k : Nat) (hp : p + 4 ≤ src.length) (hk : k < 4) :
      src[p + k]? = some (src.getD (p + k) 0) := by
    have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk p) hp
    rw [List.getElem?_eq_getElem hlt, list_getD_eq_getElem src 0 hlt]
  intro k hk
  rw [hge a k ha hk, hge b k hb hk]
  match k, hk with
  | 0, _ => exact congrArg some h0
  | 1, _ => exact congrArg some h1
  | 2, _ => exact congrArg some h2
  | 3, _ => exact congrArg some h3
  | _ + 4, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 4 _))

private theorem lz4_compress_work_carve {workPtr : BitVec 64} {wb : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwLen : 16384 ≤ wb.length) (hwFit : wb.length ≤ 2 ^ 64)
    (hm : (bytes workPtr wb ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = 4096 ∧
      (array (t := i32) workPtr ws ⋆
        (region (workPtr + 16384#64) (wb.length - 16384) ⋆ R)) m := by
  obtain ⟨ws, hws, hm'⟩ :=
    region_carve_array32_frame (cnt := 4096) hwLen hwFit (sep_mono (fun _ => bytes_to_region) hm)
  exact ⟨ws, hws, by fperm hm'⟩

private theorem lz4_compress_work_rejoin {workPtr : BitVec 64} {wLen : Nat}
    {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwLen : 16384 ≤ wLen) (hwFit : wLen ≤ 2 ^ 64) (hws : ws.length = 4096)
    (hm : (array (t := i32) workPtr ws ⋆
      region (workPtr + 16384#64) (wLen - 16384) ⋆ R) m) :
    ∃ wb' : List UInt8, wb'.length = wLen ∧ (bytes workPtr wb' ⋆ R) m := by
  have hm1 := sep_mono (fun _ => sep_mono (fun _ =>
    array_i32_to_region_len hws (by decide))) hm
  rw [region_merge_of_sum rfl (Nat.add_sub_of_le hwLen) hwFit] at hm1
  obtain ⟨wb', hwbLen, hba⟩ := region_to_byteArr_frame hwFit hm1
  exact ⟨wb', hwbLen, byteArr_to_bytes_frame (hwbLen ▸ hwFit) hba⟩

private theorem lz4_compress_final_facts {src dst : List UInt8}
    {srcLen dstCap anchor remLen outPos : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length) (hancLe : anchor.toNat ≤ srcLen.toNat)
    (hrem : remLen.toNat = srcLen.toNat - anchor.toNat)
    (houtBound : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255) :
    let lits := (src.drop anchor.toNat).take remLen.toNat
    lits = (src.take srcLen.toNat).drop anchor.toNat ∧
    outPos.toNat + (lz4EncodeSeq lits none).length ≤ lz4MaxCompressedSize srcLen.toNat ∧
    outPos.toNat + (lz4EncodeSeq lits none).length ≤ dst.length ∧
    outPos.toNat + (lz4EncodeSeq lits none).length < 2 ^ 64 := by
  have htake : (src.drop anchor.toNat).take remLen.toNat =
      (src.take srcLen.toNat).drop anchor.toNat := by
    rw [List.drop_take, hrem]
  have hseqLen := lz4EncodeSeq_final_len ((src.take srcLen.toNat).drop anchor.toNat)
  rw [List.length_drop, List.length_take_of_le hsrcLe] at hseqLen
  have hmax : outPos.toNat +
      (lz4EncodeSeq ((src.drop anchor.toNat).take remLen.toNat) none).length ≤
      lz4MaxCompressedSize srcLen.toNat := by
    rw [htake]
    have h1 := Nat.add_le_add houtBound hseqLen
    rw [← Nat.add_assoc] at h1
    have h2 := Nat.le_trans h1 (Nat.add_le_add_right nat_add_div255_le 2)
    rw [Nat.add_sub_of_le hancLe] at h2
    exact Nat.le_trans h2 (Nat.add_le_add_left (by decide : 2 ≤ 16) _)
  exact ⟨htake, hmax, Nat.le_trans hmax (Nat.le_trans hdstCap hdstLe),
    Nat.lt_of_le_of_lt (Nat.le_trans hmax hdstCap) dstCap.isLt⟩

private theorem lz4_emit_final_ret {src dstCur dst' : List UInt8}
    {srcLen anchor remLen outPos : BitVec 64}
    (htakeEq : (src.drop anchor.toNat).take remLen.toNat =
      (src.take srcLen.toNat).drop anchor.toNat)
    (hmaxF : outPos.toNat +
      (lz4EncodeSeq ((src.drop anchor.toNat).take remLen.toNat) none).length ≤
      lz4MaxCompressedSize srcLen.toNat)
    (h64F : outPos.toNat +
      (lz4EncodeSeq ((src.drop anchor.toNat).take remLen.toNat) none).length < 2 ^ 64)
    (hEncInv : ∀ t : List UInt8,
      Lz4Encodes ((src.take srcLen.toNat).take anchor.toNat)
        ((src.take srcLen.toNat).drop anchor.toNat) t →
      Lz4Encodes [] (src.take srcLen.toNat) (dstCur.take outPos.toNat ++ t))
    (htake' : dst'.take (outPos.toNat + (lz4EncodeSeq
      ((src.drop anchor.toNat).take remLen.toNat) none).length) =
      dstCur.take outPos.toNat ++ lz4EncodeSeq
        ((src.drop anchor.toNat).take remLen.toNat) none) :
    let ret := outPos + BitVec.ofNat 64
      (lz4EncodeSeq ((src.drop anchor.toNat).take remLen.toNat) none).length
    ret.toNat ≤ lz4MaxCompressedSize srcLen.toNat ∧
    Lz4Encodes [] (src.take srcLen.toNat) (dst'.take ret.toNat) := by
  have hlenOut : (outPos + BitVec.ofNat 64 (lz4EncodeSeq
      ((src.drop anchor.toNat).take remLen.toNat) none).length).toNat =
      outPos.toNat + (lz4EncodeSeq ((src.drop anchor.toNat).take remLen.toNat) none).length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h64F), Nat.mod_eq_of_lt h64F]
  refine ⟨by rw [hlenOut]; exact hmaxF, ?_⟩
  rw [hlenOut, htake', htakeEq]
  exact hEncInv _ (Lz4Encodes.final _ _)

private theorem lz4_ext_facts {src : List UInt8} {srcLen ip m : BitVec 64} {w : BitVec 32}
    (hsrcLe : srcLen.toNat ≤ src.length)
    (hmrefLt : (BitVec.setWidth 64 w).toNat < ip.toNat)
    (hmGe4 : 4 ≤ m.toNat) (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat)
    (h1Lim : (ip + m).toNat < (2 ^ 64 - 5 + srcLen.toNat) % 2 ^ 64) :
    ip.toNat + m.toNat < srcLen.toNat - 5 ∧
    (BitVec.setWidth 64 w).toNat + m.toNat < src.length ∧
    ip.toNat + m.toNat < src.length ∧
    (BitVec.setWidth 64 w + m).toNat + 1 ≤ src.length ∧
    (ip + m).toNat + 1 ≤ src.length := by
  have hip1 : 1 ≤ ip.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hmrefLt
  have h5 : 5 ≤ srcLen.toNat := Nat.le_trans (Nat.add_le_add hip1 hmGe4) hipmLe
  have hipm64 : ip.toNat + m.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hipmLe srcLen.isLt
  rw [ProofKit.raw_sub64_eq h5 srcLen.isLt, bv64_add_toNat hipm64] at h1Lim
  have hipM : ip.toNat + m.toNat < src.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1Lim (Nat.sub_le _ _)) hsrcLe
  have hmrefM : (BitVec.setWidth 64 w).toNat + m.toNat < src.length :=
    Nat.lt_trans (Nat.add_lt_add_right hmrefLt _) hipM
  have hmref64 : (BitVec.setWidth 64 w).toNat + m.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right hmrefLt _) hipm64
  exact ⟨h1Lim, hmrefM, hipM, (bv64_add_toNat hmref64).symm ▸ hmrefM,
    (bv64_add_toNat hipm64).symm ▸ hipM⟩

private theorem lz4_compress_tok_byte (a b : Nat) (ha : a < 16) (hb : b < 16) :
    UInt8.ofBitVec (BitVec.setWidth 8
      ((BitVec.ofNat 64 a <<< 4) ||| BitVec.ofNat 64 b)) =
      UInt8.ofNat ((a <<< 4) ||| b) := by
  refine congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq ?_)
  have ha64 : a < 2 ^ 64 := Nat.lt_trans ha (by decide)
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hsh : a * 2 ^ 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha (by decide)) (by decide)
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh]

private theorem lz4_compress_off_lo (off : BitVec 64) :
    UInt8.ofBitVec (BitVec.setWidth 8 (off &&& 255#64)) = UInt8.ofNat (off.toNat % 256) := by
  refine congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))]

private theorem lz4_compress_off_hi (off : BitVec 64) (hoff : off.toNat < 65536) :
    UInt8.ofBitVec (BitVec.setWidth 8 ((off >>> 8) &&& 255#64)) =
      UInt8.ofNat (off.toNat / 256) := by
  refine congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq ?_)
  have hdiv : off.toNat / 256 < 256 := Nat.div_lt_of_lt_mul hoff
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]

private theorem lz4_compress_emit_encodes {srcSlice dstCur dst5 encTail : List UInt8}
    {anchor ip outPos m off op5 : BitVec 64}
    (hsrcLe : ip.toNat + m.toNat ≤ srcSlice.length) (hancIp : anchor.toNat ≤ ip.toNat)
    (hmGe4 : 4 ≤ m.toNat) (hoffLt : 1 ≤ off.toNat) (hoffHi : off.toNat < 65536)
    (hmrefEq : off.toNat ≤ ip.toNat)
    (hMatch : ∀ k < m.toNat, srcSlice[(ip.toNat - off.toNat) + k]? = srcSlice[ip.toNat + k]?)
    (hEncInv : ∀ t : List UInt8,
      Lz4Encodes (srcSlice.take anchor.toNat) (srcSlice.drop anchor.toNat) t →
      Lz4Encodes [] srcSlice (dstCur.take outPos.toNat ++ t))
    (hEncTail : Lz4Encodes (srcSlice.take (ip.toNat + m.toNat))
      (srcSlice.drop (ip.toNat + m.toNat)) encTail)
    (hdstEq : dst5.take op5.toNat =
      dstCur.take outPos.toNat ++ lz4EncodeSeq
        ((srcSlice.drop anchor.toNat).take (ip.toNat - anchor.toNat)) (some (off.toNat, m.toNat))) :
    Lz4Encodes [] srcSlice (dst5.take op5.toNat ++ encTail) := by
  rw [hdstEq, List.append_assoc]; apply hEncInv
  let acc := srcSlice.take anchor.toNat
  let lits := (srcSlice.drop anchor.toNat).take (ip.toNat - anchor.toNat)
  let mb := (srcSlice.drop ip.toNat).take m.toNat
  let rem := srcSlice.drop (ip.toNat + m.toNat)
  have hPref : acc ++ lits = srcSlice.take ip.toNat := by
    have hA : (srcSlice.take ip.toNat).take anchor.toNat = acc := by
      dsimp only [acc]; rw [List.take_take, Nat.min_eq_left hancIp]
    dsimp only [lits]; rw [← hA, ← List.drop_take, List.take_append_drop]
  have hPrefM : acc ++ lits ++ mb = srcSlice.take (ip.toNat + m.toNat) := by
    have hM : (srcSlice.take (ip.toNat + m.toNat)).drop ip.toNat = mb := by
      dsimp only [mb]; rw [List.drop_take, Nat.add_sub_cancel_left]
    have hI : (srcSlice.take (ip.toNat + m.toNat)).take ip.toNat = srcSlice.take ip.toNat := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    rw [hPref, ← hI, ← hM, List.take_append_drop]
  have hDrop : lits ++ mb ++ rem = srcSlice.drop anchor.toNat := by
    have hmbRem : mb ++ rem = srcSlice.drop ip.toNat := by
      dsimp only [mb, rem]; rw [← List.drop_drop, List.take_append_drop]
    have hsub : srcSlice.drop ip.toNat =
        (srcSlice.drop anchor.toNat).drop (ip.toNat - anchor.toNat) := by
      rw [List.drop_drop, Nat.add_sub_of_le hancIp]
    rw [List.append_assoc, hmbRem, hsub]; exact List.take_append_drop _ _
  have hoffLen : off.toNat ≤ (acc ++ lits).length := by
    rw [hPref, List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hsrcLe)]; exact hmrefEq
  have hmbLen : mb.length = m.toNat :=
    List.length_take_of_le (List.length_drop ▸ Nat.le_sub_of_add_le' hsrcLe)
  have hcopy : lz4CopyMatch (acc ++ lits) off.toNat m.toNat = acc ++ lits ++ mb := by
    rw [hPrefM, hPref]
    exact lz4CopyMatch_eq_append_of_match srcSlice ip.toNat off.toNat m.toNat hoffLt hmrefEq hsrcLe
      (fun k hk => by simp only [List.getD_eq_getElem?_getD, hMatch k hk])
  have hStep := Lz4Encodes.step hoffLt hoffLen hoffHi hmGe4 hmbLen hcopy
    (by simpa [hPrefM, rem] using hEncTail)
  rwa [hDrop] at hStep

private def lz4MatchCandPred (src : List UInt8) (ip mref : BitVec 64) (vip : BitVec 32)
    (mrefExpr : Mem 64) (v : BitVec 64) (m : Mem 64) : Prop :=
  m = mrefExpr ∧ (v ≠ 0#64 → mref.toNat < ip.toNat ∧ ip.toNat - mref.toNat < 65536 ∧
    BitVec.ofInt 32 (Int.ofBytes ((src.drop mref.toNat).take 4)) = vip)

private abbrev EmitBlock : List Ty → Type := fun ts => Tup Val ts → Mem 64 → Prop

private abbrev mkBin (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .let_ { sig := [i64, i64], code := c, args := (a, b, ()) } k

private abbrev mkCmp (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool (by decide), args := (a, b, ()) } k

private abbrev mkTrunc (a : Arg Val i64)
    (k : Tup Val [Ty.bits 8] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .let_ { sig := [i64], code := OpCode.trunc 64 8, args := (a, ()) } k

private abbrev lz4HashInitExpr (workPtr : BitVec 64) (K : Expr Val EmitBlock [i64]) :
    Expr Val EmitBlock [i64] :=
  .group (fun Js => .cons (fun (p : Tup Val [i64]) =>
    mkCmp .ult (Arg.var p.fst) (Arg.imm 4096) fun p_1 =>
    .jnz (Arg.var p_1.fst)
      (mkBin (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 4) fun p_2 =>
        mkBin (OpCode.add i64) (Arg.var workPtr) (Arg.var p_2.fst) fun p_3 =>
        .store (t := i32) (Arg.imm 0) (Arg.var p_3.fst)
          (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1) fun p_4 =>
            .jump Js.fst (Arg.var p_4.fst, ())))
      K) .nil)
    fun Js => .jump Js.fst (Arg.imm 0, ())

private abbrev lz4Clamp15Expr (x : BitVec 64)
    (K : Tup Val [i64] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .group (fun _Js => .cons K .nil) fun Js =>
    mkCmp .uge (Arg.var x) (Arg.imm 15) fun p =>
      .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 15, ())) (.jump Js.fst (Arg.var x, ()))

private abbrev lz4EmitTokExpr (dstPtr outPos m litLen : BitVec 64)
    (K : Tup Val [i64] → Tup Val [i64] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  lz4Clamp15Expr litLen fun (p : Tup Val [i64]) =>
    mkBin (OpCode.sub i64) (Arg.var m) (Arg.imm 4) fun p_1 =>
    lz4Clamp15Expr p_1.fst fun (p_2 : Tup Val [i64]) =>
      mkBin (OpCode.add i64) (Arg.var dstPtr) (Arg.var outPos) fun p_3 =>
      mkBin (OpCode.shl i64) (Arg.var p.fst) (Arg.imm 4) fun p =>
      mkBin (OpCode.or i64) (Arg.var p.fst) (Arg.var p_2.fst) fun p =>
      mkTrunc (Arg.var p.fst) fun p =>
      .store (Arg.var p.fst) (Arg.var p_3.fst)
        (mkBin (OpCode.add i64) (Arg.var outPos) (Arg.imm 1) fun p => K p_1 p)

private abbrev lz4WriteExtOrSkipExpr (dstPtr opVar lenVar : BitVec 64)
    (K : Tup Val [i64] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .group (fun _Js => .cons K .nil) fun Js =>
    mkCmp .uge (Arg.var lenVar) (Arg.imm 15) fun p_c =>
    .jnz (Arg.var p_c.fst)
      (mkBin (OpCode.sub i64) (Arg.var lenVar) (Arg.imm 15) fun p_sub =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "lz4_write_ext"
        (Arg.var dstPtr, Arg.var opVar, Arg.var p_sub.fst, ())
        fun (p_r : Tup Val [i64]) => .jump Js.fst (Arg.var p_r.fst, ()))
      (.jump Js.fst (Arg.var opVar, ()))

private abbrev lz4LitCopyExpr (srcPtr dstPtr anchor op2 litLen : BitVec 64)
    (K : Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .group (fun Js4 => .cons (fun (p_4 : Tup Val [i64]) =>
    mkCmp .ult (Arg.var p_4.fst) (Arg.var litLen) fun p_5 =>
    .jnz (Arg.var p_5.fst)
      (mkBin (OpCode.add i64) (Arg.var op2) (Arg.var p_4.fst) fun p =>
        mkBin (OpCode.add i64) (Arg.var dstPtr) (Arg.var p.fst) fun p =>
        mkBin (OpCode.add i64) (Arg.var anchor) (Arg.var p_4.fst) fun p_6 =>
        mkBin (OpCode.add i64) (Arg.var srcPtr) (Arg.var p_6.fst) fun p_7 =>
        .load (.bits 8) (Arg.var p_7.fst) fun ld => .store (Arg.var ld) (Arg.var p.fst)
          (mkBin (OpCode.add i64) (Arg.var p_4.fst) (Arg.imm 1) fun p =>
          .jump Js4.fst (Arg.var p.fst, ())))
      K) .nil)
    fun Js4 => .jump Js4.fst (Arg.imm 0, ())

private abbrev lz4Off16StoreExpr (dstPtr op2 litLen off : BitVec 64)
    (K : Tup Val [i64] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  mkBin (OpCode.add i64) (Arg.var op2) (Arg.var litLen) fun p =>
  mkBin (OpCode.add i64) (Arg.var dstPtr) (Arg.var p.fst) fun p_6 =>
  mkBin (OpCode.and i64) (Arg.var off) (Arg.imm 255) fun p_7 =>
  mkTrunc (Arg.var p_7.fst) fun p_8 => .store (Arg.var p_8.fst) (Arg.var p_6.fst)
    (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1) fun p_9 =>
    mkBin (OpCode.add i64) (Arg.var dstPtr) (Arg.var p_9.fst) fun p_10 =>
    mkBin (OpCode.lshr i64) (Arg.var off) (Arg.imm 8) fun p_11 =>
    mkBin (OpCode.and i64) (Arg.var p_11.fst) (Arg.imm 255) fun p_12 =>
    mkTrunc (Arg.var p_12.fst) fun p_13 => .store (Arg.var p_13.fst) (Arg.var p_10.fst)
      (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.imm 2) fun p => K p))

private def lz4CompressEmitExpr (srcPtr dstPtr anchor ip outPos m litLen off : BitVec 64)
    (JsNext : EmitBlock [i64, i64, i64]) : Expr Val EmitBlock [i64] :=
  lz4EmitTokExpr dstPtr outPos m litLen fun p_1 p =>
    lz4WriteExtOrSkipExpr dstPtr p.fst litLen fun (p : Tup Val [i64]) =>
    lz4LitCopyExpr srcPtr dstPtr anchor p.fst litLen
      (lz4Off16StoreExpr dstPtr p.fst litLen off fun p =>
        lz4WriteExtOrSkipExpr dstPtr p.fst p_1.fst fun (p : Tup Val [i64]) =>
        mkBin (OpCode.add i64) (Arg.var ip) (Arg.var m) fun p_14 =>
        .jump JsNext (Arg.var p_14.fst, Arg.var p_14.fst, Arg.var p.fst, ()))

private abbrev lz4MatchExtLoopExpr (srcPtr ip mref limit : BitVec 64)
    (K : Tup Val [i64, i64] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .group (fun Js => .cons (fun (p : Tup Val [i64, i64]) =>
    mkCmp .ne (Arg.var p.snd.fst) (Arg.imm 0) fun p_1 =>
    .jnz (Arg.var p_1.fst)
      (.group (fun _Js1 => .cons (fun (q : Tup Val [i64, i64]) =>
        .jump Js.fst (Arg.var q.fst, Arg.var q.snd.fst, ())) .nil) fun Js1 =>
        mkBin (OpCode.add i64) (Arg.var ip) (Arg.var p.fst) fun p_2 =>
        mkCmp .ult (Arg.var p_2.fst) (Arg.var limit) fun p_3 =>
        .jnz (Arg.var p_3.fst)
          (.group (fun _Js2 => .cons (fun (q : Tup Val [i64, i64]) =>
            .jump Js1.fst (Arg.var q.fst, Arg.var q.snd.fst, ())) .nil) fun Js2 =>
            mkBin (OpCode.add i64) (Arg.var mref) (Arg.var p.fst) fun p_4 =>
            mkBin (OpCode.add i64) (Arg.var srcPtr) (Arg.var p_4.fst) fun p_5 =>
            .load (.bits 8) (Arg.var p_5.fst) fun ld =>
            mkBin (OpCode.add i64) (Arg.var ip) (Arg.var p.fst) fun p_6 =>
            mkBin (OpCode.add i64) (Arg.var srcPtr) (Arg.var p_6.fst) fun p_7 =>
            .load (.bits 8) (Arg.var p_7.fst) fun ld_1 =>
            .let_ { sig := [Ty.bits 8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) }
              fun p_8 =>
            .let_ { sig := [Ty.bits 8], code := OpCode.zext 8 32, args := (Arg.var ld_1, ()) }
              fun p_9 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool (by decide),
                    args := (Arg.var p_8.fst, Arg.var p_9.fst, ()) } fun p_10 =>
            .jnz (Arg.var p_10.fst)
              (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1) fun p_11 =>
                .jump Js2.fst (Arg.var p_11.fst, Arg.var p.snd.fst, ()))
              (.jump Js2.fst (Arg.var p.fst, Arg.imm 0, ())))
          (.jump Js1.fst (Arg.var p.fst, Arg.imm 0, ())))
      (K p)) .nil)
    fun Js => .jump Js.fst (Arg.imm 4, Arg.imm 1, ())

private theorem lz4_hash_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr : BitVec 64} {ws0 : List (BitVec 32)} {frame : Mem 64 → Prop} {mem : Mem 64}
    {K : Expr Val EmitBlock [i64]} (hws0 : ws0.length = 4096)
    (hm : (array (t := i32) workPtr ws0 ⋆ frame) mem)
    (hCont : ∀ ws1 m1, ws1.length = 4096 → (array (t := i32) workPtr ws1 ⋆ frame) m1 →
      wp Γ Q X K m1) :
    wp Γ Q X (lz4HashInitExpr workPtr K) mem := by
  refine wp_loop_inv (ts := [i64])
    (fun (hi, ()) ml1 => ∃ ws1 : List (BitVec 32),
      ws1.length = 4096 ∧ hi.toNat ≤ 4096 ∧ (array (t := i32) workPtr ws1 ⋆ frame) ml1)
    (fun (hi, ()) _ => 4096 - hi.toNat)
    (fun _ _ => by sym => fsteps; tactic => exact ⟨ws0, hws0, Nat.zero_le _, hm⟩)
    (fun _ (hi, ()) ml1 ⟨ws1, hws1Len, _, hm1⟩ _ => by
      sym =>
        fsteps_nogrp
        · tactic => exact (ProofKit.bv64_step1_of_lt (by decide : 4096 < 2 ^ 64) hc).2.2.1
        · tactic =>
            rename_i _ pk _ hpk hm_nxt
            exact ⟨pk, hpk.trans hws1Len,
              (ProofKit.bv64_step1_of_lt (by decide : 4096 < 2 ^ 64) hc).2.1, hm_nxt⟩
        · tactic => exact hCont ws1 ml1 hws1Len hm1)

private theorem lz4_clamp15_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {x : BitVec 64}
    {K : Tup Val [i64] → Expr Val EmitBlock [i64]} {m : Mem 64}
    (hK : wp Γ Q X (K (BitVec.ofNat 64 (min x.toNat 15), ())) m) :
    wp Γ Q X (lz4Clamp15Expr x K) m := by
  refine wp_join_group (ts := [i64])
    (fun (v, ()) ml => ml = m ∧ v = BitVec.ofNat 64 (min x.toNat 15))
    (fun _ (v, ()) ml ⟨hml, hv⟩ => hml ▸ hv ▸ hK)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic => exact ⟨rfl, by rw [Nat.min_eq_right (show 15 ≤ x.toNat from hc)]; rfl⟩
        · tactic =>
            have hlt : x.toNat < 15 := Nat.lt_of_not_le hc
            exact ⟨rfl, by rw [Nat.min_eq_left (Nat.le_of_lt hlt)]; simp⟩)

private theorem lz4_emit_tok_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {dstPtr outPos m litLen : BitVec 64} {dstCur : List UInt8}
    {frame : Mem 64 → Prop} {mem : Mem 64}
    {K : Tup Val [i64] → Tup Val [i64] → Expr Val EmitBlock [i64]}
    (hmGe4 : 4 ≤ m.toNat) (htokBound : outPos.toNat + 1 ≤ dstCur.length)
    (hdstFit : dstCur.length ≤ 2 ^ 64) (hout64 : outPos.toNat + 1 < 2 ^ 64)
    (hm : (bytes dstPtr dstCur ⋆ frame) mem)
    (hCont : ∀ pkTok m1, pkTok.length = dstCur.length →
      (outPos + 1).toNat = outPos.toNat + 1 →
      pkTok.take (outPos.toNat + 1) = dstCur.take outPos.toNat ++
        [UInt8.ofNat (((min litLen.toNat 15) <<< 4) ||| min (m.toNat - 4) 15)] →
      (bytes dstPtr pkTok ⋆ frame) m1 →
      wp Γ Q X (K (m - 4, ()) (outPos + 1, ())) m1) :
    wp Γ Q X (lz4EmitTokExpr dstPtr outPos m litLen K) mem := by
  refine lz4_clamp15_wp ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      refine lz4_clamp15_wp ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i pkTok pkTokH hpkTokLen hmTok
          have hmlAdj : (m - 4#64).toNat = m.toNat - 4 :=
            bv64_sub_toNat (show (4 : BitVec 64).toNat ≤ m.toNat from hmGe4)
          have htk : pkTok.take (outPos.toNat + 1) = dstCur.take outPos.toNat ++
              [UInt8.ofNat (((min litLen.toNat 15) <<< 4) ||| min (m.toNat - 4) 15)] := by
            rw [pkTokH, toBytes1_bv8, lz4_compress_tok_byte (min litLen.toNat 15)
                (min (m - 4#64).toNat 15)
                (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
                (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)), hmlAdj]
            exact take_add1_splice dstCur outPos.toNat _ (Nat.le_of_lt htokBound)
          exact hCont pkTok _ hpkTokLen (bv64_add1_toNat hout64) htk hmTok

private theorem lz4_write_ext_or_skip_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hWriteExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec)
    {dstPtr : BitVec 64} {dstLen outStart : Nat} {dstCur basePref : List UInt8}
    (frame : Mem 64 → Prop) {mem : Mem 64} {opStart lenVar : BitVec 64}
    {K : Tup Val [i64] → Expr Val EmitBlock [i64]}
    (hDstLen : dstCur.length = dstLen) (hOp : opStart.toNat = outStart)
    (hPref : dstCur.take outStart = basePref)
    (hBound : outStart + (lz4ExtBytes lenVar.toNat).length ≤ dstLen)
    (hFit : dstLen ≤ 2 ^ 64)
    (hExtBound64 : outStart + (lz4ExtBytes lenVar.toNat).length < 2 ^ 64)
    (hm : (bytes dstPtr dstCur ⋆ frame) mem)
    (hCont : ∀ opNext dst2 m2,
      dst2.length = dstLen → opNext.toNat = outStart + (lz4ExtBytes lenVar.toNat).length →
      dst2.take opNext.toNat = basePref ++ lz4ExtBytes lenVar.toNat →
      (bytes dstPtr dst2 ⋆ frame) m2 → wp Γ Q X (K (opNext, ())) m2) :
    wp Γ Q X (lz4WriteExtOrSkipExpr dstPtr opStart lenVar K) mem := by
  refine wp_join_group (ts := [i64])
    (fun (op, ()) m => ∃ dst2 : List UInt8,
      dst2.length = dstLen ∧ op.toNat = outStart + (lz4ExtBytes lenVar.toNat).length ∧
      dst2.take op.toNat = basePref ++ lz4ExtBytes lenVar.toNat ∧ (bytes dstPtr dst2 ⋆ frame) m)
    (fun _Js (opNext, ()) ml ⟨dst2, hdst2Len, hopNext, hdst2Take, hm2⟩ =>
      hCont opNext dst2 ml hdst2Len hopNext hdst2Take hm2)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic =>
            have hge15 : 15 ≤ lenVar.toNat := hc
            have hextEq : lz4ExtBytes lenVar.toNat = lz4WriteExtLen (lenVar - 15).toNat := by
              dsimp only [lz4ExtBytes]
              rw [ite_eq_left hge15, bv64_sub_toNat (show (15 : BitVec 64).toNat ≤ _ from hge15)]
              rfl
            have hlenEq : (lz4WriteExtLen (lenVar - 15).toNat).length =
                (lz4ExtBytes lenVar.toNat).length := congrArg List.length hextEq.symm
            fcall hWriteExt
            sym =>
              fsteps
              tactic =>
                rename_i dst2 m2 hlen2 htake2
                have hopNext : (opStart + BitVec.ofNat 64
                    (lz4WriteExtLen (lenVar - 15).toNat).length).toNat =
                    outStart + (lz4ExtBytes lenVar.toNat).length := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hOp, hlenEq,
                    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hExtBound64),
                    Nat.mod_eq_of_lt hExtBound64]
                refine ⟨dst2, hlen2.trans hDstLen, hopNext, ?_, hm⟩
                rw [hopNext, ← hlenEq, ← hOp, htake2, hOp, hPref, hextEq]
        · tactic =>
            have hextNil : (if 15 ≤ lenVar.toNat then lz4WriteExtLen (lenVar.toNat - 15) else []) =
                [] := ite_eq_right (hc : ¬ 15 ≤ lenVar.toNat)
            exact ⟨dstCur, hDstLen, by rw [hOp, hextNil, List.length_nil, Nat.add_zero],
              by rw [hOp, hextNil, List.append_nil, hPref], hm⟩)

private theorem lz4_lit_copy_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {srcPtr dstPtr anchor op2 litLen : BitVec 64} {src dst2 : List UInt8} {dstLen : Nat}
    {frame : Mem 64 → Prop} {m2 : Mem 64} {K : Expr Val EmitBlock [i64]}
    (hsrcBound : anchor.toNat + litLen.toNat ≤ src.length) (hsrcFit : src.length ≤ 2 ^ 64)
    (hdst2Len : dst2.length = dstLen) (hop2Bound : op2.toNat + litLen.toNat ≤ dstLen)
    (hdstFit : dstLen ≤ 2 ^ 64)
    (hm2 : (bytes dstPtr dst2 ⋆ (bytes srcPtr src ⋆ frame)) m2)
    (hCont : ∀ dstL mL, dstL.length = dstLen →
      dstL.take (op2.toNat + litLen.toNat) =
        dst2.take op2.toNat ++ (src.drop anchor.toNat).take litLen.toNat →
      (bytes dstPtr dstL ⋆ (bytes srcPtr src ⋆ frame)) mL → wp Γ Q X K mL) :
    wp Γ Q X (lz4LitCopyExpr srcPtr dstPtr anchor op2 litLen K) m2 := by
  refine wp_loop_inv (ts := [i64])
    (fun (li, ()) mlL => ∃ dstL : List UInt8,
      dstL.length = dstLen ∧ li.toNat ≤ litLen.toNat ∧
      dstL.take (op2.toNat + li.toNat) =
        dst2.take op2.toNat ++ (src.drop anchor.toNat).take li.toNat ∧
      (bytes dstPtr dstL ⋆ (bytes srcPtr src ⋆ frame)) mlL)
    (fun (li, ()) _ => litLen.toNat - li.toNat)
    (fun _ _ => by
      sym => fsteps; tactic => exact ⟨dst2, hdst2Len, Nat.zero_le _, by simp, hm2⟩)
    (fun _ (li, ()) mlL ⟨dstL, hdstLLen, hliLe, hdstLPref, hmL⟩ _ => by
      have hdstLLt64 : dstL.length ≤ 2 ^ 64 := hdstLLen ▸ hdstFit
      sym =>
        fstep; fstep
        · tactic =>
            have haLt : anchor.toNat + li.toNat < src.length :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc anchor.toNat) hsrcBound
            have hoLt : op2.toNat + li.toNat < dstL.length :=
              hdstLLen ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc op2.toNat) hop2Bound
            have haL : (anchor + li).toNat = anchor.toNat + li.toNat :=
              bv64_add_toNat (Nat.lt_of_lt_of_le haLt hsrcFit)
            have hoL : (op2 + li).toNat = op2.toNat + li.toNat :=
              bv64_add_toNat (Nat.lt_of_lt_of_le hoLt hdstLLt64)
            have _hDstBnd : (op2 + li).toNat + 1 ≤ dstL.length := hoL ▸ hoLt
            have _hSrcBnd : (anchor + li).toNat + 1 ≤ src.length := haL ▸ haLt
            obtain ⟨hli1, hliLe', hDec, _⟩ := ProofKit.bv64_step1_bv hc
            sym =>
              fsteps
              · tactic => exact hDec
              · tactic =>
                  rename_i ldL _mL' dstL' hdstL' hlenL' hmL'
                  refine ⟨dstL', hlenL'.trans hdstLLen, hliLe', ?_, by fperm hmL'⟩
                  rw [hdstL', show (li + 1).toNat = li.toNat + 1 from hli1]
                  exact ProofKit.lit_copy_step_pref hoLt haLt haL hoL hdstLPref
        · tactic =>
            exact hCont dstL mlL hdstLLen
              (ProofKit.nat_eq_of_le_not_lt hliLe hc ▸ hdstLPref) hmL)

private theorem lz4_off16_store_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {dstPtr op2 litLen off : BitVec 64} {dstL : List UInt8} {dstLen : Nat}
    {frame : Mem 64 → Prop} {mL : Mem 64} {K : Tup Val [i64] → Expr Val EmitBlock [i64]}
    (hdstLLen : dstL.length = dstLen) (hdstFit : dstLen ≤ 2 ^ 64)
    (hoffBnd : op2.toNat + litLen.toNat + 2 ≤ dstLen)
    (hoff64 : op2.toNat + litLen.toNat + 2 < 2 ^ 64) (hoffLt : off.toNat < 65536)
    (hmL : (bytes dstPtr dstL ⋆ frame) mL)
    (hCont : ∀ pkO1 mO1, pkO1.length = dstLen →
      ((op2 + litLen) + 2).toNat = op2.toNat + litLen.toNat + 2 →
      pkO1.take (op2.toNat + litLen.toNat + 2) =
        dstL.take (op2.toNat + litLen.toNat) ++
          [UInt8.ofNat (off.toNat % 256), UInt8.ofNat (off.toNat / 256)] →
      (bytes dstPtr pkO1 ⋆ frame) mO1 →
      wp Γ Q X (K ((op2 + litLen) + 2, ())) mO1) :
    wp Γ Q X (lz4Off16StoreExpr dstPtr op2 litLen off K) mL := by
  have hdstLLt64 : dstL.length ≤ 2 ^ 64 := hdstLLen ▸ hdstFit
  have h12 : op2.toNat + litLen.toNat + 1 ≤ op2.toNat + litLen.toNat + 2 :=
    Nat.add_le_add_left (by decide) _
  have hop3 : (op2 + litLen).toNat = op2.toNat + litLen.toNat :=
    bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hoff64)
  have hop21 : ((op2 + litLen) + 1).toNat = (op2 + litLen).toNat + 1 :=
    bv64_add1_toNat (hop3 ▸ Nat.lt_of_le_of_lt h12 hoff64)
  have hb0 : (op2 + litLen).toNat + 1 ≤ dstL.length :=
    hop3 ▸ hdstLLen ▸ Nat.le_trans h12 hoffBnd
  have hb1 : ((op2 + litLen) + 1).toNat + 1 ≤ dstL.length :=
    hop21 ▸ hop3 ▸ hdstLLen ▸ hoffBnd
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pkO0 pkO0H hpkO0Len hmO0 _mO1 pkO1 pkO1H hpkO1Len hmO1
      have hop4 : ((op2 + litLen) + 2).toNat = op2.toNat + litLen.toNat + 2 :=
        (bv64_add_toNat (hop3 ▸ hoff64)).trans (congrArg (· + 2) hop3)
      have hp0 : pkO0.take ((op2 + litLen).toNat + 1) =
          dstL.take (op2 + litLen).toNat ++ [UInt8.ofNat (off.toNat % 256)] := by
        rw [pkO0H, toBytes1_bv8, lz4_compress_off_lo]
        exact take_add1_splice dstL _ _ (Nat.le_of_lt hb0)
      have hp1 : pkO1.take (((op2 + litLen) + 1).toNat + 1) =
          pkO0.take ((op2 + litLen) + 1).toNat ++ [UInt8.ofNat (off.toNat / 256)] := by
        rw [pkO1H, toBytes1_bv8, lz4_compress_off_hi _ hoffLt]
        exact take_add1_splice pkO0 _ _ (hpkO0Len ▸ Nat.le_of_lt hb1)
      rw [hop21] at hp1
      have htake : pkO1.take (op2.toNat + litLen.toNat + 2) =
          dstL.take (op2.toNat + litLen.toNat) ++
            [UInt8.ofNat (off.toNat % 256), UInt8.ofNat (off.toNat / 256)] := by
        rw [← hop3, show (op2 + litLen).toNat + 2 = (op2 + litLen).toNat + 1 + 1 from rfl,
          hp1, hp0, List.append_assoc]; rfl
      exact hCont pkO1 _ (hpkO1Len.trans (hpkO0Len.trans hdstLLen)) hop4 htake hmO1
    all_goals tactic =>
      try rename_i pkO0 _ hpkO0Len _; try rw [hpkO0Len]
      first | exact hb0 | exact hb1

private theorem lz4_add_jump3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Js : EmitBlock [i64, i64, i64]} {a b c : BitVec 64} {m : Mem 64}
    (hJ : Js (a + b, a + b, c, ()) m) :
    wp Γ Q X (mkBin (OpCode.add i64) (Arg.var a) (Arg.var b) fun p =>
      .jump Js (Arg.var p.fst, Arg.var p.fst, Arg.var c, ())) m := by
  sym => fsteps

private theorem lz4_sub2_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {a b c : BitVec 64}
    {K : Tup Val [i64] → Tup Val [i64] → Expr Val EmitBlock [i64]} {m : Mem 64}
    (hK : wp Γ Q X (K (a - b, ()) (a - c, ())) m) :
    wp Γ Q X (mkBin (OpCode.sub i64) (Arg.var a) (Arg.var b) fun p1 =>
      mkBin (OpCode.sub i64) (Arg.var a) (Arg.var c) fun p2 => K p1 p2) m := by
  sym => fstep; fstep; tactic => exact hK

private theorem lz4_emit_seq_eq {src dstCur dst2 dstL dst5 : List UInt8}
    {srcLen anchor ip outPos op2 op5 m off litLen : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length)
    (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat) (hlitLen : litLen.toNat = ip.toNat - anchor.toNat)
    (hoffLt : off.toNat < 65536)
    (hdst2Take : dst2.take op2.toNat = dstCur.take outPos.toNat ++
      [UInt8.ofNat (((min litLen.toNat 15) <<< 4) ||| min (m.toNat - 4) 15)] ++
      lz4ExtBytes litLen.toNat)
    (hdstLPref : dstL.take (op2.toNat + litLen.toNat) =
      dst2.take op2.toNat ++ (src.drop anchor.toNat).take litLen.toNat)
    (hdst5Take : dst5.take op5.toNat = dstL.take (op2.toNat + litLen.toNat) ++
      [UInt8.ofNat (off.toNat % 256), UInt8.ofNat (off.toNat / 256)] ++
      lz4ExtBytes (m.toNat - 4)) :
    dst5.take op5.toNat = dstCur.take outPos.toNat ++
      lz4EncodeSeq (((src.take srcLen.toNat).drop anchor.toNat).take (ip.toNat - anchor.toNat))
        (some (off.toNat, m.toNat)) := by
  let srcSlice := src.take srcLen.toNat
  have hsubLe : ip.toNat - anchor.toNat ≤ srcLen.toNat - anchor.toNat :=
    Nat.sub_le_sub_right (Nat.le_trans (Nat.le_add_right _ _) hipmLe) _
  have hlitsEq : (srcSlice.drop anchor.toNat).take (ip.toNat - anchor.toNat) =
      (src.drop anchor.toNat).take litLen.toNat := by
    dsimp only [srcSlice]; rw [List.drop_take, List.take_take, hlitLen, Nat.min_eq_left hsubLe]
  have hlitsLen : ((srcSlice.drop anchor.toNat).take (ip.toNat - anchor.toNat)).length =
      litLen.toNat := by
    rw [List.length_take_of_le
      (by rw [List.length_drop, List.length_take_of_le hsrcLe]; exact hsubLe), hlitLen]
  rw [hdst5Take, hdstLPref, ← hlitsEq, hdst2Take]
  dsimp only [lz4EncodeSeq, lz4ExtBytes]; rw [hlitsLen]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hoffLt)]

private theorem lz4_emit_plan_bounds {dstCur : List UInt8}
    {srcLen dstCap anchor ip outPos m litLen mlAdj : BitVec 64} {dstLen : Nat}
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dstLen) (hdstCurLen : dstCur.length = dstLen)
    (hancIp : anchor.toNat ≤ ip.toNat) (hmGe4 : 4 ≤ m.toNat)
    (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat)
    (houtBound : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255)
    (hlitEq : litLen = ip - anchor) (hmlEq : mlAdj = m - 4) :
    let pre := (outPos.toNat + 1) + (lz4ExtBytes litLen.toNat).length
    let total := pre + litLen.toNat + 2 + (lz4ExtBytes mlAdj.toNat).length
    outPos.toNat + 1 ≤ dstCur.length ∧ pre ≤ dstLen ∧ pre < 2 ^ 64 ∧
    total ≤ ip.toNat + m.toNat + (ip.toNat + m.toNat) / 255 ∧
    total ≤ dstLen ∧ total < 2 ^ 64 ∧ (ip + m).toNat = ip.toNat + m.toNat := by
  intro pre total
  have hlitLen : litLen.toNat = ip.toNat - anchor.toNat := by rw [hlitEq, bv64_sub_toNat hancIp]
  have hmlAdj : mlAdj.toNat = m.toNat - 4 := by
    rw [hmlEq, bv64_sub_toNat (show (4 : BitVec 64).toNat ≤ m.toNat from hmGe4)]; rfl
  have hseq := lz4EncodeSeq_match_len (List.replicate litLen.toNat 0) 0 m.toNat hmGe4
  have hseq' : 1 + (lz4ExtBytes litLen.toNat).length + litLen.toNat + 2 +
      (lz4ExtBytes mlAdj.toNat).length ≤
      litLen.toNat + m.toNat + (litLen.toNat + m.toNat) / 255 := by
    simpa only [lz4EncodeSeq, lz4ExtBytes, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, ← hmlAdj] using hseq
  have hsum : anchor.toNat + (litLen.toNat + m.toNat) = ip.toNat + m.toNat := by
    rw [hlitLen, ← Nat.add_assoc, Nat.add_sub_of_le hancIp]
  have hbOut : total ≤ ip.toNat + m.toNat + (ip.toNat + m.toNat) / 255 := by
    have h1 := Nat.le_trans (Nat.add_le_add houtBound hseq') nat_add_div255_le
    rw [hsum] at h1
    simpa only [total, pre, Nat.add_assoc] using h1
  have hmax : ip.toNat + m.toNat + (ip.toNat + m.toNat) / 255 ≤
      lz4MaxCompressedSize srcLen.toNat :=
    Nat.le_trans (Nat.add_le_add hipmLe (Nat.div_le_div_right hipmLe)) (Nat.le_add_right _ 16)
  have hbDst : total ≤ dstLen :=
    Nat.le_trans hbOut (Nat.le_trans hmax (Nat.le_trans hdstCap hdstLe))
  have hb64 : total < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hbOut (Nat.le_trans hmax hdstCap)) dstCap.isLt
  have hpre : pre ≤ total :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  exact ⟨hdstCurLen.symm ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpre hbDst),
    Nat.le_trans hpre hbDst, Nat.lt_of_le_of_lt hpre hb64, hbOut, hbDst, hb64,
    bv64_add_toNat (Nat.lt_of_le_of_lt hipmLe srcLen.isLt)⟩

private theorem lz4_compress_emit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hWriteExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec)
    {JsNext : Tup Val [i64, i64, i64] → Mem 64 → Prop}
    {srcPtr srcLen dstPtr dstCap workPtr anchor ip outPos m mref : BitVec 64}
    {src dstCur : List UInt8} {dstLen wbLen : Nat} {pk1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcFit : src.length ≤ 2 ^ 64)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dstLen) (hdstCurLen : dstCur.length = dstLen)
    (hdstFit : dstLen ≤ 2 ^ 64)
    (hancIp : anchor.toNat ≤ ip.toNat) (hmGe4 : 4 ≤ m.toNat)
    (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat)
    (houtBound : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255)
    (hmrefLt : mref.toNat < ip.toNat) (hmref65 : ip.toNat - mref.toNat < 65536)
    (hMatchK : ∀ k < m.toNat,
      (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]?)
    (hEncInv : ∀ t : List UInt8,
      Lz4Encodes ((src.take srcLen.toNat).take anchor.toNat)
        ((src.take srcLen.toNat).drop anchor.toNat) t →
      Lz4Encodes [] (src.take srcLen.toNat) (dstCur.take outPos.toNat ++ t))
    (hm : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ array (t := i32) workPtr pk1 ⋆
      region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) mem)
    (hNext : ∀ dst5 : List UInt8, ∀ m5 : Mem 64, ∀ op5 : BitVec 64,
      dst5.length = dstLen → (ip + m).toNat ≤ srcLen.toNat →
      op5.toNat ≤ (ip + m).toNat + (ip + m).toNat / 255 →
      (∀ encTail : List UInt8,
        Lz4Encodes ((src.take srcLen.toNat).take (ip + m).toNat)
          ((src.take srcLen.toNat).drop (ip + m).toNat) encTail →
        Lz4Encodes [] (src.take srcLen.toNat) (dst5.take op5.toNat ++ encTail)) →
      (bytes srcPtr src ⋆ bytes dstPtr dst5 ⋆ array (t := i32) workPtr pk1 ⋆
        region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) m5 →
      JsNext (ip + m, ip + m, op5, ()) m5) :
    wp Γ Q X
      (lz4CompressEmitExpr srcPtr dstPtr anchor ip outPos m (ip - anchor) (ip - mref) JsNext)
      mem := by
  let off : BitVec 64 := ip - mref
  let litLen : BitVec 64 := ip - anchor
  let mlAdj : BitVec 64 := m - 4
  have hlitLen : litLen.toNat = ip.toNat - anchor.toNat := bv64_sub_toNat hancIp
  have hmlAdj : mlAdj.toNat = m.toNat - 4 :=
    bv64_sub_toNat (show (4 : BitVec 64).toNat ≤ m.toNat from hmGe4)
  have hoffNat : off.toNat = ip.toNat - mref.toNat := bv64_sub_toNat (Nat.le_of_lt hmrefLt)
  obtain ⟨htokBound, hbL1, hbL2, hbOutAll, hbDstAll, hb64All, hipm⟩ :=
    lz4_emit_plan_bounds hdstCap hdstLe hdstCurLen hancIp hmGe4 hipmLe houtBound
      (litLen := litLen) (mlAdj := mlAdj) rfl rfl
  let litFrame := array (t := i32) workPtr pk1 ⋆
    region (workPtr + 16384#64) (wbLen - 16384) ⋆ R
  let frame := bytes srcPtr src ⋆ litFrame
  dsimp only [lz4CompressEmitExpr]
  refine lz4_emit_tok_wp (frame := frame) hmGe4 htokBound (hdstCurLen ▸ hdstFit)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbL2) (by dsimp only [frame, litFrame]; fperm hm)
    fun pkTok m1 hpkTokLen hop1 hpkTokTake hmTok => ?_
  refine lz4_write_ext_or_skip_wp hWriteExt frame (dstCur := pkTok) (outStart := outPos.toNat + 1)
    (hpkTokLen.trans hdstCurLen) hop1 hpkTokTake hbL1 hdstFit hbL2 hmTok
    fun op2 dst2 m2 hdst2Len hop2 hdst2Take hm2' => ?_
  have hop2LitLe : op2.toNat + litLen.toNat + 2 ≤ dstLen :=
    hop2 ▸ Nat.le_trans (Nat.le_add_right _ _) hbDstAll
  have hsrcLitBound : anchor.toNat + litLen.toNat ≤ src.length := by
    rw [hlitLen, Nat.add_sub_of_le hancIp]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hipmLe) hsrcLe
  refine lz4_lit_copy_wp (frame := litFrame) hsrcLitBound hsrcFit hdst2Len
    (Nat.le_trans (Nat.le_add_right _ 2) hop2LitLe) hdstFit hm2'
    fun dstL mL hdstLLen hdstLPref hmL => ?_
  have hoff64 : op2.toNat + litLen.toNat + 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hop2.symm ▸ hb64All)
  refine lz4_off16_store_wp (frame := frame) hdstLLen hdstFit hop2LitLe hoff64 (hoffNat ▸ hmref65)
    hmL fun pkO1 mO1 hpkO1Len hop4 hpkO1Take hmO1 => ?_
  refine lz4_write_ext_or_skip_wp hWriteExt frame (dstCur := pkO1)
    (outStart := op2.toNat + litLen.toNat + 2) hpkO1Len hop4 hpkO1Take
    (hop2.symm ▸ hbDstAll) hdstFit (hop2.symm ▸ hb64All) hmO1
    fun op5 dst5 m5 hdst5Len hop5 hdst5Take hm5 => ?_
  have hseqAll := lz4_emit_seq_eq hsrcLe hipmLe hlitLen
    (hoffNat ▸ hmref65) hdst2Take hdstLPref (hmlAdj ▸ hdst5Take)
  refine lz4_add_jump3_wp (hNext dst5 m5 op5 hdst5Len (hipm.symm ▸ hipmLe)
    (by rw [hop5, hop2, hipm]; exact hbOutAll)
    (fun encTail hTail => lz4_compress_emit_encodes
      (by rw [List.length_take_of_le hsrcLe]; exact hipmLe)
      hancIp hmGe4 (hoffNat ▸ Nat.sub_pos_of_lt hmrefLt)
      (hoffNat ▸ hmref65) (hoffNat ▸ Nat.sub_le _ _)
      (fun k hk => by rw [hoffNat, Nat.sub_sub_self (Nat.le_of_lt hmrefLt)]; exact hMatchK k hk)
      hEncInv (hipm ▸ hTail) hseqAll)
    (by dsimp only [frame, litFrame] at hm5; fperm hm5))

private theorem lz4_compress_cand_base_eq {src : List UInt8} {srcLen ip mref matched : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length) (hipm4 : ip.toNat + 4 ≤ srcLen.toNat)
    (hMatch : matched ≠ 0#64 → mref.toNat < ip.toNat ∧ ip.toNat - mref.toNat < 65536 ∧
      BitVec.ofInt 32 (Int.ofBytes ((src.drop mref.toNat).take 4)) =
        BitVec.ofInt 32 (Int.ofBytes ((src.drop ip.toNat).take 4))) (hne0 : matched ≠ 0#64) :
    mref.toNat < ip.toNat ∧ ip.toNat - mref.toNat < 65536 ∧
    ∀ k < 4, (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]? := by
  rcases hMatch hne0 with ⟨hmrefLt, hmref65, hmrefBytes⟩
  have hip4 : ip.toNat + 4 ≤ src.length := Nat.le_trans hipm4 hsrcLe
  have heq := bv32_ofInt_ofBytes_take4_eq
    (Nat.le_trans (Nat.le_of_lt (Nat.add_lt_add_right hmrefLt 4)) hip4) hip4 hmrefBytes
  refine ⟨hmrefLt, hmref65, fun k hk => ?_⟩
  have hipK : ip.toNat + k < srcLen.toNat := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hipm4
  rw [List.getElem?_take_of_lt (Nat.lt_trans (Nat.add_lt_add_right hmrefLt k) hipK),
    List.getElem?_take_of_lt hipK]
  exact heq k hk

private def Lz4CompLoopInv (srcPtr srcLen dstPtr workPtr : BitVec 64) (src : List UInt8)
    (dstLen wbLen : Nat) (R : Mem 64 → Prop) (anchor ip outPos : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (dstCur : List UInt8) (wsCur : List (BitVec 32)),
    dstCur.length = dstLen ∧ wsCur.length = 4096 ∧ anchor.toNat ≤ ip.toNat ∧
    ip.toNat ≤ srcLen.toNat ∧ outPos.toNat ≤ anchor.toNat + anchor.toNat / 255 ∧
    (∀ encTail : List UInt8,
      Lz4Encodes ((src.take srcLen.toNat).take anchor.toNat)
        ((src.take srcLen.toNat).drop anchor.toNat) encTail →
      Lz4Encodes [] (src.take srcLen.toNat) (dstCur.take outPos.toNat ++ encTail)) ∧
    (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ array (t := i32) workPtr wsCur ⋆
      region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) ml

private theorem lz4_ext_dec {srcLen ip m cont : BitVec 64}
    (hipmLt : ip.toNat + m.toNat < srcLen.toNat - 5) (hcne : cont ≠ 0#64) :
    srcLen.toNat - 5 - (ip.toNat + (m + 1).toNat) + (if cont = 0#64 then 0 else 1) <
      srcLen.toNat - 5 - (ip.toNat + m.toNat) + (if cont = 0#64 then 0 else 1) := by
  have hm1 : (m + 1).toNat = m.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
      (Nat.lt_of_lt_of_le hipmLt (Nat.sub_le _ _))) srcLen.isLt)
  rw [hm1, ite_eq_right hcne]
  exact Nat.add_lt_add_right
    (Nat.sub_lt_sub_left hipmLt (Nat.add_assoc _ _ _ ▸ Nat.lt_succ_self _)) 1

private theorem lz4_ext {src : List UInt8} {srcLen ip m : BitVec 64} {w : BitVec 32}
    (hmrefLt : (BitVec.setWidth 64 w).toNat < ip.toNat)
    (hmrefM : (BitVec.setWidth 64 w).toNat + m.toNat < src.length)
    (hipM : ip.toNat + m.toNat < src.length)
    (hipmLt : ip.toNat + m.toNat < srcLen.toNat - 5) (hmGe4 : 4 ≤ m.toNat)
    (heq : BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes ((src.drop (BitVec.setWidth 64 w + m).toNat).take 1))) =
      BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes ((src.drop (ip + m).toNat).take 1))))
    (hMatchK : ∀ k < m.toNat,
      (src.take srcLen.toNat)[(BitVec.setWidth 64 w).toNat + k]? =
        (src.take srcLen.toNat)[ip.toNat + k]?) :
    4 ≤ (m + 1).toNat ∧ ip.toNat + (m + 1).toNat ≤ srcLen.toNat ∧
    ∀ k < (m + 1).toNat,
      (src.take srcLen.toNat)[(BitVec.setWidth 64 w).toNat + k]? =
        (src.take srcLen.toNat)[ip.toNat + k]? := by
  let mref := BitVec.setWidth 64 w
  have hipmLtSrc : ip.toNat + m.toNat < srcLen.toNat := Nat.lt_of_lt_of_le hipmLt (Nat.sub_le _ _)
  have hmrefLtSrc : mref.toNat + m.toNat < srcLen.toNat :=
    Nat.lt_trans (Nat.add_lt_add_right hmrefLt _) hipmLtSrc
  have hm1 : (m + 1).toNat = m.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hipmLtSrc)
      srcLen.isLt)
  refine ⟨hm1 ▸ Nat.le_trans hmGe4 (Nat.le_succ _),
    hm1 ▸ Nat.le_trans (Nat.succ_le_of_lt hipmLt) (Nat.sub_le _ _), fun k hk => ?_⟩
  rw [hm1] at hk
  by_cases hkm : k < m.toNat
  · exact hMatchK k hkm
  · have hkeq : k = m.toNat := ProofKit.nat_eq_of_le_not_lt (Nat.le_of_lt_succ hk) hkm
    subst hkeq
    have htn := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at htn
    have hb := congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq htn)
    rw [bv64_add_toNat (Nat.lt_trans hmrefLtSrc srcLen.isLt),
      bv64_add_toNat (Nat.lt_trans hipmLtSrc srcLen.isLt),
      FC.ofInt_ofBytes_take1 src _ hmrefM, FC.ofInt_ofBytes_take1 src _ hipM] at hb
    rw [List.getElem?_take_of_lt hmrefLtSrc, List.getElem?_take_of_lt hipmLtSrc,
      List.getElem?_eq_getElem hmrefM, List.getElem?_eq_getElem hipM]
    exact congrArg some hb

private theorem lz4_match_ext_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {srcPtr srcLen ip : BitVec 64} {w : BitVec 32} {src : List UInt8}
    {frame : Mem 64 → Prop} {mrefExpr : Mem 64}
    {K : Tup Val [i64, i64] → Expr Val EmitBlock [i64]}
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcFit : src.length ≤ 2 ^ 64)
    (hipLim : ip.toNat < srcLen.toNat - 5) (hmrefLt : (BitVec.setWidth 64 w).toNat < ip.toNat)
    (hmBase : ∀ k < 4, (src.take srcLen.toNat)[(BitVec.setWidth 64 w).toNat + k]? =
      (src.take srcLen.toNat)[ip.toNat + k]?)
    (hmSrc : (bytes srcPtr src ⋆ frame) mrefExpr)
    (hCont : ∀ m cont : BitVec 64, 4 ≤ m.toNat → ip.toNat + m.toNat ≤ srcLen.toNat →
      (∀ k < m.toNat, (src.take srcLen.toNat)[(BitVec.setWidth 64 w).toNat + k]? =
        (src.take srcLen.toNat)[ip.toNat + k]?) → wp Γ Q X (K (m, cont, ())) mrefExpr) :
    wp Γ Q X (lz4MatchExtLoopExpr srcPtr ip (BitVec.setWidth 64 w) (srcLen - 5) K) mrefExpr := by
  let srcSlice := src.take srcLen.toNat; let mref := BitVec.setWidth 64 w
  have hip4 : ip.toNat + 4 ≤ srcLen.toNat :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 5) _)
      (Nat.le_of_lt (Nat.lt_sub_iff_add_lt.mp hipLim))
  sym =>
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (m, _cont, ()) ml4 =>
          ml4 = mrefExpr ∧ 4 ≤ m.toNat ∧ ip.toNat + m.toNat ≤ srcLen.toNat ∧
          (∀ k < m.toNat, srcSlice[mref.toNat + k]? = srcSlice[ip.toNat + k]?))
        (fun (m, cont, ()) _ =>
          (srcLen.toNat - 5) - (ip.toNat + m.toNat) + (if cont = 0#64 then 0 else 1))
        (fun _ _ => by sym => fsteps; tactic => exact ⟨rfl, by decide, hip4, hmBase⟩)
        (fun _ (m, cont, ()) ml4 ⟨rfl, hmGe4, hipmLe, hMatchK⟩ ihM => ?_)
      sym =>
        fstep; fstep
        · ftactic =>
            have hcne : cont ≠ 0#64 := hc
          fstep; fstep; fstep; fstep
          · tactic =>
              obtain ⟨hipmLt, hmrefM, hipM, hloadW, hloadIp⟩ :=
                lz4_ext_facts hsrcLe hmrefLt hmGe4 hipmLe hc
              sym =>
                fsteps
                · tactic => exact lz4_ext_dec hipmLt hcne
                · tactic =>
                    obtain ⟨h1, h2, h3⟩ := lz4_ext hmrefLt hmrefM hipM hipmLt hmGe4 hc hMatchK
                    exact ⟨rfl, h1, h2, h3⟩
                · tactic => rw [ite_eq_right hcne]; simp
                · tactic => exact ⟨rfl, hmGe4, hipmLe, hMatchK⟩
          · fsteps
            · tactic => rw [ite_eq_right hcne]; simp
            · tactic => exact ⟨rfl, hmGe4, hipmLe, hMatchK⟩
        · tactic => exact hCont m cont hmGe4 hipmLe hMatchK

private theorem lz4_compress_need_false {srcLen dstCap : BitVec 64}
    (hsrcMax : srcLen.toNat ≤ 2113929216)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hc : dstCap.toNat < (srcLen.toNat + (srcLen / 255).toNat + BitVec.toNat (16 : BitVec 64)) %
      2 ^ 64) : False := by
  have hlt : srcLen.toNat + srcLen.toNat / 255 + 16 < 2 ^ 64 := lz4_max_lt64 hsrcMax
  rw [show (srcLen / 255).toNat = srcLen.toNat / 255 from BitVec.toNat_udiv,
    show BitVec.toNat (16 : BitVec 64) = 16 from rfl, Nat.mod_eq_of_lt hlt] at hc
  exact Nat.not_lt_of_ge hdstCap hc

private theorem lz4_comp_ip_lt_lim {srcLen anchor ip : BitVec 64}
    (hge13 : 13 ≤ srcLen.toNat) (hancIp : anchor.toNat ≤ ip.toNat)
    (hc : ip.toNat < (2 ^ 64 - (5 : BitVec 64).toNat + srcLen.toNat) % 2 ^ 64) :
    ip.toNat < srcLen.toNat - 5 ∧ ip.toNat + 4 ≤ srcLen.toNat ∧
    (srcLen.toNat - 5 - (ip + 1).toNat < srcLen.toNat - 5 - ip.toNat) ∧
    anchor.toNat ≤ (ip + 1).toNat ∧ (ip + 1).toNat ≤ srcLen.toNat := by
  rw [show (5 : BitVec 64).toNat = 5 from rfl,
    ProofKit.raw_sub64_eq (Nat.le_trans (by decide : 5 ≤ 13) hge13) srcLen.isLt] at hc
  obtain ⟨hip1, hip1Lim, hip1Dec, _⟩ :=
    ProofKit.bv64_step1_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) srcLen.isLt) hc
  have hipm4 : ip.toNat + 4 ≤ srcLen.toNat :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 5) _)
      (Nat.le_of_lt (Nat.lt_sub_iff_add_lt.mp hc))
  exact ⟨hc, hipm4, hip1Dec, hip1 ▸ Nat.le_trans hancIp (Nat.le_succ _),
    Nat.le_trans hip1Lim (Nat.sub_le _ _)⟩

private theorem lz4_comp_cand_diff {src : List UInt8} {srcLen ip : BitVec 64} {w : BitVec 32}
    (hsrcLe : srcLen.toNat ≤ src.length) (hipLim : ip.toNat < srcLen.toNat - 5)
    (hmrefLt : (BitVec.setWidth 64 w).toNat < ip.toNat)
    (hc : (2 ^ 64 - w.toNat % 2 ^ 64 + ip.toNat) % 2 ^ 64 < BitVec.toNat (65536 : BitVec 64)) :
    ip.toNat - (BitVec.setWidth 64 w).toNat < 65536 ∧
    (BitVec.setWidth 64 w).toNat + 4 ≤ src.length := by
  rw [LeanQbe.T.FC.bv32_setWidth64_toNat] at hmrefLt ⊢
  rw [ProofKit.raw_sub64_mod_eq (Nat.le_of_lt hmrefLt) ip.isLt] at hc
  have hip4 : ip.toNat + 4 ≤ src.length :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 5) _)
      (Nat.le_trans (Nat.le_of_lt (Nat.lt_sub_iff_add_lt.mp hipLim)) hsrcLe)
  exact ⟨hc, Nat.le_trans (Nat.le_of_lt (Nat.add_lt_add_right hmrefLt 4)) hip4⟩

theorem lz4CompressBlock_wp (Γ : Env)
    (hWriteExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec)
    (hEmitFinal : Env.Has Γ "lz4_emit_final" lz4EmitFinalSpec) :
    ∀ xs m Q X, lz4CompressBlockSpec xs m Q X →
      Func.wp Γ lz4_compress_block_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨src, dst, wb, R, hsrcMax, hsrcLe, hsrcFit, hdstCap, hdstLe, hdstFit,
      hworkLe, hworkFit, hm, hQ⟩
  sym =>
    fsteps_nogrp
    · tactic => exact False.elim (lz4_compress_need_false hsrcMax hdstCap hc)
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun () ml1 => ml1 = mem ∧ (srcLen.toNat < 13 ∨ workLen.toNat < 16384))
          (fun _ () ml1 ⟨rfl, _⟩ => by
            obtain ⟨htakeEq, hmaxF, _hlenF, h64F⟩ := lz4_compress_final_facts (anchor := 0#64)
              (remLen := srcLen) (outPos := 0#64) hsrcLe hdstCap hdstLe (Nat.zero_le _)
              (Nat.sub_zero _).symm (by decide)
            sym =>
              fsteps_nogrp; fcall hEmitFinal; fsteps
              tactic =>
                rename_i dst' m' hlen' htake'
                obtain ⟨hRetMax, hRetEnc⟩ := lz4_emit_final_ret htakeEq hmaxF h64F
                  (fun _ h => by simpa using h) htake'
                exact hQ _ dst' wb m' hlen' rfl hRetMax hRetEnc (by fperm hm))
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              · tactic => exact ⟨rfl, Or.inl hc⟩
              · tactic => exact ⟨rfl, Or.inr hc⟩
              · tactic =>
                  have hge13 := Nat.le_of_not_lt (by assumption : ¬ srcLen.toNat < 13)
                  have hwbGe := Nat.le_trans
                    (Nat.le_of_not_lt (by assumption : ¬ workLen.toNat < 16384)) hworkLe
                  obtain ⟨ws0, hws0Len, hmArr0⟩ := lz4_compress_work_carve hwbGe hworkFit
                    (by fperm hm :
                      (bytes workPtr wb ⋆ (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R)) mem)
                  refine lz4_hash_init_wp hws0Len hmArr0 fun ws1 m1 hws1Len hm1 => ?_
                  have hm1' : (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ array (t := i32) workPtr ws1 ⋆
                    region (workPtr + 16384#64) (wb.length - 16384) ⋆ R) m1 := by fperm hm1
                  clear hm1
                  have hsrc4 : 4 ≤ src.length :=
                    Nat.le_trans (by decide : 4 ≤ 13) (Nat.le_trans hge13 hsrcLe)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv (ts := [i64, i64, i64])
                        (fun (anchor, ip, outPos, ()) ml2 =>
                          Lz4CompLoopInv srcPtr srcLen dstPtr workPtr src dst.length
                            wb.length R anchor ip outPos ml2)
                        (fun (_, ip, _, ()) _ => (srcLen.toNat - 5) - ip.toNat)
                        (fun J2 hJ2 => by
                          sym => fsteps; tactic =>
                            rename_i pk0 _ hpk0 hm0'
                            exact ⟨dst, pk0, rfl, hpk0.trans hws1Len, by decide,
                              Nat.le_trans (by decide : 1 ≤ 13) hge13, by decide,
                              fun _ hEnc => by simpa using hEnc, by fperm hm0'⟩)
                        (fun J2 (anchor, ip, outPos, ()) ml2
                          ⟨dstCur, wsCur, hdstCurLen, hwsCurLen, hancIp, hipSrc,
                            houtBound, hEncInv, hm2⟩ ih2 => ?_)
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            obtain ⟨hipLim, hipm4, hip1Var, hancIp1, hip1Le⟩ :=
                              lz4_comp_ip_lt_lim hge13 hancIp hc
                            let vip := BitVec.ofInt 32
                              (Int.ofBytes ((src.drop ip.toNat).take 4))
                            have hhLt := bv32_hash_shr20_lt4096 vip
                            have hipSrc4 : ip.toNat + 4 ≤ src.length :=
                              Nat.le_trans hipm4 hsrcLe
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i mref_expr pk1 _ hpk1 hm_post
                                  let hIdxNat : Nat :=
                                    ((vip * 2654435761#32) >>> 20).toNat
                                  have hhIdxLt : hIdxNat < wsCur.length := by
                                    rw [hwsCurLen]
                                    rwa [LeanQbe.T.FC.bv32_setWidth64_toNat] at hhLt
                                  let mref := BitVec.setWidth 64 wsCur[hIdxNat]
                                  refine wp_join_group (ts := [i64])
                                    (fun (matched, ()) ml3 => lz4MatchCandPred src ip mref
                                      vip mref_expr matched ml3)
                                    (fun _ (matched, ()) ml3 ⟨hml3Eq, hMatch⟩ => ?_)
                                    (fun Js hJs => ?_)
                                  · sym =>
                                      ftactic =>
                                        have hmPost' : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆
                                            array (t := i32) workPtr pk1 ⋆
                                            region (workPtr + 16384#64) (wb.length - 16384) ⋆ R)
                                            mref_expr := by fperm hm_post
                                        refine wp_join_group (ts := [i64, i64, i64])
                                          (fun ys m' => J2 ys m') (fun _ _ _ h => h)
                                          (fun JsIf hJsIf => ?_)
                                      fsteps_nogrp
                                      · tactic =>
                                          obtain ⟨hmrefLt, hmref65, hmBase⟩ :=
                                            lz4_compress_cand_base_eq hsrcLe hipm4 hMatch hc
                                          subst hml3Eq
                                          refine lz4_match_ext_loop_wp
                                            hsrcLe hsrcFit hipLim hmrefLt hmBase hm_post
                                            fun m _ hmGe4 hipmLe hMatchK => ?_
                                          refine lz4_sub2_wp ?_
                                          exact lz4_compress_emit_wp hWriteExt
                                            hsrcLe hsrcFit hdstCap hdstLe hdstCurLen
                                            hdstFit hancIp hmGe4 hipmLe houtBound
                                            hmrefLt hmref65 hMatchK hEncInv hmPost'
                                            fun dst5 m5 op5 hdst5Len hipmLe' hop5B
                                              hEnc5 hm5 =>
                                              hJsIf _ _ (ih2 _ m5
                                                (by
                                                  dsimp only
                                                  rw [bv64_add_toNat
                                                    (Nat.lt_of_le_of_lt hipmLe srcLen.isLt)]
                                                  exact Nat.sub_lt_sub_left hipLim
                                                    (Nat.lt_add_of_pos_right
                                                      (Nat.lt_of_lt_of_le (by decide : 0 < 4)
                                                        hmGe4)))
                                                ⟨dst5, pk1, hdst5Len, hpk1.trans hwsCurLen,
                                                  Nat.le_refl _, hipmLe', hop5B, hEnc5, hm5⟩)
                                      · tactic => exact hip1Var
                                      · tactic =>
                                          subst hml3Eq
                                          exact ⟨dstCur, pk1, hdstCurLen, hpk1.trans hwsCurLen,
                                            hancIp1, hip1Le, houtBound, hEncInv, hmPost'⟩
                                  · sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hmrefLt : mref.toNat < ip.toNat := by
                                            dsimp only [mref, hIdxNat, vip]
                                            rw [BitVec.toNat_setWidth]; exact hc
                                          clear hc
                                        fstep; fstep; fstep; fstep
                                        · tactic =>
                                            obtain ⟨hdiffLt, hmrefM⟩ :=
                                              lz4_comp_cand_diff hsrcLe hipLim hmrefLt hc
                                            have hmrefM' : mref.toNat + 4 ≤ src.length := hmrefM
                                            sym =>
                                              fsteps
                                              · tactic =>
                                                  exact ⟨rfl, fun _ => ⟨hmrefLt, hdiffLt, hc⟩⟩
                                              · tactic =>
                                                  exact ⟨rfl, fun h0 => absurd rfl h0⟩
                                        · fsteps
                                          tactic => exact ⟨rfl, fun h0 => absurd rfl h0⟩
                                      · tactic => exact ⟨rfl, fun h0 => absurd rfl h0⟩
                        · tactic =>
                            have hancLe := Nat.le_trans hancIp hipSrc
                            obtain ⟨htakeEq, hmaxF, _hlenF, h64F⟩ := lz4_compress_final_facts
                              (remLen := srcLen - anchor) hsrcLe hdstCap hdstLe hancLe
                              (bv64_sub_toNat hancLe) houtBound
                            sym =>
                              fsteps_nogrp; fcall hEmitFinal; fsteps; tactic =>
                                rename_i dst' m' hlen' htake'
                                obtain ⟨hRetMax, hRetEnc⟩ :=
                                  lz4_emit_final_ret htakeEq hmaxF h64F hEncInv htake'
                                obtain ⟨wb', hwbLen, hmRe⟩ := lz4_compress_work_rejoin
                                  hwbGe hworkFit hwsCurLen (by fperm hm)
                                exact hQ _ dst' wb' m' (hlen'.trans hdstCurLen) hwbLen
                                  hRetMax hRetEnc (by fperm hmRe))

end LeanQbe.T.Examples.Codecs

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.Program
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Codecs.ProofKit
import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64

/-!
# LZ4 Block Weakest-Precondition Proofs (`Codecs.ProofsLz4`)

Full FrameCalc WP proofs (`<= std3`, `framecalc.check = true`) for:
* `lz4_write_ext` (`lz4WriteExt_wp`)
* `lz4_emit_final` (`lz4EmitFinal_wp`)
* `lz4_copy_match` (`lz4CopyMatch_wp`)
* `lz4_decompress_block` (`lz4DecompressBlock_wp`)
* `lz4_compress_block` (`lz4CompressBlock_wp`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64
open scoped LeanQbe.T.FC

@[expose] public section

/-- WP spec for `lz4_write_ext(dst, pos, n)`. -/
def lz4WriteExtSpec : Spec [i64, i64, i64] [i64]
  | (dstPtr, pos, n, ()), m, Q, _ =>
    ∃ (dst : List UInt8) (R : Mem 64 → Prop),
      pos.toNat + (lz4WriteExtLen n.toNat).length ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧
      pos.toNat + (lz4WriteExtLen n.toNat).length < 2 ^ 64 ∧ (bytes dstPtr dst ⋆ R) m ∧
      ∀ (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
        dst'.take (pos.toNat + (lz4WriteExtLen n.toNat).length) =
          dst.take pos.toNat ++ lz4WriteExtLen n.toNat →
        (bytes dstPtr dst' ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 (lz4WriteExtLen n.toNat).length, ()) m'

/-- WP spec for `lz4_emit_final(src, anchor, rem_len, dst, out_pos)`. -/
def lz4EmitFinalSpec : Spec [i64, i64, i64, i64, i64] [i64]
  | (srcPtr, anchor, remLen, dstPtr, outPos, ()), m, Q, _ =>
    ∃ (src dst : List UInt8) (R : Mem 64 → Prop),
      anchor.toNat + remLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧
      let lits := (src.drop anchor.toNat).take remLen.toNat
      outPos.toNat + (lz4EncodeSeq lits none).length ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧
      outPos.toNat + (lz4EncodeSeq lits none).length < 2 ^ 64 ∧
      (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R) m ∧
      ∀ (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
        dst'.take (outPos.toNat + (lz4EncodeSeq lits none).length) =
          dst.take outPos.toNat ++ lz4EncodeSeq lits none →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' →
        Q (outPos + BitVec.ofNat 64 (lz4EncodeSeq lits none).length, ()) m'

/-- WP spec for `lz4_copy_match(dst, dp, off, ml)`. -/
def lz4CopyMatchSpec : Spec [i64, i64, i64, i64] []
  | (dstPtr, dp, off, ml, ()), m, Q, _ =>
    ∃ (dst : List UInt8) (R : Mem 64 → Prop),
      1 ≤ off.toNat ∧ off.toNat ≤ dp.toNat ∧
      dp.toNat + ml.toNat ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧ (bytes dstPtr dst ⋆ R) m ∧
      ∀ (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
        dst'.take (dp.toNat + ml.toNat) = lz4CopyMatch (dst.take dp.toNat) off.toNat ml.toNat →
        (bytes dstPtr dst' ⋆ R) m' → Q () m'

/-- WP spec for `lz4_decompress_block(src, src_len, dst, dst_cap)`. -/
def lz4DecompressBlockSpec : Spec [i64, i64, i64, i64] [i64]
  | (srcPtr, srcLen, dstPtr, dstCap, ()), m, Q, _ =>
    ∃ (src dst : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧
      dstCap.toNat ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧
      (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R) m ∧
      ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
        (match lz4Decode (src.take srcLen.toNat) with
        | some out =>
          if out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 then
            rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
          else rc = 0xFFFFFFFFFFFFFFFF#64
        | none => rc = 0xFFFFFFFFFFFFFFFF#64) →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m'

/-- WP spec for `lz4_compress_block(src, src_len, dst, dst_cap, work, work_len)`. -/
def lz4CompressBlockSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]
  | (srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, ()), m, Q, _ =>
    ∃ (src dst wb : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ 0x7E000000 ∧ srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧
      lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat ∧
      dstCap.toNat ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧
      workLen.toNat ≤ wb.length ∧ wb.length ≤ 2 ^ 64 ∧
      (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ bytes workPtr wb ⋆ R) m ∧
      ∀ (outLen : BitVec 64) (dst' wb' : List UInt8) (m' : Mem 64),
        dst'.length = dst.length → wb'.length = wb.length →
        outLen.toNat ≤ lz4MaxCompressedSize srcLen.toNat →
        Lz4Encodes [] (src.take srcLen.toNat) (dst'.take outLen.toNat) →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ bytes workPtr wb' ⋆ R) m' → Q (outLen, ()) m'

end

public section

private theorem add_le_of_sub_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c - a) : a + b ≤ c :=
  Nat.add_sub_of_le ha ▸ Nat.add_le_add_left hb a

private theorem le_sub_of_add_le' {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.add_sub_cancel_left a b ▸ Nat.sub_le_sub_right h a

private theorem n_lt_add_of_sub_lt {a b c : Nat} (h : a - b < c) : a < b + c := by
  by_cases hba : b ≤ a
  · rw [← Nat.add_sub_of_le hba]; exact Nat.add_lt_add_left h b
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le hba) (Nat.le_add_right b c)

private theorem raw_sub64_eq2 {a b c : Nat} (hb : b ≤ a) (hc : c ≤ a - b) (ha : a < 2 ^ 64) :
    (2 ^ 64 - c + (2 ^ 64 - b + a)) % 2 ^ 64 = a - b - c := by
  rw [← Nat.add_mod_mod, ProofKit.raw_sub64_eq hb ha,
    ProofKit.raw_sub64_eq hc (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

private theorem lz4WriteExt_step_255 {dst dstCur : List UInt8} {pos n p rem : BitVec 64}
    (hlen : dstCur.length = dst.length)
    (hle : pos.toNat + (lz4WriteExtLen n.toNat).length ≤ dst.length)
    (h64 : pos.toNat + (lz4WriteExtLen n.toNat).length < 2 ^ 64) (hpos : pos.toNat ≤ p.toNat)
    (hsum : p.toNat + (lz4WriteExtLen rem.toNat).length =
      pos.toNat + (lz4WriteExtLen n.toNat).length)
    (hpref : dstCur.take p.toNat ++ lz4WriteExtLen rem.toNat =
      dst.take pos.toNat ++ lz4WriteExtLen n.toNat) (hge : (255 : BitVec 64).toNat ≤ rem.toNat) :
    (rem - 255).toNat < rem.toNat ∧ pos.toNat ≤ (p + 1).toNat ∧
    (p + 1).toNat + (lz4WriteExtLen (rem - 255).toNat).length =
      pos.toNat + (lz4WriteExtLen n.toNat).length ∧
    (dstCur.take p.toNat ++ Int.toBytes 1 (255#8).toInt ++ dstCur.drop (p.toNat + 1)).take
        (p + 1).toNat ++ lz4WriteExtLen (rem - 255).toNat =
      dst.take pos.toNat ++ lz4WriteExtLen n.toNat := by
  have hgeNat : 255 ≤ rem.toNat := hge
  have hunf : lz4WriteExtLen rem.toNat = 255 :: lz4WriteExtLen (rem.toNat - 255) := by
    conv => lhs; unfold lz4WriteExtLen; simp [Nat.not_lt_of_ge hgeNat]
  have hlenUnf : (lz4WriteExtLen rem.toNat).length =
      (lz4WriteExtLen (rem.toNat - 255)).length + 1 := by rw [hunf, List.length_cons]
  have hp1Lt : p.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (hlenUnf ▸ Nat.succ_le_succ (Nat.zero_le _)) p.toNat) (hsum ▸ h64)
  have h1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat hp1Lt
  have hrem : (rem - 255).toNat = rem.toNat - 255 := bv64_sub_toNat hge
  refine ⟨by rw [hrem]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hgeNat) (by decide),
    h1 ▸ Nat.le_trans hpos (Nat.le_succ _), ?_, ?_⟩
  · rw [h1, hrem, Nat.add_right_comm, Nat.add_assoc, ← hlenUnf, hsum]
  · rw [h1, hrem, ProofKit.toBytes1_bv8, show UInt8.ofBitVec 255#8 = 255 from rfl,
      ProofKit.take_add1_splice dstCur p.toNat 255
        (hlen.symm ▸ Nat.le_trans (Nat.le_add_right _ _) (hsum ▸ hle)),
      List.append_assoc, List.singleton_append, ← hunf, hpref]

private theorem lz4WriteExt_step_end {dst dstCur : List UInt8} {pos n p rem : BitVec 64}
    (hlen : dstCur.length = dst.length)
    (hle : pos.toNat + (lz4WriteExtLen n.toNat).length ≤ dst.length)
    (h64 : pos.toNat + (lz4WriteExtLen n.toNat).length < 2 ^ 64)
    (hsum : p.toNat + (lz4WriteExtLen rem.toNat).length =
      pos.toNat + (lz4WriteExtLen n.toNat).length)
    (hpref : dstCur.take p.toNat ++ lz4WriteExtLen rem.toNat =
      dst.take pos.toNat ++ lz4WriteExtLen n.toNat) (hnge : ¬ (255 : BitVec 64).toNat ≤ rem.toNat) :
    p + 1 = pos + BitVec.ofNat 64 (lz4WriteExtLen n.toNat).length ∧
    (dstCur.take p.toNat ++ Int.toBytes 1 (BitVec.setWidth 8 rem).toInt ++
        dstCur.drop (p.toNat + 1)).take (pos.toNat + (lz4WriteExtLen n.toNat).length) =
      dst.take pos.toNat ++ lz4WriteExtLen n.toNat := by
  have hlt : rem.toNat < 255 := Nat.lt_of_not_le hnge
  have hunf : lz4WriteExtLen rem.toNat = [UInt8.ofNat rem.toNat] := by
    conv => lhs; unfold lz4WriteExtLen; simp [hlt]
  have hlenEnd : p.toNat + 1 = pos.toNat + (lz4WriteExtLen n.toNat).length := by
    rwa [hunf, List.length_singleton] at hsum
  have h1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat (hlenEnd ▸ h64)
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [h1, hlenEnd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt h64]
  · rw [← hlenEnd, ProofKit.u8_setWidth_toBytes,
      Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)),
      ProofKit.take_add1_splice dstCur p.toNat _
        (hlen.symm ▸ Nat.le_trans (Nat.le_add_right p.toNat 1) (hlenEnd ▸ hle)), ← hunf, hpref]

theorem lz4WriteExt_wp (Γ : Env) :
    ∀ xs m Q X, lz4WriteExtSpec xs m Q X → Func.wp Γ lz4_write_ext_body xs m Q X := by
  rintro ⟨dstPtr, pos, n, ⟨⟩⟩ mem Q X ⟨dst, R, hle, hfit, h64, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (p, rem, ()) ml => ∃ dstCur : List UInt8, dstCur.length = dst.length ∧
          pos.toNat ≤ p.toNat ∧ p.toNat + (lz4WriteExtLen rem.toNat).length =
            pos.toNat + (lz4WriteExtLen n.toNat).length ∧
          dstCur.take p.toNat ++ lz4WriteExtLen rem.toNat =
            dst.take pos.toNat ++ lz4WriteExtLen n.toNat ∧ (bytes dstPtr dstCur ⋆ R) ml)
        (fun (_, rem, ()) _ => rem.toNat)
        (fun _ _ => by sym => fsteps; tactic => exact ⟨dst, rfl, Nat.le_refl _, rfl, rfl, hm⟩)
        (fun _ (p, rem, ()) ml ⟨dstCur, hlen, hpos, hsum, hpref, hmc⟩ _ => ?_)
      have hdstLt : p.toNat < dstCur.length :=
        hlen.symm ▸ Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (lz4WriteExtLen_len rem.toNat ▸ Nat.succ_pos _)) (hsum ▸ hle)
      sym =>
        fsteps
        · tactic => exact (lz4WriteExt_step_255 hlen hle h64 hpos hsum hpref hc).1
        · tactic =>
            rename_i m_nxt pk pk_h hpk hm_nxt
            obtain ⟨_, hp1, hsum1, hpref1⟩ := lz4WriteExt_step_255 hlen hle h64 hpos hsum hpref hc
            exact ⟨pk, hpk.trans hlen, hp1, hsum1, pk_h ▸ hpref1, hm_nxt⟩
        · tactic =>
            rename_i m_nxt pk pk_h hpk hm_nxt
            obtain ⟨hposEq, htakeEnd⟩ := lz4WriteExt_step_end hlen hle h64 hsum hpref hc
            rw [hposEq]; exact hQ pk m_nxt (hpk.trans hlen) (pk_h ▸ htakeEnd) hm_nxt

private def lz4FinalHdr (lits : List UInt8) : List UInt8 :=
  [UInt8.ofNat (min lits.length 15 <<< 4)] ++
    (if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else [])

private theorem lz4EncodeSeq_none_hdr (lits : List UInt8) :
    lz4EncodeSeq lits none = lz4FinalHdr lits ++ lits := by
  simp [lz4EncodeSeq, lz4FinalHdr]

private theorem lz4_tok_shl4_mod256 (n : Nat) :
    (BitVec.ofNat 64 (min n 15) <<< 4).toNat % 256 = min n 15 <<< 4 := by
  have h16 : min n 15 < 16 := Nat.lt_of_le_of_lt (Nat.min_le_right n 15) (by decide)
  have h256 : min n 15 * 16 < 256 := Nat.mul_lt_mul_of_pos_right h16 (by decide)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h16 (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans h256 (by decide)), Nat.mod_eq_of_lt h256]

private theorem lz4EmitFinal_hdr_ge15 {dst lits : List UInt8} {remLen outPos : BitVec 64}
    (hlitsLen : lits.length = remLen.toNat)
    (houtLe : outPos.toNat + (lz4EncodeSeq lits none).length ≤ dst.length)
    (hout64 : outPos.toNat + (lz4EncodeSeq lits none).length < 2 ^ 64)
    (hge : (15 : BitVec 64).toNat ≤ remLen.toNat) :
    (outPos + 1).toNat + (lz4WriteExtLen (remLen - 15).toNat).length ≤ dst.length ∧
    (outPos + 1).toNat + (lz4WriteExtLen (remLen - 15).toNat).length < 2 ^ 64 ∧
    ∀ dst2 : List UInt8,
      dst2.take ((outPos + 1).toNat + (lz4WriteExtLen (remLen - 15).toNat).length) =
        (dst.take outPos.toNat ++
          Int.toBytes 1 (BitVec.setWidth 8 (BitVec.ofNat 64 (min remLen.toNat 15) <<< 4)).toInt ++
          dst.drop (outPos.toNat + 1)).take (outPos + 1).toNat ++
          lz4WriteExtLen (remLen - 15).toNat →
      outPos + 1 + BitVec.ofNat 64 (lz4WriteExtLen (remLen - 15).toNat).length =
        outPos + BitVec.ofNat 64 (lz4FinalHdr lits).length ∧
      dst2.take (outPos + 1 + BitVec.ofNat 64 (lz4WriteExtLen (remLen - 15).toNat).length).toNat =
        dst.take outPos.toNat ++ lz4FinalHdr lits := by
  have h15 : 15 ≤ remLen.toNat := hge
  have hHdrSeq : (lz4FinalHdr lits).length + remLen.toNat = (lz4EncodeSeq lits none).length := by
    rw [lz4EncodeSeq_none_hdr lits, List.length_append, hlitsLen]
  have hhdrEq : lz4FinalHdr lits = [UInt8.ofNat (min lits.length 15 <<< 4)] ++
      lz4WriteExtLen (remLen.toNat - 15) := by simp [lz4FinalHdr, hlitsLen, h15]
  have hhdr1 : (lz4FinalHdr lits).length = 1 + (lz4WriteExtLen (remLen.toNat - 15)).length := by
    rw [hhdrEq, List.length_append, List.length_singleton]
  have hHdrLe : outPos.toNat + (lz4FinalHdr lits).length ≤
      outPos.toNat + (lz4EncodeSeq lits none).length :=
    Nat.add_le_add_left (hHdrSeq ▸ Nat.le_add_right _ _) _
  have hHdrDst : outPos.toNat + (lz4FinalHdr lits).length ≤ dst.length :=
    Nat.le_trans hHdrLe houtLe
  have hHdr64 : outPos.toNat + (lz4FinalHdr lits).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hHdrLe hout64
  have hExtEq : outPos.toNat + 1 + (lz4WriteExtLen (remLen.toNat - 15)).length =
      outPos.toNat + (lz4FinalHdr lits).length := by rw [hhdr1, Nat.add_assoc]
  have ho1 : (outPos + 1).toNat = outPos.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hExtEq ▸ hHdr64))
  have hr15 : (remLen - 15).toNat = remLen.toNat - 15 := bv64_sub_toNat hge
  refine ⟨by rw [ho1, hr15, hExtEq]; exact hHdrDst, by rw [ho1, hr15, hExtEq]; exact hHdr64,
    fun dst2 htake2 => ?_⟩
  have hpEq : outPos + 1 + BitVec.ofNat 64 (lz4WriteExtLen (remLen - 15).toNat).length =
      outPos + BitVec.ofNat 64 (lz4FinalHdr lits).length := by
    rw [BitVec.add_assoc, hr15, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, ← hhdr1]
  have hnat : (outPos + 1 + BitVec.ofNat 64 (lz4WriteExtLen (remLen - 15).toNat).length).toNat =
      (outPos + 1).toNat + (lz4WriteExtLen (remLen - 15).toNat).length := by
    rw [hpEq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt hHdr64,
      ho1, hr15, hExtEq]
  refine ⟨hpEq, ?_⟩
  rw [hnat, htake2, ho1, ProofKit.u8_setWidth_toBytes, lz4_tok_shl4_mod256, hlitsLen.symm,
    ProofKit.take_add1_splice dst outPos.toNat _ (Nat.le_trans (Nat.le_add_right _ _) houtLe),
    List.append_assoc, hr15, ← hhdrEq]

private theorem lz4EmitFinal_hdr_lt15 {dst lits : List UInt8} {remLen outPos : BitVec 64}
    (hlitsLen : lits.length = remLen.toNat)
    (houtLe : outPos.toNat + (lz4EncodeSeq lits none).length ≤ dst.length)
    (hout64 : outPos.toNat + (lz4EncodeSeq lits none).length < 2 ^ 64)
    (hnge : ¬ (15 : BitVec 64).toNat ≤ remLen.toNat) :
    outPos + 1 = outPos + BitVec.ofNat 64 (lz4FinalHdr lits).length ∧
    (dst.take outPos.toNat ++
      Int.toBytes 1 (BitVec.setWidth 8 (BitVec.ofNat 64 (min remLen.toNat 15) <<< 4)).toInt ++
      dst.drop (outPos.toNat + 1)).take (outPos + 1).toNat =
      dst.take outPos.toNat ++ lz4FinalHdr lits := by
  have hHdrSeq : (lz4FinalHdr lits).length + remLen.toNat = (lz4EncodeSeq lits none).length := by
    rw [lz4EncodeSeq_none_hdr lits, List.length_append, hlitsLen]
  have hhdrEq : lz4FinalHdr lits = [UInt8.ofNat (min lits.length 15 <<< 4)] := by
    simp [lz4FinalHdr, hlitsLen, show ¬ 15 ≤ remLen.toNat from hnge]
  have hhdr1 : (lz4FinalHdr lits).length = 1 := by rw [hhdrEq, List.length_singleton]
  have ho1Lt : outPos.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (hhdr1 ▸ hHdrSeq ▸ Nat.le_add_right _ _) _) hout64
  refine ⟨by rw [hhdr1]; rfl, ?_⟩
  rw [show (outPos + 1).toNat = outPos.toNat + 1 from bv64_add1_toNat ho1Lt,
    ProofKit.u8_setWidth_toBytes, lz4_tok_shl4_mod256, hlitsLen.symm,
    ProofKit.take_add1_splice dst outPos.toNat _ (Nat.le_trans (Nat.le_add_right _ _) houtLe),
    ← hhdrEq]

private theorem lz4EmitFinal_copy_step {src dst dstCur : List UInt8}
    {anchor remLen outPos pCur i : BitVec 64}
    (hanc : anchor.toNat + remLen.toNat ≤ src.length) (hsrcFit : src.length ≤ 2 ^ 64)
    (houtLe : outPos.toNat +
      (lz4EncodeSeq ((src.drop anchor.toNat).take remLen.toNat) none).length ≤ dst.length)
    (hout64 : outPos.toNat +
      (lz4EncodeSeq ((src.drop anchor.toNat).take remLen.toNat) none).length < 2 ^ 64)
    (hlen : dstCur.length = dst.length)
    (hpNat : pCur.toNat =
      outPos.toNat + (lz4FinalHdr ((src.drop anchor.toNat).take remLen.toNat)).length)
    (hilt : i.toNat < remLen.toNat)
    (hpref : dstCur.take (pCur.toNat + i.toNat) =
      dst.take outPos.toNat ++ lz4FinalHdr ((src.drop anchor.toNat).take remLen.toNat) ++
        ((src.drop anchor.toNat).take remLen.toNat).take i.toNat) :
    (dstCur.take (pCur + i).toNat ++
        Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes ((src.drop (anchor + i).toNat).take 1))).toInt ++
        dstCur.drop ((pCur + i).toNat + 1)).take (pCur.toNat + (i + 1).toNat) =
      dst.take outPos.toNat ++ lz4FinalHdr ((src.drop anchor.toNat).take remLen.toNat) ++
        ((src.drop anchor.toNat).take remLen.toNat).take (i + 1).toNat := by
  have hlitsLen : ((src.drop anchor.toNat).take remLen.toNat).length = remLen.toNat :=
    List.length_take_of_le (List.length_drop ▸ le_sub_of_add_le' hanc)
  have hHdrSeq : (lz4FinalHdr ((src.drop anchor.toNat).take remLen.toNat)).length + remLen.toNat =
      (lz4EncodeSeq ((src.drop anchor.toNat).take remLen.toNat) none).length := by
    rw [lz4EncodeSeq_none_hdr, List.length_append, hlitsLen]
  have hpSum : pCur.toNat + remLen.toNat =
      outPos.toNat + (lz4EncodeSeq ((src.drop anchor.toNat).take remLen.toNat) none).length := by
    rw [hpNat, Nat.add_assoc, hHdrSeq]
  have hpiLt : pCur.toNat + i.toNat < pCur.toNat + remLen.toNat := Nat.add_lt_add_left hilt _
  have hpCurI : (pCur + i).toNat = pCur.toNat + i.toNat :=
    bv64_add_toNat (Nat.lt_trans hpiLt (hpSum ▸ hout64))
  have hancILt : anchor.toNat + i.toNat < src.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hanc
  have hancI : (anchor + i).toNat = anchor.toNat + i.toNat :=
    bv64_add_toNat (Nat.lt_of_lt_of_le hancILt hsrcFit)
  have h1 : (i + 1).toNat = i.toNat + 1 := (ProofKit.bv64_step1_bv hilt).1
  rw [h1, List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hilt)]
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hilt)] at hpref
  exact ProofKit.lit_copy_step_pref
    (hlen.symm ▸ Nat.lt_of_lt_of_le hpiLt (hpSum ▸ houtLe)) hancILt hancI hpCurI hpref

private theorem lz4EmitFinal_copy_done {dst dstCur lits : List UInt8}
    {remLen outPos pCur i : BitVec 64}
    (hlitsLen : lits.length = remLen.toNat)
    (hiLe : i.toNat ≤ remLen.toNat) (hnlt : ¬ i.toNat < remLen.toNat)
    (hpNat : pCur.toNat = outPos.toNat + (lz4FinalHdr lits).length)
    (hpref : dstCur.take (pCur.toNat + i.toNat) =
      dst.take outPos.toNat ++ lz4FinalHdr lits ++ lits.take i.toNat) :
    pCur + remLen = outPos + BitVec.ofNat 64 (lz4EncodeSeq lits none).length ∧
    dstCur.take (outPos.toNat + (lz4EncodeSeq lits none).length) =
      dst.take outPos.toNat ++ lz4EncodeSeq lits none := by
  have hieq := ProofKit.nat_eq_of_le_not_lt hiLe hnlt
  have hHdrLen : (lz4FinalHdr lits).length + remLen.toNat = (lz4EncodeSeq lits none).length := by
    rw [lz4EncodeSeq_none_hdr lits, List.length_append, hlitsLen]
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, hpNat,
      Nat.add_assoc, hHdrLen]
  · rw [← hHdrLen, ← Nat.add_assoc, ← hpNat, ← hieq, hpref, hieq, ← hlitsLen, List.take_length,
      lz4EncodeSeq_none_hdr lits, List.append_assoc]

theorem lz4EmitFinal_wp (Γ : Env)
    (hExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec) :
    ∀ xs m Q X, lz4EmitFinalSpec xs m Q X → Func.wp Γ lz4_emit_final_body xs m Q X := by
  rintro ⟨srcPtr, anchor, remLen, dstPtr, outPos, ⟨⟩⟩ mem Q X
    ⟨src, dst, R, hanc, hsrcFit, houtLe, hdstFit, hout64, hm, hQ⟩
  let lits := (src.drop anchor.toNat).take remLen.toNat
  have hlitsLen : lits.length = remLen.toNat :=
    List.length_take_of_le (List.length_drop ▸ le_sub_of_add_le' hanc)
  have hHdrLen : (lz4FinalHdr lits).length + remLen.toNat = (lz4EncodeSeq lits none).length := by
    rw [lz4EncodeSeq_none_hdr lits, List.length_append, hlitsLen]
  have houtLt : outPos.toNat < dst.length := by
    have h1 : 0 < (lz4FinalHdr lits).length := by simp [lz4FinalHdr]
    exact Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (hHdrLen ▸ Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))) houtLe
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group
        (fun (tokLit, ()) ml => ml = mem ∧ tokLit = BitVec.ofNat 64 (min remLen.toNat 15))
        (fun _ (tokLit, ()) ml ⟨hml, htokLit⟩ => by
          subst hml htokLit
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group
                (fun (pCur, ()) ml2 => ∃ dstHdr : List UInt8, dstHdr.length = dst.length ∧
                  pCur = outPos + BitVec.ofNat 64 (lz4FinalHdr lits).length ∧
                  dstHdr.take pCur.toNat = dst.take outPos.toNat ++ lz4FinalHdr lits ∧
                  (bytes srcPtr src ⋆ bytes dstPtr dstHdr ⋆ R) ml2)
                (fun _ (pCur, ()) ml2 ⟨dstHdr, hdhLen, hpCur, hdhTake, hm2⟩ => by
                  have hHdr64 : outPos.toNat + (lz4FinalHdr lits).length < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt
                      (Nat.add_le_add_left (hHdrLen ▸ Nat.le_add_right _ _) _) hout64
                  have hpNat : pCur.toNat = outPos.toNat + (lz4FinalHdr lits).length := by
                    rw [hpCur, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod,
                      Nat.mod_eq_of_lt hHdr64]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv (ts := [i64])
                        (fun (i, ()) ml3 => ∃ dstCur : List UInt8,
                          dstCur.length = dst.length ∧ i.toNat ≤ remLen.toNat ∧
                          dstCur.take (pCur.toNat + i.toNat) =
                            dst.take outPos.toNat ++ lz4FinalHdr lits ++ lits.take i.toNat ∧
                          (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml3)
                        (fun (i, ()) _ => remLen.toNat - i.toNat)
                        (fun _ _ => by
                          sym => fsteps; tactic =>
                            exact ⟨dstHdr, hdhLen, Nat.zero_le _, by simpa using hdhTake, hm2⟩)
                        (fun _ (i, ()) ml3 ⟨dstCur, hlen, hiLe, hpref, hmc⟩ _ => by
                          sym =>
                            fsteps
                            · tactic => exact (ProofKit.bv64_step1_bv hc).2.2.1
                            · tactic =>
                                rename_i m_nxt pk pk_h hpk hm_nxt
                                exact ⟨pk, hpk.trans hlen, (ProofKit.bv64_step1_bv hc).2.1,
                                  pk_h ▸ lz4EmitFinal_copy_step hanc hsrcFit houtLe hout64 hlen
                                    hpNat hc hpref, by fperm hm_nxt⟩
                            · tactic =>
                                obtain ⟨hposEnd, htakeEnd⟩ :=
                                  lz4EmitFinal_copy_done hlitsLen hiLe hc hpNat hpref
                                rw [hposEnd]; exact hQ dstCur ml3 hlen htakeEnd hmc))
                (fun B2 hB2 => ?_)
              sym =>
                fsteps
                · tactic =>
                    obtain ⟨hExtLe, hExt64, hHdrF⟩ :=
                      lz4EmitFinal_hdr_ge15 hlitsLen houtLe hout64 hc
                    rename_i m_nxt pk pk_h hpk hm_nxt
                    have hExtLe' : (outPos + 1).toNat +
                        (lz4WriteExtLen (remLen - 15).toNat).length ≤ pk.length := hpk.symm ▸ hExtLe
                    sym =>
                      fcall hExt; fsteps; tactic =>
                        rename_i dst2 m2 hlen2 htake2
                        obtain ⟨hpEq, htakeEq⟩ := hHdrF dst2 (pk_h ▸ htake2)
                        exact ⟨dst2, hlen2.trans hpk, hpEq, hpEq ▸ htakeEq, by fperm hm⟩
                · tactic =>
                    obtain ⟨hpEq, htakeEq⟩ := lz4EmitFinal_hdr_lt15 hlitsLen houtLe hout64 hc
                    rename_i m_nxt pk pk_h hpk hm_nxt
                    exact ⟨pk, hpk, hpEq, pk_h.symm ▸ htakeEq, by fperm hm_nxt⟩)
        (fun B hB => ?_)
      sym =>
        fsteps
        · tactic => have hge : 15 ≤ remLen.toNat := hc; exact ⟨rfl, by simp [Nat.min_eq_right hge]⟩
        · tactic =>
            have hle15 : remLen.toNat ≤ 15 := Nat.le_of_not_le hc
            exact ⟨rfl, by simp [Nat.min_eq_left hle15]⟩

private theorem lz4CopyMatch_step_one (out : List UInt8) (off k : Nat) :
    lz4CopyMatch out off (k + 1) =
      let mid := lz4CopyMatch out off k
      mid ++ [mid.getD (mid.length - off) 0] := by
  induction k generalizing out with
  | zero => rfl
  | succ k ih =>
    conv => lhs; simp only [lz4CopyMatch]
    exact ih (out ++ [out.getD (out.length - off) 0])

private theorem lz4CopyMatch_body_step {dst dstCur : List UInt8} {dp off ml k : BitVec 64}
    (hoff1 : 1 ≤ off.toNat) (hoff2 : off.toNat ≤ dp.toNat)
    (hle : dp.toNat + ml.toNat ≤ dst.length) (hfit : dst.length ≤ 2 ^ 64)
    (hlen : dstCur.length = dst.length) (hkLt : k.toNat < ml.toNat)
    (hpref :
      dstCur.take (dp.toNat + k.toNat) = lz4CopyMatch (dst.take dp.toNat) off.toNat k.toNat) :
    (dstCur.take (dp + k).toNat ++
        Int.toBytes 1
          (BitVec.ofInt 8 (Int.ofBytes ((dstCur.drop (dp + k - off).toNat).take 1))).toInt ++
        dstCur.drop ((dp + k).toNat + 1)).take (dp.toNat + (k + 1).toNat) =
      lz4CopyMatch (dst.take dp.toNat) off.toNat (k + 1).toNat := by
  have h1 : (k + 1).toNat = k.toNat + 1 := (ProofKit.bv64_step1_bv hkLt).1
  have hdpkLt : dp.toNat + k.toNat < dst.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hle
  have hdpk : (dp + k).toNat = dp.toNat + k.toNat :=
    bv64_add_toNat (Nat.lt_of_lt_of_le hdpkLt hfit)
  have hoffLe : off.toNat ≤ dp.toNat + k.toNat := Nat.le_trans hoff2 (Nat.le_add_right _ _)
  have haddr : (dp + k - off).toNat = dp.toNat + k.toNat - off.toNat := by
    rw [bv64_sub_toNat (hdpk.symm ▸ hoffLe), hdpk]
  have hsrcLt : (dp + k - off).toNat < dstCur.length :=
    hlen.symm ▸ haddr.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdpkLt
  rw [h1, ← Nat.add_assoc, ProofKit.toBytes1_bv8, hdpk,
    ProofKit.take_add1_splice dstCur (dp.toNat + k.toNat) _ (hlen.symm ▸ Nat.le_of_lt hdpkLt),
    hpref, lz4CopyMatch_step_one]
  dsimp only
  have hmidLen : (lz4CopyMatch (dst.take dp.toNat) off.toNat k.toNat).length =
      dp.toNat + k.toNat := by
    rw [lz4CopyMatch_length, List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hle)]
  have hprefTake : dstCur.take (dp.toNat + k.toNat) =
      (lz4CopyMatch (dst.take dp.toNat) off.toNat k.toNat).take (dp.toNat + k.toNat) := by
    rw [hpref, ← hmidLen, List.take_length]
  rw [FC.ofInt_ofBytes_take1 dstCur _ hsrcLt]
  change _ ++ [dstCur[(dp + k - off).toNat]'hsrcLt] = _
  rw [← list_getD_eq_getElem dstCur 0 hsrcLt, hmidLen, haddr,
    ← list_getD_of_take_eq 0 hprefTake (Nat.sub_lt (Nat.lt_of_lt_of_le hoff1 hoffLe) hoff1)]

theorem lz4CopyMatch_wp (Γ : Env) :
    ∀ xs m Q X, lz4CopyMatchSpec xs m Q X → Func.wp Γ lz4_copy_match_body xs m Q X := by
  rintro ⟨dstPtr, dp, off, ml, ⟨⟩⟩ mem Q X ⟨dst, R, hoff1, hoff2, hle, hfit, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (k, ()) memL => ∃ dstCur : List UInt8,
          dstCur.length = dst.length ∧ k.toNat ≤ ml.toNat ∧
          dstCur.take (dp.toNat + k.toNat) = lz4CopyMatch (dst.take dp.toNat) off.toNat k.toNat ∧
          (bytes dstPtr dstCur ⋆ R) memL)
        (fun (k, ()) _ => ml.toNat - k.toNat)
        (fun _ _ => ?_) (fun _ (k, ()) memL hi _ => ?_)
      · sym => fsteps; tactic => exact ⟨dst, rfl, Nat.zero_le _, by simp [lz4CopyMatch], hm⟩
      · rcases hi with ⟨dstCur, hlen, hkLe, hpref, hmc⟩
        sym =>
          fsteps
          · tactic => exact (ProofKit.bv64_step1_bv hc).2.2.1
          · tactic =>
              rename_i m_nxt pk pk_h hpk hm_nxt
              exact ⟨pk, hpk.trans hlen, (ProofKit.bv64_step1_bv hc).2.1,
                pk_h ▸ lz4CopyMatch_body_step hoff1 hoff2 hle hfit hlen hc hpref, hm_nxt⟩
          · tactic =>
              rw [ProofKit.nat_eq_of_le_not_lt hkLe hc] at hpref
              exact hQ dstCur memL hlen hpref hmc

@[reducible] private def lz4LitExt (tok : UInt8) (r0 : List UInt8) : Option (Nat × List UInt8) :=
  if (tok.toNat >>> 4 == 15) = true then lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)

@[reducible] private def lz4MlExt (tok : UInt8) (r3 : List UInt8) : Option (Nat × List UInt8) :=
  if ((tok.toNat &&& 0xF) == 15) = true then
    lz4ReadExtLen ((tok.toNat &&& 0xF) + 4) r3
  else some ((tok.toNat &&& 0xF) + 4, r3)

private theorem lz4ReadExtLen_len_lt {acc : Nat} {xs rest : List UInt8} {n : Nat}
    (h : lz4ReadExtLen acc xs = some (n, rest)) : rest.length < xs.length := by
  induction xs generalizing acc with
  | nil => simp [lz4ReadExtLen] at h
  | cons b tl ih =>
    simp only [lz4ReadExtLen] at h; split at h
    · exact Nat.lt_succ_of_lt (ih h)
    · cases h; exact Nat.lt_succ_self _

private theorem lz4ReadExtLen_acc_le {acc n : Nat} {xs rest : List UInt8}
    (h : lz4ReadExtLen acc xs = some (n, rest)) : acc ≤ n := by
  induction xs generalizing acc with
  | nil => simp [lz4ReadExtLen] at h
  | cons b tl ih =>
    simp only [lz4ReadExtLen] at h; split at h
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih h)
    · cases h; exact Nat.le_add_right _ _

private theorem lz4ReadExtLen_cons (acc : Nat) (b : UInt8) (tl : List UInt8) :
    lz4ReadExtLen acc (b :: tl) =
      if b.toNat = 255 then lz4ReadExtLen (acc + 255) tl else some (acc + b.toNat, tl) := by
  simp only [lz4ReadExtLen]
  by_cases h : b.toNat = 255
  · have hb : (b == 255) = true := beq_iff_eq.mpr (UInt8.toNat_inj.mp h)
    simp [h, hb]
  · have hb : (b == 255) = false := beq_false_of_ne (fun he => h (congrArg UInt8.toNat he))
    simp [h, hb]

private theorem lz4DecodeLoop_out_le (out src out' : List UInt8)
    (h : lz4DecodeLoop out src = some out') : out.length ≤ out'.length := by
  induction hlen : src.length using Nat.strongRecOn generalizing out src with
  | ind n ih =>
    cases src with
    | nil => simp [lz4DecodeLoop] at h
    | cons tok r0 =>
      unfold lz4DecodeLoop at h; dsimp only at h
      cases hLit : (if (tok.toNat >>> 4 == 15) = true then
          lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) with
      | none => rw [hLit] at h; cases h
      | some p1 =>
        rcases p1 with ⟨litLen, r1⟩
        rw [hLit] at h; dsimp only at h; split at h
        · cases h
        · cases hR2 : r1.drop litLen with
          | nil => rw [hR2] at h; cases h; exact List.length_append ▸ Nat.le_add_right _ _
          | cons o0 r2' =>
            cases r2' with
            | nil => rw [hR2] at h; cases h
            | cons o1 r3 =>
              rw [hR2] at h; dsimp only at h; split at h
              · cases h
              · cases hMl : (if ((tok.toNat &&& 0xF) == 15) = true then
                    lz4ReadExtLen ((tok.toNat &&& 0xF) + 4) r3
                  else some ((tok.toNat &&& 0xF) + 4, r3)) with
                | none => rw [hMl] at h; cases h
                | some p2 =>
                  rcases p2 with ⟨ml, r4⟩
                  rw [hMl] at h; dsimp only at h
                  have hr1 : r1.length ≤ r0.length := by
                    split at hLit
                    · exact Nat.le_of_lt (lz4ReadExtLen_len_lt hLit)
                    · cases hLit; exact Nat.le_refl _
                  have hr4 : r4.length ≤ r3.length := by
                    split at hMl
                    · exact Nat.le_of_lt (lz4ReadExtLen_len_lt hMl)
                    · cases hMl; exact Nat.le_refl _
                  have hr2 : r3.length + 2 = r1.length - litLen := by
                    simpa [List.length_drop, List.length_cons] using (congrArg List.length hR2).symm
                  have hlt : r4.length < (tok :: r0).length :=
                    List.length_cons ▸ Nat.lt_succ_of_le
                      (Nat.le_trans hr4 (Nat.le_trans (Nat.le_add_right _ 2)
                        (Nat.le_trans (Nat.le_of_eq hr2) (Nat.le_trans (Nat.sub_le _ _) hr1))))
                  have hsub := ih r4.length (hlen ▸ hlt) _ r4 h rfl
                  rw [lz4CopyMatch_length, List.length_append] at hsub
                  exact Nat.le_trans (Nat.le_add_right _ _)
                    (Nat.le_trans (Nat.le_add_right _ _) hsub)

private theorem lz4DecodeLoop_lit_ge (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (cap litLow : Nat) (hle : ∀ litLen r1, lz4LitExt tok r0 = some (litLen, r1) → litLow ≤ litLen)
    (hgt : cap - out.length < litLow)
    {out' : List UInt8} (h : lz4DecodeLoop out (tok :: r0) = some out') :
    cap < out'.length := by
  unfold lz4DecodeLoop at h; dsimp only at h; split at h
  · cases h
  · rename_i litLen r1 hLit
    have hlow := hle litLen r1 hLit
    split at h
    · cases h
    · rename_i hlen
      have hout1_len : (out ++ r1.take litLen).length = out.length + litLen := by
        rw [List.length_append, List.length_take_of_le (Nat.le_of_not_lt hlen)]
      have hcapLt : cap < out.length + litLen :=
        n_lt_add_of_sub_lt (Nat.lt_of_lt_of_le hgt hlow)
      split at h
      · cases h; exact hout1_len ▸ hcapLt
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i ml r4 _
            have hle_out := lz4DecodeLoop_out_le _ r4 out' h
            rw [lz4CopyMatch_length, hout1_len] at hle_out
            exact Nat.lt_of_lt_of_le hcapLt (Nat.le_trans (Nat.le_add_right _ _) hle_out)

private theorem lz4DecodeLoop_lit_none (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (hext : lz4LitExt tok r0 = none) : lz4DecodeLoop out (tok :: r0) = none := by
  dsimp only [lz4LitExt] at hext; unfold lz4DecodeLoop; dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1

private theorem lz4DecodeLoop_lit_short (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (hext : lz4LitExt tok r0 = some (litLen, r1))
    (hshort : r1.length < litLen) : lz4DecodeLoop out (tok :: r0) = none := by
  dsimp only [lz4LitExt] at hext; unfold lz4DecodeLoop; dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1; simp [hshort]

private theorem lz4DecodeLoop_lit_ok (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (hext : lz4LitExt tok r0 = some (litLen, r1))
    (hlen : litLen ≤ r1.length) :
    lz4DecodeLoop out (tok :: r0) =
      match r1.drop litLen with
      | [] => some (out ++ r1.take litLen)
      | [_] => none
      | o0 :: o1 :: r3 =>
        let out1 := out ++ r1.take litLen
        let off := o0.toNat + 256 * o1.toNat
        if (off == 0 || decide (off > out1.length)) = true then none
        else match lz4MlExt tok r3 with
          | none => none
          | some (ml, r4) => lz4DecodeLoop (lz4CopyMatch out1 off ml) r4 := by
  dsimp only [lz4LitExt] at hext
  conv => lhs; unfold lz4DecodeLoop
  dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1
  simp only [Nat.not_lt_of_ge hlen, ↓reduceIte]
  cases r1.drop litLen with
  | nil => rfl
  | cons o0 r2 =>
    cases r2 with
    | nil => rfl
    | cons o1 r3 =>
      dsimp only
      split
      · rfl
      · dsimp only [lz4MlExt]; split <;> rename_i heq <;> rw [heq]

private theorem lz4DecodeLoop_off_err (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (o0 o1 : UInt8) (r3 : List UInt8)
    (hext : lz4LitExt tok r0 = some (litLen, r1))
    (hlen : litLen ≤ r1.length) (hr2 : r1.drop litLen = o0 :: o1 :: r3)
    (herr : o0.toNat + 256 * o1.toNat = 0 ∨ out.length + litLen < o0.toNat + 256 * o1.toNat) :
    lz4DecodeLoop out (tok :: r0) = none := by
  rw [lz4DecodeLoop_lit_ok _ _ _ _ _ hext hlen, hr2]; dsimp only
  have hlenOut : (out ++ r1.take litLen).length = out.length + litLen := by
    rw [List.length_append, List.length_take_of_le hlen]
  have hcond : (o0.toNat + 256 * o1.toNat == 0 ||
      decide (o0.toNat + 256 * o1.toNat > (out ++ r1.take litLen).length)) = true := by
    rcases herr with h0 | hgt
    · simp [h0]
    · simp [hlenOut, hgt]
  simp only [hcond, ↓reduceIte]

private theorem lz4DecodeLoop_ml_ge (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (o0 o1 : UInt8) (r3 : List UInt8) (cap mlLow : Nat)
    (hext : lz4LitExt tok r0 = some (litLen, r1))
    (hlen : litLen ≤ r1.length) (hr2 : r1.drop litLen = o0 :: o1 :: r3)
    (hle : ∀ ml r4, lz4MlExt tok r3 = some (ml, r4) → mlLow ≤ ml)
    (hgt : cap - (out.length + litLen) < mlLow)
    {out' : List UInt8} (h : lz4DecodeLoop out (tok :: r0) = some out') :
    cap < out'.length := by
  rw [lz4DecodeLoop_lit_ok _ _ _ _ _ hext hlen, hr2] at h; dsimp only at h
  split at h
  · cases h
  · cases hMl : lz4MlExt tok r3 with
    | none => rw [hMl] at h; cases h
    | some p =>
      rcases p with ⟨ml, r4⟩; rw [hMl] at h
      have hle_out := lz4DecodeLoop_out_le _ r4 out' h
      rw [lz4CopyMatch_length, List.length_append, List.length_take_of_le hlen] at hle_out
      exact Nat.lt_of_lt_of_le (n_lt_add_of_sub_lt (Nat.lt_of_lt_of_le hgt (hle ml r4 hMl))) hle_out

private theorem lz4DecodeLoop_ml_step (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (o0 o1 : UInt8) (r3 : List UInt8) (ml : Nat) (r4 : List UInt8)
    (hext : lz4LitExt tok r0 = some (litLen, r1))
    (hlen : litLen ≤ r1.length) (hr2 : r1.drop litLen = o0 :: o1 :: r3)
    (hok : 1 ≤ o0.toNat + 256 * o1.toNat ∧ o0.toNat + 256 * o1.toNat ≤ out.length + litLen)
    (hmxt : lz4MlExt tok r3 = some (ml, r4)) :
    lz4DecodeLoop out (tok :: r0) =
      lz4DecodeLoop (lz4CopyMatch (out ++ r1.take litLen) (o0.toNat + 256 * o1.toNat) ml) r4 := by
  rw [lz4DecodeLoop_lit_ok _ _ _ _ _ hext hlen, hr2]; dsimp only
  have hlenOut : (out ++ r1.take litLen).length = out.length + litLen := by
    rw [List.length_append, List.length_take_of_le hlen]
  have hcond : (o0.toNat + 256 * o1.toNat == 0 ||
      decide (o0.toNat + 256 * o1.toNat > (out ++ r1.take litLen).length)) = false := by
    rw [beq_false_of_ne (Nat.ne_of_gt hok.1), decide_eq_false (Nat.not_lt_of_ge (hlenOut ▸ hok.2))]
    rfl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, hmxt]

private theorem bv64_zext8_shr4 (b : BitVec 8) :
    (BitVec.setWidth 64 b >>> 4).toNat = (UInt8.ofBitVec b).toNat >>> 4 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, UInt8.toNat_ofBitVec,
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))]

private theorem bv64_zext8_and15 (b : BitVec 8) :
    (BitVec.setWidth 64 b &&& 15).toNat = (UInt8.ofBitVec b).toNat &&& 0xF := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toNat_ofBitVec,
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))]
  rfl

private abbrev u8At (xs : List UInt8) (idx : Nat) : BitVec 8 :=
  BitVec.ofInt 8 (Int.ofBytes ((xs.drop idx).take 1))

private abbrev off16BV (b0 b1 : BitVec 8) : BitVec 64 :=
  BitVec.setWidth 64 b0 + 256 * BitVec.setWidth 64 b1

private theorem nat_and15_add4_lt64 (n : Nat) : (n &&& 0xF) + 4 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 0xF < 16)) 4)
    (by decide)

private theorem lz4_off16_bounds (o0 o1 : UInt8) :
    256 * o1.toNat < 2 ^ 64 ∧ o0.toNat + 256 * o1.toNat < 2 ^ 64 := by
  have h256 : 256 * o1.toNat < 65536 := Nat.mul_lt_mul_of_pos_left o1.toNat_lt (by decide)
  exact ⟨Nat.lt_trans h256 (by decide), Nat.lt_trans (Nat.add_lt_add o0.toNat_lt h256) (by decide)⟩

private theorem lz4_off16_toNat {b0 b1 : BitVec 8} {o0 o1 : UInt8}
    (h0 : b0.toNat = o0.toNat) (h1 : b1.toNat = o1.toNat) :
    (off16BV b0 b1).toNat = o0.toNat + 256 * o1.toNat := by
  have hb := lz4_off16_bounds o0 o1
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    ProofKit.bv8_toNat_mod64, ProofKit.bv8_toNat_mod64, h0, h1,
    show (256 : BitVec 64).toNat = 256 from rfl, Nat.mod_eq_of_lt hb.1, Nat.mod_eq_of_lt hb.2]

private theorem lz4_off16_raw_mod {b0 b1 : BitVec 8} {o0 o1 : UInt8}
    (h0 : b0.toNat = o0.toNat) (h1 : b1.toNat = o1.toNat) :
    (b0.toNat + BitVec.toNat (256 : BitVec 64) * (b1.toNat % 2 ^ 64)) % 2 ^ 64 =
      o0.toNat + 256 * o1.toNat := by
  rw [ProofKit.bv8_toNat_mod64, h0, h1, show (256 : BitVec 64).toNat = 256 from rfl,
    Nat.mod_eq_of_lt (lz4_off16_bounds o0 o1).2]

private theorem lz4_rem2_le (a b c : Nat) (hle : a + b ≤ c) (hc : c < 2 ^ 64)
    (h : ¬ (2 ^ 64 - (a + b) % 2 ^ 64 + c) % 2 ^ 64 < BitVec.toNat (2 : BitVec 64)) :
    a + b + 2 ≤ c := by
  rw [ProofKit.raw_sub64_mod_eq hle hc] at h
  exact add_le_of_sub_le hle (Nat.le_of_not_lt h)

private abbrev lz4DecompCopyBlk (dstPtr dp2 off : BitVec 64) (J : Cont [i64, i64]) :
    Blocks Val Cont [i64] [[i64, i64]] :=
  .cons (ts := [i64, i64]) (sig := []) (fun (p : Tup Val [i64, i64]) =>
    .call (as := [i64, i64, i64, i64]) (bs := []) "lz4_copy_match"
      (.var dstPtr, .var dp2, .var off, .var p.snd.fst, ()) fun (_ : Tup Val []) =>
    .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var dp2, .var p.snd.fst, ()) }
      fun (p_2 : Tup Val [i64]) => .jump J (.var p.fst, .var p_2.fst, ())) .nil

private theorem lz4_ext_byte_cons {src : List UInt8} {srcLen spCur : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length) (hspCLt : spCur.toNat < srcLen.toNat) :
    ∃ ebB : UInt8,
      (src.take srcLen.toNat).drop spCur.toNat =
        ebB :: (src.take srcLen.toNat).drop (spCur.toNat + 1) ∧
      (u8At src spCur.toNat).toNat = ebB.toNat := by
  have hsliceLt : spCur.toNat < (src.take srcLen.toNat).length :=
    (List.length_take_of_le hsrcLe).symm ▸ hspCLt
  refine ⟨(src.take srcLen.toNat)[spCur.toNat]'hsliceLt, List.drop_eq_getElem_cons hsliceLt, ?_⟩
  rw [(ProofKit.u8_load_facts src (Nat.lt_of_lt_of_le hspCLt hsrcLe)).1]; simp [List.getElem_take]

private theorem lz4_ext_loop_overflow {src r3 : List UInt8} {initAcc : Nat}
    {srcLen dstCap dp2 spCur mlCur : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length) (hdp2Le : dp2.toNat ≤ dstCap.toNat)
    (hmlC : mlCur.toNat ≤ dstCap.toNat - dp2.toNat) (hspCLt : spCur.toNat < srcLen.toNat)
    (hmM : lz4ReadExtLen initAcc r3 =
      lz4ReadExtLen mlCur.toNat ((src.take srcLen.toNat).drop spCur.toNat))
    (hc : (2 ^ 64 - mlCur.toNat + (2 ^ 64 - dp2.toNat + dstCap.toNat)) % 2 ^ 64 <
      (u8At src spCur.toNat).toNat % 2 ^ 64) :
    ∃ lb : Nat, (∀ ml r4, lz4ReadExtLen initAcc r3 = some (ml, r4) → lb ≤ ml) ∧
      dstCap.toNat - dp2.toNat < lb := by
  obtain ⟨ebB, hdropCons, hebNat⟩ := lz4_ext_byte_cons hsrcLe hspCLt
  rw [raw_sub64_eq2 hdp2Le hmlC dstCap.isLt, ProofKit.bv8_toNat_mod64, hebNat] at hc
  refine ⟨mlCur.toNat + ebB.toNat, fun ml r4 hRes => ?_, n_lt_add_of_sub_lt hc⟩
  rw [hmM, hdropCons, lz4ReadExtLen_cons] at hRes
  split at hRes
  · rename_i h255; rw [h255]; exact lz4ReadExtLen_acc_le hRes
  · cases hRes; exact Nat.le_refl _

private theorem lz4_ext_loop_step {src r3 : List UInt8} {initAcc : Nat}
    {srcLen dstCap dp2 sp2 spCur mlCur moreM moreNext : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length) (hdp2Le : dp2.toNat ≤ dstCap.toNat)
    (hspC1 : sp2.toNat ≤ spCur.toNat) (hmlC : mlCur.toNat ≤ dstCap.toNat - dp2.toNat)
    (hspCLt : spCur.toNat < srcLen.toNat) (hmNe0 : moreM ≠ 0#64)
    (hmM : lz4ReadExtLen initAcc r3 =
      lz4ReadExtLen mlCur.toNat ((src.take srcLen.toNat).drop spCur.toNat))
    (hc : ¬ (2 ^ 64 - mlCur.toNat + (2 ^ 64 - dp2.toNat + dstCap.toNat)) % 2 ^ 64 <
      (u8At src spCur.toNat).toNat % 2 ^ 64)
    (hmNext : moreNext = 0#64 ↔ (u8At src spCur.toNat).toNat ≠ 255) :
    (srcLen.toNat - (spCur + 1).toNat + (if moreNext = 0#64 then 0 else 1) <
      srcLen.toNat - spCur.toNat + (if moreM = 0#64 then 0 else 1)) ∧
    sp2.toNat ≤ (spCur + 1).toNat ∧ (spCur + 1).toNat ≤ srcLen.toNat ∧
    (mlCur + BitVec.setWidth 64 (u8At src spCur.toNat)).toNat ≤ dstCap.toNat - dp2.toNat ∧
    (if moreNext = 0#64 then
      lz4ReadExtLen initAcc r3 = some ((mlCur + BitVec.setWidth 64 (u8At src spCur.toNat)).toNat,
        (src.take srcLen.toNat).drop (spCur + 1).toNat)
    else
      lz4ReadExtLen initAcc r3 = lz4ReadExtLen
        (mlCur + BitVec.setWidth 64 (u8At src spCur.toNat)).toNat
        ((src.take srcLen.toNat).drop (spCur + 1).toNat)) := by
  obtain ⟨ebB, hdropCons, hebNat⟩ := lz4_ext_byte_cons hsrcLe hspCLt
  have hebLe : ebB.toNat ≤ dstCap.toNat - dp2.toNat - mlCur.toNat := by
    rw [raw_sub64_eq2 hdp2Le hmlC dstCap.isLt, ProofKit.bv8_toNat_mod64, hebNat] at hc
    exact Nat.le_of_not_lt hc
  have hmlLe : mlCur.toNat + ebB.toNat ≤ dstCap.toNat - dp2.toNat := add_le_of_sub_le hmlC hebLe
  have hstep1 := ProofKit.bv64_step1_bv hspCLt
  have hmlAdd : (mlCur + BitVec.setWidth 64 (u8At src spCur.toNat)).toNat =
      mlCur.toNat + ebB.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, ProofKit.bv8_toNat_mod64, hebNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmlLe (Nat.lt_of_le_of_lt (Nat.sub_le _ _) dstCap.isLt))]
  have hvar : srcLen.toNat - (spCur + 1).toNat + (if moreNext = 0#64 then 0 else 1) <
      srcLen.toNat - spCur.toNat + (if moreM = 0#64 then 0 else 1) := by
    rw [ite_eq_right hmNe0]
    split
    · exact Nat.lt_succ_of_lt hstep1.2.2.1
    · exact Nat.add_lt_add_right hstep1.2.2.1 1
  have hsp1 : (spCur + 1).toNat = spCur.toNat + 1 := hstep1.1
  refine ⟨hvar, hsp1 ▸ Nat.le_trans hspC1 (Nat.le_succ _), hstep1.2.1, hmlAdd ▸ hmlLe, ?_⟩
  rw [hsp1, hmlAdd]; rw [hebNat] at hmNext; rw [hmM, hdropCons, lz4ReadExtLen_cons]
  by_cases h255 : ebB.toNat = 255
  · rw [ite_eq_right (fun h0 => hmNext.mp h0 h255), ite_eq_left h255, h255]
  · rw [ite_eq_left (hmNext.mpr h255), ite_eq_right h255]

private theorem lz4_ext_byte_eq_255_iff (b : BitVec 8) :
    BitVec.setWidth 64 b = 255#64 ↔ b.toNat = 255 :=
  ⟨fun h => by
      have h2 := congrArg BitVec.toNat h
      rwa [BitVec.toNat_setWidth, ProofKit.bv8_toNat_mod64] at h2,
   fun h => BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, ProofKit.bv8_toNat_mod64, h]; rfl)⟩

private theorem lz4_decomp_ext_loop_wp
    (Γ : Env) (Q : BitVec 64 × PUnit → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    {srcPtr srcLen dstCap : BitVec 64} (initAcc : Nat) (dp2 sp2 mlInit : BitVec 64)
    {src : List UInt8} (r3 : List UInt8) {frame : Mem 64 → Prop} {ml3 : Mem 64}
    (J : Cont [i64, i64]) (hmSrc : (bytes srcPtr src ⋆ frame) ml3)
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcFit : src.length ≤ 2 ^ 64)
    (hdp2Le : dp2.toNat ≤ dstCap.toNat) (hsp2Le : sp2.toNat ≤ srcLen.toNat)
    (hmlInit : mlInit.toNat = initAcc) (hmlBaseLe : initAcc ≤ dstCap.toNat - dp2.toNat)
    (hr3Eq : r3 = (src.take srcLen.toNat).drop sp2.toNat)
    (hErrNone : lz4ReadExtLen initAcc r3 = none → Q (0xFFFFFFFFFFFFFFFF#64, PUnit.unit) ml3)
    (hErrGe : ∀ lb : Nat,
      (∀ ml r4, lz4ReadExtLen initAcc r3 = some (ml, r4) → lb ≤ ml) →
      dstCap.toNat - dp2.toNat < lb → Q (0xFFFFFFFFFFFFFFFF#64, PUnit.unit) ml3)
    (hExit : ∀ (p : BitVec 64 × BitVec 64),
      sp2.toNat ≤ p.1.toNat → p.1.toNat ≤ srcLen.toNat → dp2.toNat + p.2.toNat ≤ dstCap.toNat →
      lz4ReadExtLen initAcc r3 = some (p.2.toNat, (src.take srcLen.toNat).drop p.1.toNat) →
      J (p.1, p.2, PUnit.unit) ml3) :
    wp Γ Q X
      (.group (V := Val) (L := Cont) (rs := [i64]) (sig := [[i64, i64, i64]]) (fun Js =>
        .cons (V := Val) (L := Cont) (rs := [i64]) (ts := [i64, i64, i64]) (sig := [])
          (fun (p : Tup Val [i64, i64, i64]) =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (.var p.snd.snd.fst, .imm 0, ()) } fun p_1 =>
            .jnz (.var p_1.fst)
              (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                       args := (.var p.fst, .var srcLen, ()) } fun p_2 =>
                .jnz (.var p_2.fst) (.ret (.imm 0xFFFFFFFFFFFFFFFF#64, ()))
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (.var srcPtr, .var p.fst, ()) } fun p_3 =>
                    .load i8 (.var p_3.fst) fun ld =>
                    .let_ { sig := [i8], code := OpCode.zext 8 64, args := (.var ld, ()) }
                      fun p_4 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (.var p.fst, .imm 1, ()) } fun p_5 =>
                    .let_ { sig := [i64, i64], code := OpCode.sub i64,
                            args := (.var dstCap, .var dp2, ()) } fun p_6 =>
                    .let_ { sig := [i64, i64], code := OpCode.sub i64,
                            args := (.var p_6.fst, .var p.snd.fst, ()) } fun p_7 =>
                    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                            args := (.var p_4.fst, .var p_7.fst, ()) } fun p_8 =>
                    .jnz (.var p_8.fst) (.ret (.imm 0xFFFFFFFFFFFFFFFF#64, ()))
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (.var p.snd.fst, .var p_4.fst, ()) } fun p_9 =>
                        .group (fun _ => .cons (V := Val) (L := Cont) (rs := [i64]) (ts := [i64])
                            (sig := []) (fun (q : Tup Val [i64]) =>
                              .jump Js.fst (.var p_5.fst, .var p_9.fst, .var q.fst, ())) .nil)
                          fun Js =>
                          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                  args := (.var p_4.fst, .imm 255, ()) } fun p_10 =>
                          .jnz (.var p_10.fst) (.jump Js.fst (.imm 0, ()))
                            (.jump Js.fst (.var p.snd.snd.fst, ())))))
              (.jump J (.var p.fst, .var p.snd.fst, ()))) .nil)
        fun Js => .jump Js.fst (.var sp2, .var mlInit, .imm 1, ())) ml3 := by
  let srcSlice := src.take srcLen.toNat
  have hsliceLen : srcSlice.length = srcLen.toNat := List.length_take_of_le hsrcLe
  sym =>
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (spCur, mlCur, moreM, ()) ml4 =>
          ml4 = ml3 ∧ sp2.toNat ≤ spCur.toNat ∧ spCur.toNat ≤ srcLen.toNat ∧
          mlCur.toNat ≤ dstCap.toNat - dp2.toNat ∧
          (if moreM = 0#64 then
            lz4ReadExtLen initAcc r3 = some (mlCur.toNat, srcSlice.drop spCur.toNat)
          else
            lz4ReadExtLen initAcc r3 = lz4ReadExtLen mlCur.toNat (srcSlice.drop spCur.toNat)))
        (fun (spCur, _, moreM, ()) _ =>
          srcLen.toNat - spCur.toNat + (if moreM = 0#64 then 0 else 1))
        (fun _ _ => by
          sym => fsteps; tactic =>
            refine ⟨rfl, Nat.le_refl _, hsp2Le, hmlInit ▸ hmlBaseLe, ?_⟩
            rw [ite_eq_right (by decide : (1 : BitVec 64) ≠ 0#64), hmlInit, ← hr3Eq])
        (fun _ (spCur, mlCur, moreM, ()) ml4 ⟨rfl, hspC1, hspC2, hmlC, hmM⟩ _ => ?_)
      let mkStep (mN : BitVec 64) (hsp : ¬ srcLen.toNat ≤ spCur.toNat) (hmNe : moreM ≠ 0#64)
          (hno : ¬ (2 ^ 64 - mlCur.toNat + (2 ^ 64 - dp2.toNat + dstCap.toNat)) % 2 ^ 64 <
            (u8At src spCur.toNat).toNat % 2 ^ 64)
          (hiff : mN = 0#64 ↔ (u8At src spCur.toNat).toNat ≠ 255) :=
        lz4_ext_loop_step hsrcLe hdp2Le hspC1 hmlC (Nat.lt_of_not_le hsp) hmNe
          (ite_eq_right hmNe ▸ hmM) hno hiff
      sym =>
        fsteps
        · tactic =>
            rw [ite_eq_right (by assumption)] at hmM
            exact hErrNone (by rw [hmM, List.drop_eq_nil_of_le (hsliceLen.symm ▸ hc)]; rfl)
        · tactic =>
            rw [ite_eq_right (by assumption)] at hmM
            obtain ⟨lb, hlb, hgt⟩ := lz4_ext_loop_overflow hsrcLe hdp2Le hmlC
              (Nat.lt_of_not_le ‹_›) hmM hc
            exact hErrGe lb hlb hgt
        · tactic =>
            exact (mkStep 0 ‹_› ‹_› ‹_›
              ⟨fun _ => mt (lz4_ext_byte_eq_255_iff _).mpr hc, fun _ => rfl⟩).1
        · tactic =>
            exact ⟨rfl, (mkStep 0 ‹_› ‹_› ‹_›
              ⟨fun _ => mt (lz4_ext_byte_eq_255_iff _).mpr hc, fun _ => rfl⟩).2⟩
        · tactic =>
            have heq := (lz4_ext_byte_eq_255_iff _).mp hc
            exact (mkStep moreM ‹_› ‹_› ‹_› ⟨fun h0 => absurd h0 ‹_›, fun hne => absurd heq hne⟩).1
        · tactic =>
            have heq := (lz4_ext_byte_eq_255_iff _).mp hc
            exact ⟨rfl, (mkStep moreM ‹_› ‹_› ‹_›
              ⟨fun h0 => absurd h0 ‹_›, fun hne => absurd heq hne⟩).2⟩
        · tactic =>
            have hc64 : moreM = 0#64 := hc
            rw [ite_eq_left hc64] at hmM
            exact hExit (spCur, mlCur) hspC1 hspC2 (add_le_of_sub_le hdp2Le hmlC) hmM
        all_goals tactic =>
          exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le
            (Nat.lt_of_not_le (by assumption : ¬ srcLen.toNat ≤ spCur.toNat)) hsrcLe)

private theorem lz4_match_off16_decomp {src : List UInt8}
    (sp1 litLen srcLen : BitVec 64)
    (hsrcLe : srcLen.toNat ≤ src.length) (hrem2 : sp1.toNat + litLen.toNat + 2 ≤ srcLen.toNat) :
    ∃ o0B o1B : UInt8,
      ((src.take srcLen.toNat).drop sp1.toNat).drop litLen.toNat =
        o0B :: o1B :: (src.take srcLen.toNat).drop (sp1.toNat + litLen.toNat + 2) ∧
      (u8At src (sp1 + litLen).toNat).toNat = o0B.toNat ∧
      (u8At src (sp1 + litLen + 1#64).toNat).toNat = o1B.toNat ∧
      (off16BV (u8At src (sp1 + litLen).toNat) (u8At src (sp1 + litLen + 1#64).toNat)).toNat =
        o0B.toNat + 256 * o1B.toNat := by
  have h1Lt : sp1.toNat + litLen.toNat + 1 < srcLen.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hrem2
  have h0Lt : sp1.toNat + litLen.toNat < srcLen.toNat := Nat.lt_trans (Nat.lt_succ_self _) h1Lt
  have hsliceLen : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le hsrcLe
  have hsrc0Lt : sp1.toNat + litLen.toNat < src.length := Nat.lt_of_lt_of_le h0Lt hsrcLe
  have hsrc1Lt : sp1.toNat + litLen.toNat + 1 < src.length := Nat.lt_of_lt_of_le h1Lt hsrcLe
  have h0_64 : sp1.toNat + litLen.toNat < 2 ^ 64 := Nat.lt_trans h0Lt srcLen.isLt
  have h1_64 : sp1.toNat + litLen.toNat + 1 < 2 ^ 64 := Nat.lt_trans h1Lt srcLen.isLt
  have hadd0 : (sp1 + litLen).toNat = sp1.toNat + litLen.toNat := bv64_add_toNat h0_64
  have hadd1 : (sp1 + litLen + 1#64).toNat = sp1.toNat + litLen.toNat + 1 :=
    bv64_add_toNat (hadd0.symm ▸ h1_64) |>.trans (congrArg (· + 1) hadd0)
  let o0B := (src.take srcLen.toNat)[sp1.toNat + litLen.toNat]'(hsliceLen.symm ▸ h0Lt)
  let o1B := (src.take srcLen.toNat)[sp1.toNat + litLen.toNat + 1]'(hsliceLen.symm ▸ h1Lt)
  have ho0Eq : (u8At src (sp1 + litLen).toNat).toNat = o0B.toNat := by
    rw [hadd0, (ProofKit.u8_load_facts src hsrc0Lt).1]; simp [o0B, List.getElem_take]
  have ho1Eq : (u8At src (sp1 + litLen + 1#64).toNat).toNat = o1B.toNat := by
    rw [hadd1, (ProofKit.u8_load_facts src hsrc1Lt).1]; simp [o1B, List.getElem_take]
  refine ⟨o0B, o1B, ?_, ho0Eq, ho1Eq, lz4_off16_toNat ho0Eq ho1Eq⟩
  rw [List.drop_drop, List.drop_eq_getElem_cons (hsliceLen.symm ▸ h0Lt),
    List.drop_eq_getElem_cons (hsliceLen.symm ▸ h1Lt)]

private abbrev Lz4DecompPost
    (srcPtr dstPtr srcLen dstCap : BitVec 64) (src dst : List UInt8)
    (R : Mem 64 → Prop) (Q : BitVec 64 × PUnit → Mem 64 → Prop) : Prop :=
  ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64),
    dst'.length = dst.length →
    (match lz4Decode (src.take srcLen.toNat) with
    | some out =>
      if out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 then
        rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
      else rc = 0xFFFFFFFFFFFFFFFF#64
    | none => rc = 0xFFFFFFFFFFFFFFFF#64) →
    (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m'

private def Lz4LitCtx (src dst dstCur : List UInt8)
    (srcLen dstCap sp dp sp1 litLen : BitVec 64) (tokB : UInt8) (r0 : List UInt8) : Prop :=
  srcLen.toNat ≤ src.length ∧ dstCap.toNat ≤ dst.length ∧ dp.toNat ≤ dstCap.toNat ∧
  sp1.toNat ≤ srcLen.toNat ∧ litLen.toNat ≤ dstCap.toNat - dp.toNat ∧
  litLen.toNat ≤ srcLen.toNat - sp1.toNat ∧ (dstCur.take dp.toNat).length = dp.toNat ∧
  (src.take srcLen.toNat).drop sp.toNat = tokB :: r0 ∧
  lz4Decode (src.take srcLen.toNat) =
    lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat) ∧
  lz4LitExt tokB r0 = some (litLen.toNat, (src.take srcLen.toNat).drop sp1.toNat)

private def Lz4MatchCtx (src : List UInt8)
    (srcLen dp sp1 litLen off : BitVec 64) (o0B o1B : UInt8) : Prop :=
  sp1.toNat + litLen.toNat + 2 ≤ srcLen.toNat ∧
  (dp + litLen).toNat = dp.toNat + litLen.toNat ∧
  (sp1 + litLen + 2).toNat = sp1.toNat + litLen.toNat + 2 ∧
  ((src.take srcLen.toNat).drop sp1.toNat).drop litLen.toNat =
    o0B :: o1B :: (src.take srcLen.toNat).drop (sp1.toNat + litLen.toNat + 2) ∧
  off.toNat = o0B.toNat + 256 * o1B.toNat ∧ o0B.toNat + 256 * o1B.toNat ≠ 0 ∧
  o0B.toNat + 256 * o1B.toNat ≤ dp.toNat + litLen.toNat

section DecompHelpers
variable {src dst dstCur dstCur2 : List UInt8} {R : Mem 64 → Prop}
  {srcPtr dstPtr srcLen dstCap dp sp sp1 litLen li off : BitVec 64}
  {tokB o0B o1B : UInt8} {r0 : List UInt8} {ml ml3 : Mem 64}
  {Q : BitVec 64 × PUnit → Mem 64 → Prop}

private theorem Lz4LitCtx.hsliceLen
    (c : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0) :
    (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le c.1

private theorem Lz4LitCtx.hlitLenLe
    (c : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0) :
    litLen.toNat ≤ ((src.take srcLen.toNat).drop sp1.toNat).length :=
  by rw [List.length_drop, c.hsliceLen]; exact c.2.2.2.2.2.1

private theorem Lz4LitCtx.hsp2Le
    (c : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0) :
    sp1.toNat + litLen.toNat ≤ srcLen.toNat := add_le_of_sub_le c.2.2.2.1 c.2.2.2.2.2.1

private theorem Lz4LitCtx.hdp2Le
    (c : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0) :
    dp.toNat + litLen.toNat ≤ dstCap.toNat := add_le_of_sub_le c.2.2.1 c.2.2.2.2.1

private theorem lz4_decomp_err_post
    (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (hlen : dstCur.length = dst.length) (hm : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml)
    (hfail : ∀ out, lz4Decode (src.take srcLen.toNat) = some out →
      ¬ (out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64)) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := by
  refine hQ 0xFFFFFFFFFFFFFFFF#64 dstCur ml hlen ?_ hm
  cases h : lz4Decode (src.take srcLen.toNat) with
  | none => rfl
  | some out => simp [hfail out h]

private theorem lz4_decomp_none_post
    (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (hlen : dstCur.length = dst.length) (hm : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml)
    (hnone : lz4Decode (src.take srcLen.toNat) = none) : Q (0xFFFFFFFFFFFFFFFF#64, ()) ml :=
  lz4_decomp_err_post hQ hlen hm fun _ hout _ => by rw [hnone] at hout; cases hout

private theorem lz4_decomp_gt_post
    (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (hlen : dstCur.length = dst.length) (hm : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml)
    (hgt : ∀ out, lz4Decode (src.take srcLen.toNat) = some out → dstCap.toNat < out.length) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml :=
  lz4_decomp_err_post hQ hlen hm fun out hout ⟨hle, _⟩ => Nat.not_lt_of_ge hle (hgt out hout)

private theorem lz4_decomp_lit_final_post
    (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0)
    (hdstCapNe : dstCap ≠ 0xFFFFFFFFFFFFFFFF#64) (hdstLen2 : dstCur2.length = dst.length)
    (hpref2 : dstCur2.take (dp.toNat + li.toNat) =
      dstCur.take dp.toNat ++ ((src.take srcLen.toNat).drop sp1.toNat).take li.toNat)
    (hliLe : li.toNat ≤ litLen.toNat) (hliNlt : ¬ li.toNat < litLen.toNat)
    (hsp2Sub0 : srcLen - (sp1 + litLen) = 0)
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3) : Q (dp + litLen, ()) ml3 := by
  have hsliceLen := ctx.hsliceLen; have hlitLenLe := ctx.hlitLenLe
  have hsp2Le := ctx.hsp2Le; have hdp2Le := ctx.hdp2Le
  rcases ctx with ⟨_, _, _, _, _, _, houtLen, hr0Cons, hdec, hlitSome⟩
  have hsp2Eq : sp1.toNat + litLen.toNat = srcLen.toNat := by
    have hsub := congrArg BitVec.toNat hsp2Sub0
    have hadd : (sp1 + litLen).toNat = sp1.toNat + litLen.toNat :=
      bv64_add_toNat (Nat.lt_of_le_of_lt hsp2Le srcLen.isLt)
    rw [bv64_sub_toNat (hadd.symm ▸ hsp2Le), hadd] at hsub
    exact Nat.le_antisymm hsp2Le (Nat.sub_eq_zero_iff_le.mp hsub)
  have hpref : dstCur2.take (dp.toNat + litLen.toNat) =
      dstCur.take dp.toNat ++ ((src.take srcLen.toNat).drop sp1.toNat).take litLen.toNat :=
    ProofKit.nat_eq_of_le_not_lt hliLe hliNlt ▸ hpref2
  have hdp2Lt64 : dp.toNat + litLen.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hdp2Le dstCap.isLt
  have hr2Nil : ((src.take srcLen.toNat).drop sp1.toNat).drop litLen.toNat = [] := by
    rw [List.drop_drop, List.drop_eq_nil_of_le (hsliceLen.symm ▸ Nat.le_of_eq hsp2Eq.symm)]
  have hdecEnd : lz4Decode (src.take srcLen.toNat) = some
      (dstCur.take dp.toNat ++ ((src.take srcLen.toNat).drop sp1.toNat).take litLen.toNat) := by
    rw [hdec, hr0Cons, lz4DecodeLoop_lit_ok _ _ _ _ _ hlitSome hlitLenLe, hr2Nil]
  have hlenOut2 : (dstCur.take dp.toNat ++
      ((src.take srcLen.toNat).drop sp1.toNat).take litLen.toNat).length =
      dp.toNat + litLen.toNat := by
    rw [List.length_append, houtLen, List.length_take_of_le hlitLenLe]
  have hdp2Eq : dp + litLen = BitVec.ofNat 64 (dstCur.take dp.toNat ++
      ((src.take srcLen.toNat).drop sp1.toNat).take litLen.toNat).length :=
    BitVec.eq_of_toNat_eq (by
      rw [bv64_add_toNat hdp2Lt64, hlenOut2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdp2Lt64])
  refine hQ (dp + litLen) dstCur2 ml3 hdstLen2 ?_ hmc2
  rw [hdecEnd]; dsimp only; rw [ite_eq_left ⟨hlenOut2.symm ▸ hdp2Le, hdstCapNe⟩]
  exact ⟨hdp2Eq, hlenOut2.symm ▸ hpref⟩

private theorem lz4_decomp_rem1_err (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0)
    (hdstLen2 : dstCur2.length = dst.length)
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
    (hne0_bv : ¬ srcLen - (sp1 + litLen) = 0)
    (hlt2 : (2 ^ 64 - (sp1.toNat + litLen.toNat) % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < 2) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3 := by
  have hsliceLen := ctx.hsliceLen; have hlitLenLe := ctx.hlitLenLe; have hsp2Le := ctx.hsp2Le
  rcases ctx with ⟨_, _, _, _, _, _, _, hr0Cons, hdec, hlitSome⟩
  rw [ProofKit.raw_sub64_mod_eq hsp2Le srcLen.isLt] at hlt2
  have hne0 : srcLen.toNat - (sp1.toNat + litLen.toNat) ≠ 0 := fun h0 => hne0_bv <|
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_sub, BitVec.toNat_add,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsp2Le srcLen.isLt),
        ProofKit.raw_sub64_eq hsp2Le srcLen.isLt]; exact h0)
  have heq1 : sp1.toNat + litLen.toNat + 1 = srcLen.toNat := by
    rw [← Nat.le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.pos_of_ne_zero hne0),
      Nat.add_sub_of_le hsp2Le]
  have h0Lt : sp1.toNat + litLen.toNat < (src.take srcLen.toNat).length :=
    hsliceLen.symm ▸ heq1 ▸ Nat.lt_succ_self _
  have hr2One : ((src.take srcLen.toNat).drop sp1.toNat).drop litLen.toNat =
      [(src.take srcLen.toNat)[sp1.toNat + litLen.toNat]'h0Lt] := by
    rw [List.drop_drop, List.drop_eq_getElem_cons h0Lt,
      List.drop_eq_nil_of_le (hsliceLen.symm ▸ Nat.le_of_eq heq1.symm)]
  exact lz4_decomp_none_post hQ hdstLen2 hmc2 <| by
    rw [hdec, hr0Cons, lz4DecodeLoop_lit_ok _ _ _ _ _ hlitSome hlitLenLe, hr2One]

private theorem lz4_decomp_off_err (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0)
    (hdstLen2 : dstCur2.length = dst.length)
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
    (hremGe2 : ¬ (2 ^ 64 - (sp1.toNat + litLen.toNat) % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < 2)
    (hoff : ∀ o0 o1 : UInt8,
      (u8At src (sp1 + litLen).toNat).toNat = o0.toNat →
      (u8At src (sp1 + litLen + 1#64).toNat).toNat = o1.toNat →
      (off16BV (u8At src (sp1 + litLen).toNat) (u8At src (sp1 + litLen + 1#64).toNat)).toNat =
        o0.toNat + 256 * o1.toNat →
      o0.toNat + 256 * o1.toNat = 0 ∨
        (dstCur.take dp.toNat).length + litLen.toNat < o0.toNat + 256 * o1.toNat) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3 := by
  have hlitLenLe := ctx.hlitLenLe; have hsp2Le := ctx.hsp2Le
  rcases ctx with ⟨hsrcLe, _, _, _, _, _, _, hr0Cons, hdec, hlitSome⟩
  have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat srcLen.toNat hsp2Le srcLen.isLt hremGe2
  obtain ⟨_, _, hr2Cons, ho0Eq, ho1Eq, hoffNat⟩ :=
    lz4_match_off16_decomp sp1 litLen srcLen hsrcLe hrem2
  exact lz4_decomp_none_post hQ hdstLen2 hmc2 <| by
    rw [hdec, hr0Cons, lz4DecodeLoop_off_err (dstCur.take dp.toNat) tokB r0 litLen.toNat _
      _ _ _ hlitSome hlitLenLe hr2Cons (hoff _ _ ho0Eq ho1Eq hoffNat)]

private theorem lz4_decomp_ml_err {tokBV : BitVec 8}
    (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0)
    (hdstLen2 : dstCur2.length = dst.length) (htokEq : UInt8.ofBitVec tokBV = tokB)
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
    (hremGe2 : ¬ (2 ^ 64 - (sp1.toNat + litLen.toNat) % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < 2)
    (hltMl : (2 ^ 64 - (dp.toNat + litLen.toNat) % 2 ^ 64 + dstCap.toNat) % 2 ^ 64 <
      ((BitVec.setWidth 64 tokBV &&& 15).toNat + BitVec.toNat (4 : BitVec 64)) % 2 ^ 64) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3 := by
  have hlitLenLe := ctx.hlitLenLe; have hsp2Le := ctx.hsp2Le; have hdp2Le := ctx.hdp2Le
  rcases ctx with ⟨hsrcLe, _, _, _, _, _, houtLen, hr0Cons, hdec, hlitSome⟩
  have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat srcLen.toNat hsp2Le srcLen.isLt hremGe2
  obtain ⟨_, _, hr2Cons, _, _, _⟩ := lz4_match_off16_decomp sp1 litLen srcLen hsrcLe hrem2
  rw [ProofKit.raw_sub64_mod_eq hdp2Le dstCap.isLt, bv64_zext8_and15, htokEq,
    show BitVec.toNat (4 : BitVec 64) = 4 from rfl,
    Nat.mod_eq_of_lt (nat_and15_add4_lt64 tokB.toNat)] at hltMl
  exact lz4_decomp_gt_post hQ hdstLen2 hmc2 fun out hout => by
    rw [hdec, hr0Cons] at hout
    exact lz4DecodeLoop_ml_ge _ tokB r0 litLen.toNat _ _ _ _ dstCap.toNat
      ((tokB.toNat &&& 0xF) + 4) hlitSome hlitLenLe hr2Cons
      (fun ml r4 hMl => by
        dsimp only [lz4MlExt] at hMl; split at hMl
        · exact lz4ReadExtLen_acc_le hMl
        · cases hMl; exact Nat.le_refl _) (houtLen.symm ▸ hltMl) hout

private theorem lz4_decomp_ml15_facts {tokBV : BitVec 8}
    (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0)
    (mctx : Lz4MatchCtx src srcLen dp sp1 litLen off o0B o1B)
    (hdstLen2 : dstCur2.length = dst.length) (htokEq : UInt8.ofBitVec tokBV = tokB)
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
    (hc15 : BitVec.setWidth 64 tokBV &&& 15 = 15)
    (hcGe : ¬ (2 ^ 64 - (dp.toNat + litLen.toNat) % 2 ^ 64 + dstCap.toNat) % 2 ^ 64 <
      ((BitVec.setWidth 64 tokBV &&& 15).toNat + BitVec.toNat (4 : BitVec 64)) % 2 ^ 64) :
    tokB.toNat &&& 0xF = 15 ∧ 19 ≤ dstCap.toNat - (dp.toNat + litLen.toNat) ∧
    (lz4ReadExtLen 19 ((src.take srcLen.toNat).drop (sp1.toNat + litLen.toNat + 2)) = none →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3) ∧
    (∀ lb : Nat,
      (∀ ml r4, lz4ReadExtLen 19 ((src.take srcLen.toNat).drop (sp1.toNat + litLen.toNat + 2)) =
        some (ml, r4) → lb ≤ ml) →
      dstCap.toNat - (dp.toNat + litLen.toNat) < lb → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3) := by
  have hlitLenLe := ctx.hlitLenLe; have hdp2Le := ctx.hdp2Le
  rcases ctx with ⟨_, _, _, _, _, _, houtLen, hr0Cons, hdec, hlitSome⟩
  rcases mctx with ⟨_, _, _, hr2Cons, _, _, _⟩
  have h15ml : tokB.toNat &&& 0xF = 15 := by
    have h2 := congrArg BitVec.toNat hc15; rwa [bv64_zext8_and15, htokEq] at h2
  rw [ProofKit.raw_sub64_mod_eq hdp2Le dstCap.isLt, bv64_zext8_and15, htokEq, h15ml,
    show BitVec.toNat (4 : BitVec 64) = 4 from rfl,
    Nat.mod_eq_of_lt (by decide : 19 < 2 ^ 64)] at hcGe
  refine ⟨h15ml, Nat.le_of_not_lt hcGe,
    fun hnone => lz4_decomp_none_post hQ hdstLen2 hmc2 <| by
      rw [hdec, hr0Cons, lz4DecodeLoop_lit_ok _ _ _ _ _ hlitSome hlitLenLe, hr2Cons]; dsimp only
      split
      · rfl
      · simp [lz4MlExt, h15ml, hnone],
    fun lb hlb hgt => lz4_decomp_gt_post hQ hdstLen2 hmc2 fun out hout => by
      rw [hdec, hr0Cons] at hout
      exact lz4DecodeLoop_ml_ge _ tokB r0 litLen.toNat _ o0B o1B _ dstCap.toNat lb
        hlitSome hlitLenLe hr2Cons (fun ml r4 hMl => by
          dsimp only [lz4MlExt] at hMl; simp only [h15ml, beq_self_eq_true, ↓reduceIte] at hMl
          exact hlb ml r4 hMl) (houtLen.symm ▸ hgt) hout⟩

private theorem lz4_decomp_ml_short_facts {tokBV : BitVec 8}
    (ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0)
    (htokEq : UInt8.ofBitVec tokBV = tokB) (hcNe : BitVec.setWidth 64 tokBV &&& 15 ≠ 15)
    (hcGe : ¬ (2 ^ 64 - (dp.toNat + litLen.toNat) % 2 ^ 64 + dstCap.toNat) % 2 ^ 64 <
      ((BitVec.setWidth 64 tokBV &&& 15).toNat + BitVec.toNat (4 : BitVec 64)) % 2 ^ 64)
    (hsp2Add : (sp1 + litLen + 2).toNat = sp1.toNat + litLen.toNat + 2) :
    dp.toNat + litLen.toNat + ((BitVec.setWidth 64 tokBV &&& 15) + 4).toNat ≤ dstCap.toNat ∧
    lz4MlExt tokB ((src.take srcLen.toNat).drop (sp1.toNat + litLen.toNat + 2)) =
      some (((BitVec.setWidth 64 tokBV &&& 15) + 4).toNat,
        (src.take srcLen.toNat).drop (sp1 + litLen + 2).toNat) := by
  have hne15ml : tokB.toNat &&& 0xF ≠ 15 := fun heq =>
    hcNe (BitVec.eq_of_toNat_eq (by rw [bv64_zext8_and15, htokEq]; exact heq))
  have hmlNat : ((BitVec.setWidth 64 tokBV &&& 15) + 4).toNat = (tokB.toNat &&& 0xF) + 4 := by
    rw [BitVec.toNat_add, bv64_zext8_and15, htokEq,
      show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (nat_and15_add4_lt64 tokB.toNat)]
  rw [ProofKit.raw_sub64_mod_eq ctx.hdp2Le dstCap.isLt, bv64_zext8_and15, htokEq,
    show BitVec.toNat (4 : BitVec 64) = 4 from rfl,
    Nat.mod_eq_of_lt (nat_and15_add4_lt64 tokB.toNat)] at hcGe
  refine ⟨hmlNat.symm ▸ add_le_of_sub_le ctx.hdp2Le (Nat.le_of_not_lt hcGe), ?_⟩
  dsimp only [lz4MlExt]
  rw [ite_eq_right (by simp [beq_false_of_ne hne15ml]), hmlNat, hsp2Add]

private theorem lz4_decomp_lit15_err {tokBV : BitVec 8}
    (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (hdstLen : dstCur.length = dst.length) (houtLen : (dstCur.take dp.toNat).length = dp.toNat)
    (hr0Cons : (src.take srcLen.toNat).drop sp.toNat = tokB :: r0)
    (htokEq : UInt8.ofBitVec tokBV = tokB)
    (hdec : lz4Decode (src.take srcLen.toNat) =
      lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat))
    (hmc : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml)
    (hc15 : BitVec.setWidth 64 tokBV >>> 4 = 15) :
    tokB.toNat >>> 4 = 15 ∧ (BitVec.setWidth 64 tokBV >>> 4).toNat = 15 ∧
    (lz4ReadExtLen 15 r0 = none → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) ∧
    (∀ lb : Nat, (∀ litLen r1, lz4ReadExtLen 15 r0 = some (litLen, r1) → lb ≤ litLen) →
      dstCap.toNat - dp.toNat < lb → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) := by
  have h15 : tokB.toNat >>> 4 = 15 := by
    have h2 := congrArg BitVec.toNat hc15; rwa [bv64_zext8_shr4, htokEq] at h2
  refine ⟨h15, by rw [bv64_zext8_shr4, htokEq, h15],
    fun hnone => lz4_decomp_none_post hQ hdstLen hmc <| by
      rw [hdec, hr0Cons, lz4DecodeLoop_lit_none _ tokB r0 (by simp [lz4LitExt, h15, hnone])],
    fun lb hlb hgt => lz4_decomp_gt_post hQ hdstLen hmc fun out hout => by
      rw [hdec, hr0Cons] at hout
      exact lz4DecodeLoop_lit_ge _ tokB r0 dstCap.toNat lb (fun litLen r1 hLit => by
        dsimp only [lz4LitExt] at hLit; simp only [h15, beq_self_eq_true, ↓reduceIte] at hLit
        exact hlb litLen r1 hLit) (houtLen.symm ▸ hgt) hout⟩

private theorem lz4_decomp_match_facts
    (ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0)
    (hremGe2 : ¬ (2 ^ 64 - (sp1.toNat + litLen.toNat) % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < 2)
    (hne0 : ¬ off16BV (u8At src (sp1 + litLen).toNat) (u8At src (sp1 + litLen + 1#64).toNat) = 0)
    (hleDp : ¬ (dp.toNat + litLen.toNat) % 2 ^ 64 <
      ((u8At src (sp1 + litLen).toNat).toNat + BitVec.toNat (256 : BitVec 64) *
        ((u8At src (sp1 + litLen + 1#64).toNat).toNat % 2 ^ 64)) % 2 ^ 64) :
    ∃ o0B o1B : UInt8,
      Lz4MatchCtx src srcLen dp sp1 litLen
        (off16BV (u8At src (sp1 + litLen).toNat) (u8At src (sp1 + litLen + 1#64).toNat))
        o0B o1B := by
  have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat srcLen.toNat ctx.hsp2Le srcLen.isLt hremGe2
  obtain ⟨o0B, o1B, hr2Cons, ho0Eq, ho1Eq, hoffNat⟩ :=
    lz4_match_off16_decomp sp1 litLen srcLen ctx.1 hrem2
  have hdpLt64 : dp.toNat + litLen.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt ctx.hdp2Le dstCap.isLt
  have hoffNe0 : o0B.toNat + 256 * o1B.toNat ≠ 0 :=
    fun h0 => hne0 (BitVec.eq_of_toNat_eq (by rw [hoffNat]; exact h0))
  have hoffLeDp : o0B.toNat + 256 * o1B.toNat ≤ dp.toNat + litLen.toNat := by
    rw [lz4_off16_raw_mod ho0Eq ho1Eq, Nat.mod_eq_of_lt hdpLt64] at hleDp
    exact Nat.le_of_not_lt hleDp
  have h12 : (sp1 + litLen).toNat = sp1.toNat + litLen.toNat :=
    bv64_add_toNat (Nat.lt_of_le_of_lt ctx.hsp2Le srcLen.isLt)
  have hsp2Add : (sp1 + litLen + 2).toNat = sp1.toNat + litLen.toNat + 2 := by
    rw [bv64_add_toNat (by rw [h12, show (2 : BitVec 64).toNat = 2 from rfl]
                           exact Nat.lt_of_le_of_lt hrem2 srcLen.isLt),
      h12, show (2 : BitVec 64).toNat = 2 from rfl]
  exact ⟨o0B, o1B, hrem2, bv64_add_toNat hdpLt64, hsp2Add, hr2Cons, hoffNat, hoffNe0, hoffLeDp⟩

private theorem lz4_decomp_tok_facts
    (hsrcLe : srcLen.toNat ≤ src.length) (hdpLe : dp.toNat ≤ dstCap.toNat)
    (hdpCur : dp.toNat ≤ dstCur.length) (hspLt : sp.toNat < srcLen.toNat) :
    let srcSlice := src.take srcLen.toNat
    let tokB := srcSlice[sp.toNat]'(by rw [List.length_take_of_le hsrcLe]; exact hspLt)
    srcSlice.drop sp.toNat = tokB :: srcSlice.drop (sp.toNat + 1) ∧
    (2 ^ 64 - dp.toNat + dstCap.toNat) % 2 ^ 64 = dstCap.toNat - dp.toNat ∧
    (dstCur.take dp.toNat).length = dp.toNat ∧
    UInt8.ofBitVec (u8At src sp.toNat) = tokB ∧
    (sp + 1).toNat = sp.toNat + 1 := by
  intro srcSlice tokB
  have htokEq : UInt8.ofBitVec (u8At src sp.toNat) = tokB := by
    dsimp only [u8At]
    rw [FC.ofInt_ofBytes_take1 src _ (Nat.lt_of_lt_of_le hspLt hsrcLe)]
    simp [tokB, srcSlice, List.getElem_take]
  exact ⟨List.drop_eq_getElem_cons ((List.length_take_of_le hsrcLe).symm ▸ hspLt),
    ProofKit.raw_sub64_eq hdpLe dstCap.isLt, List.length_take_of_le hdpCur, htokEq,
    (ProofKit.bv64_step1_bv hspLt).1⟩

private theorem lz4_decomp_match_copy_ih
    (Γ : Env) (Q : BitVec 64 × PUnit → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hCopy : Env.Has Γ "lz4_copy_match" lz4CopyMatchSpec) {spCur mlCur : BitVec 64}
    {J : Cont [i64, i64]}
    (ih : ∀ (ys : BitVec 64 × BitVec 64 × PUnit) (m' : Mem 64),
      srcLen.toNat - ys.1.toNat < srcLen.toNat - sp.toNat →
      (∃ dstCur : List UInt8, ys.1.toNat ≤ srcLen.toNat ∧ ys.2.1.toNat ≤ dstCap.toNat ∧
        dstCur.length = dst.length ∧
        lz4Decode (src.take srcLen.toNat) =
          lz4DecodeLoop (dstCur.take ys.2.1.toNat) ((src.take srcLen.toNat).drop ys.1.toNat) ∧
        (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) m') → J ys m')
    (ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0)
    (mctx : Lz4MatchCtx src srcLen dp sp1 litLen off o0B o1B)
    (hdstFit : dst.length ≤ 2 ^ 64) (hdstLen2 : dstCur2.length = dst.length)
    (hspLt : sp.toNat < srcLen.toNat) (hsp1Ge : sp.toNat + 1 ≤ sp1.toNat)
    (hspC2 : spCur.toNat ≤ srcLen.toNat) (hspCGe : sp1.toNat + litLen.toNat + 2 ≤ spCur.toNat)
    (hmlLe : dp.toNat + litLen.toNat + mlCur.toNat ≤ dstCap.toNat)
    (hpref : dstCur2.take (dp.toNat + litLen.toNat) =
      dstCur.take dp.toNat ++ ((src.take srcLen.toNat).drop sp1.toNat).take litLen.toNat)
    (hmxt : lz4MlExt tokB ((src.take srcLen.toNat).drop (sp1.toNat + litLen.toNat + 2)) =
      some (mlCur.toNat, (src.take srcLen.toNat).drop spCur.toNat))
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3) :
    wp Γ Q X ((lz4DecompCopyBlk dstPtr (dp + litLen) off J).get Member.here (spCur, mlCur, ()))
      ml3 := by
  have hlitLenLe := ctx.hlitLenLe
  rcases ctx with ⟨_, hdstLe, _, _, _, _, houtLen, hr0Cons, hdec, hlitSome⟩
  rcases mctx with ⟨_, hdp2, _, hr2Cons, hoffNat, hoffNe0, hoffLeDp⟩
  have hdpNewDst : (dp + litLen).toNat + mlCur.toNat ≤ dstCur2.length :=
    hdstLen2.symm ▸ hdp2.symm ▸ Nat.le_trans hmlLe hdstLe
  have hoff1 : 1 ≤ off.toNat := hoffNat.symm ▸ Nat.pos_of_ne_zero hoffNe0
  have hoff2 : off.toNat ≤ (dp + litLen).toNat := hdp2.symm ▸ hoffNat.symm ▸ hoffLeDp
  have hspLtCur : sp.toNat < spCur.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self sp.toNat)
      (Nat.le_trans hsp1Ge (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) hspCGe)))
  sym =>
    fsteps
    fcall hCopy
    fsteps
    · tactic => exact Nat.sub_lt_sub_left hspLt hspLtCur
    · tactic =>
        rename_i dstCur3 m3 hlen3 hcp3
        rw [hdp2, hpref, hoffNat] at hcp3
        have hdp3Nat : (dp + litLen + mlCur).toNat = dp.toNat + litLen.toNat + mlCur.toNat := by
          rw [BitVec.toNat_add (dp + litLen) mlCur, hdp2,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmlLe dstCap.isLt)]
        have hstep := lz4DecodeLoop_ml_step (dstCur.take dp.toNat) tokB r0 litLen.toNat _
          o0B o1B _ mlCur.toNat ((src.take srcLen.toNat).drop spCur.toNat) hlitSome
          hlitLenLe hr2Cons ⟨Nat.pos_of_ne_zero hoffNe0, houtLen.symm ▸ hoffLeDp⟩ hmxt
        exact ⟨dstCur3, hspC2, hdp3Nat.symm ▸ hmlLe, hlen3.trans hdstLen2,
          by rw [hdp3Nat, hdec, hr0Cons, hstep, hcp3], by fperm hm⟩

private theorem lz4_decomp_tok_lit_err
    (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (hsrcLe : srcLen.toNat ≤ src.length) (hdpLe : dp.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length) (hdstLen : dstCur.length = dst.length)
    (hspLt : sp.toNat < srcLen.toNat)
    (hdec : lz4Decode (src.take srcLen.toNat) =
      lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat))
    (hmc : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml)
    (hc : (2 ^ 64 - dp.toNat + dstCap.toNat) % 2 ^ 64 <
      (BitVec.setWidth 64 (u8At src sp.toNat) >>> 4).toNat) : Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := by
  let tokB := (src.take srcLen.toNat)[sp.toNat]'(by rw [List.length_take_of_le hsrcLe]; exact hspLt)
  obtain ⟨hr0Cons, hsubRaw, houtLen, htokEq, _⟩ :=
    lz4_decomp_tok_facts hsrcLe hdpLe (hdstLen ▸ Nat.le_trans hdpLe hdstLe) hspLt
  rw [bv64_zext8_shr4, htokEq, hsubRaw] at hc
  exact lz4_decomp_gt_post hQ hdstLen hmc fun out hout => by
    rw [hdec, hr0Cons] at hout
    exact lz4DecodeLoop_lit_ge _ tokB _ dstCap.toNat (tokB.toNat >>> 4)
      (fun litLen r1 hLit => by
        dsimp only [lz4LitExt] at hLit; split at hLit
        · rename_i heq15; rw [show tokB.toNat >>> 4 = 15 by simpa using beq_iff_eq.mp heq15]
          exact lz4ReadExtLen_acc_le hLit
        · cases hLit; exact Nat.le_refl _) (houtLen.symm ▸ hc) hout

private theorem lz4_decomp_lit_short_err
    (hQ : Lz4DecompPost srcPtr dstPtr srcLen dstCap src dst R Q)
    (hsrcLe : srcLen.toNat ≤ src.length) (hsp1Le : sp1.toNat ≤ srcLen.toNat)
    (hdstLen : dstCur.length = dst.length)
    (hr0Cons : (src.take srcLen.toNat).drop sp.toNat = tokB :: r0)
    (hdec : lz4Decode (src.take srcLen.toNat) =
      lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat))
    (hlitSome : lz4LitExt tokB r0 = some (litLen.toNat, (src.take srcLen.toNat).drop sp1.toNat))
    (hmc : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml)
    (hc : (2 ^ 64 - sp1.toNat + srcLen.toNat) % 2 ^ 64 < litLen.toNat) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := by
  rw [ProofKit.raw_sub64_eq hsp1Le srcLen.isLt] at hc
  exact lz4_decomp_none_post hQ hdstLen hmc <| by
    rw [hdec, hr0Cons, lz4DecodeLoop_lit_short _ tokB r0 litLen.toNat _ hlitSome
      (by simp [List.length_drop, List.length_take_of_le hsrcLe]; exact hc)]

private theorem lz4_decomp_lit_copy_step
    (ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen tokB r0)
    (hdstLen2 : dstCur2.length = dst.length) (hliLt : li.toNat < litLen.toNat)
    (hpref2 : dstCur2.take (dp.toNat + li.toNat) =
      dstCur.take dp.toNat ++ ((src.take srcLen.toNat).drop sp1.toNat).take li.toNat) :
    (dstCur2.take (dp + li).toNat ++ Int.toBytes 1 (u8At src (sp1 + li).toNat).toInt ++
        dstCur2.drop ((dp + li).toNat + 1)).take (dp.toNat + (li + 1).toNat) =
      dstCur.take dp.toNat ++ ((src.take srcLen.toNat).drop sp1.toNat).take (li + 1).toNat := by
  have hsp2Le := ctx.hsp2Le; have hdp2Le := ctx.hdp2Le
  rcases ctx with ⟨hsrcLe, hdstLe, _, _, _, hlitLeRem, _, _, _, _⟩
  have hspLt : sp1.toNat + li.toNat < srcLen.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hliLt _) hsp2Le
  have hdpLt : dp.toNat + li.toNat < dstCap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hliLt _) hdp2Le
  have htakeEq (k : Nat) (hk : k ≤ litLen.toNat) :
      ((src.take srcLen.toNat).drop sp1.toNat).take k = (src.drop sp1.toNat).take k := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (Nat.le_trans hk hlitLeRem)]
  have h1 : (li + 1).toNat = li.toNat + 1 := (ProofKit.bv64_step1_bv hliLt).1
  rw [h1, htakeEq (li.toNat + 1) (Nat.succ_le_of_lt hliLt)]
  rw [htakeEq li.toNat (Nat.le_of_lt hliLt)] at hpref2
  exact ProofKit.lit_copy_step_pref (hdstLen2.symm ▸ Nat.lt_of_lt_of_le hdpLt hdstLe)
    (Nat.lt_of_lt_of_le hspLt hsrcLe) (bv64_add_toNat (Nat.lt_trans hspLt srcLen.isLt))
    (bv64_add_toNat (Nat.lt_trans hdpLt dstCap.isLt)) hpref2

private theorem lz4_decomp_lit_not15 {tokBV : BitVec 8} (hspLt : sp.toNat < srcLen.toNat)
    (htokEq : UInt8.ofBitVec tokBV = tokB) (hsp1 : (sp + 1).toNat = sp.toNat + 1)
    (hlitBaseLe : tokB.toNat >>> 4 ≤ dstCap.toNat - dp.toNat)
    (hc : BitVec.setWidth 64 tokBV >>> 4 ≠ 15) :
    sp.toNat + 1 ≤ (sp + 1).toNat ∧ (sp + 1).toNat ≤ srcLen.toNat ∧
    (BitVec.setWidth 64 tokBV >>> 4).toNat ≤ dstCap.toNat - dp.toNat ∧
    lz4LitExt tokB ((src.take srcLen.toNat).drop (sp.toNat + 1)) =
      some ((BitVec.setWidth 64 tokBV >>> 4).toNat, (src.take srcLen.toNat).drop (sp + 1).toNat) :=
by
  have hne15 : tokB.toNat >>> 4 ≠ 15 := fun heq =>
    hc (BitVec.eq_of_toNat_eq (by rw [bv64_zext8_shr4, htokEq]; exact heq))
  refine ⟨Nat.le_of_eq hsp1.symm, hsp1 ▸ hspLt, by rwa [bv64_zext8_shr4, htokEq], ?_⟩
  dsimp only [lz4LitExt]
  rw [ite_eq_right (by simp [beq_false_of_ne hne15]), hsp1, bv64_zext8_shr4, htokEq]

end DecompHelpers

theorem lz4DecompressBlock_wp (Γ : Env)
    (hCopy : Env.Has Γ "lz4_copy_match" lz4CopyMatchSpec) :
    ∀ xs m Q X, lz4DecompressBlockSpec xs m Q X →
      Func.wp Γ lz4_decompress_block_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, dstPtr, dstCap, ⟨⟩⟩ mem Q X
    ⟨src, dst, R, hsrcLe, hsrcFit, hdstLe, hdstFit, hm, hQ⟩
  let srcSlice := src.take srcLen.toNat
  have hsliceLen : srcSlice.length = srcLen.toNat := List.length_take_of_le hsrcLe
  sym =>
    fsteps_nogrp
    · tactic =>
        exact lz4_decomp_none_post hQ rfl hm (by simp [lz4Decode, lz4DecodeLoop, hc])
    · tactic => exact lz4_decomp_err_post hQ rfl hm (fun _ _ ⟨_, hne⟩ => hne hc)
    · ftactic =>
        have hdstCapNe : dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 := hc
        refine wp_loop_inv (ts := [i64, i64])
          (fun (sp, dp, ()) ml => ∃ dstCur : List UInt8,
            sp.toNat ≤ srcLen.toNat ∧ dp.toNat ≤ dstCap.toNat ∧ dstCur.length = dst.length ∧
            lz4Decode srcSlice = lz4DecodeLoop (dstCur.take dp.toNat) (srcSlice.drop sp.toNat) ∧
            (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml)
          (fun (sp, _, ()) _ => srcLen.toNat - sp.toNat)
          (fun _ _ => by
            sym => fsteps; tactic => exact ⟨dst, Nat.zero_le _, Nat.zero_le _, rfl, rfl, hm⟩)
          (fun J (sp, dp, ()) ml ⟨dstCur, hspLe, hdpLe, hdstLen, hdec, hmc⟩ ih => ?_)
        sym =>
          fsteps_nogrp
          · tactic =>
              exact lz4_decomp_none_post hQ hdstLen hmc <| by
                rw [hdec, List.drop_eq_nil_of_le (hsliceLen ▸ hc)]; simp [lz4DecodeLoop]
          · tactic =>
              exact lz4_decomp_tok_lit_err hQ hsrcLe hdpLe hdstLe hdstLen
                (Nat.lt_of_not_le (by assumption)) hdec hmc hc
          · tactic =>
              have hspLt := Nat.lt_of_not_le (by assumption : ¬ srcLen.toNat ≤ sp.toNat)
              let tokB := srcSlice[sp.toNat]'(hsliceLen ▸ hspLt)
              let r0 := srcSlice.drop (sp.toNat + 1)
              obtain ⟨hr0Cons, hsubRaw, houtLen, htokEq, hsp1⟩ :=
                lz4_decomp_tok_facts hsrcLe hdpLe (hdstLen ▸ Nat.le_trans hdpLe hdstLe) hspLt
              have hlitBaseLe : tokB.toNat >>> 4 ≤ dstCap.toNat - dp.toNat := by
                dsimp only [tokB, srcSlice]; rw [bv64_zext8_shr4, htokEq, hsubRaw] at hc
                exact Nat.le_of_not_lt hc
              sym =>
                ftactic =>
                  refine wp_join_group
                    (fun (sp1, litLen, ()) ml2 =>
                      ml2 = ml ∧ sp.toNat + 1 ≤ sp1.toNat ∧ sp1.toNat ≤ srcLen.toNat ∧
                      litLen.toNat ≤ dstCap.toNat - dp.toNat ∧
                      lz4LitExt tokB r0 = some (litLen.toNat, srcSlice.drop sp1.toNat))
                    (fun _ (sp1, litLen, ()) ml2 ⟨rfl, hsp1Ge, hsp1Le, hlitLe, hlitSome⟩ => by
                      let r1 := srcSlice.drop sp1.toNat
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            exact lz4_decomp_lit_short_err hQ hsrcLe hsp1Le hdstLen hr0Cons
                              hdec hlitSome hmc hc
                        · tactic =>
                            have hlitLeRem : litLen.toNat ≤ srcLen.toNat - sp1.toNat := by
                              rw [ProofKit.raw_sub64_eq hsp1Le srcLen.isLt] at hc
                              exact Nat.le_of_not_lt hc
                            have ctx : Lz4LitCtx src dst dstCur srcLen dstCap sp dp sp1 litLen
                                tokB r0 :=
                              ⟨hsrcLe, hdstLe, hdpLe, hsp1Le, hlitLe, hlitLeRem, houtLen, hr0Cons,
                                hdec, hlitSome⟩
                            sym =>
                              ftactic =>
                                refine wp_loop_inv (ts := [i64])
                                  (fun (li, ()) ml3 => ∃ dstCur2 : List UInt8,
                                    dstCur2.length = dst.length ∧ li.toNat ≤ litLen.toNat ∧
                                    dstCur2.take (dp.toNat + li.toNat) =
                                      dstCur.take dp.toNat ++ r1.take li.toNat ∧
                                    (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
                                  (fun (li, ()) _ => litLen.toNat - li.toNat)
                                  (fun _ _ => by
                                    sym => fsteps; tactic =>
                                      exact ⟨dstCur, hdstLen, Nat.zero_le _, by simp, hmc⟩)
                                  (fun _ (li, ()) ml3
                                    ⟨dstCur2, hdstLen2, hliLe, hpref2, hmc2⟩ _ => ?_)
                                sym =>
                                  fsteps
                                  · tactic => exact (ProofKit.bv64_step1_bv hc).2.2.1
                                  · tactic =>
                                      rename_i m_nxt pk pk_h hpk hm_nxt
                                      exact ⟨pk, hpk.trans hdstLen2,
                                        (ProofKit.bv64_step1_bv hc).2.1,
                                        pk_h ▸ lz4_decomp_lit_copy_step ctx hdstLen2 hc hpref2,
                                        by fperm hm_nxt⟩
                                  · tactic =>
                                      exact lz4_decomp_lit_final_post hQ ctx hdstCapNe hdstLen2
                                        hpref2 hliLe (by assumption) hc hmc2
                                  · tactic =>
                                      exact lz4_decomp_rem1_err hQ ctx hdstLen2 hmc2
                                        (by assumption) hc
                                  · tactic =>
                                      exact lz4_decomp_off_err hQ ctx hdstLen2 hmc2 (by assumption)
                                        (fun _ _ _ _ hoffNat => Or.inl <|
                                          hoffNat ▸ congrArg BitVec.toNat hc)
                                  · tactic =>
                                      exact lz4_decomp_off_err hQ ctx hdstLen2 hmc2 (by assumption)
                                        (fun _ _ ho0Eq ho1Eq _ => by
                                          rw [lz4_off16_raw_mod ho0Eq ho1Eq, Nat.mod_eq_of_lt
                                            (Nat.lt_of_le_of_lt ctx.hdp2Le dstCap.isLt)] at hc
                                          exact Or.inr (houtLen.symm ▸ hc))
                                  · tactic =>
                                      exact lz4_decomp_ml_err hQ ctx hdstLen2 htokEq hmc2
                                        (by assumption) hc
                                  · tactic =>
                                      have hpref := ProofKit.nat_eq_of_le_not_lt hliLe ‹_› ▸ hpref2
                                      obtain ⟨_, _, mctx⟩ :=
                                        lz4_decomp_match_facts ctx ‹_› ‹_› ‹_›
                                      obtain ⟨h15ml, hmlBaseLe, herrNone, herrGe⟩ :=
                                        lz4_decomp_ml15_facts hQ ctx mctx hdstLen2 htokEq hmc2
                                          hc ‹_›
                                      exact lz4_decomp_ext_loop_wp Γ Q X 19 (dp + litLen)
                                        (sp1 + litLen + 2)
                                        ((BitVec.setWidth 64 (u8At src sp.toNat) &&& 15) + 4)
                                        (srcSlice.drop (sp1.toNat + litLen.toNat + 2)) J
                                        (by fperm hmc2) hsrcLe hsrcFit (mctx.2.1 ▸ ctx.hdp2Le)
                                        (mctx.2.2.1 ▸ mctx.1) (by rw [hc]; decide)
                                        (mctx.2.1 ▸ hmlBaseLe) (by rw [mctx.2.2.1]) herrNone
                                        (fun lb hlb hgt => herrGe lb hlb (mctx.2.1 ▸ hgt))
                                        (fun (spCur, mlCur) hspC1 hspC2 hmlC hmM => by
                                          apply (by assumption : ∀ xs m', _ → J xs m')
                                          dsimp only at hspC1 hspC2 hmlC hmM
                                          exact lz4_decomp_match_copy_ih Γ Q X hCopy ih ctx mctx
                                            hdstFit hdstLen2 hspLt hsp1Ge hspC2
                                            (mctx.2.2.1 ▸ hspC1) (mctx.2.1 ▸ hmlC) hpref
                                            (by dsimp only [lz4MlExt]
                                                rw [ite_eq_left (by rw [h15ml]; decide), h15ml]
                                                exact hmM) hmc2)
                                  · tactic =>
                                      have hpref := ProofKit.nat_eq_of_le_not_lt hliLe ‹_› ▸ hpref2
                                      obtain ⟨_, _, mctx⟩ :=
                                        lz4_decomp_match_facts ctx ‹_› ‹_› ‹_›
                                      obtain ⟨hmlLe, hmxt⟩ := lz4_decomp_ml_short_facts ctx htokEq
                                        hc ‹_› mctx.2.2.1
                                      exact lz4_decomp_match_copy_ih Γ Q X hCopy ih ctx mctx
                                        hdstFit hdstLen2 hspLt hsp1Ge (mctx.2.2.1 ▸ mctx.1)
                                        (mctx.2.2.1 ▸ Nat.le_refl _) hmlLe hpref hmxt hmc2)
                    (fun B hB => ?_)
                  sym =>
                    fsteps
                    · tactic =>
                        obtain ⟨h15, hmlInit, herrN, herrG⟩ :=
                          lz4_decomp_lit15_err hQ hdstLen houtLen hr0Cons htokEq hdec hmc hc
                        exact lz4_decomp_ext_loop_wp Γ Q X 15 dp (sp + 1)
                          (BitVec.setWidth 64 (u8At src sp.toNat) >>> 4) r0 B (by fperm hmc)
                          hsrcLe hsrcFit hdpLe (hsp1 ▸ hspLt) hmlInit (h15 ▸ hlitBaseLe)
                          (by rw [hsp1]) herrN herrG
                          (fun p hsp1Ge hsp1Le hlitLe hlitSome => hB _ _ ⟨rfl, hsp1 ▸ hsp1Ge,
                            hsp1Le, le_sub_of_add_le' hlitLe, by
                              rw [ite_eq_left (by rw [h15]; decide)]; exact hlitSome⟩)
                    · tactic =>
                        exact ⟨rfl, lz4_decomp_lit_not15 hspLt htokEq hsp1 hlitBaseLe hc⟩

end

end LeanQbe.T.Examples.Codecs

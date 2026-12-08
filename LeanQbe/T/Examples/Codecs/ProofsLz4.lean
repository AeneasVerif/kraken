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
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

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

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

@[expose] public section

/-- WP spec for `lz4_write_ext(dst, pos, n)`. -/
def lz4WriteExtSpec : Spec [i64, i64, i64] [i64]
  | (dstPtr, pos, n, ()), m, Q, _ =>
    ∃ (dst : List UInt8) (R : Mem 64 → Prop),
      pos.toNat + (lz4WriteExtLen n.toNat).length ≤ dst.length ∧
      dst.length ≤ 2 ^ 64 ∧
      pos.toNat + (lz4WriteExtLen n.toNat).length < 2 ^ 64 ∧
      (bytes dstPtr dst ⋆ R) m ∧
      (∀ (dst' : List UInt8) (m' : Mem 64),
        dst'.length = dst.length →
        dst'.take (pos.toNat + (lz4WriteExtLen n.toNat).length) =
          dst.take pos.toNat ++ lz4WriteExtLen n.toNat →
        (bytes dstPtr dst' ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 (lz4WriteExtLen n.toNat).length, ()) m')

/-- WP spec for `lz4_emit_final(src, anchor, rem_len, dst, out_pos)`. -/
def lz4EmitFinalSpec : Spec [i64, i64, i64, i64, i64] [i64]
  | (srcPtr, anchor, remLen, dstPtr, outPos, ()), m, Q, _ =>
    ∃ (src dst : List UInt8) (R : Mem 64 → Prop),
      anchor.toNat + remLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧
      let lits := (src.drop anchor.toNat).take remLen.toNat
      outPos.toNat + (lz4EncodeSeq lits none).length ≤ dst.length ∧
      dst.length ≤ 2 ^ 64 ∧
      outPos.toNat + (lz4EncodeSeq lits none).length < 2 ^ 64 ∧
      (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R) m ∧
      (∀ (dst' : List UInt8) (m' : Mem 64),
        dst'.length = dst.length →
        dst'.take (outPos.toNat + (lz4EncodeSeq lits none).length) =
          dst.take outPos.toNat ++ lz4EncodeSeq lits none →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' →
        Q (outPos + BitVec.ofNat 64 (lz4EncodeSeq lits none).length, ()) m')

/-- WP spec for `lz4_copy_match(dst, dp, off, ml)`. -/
def lz4CopyMatchSpec : Spec [i64, i64, i64, i64] []
  | (dstPtr, dp, off, ml, ()), m, Q, _ =>
    ∃ (dst : List UInt8) (R : Mem 64 → Prop),
      1 ≤ off.toNat ∧ off.toNat ≤ dp.toNat ∧
      dp.toNat + ml.toNat ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧
      (bytes dstPtr dst ⋆ R) m ∧
      (∀ (dst' : List UInt8) (m' : Mem 64),
        dst'.length = dst.length →
        dst'.take (dp.toNat + ml.toNat) = lz4CopyMatch (dst.take dp.toNat) off.toNat ml.toNat →
        (bytes dstPtr dst' ⋆ R) m' →
        Q () m')

/-- WP spec for `lz4_decompress_block(src, src_len, dst, dst_cap)`. -/
def lz4DecompressBlockSpec : Spec [i64, i64, i64, i64] [i64]
  | (srcPtr, srcLen, dstPtr, dstCap, ()), m, Q, _ =>
    ∃ (src dst : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧
      dstCap.toNat ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧
      (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R) m ∧
      (∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64),
        dst'.length = dst.length →
        (match lz4Decode (src.take srcLen.toNat) with
        | some out =>
          if out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 then
            rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
          else
            rc = 0xFFFFFFFFFFFFFFFF#64
        | none => rc = 0xFFFFFFFFFFFFFFFF#64) →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' →
        Q (rc, ()) m')

/-- WP spec for `lz4_compress_block(src, src_len, dst, dst_cap, work, work_len)`. -/
def lz4CompressBlockSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]
  | (srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, ()), m, Q, _ =>
    ∃ (src dst wb : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ 0x7E000000 ∧
      srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧
      lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat ∧
      dstCap.toNat ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧
      workLen.toNat ≤ wb.length ∧ wb.length ≤ 2 ^ 64 ∧
      (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ bytes workPtr wb ⋆ R) m ∧
      (∀ (outLen : BitVec 64) (dst' wb' : List UInt8) (m' : Mem 64),
        dst'.length = dst.length →
        wb'.length = wb.length →
        outLen.toNat ≤ lz4MaxCompressedSize srcLen.toNat →
        Lz4Encodes [] (src.take srcLen.toNat) (dst'.take outLen.toNat) →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ bytes workPtr wb' ⋆ R) m' →
        Q (outLen, ()) m')

end

public section

private theorem take_add1_splice (xs : List UInt8) (k : Nat) (b : UInt8) (hk : k ≤ xs.length) :
    (xs.take k ++ [b] ++ xs.drop (k + 1)).take (k + 1) = xs.take k ++ [b] := by
  have h1 : (xs.take k ++ [b]).length = k + 1 := by
    simp [List.length_take_of_le hk]
  exact List.take_left' h1

private theorem toBytes1_bv8 (x : BitVec 8) :
    Int.toBytes 1 x.toInt = [UInt8.ofBitVec x] := by
  have hx : x.toNat < 256 := x.isLt
  have hmod : (x.toInt % 256).toNat = x.toNat := by
    simp only [BitVec.toInt_eq_msb_cond]
    split <;> omega
  simp only [Int.toBytes, Int.take, show (2 : Int) ^ 8 = 256 by decide, hmod]
  exact congrArg (· :: []) (UInt8.toNat_inj.mp (by simp))

private theorem u8_setWidth_toBytes (x : BitVec 64) :
    Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofNat (x.toNat % 256)] := by
  have h1 : (BitVec.setWidth 8 x : BitVec 8) = BitVec.ofNat 8 (x.toNat % 256) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  rw [h1, toBytes1_bv8]
  rfl

private theorem u8_lit255_toBytes : Int.toBytes 1 (255#8).toInt = [255] := by
  rw [toBytes1_bv8]
  rfl

private theorem u8_ofInt_toBytes_byte (b : UInt8) :
    Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes [b])).toInt = [b] := by
  rw [FC.ofInt_ofBytes_singleton, toBytes1_bv8]

theorem lz4WriteExt_wp (Γ : Env) :
    ∀ xs m Q X, lz4WriteExtSpec xs m Q X → Func.wp Γ lz4_write_ext_body xs m Q X := by
  rintro ⟨dstPtr, pos, n, ⟨⟩⟩ mem Q X ⟨dst, R, hle, hfit, h64, hm, hQ⟩
  unfold Func.wp lz4_write_ext_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (p, rem, ()) ml => ∃ dstCur : List UInt8,
          dstCur.length = dst.length ∧
          pos.toNat ≤ p.toNat ∧
          p.toNat + (lz4WriteExtLen rem.toNat).length =
            pos.toNat + (lz4WriteExtLen n.toNat).length ∧
          dstCur.take p.toNat ++ lz4WriteExtLen rem.toNat =
            dst.take pos.toNat ++ lz4WriteExtLen n.toNat ∧
          (bytes dstPtr dstCur ⋆ R) ml)
        (fun (_, rem, ()) _ => rem.toNat)
        (fun J hJ => ?_)
        (fun J (p, rem, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨dst, rfl, Nat.le_refl _, rfl, rfl, hm⟩
      · rcases hi with ⟨dstCur, hlen, hpos, hsum, hpref, hmc⟩
        have hrem_len := lz4WriteExtLen_len rem.toNat
        have hp_lt : p.toNat < dstCur.length := by omega
        have hp_lt64 : p.toNat + 1 < 2 ^ 64 := by omega
        have hc255 : (255 : BitVec 64).toNat = 255 := rfl
        have h1_bv : (1 : BitVec 64).toNat = 1 := rfl
        sym =>
          fsteps
          · tactic =>
              have hge : 255 ≤ rem.toNat := by simpa [hc255] using hc
              have hrem : (rem - 255).toNat = rem.toNat - 255 :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa [hc255] using hge))
              omega
          · tactic =>
              have hge : 255 ≤ rem.toNat := by simpa [hc255] using hc
              have h1 : (p + 1).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add, h1_bv, Nat.mod_eq_of_lt hp_lt64]
              have hrem : (rem - 255).toNat = rem.toNat - 255 :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa [hc255] using hge))
              have hunf : lz4WriteExtLen rem.toNat =
                  255 :: lz4WriteExtLen (rem.toNat - 255) := by
                conv => lhs; unfold lz4WriteExtLen
                have hnot : ¬ (rem.toNat < 255) := by omega
                simp [hnot]
              rename_i m_nxt pk pk_h hpk hm_nxt
              refine ⟨pk, by rw [hpk, hlen], by omega, ?_, ?_, hm_nxt⟩
              · rw [h1, hrem]
                have hlen_unf := congrArg List.length hunf
                simp only [List.length_cons] at hlen_unf
                omega
              · rw [h1, hrem, pk_h, u8_lit255_toBytes,
                  take_add1_splice dstCur p.toNat 255 (by omega), List.append_assoc,
                  List.singleton_append, ← hunf]
                exact hpref
          · tactic =>
              have hlt : rem.toNat < 255 := by simpa [hc255] using hc
              have hunf : lz4WriteExtLen rem.toNat = [UInt8.ofNat rem.toNat] := by
                conv => lhs; unfold lz4WriteExtLen
                simp [hlt]
              have h1 : (p + 1).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add, h1_bv, Nat.mod_eq_of_lt hp_lt64]
              have hlenEnd : p.toNat + 1 = pos.toNat + (lz4WriteExtLen n.toNat).length := by
                rw [hunf, List.length_singleton] at hsum
                exact hsum
              have hposEq : p + 1 = pos + BitVec.ofNat 64 (lz4WriteExtLen n.toNat).length := by
                apply BitVec.eq_of_toNat_eq
                rw [h1, hlenEnd, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              rename_i m_nxt pk pk_h hpk hm_nxt
              have htakeEnd : pk.take (pos.toNat + (lz4WriteExtLen n.toNat).length) =
                  dst.take pos.toNat ++ lz4WriteExtLen n.toNat := by
                rw [← hlenEnd, pk_h, u8_setWidth_toBytes,
                  show rem.toNat % 256 = rem.toNat from Nat.mod_eq_of_lt (by omega),
                  take_add1_splice dstCur p.toNat (UInt8.ofNat rem.toNat) (by omega), ← hunf]
                exact hpref
              rw [hposEq]
              exact hQ pk m_nxt (by rw [hpk, hlen]) htakeEnd hm_nxt

private theorem lz4EncodeSeq_none_hdr (lits : List UInt8) :
    lz4EncodeSeq lits none =
      ([UInt8.ofNat (min lits.length 15 <<< 4)] ++
        (if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else [])) ++ lits := by
  simp [lz4EncodeSeq]

theorem lz4EmitFinal_wp (Γ : Env)
    (hExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec) :
    ∀ xs m Q X, lz4EmitFinalSpec xs m Q X → Func.wp Γ lz4_emit_final_body xs m Q X := by
  rintro ⟨srcPtr, anchor, remLen, dstPtr, outPos, ⟨⟩⟩ mem Q X
    ⟨src, dst, R, hanc, hsrcFit, houtLe, hdstFit, hout64, hm, hQ⟩
  unfold Func.wp lz4_emit_final_body
  let lits := (src.drop anchor.toNat).take remLen.toNat
  change outPos.toNat + (lz4EncodeSeq lits none).length ≤ dst.length at houtLe
  change outPos.toNat + (lz4EncodeSeq lits none).length < 2 ^ 64 at hout64
  change ∀ (dst' : List UInt8) (m' : Mem 64),
      dst'.length = dst.length →
      dst'.take (outPos.toNat + (lz4EncodeSeq lits none).length) =
        dst.take outPos.toNat ++ lz4EncodeSeq lits none →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' →
      Q (outPos + BitVec.ofNat 64 (lz4EncodeSeq lits none).length, ()) m' at hQ
  have hlitsLen : lits.length = remLen.toNat :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  let hdr := [UInt8.ofNat (min lits.length 15 <<< 4)] ++
    (if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else [])
  have hSeqSplit : lz4EncodeSeq lits none = hdr ++ lits := lz4EncodeSeq_none_hdr lits
  have hHdrLen : hdr.length + remLen.toNat = (lz4EncodeSeq lits none).length := by
    rw [hSeqSplit]
    have hl := List.length_append (as := hdr) (bs := lits)
    rw [hl, hlitsLen]
  have hHdr1 : 1 ≤ hdr.length := by
    change 1 ≤ ([UInt8.ofNat (min lits.length 15 <<< 4)] ++
      (if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else [])).length
    rw [List.length_append, List.length_singleton]
    omega
  have houtLt : outPos.toNat < dst.length := by omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group
        (fun (tokLit, ()) ml => ml = mem ∧
          tokLit = BitVec.ofNat 64 (min remLen.toNat 15))
        (fun B (tokLit, ()) ml ⟨hml, htokLit⟩ => by
          subst hml htokLit
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group
                (fun (pCur, ()) ml2 => ∃ dstHdr : List UInt8,
                  dstHdr.length = dst.length ∧
                  pCur = outPos + BitVec.ofNat 64 hdr.length ∧
                  dstHdr.take pCur.toNat = dst.take outPos.toNat ++ hdr ∧
                  (bytes srcPtr src ⋆ bytes dstPtr dstHdr ⋆ R) ml2)
                (fun B2 (pCur, ()) ml2 ⟨dstHdr, hdhLen, hpCur, hdhTake, hm2⟩ => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv (ts := [i64])
                        (fun (i, ()) ml3 => ∃ dstCur : List UInt8,
                          dstCur.length = dst.length ∧
                          i.toNat ≤ remLen.toNat ∧
                          dstCur.take (pCur.toNat + i.toNat) =
                            dst.take outPos.toNat ++ hdr ++ lits.take i.toNat ∧
                          (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml3)
                        (fun (i, ()) _ => remLen.toNat - i.toNat)
                        (fun J hJ => ?_)
                        (fun J (i, ()) ml3 hi ih => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            exact ⟨dstHdr, hdhLen, Nat.zero_le _, by simpa using hdhTake, hm2⟩
                      · rcases hi with ⟨dstCur, hlen, hiLe, hpref, hmc⟩
                        have hpNat : pCur.toNat = outPos.toNat + hdr.length := by
                          rw [hpCur, BitVec.toNat_add, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        sym =>
                          fsteps
                          · tactic =>
                              have hilt : i.toNat < remLen.toNat := hc
                              have h1 : (i + 1).toNat = i.toNat + 1 := by
                                rw [BitVec.toNat_add,
                                  show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              omega
                          · tactic =>
                              have hilt : i.toNat < remLen.toNat := hc
                              have hsrcLt : anchor.toNat + i.toNat < src.length := by omega
                              have hdstLt : pCur.toNat + i.toNat < dstCur.length := by omega
                              have h1 : (i + 1).toNat = i.toNat + 1 := by
                                rw [BitVec.toNat_add,
                                  show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              rename_i m_nxt pk pk_h hpk hm_nxt
                              have hpCurI : (pCur + i).toNat = pCur.toNat + i.toNat := by
                                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                              refine ⟨pk, by rw [hpk, hlen], by omega, ?_,
                                 by framecalc using hm_nxt⟩
                              rw [h1, ← Nat.add_assoc, pk_h, hpCurI, toBytes1_bv8,
                                take_add1_splice dstCur (pCur.toNat + i.toNat) _ (by omega),
                                hpref]
                              have hlitsSucc : lits.take (i.toNat + 1) =
                                  lits.take i.toNat ++
                                    [src[anchor.toNat + i.toNat]'hsrcLt] := by
                                dsimp only [lits]
                                rw [List.take_take, Nat.min_eq_left (by omega),
                                  List.take_take, Nat.min_eq_left (by omega)]
                                have hdropLt : i.toNat < (src.drop anchor.toNat).length := by
                                  simp [List.length_drop]; omega
                                rw [List.take_add_one, List.getElem?_eq_getElem hdropLt,
                                  Option.toList_some, List.getElem_drop]
                              have hancI : (anchor + i).toNat = anchor.toNat + i.toNat := by
                                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                              have hbyte :
                                  UInt8.ofBitVec (BitVec.ofInt 8 (Int.ofBytes
                                    ((src.drop (anchor + i).toNat).take 1))) =
                                    src[anchor.toNat + i.toNat]'hsrcLt := by
                                rw [hancI, FC.ofInt_ofBytes_take1 src _ hsrcLt]
                              change dst.take outPos.toNat ++ hdr ++ lits.take i.toNat ++
                                  [UInt8.ofBitVec (BitVec.ofInt 8 (Int.ofBytes
                                    ((src.drop (anchor + i).toNat).take 1)))] =
                                  dst.take outPos.toNat ++ hdr ++ lits.take (i.toNat + 1)
                              rw [hbyte, hlitsSucc, List.append_assoc]
                          · tactic =>
                              have hieq : i.toNat = remLen.toNat := by bv_omega
                              have hposEnd : pCur + remLen =
                                  outPos + BitVec.ofNat 64 (lz4EncodeSeq lits none).length := by
                                apply BitVec.eq_of_toNat_eq
                                rw [BitVec.toNat_add, BitVec.toNat_add, hpNat,
                                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                omega
                              have htakeEnd : dstCur.take
                                  (outPos.toNat + (lz4EncodeSeq lits none).length) =
                                  dst.take outPos.toNat ++ lz4EncodeSeq lits none := by
                                rw [← hHdrLen, ← Nat.add_assoc, ← hpNat, ← hieq, hpref, hieq,
                                  ← hlitsLen, List.take_length, hSeqSplit, List.append_assoc]
                              rw [hposEnd]
                              exact hQ dstCur ml3 hlen htakeEnd hmc)
                (fun B2 hB2 => ?_)
              sym =>
                fsteps
                · tactic =>
                    have h15 : 15 ≤ remLen.toNat := by bv_omega
                    have hhdrEq : hdr = [UInt8.ofNat (min lits.length 15 <<< 4)] ++
                        lz4WriteExtLen (remLen.toNat - 15) := by
                      simp [hdr, hlitsLen, h15]
                    have hhdr1 :
                        hdr.length = 1 + (lz4WriteExtLen (remLen.toNat - 15)).length := by
                      rw [hhdrEq, List.length_append, List.length_singleton]
                    have ho1 : (outPos + 1).toNat = outPos.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have hr15Nat : (remLen - 15).toNat = remLen.toNat - 15 := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using h15))]
                      rfl
                    have hextLen : (outPos + 1).toNat +
                        (lz4WriteExtLen (remLen - 15).toNat).length ≤ dst.length := by
                      rw [hr15Nat]; omega
                    have htokShl :
                        ((BitVec.ofNat 64 (min remLen.toNat 15) <<< 4).toNat % 256) =
                          min lits.length 15 <<< 4 := by
                      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega), hlitsLen]
                    rename_i m_nxt pk pk_h hpk hm_nxt
                    sym =>
                      fcall hExt
                      fsteps
                      tactic =>
                        rename_i dst2 m2 hlen2 htake2
                        have hpEq : outPos + 1 + BitVec.ofNat 64
                              (lz4WriteExtLen (remLen - 15).toNat).length =
                            outPos + BitVec.ofNat 64 hdr.length := by
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_add _ (BitVec.ofNat 64 _), ho1, BitVec.toNat_add,
                            BitVec.toNat_ofNat, BitVec.toNat_ofNat, hr15Nat,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                            Nat.mod_eq_of_lt (by omega)]
                          omega
                        have htakeEq : dst2.take (outPos + BitVec.ofNat 64 hdr.length).toNat =
                            dst.take outPos.toNat ++ hdr := by
                          have hnat : (outPos + BitVec.ofNat 64 hdr.length).toNat =
                              (outPos + 1).toNat +
                                (lz4WriteExtLen (remLen - 15).toNat).length := by
                            rw [← hpEq, BitVec.toNat_add _ (BitVec.ofNat 64 _),
                              BitVec.toNat_ofNat, hr15Nat,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                          rw [hnat, htake2, ho1, pk_h, u8_setWidth_toBytes, htokShl,
                            take_add1_splice dst outPos.toNat _ (by omega), List.append_assoc,
                            hr15Nat, ← hhdrEq]
                        rw [← hpEq] at htakeEq
                        exact ⟨dst2, by rw [hlen2, hpk], hpEq, htakeEq,
                          by framecalc using hm⟩
                · tactic =>
                    have hlt15 : remLen.toNat < 15 := by bv_omega
                    have hhdrEq : hdr = [UInt8.ofNat (min lits.length 15 <<< 4)] := by
                      simp [hdr, hlitsLen, show ¬ (15 ≤ remLen.toNat) by omega]
                    have hhdr1 : hdr.length = 1 := by rw [hhdrEq, List.length_singleton]
                    have htokShl :
                        ((BitVec.ofNat 64 (min remLen.toNat 15) <<< 4).toNat % 256) =
                          min lits.length 15 <<< 4 := by
                      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega), hlitsLen]
                    rename_i m_nxt pk pk_h hpk hm_nxt
                    refine ⟨pk, by rw [hpk], ?_, ?_, by framecalc using hm_nxt⟩
                    · rw [hhdr1]; rfl
                    · rw [show (outPos + 1).toNat = outPos.toNat + 1 by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)],
                        pk_h, u8_setWidth_toBytes, htokShl,
                        take_add1_splice dst outPos.toNat _ (by omega), ← hhdrEq])
        (fun B hB => ?_)
      sym =>
        fsteps
        · tactic =>
            refine ⟨rfl, ?_⟩
            have hge : 15 ≤ remLen.toNat := hc
            simp [Nat.min_eq_right hge]
        · tactic =>
            refine ⟨rfl, ?_⟩
            have hlt : remLen.toNat < 15 := by bv_omega
            simp [Nat.min_eq_left (Nat.le_of_lt hlt)]

private theorem lz4CopyMatch_step_one (out : List UInt8) (off k : Nat) :
    lz4CopyMatch out off (k + 1) =
      let mid := lz4CopyMatch out off k
      mid ++ [mid.getD (mid.length - off) 0] := by
  induction k generalizing out with
  | zero => rfl
  | succ k ih =>
    conv => lhs; simp only [lz4CopyMatch]
    exact ih (out ++ [out.getD (out.length - off) 0])

theorem lz4CopyMatch_wp (Γ : Env) :
    ∀ xs m Q X, lz4CopyMatchSpec xs m Q X → Func.wp Γ lz4_copy_match_body xs m Q X := by
  rintro ⟨dstPtr, dp, off, ml, ⟨⟩⟩ mem Q X ⟨dst, R, hoff1, hoff2, hle, hfit, hm, hQ⟩
  unfold Func.wp lz4_copy_match_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (k, ()) memL => ∃ dstCur : List UInt8,
          dstCur.length = dst.length ∧
          k.toNat ≤ ml.toNat ∧
          dstCur.take (dp.toNat + k.toNat) = lz4CopyMatch (dst.take dp.toNat) off.toNat k.toNat ∧
          (bytes dstPtr dstCur ⋆ R) memL)
        (fun (k, ()) _ => ml.toNat - k.toNat)
        (fun J hJ => ?_)
        (fun J (k, ()) memL hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨dst, rfl, Nat.zero_le _, by simp [lz4CopyMatch], hm⟩
      · rcases hi with ⟨dstCur, hlen, hkLe, hpref, hmc⟩
        sym =>
          fsteps
          · tactic =>
              have hkLt : k.toNat < ml.toNat := hc
              have h1 : (k + 1).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              omega
          · tactic =>
              have hkLt : k.toNat < ml.toNat := hc
              have h1 : (k + 1).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hdpk : (dp + k).toNat = dp.toNat + k.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              have haddr : (dp + k - off).toNat = dp.toNat + k.toNat - off.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hdpk]; omega)), hdpk]
              have hsrcLt : (dp + k - off).toNat < dstCur.length := by omega
              rename_i m_nxt pk pk_h hpk hm_nxt
              refine ⟨pk, by rw [hpk, hlen], by omega, ?_, hm_nxt⟩
              rw [h1, ← Nat.add_assoc, pk_h, toBytes1_bv8, hdpk,
                take_add1_splice dstCur (dp.toNat + k.toNat) _ (by omega), hpref,
                lz4CopyMatch_step_one]
              have hmidLen : (lz4CopyMatch (dst.take dp.toNat) off.toNat k.toNat).length =
                  dp.toNat + k.toNat := by
                rw [lz4CopyMatch_length, List.length_take_of_le (by omega)]
              have hbyteEq :
                  UInt8.ofBitVec
                    (BitVec.ofInt 8 (Int.ofBytes ((dstCur.drop (dp + k - off).toNat).take 1))) =
                  (lz4CopyMatch (dst.take dp.toNat) off.toNat k.toNat).getD
                    ((lz4CopyMatch (dst.take dp.toNat) off.toNat k.toNat).length - off.toNat)
                      0 := by
                have hprefTake : dstCur.take (dp.toNat + k.toNat) =
                    (lz4CopyMatch (dst.take dp.toNat) off.toNat k.toNat).take
                      (dp.toNat + k.toNat) := by
                  rw [hpref, ← hmidLen, List.take_length]
                rw [FC.ofInt_ofBytes_take1 dstCur _ hsrcLt]
                change dstCur[(dp + k - off).toNat]'hsrcLt = _
                rw [← list_getD_eq_getElem dstCur 0 hsrcLt, hmidLen, haddr,
                  ← list_getD_of_take_eq 0 hprefTake (by omega)]
              rw [hbyteEq]
          · tactic =>
              have hkeq : k.toNat = ml.toNat := by bv_omega
              rw [hkeq] at hpref
              exact hQ dstCur memL hlen hpref hmc

private theorem lz4ReadExtLen_len_lt {acc : Nat} {xs rest : List UInt8} {n : Nat}
    (h : lz4ReadExtLen acc xs = some (n, rest)) : rest.length < xs.length := by
  induction xs generalizing acc with
  | nil => simp [lz4ReadExtLen] at h
  | cons b tl ih =>
    simp only [lz4ReadExtLen] at h
    split at h
    · have := ih h; simp only [List.length_cons]; omega
    · cases h; simp

private theorem lz4ReadExtLen_acc_le {acc n : Nat} {xs rest : List UInt8}
    (h : lz4ReadExtLen acc xs = some (n, rest)) : acc ≤ n := by
  induction xs generalizing acc with
  | nil => simp [lz4ReadExtLen] at h
  | cons b tl ih =>
    simp only [lz4ReadExtLen] at h
    split at h
    · have := ih h; omega
    · cases h; omega

private theorem lz4ReadExtLen_cons (acc : Nat) (b : UInt8) (tl : List UInt8) :
    lz4ReadExtLen acc (b :: tl) =
      if b.toNat = 255 then lz4ReadExtLen (acc + 255) tl else some (acc + b.toNat, tl) := by
  simp only [lz4ReadExtLen]
  by_cases h : b.toNat = 255
  · have hb : b == 255 := beq_iff_eq.mpr (UInt8.toNat_inj.mp h)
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
      unfold lz4DecodeLoop at h
      dsimp only at h
      cases hLit : (if (tok.toNat >>> 4 == 15) = true then
          lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) with
      | none => rw [hLit] at h; cases h
      | some p1 =>
        rcases p1 with ⟨litLen, r1⟩
        rw [hLit] at h
        dsimp only at h
        split at h
        · cases h
        · cases hR2 : r1.drop litLen with
          | nil =>
            rw [hR2] at h; cases h
            simp only [List.length_append]
            omega
          | cons o0 r2' =>
            cases r2' with
            | nil => rw [hR2] at h; cases h
            | cons o1 r3 =>
              rw [hR2] at h
              dsimp only at h
              split at h
              · cases h
              · cases hMl : (if ((tok.toNat &&& 0xF) == 15) = true then
                    lz4ReadExtLen ((tok.toNat &&& 0xF) + 4) r3 else
                    some ((tok.toNat &&& 0xF) + 4, r3)) with
                | none => rw [hMl] at h; cases h
                | some p2 =>
                  rcases p2 with ⟨ml, r4⟩
                  rw [hMl] at h
                  dsimp only at h
                  have hr1 : r1.length ≤ r0.length := by
                    split at hLit
                    · exact Nat.le_of_lt (lz4ReadExtLen_len_lt hLit)
                    · cases hLit; exact Nat.le_refl _
                  have hr4 : r4.length ≤ r3.length := by
                    split at hMl
                    · exact Nat.le_of_lt (lz4ReadExtLen_len_lt hMl)
                    · cases hMl; exact Nat.le_refl _
                  have hr2 : (o0 :: o1 :: r3).length = r1.length - litLen := by
                    rw [← hR2, List.length_drop]
                  have hlt : r4.length < (tok :: r0).length := by
                    simp only [List.length_cons] at hr2 ⊢
                    omega
                  have hsub := ih r4.length (hlen ▸ hlt) _ r4 h rfl
                  rw [lz4CopyMatch_length, List.length_append] at hsub
                  omega

private theorem raw_sub_mod {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by omega

private theorem lz4DecodeLoop_lit_ge (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (cap : Nat) (litLow : Nat)
    (hle : ∀ litLen r1,
      (if (tok.toNat >>> 4 == 15) = true then
        lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) = some (litLen, r1) →
      litLow ≤ litLen)
    (hgt : cap - out.length < litLow)
    {out' : List UInt8} (h : lz4DecodeLoop out (tok :: r0) = some out') :
    cap < out'.length := by
  unfold lz4DecodeLoop at h
  dsimp only at h
  split at h
  · cases h
  · rename_i litLen r1 hLit
    have hlow := hle litLen r1 hLit
    split at h
    · cases h
    · rename_i hlen
      have hout1_len : (out ++ r1.take litLen).length = out.length + litLen := by
        rw [List.length_append, List.length_take_of_le (by omega)]
      split at h
      · cases h; omega
      · cases h
      · rename_i o0 o1 r3 _
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i ml r4 _
            have hle_out := lz4DecodeLoop_out_le _ r4 out' h
            rw [lz4CopyMatch_length, hout1_len] at hle_out
            omega

private theorem lz4DecodeLoop_lit_none (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (hext : (if (tok.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) = none) :
    lz4DecodeLoop out (tok :: r0) = none := by
  unfold lz4DecodeLoop; dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1

private theorem lz4DecodeLoop_lit_short (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8)
    (hext : (if (tok.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) = some (litLen, r1))
    (hshort : r1.length < litLen) :
    lz4DecodeLoop out (tok :: r0) = none := by
  unfold lz4DecodeLoop; dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1
  simp [hshort]

private theorem lz4DecodeLoop_rem_nil (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8)
    (hext : (if (tok.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) = some (litLen, r1))
    (hlen : litLen ≤ r1.length) (hr2 : r1.drop litLen = []) :
    lz4DecodeLoop out (tok :: r0) = some (out ++ r1.take litLen) := by
  unfold lz4DecodeLoop; dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1
  simp only [show ¬ (r1.length < litLen) by omega, ↓reduceIte]
  split <;> rename_i h2 <;> rw [hr2] at h2 <;> cases h2

private theorem lz4DecodeLoop_rem_one (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (o0 : UInt8)
    (hext : (if (tok.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) = some (litLen, r1))
    (hlen : litLen ≤ r1.length) (hr2 : r1.drop litLen = [o0]) :
    lz4DecodeLoop out (tok :: r0) = none := by
  unfold lz4DecodeLoop; dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1
  simp only [show ¬ (r1.length < litLen) by omega, ↓reduceIte]
  split <;> rename_i h2 <;> rw [hr2] at h2 <;> cases h2

private theorem lz4DecodeLoop_off_err (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (o0 o1 : UInt8) (r3 : List UInt8)
    (hext : (if (tok.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) = some (litLen, r1))
    (hlen : litLen ≤ r1.length) (hr2 : r1.drop litLen = o0 :: o1 :: r3)
    (herr : o0.toNat + 256 * o1.toNat = 0 ∨
      out.length + litLen < o0.toNat + 256 * o1.toNat) :
    lz4DecodeLoop out (tok :: r0) = none := by
  unfold lz4DecodeLoop; dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1
  simp only [show ¬ (r1.length < litLen) by omega, ↓reduceIte]
  split <;> rename_i h2 <;> rw [hr2] at h2 <;> cases h2
  have hlenOut : (out ++ r1.take litLen).length = out.length + litLen := by
    rw [List.length_append, List.length_take_of_le hlen]
  have hcond : (o0.toNat + 256 * o1.toNat == 0 ||
      decide (o0.toNat + 256 * o1.toNat > (out ++ r1.take litLen).length)) = true := by
    rcases herr with h0 | hgt
    · simp [h0]
    · simp [hlenOut, show o0.toNat + 256 * o1.toNat > out.length + litLen by omega]
  simp only [hcond, ↓reduceIte]

private theorem lz4DecodeLoop_ml_ge (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (o0 o1 : UInt8) (r3 : List UInt8)
    (cap : Nat) (mlLow : Nat)
    (hext : (if (tok.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) = some (litLen, r1))
    (hlen : litLen ≤ r1.length) (hr2 : r1.drop litLen = o0 :: o1 :: r3)
    (hle : ∀ ml r4,
      (if ((tok.toNat &&& 0xF) == 15) = true then
        lz4ReadExtLen ((tok.toNat &&& 0xF) + 4) r3 else
        some ((tok.toNat &&& 0xF) + 4, r3)) = some (ml, r4) →
      mlLow ≤ ml)
    (hgt : cap - (out.length + litLen) < mlLow)
    {out' : List UInt8} (h : lz4DecodeLoop out (tok :: r0) = some out') :
    cap < out'.length := by
  unfold lz4DecodeLoop at h; dsimp only at h
  split at h <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1
  simp only [show ¬ (r1.length < litLen) by omega, ↓reduceIte] at h
  split at h <;> rename_i h2 <;> rw [hr2] at h2 <;> cases h2
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i ml r4 hMl
      have hlow := hle ml r4 hMl
      have hle_out := lz4DecodeLoop_out_le _ r4 out' h
      have hlen_out1 : (out ++ r1.take litLen).length = out.length + litLen := by
        rw [List.length_append, List.length_take_of_le hlen]
      rw [lz4CopyMatch_length, hlen_out1] at hle_out
      omega

private theorem lz4DecodeLoop_ml_none (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (o0 o1 : UInt8) (r3 : List UInt8)
    (hext : (if (tok.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) = some (litLen, r1))
    (hlen : litLen ≤ r1.length) (hr2 : r1.drop litLen = o0 :: o1 :: r3)
    (hmxt : (if ((tok.toNat &&& 0xF) == 15) = true then
      lz4ReadExtLen ((tok.toNat &&& 0xF) + 4) r3 else
      some ((tok.toNat &&& 0xF) + 4, r3)) = none) :
    lz4DecodeLoop out (tok :: r0) = none := by
  unfold lz4DecodeLoop; dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1
  simp only [show ¬ (r1.length < litLen) by omega, ↓reduceIte]
  split <;> rename_i h2 <;> rw [hr2] at h2 <;> cases h2
  split
  · rfl
  · split <;> rename_i h3 <;> rw [hmxt] at h3 <;> cases h3

private theorem lz4DecodeLoop_ml_step (out : List UInt8) (tok : UInt8) (r0 : List UInt8)
    (litLen : Nat) (r1 : List UInt8) (o0 o1 : UInt8) (r3 : List UInt8)
    (ml : Nat) (r4 : List UInt8)
    (hext : (if (tok.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tok.toNat >>> 4, r0)) = some (litLen, r1))
    (hlen : litLen ≤ r1.length) (hr2 : r1.drop litLen = o0 :: o1 :: r3)
    (hok : 1 ≤ o0.toNat + 256 * o1.toNat ∧ o0.toNat + 256 * o1.toNat ≤ out.length + litLen)
    (hmxt : (if ((tok.toNat &&& 0xF) == 15) = true then
      lz4ReadExtLen ((tok.toNat &&& 0xF) + 4) r3 else
      some ((tok.toNat &&& 0xF) + 4, r3)) = some (ml, r4)) :
    lz4DecodeLoop out (tok :: r0) =
      lz4DecodeLoop (lz4CopyMatch (out ++ r1.take litLen) (o0.toNat + 256 * o1.toNat) ml) r4 := by
  conv => lhs; unfold lz4DecodeLoop
  dsimp only
  split <;> rename_i h1 <;> rw [hext] at h1 <;> cases h1
  simp only [show ¬ (r1.length < litLen) by omega, ↓reduceIte]
  split <;> rename_i h2 <;> rw [hr2] at h2 <;> cases h2
  have hlenOut : (out ++ r1.take litLen).length = out.length + litLen := by
    rw [List.length_append, List.length_take_of_le hlen]
  have hcond : (o0.toNat + 256 * o1.toNat == 0 ||
      decide (o0.toNat + 256 * o1.toNat > (out ++ r1.take litLen).length)) = false := by
    have h1' : (o0.toNat + 256 * o1.toNat == 0) = false := beq_false_of_ne (by omega)
    have h2' : decide (o0.toNat + 256 * o1.toNat > (out ++ r1.take litLen).length) = false :=
      decide_eq_false (by rw [hlenOut]; omega)
    rw [h1', h2']; rfl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  split <;> rename_i h3 <;> rw [hmxt] at h3 <;> cases h3
  rfl

private theorem bv8_toNat_mod64 (x : BitVec 8) : x.toNat % 2 ^ 64 = x.toNat :=
  Nat.mod_eq_of_lt (by have := x.isLt; omega)

private theorem ofInt8_ofBytes_take1_toNat (xs : List UInt8) (i : Nat) (hi : i < xs.length) :
    (BitVec.ofInt 8 (Int.ofBytes ((xs.drop i).take 1))).toNat = (xs[i]'hi).toNat := by
  have h := congrArg BitVec.toNat (FC.ofInt_ofBytes_take1 xs i hi)
  simpa using h

private theorem bv64_zext8_shr4 (b : BitVec 8) :
    (BitVec.setWidth 64 b >>> 4).toNat = (UInt8.ofBitVec b).toNat >>> 4 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, UInt8.toNat_ofBitVec,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_zext8_and15 (b : BitVec 8) :
    (BitVec.setWidth 64 b &&& 15).toNat = (UInt8.ofBitVec b).toNat &&& 0xF := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toNat_ofBitVec,
    Nat.mod_eq_of_lt (by omega)]
  rfl

private theorem bv64_ml15_add4 {b : BitVec 8}
    (h : BitVec.setWidth 64 b &&& 15 = 15) :
    ((BitVec.setWidth 64 b &&& 15) + 4).toNat = 19 := by
  rw [h]; decide

private theorem lz4_u8_take1_nat_add (xs : List UInt8) (a b : BitVec 64)
    (hi : a.toNat + b.toNat < xs.length) (hlt : a.toNat + b.toNat < 2 ^ 64) :
    (BitVec.ofInt 8 (Int.ofBytes ((xs.drop (a + b).toNat).take 1))).toNat =
      (xs[a.toNat + b.toNat]'hi).toNat := by
  have h1 : (a + b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
  rw [h1]
  exact ofInt8_ofBytes_take1_toNat xs _ hi

private theorem lz4_u8_take1_nat_add1 (xs : List UInt8) (a b : BitVec 64)
    (hi : a.toNat + b.toNat + 1 < xs.length) (hlt : a.toNat + b.toNat + 1 < 2 ^ 64) :
    (BitVec.ofInt 8 (Int.ofBytes ((xs.drop (a + b + 1#64).toNat).take 1))).toNat =
      (xs[a.toNat + b.toNat + 1]'hi).toNat := by
  have h1 : (a + b + 1#64).toNat = a.toNat + b.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt]
  rw [h1]
  exact ofInt8_ofBytes_take1_toNat xs _ hi

private theorem lz4_off16_toNat {b0 b1 : BitVec 8} {o0 o1 : UInt8}
    (h0 : b0.toNat = o0.toNat) (h1 : b1.toNat = o1.toNat) :
    (BitVec.setWidth 64 b0 + 256 * BitVec.setWidth 64 b1).toNat = o0.toNat + 256 * o1.toNat := by
  have hlt0 := UInt8.toNat_lt o0
  have hlt1 := UInt8.toNat_lt o1
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show b0.toNat < 2 ^ 64 by have := b0.isLt; omega),
    Nat.mod_eq_of_lt (show b1.toNat < 2 ^ 64 by have := b1.isLt; omega), h0, h1,
    show (256 : BitVec 64).toNat = 256 from rfl,
    Nat.mod_eq_of_lt (show 256 * o1.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show o0.toNat + 256 * o1.toNat < 2 ^ 64 by omega)]

private theorem lz4_off16_raw_mod {b0 b1 : BitVec 8} {o0 o1 : UInt8}
    (h0 : b0.toNat = o0.toNat) (h1 : b1.toNat = o1.toNat) :
    (b0.toNat + BitVec.toNat (256 : BitVec 64) * (b1.toNat % 2 ^ 64)) % 2 ^ 64 =
      o0.toNat + 256 * o1.toNat := by
  have hlt0 := UInt8.toNat_lt o0
  have hlt1 := UInt8.toNat_lt o1
  rw [bv8_toNat_mod64, h0, h1, show (256 : BitVec 64).toNat = 256 from rfl,
    Nat.mod_eq_of_lt (show o0.toNat + 256 * o1.toNat < 2 ^ 64 by omega)]

private theorem lz4_sub_add_mod (a b c : Nat) (hle : a + b ≤ c) (hc : c < 2 ^ 64) :
    (2 ^ 64 - (a + b) % 2 ^ 64 + c) % 2 ^ 64 = c - (a + b) := by
  rw [Nat.mod_eq_of_lt (show a + b < 2 ^ 64 by omega)]
  exact raw_sub_mod hle hc

private theorem lz4_rem2_le (a b c : Nat) (hle : a + b ≤ c) (hc : c < 2 ^ 64)
    (h : ¬ (2 ^ 64 - (a + b) % 2 ^ 64 + c) % 2 ^ 64 < BitVec.toNat (2 : BitVec 64)) :
    a + b + 2 ≤ c := by
  rw [lz4_sub_add_mod a b c hle hc] at h
  change ¬ c - (a + b) < 2 at h
  omega

private theorem lz4_ext_sub2_mod (a b c cur : Nat)
    (hle1 : a + b ≤ c) (hle2 : cur ≤ c - (a + b)) (hc : c < 2 ^ 64) :
    (2 ^ 64 - cur + (2 ^ 64 - (a + b) % 2 ^ 64 + c)) % 2 ^ 64 = c - (a + b) - cur := by
  rw [Nat.mod_eq_of_lt (show a + b < 2 ^ 64 by omega)]
  omega

private theorem lz4_readExt_step {initAcc cur : Nat} {r0 tail tail' : List UInt8}
    {eb : UInt8}
    (hm : lz4ReadExtLen initAcc r0 = lz4ReadExtLen cur tail)
    (hdrop : tail = eb :: tail') :
    (eb.toNat = 255 →
      lz4ReadExtLen initAcc r0 = lz4ReadExtLen (cur + eb.toNat) tail') ∧
    (eb.toNat ≠ 255 →
      lz4ReadExtLen initAcc r0 = some (cur + eb.toNat, tail')) := by
  rw [hm, hdrop, lz4ReadExtLen_cons]
  constructor <;> intro h
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]

private theorem lz4_readExt_step_ge {initAcc cur : Nat} {r0 tail tail' : List UInt8}
    {eb : UInt8}
    (hm : lz4ReadExtLen initAcc r0 = lz4ReadExtLen cur tail)
    (hdrop : tail = eb :: tail')
    {len : Nat} {rem : List UInt8}
    (hRes : lz4ReadExtLen initAcc r0 = some (len, rem)) :
    cur + eb.toNat ≤ len := by
  rw [hm, hdrop, lz4ReadExtLen_cons] at hRes
  split at hRes
  · have := lz4ReadExtLen_acc_le hRes; omega
  · cases hRes; omega

private theorem lz4_lit_copy_pref
    {src dst dstCur dstCur2 r1 : List UInt8} {srcLen dp sp1 li : Nat}
    {b : BitVec 8}
    (hdstLen2 : dstCur2.length = dst.length)
    (hdpLi : dp + li < dst.length)
    (hsrcLt2 : sp1 + li < src.length)
    (hdropEq : r1 = (src.take srcLen).drop sp1)
    (hspLiLen : sp1 + li < srcLen)
    (hsrcLe : srcLen ≤ src.length)
    (hpref2 : dstCur2.take (dp + li) = dstCur.take dp ++ r1.take li)
    (hb : UInt8.ofBitVec b = src[sp1 + li]'hsrcLt2) :
    (dstCur2.take (dp + li) ++ Int.toBytes 1 b.toInt ++
        dstCur2.drop (dp + li + 1)).take (dp + (li + 1)) =
      dstCur.take dp ++ r1.take (li + 1) := by
  rw [← Nat.add_assoc, toBytes1_bv8, take_add1_splice dstCur2 (dp + li) _
    (by rw [hdstLen2]; exact Nat.le_of_lt hdpLi), hpref2, hb]
  have hr1Succ : r1.take (li + 1) = r1.take li ++ [src[sp1 + li]'hsrcLt2] := by
    rw [hdropEq]
    have hdropLt : li < ((src.take srcLen).drop sp1).length := by
      rw [List.length_drop, List.length_take_of_le hsrcLe]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hdropLt, Option.toList_some,
      List.getElem_drop]
    simp [List.getElem_take]
  rw [hr1Succ, List.append_assoc]

private theorem lz4_u8_take1_nat (xs : List UInt8) (i : Nat) (hi : i < xs.length) :
    (BitVec.ofInt 8 (Int.ofBytes ((xs.drop i).take 1))).toNat = (xs[i]'hi).toNat :=
  ofInt8_ofBytes_take1_toNat xs i hi

private theorem lz4_decomp_copy_match_tail
    (Γ : Env) (Q : BitVec 64 × PUnit → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hCopy : Env.Has Γ "lz4_copy_match" lz4CopyMatchSpec)
    {srcPtr dstPtr : BitVec 64} (dp2 off sp4 mlVal : BitVec 64)
    {src dst dstCur2 : List UInt8} (outPrev : List UInt8) {R : Mem 64 → Prop} {ml3 : Mem 64}
    {J : Cont [i64, i64]}
    (hdstLen2 : dstCur2.length = dst.length)
    (hdstFit : dst.length ≤ 2 ^ 64)
    (hdpNewLe : dp2.toNat + mlVal.toNat ≤ dst.length)
    (hoffOk : 1 ≤ off.toNat ∧ off.toNat ≤ dp2.toNat)
    (hPref : dstCur2.take dp2.toNat = outPrev)
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
    (hStep : ∀ (dstCur3 : List UInt8) (m3 : Mem 64),
      dstCur3.length = dst.length →
      dstCur3.take (dp2.toNat + mlVal.toNat) = lz4CopyMatch outPrev off.toNat mlVal.toNat →
      (bytes srcPtr src ⋆ bytes dstPtr dstCur3 ⋆ R) m3 →
      J (sp4, dp2 + mlVal, PUnit.unit) m3) :
    wp Γ Q X
      ((Blocks.cons (V := Val) (L := Cont) (rs := [i64]) (ts := [i64, i64]) (sig := [])
        (fun (p : Tup Val [i64, i64]) =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := []) "lz4_copy_match"
            (Arg.var dstPtr, Arg.var dp2, Arg.var off, Arg.var p.snd.fst, PUnit.unit)
            fun (_ : Tup Val []) =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var dp2, Arg.var p.snd.fst, PUnit.unit) }
              fun (p_2 : Tup Val [i64]) =>
                Expr.jump (ts := [i64, i64]) J (Arg.var p.fst, Arg.var p_2.fst, PUnit.unit))
        Blocks.nil).get Member.here (sp4, mlVal, PUnit.unit))
      ml3 := by
  sym =>
    fsteps
    ftactic =>
      have hdpNewDst : dp2.toNat + mlVal.toNat ≤ dstCur2.length := by rw [hdstLen2]; exact hdpNewLe
      have hmCall : (bytes dstPtr dstCur2 ⋆ bytes srcPtr src ⋆ R) ml3 := by
        framecalc using hmc2
      have hoff1 := hoffOk.1
      have hoff2 := hoffOk.2
      clear hmc2
    fcall hCopy
    fsteps
    tactic =>
      rename_i dstCur3 m3 hlen3 hcp3
      rw [hPref] at hcp3
      exact hStep dstCur3 m3 (by rw [hlen3, hdstLen2]) hcp3 (by framecalc using hm)

private theorem lz4_decomp_ext_loop_wp
    (Γ : Env) (Q : BitVec 64 × PUnit → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    {srcPtr srcLen dstCap : BitVec 64} (initAcc : Nat) (dp2 sp2 mlInit : BitVec 64)
    {src : List UInt8} (r3 : List UInt8) {frame : Mem 64 → Prop} {ml3 : Mem 64}
    (J : Cont [i64, i64])
    (hmSrc : (bytes srcPtr src ⋆ frame) ml3)
    (hsrcLe : srcLen.toNat ≤ src.length)
    (hsrcFit : src.length ≤ 2 ^ 64)
    (_hsrcLen64 : srcLen.toNat < 2 ^ 64)
    (hdstCap64 : dstCap.toNat < 2 ^ 64 - 1)
    (hdp2Le : dp2.toNat ≤ dstCap.toNat)
    (hsp2Le : sp2.toNat ≤ srcLen.toNat)
    (hmlInit : mlInit.toNat = initAcc)
    (hmlBaseLe : initAcc ≤ dstCap.toNat - dp2.toNat)
    (hr3Eq : r3 = (src.take srcLen.toNat).drop sp2.toNat)
    (hErrNone : lz4ReadExtLen initAcc r3 = none → Q (0xFFFFFFFFFFFFFFFF#64, PUnit.unit) ml3)
    (hErrGe : ∀ lb : Nat,
      (∀ ml r4, lz4ReadExtLen initAcc r3 = some (ml, r4) → lb ≤ ml) →
      dstCap.toNat - dp2.toNat < lb →
      Q (0xFFFFFFFFFFFFFFFF#64, PUnit.unit) ml3)
    (hExit : ∀ (p : BitVec 64 × BitVec 64),
      sp2.toNat ≤ p.1.toNat → p.1.toNat ≤ srcLen.toNat →
      dp2.toNat + p.2.toNat ≤ dstCap.toNat →
      lz4ReadExtLen initAcc r3 = some (p.2.toNat, (src.take srcLen.toNat).drop p.1.toNat) →
      J (p.1, p.2, PUnit.unit) ml3) :
    wp Γ Q X
      (Expr.group (V := Val) (L := Cont) (rs := [i64]) (sig := [[i64, i64, i64]])
        (fun Js =>
          Blocks.cons (V := Val) (L := Cont) (rs := [i64]) (ts := [i64, i64, i64]) (sig := [])
            (fun (p : Tup Val [i64, i64, i64]) =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var p.snd.snd.fst, Arg.imm 0, PUnit.unit) }
                fun (p_1 : Tup Val [Ty.bool]) =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                      args := (Arg.var p.fst, Arg.var srcLen, PUnit.unit) }
                    fun (p_2 : Tup Val [Ty.bool]) =>
                    Expr.jnz (Arg.var p_2.fst)
                      (Expr.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, PUnit.unit))
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var srcPtr, Arg.var p.fst, PUnit.unit) }
                        fun (p_3 : Tup Val [i64]) =>
                        Expr.load i8 (Arg.var p_3.fst) fun ld =>
                          Expr.let_
                            { sig := [i8], code := OpCode.zext 8 64,
                              args := (Arg.var ld, PUnit.unit) }
                            fun (p_4 : Tup Val [i64]) =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                              fun (p_5 : Tup Val [i64]) =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.sub i64,
                                  args := (Arg.var dstCap, Arg.var dp2, PUnit.unit) }
                                fun (p_6 : Tup Val [i64]) =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.sub i64,
                                    args := (Arg.var p_6.fst, Arg.var p.snd.fst, PUnit.unit) }
                                  fun (p_7 : Tup Val [i64]) =>
                                  Expr.let_
                                    { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                      args := (Arg.var p_4.fst, Arg.var p_7.fst, PUnit.unit) }
                                    fun (p_8 : Tup Val [Ty.bool]) =>
                                    Expr.jnz (Arg.var p_8.fst)
                                      (Expr.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, PUnit.unit))
                                      (Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var p.snd.fst, Arg.var p_4.fst, PUnit.unit) }
                                        fun (p_9 : Tup Val [i64]) =>
                                        Expr.group
                                          (fun _Js_1 =>
                                            Blocks.cons (V := Val) (L := Cont) (rs := [i64])
                                              (ts := [i64]) (sig := [])
                                              (fun (q : Tup Val [i64]) =>
                                                Expr.jump Js.fst
                                                  (Arg.var p_5.fst, Arg.var p_9.fst,
                                                    Arg.var q.fst, PUnit.unit))
                                              Blocks.nil)
                                          fun Js =>
                                          Expr.let_
                                            { sig := [i64, i64],
                                              code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                              args := (Arg.var p_4.fst, Arg.imm 255, PUnit.unit) }
                                            fun (p_10 : Tup Val [Ty.bool]) =>
                                            Expr.jnz (Arg.var p_10.fst)
                                              (Expr.jump Js.fst (Arg.imm 0, PUnit.unit))
                                              (Expr.jump Js.fst
                                                (Arg.var p.snd.snd.fst, PUnit.unit)))))
                  (Expr.jump J (Arg.var p.fst, Arg.var p.snd.fst, PUnit.unit)))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var sp2, Arg.var mlInit, Arg.imm 1, PUnit.unit))
      ml3 := by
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
        (fun Jm hJm => ?_)
        (fun Jm (spCur, mlCur, moreM, ()) ml4 hiM ihM => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨rfl, Nat.le_refl _, hsp2Le, by rw [hmlInit]; exact hmlBaseLe, ?_⟩
            rw [ite_eq_right (by decide : (1 : BitVec 64) ≠ 0#64), hmlInit, ← hr3Eq]
      · rcases hiM with ⟨rfl, hspC1, hspC2, hmlC, hmM⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              rw [ite_eq_right (by assumption)] at hmM
              have hspCEq : spCur.toNat = srcLen.toNat := by bv_omega
              apply hErrNone
              rw [hmM, List.drop_eq_nil_of_le
                (by rw [hsliceLen, hspCEq]; exact Nat.le_refl _)]
              rfl
          · tactic =>
              rw [ite_eq_right (by assumption)] at hmM
              have hspCLt : spCur.toNat < srcLen.toNat := by bv_omega
              have hsrcCLt : spCur.toNat < src.length := by omega
              let ebB := srcSlice[spCur.toNat]'(by omega)
              have hdropCons : srcSlice.drop spCur.toNat =
                  ebB :: srcSlice.drop (spCur.toNat + 1) :=
                List.drop_eq_getElem_cons (by omega)
              have hcapSub2 :
                  (2 ^ 64 - mlCur.toNat + (2 ^ 64 - dp2.toNat + dstCap.toNat)) % 2 ^ 64 =
                    dstCap.toNat - dp2.toNat - mlCur.toNat := by omega
              have hebMod :
                  (BitVec.ofInt 8 (Int.ofBytes
                    ((src.drop spCur.toNat).take 1))).toNat % 2 ^ 64 = ebB.toNat := by
                rw [bv8_toNat_mod64, ofInt8_ofBytes_take1_toNat src spCur.toNat hsrcCLt]
                simp [ebB, srcSlice, List.getElem_take]
              rw [hcapSub2, hebMod] at hc
              exact hErrGe (mlCur.toNat + ebB.toNat)
                (fun ml r4 hMl => lz4_readExt_step_ge hmM hdropCons hMl) (by omega)
          · tactic =>
              rw [ite_eq_right (by assumption)] at hmM
              have hspCLt : spCur.toNat < srcLen.toNat := by bv_omega
              have hsrcCLt : spCur.toNat < src.length := by omega
              let ebB := srcSlice[spCur.toNat]'(by omega)
              have hdropCons : srcSlice.drop spCur.toNat =
                  ebB :: srcSlice.drop (spCur.toNat + 1) :=
                List.drop_eq_getElem_cons (by omega)
              have hcapSub2 :
                  (2 ^ 64 - mlCur.toNat + (2 ^ 64 - dp2.toNat + dstCap.toNat)) % 2 ^ 64 =
                    dstCap.toNat - dp2.toNat - mlCur.toNat := by omega
              have hebNat :
                  (BitVec.ofInt 8 (Int.ofBytes
                    ((src.drop spCur.toNat).take 1))).toNat = ebB.toNat := by
                rw [ofInt8_ofBytes_take1_toNat src spCur.toNat hsrcCLt]
                simp [ebB, srcSlice, List.getElem_take]
              have hebLe : ebB.toNat ≤ dstCap.toNat - dp2.toNat - mlCur.toNat := by
                have hebMod :
                    (BitVec.ofInt 8 (Int.ofBytes
                      ((src.drop spCur.toNat).take 1))).toNat % 2 ^ 64 = ebB.toNat := by
                  rw [bv8_toNat_mod64, hebNat]
                rw [hcapSub2, hebMod] at hc; omega
              sym =>
                ftactic =>
                  refine wp_join_group (ts := [i64])
                    (fun (moreNext, ()) ml5 =>
                      ml5 = ml4 ∧ (moreNext = 0#64 ↔ ebB.toNat ≠ 255))
                    (fun Js (moreNext, ()) ml5 ⟨rfl, hmNext⟩ => ?_)
                    (fun Js hJs => ?_)
                  · have hspC1' : (spCur + 1).toNat = spCur.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have hmlAdd :
                        (mlCur + BitVec.setWidth 64
                          (BitVec.ofInt 8 (Int.ofBytes
                            ((src.drop spCur.toNat).take 1)))).toNat =
                          mlCur.toNat + ebB.toNat := by
                      have hlt8 := (BitVec.ofInt 8 (Int.ofBytes
                        ((src.drop spCur.toNat).take 1))).isLt
                      rw [BitVec.toNat_add, BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (show (BitVec.ofInt 8 (Int.ofBytes
                          ((src.drop spCur.toNat).take 1))).toNat < 2 ^ 64 by omega),
                        hebNat, Nat.mod_eq_of_lt (show mlCur.toNat + ebB.toNat < 2 ^ 64 by omega)]
                    sym =>
                      fsteps
                      · tactic =>
                          by_cases hm0 : moreNext = 0#64
                          · rw [ite_eq_left hm0, ite_eq_right (by assumption)]; omega
                          · have h255 : ebB.toNat = 255 := by
                              by_cases h : ebB.toNat = 255
                              · exact h
                              · exact absurd (hmNext.mpr h) hm0
                            rw [ite_eq_right hm0, ite_eq_right (by assumption)]; omega
                      · tactic =>
                          rw [hspC1', hmlAdd]
                          refine ⟨rfl, by omega, by omega, by omega, ?_⟩
                          have hstep := lz4_readExt_step hmM hdropCons
                          by_cases h255 : ebB.toNat = 255
                          · have hne0 : ¬ (moreNext = 0#64) := fun h0 => (hmNext.mp h0) h255
                            rw [ite_eq_right hne0]; exact hstep.1 h255
                          · have h0 : moreNext = 0#64 := hmNext.mpr h255
                            rw [ite_eq_left h0]; exact hstep.2 h255
                  · sym =>
                      fsteps
                      · tactic =>
                          have hebNe : ebB.toNat ≠ 255 := by
                            intro heq; apply hc; apply BitVec.eq_of_toNat_eq
                            have hlt8 := (BitVec.ofInt 8 (Int.ofBytes
                              ((src.drop spCur.toNat).take 1))).isLt
                            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hebNat]
                            exact heq
                          exact ⟨rfl, by simp [hebNe]⟩
                      · tactic =>
                          have heb255 : ebB.toNat = 255 := by
                            have h2 := congrArg BitVec.toNat hc
                            have hlt8 := (BitVec.ofInt 8 (Int.ofBytes
                              ((src.drop spCur.toNat).take 1))).isLt
                            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hebNat] at h2
                            exact h2
                          exact ⟨rfl, fun h0 => absurd h0 (by assumption),
                            fun hne => absurd heb255 hne⟩
          · tactic =>
              have hc64 : moreM = 0#64 := hc
              rw [ite_eq_left hc64] at hmM
              exact hExit (spCur, mlCur) hspC1 hspC2 (by dsimp only; omega) hmM

private theorem lz4_match_off16_decomp {src : List UInt8}
    (sp1 litLen srcLen : BitVec 64)
    (hsrcLe : srcLen.toNat ≤ src.length)
    (hrem2 : sp1.toNat + litLen.toNat + 2 ≤ srcLen.toNat) :
    let srcSlice := src.take srcLen.toNat
    let r1 := srcSlice.drop sp1.toNat
    let o0B := srcSlice[sp1.toNat + litLen.toNat]'(by
      rw [List.length_take_of_le hsrcLe]; omega)
    let o1B := srcSlice[sp1.toNat + litLen.toNat + 1]'(by
      rw [List.length_take_of_le hsrcLe]; omega)
    r1.drop litLen.toNat = o0B :: o1B :: srcSlice.drop (sp1.toNat + litLen.toNat + 2) ∧
      (BitVec.ofInt 8 (Int.ofBytes ((src.drop (sp1 + litLen).toNat).take 1))).toNat =
        o0B.toNat ∧
      (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (sp1 + litLen + 1#64).toNat).take 1))).toNat = o1B.toNat ∧
      (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (sp1 + litLen).toNat).take 1))) +
        256 * BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (sp1 + litLen + 1#64).toNat).take 1)))).toNat =
        o0B.toNat + 256 * o1B.toNat := by
  intro srcSlice r1 o0B o1B
  have hsliceLen : srcSlice.length = srcLen.toNat := List.length_take_of_le hsrcLe
  have hsrc0Lt : sp1.toNat + litLen.toNat < src.length := by omega
  have hsrc1Lt : sp1.toNat + litLen.toNat + 1 < src.length := by omega
  have hr2Cons : r1.drop litLen.toNat =
      o0B :: o1B :: srcSlice.drop (sp1.toNat + litLen.toNat + 2) := by
    dsimp only [r1]
    rw [List.drop_drop, List.drop_eq_getElem_cons (by rw [hsliceLen]; omega),
      List.drop_eq_getElem_cons (by rw [hsliceLen]; omega)]
  have ho0Eq : (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (sp1 + litLen).toNat).take 1))).toNat = o0B.toNat := by
    rw [lz4_u8_take1_nat_add src sp1 litLen hsrc0Lt (by omega)]
    simp [o0B, srcSlice, List.getElem_take]
  have ho1Eq : (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (sp1 + litLen + 1#64).toNat).take 1))).toNat = o1B.toNat := by
    rw [lz4_u8_take1_nat_add1 src sp1 litLen hsrc1Lt (by omega)]
    simp [o1B, srcSlice, List.getElem_take]
  exact ⟨hr2Cons, ho0Eq, ho1Eq, lz4_off16_toNat ho0Eq ho1Eq⟩

private theorem lz4_decomp_off16_guards {src : List UInt8}
    {dp litLen sp1 : BitVec 64} {o0B o1B : UInt8}
    (hdpLt64 : dp.toNat + litLen.toNat < 2 ^ 64)
    (ho0Eq : (BitVec.ofInt 8 (Int.ofBytes ((src.drop (sp1 + litLen).toNat).take 1))).toNat =
      o0B.toNat)
    (ho1Eq : (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (sp1 + litLen + 1#64).toNat).take 1))).toNat = o1B.toNat)
    (hoffNat : (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (sp1 + litLen).toNat).take 1))) +
      256 * BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (sp1 + litLen + 1#64).toNat).take 1)))).toNat =
      o0B.toNat + 256 * o1B.toNat)
    (hne0 : ¬ BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (sp1 + litLen).toNat).take 1))) +
      256 * BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (sp1 + litLen + 1#64).toNat).take 1))) = 0)
    (hleDp : ¬ (dp.toNat + litLen.toNat) % 2 ^ 64 <
      ((BitVec.ofInt 8 (Int.ofBytes ((src.drop (sp1 + litLen).toNat).take 1))).toNat +
        BitVec.toNat (256 : BitVec 64) * ((BitVec.ofInt 8 (Int.ofBytes
          ((src.drop (sp1 + litLen + 1#64).toNat).take 1))).toNat % 2 ^ 64)) % 2 ^ 64) :
    o0B.toNat + 256 * o1B.toNat ≠ 0 ∧
      o0B.toNat + 256 * o1B.toNat ≤ dp.toNat + litLen.toNat := by
  refine ⟨fun h0 => hne0 (BitVec.eq_of_toNat_eq (by rw [hoffNat]; exact h0)), ?_⟩
  rw [lz4_off16_raw_mod ho0Eq ho1Eq, Nat.mod_eq_of_lt hdpLt64] at hleDp
  omega

private theorem lz4_decomp_lit_final_post
    {src dst dstCur dstCur2 : List UInt8} {R : Mem 64 → Prop}
    {srcPtr dstPtr srcLen dstCap dp sp sp1 litLen li : BitVec 64}
    {tokB : UInt8} {r0 r1 : List UInt8} {ml3 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64),
      dst'.length = dst.length →
      (match lz4Decode (src.take srcLen.toNat) with
      | some out =>
        if out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 then
          rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
        else rc = 0xFFFFFFFFFFFFFFFF#64
      | none => rc = 0xFFFFFFFFFFFFFFFF#64) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m')
    (hsrcLe : srcLen.toNat ≤ src.length) (hdstCap64 : dstCap.toNat < 2 ^ 64 - 1)
    (hdpLe : dp.toNat ≤ dstCap.toNat) (_hsp1Le : sp1.toNat ≤ srcLen.toNat)
    (hlitLe : litLen.toNat ≤ dstCap.toNat - dp.toNat)
    (hlitLeRem : litLen.toNat ≤ srcLen.toNat - sp1.toNat)
    (hdstLen2 : dstCur2.length = dst.length)
    (hpref2 : dstCur2.take (dp.toNat + li.toNat) = dstCur.take dp.toNat ++ r1.take li.toNat)
    (hliEq : li.toNat = litLen.toNat) (hsp2Eq : sp1.toNat + litLen.toNat = srcLen.toNat)
    (houtLen : (dstCur.take dp.toNat).length = dp.toNat)
    (hr1Def : r1 = (src.take srcLen.toNat).drop sp1.toNat)
    (hr0Cons : (src.take srcLen.toNat).drop sp.toNat = tokB :: r0)
    (hdec : lz4Decode (src.take srcLen.toNat) =
      lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat))
    (hlitSome : (if (tokB.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tokB.toNat >>> 4, r0)) = some (litLen.toNat, r1))
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3) :
    Q (dp + litLen, ()) ml3 := by
  have hdstCapNe : dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => by subst h; simp at hdstCap64
  have hpref : dstCur2.take (dp.toNat + litLen.toNat) =
      dstCur.take dp.toNat ++ r1.take litLen.toNat := by simpa [hliEq] using hpref2
  have hdp2 : (dp + litLen).toNat = dp.toNat + litLen.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hsliceLen : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le hsrcLe
  have hr1Len : r1.length = srcLen.toNat - sp1.toNat := by
    rw [hr1Def, List.length_drop, hsliceLen]
  have hr2Nil : r1.drop litLen.toNat = [] := by
    rw [hr1Def, List.drop_drop, List.drop_eq_nil_of_le (by rw [hsliceLen]; omega)]
  have hdecEnd := lz4DecodeLoop_rem_nil (dstCur.take dp.toNat)
    tokB r0 litLen.toNat r1 hlitSome (by omega) hr2Nil
  rw [← hr0Cons, ← hdec] at hdecEnd
  have hlenOut2 : (dstCur.take dp.toNat ++ r1.take litLen.toNat).length =
      dp.toNat + litLen.toNat := by
    rw [List.length_append, houtLen, List.length_take_of_le (by omega)]
  have hdp2Eq : dp + litLen =
      BitVec.ofNat 64 (dstCur.take dp.toNat ++ r1.take litLen.toNat).length := by
    apply BitVec.eq_of_toNat_eq
    rw [hdp2, hlenOut2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine hQ (dp + litLen) dstCur2 ml3 hdstLen2 ?_ hmc2
  rw [hdecEnd]
  dsimp only
  rw [ite_eq_left ⟨by rw [hlenOut2]; omega, hdstCapNe⟩]
  exact ⟨hdp2Eq, by rw [hlenOut2]; exact hpref⟩

private theorem lz4_decomp_after_match
    {src dstCur dstCur3 : List UInt8}
    {srcLen dstCap dp sp sp1 litLen spCur mlCur : BitVec 64}
    {tokB o0B o1B : UInt8} {r0 r1 r3 : List UInt8}
    (hdp2 : (dp + litLen).toNat = dp.toNat + litLen.toNat)
    (hdstCap64 : dstCap.toNat < 2 ^ 64 - 1)
    (hmlC : dp.toNat + litLen.toNat + mlCur.toNat ≤ dstCap.toNat)
    (hlitLe : litLen.toNat ≤ srcLen.toNat - sp1.toNat)
    (hr1Len : r1.length = srcLen.toNat - sp1.toNat)
    (houtLen : (dstCur.take dp.toNat).length = dp.toNat)
    (hoffNe0 : o0B.toNat + 256 * o1B.toNat ≠ 0)
    (hoffLeDp : o0B.toNat + 256 * o1B.toNat ≤ dp.toNat + litLen.toNat)
    (hlitSome : (if (tokB.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tokB.toNat >>> 4, r0)) = some (litLen.toNat, r1))
    (hr2Cons : r1.drop litLen.toNat = o0B :: o1B :: r3)
    (hmxt : (if ((tokB.toNat &&& 0xF) == 15) = true then
      lz4ReadExtLen ((tokB.toNat &&& 0xF) + 4) r3 else
      some ((tokB.toNat &&& 0xF) + 4, r3)) =
      some (mlCur.toNat, (src.take srcLen.toNat).drop spCur.toNat))
    (hdec : lz4Decode (src.take srcLen.toNat) =
      lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat))
    (hr0Cons : (src.take srcLen.toNat).drop sp.toNat = tokB :: r0)
    (hcp3 : dstCur3.take (dp.toNat + litLen.toNat + mlCur.toNat) =
      lz4CopyMatch (dstCur.take dp.toNat ++ r1.take litLen.toNat)
        (o0B.toNat + 256 * o1B.toNat) mlCur.toNat) :
    (dp + litLen + mlCur).toNat ≤ dstCap.toNat ∧
      lz4Decode (src.take srcLen.toNat) =
        lz4DecodeLoop (dstCur3.take (dp + litLen + mlCur).toNat)
          ((src.take srcLen.toNat).drop spCur.toNat) := by
  have hdp3Nat : (dp + litLen + mlCur).toNat = dp.toNat + litLen.toNat + mlCur.toNat := by
    rw [BitVec.toNat_add (dp + litLen) mlCur, hdp2, Nat.mod_eq_of_lt (by omega)]
  have hstep := lz4DecodeLoop_ml_step (dstCur.take dp.toNat) tokB r0 litLen.toNat r1
    o0B o1B r3 mlCur.toNat ((src.take srcLen.toNat).drop spCur.toNat)
    hlitSome (by omega) hr2Cons ⟨by omega, by rw [houtLen]; exact hoffLeDp⟩ hmxt
  refine ⟨by omega, ?_⟩
  rw [hdp3Nat, hdec, hr0Cons, hstep, hcp3]

private theorem lz4_decomp_err_post {src dst dstCur : List UInt8}
    {R : Mem 64 → Prop} {srcPtr dstPtr srcLen dstCap : BitVec 64} {ml : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64),
      dst'.length = dst.length →
      (match lz4Decode (src.take srcLen.toNat) with
      | some out =>
        if out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 then
          rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
        else rc = 0xFFFFFFFFFFFFFFFF#64
      | none => rc = 0xFFFFFFFFFFFFFFFF#64) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m')
    (hlen : dstCur.length = dst.length)
    (hm : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml)
    (hfail : ∀ out, lz4Decode (src.take srcLen.toNat) = some out →
      ¬ (out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64)) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := by
  refine hQ 0xFFFFFFFFFFFFFFFF#64 dstCur ml hlen ?_ hm
  cases h : lz4Decode (src.take srcLen.toNat) with
  | none => rfl
  | some out =>
    have hf := hfail out h
    simp [hf]

private theorem lz4_decomp_rem1_err
    {src dst dstCur dstCur2 : List UInt8} {R : Mem 64 → Prop}
    {srcPtr dstPtr srcLen dstCap dp sp sp1 litLen : BitVec 64}
    {tokB : UInt8} {r0 r1 : List UInt8} {ml3 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64),
      dst'.length = dst.length →
      (match lz4Decode (src.take srcLen.toNat) with
      | some out =>
        if out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 then
          rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
        else rc = 0xFFFFFFFFFFFFFFFF#64
      | none => rc = 0xFFFFFFFFFFFFFFFF#64) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m')
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcLen64 : srcLen.toNat < 2 ^ 64)
    (hsp1Le : sp1.toNat ≤ srcLen.toNat) (hlitLeRem : litLen.toNat ≤ srcLen.toNat - sp1.toNat)
    (hdstLen2 : dstCur2.length = dst.length)
    (hr1Def : r1 = (src.take srcLen.toNat).drop sp1.toNat)
    (hr0Cons : (src.take srcLen.toNat).drop sp.toNat = tokB :: r0)
    (hdec : lz4Decode (src.take srcLen.toNat) =
      lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat))
    (hlitSome : (if (tokB.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tokB.toNat >>> 4, r0)) = some (litLen.toNat, r1))
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
    (hne0_bv : ¬ srcLen - (sp1 + litLen) = 0)
    (hlt2 : (2 ^ 64 - (sp1.toNat + litLen.toNat) % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < 2) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3 := by
  let srcSlice := src.take srcLen.toNat
  have hsliceLen : srcSlice.length = srcLen.toNat := List.length_take_of_le hsrcLe
  have hr1Len : r1.length = srcLen.toNat - sp1.toNat := by
    rw [hr1Def, List.length_drop, hsliceLen]
  rw [lz4_sub_add_mod sp1.toNat litLen.toNat srcLen.toNat (by omega) hsrcLen64] at hlt2
  have hne0 : srcLen.toNat - (sp1.toNat + litLen.toNat) ≠ 0 := by
    intro h0; apply hne0_bv; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add,
      Nat.mod_eq_of_lt (show sp1.toNat + litLen.toNat < 2 ^ 64 by omega),
      raw_sub_mod (by omega) hsrcLen64]
    exact h0
  have hsp21 : sp1.toNat + litLen.toNat + 1 = srcLen.toNat := by omega
  let o0B := srcSlice[sp1.toNat + litLen.toNat]'(by omega)
  have hr2One : r1.drop litLen.toNat = [o0B] := by
    rw [hr1Def, List.drop_drop, List.drop_eq_getElem_cons (by rw [hsliceLen]; omega),
      List.drop_eq_nil_of_le (by rw [hsliceLen]; omega)]
  exact lz4_decomp_err_post hQ hdstLen2 hmc2 (fun out hout _ => by
    change lz4Decode srcSlice = some out at hout
    rw [hdec, hr0Cons,
      lz4DecodeLoop_rem_one _ tokB r0 litLen.toNat r1 o0B
        hlitSome (by omega) hr2One] at hout
    cases hout)

private theorem lz4_decomp_off_err
    {src dst dstCur dstCur2 : List UInt8} {R : Mem 64 → Prop}
    {srcPtr dstPtr srcLen dstCap dp sp sp1 litLen : BitVec 64}
    {tokB : UInt8} {r0 r1 : List UInt8} {ml3 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64),
      dst'.length = dst.length →
      (match lz4Decode (src.take srcLen.toNat) with
      | some out =>
        if out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 then
          rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
        else rc = 0xFFFFFFFFFFFFFFFF#64
      | none => rc = 0xFFFFFFFFFFFFFFFF#64) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m')
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcLen64 : srcLen.toNat < 2 ^ 64)
    (hsp1Le : sp1.toNat ≤ srcLen.toNat) (hlitLeRem : litLen.toNat ≤ srcLen.toNat - sp1.toNat)
    (hdstLen2 : dstCur2.length = dst.length)
    (hr1Def : r1 = (src.take srcLen.toNat).drop sp1.toNat)
    (hr0Cons : (src.take srcLen.toNat).drop sp.toNat = tokB :: r0)
    (hdec : lz4Decode (src.take srcLen.toNat) =
      lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat))
    (hlitSome : (if (tokB.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tokB.toNat >>> 4, r0)) = some (litLen.toNat, r1))
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
    (hremGe2 : ¬ (2 ^ 64 - (sp1.toNat + litLen.toNat) % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < 2)
    (hoff : ∀ o0B o1B : UInt8,
      (BitVec.ofInt 8 (Int.ofBytes ((src.drop (sp1 + litLen).toNat).take 1))).toNat = o0B.toNat →
      (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (sp1 + litLen + 1#64).toNat).take 1))).toNat = o1B.toNat →
      (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (sp1 + litLen).toNat).take 1))) +
        256 * BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (sp1 + litLen + 1#64).toNat).take 1)))).toNat = o0B.toNat + 256 * o1B.toNat →
      o0B.toNat + 256 * o1B.toNat = 0 ∨
        (dstCur.take dp.toNat).length + litLen.toNat < o0B.toNat + 256 * o1B.toNat) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3 := by
  let srcSlice := src.take srcLen.toNat
  have hsliceLen : srcSlice.length = srcLen.toNat := List.length_take_of_le hsrcLe
  have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat srcLen.toNat (by omega) hsrcLen64 hremGe2
  have hr1Len : r1.length = srcLen.toNat - sp1.toNat := by
    rw [hr1Def, List.length_drop, hsliceLen]
  let o0B := srcSlice[sp1.toNat + litLen.toNat]'(by omega)
  let o1B := srcSlice[sp1.toNat + litLen.toNat + 1]'(by omega)
  let r3 := srcSlice.drop (sp1.toNat + litLen.toNat + 2)
  rcases lz4_match_off16_decomp sp1 litLen srcLen hsrcLe hrem2 with
    ⟨hr2Cons, ho0Eq, ho1Eq, hoffNat⟩
  rw [← hr1Def] at hr2Cons
  exact lz4_decomp_err_post hQ hdstLen2 hmc2 (fun out hout _ => by
    change lz4Decode srcSlice = some out at hout
    rw [hdec, hr0Cons,
      lz4DecodeLoop_off_err (dstCur.take dp.toNat) tokB r0 litLen.toNat r1 o0B o1B r3
        hlitSome (by omega) hr2Cons (hoff o0B o1B ho0Eq ho1Eq hoffNat)] at hout
    cases hout)

private theorem lz4_decomp_ml_err
    {src dst dstCur dstCur2 : List UInt8} {R : Mem 64 → Prop}
    {srcPtr dstPtr srcLen dstCap dp sp sp1 litLen : BitVec 64}
    {tokB : UInt8} {r0 r1 : List UInt8} {ml3 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64),
      dst'.length = dst.length →
      (match lz4Decode (src.take srcLen.toNat) with
      | some out =>
        if out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 then
          rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
        else rc = 0xFFFFFFFFFFFFFFFF#64
      | none => rc = 0xFFFFFFFFFFFFFFFF#64) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m')
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcLen64 : srcLen.toNat < 2 ^ 64)
    (hdstCap64 : dstCap.toNat < 2 ^ 64 - 1) (hdpLe : dp.toNat ≤ dstCap.toNat)
    (hsp1Le : sp1.toNat ≤ srcLen.toNat) (hlitLe : litLen.toNat ≤ dstCap.toNat - dp.toNat)
    (hlitLeRem : litLen.toNat ≤ srcLen.toNat - sp1.toNat)
    (hdstLen2 : dstCur2.length = dst.length)
    (houtLen : (dstCur.take dp.toNat).length = dp.toNat)
    (hr1Def : r1 = (src.take srcLen.toNat).drop sp1.toNat)
    (hr0Cons : (src.take srcLen.toNat).drop sp.toNat = tokB :: r0)
    (htokEq : UInt8.ofBitVec (BitVec.ofInt 8 (Int.ofBytes ((src.drop sp.toNat).take 1))) = tokB)
    (hdec : lz4Decode (src.take srcLen.toNat) =
      lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat))
    (hlitSome : (if (tokB.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tokB.toNat >>> 4, r0)) = some (litLen.toNat, r1))
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
    (hremGe2 : ¬ (2 ^ 64 - (sp1.toNat + litLen.toNat) % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < 2)
    (hltMl : (2 ^ 64 - (dp.toNat + litLen.toNat) % 2 ^ 64 + dstCap.toNat) % 2 ^ 64 <
      ((BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop sp.toNat).take 1))) &&& 15).toNat + BitVec.toNat (4 : BitVec 64)) % 2 ^ 64) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3 := by
  let srcSlice := src.take srcLen.toNat
  have hsliceLen : srcSlice.length = srcLen.toNat := List.length_take_of_le hsrcLe
  have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat srcLen.toNat (by omega) hsrcLen64 hremGe2
  have hr1Len : r1.length = srcLen.toNat - sp1.toNat := by
    rw [hr1Def, List.length_drop, hsliceLen]
  let o0B := srcSlice[sp1.toNat + litLen.toNat]'(by omega)
  let o1B := srcSlice[sp1.toNat + litLen.toNat + 1]'(by omega)
  let r3 := srcSlice.drop (sp1.toNat + litLen.toNat + 2)
  rcases lz4_match_off16_decomp sp1 litLen srcLen hsrcLe hrem2 with ⟨hr2Cons, _, _, _⟩
  rw [← hr1Def] at hr2Cons
  have hltF : tokB.toNat &&& 0xF < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hml4 : ((BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop sp.toNat).take 1))) &&& 15).toNat + BitVec.toNat (4 : BitVec 64)) % 2 ^ 64 =
      (tokB.toNat &&& 0xF) + 4 := by
    rw [bv64_zext8_and15, htokEq, show BitVec.toNat (4 : BitVec 64) = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [lz4_sub_add_mod dp.toNat litLen.toNat dstCap.toNat (by omega) (by omega), hml4] at hltMl
  exact lz4_decomp_err_post hQ hdstLen2 hmc2 (fun out hout ⟨_, _⟩ => by
    change lz4Decode srcSlice = some out at hout
    rw [hdec, hr0Cons] at hout
    have hlt := lz4DecodeLoop_ml_ge _ tokB r0 litLen.toNat r1 o0B o1B r3 dstCap.toNat
      ((tokB.toNat &&& 0xF) + 4) hlitSome (by omega) hr2Cons
      (fun ml r4 hMl => by
        split at hMl
        · exact lz4ReadExtLen_acc_le hMl
        · cases hMl; exact Nat.le_refl _)
      (by rw [houtLen]; exact hltMl) hout
    omega)

private theorem lz4_decomp_ml15_err
    {src dst dstCur dstCur2 : List UInt8} {R : Mem 64 → Prop}
    {srcPtr dstPtr srcLen dstCap dp sp sp1 litLen : BitVec 64}
    {tokB o0B o1B : UInt8} {r0 r1 r3 : List UInt8} {ml3 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64),
      dst'.length = dst.length →
      (match lz4Decode (src.take srcLen.toNat) with
      | some out =>
        if out.length ≤ dstCap.toNat ∧ dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 then
          rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
        else rc = 0xFFFFFFFFFFFFFFFF#64
      | none => rc = 0xFFFFFFFFFFFFFFFF#64) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m')
    (hr1Len : r1.length = srcLen.toNat - sp1.toNat)
    (hlitLeRem : litLen.toNat ≤ srcLen.toNat - sp1.toNat)
    (hdstLen2 : dstCur2.length = dst.length)
    (houtLen : (dstCur.take dp.toNat).length = dp.toNat)
    (hr0Cons : (src.take srcLen.toNat).drop sp.toNat = tokB :: r0)
    (hdec : lz4Decode (src.take srcLen.toNat) =
      lz4DecodeLoop (dstCur.take dp.toNat) ((src.take srcLen.toNat).drop sp.toNat))
    (hlitSome : (if (tokB.toNat >>> 4 == 15) = true then
      lz4ReadExtLen 15 r0 else some (tokB.toNat >>> 4, r0)) = some (litLen.toNat, r1))
    (hr2Cons : r1.drop litLen.toNat = o0B :: o1B :: r3)
    (h15ml : tokB.toNat &&& 0xF = 15)
    (hmc2 : (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3) :
    (lz4ReadExtLen 19 r3 = none → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3) ∧
      (∀ lb : Nat, (∀ ml r4, lz4ReadExtLen 19 r3 = some (ml, r4) → lb ≤ ml) →
        dstCap.toNat - (dp.toNat + litLen.toNat) < lb → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml3) := by
  refine ⟨fun hnone => lz4_decomp_err_post hQ hdstLen2 hmc2 (fun out hout _ => by
      change lz4Decode (src.take srcLen.toNat) = some out at hout
      rw [hdec, hr0Cons,
        lz4DecodeLoop_ml_none _ tokB r0 litLen.toNat r1 o0B o1B r3
          hlitSome (by omega) hr2Cons (by simp [h15ml, hnone])] at hout
      cases hout),
    fun lb hlb hgt => lz4_decomp_err_post hQ hdstLen2 hmc2 (fun out hout ⟨_, _⟩ => by
      change lz4Decode (src.take srcLen.toNat) = some out at hout
      rw [hdec, hr0Cons] at hout
      have hlt := lz4DecodeLoop_ml_ge _ tokB r0 litLen.toNat r1 o0B o1B r3 dstCap.toNat lb
        hlitSome (by omega) hr2Cons
        (fun ml r4 hMl => by
          simp only [h15ml, beq_self_eq_true, ↓reduceIte] at hMl
          exact hlb ml r4 hMl)
        (by rw [houtLen]; exact hgt) hout
      omega)⟩

private theorem lz4_decomp_match_facts
    {src : List UInt8} (sp1 litLen srcLen dp dstCap : BitVec 64)
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcLen64 : srcLen.toNat < 2 ^ 64)
    (hdstCap64 : dstCap.toNat < 2 ^ 64 - 1) (hdpLe : dp.toNat ≤ dstCap.toNat)
    (hsp1Le : sp1.toNat ≤ srcLen.toNat) (hlitLe : litLen.toNat ≤ dstCap.toNat - dp.toNat)
    (hlitLeRem : litLen.toNat ≤ srcLen.toNat - sp1.toNat)
    (hremGe2 : ¬ (2 ^ 64 - (sp1.toNat + litLen.toNat) % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < 2)
    (hne0 : ¬ BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (sp1 + litLen).toNat).take 1))) +
      256 * BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
      ((src.drop (sp1 + litLen + 1#64).toNat).take 1))) = 0)
    (hleDp : ¬ (dp.toNat + litLen.toNat) % 2 ^ 64 <
      ((BitVec.ofInt 8 (Int.ofBytes ((src.drop (sp1 + litLen).toNat).take 1))).toNat +
        BitVec.toNat (256 : BitVec 64) * ((BitVec.ofInt 8 (Int.ofBytes
          ((src.drop (sp1 + litLen + 1#64).toNat).take 1))).toNat % 2 ^ 64)) % 2 ^ 64) :
    let srcSlice := src.take srcLen.toNat
    let r1 := srcSlice.drop sp1.toNat
    let o0B := srcSlice[sp1.toNat + litLen.toNat]'(by
      rw [List.length_take_of_le hsrcLe]
      have := lz4_rem2_le sp1.toNat litLen.toNat srcLen.toNat (by omega) hsrcLen64 hremGe2
      omega)
    let o1B := srcSlice[sp1.toNat + litLen.toNat + 1]'(by
      rw [List.length_take_of_le hsrcLe]
      have := lz4_rem2_le sp1.toNat litLen.toNat srcLen.toNat (by omega) hsrcLen64 hremGe2
      omega)
    sp1.toNat + litLen.toNat + 2 ≤ srcLen.toNat ∧
      r1.length = srcLen.toNat - sp1.toNat ∧
      r1.drop litLen.toNat = o0B :: o1B :: srcSlice.drop (sp1.toNat + litLen.toNat + 2) ∧
      (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (sp1 + litLen).toNat).take 1))) +
        256 * BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (sp1 + litLen + 1#64).toNat).take 1)))).toNat =
        o0B.toNat + 256 * o1B.toNat ∧
      o0B.toNat + 256 * o1B.toNat ≠ 0 ∧
      o0B.toNat + 256 * o1B.toNat ≤ dp.toNat + litLen.toNat ∧
      (dp + litLen).toNat = dp.toNat + litLen.toNat ∧
      (sp1 + litLen + 2).toNat = sp1.toNat + litLen.toNat + 2 := by
  intro srcSlice r1 o0B o1B
  have hsliceLen : srcSlice.length = srcLen.toNat := List.length_take_of_le hsrcLe
  have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat srcLen.toNat (by omega) hsrcLen64 hremGe2
  have hr1Len : r1.length = srcLen.toNat - sp1.toNat := by
    dsimp only [r1]; rw [List.length_drop, hsliceLen]
  rcases lz4_match_off16_decomp sp1 litLen srcLen hsrcLe hrem2 with
    ⟨hr2Cons, ho0Eq, ho1Eq, hoffNat⟩
  rcases lz4_decomp_off16_guards (show dp.toNat + litLen.toNat < 2 ^ 64 by omega)
    ho0Eq ho1Eq hoffNat hne0 hleDp with ⟨hoffNe0, hoffLeDp⟩
  have hdp2 : (dp + litLen).toNat = dp.toNat + litLen.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hsp2Add : (sp1 + litLen + 2).toNat = sp1.toNat + litLen.toNat + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (show sp1.toNat + litLen.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨hrem2, hr1Len, hr2Cons, hoffNat, hoffNe0, hoffLeDp, hdp2, hsp2Add⟩

theorem lz4DecompressBlock_wp (Γ : Env)
    (hCopy : Env.Has Γ "lz4_copy_match" lz4CopyMatchSpec) :
    ∀ xs m Q X, lz4DecompressBlockSpec xs m Q X →
      Func.wp Γ lz4_decompress_block_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, dstPtr, dstCap, ⟨⟩⟩ mem Q X
    ⟨src, dst, R, hsrcLe, hsrcFit, hdstLe, hdstFit, hm, hQ⟩
  unfold Func.wp lz4_decompress_block_body
  let srcSlice := src.take srcLen.toNat
  have hsliceLen : srcSlice.length = srcLen.toNat := List.length_take_of_le hsrcLe
  have hsrcLen64 : srcLen.toNat < 2 ^ 64 := srcLen.isLt
  sym =>
    fsteps_nogrp
    · tactic =>
        exact lz4_decomp_err_post hQ rfl hm (fun out hout => by
          have : srcSlice = [] := by simp [srcSlice, hc]
          change lz4Decode srcSlice = some out at hout
          rw [this] at hout
          simp [lz4Decode, lz4DecodeLoop] at hout)
    · tactic =>
        exact lz4_decomp_err_post hQ rfl hm (fun out hout ⟨_, hne⟩ => hne hc)
    · ftactic =>
        have hdstCap64 : dstCap.toNat < 2 ^ 64 - 1 := by
          have : dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 := hc
          have hlt := dstCap.isLt
          have heq : ¬ dstCap.toNat = 2 ^ 64 - 1 := fun h =>
            this (BitVec.eq_of_toNat_eq (by simpa using h))
          omega
        refine wp_loop_inv (ts := [i64, i64])
          (fun (sp, dp, ()) ml => ∃ dstCur : List UInt8,
            sp.toNat ≤ srcLen.toNat ∧
            dp.toNat ≤ dstCap.toNat ∧
            dstCur.length = dst.length ∧
            lz4Decode srcSlice = lz4DecodeLoop (dstCur.take dp.toNat) (srcSlice.drop sp.toNat) ∧
            (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ R) ml)
          (fun (sp, _, ()) _ => srcLen.toNat - sp.toNat)
          (fun J hJ => ?_)
          (fun J (sp, dp, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨dst, Nat.zero_le _, Nat.zero_le _, rfl, rfl, hm⟩
        · rcases hi with ⟨dstCur, hspLe, hdpLe, hdstLen, hdec, hmc⟩
          sym =>
            fsteps_nogrp
            · tactic =>
                have hspEq : sp.toNat = srcLen.toNat := by bv_omega
                exact lz4_decomp_err_post hQ hdstLen hmc (fun out hout _ => by
                  have hdrop : srcSlice.drop sp.toNat = [] :=
                    List.drop_eq_nil_of_le (by rw [hsliceLen, hspEq]; exact Nat.le_refl _)
                  rw [hdrop] at hdec
                  simp [lz4DecodeLoop] at hdec
                  rw [hdec] at hout
                  cases hout)
            · tactic =>
                have hspLt : sp.toNat < srcLen.toNat := by bv_omega
                have hsrcLt : sp.toNat < src.length := by omega
                have hsp1_lt64 : sp.toNat + 1 < 2 ^ 64 := by omega
                let tokB := srcSlice[sp.toNat]'(by omega)
                have hr0Cons : srcSlice.drop sp.toNat = tokB :: srcSlice.drop (sp.toNat + 1) :=
                  List.drop_eq_getElem_cons (by omega)
                have hsubRaw : (2 ^ 64 - dp.toNat + dstCap.toNat) % 2 ^ 64 =
                    dstCap.toNat - dp.toNat := raw_sub_mod hdpLe (by omega)
                have houtLen : (dstCur.take dp.toNat).length = dp.toNat :=
                  List.length_take_of_le (by omega)
                have htokEq : UInt8.ofBitVec (BitVec.ofInt 8 (Int.ofBytes
                    ((src.drop sp.toNat).take 1))) = tokB := by
                  rw [FC.ofInt_ofBytes_take1 src _ hsrcLt]
                  simp [tokB, srcSlice, List.getElem_take]
                rw [bv64_zext8_shr4, htokEq, hsubRaw] at hc
                exact lz4_decomp_err_post hQ hdstLen hmc (fun out hout ⟨_, _⟩ => by
                  change lz4Decode srcSlice = some out at hout
                  rw [hdec, hr0Cons] at hout
                  have hlt := lz4DecodeLoop_lit_ge _ tokB _ dstCap.toNat (tokB.toNat >>> 4)
                    (fun litLen r1 hLit => by
                      split at hLit
                      · rename_i heq15
                        have h15Nat : tokB.toNat >>> 4 = 15 := by
                          simpa using beq_iff_eq.mp heq15
                        rw [h15Nat]
                        exact lz4ReadExtLen_acc_le hLit
                      · cases hLit; exact Nat.le_refl _)
                    (by rw [houtLen]; exact hc) hout
                  omega)
            · tactic =>
                have hspLt : sp.toNat < srcLen.toNat := by bv_omega
                have hsrcLt : sp.toNat < src.length := by omega
                have hsp1_lt64 : sp.toNat + 1 < 2 ^ 64 := by omega
                let tokB := srcSlice[sp.toNat]'(by omega)
                let r0 := srcSlice.drop (sp.toNat + 1)
                have hr0Cons : srcSlice.drop sp.toNat = tokB :: r0 :=
                  List.drop_eq_getElem_cons (by omega)
                have hsubRaw : (2 ^ 64 - dp.toNat + dstCap.toNat) % 2 ^ 64 =
                    dstCap.toNat - dp.toNat := raw_sub_mod hdpLe (by omega)
                have houtLen : (dstCur.take dp.toNat).length = dp.toNat :=
                  List.length_take_of_le (by omega)
                have htokEq : UInt8.ofBitVec (BitVec.ofInt 8 (Int.ofBytes
                    ((src.drop sp.toNat).take 1))) = tokB := by
                  rw [FC.ofInt_ofBytes_take1 src _ hsrcLt]
                  simp [tokB, srcSlice, List.getElem_take]
                have hlitBaseLe : tokB.toNat >>> 4 ≤ dstCap.toNat - dp.toNat := by
                  rw [bv64_zext8_shr4, htokEq, hsubRaw] at hc
                  omega
                let litRes := if (tokB.toNat >>> 4 == 15) = true then
                  lz4ReadExtLen 15 r0 else some (tokB.toNat >>> 4, r0)
                sym =>
                  ftactic =>
                    refine wp_join_group
                      (fun (sp1, litLen, ()) ml2 =>
                        ml2 = ml ∧
                        sp.toNat + 1 ≤ sp1.toNat ∧ sp1.toNat ≤ srcLen.toNat ∧
                        litLen.toNat ≤ dstCap.toNat - dp.toNat ∧
                        litRes = some (litLen.toNat, srcSlice.drop sp1.toNat))
                      (fun B (sp1, litLen, ()) ml2 ⟨rfl, hsp1Ge, hsp1Le, hlitLe, hlitSome⟩ => by
                        let r1 := srcSlice.drop sp1.toNat
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hr1Sub : (2 ^ 64 - sp1.toNat + srcLen.toNat) % 2 ^ 64 =
                                  srcLen.toNat - sp1.toNat := raw_sub_mod hsp1Le (by omega)
                              rw [hr1Sub] at hc
                              exact lz4_decomp_err_post hQ hdstLen hmc (fun out hout _ => by
                                change lz4Decode srcSlice = some out at hout
                                rw [hdec, hr0Cons,
                                  lz4DecodeLoop_lit_short _ tokB r0 litLen.toNat r1 hlitSome
                                    (by simp [r1, List.length_drop, hsliceLen]; exact hc)] at hout
                                cases hout)
                          · tactic =>
                              have hr1Sub : (2 ^ 64 - sp1.toNat + srcLen.toNat) % 2 ^ 64 =
                                  srcLen.toNat - sp1.toNat := raw_sub_mod hsp1Le (by omega)
                              have hlitLeRem : litLen.toNat ≤ srcLen.toNat - sp1.toNat := by
                                rw [hr1Sub] at hc; omega
                              sym =>
                                ftactic =>
                                  refine wp_loop_inv (ts := [i64])
                                    (fun (li, ()) ml3 => ∃ dstCur2 : List UInt8,
                                      dstCur2.length = dst.length ∧
                                      li.toNat ≤ litLen.toNat ∧
                                      dstCur2.take (dp.toNat + li.toNat) =
                                        dstCur.take dp.toNat ++ r1.take li.toNat ∧
                                      (bytes srcPtr src ⋆ bytes dstPtr dstCur2 ⋆ R) ml3)
                                    (fun (li, ()) _ => litLen.toNat - li.toNat)
                                    (fun J2 hJ2 => ?_)
                                    (fun J2 (li, ()) ml3 hi2 ih2 => ?_)
                                  · sym =>
                                      fsteps
                                      tactic => exact ⟨dstCur, hdstLen, Nat.zero_le _, by simp, hmc⟩
                                  · rcases hi2 with ⟨dstCur2, hdstLen2, hliLe, hpref2, hmc2⟩
                                    sym =>
                                      fsteps
                                      · tactic =>
                                          have h1 : (li + 1).toNat = li.toNat + 1 := by
                                            rw [BitVec.toNat_add,
                                              show (1 : BitVec 64).toNat = 1 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          omega
                                      · tactic =>
                                          have h1 : (li + 1).toNat = li.toNat + 1 := by
                                            rw [BitVec.toNat_add,
                                              show (1 : BitVec 64).toNat = 1 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hspLi : (sp1 + li).toNat = sp1.toNat + li.toNat := by
                                            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                          have hdpLi : (dp + li).toNat = dp.toNat + li.toNat := by
                                            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                          have hsrcLt2 : sp1.toNat + li.toNat < src.length := by
                                            omega
                                          rename_i m_nxt pk pk_h hpk hm_nxt
                                          refine ⟨pk, by rw [hpk, hdstLen2], by omega, ?_,
                                            by framecalc using hm_nxt⟩
                                          rw [h1, pk_h, hdpLi]
                                          exact lz4_lit_copy_pref hdstLen2 (by omega) hsrcLt2
                                            rfl (by omega) hsrcLe hpref2
                                            (by
                                              change UInt8.ofBitVec (BitVec.ofInt 8 (Int.ofBytes
                                                ((src.drop (sp1 + li).toNat).take 1))) =
                                                src[sp1.toNat + li.toNat]'hsrcLt2
                                              rw [hspLi, FC.ofInt_ofBytes_take1 src _ hsrcLt2])
                                      · tactic =>
                                          exact lz4_decomp_lit_final_post hQ hsrcLe hdstCap64
                                            hdpLe hsp1Le hlitLe hlitLeRem hdstLen2 hpref2
                                            (by bv_omega) (by bv_omega) houtLen rfl hr0Cons
                                            hdec hlitSome hmc2
                                      · tactic =>
                                          exact lz4_decomp_rem1_err hQ hsrcLe hsrcLen64 hsp1Le
                                            hlitLeRem hdstLen2 rfl hr0Cons hdec hlitSome hmc2
                                            (by assumption) (by assumption)
                                      · tactic =>
                                          exact lz4_decomp_off_err hQ hsrcLe hsrcLen64 hsp1Le
                                            hlitLeRem hdstLen2 rfl hr0Cons hdec hlitSome hmc2
                                            (by assumption) (fun o0B o1B _ _ hoffNat =>
                                              Or.inl (by have h2 := congrArg BitVec.toNat hc
                                                         rw [hoffNat] at h2; exact h2))
                                      · tactic =>
                                          exact lz4_decomp_off_err hQ hsrcLe hsrcLen64 hsp1Le
                                            hlitLeRem hdstLen2 rfl hr0Cons hdec hlitSome hmc2
                                            (by assumption) (fun o0B o1B ho0Eq ho1Eq _ => by
                                              rw [lz4_off16_raw_mod ho0Eq ho1Eq,
                                                Nat.mod_eq_of_lt
                                                  (show dp.toNat + litLen.toNat < 2 ^ 64 by omega)]
                                                at hc
                                              exact Or.inr (by rw [houtLen]; exact hc))
                                      · tactic =>
                                          exact lz4_decomp_ml_err hQ hsrcLe hsrcLen64 hdstCap64
                                            hdpLe hsp1Le hlitLe hlitLeRem hdstLen2 houtLen rfl
                                            hr0Cons htokEq hdec hlitSome hmc2 (by assumption)
                                            (by assumption)
                                      · tactic =>
                                          have hliEq : li.toNat = litLen.toNat := by bv_omega
                                          have hpref : dstCur2.take (dp.toNat + litLen.toNat) =
                                              dstCur.take dp.toNat ++ r1.take litLen.toNat := by
                                            simpa [hliEq] using hpref2
                                          let o0B := srcSlice[sp1.toNat + litLen.toNat]'(by
                                            have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat
                                              srcLen.toNat (by omega) hsrcLen64 (by assumption)
                                            omega)
                                          let o1B := srcSlice[sp1.toNat + litLen.toNat + 1]'(by
                                            have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat
                                              srcLen.toNat (by omega) hsrcLen64 (by assumption)
                                            omega)
                                          let r3 := srcSlice.drop (sp1.toNat + litLen.toNat + 2)
                                          rcases lz4_decomp_match_facts sp1 litLen srcLen dp dstCap
                                            hsrcLe hsrcLen64 hdstCap64 hdpLe hsp1Le hlitLe hlitLeRem
                                            (by assumption) (by assumption) (by assumption) with
                                            ⟨hrem2, hr1Len, hr2Cons, hoffNat, hoffNe0, hoffLeDp,
                                              hdp2, hsp2Add⟩
                                          have h15ml : tokB.toNat &&& 0xF = 15 := by
                                            have h2 := congrArg BitVec.toNat hc
                                            rw [bv64_zext8_and15, htokEq] at h2; exact h2
                                          have hmlBaseLe :
                                              19 ≤ dstCap.toNat - (dp.toNat + litLen.toNat) := by
                                            have h2 : ¬ (2 ^ 64 -
                                                (dp.toNat + litLen.toNat) % 2 ^ 64 +
                                                dstCap.toNat) % 2 ^ 64 <
                                                ((BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                                  ((src.drop sp.toNat).take 1))) &&& 15).toNat +
                                                  BitVec.toNat (4 : BitVec 64)) % 2 ^ 64 := by
                                              assumption
                                            rw [lz4_sub_add_mod dp.toNat litLen.toNat
                                                dstCap.toNat (by omega) (by omega),
                                              bv64_zext8_and15, htokEq, h15ml,
                                              show BitVec.toNat (4 : BitVec 64) = 4 from rfl,
                                              Nat.mod_eq_of_lt (show 19 < 2 ^ 64 by decide)] at h2
                                            omega
                                          have herr := lz4_decomp_ml15_err hQ hr1Len hlitLeRem
                                            hdstLen2 houtLen hr0Cons hdec hlitSome hr2Cons
                                            h15ml hmc2
                                          dsimp only
                                          exact lz4_decomp_ext_loop_wp Γ Q X 19 (dp + litLen)
                                            (sp1 + litLen + 2)
                                            ((BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                              ((src.drop sp.toNat).take 1))) &&& 15) + 4)
                                            r3 J (by framecalc using hmc2) hsrcLe hsrcFit
                                            hsrcLen64 hdstCap64
                                            (by rw [hdp2]; omega) (by rw [hsp2Add]; exact hrem2)
                                            (bv64_ml15_add4 (by assumption))
                                            (by rw [hdp2]; exact hmlBaseLe)
                                            (by rw [hsp2Add]) herr.1
                                            (fun lb hlb hgt =>
                                              herr.2 lb hlb (by rw [hdp2] at hgt; exact hgt))
                                            (fun (spCur, mlCur) hspC1 hspC2 hmlC hmM => by
                                              apply (by assumption : ∀ xs m', _ → J xs m')
                                              dsimp only at hspC1 hspC2 hmlC hmM
                                              rw [hsp2Add] at hspC1; rw [hdp2] at hmlC
                                              exact lz4_decomp_copy_match_tail Γ Q X hCopy
                                                (dp + litLen)
                                                (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                                  ((src.drop (sp1 + litLen).toNat).take 1))) +
                                                  256 * BitVec.setWidth 64 (BitVec.ofInt 8
                                                    (Int.ofBytes
                                                      ((src.drop
                                                        (sp1 + litLen + 1#64).toNat).take 1))))
                                                spCur mlCur
                                                (dstCur.take dp.toNat ++ r1.take litLen.toNat)
                                                hdstLen2 hdstFit (by rw [hdp2]; omega)
                                                ⟨by rw [hoffNat]; omega,
                                                  by rw [hdp2, hoffNat]; exact hoffLeDp⟩
                                                (by rw [hdp2]; exact hpref) hmc2
                                                (fun dstCur3 m3 hlen3 hcp3 hm3 => by
                                                  rw [hdp2, hoffNat] at hcp3
                                                  have hmxt :
                                                      (if ((tokB.toNat &&& 0xF) == 15) = true then
                                                        lz4ReadExtLen ((tokB.toNat &&& 0xF) + 4) r3
                                                      else some ((tokB.toNat &&& 0xF) + 4, r3)) =
                                                      some (mlCur.toNat,
                                                        srcSlice.drop spCur.toNat) := by
                                                    rw [ite_eq_left (by simp [h15ml]), h15ml]
                                                    exact hmM
                                                  obtain ⟨hdp3Cap, hdecN⟩ := lz4_decomp_after_match
                                                    hdp2 hdstCap64 hmlC hlitLeRem hr1Len houtLen
                                                    hoffNe0 hoffLeDp hlitSome hr2Cons hmxt hdec
                                                    hr0Cons hcp3
                                                  exact ih _ m3 (by dsimp only; omega)
                                                    ⟨dstCur3, hspC2, hdp3Cap, hlen3, hdecN, hm3⟩))
                                      · tactic =>
                                          have hliEq : li.toNat = litLen.toNat := by bv_omega
                                          have hpref : dstCur2.take (dp.toNat + litLen.toNat) =
                                              dstCur.take dp.toNat ++ r1.take litLen.toNat := by
                                            simpa [hliEq] using hpref2
                                          let o0B := srcSlice[sp1.toNat + litLen.toNat]'(by
                                            have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat
                                              srcLen.toNat (by omega) hsrcLen64 (by assumption)
                                            omega)
                                          let o1B := srcSlice[sp1.toNat + litLen.toNat + 1]'(by
                                            have hrem2 := lz4_rem2_le sp1.toNat litLen.toNat
                                              srcLen.toNat (by omega) hsrcLen64 (by assumption)
                                            omega)
                                          let r3 := srcSlice.drop (sp1.toNat + litLen.toNat + 2)
                                          rcases lz4_decomp_match_facts sp1 litLen srcLen dp dstCap
                                            hsrcLe hsrcLen64 hdstCap64 hdpLe hsp1Le hlitLe hlitLeRem
                                            (by assumption) (by assumption) (by assumption) with
                                            ⟨hrem2, hr1Len, hr2Cons, hoffNat, hoffNe0, hoffLeDp,
                                              hdp2, hsp2Add⟩
                                          have hne15ml : tokB.toNat &&& 0xF ≠ 15 := by
                                            intro heq; apply hc; apply BitVec.eq_of_toNat_eq
                                            rw [bv64_zext8_and15, htokEq]; exact heq
                                          have hltF : tokB.toNat &&& 0xF < 16 :=
                                            Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                                          have hmlNat :
                                              ((BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                                ((src.drop sp.toNat).take 1))) &&& 15) + 4).toNat =
                                                (tokB.toNat &&& 0xF) + 4 := by
                                            rw [BitVec.toNat_add, bv64_zext8_and15, htokEq,
                                              show (4 : BitVec 64).toNat = 4 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hmlLe : (tokB.toNat &&& 0xF) + 4 ≤
                                              dstCap.toNat - (dp.toNat + litLen.toNat) := by
                                            have h2 : ¬ (2 ^ 64 -
                                                (dp.toNat + litLen.toNat) % 2 ^ 64 +
                                                dstCap.toNat) % 2 ^ 64 <
                                                ((BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                                  ((src.drop sp.toNat).take 1))) &&& 15).toNat +
                                                  BitVec.toNat (4 : BitVec 64)) % 2 ^ 64 := by
                                              assumption
                                            rw [lz4_sub_add_mod dp.toNat litLen.toNat dstCap.toNat
                                                (by omega) (by omega),
                                              bv64_zext8_and15, htokEq,
                                              show BitVec.toNat (4 : BitVec 64) = 4 from rfl,
                                              Nat.mod_eq_of_lt (by omega)] at h2
                                            omega
                                          exact lz4_decomp_copy_match_tail Γ Q X hCopy
                                            (dp + litLen)
                                            (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                              ((src.drop (sp1 + litLen).toNat).take 1))) +
                                              256 * BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                              ((src.drop (sp1 + litLen + 1#64).toNat).take 1))))
                                            (sp1 + litLen + 2)
                                            ((BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                              ((src.drop sp.toNat).take 1))) &&& 15) + 4)
                                            (dstCur.take dp.toNat ++ r1.take litLen.toNat)
                                            hdstLen2 hdstFit (by rw [hdp2, hmlNat]; omega)
                                            ⟨by rw [hoffNat]; omega,
                                              by rw [hdp2, hoffNat]; exact hoffLeDp⟩
                                            (by rw [hdp2]; exact hpref) hmc2
                                            (fun dstCur3 m3 hlen3 hcp3 hm3 => by
                                              rw [hdp2, hoffNat] at hcp3
                                              have hbf : ((tokB.toNat &&& 0xF) == 15) = false :=
                                                beq_false_of_ne hne15ml
                                              have hmxt :
                                                  (if ((tokB.toNat &&& 0xF) == 15) = true then
                                                    lz4ReadExtLen ((tokB.toNat &&& 0xF) + 4) r3
                                                  else some ((tokB.toNat &&& 0xF) + 4, r3)) =
                                                  some ((((BitVec.setWidth 64 (BitVec.ofInt 8
                                                    (Int.ofBytes ((src.drop sp.toNat).take 1))) &&&
                                                    15) + 4)).toNat,
                                                    srcSlice.drop (sp1 + litLen + 2).toNat) := by
                                                rw [ite_eq_right (by simp [hbf]), hmlNat, hsp2Add]
                                              obtain ⟨hdp3Cap, hdecN⟩ := lz4_decomp_after_match
                                                hdp2 hdstCap64 (by rw [hmlNat]; omega) hlitLeRem
                                                hr1Len houtLen hoffNe0 hoffLeDp hlitSome hr2Cons
                                                hmxt hdec hr0Cons hcp3
                                              exact ih _ m3 (by dsimp only; rw [hsp2Add]; omega)
                                                ⟨dstCur3, by rw [hsp2Add]; exact hrem2, hdp3Cap,
                                                  hlen3, hdecN, hm3⟩))
                      (fun B hB => ?_)
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have h15 : tokB.toNat >>> 4 = 15 := by
                            have h2 := congrArg BitVec.toNat hc
                            rw [bv64_zext8_shr4, htokEq] at h2
                            exact h2
                          have hsp1 : (sp + 1).toNat = sp.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt hsp1_lt64]
                          have hmlInit :
                              (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                ((src.drop sp.toNat).take 1))) >>> 4).toNat = 15 := by
                            rw [bv64_zext8_shr4, htokEq, h15]
                          dsimp only
                          exact lz4_decomp_ext_loop_wp Γ Q X 15 dp (sp + 1)
                            (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                              ((src.drop sp.toNat).take 1))) >>> 4)
                            r0 B (by framecalc using hmc) hsrcLe hsrcFit hsrcLen64 hdstCap64
                            hdpLe (by rw [hsp1]; exact hspLt) hmlInit
                            (by rw [← h15]; exact hlitBaseLe)
                            (by rw [hsp1])
                            (fun hnone => lz4_decomp_err_post hQ hdstLen hmc (fun out hout _ => by
                              change lz4Decode srcSlice = some out at hout
                              rw [hdec, hr0Cons,
                                lz4DecodeLoop_lit_none _ tokB r0
                                  (by simp [h15, hnone])] at hout
                              cases hout))
                            (fun lb hlb hgt =>
                              lz4_decomp_err_post hQ hdstLen hmc (fun out hout ⟨_, _⟩ => by
                                change lz4Decode srcSlice = some out at hout
                                rw [hdec, hr0Cons] at hout
                                have hlt := lz4DecodeLoop_lit_ge _ tokB r0 dstCap.toNat lb
                                  (fun litLen r1 hLit => by
                                    simp only [h15, beq_self_eq_true, ↓reduceIte] at hLit
                                    exact hlb litLen r1 hLit)
                                  (by rw [houtLen]; exact hgt) hout
                                omega))
                            (fun p hsp1Ge hsp1Le hlitLe hlitSome => by
                              apply hB
                              rw [hsp1] at hsp1Ge
                              refine ⟨rfl, hsp1Ge, hsp1Le, by omega, ?_⟩
                              dsimp only [litRes]
                              rw [ite_eq_left (by simp [h15])]
                              exact hlitSome)
                      · tactic =>
                          have hne15 : ¬ (tokB.toNat >>> 4 = 15) := by
                            intro heq
                            apply hc
                            apply BitVec.eq_of_toNat_eq
                            rw [bv64_zext8_shr4, htokEq]
                            exact heq
                          have hsp1 : (sp + 1).toNat = sp.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt hsp1_lt64]
                          refine ⟨rfl, by omega, by omega, ?_, ?_⟩
                          · rw [bv64_zext8_shr4, htokEq]; exact hlitBaseLe
                          · have hbf : (tokB.toNat >>> 4 == 15) = false := beq_false_of_ne hne15
                            dsimp only [litRes]
                            rw [hbf]
                            simp only [Bool.false_eq_true, ↓reduceIte, r0]
                            rw [hsp1, bv64_zext8_shr4, htokEq]

end

end LeanQbe.T.Examples.Codecs

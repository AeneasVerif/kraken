/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_cert_verify_sig_input` (`Proofs.Ssl.Tls13Both`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem bt_getHash_length {bt : BufferedTranscript} {h : Tls13Hash} {th : List UInt8}
    (hmd : bt.md? = some h) (hgh : bt.getHash = some th) : th.length = h.digestLen := by
  unfold BufferedTranscript.getHash at hgh
  by_cases herr : bt.err
  · rw [ite_eq_left herr] at hgh; contradiction
  · rw [ite_eq_right herr, hmd] at hgh
    simp only [Option.map_some, Option.some.injEq] at hgh
    rw [← hgh]; exact h.hash_length bt.hashedMsgs

private theorem sep_carry_ro_disj {P R : Mem 64 → Prop} {roMem m : Mem 64}
    (hdisj : m.inter roMem = ∅) (hm : (P ⋆ R) m) :
    (P ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  have hm2 : m2.inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
  exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2, hm2⟩

private theorem sep_restore_ro_disj {P R : Mem 64 → Prop} {roMem m' : Mem 64}
    (hP : ∀ m1, P m1 → m1.inter roMem = ∅)
    (hm' : (P ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m') :
    m'.inter roMem = ∅ ∧ (P ⋆ R) m' := by
  rcases sep_iff.mp hm' with ⟨m1, m2, hu, hd, h1, h2, hd2⟩
  refine ⟨mem_inter_empty_iff.mpr fun k hk => ?_, sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩⟩
  rw [← hu] at hk
  rcases ExtHashMap.mem_union_iff.mp hk with h1k | h2k
  · exact mem_inter_empty_iff.mp (hP m1 h1) k h1k
  · exact mem_inter_empty_iff.mp hd2 k h2k

private theorem region_inter_ro_of_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {roMem m : Mem 64} (hdisj : m.inter roMem = ∅) (hm : (region p n ⋆ R) m) :
    ∀ bs : List UInt8, bs.length = n → (bs.At p).inter roMem = ∅ := by
  rcases sep_iff.mp hm with ⟨_, _, hu, _, ⟨bs0, hl0, rfl⟩, _⟩
  intro bs hl
  exact mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr
      (Or.inl (by simpa [mem_At_iff, hl0, hl] using hk)))

private theorem cert_verify_loop_set (k : Nat) (out0 th : List UInt8)
    (houtL : out0.length = 98 + th.length) (hklt : k < 64) :
    (List.replicate k (0x20 : UInt8) ++ (out0.take 98).drop k ++ th).set k 0x20 =
      List.replicate (k + 1) (0x20 : UInt8) ++ (out0.take 98).drop (k + 1) ++ th := by
  have hcurL : (List.replicate k (0x20 : UInt8) ++ (out0.take 98).drop k ++ th).length =
      98 + th.length := by
    simp only [List.length_append, List.length_replicate, List.length_drop,
      List.length_take_of_le (by omega : 98 ≤ out0.length)]; omega
  rw [List.set_eq_take_append_cons_drop, ite_eq_left (by omega)]
  have htk : (List.replicate k (0x20 : UInt8) ++ (out0.take 98).drop k ++ th).take k =
      List.replicate k 0x20 := by
    rw [List.append_assoc, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  have hdr : (List.replicate k (0x20 : UInt8) ++ (out0.take 98).drop k ++ th).drop (k + 1) =
      (out0.take 98).drop (k + 1) ++ th := by
    rw [List.append_assoc, List.drop_append]
    have hlk : (List.replicate k (0x20 : UInt8)).length = k := List.length_replicate
    rw [List.drop_of_length_le (by omega), List.nil_append, hlk,
      show k + 1 - k = 1 by omega, List.drop_append_of_le_length (by simp [houtL]; omega),
      List.drop_drop]
  rw [htk, hdr, List.replicate_succ', List.append_assoc, List.append_assoc]; rfl

/-- Unified WP soundness proof of `bssl_tls13_cert_verify_sig_input` against
`bsslTls13CertVerifySigInputSpec ro`. -/
public theorem bssl_tls13_cert_verify_sig_input_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : Tls13BothRo ro)
    (hGet : Γ.Has "bssl_transcript_get_hash" (bsslTranscriptGetHashSpec ro))
    (hMcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslTls13CertVerifySigInputSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_cert_verify_sig_input_body a m Q X := by
  rintro ⟨hsPtr, isSrv, outPtr, outLenPtr, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, R0, _, hm0, hTrMem, hbody⟩
  obtain ⟨sPtr, cPtr, R_s, R_c, hSAddr, hCAddr, hSro, hCro⟩ := tls13BothRo_cert_verify_labels hRo
  unfold Func.wpRoInd bssl_tls13_cert_verify_sig_input_body
  cases hgh : bt.getHash with
  | none =>
    rw [hgh] at hbody; dsimp only at hbody
    sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_call_m hGet ?_
      dsimp only [vals, Arg.val, bsslTranscriptGetHashSpec]
      have hfTr := sep_slice_focus hsPtr hs.toBytes 2752 48 248 R0 m
        (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm0
      rw [SSL_HANDSHAKE.slice_transcript] at hfTr
      refine ⟨hs.transcript, bt, cid?, _, hTrMem,
        by simpa [show (BitVec.ofNat 64 48 : BitVec 64) = 48#64 from rfl] using hfTr, ?_⟩
      rw [hgh]; dsimp only
      sym => fsteps_nogrp
  | some th =>
    rw [hgh] at hbody; dsimp only at hbody
    rcases hbody with ⟨h, R, hmd, hdisj, hm, hQ⟩
    have hthLen : th.length = h.digestLen := bt_getHash_length hmd hgh
    have hdigRange : h.digestLen = 32 ∨ h.digestLen = 48 := by
      cases h <;> simp [Tls13Hash.digestLen]
    have hmax : 98 + h.digestLen < 2 ^ 64 := by omega
    have hHsRo : (hs.At hsPtr).inter ro.mem = ∅ :=
      region_inter_ro_of_sep hdisj
        (eq_At_to_region_sep (SSL_HANDSHAKE.toBytes_length hs) (by fperm hm))
        hs.toBytes (SSL_HANDSHAKE.toBytes_length hs)
    have hOutRo : ∀ bs : List UInt8, bs.length = 98 + h.digestLen →
        (bs.At outPtr).inter ro.mem = ∅ :=
      region_inter_ro_of_sep hdisj (by fperm hm : (region outPtr (98 + h.digestLen) ⋆ _) m)
    have hLenRo : ∀ v : BitVec 64, ((Int.toBytes 8 v.toInt).At outLenPtr).inter ro.mem = ∅ :=
      fun v => region_inter_ro_of_sep (p := outLenPtr) (n := 8)
        (R := Eq (hs.At hsPtr) ⋆ region outPtr (98 + h.digestLen) ⋆ R) hdisj (by fperm hm)
        (Int.toBytes 8 v.toInt) (Int.toBytes_length 8 _)
    have hmCarry := sep_carry_ro_disj (roMem := ro.mem) hdisj
      (by fperm hm : ((Eq (hs.At hsPtr) ⋆ region outPtr (98 + h.digestLen) ⋆
        region outLenPtr 8) ⋆ R) m)
    let R' : Mem 64 → Prop := fun mr => R mr ∧ mr.inter ro.mem = ∅
    have hm1 : (Eq (hs.At hsPtr) ⋆ region outPtr (98 + h.digestLen) ⋆
        region outLenPtr 8 ⋆ R') m := by fperm hmCarry
    have hspOut : region outPtr (98 + h.digestLen) =
        (region outPtr 98 ⋆ region (outPtr + 98#64) h.digestLen) :=
      region_split (by omega)
    have hOut0 : ∃ out0 : List UInt8, out0.length = 98 + h.digestLen ∧
        (Eq (hs.At hsPtr) ⋆ Eq (out0.At outPtr) ⋆ region outLenPtr 8 ⋆ R') m := by
      have h1 : (region outPtr (98 + h.digestLen) ⋆ (Eq (hs.At hsPtr) ⋆
          region outLenPtr 8 ⋆ R')) m := by fperm hm1
      rcases sep_iff.mp h1 with ⟨_, m2, hu, hd, ⟨out0, hl0, rfl⟩, h2⟩
      exact ⟨out0, hl0, by have := sep_iff.mpr ⟨_, m2, hu, hd, rfl, h2⟩; fperm this⟩
    rcases hOut0 with ⟨out0, houtL, hmOut0⟩
    clear hm0 hm hmCarry hm1
    sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_call_m hGet ?_
      dsimp only [vals, Arg.val, bsslTranscriptGetHashSpec]
      have hfTr := sep_slice_focus hsPtr hs.toBytes 2752 48 248
        (Eq (out0.At outPtr) ⋆ region outLenPtr 8 ⋆ R') m
        (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hmOut0)
      rw [SSL_HANDSHAKE.slice_transcript] at hfTr
      have hfOut := sep_slice_focus outPtr out0 (98 + h.digestLen) 98 h.digestLen
        (Eq (hs.transcript.toBytes.At (hsPtr + 48#64)) ⋆
          Eq ((hs.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
          Eq ((hs.toBytes.take 48).At hsPtr) ⋆ region outLenPtr 8 ⋆ R') m
        houtL (by omega) hmax (by fperm hfTr)
      have hfOutReg := eq_At_to_region_sep (n := h.digestLen)
        (List.length_take_of_le (by simp [houtL])) hfOut
      refine ⟨hs.transcript, bt, cid?, _, hTrMem,
        by simpa [show (BitVec.ofNat 64 48 : BitVec 64) = 48#64 from rfl] using hfTr, ?_⟩
      rw [hgh]
      refine ⟨h, _, hmd, hdisj,
        by simpa [show (BitVec.ofNat 64 48 : BitVec 64) = 48#64 from rfl,
          show (BitVec.ofNat 64 98 : BitVec 64) = 98#64 from rfl] using
          (by fperm hfOutReg : (Eq (hs.transcript.At (hsPtr + BitVec.ofNat 64 48)) ⋆
            region (outPtr + BitVec.ofNat 64 98) h.digestLen ⋆ region outLenPtr 8 ⋆ _) m),
        fun m1 hm1' => ?_⟩
      have hrOut := sep_slice_repack outPtr out0 th (out0.take 98 ++ th) (98 + h.digestLen) 98
        h.digestLen (Eq (hs.transcript.At (hsPtr + 48#64)) ⋆
          Eq ((hs.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
          Eq ((hs.toBytes.take 48).At hsPtr) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R') m1
        houtL hthLen (by omega) hmax
        (by rw [List.drop_of_length_le (by omega), List.append_nil])
        (by fperm hm1')
      have hrHs := sep_slice_repack hsPtr hs.toBytes hs.transcript.toBytes hs.toBytes 2752 48 248
        (Eq ((out0.take 98 ++ th).At outPtr) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R') m1
        (SSL_HANDSHAKE.toBytes_length hs) (SSL_TRANSCRIPT.toBytes_length hs.transcript) (by decide)
        (by decide)
        (by have ht := SSL_HANDSHAKE.set_transcript_toBytes hs hs.transcript
            simpa [SSL_HANDSHAKE.set_transcript] using ht) (by fperm hrOut)
      sym => fsteps_nogrp; ftactic =>
        let Inv : Tup Val [i64] → Mem 64 → Prop := fun (iBv, ()) mL =>
          iBv.toNat ≤ 64 ∧
          (Eq (hs.At hsPtr) ⋆
            Eq ((List.replicate iBv.toNat (0x20 : UInt8) ++
              (out0.take 98).drop iBv.toNat ++ th).At outPtr) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R') mL
        refine wpRoInd_loop_inv Inv (fun (iBv, ()) _ => 64 - iBv.toNat)
          (fun J hJ => ?_) (fun J (iBv, ()) mL hInv hIH => ?_)
        · sym => fsteps_nogrp; tactic =>
            refine ⟨Nat.zero_le _, ?_⟩
            simpa using (by fperm hrHs : (Eq (hs.At hsPtr) ⋆ Eq ((out0.take 98 ++ th).At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R') m1)
        · rcases hInv with ⟨hiLe, hmL⟩
          dsimp only [Blocks.get_here]
          let cur := List.replicate iBv.toNat (0x20 : UInt8) ++
            (out0.take 98).drop iBv.toNat ++ th
          have hcurL : cur.length = 98 + h.digestLen := by
            simp only [cur, List.length_append, List.length_replicate, List.length_drop,
              List.length_take_of_le (by omega : 98 ≤ out0.length), hthLen]; omega
          by_cases hilt : iBv.toNat < 64
          · have hst := store_byte_off outPtr cur (98 + h.digestLen) iBv.toNat 0x20#8
              (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R') mL
              hcurL (by omega) hmax (by fperm hmL)
            have hiBvEq : BitVec.ofNat 64 iBv.toNat = iBv := by
              apply BitVec.eq_of_toNat_eq; simp
            rw [hiBvEq] at hst
            have hsetEq : cur.set iBv.toNat (UInt8.ofNat (0x20#8).toNat) =
                List.replicate (iBv.toNat + 1) (0x20 : UInt8) ++
                  (out0.take 98).drop (iBv.toNat + 1) ++ th :=
              cert_verify_loop_set iBv.toNat out0 th (by omega) hilt
            have hinc : (iBv + BitVec.signExtend 64 (1 : BitVec 32)).toNat = iBv.toNat + 1 := by
              rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one, BitVec.toNat_add,
                show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
            dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
              CmpOp.evalBits, i8, i32, i64]
            refine ⟨fun _ => ⟨hst.1, ?_⟩, fun hf => ?_⟩
            · refine hIH (iBv + BitVec.signExtend 64 (1 : BitVec 32), ()) _ (by dsimp only; omega)
                ⟨by omega, ?_⟩
              rw [show BitVec.setWidth 8 (32 : BitVec 32) = 0x20#8 from rfl, hinc, ← hsetEq]
              fperm hst.2
            · exfalso
              simp only [BitVec.ult, show (64 : BitVec 64).toNat = 64 from rfl,
                decide_eq_false_iff_not] at hf
              exact hf hilt
          · have hi64 : iBv.toNat = 64 := by omega
            have hdisjL : mL.inter ro.mem = ∅ := by
              have hP : ∀ m1, (Eq (hs.At hsPtr) ⋆ Eq (cur.At outPtr) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 h.digestLen)) m1 → m1.inter ro.mem = ∅ := by
                intro m1 h1
                rcases sep_iff.mp h1 with ⟨mA, mB, hu1, _, hmA, rfl⟩
                rcases sep_iff.mp hmA with ⟨_, _, hu2, _, rfl, rfl⟩
                refine mem_inter_empty_iff.mpr fun k hk => ?_
                rw [← hu1] at hk
                rcases ExtHashMap.mem_union_iff.mp hk with hA | hB
                · rw [← hu2] at hA
                  rcases ExtHashMap.mem_union_iff.mp hA with hHs | hCur
                  · exact mem_inter_empty_iff.mp hHsRo k hHs
                  · exact mem_inter_empty_iff.mp (hOutRo cur hcurL) k hCur
                · exact mem_inter_empty_iff.mp (hLenRo _) k hB
              exact (sep_restore_ro_disj hP (by fperm hmL)).1
            let lbl := CbsCbb.asciiBytes (if isSrv ≠ 0#32 then
              "TLS 1.3, server CertificateVerify" else "TLS 1.3, client CertificateVerify")
            have hl33 : lbl.length = 33 := by
              by_cases h : isSrv ≠ 0#32 <;> simp [lbl, h] <;> decide
            have hFinish : ∀ (pCtx : BitVec 64) (Rro : Mem 64 → Prop)
                {k : Tup Val [] → Expr Val Cont [i32]},
                (Eq (lbl.At pCtx) ⋆ Rro) ro.mem →
                (∀ m2, (Eq (hs.At hsPtr) ⋆
                    Eq ((List.replicate 64 (0x20 : UInt8) ++ lbl).At outPtr) ⋆
                    cell (t := i8) (outPtr + 97#64) ((out0[97]'(by omega)).toBitVec) ⋆
                    Eq (th.At (outPtr + 98#64)) ⋆
                    cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R') m2 →
                  wpRoInd ro Γ Ψ Q X (k ()) m2) →
                wpRoInd ro Γ Ψ Q X
                  (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
                    (Arg.var (outPtr + BitVec.signExtend 64 (64 : BitVec 32)),
                      Arg.var pCtx, Arg.imm 33, ()) k) mL := by
              intro pCtx Rro k hroLbl hk
              have hf := sep_slice_focus outPtr cur (98 + h.digestLen) 64 33
                (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R') mL
                hcurL (by omega) hmax (by fperm hmL)
              have hreg := eq_At_to_region_sep (n := 33)
                (List.length_take_of_le (by rw [List.length_drop, hcurL]; omega)) hf
              refine wpRoInd_call_m hMcpy ?_
              dsimp only [vals, Arg.val, bsslMemcpyU8Spec]
              rw [show BitVec.signExtend 64 (64 : BitVec 32) = 64#64 from by decide,
                show (33 : BitVec 64) = 33#64 from rfl]
              right; right
              refine ⟨lbl, _, hl33,
                by simpa [show (BitVec.ofNat 64 64 : BitVec 64) = 64#64 from rfl] using hreg,
                Or.inr ⟨hdisjL, Rro, hroLbl⟩, fun m2 hm2 => ?_⟩
              have hrep := sep_slice_repack outPtr cur lbl
                ((List.replicate 64 (0x20 : UInt8) ++ lbl) ++
                  ([out0[97]'(by omega)] ++ th))
                (98 + h.digestLen) 64 33
                (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R') m2
                hcurL hl33 (by omega) hmax
                (by have htk : cur.take 64 = List.replicate 64 (0x20 : UInt8) := by
                      simp only [cur, hi64, List.append_assoc]
                      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
                    have hdr : cur.drop (64 + 33) = [out0[97]'(by omega)] ++ th := by
                      simp only [cur, hi64, List.append_assoc]; rw [List.drop_append]
                      have h64 : (List.replicate 64 (0x20 : UInt8)).length = 64 :=
                        List.length_replicate
                      rw [List.drop_of_length_le (by omega), List.nil_append, h64,
                        show 64 + 33 - 64 = 33 by omega,
                        List.drop_append_of_le_length (by simp [houtL]), List.drop_drop,
                        show 64 + 33 = 97 by decide, List.drop_eq_getElem_cons (by simp [houtL])]
                      simp [List.getElem_take, List.drop_of_length_le (List.length_take_le 98 out0)]
                    rw [htk, hdr, List.append_assoc])
                (by simpa [show (BitVec.ofNat 64 64 : BitVec 64) = 64#64 from rfl] using hm2)
              have hl97 : (List.replicate 64 (0x20 : UInt8) ++ lbl).length = 97 := by simp [hl33]
              rw [Mem.At_append_sep _ _ outPtr
                  (by simp only [hl97, List.length_append, List.length_singleton, hthLen]; omega),
                hl97, Mem.At_append_sep _ _ (outPtr + 97#64) (by simp [hthLen]; omega),
                List.length_singleton, byte_At_eq_cell_i8,
                show outPtr + 97#64 + 1#64 = outPtr + 98#64 by bv_omega] at hrep
              exact hk m2 (by fperm hrep)
            have hFinPerm : ∀ m3, (Eq (hs.At hsPtr) ⋆
                Eq ((List.replicate 64 (0x20 : UInt8) ++ lbl).At outPtr) ⋆
                cell (t := i8) (outPtr + 97#64) 0#8 ⋆ Eq (th.At (outPtr + 98#64)) ⋆
                cell64 outLenPtr (98#64 + BitVec.ofNat 64 h.digestLen) ⋆ R') m3 →
                (Eq (hs.At hsPtr) ⋆ Eq ((certVerifySigInput (isSrv ≠ 0#32) th).At outPtr) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ R) m3 := by
              intro m3 hm3
              have hcv : certVerifySigInput (isSrv ≠ 0#32) th =
                  (List.replicate 64 (0x20 : UInt8) ++ lbl) ++ ([0x00] ++ th) := by
                cases hd : decide (isSrv ≠ 0#32) <;>
                  simp [lbl, certVerifySigInput, of_decide_eq_true, of_decide_eq_false, hd,
                    List.append_assoc]
              have hfin : (Eq (hs.At hsPtr) ⋆
                  Eq ((certVerifySigInput (isSrv ≠ 0#32) th).At outPtr) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ R') m3 := by
                rw [hcv, Mem.At_append_sep _ _ outPtr (by simp [hl33, hthLen]; omega),
                  show (List.replicate 64 (0x20 : UInt8) ++ lbl).length = 97 by simp [hl33],
                  Mem.At_append_sep _ _ (outPtr + 97#64) (by simp [hthLen]; omega),
                  List.length_singleton, byte_At_eq_cell_i8,
                  show (0x00 : UInt8).toBitVec = 0#8 from rfl,
                  show outPtr + 97#64 + 1#64 = outPtr + 98#64 by bv_omega,
                  show BitVec.ofNat 64 (98 + h.digestLen) =
                    98#64 + BitVec.ofNat 64 h.digestLen from BitVec.ofNat_add 98 h.digestLen]
                fperm hm3
              exact sep_mono_r (fun _ hx => hx.1) hfin
            by_cases hsrv : isSrv ≠ 0#32
            · sym => fsteps_nogrp; ftactic =>
                refine hFinish sPtr R_s (by simpa [lbl, hsrv] using hSro) fun m2 hm2 => ?_
                clear hmL
                sym => fsteps_nogrp; tactic =>
                  rename_i m3 hm3; exact hFinPerm m3 (by fperm hm3)
            · have hzero : isSrv = 0#32 := Classical.not_not.mp hsrv
              sym => fsteps_nogrp; ftactic =>
                refine hFinish cPtr R_c (by simpa [lbl, hzero] using hCro) fun m2 hm2 => ?_
                clear hmL
                sym => fsteps_nogrp; tactic =>
                  rename_i m3 hm3; exact hFinPerm m3 (by fperm hm3)

#assert_std3 bssl_tls13_cert_verify_sig_input_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_hs_hkdf_extract` (`Proofs.Ssl.Tls13Enc.bssl_hs_hkdf_extract`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem hkdf_extract_tail_ok {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {p p_1 outPtr : BitVec 64} {hlen wlen : Nat} {prk : List UInt8}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q_st : Post [i32]} {X_st : XPost} {done_1 : Cont [i32]}
    (hprkL : prk.length = hlen) (hsum : hlen + wlen ≤ 1200)
    (hm1 : (Eq (prk.At p) ⋆ Eq ((List.replicate wlen 0).At (p + BitVec.ofNat 64 hlen)) ⋆
      (if p_1 = 0#64 then emp else cell (t := i64) p_1 (BitVec.ofNat 64 hlen)) ⋆
      region (p + BitVec.ofNat 64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
      (if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆
      region outPtr hlen ⋆ R) m1)
    (hfin : ∀ m3, (region p_1 8 ⋆ region p 1200 ⋆ (Eq (prk.At outPtr) ⋆ R)) m3 →
      done_1 (1#32, ()) m3) :
    wpRoInd ro Γ Ψ Q_st X_st
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun a0 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.var a0.fst, ()) }
          fun a1 =>
        .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
          (Arg.var a1.fst, Arg.imm 1200#64, ()) fun _ =>
        .let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var 1#64, ()) } fun r32 =>
        .jump done_1 (Arg.var r32.fst, ())) Blocks.nil)
      fun Js =>
        .let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var 1#64, Arg.imm 1#64, ()) } fun eq1 =>
        .jnz (Arg.var eq1.fst)
          (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun b0 =>
           .let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p, Arg.var b0.fst, ()) } fun b1 =>
           .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
             (Arg.var outPtr, Arg.var b1.fst, Arg.var (BitVec.ofNat 64 hlen), ()) fun _ =>
           .jump Js.fst ())
          (.jump Js.fst ())) m1 := by
  have hlen_to : (BitVec.ofNat 64 hlen).toNat = hlen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym =>
    fsteps
    ftactic =>
      refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
      dsimp only [bsslMemcpyU8Spec, vals, Arg.val]; right; right
      let R_cp : Mem 64 → Prop :=
        Eq (prk.At p) ⋆
        Eq ((List.replicate wlen 0).At (p + BitVec.ofNat 64 hlen)) ⋆
        (if p_1 = 0#64 then emp else cell (t := i64) p_1 (BitVec.ofNat 64 hlen)) ⋆
        region (p + BitVec.ofNat 64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
        (if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆ R
      refine ⟨prk, R_cp, by rw [hlen_to]; exact hprkL,
        by rw [hlen_to]; dsimp only [R_cp]; fperm hm1,
        Or.inl fun mr hmr => by
          rw [bv64_signExtend_zero, BitVec.add_zero]
          dsimp only [R_cp] at hmr; exact ⟨_, by fperm hmr⟩,
        fun m2 hm2 => ?_⟩
      dsimp only [R_cp] at hm2
      have hws_re : (region p 1200 ⋆ ((Eq (prk.At outPtr) ⋆ R) ⋆ region p_1 8)) m2 := by
        have h1 := bytes_At_to_region hprkL (by fperm hm2 : (Eq (prk.At p) ⋆ _) m2)
        have h2 := bytes_At_to_region (n := wlen) List.length_replicate
          (by fperm h1 : (Eq ((List.replicate wlen 0).At (p + BitVec.ofNat 64 hlen)) ⋆ _) m2)
        have h8 : (region p hlen ⋆ region (p + BitVec.ofNat 64 hlen) wlen ⋆
            region (p + BitVec.ofNat 64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
            Eq (prk.At outPtr) ⋆ R ⋆ region p_1 8) m2 := by
          by_cases hp1 : p_1 = 0#64
          · simp only [hp1, ↓reduceIte, emp_sep] at h2; subst hp1
            have := bytes_At_to_region (Int.toBytes_length 8 (0#64).toInt)
              (by fperm h2 : (bytes 0#64 (Int.toBytes 8 (0#64).toInt) ⋆ _) m2)
            fperm this
          · simp only [hp1, ↓reduceIte, emp_sep] at h2
            have := cell64_to_region_8
              (by fperm h2 : (cell (t := i64) p_1 (BitVec.ofNat 64 hlen) ⋆ _) m2)
            fperm this
        have hhw : (region p (hlen + wlen) ⋆
            (region (p + BitVec.ofNat 64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
              Eq (prk.At outPtr) ⋆ R ⋆ region p_1 8)) m2 := by
          rw [sep_region_split_eq (a := p) (n1 := hlen) (n2 := wlen) (by omega)]; fperm h8
        have h1200 : (1200 : Nat) = (hlen + wlen) + (1200 - (hlen + wlen)) := by omega
        rw [h1200, sep_region_split_eq (a := p) (by omega)]; fperm hhw
      sym =>
        fsteps
        ftactic =>
          refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
          dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
          refine ⟨_, by rw [bv64_signExtend_zero, BitVec.add_zero]; exact hws_re, fun m3 hm3 => ?_⟩
          rw [bv64_signExtend_zero, BitVec.add_zero] at hm3
          have hwz := bytes_At_to_region (n := 1200) List.length_replicate hm3
          dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1]
          exact hfin m3 (by fperm hwz)

/-- WP soundness proof for `bssl_hs_hkdf_extract` against `bsslHsHkdfExtractSpec ro`. -/
public theorem bssl_hs_hkdf_extract_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hValid : Γ.Has "ks_valid_cipher" ksValidCipherSpec)
    (hExt256 : Γ.Has "hkdf_extract_sha256_bssl_outlen" (bsslHkdfExtract256RoSpec ro))
    (hExt384 : Γ.Has "bssl_hkdf_extract_sha384" (bsslHkdfExtract384RoSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslHsHkdfExtractSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_hs_hkdf_extract_body a m Q X := by
  rintro ⟨cid, outPtr, secPtr, secLen, saltPtr, saltLen, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslHsHkdfExtractSpec] at hspec; unfold Func.wpRoInd bssl_hs_hkdf_extract_body
  cases hcid : cipherIdToCipher? cid with
  | none =>
    rw [hcid] at hspec; dsimp only at hspec
    have hbad : ¬ (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) := fun hor => by
      obtain ⟨c, hc⟩ := (cipherIdToCipher?_eq_some_iff cid).mpr hor; rw [hcid] at hc; cases hc
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hbad, ↓reduceIte]
      fsteps
  | some c =>
    rw [hcid] at hspec; dsimp only at hspec
    have hgood := (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hcid⟩
    have hlen48 : (cid = 0x1302#16) ↔ c.hash = .sha384 := by
      rcases cipherIdToCipher?_cases hcid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hgood, ↓reduceIte]
      fsteps_nogrp; ftactic =>
        rename_i p bs _ hbs hro_ws m_ws hm_ws done hdone
        have hws_ro : ∀ ma, Eq ((List.replicate 1200 (0 : UInt8)).At p) ma → ma.inter ro.mem = ∅ :=
          fun _ heq => heq ▸ bytes_inter_ro_same_len hro_ws (by rw [hbs, List.length_replicate])
        refine wpRoInd_zero_init_eq (by decide) hbs hm_ws fun m_z hm_z => ?_
        refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
          fun p_1 bs_1 _ hbs_1 hro_ol m_ol hm_ol done_1 hdone_1 => ?_
        have hm_ol_cell : (cell (t := i64) p_1 (BitVec.ofInt 64 (Int.ofBytes bs_1)) ⋆
            Eq m_z) m_ol :=
          sep_mono (fun _ h => by
            rw [cell_i64_eq]; unfold cell64; rw [toBytes_ofInt_ofBytes 64 8 rfl hbs_1]; exact h)
            (by dsimp only [bytes] at hm_ol; fperm hm_ol)
        obtain ⟨hst_ol, hm_st⟩ := store_cell (t := i64) 0#64 (by decide) hm_ol_cell
        refine ⟨hst_ol, ?_⟩
        let m_st := storeMem m_ol i64 p_1 0#64
        have hm_st_eq : (Eq m_z ⋆ bytes p_1 (Int.toBytes 8 (0#64).toInt)) m_st := by
          rw [show cell (t := i64) p_1 0#64 = bytes p_1 (Int.toBytes 8 (0#64).toInt) by
            rw [cell_i64_eq]; rfl] at hm_st
          fperm hm_st
        have hol_ro : ∀ ma, bytes p_1 (Int.toBytes 8 (0#64).toInt) ma → ma.inter ro.mem = ∅ :=
          fun _ heq => heq ▸ bytes_inter_ro_same_len hro_ol (by rw [hbs_1, Int.toBytes_length])
        have hm_ol' : (Eq m ⋆ region p 1200 ⋆ bytes p_1 (Int.toBytes 8 (0#64).toInt)) m_st := by
          have hreg_z := bytes_At_to_region (n := 1200) List.length_replicate
            (by fperm hm_z : (Eq ((List.replicate 1200 0).At p) ⋆ Eq m) m_z)
          have h1 := sep_mono (fun _ heq => heq ▸ hreg_z) hm_st_eq; fperm h1
        have finish_stack : ∀ (r : BitVec 32) (m3 : Mem 64) (P_fin : Mem 64 → Prop),
            (region p_1 8 ⋆ region p 1200 ⋆ P_fin) m3 → (∀ mf, P_fin mf → Q (r, ()) mf) →
            done_1 (r, ()) m3 := fun r m3 P_fin hm3 hQf => by
          obtain ⟨m4, h4, hR4⟩ := pop_stack_1 (by fperm hm3 : (region p_1 8 ⋆ _) m3)
          obtain ⟨m5, h5, hR5⟩ := pop_stack_1 hR4
          exact hdone_1 (r, ()) m3 ⟨m4, h4, by
            dsimp only [wpRoInd, vals, Arg.val]; exact hdone (r, ()) m4 ⟨m5, h5, hQf m5 hR5⟩⟩
        have finish_zero : Q (0#32, ()) m →
            wpRoInd (rs := [i32]) ro Γ Ψ
              (fun r mo => ∃ m', (Eq m' ⋆ region p_1 8) mo ∧
                (fun r mo => ∃ m', (Eq m' ⋆ region p 1200) mo ∧ Q r m') r m')
              (fun g cs xs mo => ((X g cs xs ⋆ region p 1200) ⋆ region p_1 8) mo)
              (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) }
                  fun a0 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p, Arg.var a0.fst, ()) } fun a1 =>
                .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                  (Arg.var a1.fst, Arg.imm 1200#64, ()) fun _ =>
                .let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var 0#64, ()) }
                  fun r32 => .jump done_1 (Arg.var r32.fst, ())) Blocks.nil)
                fun Js =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var 0#64, Arg.imm 1#64, ()) } fun eq0 =>
                  .jnz (Arg.var eq0.fst)
                    (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) }
                      fun b0 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var p, Arg.var b0.fst, ()) } fun b1 =>
                     .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
                       (Arg.var outPtr, Arg.var b1.fst, Arg.var (BitVec.ofNat 64 c.hash.digestLen),
                         ()) fun _ => .jump Js.fst ())
                    (.jump Js.fst ())) m_st := fun hQ0 => by
          have hm_r : (region p 1200 ⋆ (region p_1 8 ⋆ Eq m)) m_st := by
            have := bytes_At_to_region (Int.toBytes_length 8 (0#64).toInt)
              (by fperm hm_ol' : (bytes p_1 (Int.toBytes 8 (0#64).toInt) ⋆ _) m_st)
            fperm this
          sym =>
            fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
              dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
              refine ⟨_, by rw [bv64_signExtend_zero, BitVec.add_zero]; exact hm_r,
                fun m3 hm3 => ?_⟩
              rw [bv64_signExtend_zero, BitVec.add_zero] at hm3
              have hwz := bytes_At_to_region (n := 1200) List.length_replicate hm3
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1]
              exact finish_stack 0#32 m3 (Eq m) (by fperm hwz) (fun _ heq => heq ▸ hQ0)
        cases hhash : c.hash with
        | sha256 =>
          have hne384 : cid ≠ 0x1302#16 := fun h => by
            have := hlen48.mp h; rw [hhash] at this; cases this
          have hne384_32 : cid.setWidth 32 ≠ 4866#32 := fun h => hne384 (by
            have := congrArg (BitVec.setWidth 16) h; simpa using this)
          simp only [hhash, Tls13Hash.digestLen, maxHashMsgBytes] at hspec finish_zero
          sym =>
            fsteps; ftactic =>
              by_cases hok : saltLen.toNat < HmacHkdf.maxMsgBytes ∧
                  secLen.toNat < HmacHkdf.maxMsgBytes
              · rw [ite_eq_left hok] at hspec
                rcases hspec with ⟨secBs, saltBs, R, hsecL, hsaltL, hmR, hrSec, hrSalt, hQ⟩
                have hrSec2 := bytesReadable_sep_extend
                  (bytesReadable_sep_extend hrSec hm_z hws_ro) hm_st_eq hol_ro
                have hrSalt2 := bytesReadable_sep_extend
                  (bytesReadable_sep_extend hrSalt hm_z hws_ro) hm_st_eq hol_ro
                have hsp : region p 1200 = (region p 608 ⋆ region (p + 608#64) 592) := by
                  simpa using sep_region_split_eq (a := p) (n1 := 608) (n2 := 592) (by decide)
                rw [hsp] at hm_ol'
                have hm2 : (region p 608 ⋆ region (p + 608#64) 592 ⋆ (region outPtr 32 ⋆ R) ⋆
                    bytes p_1 (Int.toBytes 8 (0#64).toInt)) m_st := by
                  have := sep_mono (fun _ heq => heq ▸ hmR)
                    (by fperm hm_ol' : (Eq m ⋆ (region p 608 ⋆ region (p + 608#64) 592 ⋆
                      bytes p_1 (Int.toBytes 8 (0#64).toInt))) m_st)
                  fperm this
                have hm_pre : (region p HmacHkdf.hkdfExtractOutlenWsBytes ⋆
                    (if p_1 = 0#64 then emp else region p_1 8) ⋆
                    (region (p + 608#64) 592 ⋆
                      (if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆
                      region outPtr 32 ⋆ R)) m_st := by
                  by_cases hp1 : p_1 = 0#64
                  · simp only [hp1, ↓reduceIte]; subst hp1; fperm hm2
                  · simp only [hp1, ↓reduceIte, sep_emp]
                    have hreg1 := bytes_At_to_region (Int.toBytes_length 8 (0#64).toInt)
                      (by fperm hm2 : (bytes p_1 (Int.toBytes 8 (0#64).toInt) ⋆
                        (region p 608 ⋆ region (p + 608#64) 592 ⋆ region outPtr 32 ⋆ R)) m_st)
                    fperm hreg1
                refine FC.Head.head_wpRoInd_call rfl (hExt256 _ _ _ _ ?_)
                dsimp only [bsslHkdfExtract256RoSpec, vals, Arg.val]; rw [ite_eq_left hok]
                refine ⟨secBs, saltBs, _, hsecL.symm, hsaltL.symm, by rw [add_sext0]; exact hm_pre,
                  hrSec2, hrSalt2, fun m1 hm1 => ?_⟩
                rw [add_sext0] at hm1; apply hJ
                exact hkdf_extract_tail_ok hMemcpy hMemzero (hlen := 32) (wlen := 576)
                  (Tls13Hash.hkdfExtract_length .sha256 saltBs secBs) (by decide) (by fperm hm1)
                  (fun m3 hm3 => finish_stack 1#32 m3 _ hm3 hQ)
              · rw [ite_eq_right hok] at hspec
                refine FC.Head.head_wpRoInd_call rfl (hExt256 _ _ _ _ ?_)
                dsimp only [bsslHkdfExtract256RoSpec, vals, Arg.val]; rw [ite_eq_right hok]
                apply hJ; exact finish_zero hspec
        | sha384 =>
          have heq384 : cid = 0x1302#16 := hlen48.mpr hhash; subst heq384
          simp only [hhash, Tls13Hash.digestLen, maxHashMsgBytes] at hspec finish_zero
          sym =>
            fsteps; ftactic =>
              by_cases hok : saltLen.toNat < Sha512.maxMsgBytes ∧ secLen.toNat < Sha512.maxMsgBytes
              · rw [ite_eq_left (show saltLen.toNat < 2 ^ 56 ∧ secLen.toNat < 2 ^ 56 from hok)]
                  at hspec
                rcases hspec with ⟨secBs, saltBs, R, hsecL, hsaltL, hmR, hrSec, hrSalt, hQ⟩
                have hrSec2 := bytesReadable_sep_extend
                  (bytesReadable_sep_extend hrSec hm_z hws_ro) hm_st_eq hol_ro
                have hrSalt2 := bytesReadable_sep_extend
                  (bytesReadable_sep_extend hrSalt hm_z hws_ro) hm_st_eq hol_ro
                have hm2 : (region p 1200 ⋆ (region outPtr 48 ⋆ R) ⋆
                    bytes p_1 (Int.toBytes 8 (0#64).toInt)) m_st := by
                  have := sep_mono (fun _ heq => heq ▸ hmR)
                    (by fperm hm_ol' : (Eq m ⋆ (region p 1200 ⋆
                      bytes p_1 (Int.toBytes 8 (0#64).toInt))) m_st)
                  fperm this
                have hm_pre : (region p (48 + Sha384.hmacSha384WorkBytes) ⋆
                    (if p_1 = 0#64 then emp else region p_1 8) ⋆
                    ((if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆
                      region outPtr 48 ⋆ R)) m_st := by
                  by_cases hp1 : p_1 = 0#64
                  · simp only [hp1, ↓reduceIte]; subst hp1; fperm hm2
                  · simp only [hp1, ↓reduceIte]
                    have hreg1 := bytes_At_to_region (Int.toBytes_length 8 (0#64).toInt)
                      (by fperm hm2 : (bytes p_1 (Int.toBytes 8 (0#64).toInt) ⋆
                        (region p 1200 ⋆ region outPtr 48 ⋆ R)) m_st)
                    fperm hreg1
                refine FC.Head.head_wpRoInd_call rfl (hExt384 _ _ _ _ ?_)
                dsimp only [bsslHkdfExtract384RoSpec, vals, Arg.val]; rw [ite_eq_left hok]
                refine ⟨secBs, saltBs, _, hsecL, hsaltL, by rw [add_sext0]; exact hm_pre,
                  hrSec2, hrSalt2, fun m1 hm1 => ?_⟩
                rw [add_sext0] at hm1; apply hJ
                have hm1' : (Eq ((Tls13Hash.sha384.hkdfExtract saltBs secBs).At p) ⋆
                    Eq ((List.replicate 1152 0).At (p + BitVec.ofNat 64 48)) ⋆
                    (if p_1 = 0#64 then emp else cell (t := i64) p_1 (BitVec.ofNat 64 48)) ⋆
                    region (p + BitVec.ofNat 64 (48 + 1152)) (1200 - (48 + 1152)) ⋆
                    (if p_1 = 0#64 then bytes p_1 (Int.toBytes 8 (0#64).toInt) else emp) ⋆
                    region outPtr 48 ⋆ R) m1 := by
                  rw [show (1200 - (48 + 1152) : Nat) = 0 from rfl, region_zero_eq_emp, sep_emp]
                  fperm hm1
                exact hkdf_extract_tail_ok hMemcpy hMemzero (hlen := 48) (wlen := 1152)
                  (Tls13Hash.hkdfExtract_length .sha384 saltBs secBs) (by decide) hm1'
                  (fun m3 hm3 => finish_stack 1#32 m3 _ hm3 hQ)
              · rw [ite_eq_right
                  (show ¬ (saltLen.toNat < 2 ^ 56 ∧ secLen.toNat < 2 ^ 56) from hok)] at hspec
                refine FC.Head.head_wpRoInd_call rfl (hExt384 _ _ _ _ ?_)
                dsimp only [bsslHkdfExtract384RoSpec, vals, Arg.val]; rw [ite_eq_right hok]
                apply hJ; exact finish_zero hspec

#assert_std3 bssl_hs_hkdf_extract_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

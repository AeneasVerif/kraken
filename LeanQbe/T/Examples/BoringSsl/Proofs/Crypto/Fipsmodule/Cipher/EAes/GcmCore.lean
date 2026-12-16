/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.Basic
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
# Shared 4-Mode AES-GCM `sealv` / `openv` Proofs (`Proofs.Crypto.Fipsmodule.Cipher.EAes.GcmCore`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem pk_ro_disj {p : BitVec 64} {bs pk : List UInt8} {m m2 ro : Mem 64}
    (_hm2 : (Eq m ⋆ bytes p pk) m2) (hdisj : (bs.At p).inter ro = ∅)
    (hlen : bs.length = pk.length) : (pk.At p).inter ro = ∅ :=
  same_len_At_inter_empty hlen hdisj

private theorem sep_eqM_sub {P : Mem 64 → Prop} {cfgPtr : BitVec 64} {cfgBs : List UInt8}
    {m m3 : Mem 64} (hm : P m) (hm3 : (Eq (cfgBs.At cfgPtr) ⋆ Eq m) m3) :
    (Eq (cfgBs.At cfgPtr) ⋆ P) m3 :=
  Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => h ▸ hm) hm3

private theorem aead_gcm_fill_eqM {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint : InlineHint} (is256 : Bool)
    (hFill : Γ.Has "fill_cfg_words" (fillCfgWordsSpec ro))
    {cfgPtr rawCtx noncePtr maxOutBv : BitVec 64} {key nonce pk : List UInt8}
    {m m2 : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hkl : key.length = if is256 then 32 else 16) (hnl : nonce.length = 12)
    (hpkL : pk.length = if is256 then 68 else 52)
    (hm2 : (Eq m ⋆ bytes cfgPtr pk) m2)
    (hreadK : AeadFrameBytesReadable ro m2 (Eq m) rawCtx key)
    (hreadN : AeadFrameBytesReadable ro m2 (Eq m) noncePtr nonce)
    (hk : ∀ m3, (Eq ((if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 maxOutBv.toNat
        else AesGcm.aes128GcmBsslCfg key nonce 12 16 maxOutBv.toNat).At cfgPtr) ⋆ Eq m) m3 →
      wpRoInd ro Γ Ψ Q X (k ()) m3) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64, i64, i64, i32]) (bs := []) "fill_cfg_words"
      (hint := hint) (Arg.var cfgPtr, Arg.var rawCtx, Arg.imm (if is256 then 32#64 else 16#64),
        Arg.var noncePtr, Arg.var maxOutBv, Arg.imm 1#32, ()) k) m2 := by
  have hm2r : (region cfgPtr (if is256 then 68 else 52) ⋆ Eq m) m2 := by
    rw [bytes_eq_eq_At] at hm2
    exact eq_At_to_region_sep hpkL (by fperm hm2)
  refine wpRoInd_call_m hFill ⟨key, nonce, Eq m,
    by dsimp only [Arg.val]; cases is256 <;> simpa using hkl, hnl,
    by dsimp only [Arg.val]; cases is256 <;> simp [hkl],
    by dsimp only [Arg.val]; cases is256 <;> simpa [hkl] using hm2r,
    hreadK, hreadN, fun m3 hm3 => ?_⟩
  dsimp only [Arg.val] at hm3
  change (Eq ((aeadCfgBytes key nonce true maxOutBv.toNat).At cfgPtr) ⋆ Eq m) m3 at hm3
  rw [aeadCfgBytes_eq_aesGcm is256] at hm3
  exact hk m3 hm3

private theorem aead_gcm_post_fill_loads {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {cfgPtr iovs ad outPtr inPtr inLen aadPtr aadLen : BitVec 64}
    {cfgBs : List UInt8} {m m3 : Mem 64} {fn : Sym}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hm3 : (Eq (cfgBs.At cfgPtr) ⋆ Eq m) m3)
    (hiov : ∃ R0, (IovecMem iovs outPtr inPtr inLen ⋆ R0) m)
    (had : ∃ R1, (IvecMem ad aadPtr aadLen ⋆ R1) m)
    (hcont : wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fn
        (Arg.var outPtr, Arg.var cfgPtr, Arg.var aadPtr, Arg.var aadLen,
         Arg.var inPtr, Arg.var inLen, ()) k) m3) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z0.1, .imm 24#64, ()) } fun m0 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m0.1, ()) } fun p0 =>
       .load i64 (.var p0.1) fun v_out =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z1 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z1.1, .imm 16#64, ()) } fun m1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var ad, .var m1.1, ()) } fun p1 =>
       .load i64 (.var p1.1) fun v_aad =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z2 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z2.1, .imm 16#64, ()) } fun m2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var ad, .var m2.1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p2.1, .imm 8#64, ()) } fun p2' =>
       .load i64 (.var p2'.1) fun v_alen =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z3 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z3.1, .imm 24#64, ()) } fun m3' =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m3'.1, ()) } fun p3 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p3.1, .imm 8#64, ()) } fun p3' =>
       .load i64 (.var p3'.1) fun v_in =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z4 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z4.1, .imm 24#64, ()) } fun m4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m4.1, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p4.1, .imm 16#64, ()) } fun p4' =>
       .load i64 (.var p4'.1) fun v_ilen =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fn
         (Arg.var v_out, Arg.var cfgPtr, Arg.var v_aad, Arg.var v_alen,
          Arg.var v_in, Arg.var v_ilen, ()) k) m3 := by
  obtain ⟨R0, hR0⟩ := hiov; obtain ⟨R1, hR1⟩ := had
  obtain ⟨hlo, hli, hll⟩ := iovec_loads_mem hR0
  obtain ⟨hla, hlal⟩ := ivec_loads_mem hR1
  have ho3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hlo) hlo
  have hi3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hli) hli
  have hl3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hll) hll
  have ha3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hla) hla
  have hal3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hlal) hlal
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64, i32]
  have hz : ∀ (a : BitVec 64) (c : BitVec 64), a + BitVec.signExtend 64 0#32 * c = a := by
    intro a c; simp
  simp only [hz]
  exact ⟨outPtr, ho3, aadPtr, ha3, aadLen, hal3, inPtr, hi3, inLen, hl3, hcont⟩

private theorem aead_gcm_seal_4case_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (is256 : Bool) {sealFn : Sym}
    (hFill : Γ.Has "fill_cfg_words" (fillCfgWordsSpec ro))
    (hSeal : Γ.Has sealFn (AesGcm.aesGcmBsslSealSpec is256))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {rawCtx iovs noncePtr ad outPtr ptPtr ptLen aadPtr aadLen cfgPtr : BitVec 64}
    {key nonce pk : List UInt8} {m m2 : Mem 64} {Q : Post [i32]} {X : XPost} {done : Cont [i32]}
    (hkl : key.length = if is256 then 32 else 16) (hnl : nonce.length = 12)
    (hpkL : pk.length = if is256 then 68 else 52)
    (hdisj : (pk.At cfgPtr).inter ro.mem = ∅)
    (hm2 : (Eq m ⋆ bytes cfgPtr pk) m2)
    (hdone : ∀ res m_out, (∃ m', (Eq m' ⋆ region cfgPtr (if is256 then 68 else 52)) m_out ∧
      wpRoInd ro Γ Ψ Q X (.ret (Arg.var res.1, ())) m') → done res m_out)
    (hcase :
      let maxOutBv := ptLen + 16#64
      (aeadCheckAliasB ptPtr ptLen outPtr maxOutBv = false ∧
        (∃ R0, (IovecMem iovs outPtr ptPtr ptLen ⋆ R0) m) ∧
        (∃ R1, (IvecMem ad aadPtr aadLen ⋆ R1) m) ∧
        BytesReadable ro m rawCtx key ∧ BytesReadable ro m noncePtr nonce ∧ Q (0#32, ()) m) ∨
      (aeadCheckAliasB ptPtr ptLen outPtr maxOutBv = true ∧
        (AesGcm.gcmMaxAadBytes < aadLen.toNat ∨ AesGcm.gcmMaxPtBytes < ptLen.toNat ∨
          maxOutBv.toNat < ptLen.toNat + 16) ∧
        ∃ R : Mem 64 → Prop, (region outPtr maxOutBv.toNat ⋆ R) m ∧
          FramePred R (IovecMem iovs outPtr ptPtr ptLen) ∧
          FramePred R (IvecMem ad aadPtr aadLen) ∧
          AeadFrameBytesReadable ro m R rawCtx key ∧ AeadFrameBytesReadable ro m R noncePtr nonce ∧
          ∀ m', (Eq ((List.replicate maxOutBv.toNat 0).At outPtr) ⋆ R) m' → Q (0#32, ()) m') ∨
      (aeadCheckAliasB ptPtr ptLen outPtr maxOutBv = true ∧
        ∃ (aadBs ptBs : List UInt8) (R : Mem 64 → Prop),
          aadBs.length = aadLen.toNat ∧ ptBs.length = ptLen.toNat ∧
          aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧ ptBs.length ≤ AesGcm.gcmMaxPtBytes ∧
          (region outPtr (ptBs.length + 16) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m ∧
          FramePred R (IovecMem iovs outPtr ptPtr ptLen) ∧
          FramePred R (IvecMem ad aadPtr aadLen) ∧
          AeadFrameBytesReadable ro m R rawCtx key ∧ AeadFrameBytesReadable ro m R noncePtr nonce ∧
          ∀ m', (Eq ((aesGcmSealBytes is256 key nonce aadBs ptBs).At outPtr) ⋆
            Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m' → Q (1#32, ()) m') ∨
      (outPtr = ptPtr ∧
        ∃ (aadBs ptBs : List UInt8) (R : Mem 64 → Prop),
          aadBs.length = aadLen.toNat ∧ ptBs.length = ptLen.toNat ∧
          aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧ ptBs.length ≤ AesGcm.gcmMaxPtBytes ∧
          (Eq (ptBs.At outPtr) ⋆ region (outPtr + ptLen) 16 ⋆ Eq (aadBs.At aadPtr) ⋆ R) m ∧
          FramePred R (IovecMem iovs outPtr ptPtr ptLen) ∧
          FramePred R (IvecMem ad aadPtr aadLen) ∧
          AeadFrameBytesReadable ro m R rawCtx key ∧ AeadFrameBytesReadable ro m R noncePtr nonce ∧
          ∀ m', (Eq ((aesGcmSealBytes is256 key nonce aadBs ptBs).At outPtr) ⋆
            Eq (aadBs.At aadPtr) ⋆ R) m' → Q (1#32, ()) m')) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region cfgPtr (if is256 then 68 else 52)) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region cfgPtr (if is256 then 68 else 52)) m_out)
      (.call "fill_cfg_words" (as := [i64, i64, i64, i64, i64, i32]) (bs := [])
        (Arg.var cfgPtr, Arg.var rawCtx, Arg.imm (if is256 then 32#64 else 16#64),
         Arg.var noncePtr, Arg.var (ptLen + 16#64), Arg.imm 1#32, ()) fun _ =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z0.1, .imm 24#64, ()) } fun m0 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m0.1, ()) } fun p0 =>
       .load i64 (.var p0.1) fun v_out =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z1 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z1.1, .imm 16#64, ()) } fun m1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var ad, .var m1.1, ()) } fun p1 =>
       .load i64 (.var p1.1) fun v_aad =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z2 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z2.1, .imm 16#64, ()) } fun m2' =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var ad, .var m2'.1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p2.1, .imm 8#64, ()) } fun p2' =>
       .load i64 (.var p2'.1) fun v_alen =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z3 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z3.1, .imm 24#64, ()) } fun m3' =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m3'.1, ()) } fun p3 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p3.1, .imm 8#64, ()) } fun p3' =>
       .load i64 (.var p3'.1) fun v_in =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z4 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z4.1, .imm 24#64, ()) } fun m4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m4.1, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p4.1, .imm 16#64, ()) } fun p4' =>
       .load i64 (.var p4'.1) fun v_ilen =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) sealFn
         (Arg.var v_out, Arg.var cfgPtr, Arg.var v_aad, Arg.var v_alen,
          Arg.var v_in, Arg.var v_ilen, ()) fun rc =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var cfgPtr, Arg.imm (BitVec.ofNat 64 (if is256 then 68 else 52)), ()) fun _ =>
       .let_ { sig := [i64], code := .trunc 64 32, args := (.var rc.1, ()) } fun rc32 =>
       .jump done (Arg.var rc32.1, ())) m2 := by
  let maxOutBv := ptLen + 16#64
  have hcfgLen : ∀ mo : Nat,
      (if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 mo
       else AesGcm.aes128GcmBsslCfg key nonce 12 16 mo).length = if is256 then 68 else 52 :=
    fun mo => by
      cases is256 <;> simp [AesGcm.aes128GcmBsslCfg, AesGcm.aes256GcmBsslCfg, hkl, hnl,
        AesGcm.u64ToLEBytes_length]
  have hcfgNfit : (if is256 then 68 else 52) < 2 ^ 64 := by cases is256 <;> decide
  rcases hcase with hC1 | hC2 | hC3 | hC4
  · -- Case 1: partial overlap
    rcases hC1 with ⟨halias, hiov, had, hbrK, hbrN, hQ0⟩
    refine aead_gcm_fill_eqM is256 hFill hkl hnl hpkL hm2
      (aeadFrameBytes_of_eqM_stackalloc hbrK hm2 hdisj)
      (aeadFrameBytes_of_eqM_stackalloc hbrN hm2 hdisj) fun m3 hm3 => ?_
    refine aead_gcm_post_fill_loads hm3 hiov had ?_
    refine wpRoInd_call_m hSeal ⟨key, nonce, 12, 16, maxOutBv.toNat, Eq m, hkl, hnl,
      by decide, by decide, maxOutBv.isLt, by cases is256 <;> exact hm3, Or.inl ⟨?_, ?_⟩⟩
    · dsimp only [vals, Arg.val]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact halias
    · refine aead_zero_reclaim_wp hZero (cfgN := if is256 then 68 else 52) (hcfgLen _) hcfgNfit
        hm3 fun m5 m6 hm6s hm6p => ?_
      subst hm6p; dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
      exact hdone (0#32, ()) m5 ⟨m, hm6s, hQ0⟩
  · -- Case 2: overflow -> zeroize out[0..maxOut), return 0
    rcases hC2 with ⟨halias, hovf, R, hmR, hfiov, hfad, hfrK, hfrN, hQ0⟩
    refine aead_gcm_fill_eqM is256 hFill hkl hnl hpkL hm2
      (aeadFrameBytes_from_R_to_eqM hmR hfrK hm2 hdisj)
      (aeadFrameBytes_from_R_to_eqM hmR hfrN hm2 hdisj) fun m3 hm3 => ?_
    refine aead_gcm_post_fill_loads hm3 (framePred_sep_exists hmR hfiov)
      (framePred_sep_exists hmR hfad) ?_
    obtain ⟨oldOut, holdL, hmO⟩ := region_to_eq_At hmR
    have hm3' := sep_eqM_sub hmO hm3
    refine wpRoInd_call_m hSeal ⟨key, nonce, 12, 16, maxOutBv.toNat, Eq m, hkl, hnl,
      by decide, by decide, maxOutBv.isLt, by cases is256 <;> exact hm3,
      Or.inr (Or.inl ⟨?_, ?_, oldOut, R, holdL,
        by dsimp only [Arg.val]; cases is256 <;> fperm hm3', fun m4 hm4 => ?_⟩)⟩
    · dsimp only [vals, Arg.val]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact halias
    · dsimp only [vals, Arg.val, AesGcm.gcmBsslSealBadArgs]
      rcases hovf with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · dsimp only [Arg.val] at hm4
      refine aead_zero_reclaim_wp hZero
        (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 maxOutBv.toNat
          else AesGcm.aes128GcmBsslCfg key nonce 12 16 maxOutBv.toNat)
        (cfgN := if is256 then 68 else 52)
        (P := Eq ((List.replicate maxOutBv.toNat 0).At outPtr) ⋆ R)
        (hcfgLen _) hcfgNfit
        (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => ?_
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
      exact hdone (0#32, ()) m5 ⟨m6, hm6s, hQ0 m6 hm6p⟩
  · -- Case 3: disjoint valid seal -> deterministic 1#32
    rcases hC3 with ⟨halias, aadBs, ptBs, R, haadL, hptL, haadM, hptM, hmR,
      hfiov, hfad, hfrK, hfrN, hQ1⟩
    have hmR' : ((region outPtr (ptBs.length + 16) ⋆ Eq (aadBs.At aadPtr) ⋆
        Eq (ptBs.At ptPtr)) ⋆ R) m := by fperm hmR
    have hpt16Lt : ptBs.length + 16 < 2 ^ 64 := by unfold AesGcm.gcmMaxPtBytes at hptM; omega
    have hmoEq : maxOutBv.toNat = ptBs.length + 16 := by
      dsimp only [maxOutBv]
      rw [BitVec.toNat_add, ← hptL, show (16#64 : BitVec 64).toNat = 16 from rfl,
        Nat.mod_eq_of_lt hpt16Lt]
    refine aead_gcm_fill_eqM is256 hFill hkl hnl hpkL hm2
      (aeadFrameBytes_from_R_to_eqM hmR' hfrK hm2 hdisj)
      (aeadFrameBytes_from_R_to_eqM hmR' hfrN hm2 hdisj) fun m3 hm3 => ?_
    refine aead_gcm_post_fill_loads hm3 (framePred_sep_exists hmR' hfiov)
      (framePred_sep_exists hmR' hfad) ?_
    obtain ⟨oldOut, holdL, hmO⟩ :=
      region_to_eq_At (by fperm hmR : (region outPtr (ptBs.length + 16) ⋆ _) m)
    have hm3' := sep_eqM_sub hmO hm3
    rw [hmoEq] at hm3 hm3'
    refine wpRoInd_call_m hSeal ⟨key, nonce, 12, 16, ptBs.length + 16, Eq m, hkl, hnl,
      by decide, by decide, hpt16Lt, by cases is256 <;> exact hm3,
      Or.inr (Or.inr (Or.inl ⟨?_, rfl, by decide, by decide, oldOut, aadBs, ptBs, R, holdL,
        Nat.le_refl _, haadM, hptM, by dsimp only [vals, Arg.val]; rw [haadL]; simp,
        by dsimp only [vals, Arg.val]; rw [hptL]; simp,
        by dsimp only [Arg.val]; cases is256 <;> fperm hm3', fun m4 hm4 => ?_⟩))⟩
    · dsimp only [vals, Arg.val]
      rw [show BitVec.ofNat 64 (ptBs.length + 16) = maxOutBv from by rw [← hmoEq]; simp]
      exact halias
    · dsimp only [Arg.val] at hm4
      rw [show oldOut.drop (ptBs.length + 16) = [] by simp [holdL], List.append_nil,
        ← aesGcmSealBytes_eq_varTag] at hm4
      refine aead_zero_reclaim_wp hZero
        (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 (ptBs.length + 16)
          else AesGcm.aes128GcmBsslCfg key nonce 12 16 (ptBs.length + 16))
        (cfgN := if is256 then 68 else 52)
        (P := Eq ((aesGcmSealBytes is256 key nonce aadBs ptBs).At outPtr) ⋆
          Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R)
        (hcfgLen _) hcfgNfit
        (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => ?_
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
      exact hdone (1#32, ()) m5 ⟨m6, hm6s, hQ1 m6 (by fperm hm6p)⟩
  · -- Case 4: exact in-place (outPtr = ptPtr) valid seal -> deterministic 1#32
    rcases hC4 with ⟨rfl, aadBs, ptBs, R, haadL, hptL, haadM, hptM, hmR,
      hfiov, hfad, hfrK, hfrN, hQ1⟩
    have hmR' : ((Eq (ptBs.At outPtr) ⋆ region (outPtr + ptLen) 16 ⋆
        Eq (aadBs.At aadPtr)) ⋆ R) m := by fperm hmR
    have hpt16Lt : ptBs.length + 16 < 2 ^ 64 := by unfold AesGcm.gcmMaxPtBytes at hptM; omega
    have hmoEq : maxOutBv.toNat = ptBs.length + 16 := by
      dsimp only [maxOutBv]
      rw [BitVec.toNat_add, ← hptL, show (16#64 : BitVec 64).toNat = 16 from rfl,
        Nat.mod_eq_of_lt hpt16Lt]
    refine aead_gcm_fill_eqM is256 hFill hkl hnl hpkL hm2
      (aeadFrameBytes_from_R_to_eqM hmR' hfrK hm2 hdisj)
      (aeadFrameBytes_from_R_to_eqM hmR' hfrN hm2 hdisj) fun m3 hm3 => ?_
    refine aead_gcm_post_fill_loads hm3 (framePred_sep_exists hmR' hfiov)
      (framePred_sep_exists hmR' hfad) ?_
    obtain ⟨tailOut, htailL, hmT⟩ := region_to_eq_At (p := outPtr + ptLen) (n := 16) (by fperm hmR)
    have hmMerged : (Eq ((ptBs ++ tailOut).At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R) m := by
      have hm1 := sep_bytes_merge (p := outPtr) (xs := ptBs) (ys := tailOut) (by omega)
        (by rw [show BitVec.ofNat 64 ptBs.length = ptLen by rw [hptL]; simp]; fperm hmT)
      fperm hm1
    have hm3' := sep_eqM_sub hmMerged hm3
    rw [hmoEq] at hm3 hm3'
    refine wpRoInd_call_m hSeal ⟨key, nonce, 12, 16, ptBs.length + 16, Eq m, hkl, hnl,
      by decide, by decide, hpt16Lt, by cases is256 <;> exact hm3,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by decide, by decide, ptBs, tailOut, aadBs, R,
        by omega, by omega, haadM, hptM, by dsimp only [vals, Arg.val]; rw [haadL]; simp,
        by dsimp only [vals, Arg.val]; rw [hptL]; simp,
        by dsimp only [Arg.val]; cases is256 <;> fperm hm3', fun m4 hm4 => ?_⟩))⟩
    dsimp only [Arg.val] at hm4
    rw [show tailOut.drop 16 = [] by simp [htailL], List.append_nil,
      ← aesGcmSealBytes_eq_varTag] at hm4
    refine aead_zero_reclaim_wp hZero
      (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 (ptBs.length + 16)
        else AesGcm.aes128GcmBsslCfg key nonce 12 16 (ptBs.length + 16))
      (cfgN := if is256 then 68 else 52)
      (P := Eq ((aesGcmSealBytes is256 key nonce aadBs ptBs).At outPtr) ⋆
        Eq (aadBs.At aadPtr) ⋆ R)
      (hcfgLen _) hcfgNfit
      (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => ?_
    dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
    exact hdone (1#32, ()) m5 ⟨m6, hm6s, hQ1 m6 (by fperm hm6p)⟩

private theorem aead_gcm_open_4case_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (is256 : Bool) {openFn : Sym}
    (hFill : Γ.Has "fill_cfg_words" (fillCfgWordsSpec ro))
    (hOpen : Γ.Has openFn (AesGcm.aesGcmBsslOpenSpec is256))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {rawCtx iovs noncePtr ad outPtr ctPtr iovLen aadPtr aadLen cfgPtr : BitVec 64}
    {key nonce pk : List UInt8} {m m2 : Mem 64} {Q : Post [i32]} {X : XPost} {done : Cont [i32]}
    (hkl : key.length = if is256 then 32 else 16) (hnl : nonce.length = 12)
    (hpkL : pk.length = if is256 then 68 else 52)
    (hge16 : ¬ iovLen.toNat < 16)
    (hdisj : (pk.At cfgPtr).inter ro.mem = ∅)
    (hm2 : (Eq m ⋆ bytes cfgPtr pk) m2)
    (hdone : ∀ res m_out, (∃ m', (Eq m' ⋆ region cfgPtr (if is256 then 68 else 52)) m_out ∧
      wpRoInd ro Γ Ψ Q X (.ret (Arg.var res.1, ())) m') → done res m_out)
    (hiov0 : ∃ R0, (IovecMem iovs outPtr ctPtr iovLen ⋆ R0) m)
    (hcase :
      let ctLen := iovLen.toNat - 16
      let maxOutBv := iovLen - 16#64
      (aeadCheckAliasB ctPtr iovLen outPtr maxOutBv = false ∧
        (∃ R1, (IvecMem ad aadPtr aadLen ⋆ R1) m) ∧
        BytesReadable ro m rawCtx key ∧ BytesReadable ro m noncePtr nonce ∧ Q (0#32, ()) m) ∨
      (aeadCheckAliasB ctPtr iovLen outPtr maxOutBv = true ∧
        (AesGcm.gcmMaxAadBytes < aadLen.toNat ∨ AesGcm.gcmMaxPtBytes < ctLen) ∧
        ∃ R : Mem 64 → Prop, (region outPtr ctLen ⋆ R) m ∧
          FramePred R (IovecMem iovs outPtr ctPtr iovLen) ∧
          FramePred R (IvecMem ad aadPtr aadLen) ∧
          AeadFrameBytesReadable ro m R rawCtx key ∧ AeadFrameBytesReadable ro m R noncePtr nonce ∧
          ∀ m', (Eq ((List.replicate ctLen 0).At outPtr) ⋆ R) m' → Q (0#32, ()) m') ∨
      (aeadCheckAliasB ctPtr iovLen outPtr maxOutBv = true ∧
        ∃ (aadBs ctTag : List UInt8) (R : Mem 64 → Prop),
          aadBs.length = aadLen.toNat ∧ ctTag.length = iovLen.toNat ∧
          aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧ ctLen ≤ AesGcm.gcmMaxPtBytes ∧
          (region outPtr ctLen ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m ∧
          FramePred R (IovecMem iovs outPtr ctPtr iovLen) ∧
          FramePred R (IvecMem ad aadPtr aadLen) ∧
          AeadFrameBytesReadable ro m R rawCtx key ∧ AeadFrameBytesReadable ro m R noncePtr nonce ∧
          ∀ m',
            let op := aesGcmOpenBytes is256 key nonce aadBs (ctTag.take ctLen) (ctTag.drop ctLen)
            let outBs := match op with | some pt => pt | none => List.replicate ctLen 0
            (Eq (outBs.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m' →
            Q (if op.isSome then 1#32 else 0#32, ()) m') ∨
      (outPtr = ctPtr ∧
        ∃ (aadBs ctTag : List UInt8) (R : Mem 64 → Prop),
          aadBs.length = aadLen.toNat ∧ ctTag.length = iovLen.toNat ∧
          aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧ ctLen ≤ AesGcm.gcmMaxPtBytes ∧
          (Eq (ctTag.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R) m ∧
          FramePred R (IovecMem iovs outPtr ctPtr iovLen) ∧
          FramePred R (IvecMem ad aadPtr aadLen) ∧
          AeadFrameBytesReadable ro m R rawCtx key ∧ AeadFrameBytesReadable ro m R noncePtr nonce ∧
          ∀ m',
            let op := aesGcmOpenBytes is256 key nonce aadBs (ctTag.take ctLen) (ctTag.drop ctLen)
            let prefixBs := match op with | some pt => pt | none => List.replicate ctLen 0
            (Eq ((prefixBs ++ ctTag.drop ctLen).At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R) m' →
            Q (if op.isSome then 1#32 else 0#32, ()) m')) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region cfgPtr (if is256 then 68 else 52)) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region cfgPtr (if is256 then 68 else 52)) m_out)
      (.call "fill_cfg_words" (as := [i64, i64, i64, i64, i64, i32]) (bs := [])
        (Arg.var cfgPtr, Arg.var rawCtx, Arg.imm (if is256 then 32#64 else 16#64),
         Arg.var noncePtr, Arg.var (iovLen - 16#64), Arg.imm 1#32, ()) fun _ =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z0.1, .imm 24#64, ()) } fun m0 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m0.1, ()) } fun p0 =>
       .load i64 (.var p0.1) fun v_out =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z1 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z1.1, .imm 16#64, ()) } fun m1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var ad, .var m1.1, ()) } fun p1 =>
       .load i64 (.var p1.1) fun v_aad =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z2 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z2.1, .imm 16#64, ()) } fun m2' =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var ad, .var m2'.1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p2.1, .imm 8#64, ()) } fun p2' =>
       .load i64 (.var p2'.1) fun v_alen =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z3 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z3.1, .imm 24#64, ()) } fun m3' =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m3'.1, ()) } fun p3 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p3.1, .imm 8#64, ()) } fun p3' =>
       .load i64 (.var p3'.1) fun v_in =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z4 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z4.1, .imm 24#64, ()) } fun m4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m4.1, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p4.1, .imm 16#64, ()) } fun p4' =>
       .load i64 (.var p4'.1) fun v_ilen =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) openFn
         (Arg.var v_out, Arg.var cfgPtr, Arg.var v_aad, Arg.var v_alen,
          Arg.var v_in, Arg.var v_ilen, ()) fun rc =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var cfgPtr, Arg.imm (BitVec.ofNat 64 (if is256 then 68 else 52)), ()) fun _ =>
       .let_ { sig := [i64], code := .trunc 64 32, args := (.var rc.1, ()) } fun rc32 =>
       .jump done (Arg.var rc32.1, ())) m2 := by
  let ctLen := iovLen.toNat - 16
  let maxOutBv := iovLen - 16#64
  have hmoEq : maxOutBv.toNat = ctLen := by
    dsimp only [maxOutBv, ctLen]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hctLt : ctLen < 2 ^ 64 := hmoEq ▸ maxOutBv.isLt
  have hiovEq : iovLen = BitVec.ofNat 64 (ctLen + 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := iovLen.isLt; omega)]; omega
  have hcfgLen : ∀ mo : Nat,
      (if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 mo
       else AesGcm.aes128GcmBsslCfg key nonce 12 16 mo).length = if is256 then 68 else 52 :=
    fun mo => by
      cases is256 <;> simp [AesGcm.aes128GcmBsslCfg, AesGcm.aes256GcmBsslCfg, hkl, hnl,
        AesGcm.u64ToLEBytes_length]
  have hcfgNfit : (if is256 then 68 else 52) < 2 ^ 64 := by cases is256 <;> decide
  rcases hcase with hC1 | hC2 | hC3 | hC4
  · -- Case 1: partial overlap
    rcases hC1 with ⟨halias, had, hbrK, hbrN, hQ0⟩
    refine aead_gcm_fill_eqM is256 hFill hkl hnl hpkL hm2
      (aeadFrameBytes_of_eqM_stackalloc hbrK hm2 hdisj)
      (aeadFrameBytes_of_eqM_stackalloc hbrN hm2 hdisj) fun m3 hm3 => ?_
    refine aead_gcm_post_fill_loads hm3 hiov0 had ?_
    refine wpRoInd_call_m hOpen ⟨key, nonce, 12, 16, maxOutBv.toNat, Eq m, hkl, hnl,
      by decide, by decide, maxOutBv.isLt, by cases is256 <;> exact hm3, Or.inl ⟨?_, ?_⟩⟩
    · dsimp only [vals, Arg.val]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact halias
    · refine aead_zero_reclaim_wp hZero (cfgN := if is256 then 68 else 52) (hcfgLen _) hcfgNfit
        hm3 fun m5 m6 hm6s hm6p => ?_
      subst hm6p; dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
      exact hdone (0#32, ()) m5 ⟨m, hm6s, hQ0⟩
  · -- Case 2: overflow -> zeroize out[0..ctLen), return 0
    rcases hC2 with ⟨halias, hovf, R, hmR, hfiov, hfad, hfrK, hfrN, hQ0⟩
    refine aead_gcm_fill_eqM is256 hFill hkl hnl hpkL hm2
      (aeadFrameBytes_from_R_to_eqM hmR hfrK hm2 hdisj)
      (aeadFrameBytes_from_R_to_eqM hmR hfrN hm2 hdisj) fun m3 hm3 => ?_
    refine aead_gcm_post_fill_loads hm3 (framePred_sep_exists hmR hfiov)
      (framePred_sep_exists hmR hfad) ?_
    obtain ⟨oldOut, holdL, hmO⟩ := region_to_eq_At hmR
    have hm3' := sep_eqM_sub hmO hm3
    rw [hmoEq] at hm3 hm3'
    refine wpRoInd_call_m hOpen ⟨key, nonce, 12, 16, ctLen, Eq m, hkl, hnl,
      by decide, by decide, hctLt, by cases is256 <;> exact hm3,
      Or.inr (Or.inl ⟨?_, ?_, oldOut, R, holdL,
        by dsimp only [Arg.val]; cases is256 <;> fperm hm3', fun m4 hm4 => ?_⟩)⟩
    · dsimp only [vals, Arg.val]
      rw [show BitVec.ofNat 64 ctLen = maxOutBv from by rw [← hmoEq]; simp]; exact halias
    · dsimp only [vals, Arg.val, AesGcm.gcmBsslOpenBadArgs]
      rcases hovf with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · dsimp only [Arg.val] at hm4
      refine aead_zero_reclaim_wp hZero
        (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 ctLen
          else AesGcm.aes128GcmBsslCfg key nonce 12 16 ctLen)
        (cfgN := if is256 then 68 else 52)
        (P := Eq ((List.replicate ctLen 0).At outPtr) ⋆ R)
        (hcfgLen _) hcfgNfit
        (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => ?_
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
      exact hdone (0#32, ()) m5 ⟨m6, hm6s, hQ0 m6 hm6p⟩
  · -- Case 3: disjoint valid open
    rcases hC3 with ⟨halias, aadBs, ctTag, R, haadL, hctl, haadM, hctM, hmR,
      hfiov, hfad, hfrK, hfrN, hQ1⟩
    have hmR' : ((region outPtr ctLen ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr)) ⋆ R) m := by
      fperm hmR
    refine aead_gcm_fill_eqM is256 hFill hkl hnl hpkL hm2
      (aeadFrameBytes_from_R_to_eqM hmR' hfrK hm2 hdisj)
      (aeadFrameBytes_from_R_to_eqM hmR' hfrN hm2 hdisj) fun m3 hm3 => ?_
    refine aead_gcm_post_fill_loads hm3 (framePred_sep_exists hmR' hfiov)
      (framePred_sep_exists hmR' hfad) ?_
    obtain ⟨oldOut, holdL, hmO⟩ := region_to_eq_At (by fperm hmR : (region outPtr ctLen ⋆ _) m)
    have hm3' := sep_eqM_sub hmO hm3
    rw [hmoEq] at hm3 hm3'
    refine wpRoInd_call_m hOpen ⟨key, nonce, 12, 16, ctLen, Eq m, hkl, hnl,
      by decide, by decide, hctLt, by cases is256 <;> exact hm3,
      Or.inr (Or.inr (Or.inl ⟨?_, rfl, by decide, by decide, oldOut, aadBs, ctTag, ctLen, R,
        by omega, holdL, Nat.le_refl _, haadM, hctM,
        by dsimp only [vals, Arg.val]; rw [haadL]; simp,
        by dsimp only [vals, Arg.val]; exact hiovEq,
        by dsimp only [Arg.val]; cases is256 <;> fperm hm3', fun m4 hm4 => ?_⟩))⟩
    · dsimp only [vals, Arg.val]
      rw [show BitVec.ofNat 64 ctLen = maxOutBv from by rw [← hmoEq]; simp]; exact halias
    · dsimp only [Arg.val] at hm4
      cases hop : AesGcm.aesGcmOpenVarTag is256 key nonce aadBs (ctTag.take ctLen)
          (ctTag.drop ctLen) 16 with
      | none =>
        simp only [hop] at hm4
        refine aead_zero_reclaim_wp hZero
          (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 ctLen
            else AesGcm.aes128GcmBsslCfg key nonce 12 16 ctLen)
          (cfgN := if is256 then 68 else 52)
          (P := Eq ((List.replicate ctLen (0 : UInt8)).At outPtr) ⋆
            Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R)
          (hcfgLen _) hcfgNfit
          (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => ?_
        dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
        have hop' : aesGcmOpenBytes is256 key nonce aadBs (ctTag.take ctLen) (ctTag.drop ctLen) =
            none := by rw [aesGcmOpenBytes_eq_varTag]; exact hop
        have hQ' := hQ1 m6; dsimp only at hQ'; rw [hop'] at hQ'
        exact hdone _ m5 ⟨m6, hm6s, hQ' (by fperm hm6p)⟩
      | some pt =>
        simp only [hop, show oldOut.drop ctLen = [] by simp [holdL], List.append_nil] at hm4
        refine aead_zero_reclaim_wp hZero
          (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 ctLen
            else AesGcm.aes128GcmBsslCfg key nonce 12 16 ctLen)
          (cfgN := if is256 then 68 else 52)
          (P := Eq (pt.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R)
          (hcfgLen _) hcfgNfit
          (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => ?_
        dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
        have hop' : aesGcmOpenBytes is256 key nonce aadBs (ctTag.take ctLen) (ctTag.drop ctLen) =
            some pt := by rw [aesGcmOpenBytes_eq_varTag]; exact hop
        have hQ' := hQ1 m6; dsimp only at hQ'; rw [hop'] at hQ'
        exact hdone _ m5 ⟨m6, hm6s, hQ' (by fperm hm6p)⟩
  · -- Case 4: exact in-place (outPtr = ctPtr) valid open
    rcases hC4 with ⟨rfl, aadBs, ctTag, R, haadL, hctl, haadM, hctM, hmR,
      hfiov, hfad, hfrK, hfrN, hQ1⟩
    have hmR' : ((Eq (ctTag.At outPtr) ⋆ Eq (aadBs.At aadPtr)) ⋆ R) m := by fperm hmR
    refine aead_gcm_fill_eqM is256 hFill hkl hnl hpkL hm2
      (aeadFrameBytes_from_R_to_eqM hmR' hfrK hm2 hdisj)
      (aeadFrameBytes_from_R_to_eqM hmR' hfrN hm2 hdisj) fun m3 hm3 => ?_
    refine aead_gcm_post_fill_loads hm3 (framePred_sep_exists hmR' hfiov)
      (framePred_sep_exists hmR' hfad) ?_
    have hm3' := sep_eqM_sub hmR hm3
    rw [hmoEq] at hm3 hm3'
    refine wpRoInd_call_m hOpen ⟨key, nonce, 12, 16, ctLen, Eq m, hkl, hnl,
      by decide, by decide, hctLt, by cases is256 <;> exact hm3,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by decide, by decide, ctTag, [], aadBs, ctLen, R,
        by omega, Nat.le_refl _, by simp,
        by simp only [List.length_nil]; have := iovLen.isLt; omega, haadM, hctM,
        by dsimp only [vals, Arg.val]; rw [haadL]; simp,
        by dsimp only [vals, Arg.val]; exact hiovEq,
        by dsimp only [Arg.val]; rw [List.append_nil]; cases is256 <;> fperm hm3',
        fun m4 hm4 => ?_⟩))⟩
    dsimp only [Arg.val] at hm4
    cases hop : AesGcm.aesGcmOpenVarTag is256 key nonce aadBs (ctTag.take ctLen)
        (ctTag.drop ctLen) 16 with
    | none =>
      simp only [hop, List.append_nil] at hm4
      refine aead_zero_reclaim_wp hZero
        (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 ctLen
          else AesGcm.aes128GcmBsslCfg key nonce 12 16 ctLen)
        (cfgN := if is256 then 68 else 52)
        (P := Eq ((List.replicate ctLen (0 : UInt8) ++ ctTag.drop ctLen).At outPtr) ⋆
          Eq (aadBs.At aadPtr) ⋆ R)
        (hcfgLen _) hcfgNfit
        (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => ?_
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
      have hop' : aesGcmOpenBytes is256 key nonce aadBs (ctTag.take ctLen) (ctTag.drop ctLen) =
          none := by rw [aesGcmOpenBytes_eq_varTag]; exact hop
      have hQ' := hQ1 m6; dsimp only at hQ'; rw [hop'] at hQ'
      exact hdone _ m5 ⟨m6, hm6s, hQ' (by fperm hm6p)⟩
    | some pt =>
      simp only [hop, List.append_nil] at hm4
      refine aead_zero_reclaim_wp hZero
        (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 ctLen
          else AesGcm.aes128GcmBsslCfg key nonce 12 16 ctLen)
        (cfgN := if is256 then 68 else 52)
        (P := Eq ((pt ++ ctTag.drop ctLen).At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R)
        (hcfgLen _) hcfgNfit
        (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => ?_
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
      have hop' : aesGcmOpenBytes is256 key nonce aadBs (ctTag.take ctLen) (ctTag.drop ctLen) =
          some pt := by rw [aesGcmOpenBytes_eq_varTag]; exact hop
      have hQ' := hQ1 m6; dsimp only at hQ'; rw [hop'] at hQ'
      exact hdone _ m5 ⟨m6, hm6s, hQ' (by fperm hm6p)⟩

public theorem aead_gcm_sealv_core (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (is256 : Bool)
    (hFill : Γ.Has "fill_cfg_words" (fillCfgWordsSpec ro))
    (hSeal : Γ.Has (if is256 then "aes256_gcm_bssl_seal" else "aes128_gcm_bssl_seal")
      (AesGcm.aesGcmBsslSealSpec is256))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, aeadGcmSealvSpec ro is256 xs m Q X →
      Func.wpRoInd ro Γ Ψ
        (if is256 then bssl_aead_aes256_sealv_body else bssl_aead_aes128_sealv_body) xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [aeadGcmSealvSpec] at hspec
  by_cases hbad : numIovs ≠ 1#64 ∨ numAd ≠ 1#64
  · rw [ite_eq_left hbad] at hspec
    cases is256 <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Func.wpRoInd, bssl_aead_aes128_sealv_body, bssl_aead_aes256_sealv_body]
      rcases hbad with h1 | h2
      · sym => fsteps
      · by_cases h1 : numIovs = 1#64 <;> ((try subst h1); sym => fsteps))
  · rw [ite_eq_right hbad] at hspec
    obtain ⟨rfl, rfl⟩ := aead_counts_ok hbad
    rcases hspec with ⟨outPtr, ptPtr, ptLen, aadPtr, aadLen, key, nonce, hkl, hnl, hcase⟩
    have hiov : ∃ R0, (IovecMem iovs outPtr ptPtr ptLen ⋆ R0) m := by
      rcases hcase with h | h | h | h
      · exact h.2.1
      · rcases h.2.2 with ⟨R, hmR, hfi, _⟩; exact framePred_sep_exists hmR hfi
      · rcases h.2 with ⟨_, _, R, _, _, _, _, hmR, hfi, _⟩
        exact framePred_sep_exists (by fperm hmR) hfi
      · rcases h.2 with ⟨_, _, R, _, _, _, _, hmR, hfi, _⟩
        exact framePred_sep_exists (by fperm hmR) hfi
    obtain ⟨R0, hR0⟩ := hiov
    have hldLenM := (iovec_loads_mem hR0).2.2
    have hldLen := loadVal_roLoadMem_of_mem (ro := ro.mem) hldLenM
    cases is256 <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at hkl hSeal ⊢
      dsimp only [Func.wpRoInd, bssl_aead_aes128_sealv_body, bssl_aead_aes256_sealv_body]
      sym => fsteps; tactic =>
        rename_i m2 pk _ hpkL hm2
        have hdisj := pk_ro_disj (ro := ro.mem) hm2 ‹_› (by omega)
        have hldLen2 := loadVal_of_sep_eqM (ro := ro) (m3 := m2)
          (by rw [bytes_eq_eq_At] at hm2; fperm hm2) hldLen hldLenM
        dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64, i32]
        refine ⟨ptLen, by simpa using hldLen2, ?_⟩
        exact aead_gcm_seal_4case_wp _ hFill hSeal hZero hkl hnl (by dsimp; omega) hdisj hm2 ‹_›
          hcase)

public theorem aead_gcm_openv_core (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (is256 : Bool)
    (hFill : Γ.Has "fill_cfg_words" (fillCfgWordsSpec ro))
    (hOpen : Γ.Has (if is256 then "aes256_gcm_bssl_open" else "aes128_gcm_bssl_open")
      (AesGcm.aesGcmBsslOpenSpec is256))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, aeadGcmOpenvSpec ro is256 xs m Q X →
      Func.wpRoInd ro Γ Ψ
        (if is256 then bssl_aead_aes256_openv_body else bssl_aead_aes128_openv_body) xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [aeadGcmOpenvSpec] at hspec
  by_cases hbad : numIovs ≠ 1#64 ∨ numAd ≠ 1#64
  · rw [ite_eq_left hbad] at hspec
    cases is256 <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Func.wpRoInd, bssl_aead_aes128_openv_body, bssl_aead_aes256_openv_body]
      rcases hbad with h1 | h2
      · sym => fsteps
      · by_cases h1 : numIovs = 1#64 <;> ((try subst h1); sym => fsteps))
  · rw [ite_eq_right hbad] at hspec
    obtain ⟨rfl, rfl⟩ := aead_counts_ok hbad
    rcases hspec with ⟨outPtr, ctPtr, iovLen, R0, hm0, hrest⟩
    have hldLenM := (iovec_loads_mem hm0).2.2
    have hldLen := loadVal_roLoadMem_of_mem (ro := ro.mem) hldLenM
    by_cases hsh : iovLen.toNat < 16
    · rw [ite_eq_left hsh] at hrest
      cases is256 <;> (
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [Func.wpRoInd, bssl_aead_aes128_openv_body, bssl_aead_aes256_openv_body]
        dsimp only [IovecMem] at hm0; sym => fsteps)
    · rw [ite_eq_right hsh] at hrest
      rcases hrest with ⟨aadPtr, aadLen, key, nonce, hkl, hnl, hcase⟩
      cases is256 <;> (
        simp only [Bool.false_eq_true, ↓reduceIte] at hkl hOpen ⊢
        dsimp only [Func.wpRoInd, bssl_aead_aes128_openv_body, bssl_aead_aes256_openv_body]
        have hm0' := hm0; dsimp only [IovecMem] at hm0'
        sym => fsteps; tactic =>
          clear hm0'
          sym => fsteps; tactic =>
            rename_i m2 pk _ hpkL hm2
            have hdisj := pk_ro_disj (ro := ro.mem) hm2 ‹_› (by omega)
            have hldLen2 := loadVal_of_sep_eqM (ro := ro) (m3 := m2)
              (by rw [bytes_eq_eq_At] at hm2; fperm hm2) hldLen hldLenM
            dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64, i32]
            refine ⟨iovLen, by simpa using hldLen2, ?_⟩
            exact aead_gcm_open_4case_wp _ hFill hOpen hZero hkl hnl (by dsimp; omega) hsh hdisj hm2
              ‹_› ⟨R0, hm0⟩ hcase)

#assert_std3 aead_gcm_sealv_core
#assert_std3 aead_gcm_openv_core

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes

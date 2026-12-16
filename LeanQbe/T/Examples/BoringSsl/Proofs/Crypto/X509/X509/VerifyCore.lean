/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Core WP Proof for `bssl_x509_verify_ed25519_{der,ca_depth_der}`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem memBytesReadable_of_frameRam {A R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (hm : (A ⋆ R) m) (hR : X509FrameRamReadable R p bs) : MemBytesReadable m p bs := by
  obtain ⟨mr, hmSplit, hmr⟩ := sep_exists_split (by fperm hm : (R ⋆ A) m)
  obtain ⟨R', hr⟩ := hR mr hmr
  have h1 := sep_subst_eq_l hmSplit hr
  exact ⟨R' ⋆ A, by fperm h1⟩

private theorem memBytesReadable_slice {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {off len : Nat} (hm : MemBytesReadable m p bs) (hFit : off + len ≤ bs.length)
    (hLen : bs.length ≤ 2 ^ 64) :
    MemBytesReadable m (p + BitVec.ofNat 64 off) ((bs.drop off).take len) :=
  ram_slice hm hFit hLen

/-- Shared core proof for `bssl_x509_verify_ed25519_der` (`mode = 0, depth = 0`) and
`bssl_x509_verify_ed25519_ca_depth_der` (`mode = 1, depth = depthBelow`). -/
public theorem wpRoInd_x509_verify_core {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hImpl : Γ.Has "asym_extract_ed25519_cert_impl" (asymExtractEd25519CertImplSpec ro))
    (hVer : Γ.Has "bssl_ed25519_verify" (bsslEd25519VerifySpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (certPtr certLen caPtr outPubPtr : BitVec 64) (modeArg : Arg Val i32) (depthArg : Arg Val i64)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hspec : x509VerifyEd25519CoreSpec ro modeArg.val.toNat depthArg.val.toNat
      certPtr certLen caPtr outPubPtr m Q) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var caPtr, Arg.imm 0#64, ()) } fun p1 =>
       .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
       (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var outPubPtr, Arg.imm 0#64, ()) } fun p2 =>
        .jnz (Arg.var p2.fst) (.ret (Arg.imm 0#32, ()))
        (.stackalloc 24 8 (ts := [i32]) (fun mp done =>
          .store (t := i64) (Arg.imm 0#64) (Arg.var mp)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var mp, Arg.imm 8#64, ()) }
            fun q1 => .store (t := i64) (Arg.imm 0#64) (Arg.var q1.fst)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var mp, Arg.imm 16#64, ()) }
              fun q2 => .store (t := i64) (Arg.imm 0#64) (Arg.var q2.fst)
              (.let_ { sig := [i32], code := OpCode.sext 32 64,
                       args := (Arg.imm 0, ()) } fun a0 =>
               .let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var a0.fst, Arg.imm 8, ()) } fun b0 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var mp, Arg.var b0.fst, ()) } fun c0 =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var c0.fst)
               (.let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm 1, ()) } fun a1 =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var a1.fst, Arg.imm 8, ()) } fun b1 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var mp, Arg.var b1.fst, ()) } fun c1 =>
                .store (t := i64) (Arg.imm 0#64) (Arg.var c1.fst)
                (.let_ { sig := [i32], code := OpCode.sext 32 64,
                         args := (Arg.imm 2, ()) } fun a2 =>
                 .let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a2.fst, Arg.imm 8, ()) } fun b2 =>
                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var mp, Arg.var b2.fst, ()) } fun c2 =>
                 .store (t := i64) (Arg.imm 0#64) (Arg.var c2.fst)
                 (.let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 0, ()) } fun d0 =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var d0.fst, Arg.imm 8, ()) } fun d1 =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var mp, Arg.var d1.fst, ()) } fun d2 =>
                  .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i32])
                    "asym_extract_ed25519_cert_impl"
                    (Arg.var certPtr, Arg.var certLen, Arg.var d2.fst, Arg.var outPubPtr,
                     modeArg, depthArg, ()) fun rImpl =>
                  .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                          args := (Arg.var rImpl.fst, Arg.imm 0#32, ()) } fun cImpl =>
                  .jnz (Arg.var cImpl.fst)
                    (.let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 0, ()) } fun e0 =>
                     .let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var e0.fst, Arg.imm 8, ()) } fun e1 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var mp, Arg.var e1.fst, ()) } fun e2 =>
                     .load i64 (Arg.var e2.fst) fun vOff =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var certPtr, Arg.var vOff, ()) } fun tbsPtr =>
                     .let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 1, ()) } fun f0 =>
                     .let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var f0.fst, Arg.imm 8, ()) } fun f1 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var mp, Arg.var f1.fst, ()) } fun f2 =>
                     .load i64 (Arg.var f2.fst) fun vLen =>
                     .let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 2, ()) } fun g0 =>
                     .let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var g0.fst, Arg.imm 8, ()) } fun g1 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var mp, Arg.var g1.fst, ()) } fun g2 =>
                     .load i64 (Arg.var g2.fst) fun vSig =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var certPtr, Arg.var vSig, ()) } fun sigPtr =>
                     .call (as := [i64, i64, i64, i64]) (bs := [i32]) "bssl_ed25519_verify"
                       (Arg.var caPtr, Arg.var tbsPtr.fst, Arg.var vLen, Arg.var sigPtr.fst, ())
                       fun rVer =>
                     .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                             args := (Arg.var rVer.fst, Arg.imm 0#32, ()) } fun cVer =>
                     .jnz (Arg.var cVer.fst)
                       (.jump done (Arg.imm 1#32, ()))
                       (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                          (Arg.var outPubPtr, Arg.imm 32#64, ()) fun _ =>
                        .jump done (Arg.imm 0#32, ())))
                    (.jump done (Arg.imm 0#32, ())))))))))
          fun r => .ret (Arg.var r.fst, ())))) m := by
  dsimp only [x509VerifyEd25519CoreSpec] at hspec
  by_cases hCa0 : caPtr = 0#64
  · subst hCa0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hCa0 ?_
  by_cases hPub0 : outPubPtr = 0#64
  · subst hPub0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hPub0 ?_
  refine wpRoInd_sa_meta3 (H := Eq m) rfl fun mp m1 hm1 hDisj1 hNull1 dMp hdMp => ?_
  have hAddr0 : mp + BitVec.signExtend 64 (0 : BitVec 32) * 8 = mp := by
    rw [bv_m0_8, BitVec.add_zero]
  by_cases hCert0 : certPtr = 0#64
  · subst hCert0; rw [ite_eq_left (Or.inr (Or.inr rfl))] at hspec
    refine wpRoInd_call_has hImpl (fun r m' => r.1 = 0#32 ∧ m' = m1) ?_ ?_
    · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hAddr0, ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      refine wpRoInd_jnz_ne0_0 ?_
      exact hdMp (0#32, ()) m1 (Eq m) (by fperm hm1) fun _ heq => heq ▸ hspec
  rw [ite_eq_right (by intro h; rcases h with h | h | h
                       · exact hCa0 h
                       · exact hPub0 h
                       · exact hCert0 h)] at hspec
  obtain ⟨hNull0, certDer, hCertLen, hNoWrap, hMatch⟩ := hspec
  obtain ⟨hNull1', hMpNe⟩ := hNull1 hNull0
  cases hExt : extractEd25519CertFull certDer modeArg.val.toNat depthArg.val.toNat with
  | none =>
    rw [hExt] at hMatch; obtain ⟨hBr, hQ0⟩ := hMatch
    have hfb1 : X509FrameBytesReadable ro m1 (Eq m) certPtr certDer := by
      rcases hBr with ⟨R', hm'⟩ | ⟨hdisj, R_ro, hro⟩
      · exact Or.inl fun mr hmr => hmr ▸ ⟨R', hm'⟩
      · exact Or.inr ⟨hDisj1 hdisj, R_ro, hro⟩
    refine wpRoInd_call_has hImpl (fun r m' => r.1 = 0#32 ∧ (region mp 24 ⋆ Eq m) m') ?_ ?_
    · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hAddr0, ite_eq_right (by intro h; rcases h with h | h | h
                                   · exact hCert0 h
                                   · exact hMpNe h
                                   · exact hPub0 h)]
      refine ⟨hNull1', certDer, Eq m, hCertLen, hNoWrap, ?_⟩
      change match extractEd25519CertFull certDer modeArg.val.toNat depthArg.val.toNat with
        | none => _ | some _ => _
      rw [hExt]; exact ⟨hm1, hfb1, fun _ hm' => ⟨rfl, hm'⟩⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      refine wpRoInd_jnz_ne0_0 ?_
      exact hdMp (0#32, ()) m' (Eq m) (by fperm hm') fun _ heq => heq ▸ hQ0
  | some ext =>
    rw [hExt] at hMatch; obtain ⟨caPkBs, R, hCaLen, hmOut, hRamCert, hRamCa, hVerMatch⟩ := hMatch
    obtain ⟨hTbsB, hSigB, hPubL⟩ := extractEd25519CertFull_bounds hExt
    have hm1' : (region mp 24 ⋆ region outPubPtr 32 ⋆ R) m1 := by
      have hs := sep_subst_eq_l (by fperm hm1 : (Eq m ⋆ region mp 24) m1) hmOut; fperm hs
    refine wpRoInd_call_has hImpl (fun r m' => r.1 = 1#32 ∧
        (meta3Mem mp (BitVec.ofNat 64 ext.tbsOff) (BitVec.ofNat 64 ext.tbsLen)
          (BitVec.ofNat 64 ext.sigOff) ⋆ Eq (ext.pub32.At outPubPtr) ⋆ R) m') ?_ ?_
    · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hAddr0, ite_eq_right (by intro h; rcases h with h | h | h
                                   · exact hCert0 h
                                   · exact hMpNe h
                                   · exact hPub0 h)]
      refine ⟨hNull1', certDer, R, hCertLen, hNoWrap, ?_⟩
      change match extractEd25519CertFull certDer modeArg.val.toNat depthArg.val.toNat with
        | none => _ | some _ => _
      rw [hExt]; exact ⟨hm1', frameBytesReadable_of_ram hRamCert, fun _ hm' => ⟨rfl, hm'⟩⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      refine wpRoInd_jnz_ne0_1 ?_
      have hLd0 : loadVal (roLoadMem ro.mem m') i64
          (mp + BitVec.signExtend 64 (0 : BitVec 32) * 8) = some (BitVec.ofNat 64 ext.tbsOff) := by
        rw [bv_m0_8, BitVec.add_zero]
        exact load_cell64_ro (by unfold meta3Mem at hm'; fperm hm')
      have hLd1 : loadVal (roLoadMem ro.mem m') i64
          (mp + BitVec.signExtend 64 (1 : BitVec 32) * 8) = some (BitVec.ofNat 64 ext.tbsLen) := by
        rw [bv_m1_8]; exact load_cell64_ro (by unfold meta3Mem at hm'; fperm hm')
      have hLd2 : loadVal (roLoadMem ro.mem m') i64
          (mp + BitVec.signExtend 64 (2 : BitVec 32) * 8) = some (BitVec.ofNat 64 ext.sigOff) := by
        rw [bv_m2_8]; exact load_cell64_ro (by unfold meta3Mem at hm'; fperm hm')
      refine ⟨BitVec.ofNat 64 ext.tbsOff, hLd0, BitVec.ofNat 64 ext.tbsLen, hLd1,
        BitVec.ofNat 64 ext.sigOff, hLd2, ?_⟩
      let tbsBs := (certDer.drop ext.tbsOff).take ext.tbsLen
      let sigBs := (certDer.drop ext.sigOff).take 64
      have hTbsL : tbsBs.length = ext.tbsLen := by
        dsimp only [tbsBs]; rw [List.length_take, List.length_drop]; omega
      have hSigL : sigBs.length = 64 := by
        dsimp only [sigBs]; rw [List.length_take, List.length_drop]; omega
      have hCertFit : certDer.length ≤ 2 ^ 64 := by omega
      have hCertM : MemBytesReadable m' certPtr certDer :=
        memBytesReadable_of_frameRam
          (by fperm hm' : ((meta3Mem mp _ _ _ ⋆ Eq (ext.pub32.At outPubPtr)) ⋆ R) m') hRamCert
      have hCaM : MemBytesReadable m' caPtr caPkBs :=
        memBytesReadable_of_frameRam
          (by fperm hm' : ((meta3Mem mp _ _ _ ⋆ Eq (ext.pub32.At outPubPtr)) ⋆ R) m') hRamCa
      have hTbsM : MemBytesReadable m' (certPtr + BitVec.ofNat 64 ext.tbsOff) tbsBs :=
        memBytesReadable_slice hCertM hTbsB hCertFit
      have hSigM : MemBytesReadable m' (certPtr + BitVec.ofNat 64 ext.sigOff) sigBs :=
        memBytesReadable_slice hCertM hSigB hCertFit
      have hSigPtrNe : certPtr + BitVec.ofNat 64 ext.sigOff ≠ 0#64 :=
        ptr_add_ne_zero hCert0 hNoWrap (by omega)
      have hTbsPtrNe : certPtr + BitVec.ofNat 64 ext.tbsOff ≠ 0#64 :=
        ptr_add_ne_zero hCert0 hNoWrap (by omega)
      let verOk := ed25519VerifySpec caPkBs tbsBs sigBs
      refine wpRoInd_call_has hVer
        (fun r mv => mv = m' ∧ r.1 = if verOk then 1#32 else 0#32) ?_ ?_
      · dsimp only [bsslEd25519VerifySpec, vals, Arg.val, lift2, i64]
        rw [ite_eq_right (by intro h; rcases h with h | h | ⟨_, h⟩
                             · exact hCa0 h
                             · exact hSigPtrNe h
                             · exact hTbsPtrNe h)]
        refine ⟨caPkBs, tbsBs, sigBs, hCaLen, hSigL, ?_, hCaM, hSigM, fun _ => hTbsM, rfl, rfl⟩
        rw [hTbsL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · rintro ⟨rv, ⟨⟩⟩ mv ⟨hmv, hrv⟩; subst mv; subst hrv
        have hmReg := meta3Mem_to_region (by fperm hm')
        have hVerDef : verifyEd25519CertDepth certDer caPkBs modeArg.val.toNat depthArg.val.toNat =
            if verOk then some ext.pub32 else none := by
          unfold verifyEd25519CertDepth; rw [hExt]
        rw [hVerDef] at hVerMatch
        cases hv : verOk with
        | true =>
          rw [hv] at hVerMatch
          refine wpRoInd_jnz_ne0_1 ?_
          exact hdMp (1#32, ()) m' (Eq (ext.pub32.At outPubPtr) ⋆ R) (by fperm hmReg) hVerMatch
        | false =>
          rw [hv] at hVerMatch
          refine wpRoInd_jnz_ne0_0 ?_
          have hmPubReg := bytes_to_region_sep hPubL (by fperm hmReg :
            (Eq (ext.pub32.At outPubPtr) ⋆ (region mp 24 ⋆ R)) m')
          refine wpRoInd_call_has hZero (fun () mZ =>
              (Eq ((List.replicate 32 (0 : UInt8)).At outPubPtr) ⋆ (region mp 24 ⋆ R)) mZ)
            (by dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                exact ⟨region mp 24 ⋆ R, hmPubReg, fun _ h => h⟩)
            fun () mZ hmZ => hdMp (0#32, ()) mZ
              (Eq ((List.replicate 32 (0 : UInt8)).At outPubPtr) ⋆ R) (by fperm hmZ) hVerMatch

#assert_std3 wpRoInd_x509_verify_core

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

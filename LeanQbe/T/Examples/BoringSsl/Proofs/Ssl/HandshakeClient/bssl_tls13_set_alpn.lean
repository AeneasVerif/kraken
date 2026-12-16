/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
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
# WP Soundness Proof for `bssl_tls13_set_alpn` (`Proofs.Ssl.HandshakeClient.bssl_tls13_set_alpn`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- Canonical WP proof for `bssl_tls13_set_alpn` against `bsslTls13SetAlpnSpec ro`:
gates all heap requirements strictly after null/bounds checks, validates RFC 7301 wire-list
framing without requiring `hs` ownership on malformed lists, supports RAM or `.rodata` `protos`,
and preserves every unmodified field of `SSL_HANDSHAKE`. -/
public theorem bssl_tls13_set_alpn_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslTls13SetAlpnSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_set_alpn_body a m Q X := by
  rintro ⟨hsPtr, protosPtr, protosLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_tls13_set_alpn_body
  by_cases hguard : hsPtr = 0#64 ∨ protosPtr = 0#64 ∨ protosLen.toNat < 2 ∨ 32 < protosLen.toNat
  · rw [bsslTls13SetAlpnSpec, ite_eq_left hguard] at hspec
    rcases hguard with rfl | rfl | hlt2 | hgt32
    · sym => fsteps
    · sym => fsteps
    · have : protosLen < 2#64 := by rw [BitVec.lt_def]; simp; omega
      sym => fsteps
    · have : 32#64 < protosLen := by rw [BitVec.lt_def]; simp; omega
      sym => fsteps
  · rw [bsslTls13SetAlpnSpec, ite_eq_right hguard] at hspec
    rcases hspec with ⟨protosBs, hprotosL, hbranch⟩
    simp only [not_or, Nat.not_lt] at hguard; rcases hguard with ⟨hnnHs, hnnP, hge2, hle32⟩
    have hnotLt2 : ¬ (protosLen < 2#64) := by rw [BitVec.lt_def]; simp; omega
    have hnotGt32 : ¬ (32#64 < protosLen) := by rw [BitVec.lt_def]; simp; omega
    have hReadP : BytesReadable ro m protosPtr protosBs := by
      by_cases hv : validAlpnList protosBs = false
      · rw [ite_eq_left hv] at hbranch; exact hbranch.1
      · rw [ite_eq_right hv] at hbranch
        rcases hbranch with ⟨hs, R, hm, hRead, _⟩
        exact bytesReadableDisj_to_bytesReadable ro (Eq (hs.At hsPtr)) R m protosPtr protosBs
          hm hRead
    have hValEq : validAlpnList protosBs = validAlpnListAux protosBs 0 protosBs.length := by
      unfold validAlpnList; simp [show 2 ≤ protosBs.length by omega,
        show protosBs.length ≤ 32 by omega]
    let Inv : Tup Val [i64] → Mem 64 → Prop := fun (p, ()) m' =>
      m' = m ∧ p.toNat ≤ protosLen.toNat ∧
      validAlpnListAux protosBs p.toNat (protosLen.toNat - p.toNat) = validAlpnList protosBs
    have hStepNat : ∀ (p : BitVec 64) (hplt : p.toNat < protosBs.length),
        (p + 1 + (protosBs[p.toNat]'hplt).toBitVec.setWidth 64).toNat =
          p.toNat + 1 + (protosBs[p.toNat]'hplt).toNat := fun p hplt => by
      have := (protosBs[p.toNat]'hplt).toNat_lt
      rw [BitVec.toNat_add, BitVec.toNat_add, bv_zext_toNat (by decide : 8 ≤ 64),
        UInt8.toNat_toBitVec, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp; ftactic =>
        refine wpRoInd_loop_inv Inv (fun (p, ()) _ => protosLen.toNat - p.toNat)
          (fun J hJ => ?_) (fun J (p, ()) m' hInv ih => ?_)
      · fsteps; tactic =>
          exact ⟨rfl, Nat.zero_le _, by simp [hprotosL, hValEq]⟩
      · ftactic =>
          rename_i hmEq hple hval; subst hmEq
          by_cases hpltBv : p < protosLen
          · have hplt : p.toNat < protosBs.length := by rw [BitVec.lt_def] at hpltBv; omega
            have hLd : loadVal (roLoadMem ro.mem m') i8 (protosPtr + p) =
                some (protosBs[p.toNat]'hplt).toBitVec := by
              have h1 := bytesReadable_load_byte ro m' protosPtr protosBs p.toNat hplt
                (by omega) hReadP
              rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
            sym =>
              fsteps; ftactic =>
                refine ⟨_, by simpa [Arg.val] using hLd, ?_⟩
                sym =>
                  fsteps
                  · tactic =>
                      have hnz : (protosBs[p.toNat]'hplt).toNat = 0 := by
                        have hbv0 := congrArg BitVec.toNat ‹BitVec.setWidth 64 _ = 0#64›
                        rwa [bv_zext_toNat (by decide : 8 ≤ 64), UInt8.toNat_toBitVec] at hbv0
                      have hfalse : validAlpnList protosBs = false := hval.symm.trans (by
                        cases hf : protosLen.toNat - p.toNat with
                        | zero => omega | succ f' => simp [validAlpnListAux, hplt, hnz])
                      rw [ite_eq_left hfalse] at hbranch; exact hbranch.2
                  · tactic =>
                      have := (protosBs[p.toNat]'hplt).toNat_lt
                      rename_i hc
                      simp only [UInt8.toNat_toBitVec, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega : p.toNat + 1 +
                          (protosBs[p.toNat]'hplt).toNat < 2 ^ 64)] at hc
                      have hgt :
                          p.toNat + 1 + (protosBs[p.toNat]'hplt).toNat > protosBs.length := by
                        omega
                      have hfalse : validAlpnList protosBs = false := hval.symm.trans (by
                        cases hf : protosLen.toNat - p.toNat with
                        | zero => omega | succ f' => simp [validAlpnListAux, hplt, hgt])
                      rw [ite_eq_left hfalse] at hbranch; exact hbranch.2
                  · tactic =>
                      have hnNe0 : (protosBs[p.toNat]'hplt).toNat ≠ 0 := fun hz =>
                        ‹¬ BitVec.setWidth 64 _ = 0#64› (BitVec.eq_of_toNat_eq (by
                          rw [bv_zext_toNat (by decide : 8 ≤ 64), UInt8.toNat_toBitVec]; exact hz))
                      rw [hStepNat p hplt]; omega
                  · tactic =>
                      have := (protosBs[p.toNat]'hplt).toNat_lt
                      rename_i hc
                      simp only [UInt8.toNat_toBitVec, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega : p.toNat + 1 +
                          (protosBs[p.toNat]'hplt).toNat < 2 ^ 64)] at hc
                      have hle' : p.toNat + 1 + (protosBs[p.toNat]'hplt).toNat ≤
                          protosLen.toNat := by omega
                      have hnNe0 : (protosBs[p.toNat]'hplt).toNat ≠ 0 := fun hz =>
                        ‹¬ BitVec.setWidth 64 _ = 0#64› (BitVec.eq_of_toNat_eq (by
                          rw [bv_zext_toNat (by decide : 8 ≤ 64), UInt8.toNat_toBitVec]; exact hz))
                      dsimp only [Inv]; rw [hStepNat p hplt]; refine ⟨rfl, hle', ?_⟩
                      cases hf : protosLen.toNat - p.toNat with
                      | zero => omega
                      | succ f' =>
                        rw [hf] at hval; simp only [validAlpnListAux, hplt, ↓reduceDIte] at hval
                        have hcond0 : ((protosBs[p.toNat]'hplt).toNat == 0 ||
                            decide (p.toNat + 1 + (protosBs[p.toNat]'hplt).toNat >
                              protosBs.length)) = false := by
                          simp [hnNe0]; omega
                        simp only [hcond0, Bool.false_eq_true, ↓reduceIte] at hval
                        exact hval.symm ▸ validAlpnListAux_mono protosBs _ _ f'
                          (by omega) (by omega)
          · have hpEq : p.toNat = protosLen.toNat := by rw [BitVec.lt_def] at hpltBv; omega
            have hvTrue : validAlpnList protosBs = true := by
              rw [← hval, hpEq, Nat.sub_self]; simp [validAlpnListAux, hprotosL]
            rw [ite_eq_right (by simp [hvTrue])] at hbranch
            rcases hbranch with ⟨hs, R, hm, hRead, hQ⟩
            have hmF := hs_arr_prefix_focus hsPtr hs 2664 32 protosLen.toNat R m'
              (by decide) (by omega) hm
            have hReadCall := bytesReadableDisj_frame_l ro
              (Eq ((hs.toBytes.drop (2664 + protosLen.toNat)).At
                (hsPtr + 2664#64 + BitVec.ofNat 64 protosLen.toNat)) ⋆
                Eq ((hs.toBytes.take 2664).At hsPtr)) R m' protosPtr protosBs hRead
            sym =>
              fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call (vs := (hsPtr + 2664#64, protosPtr, protosLen, ()))
                  (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
                  (hMemcpy _ m' _ _ (Or.inr (Or.inr ⟨protosBs, _, hprotosL, by fperm hmF,
                    bytesReadableDisj_to_memcpy ro _ m' protosPtr protosBs (by
                      rcases hReadCall with hram | hro
                      · left; intro mr hmr; exact hram mr (by fperm hmr)
                      · exact Or.inr hro),
                    fun m1 hm1 => ?_⟩)))
                let hs1 := hs.set_alpn (Spec.Ssl.HandshakeClient.c0ArrSetPrefix hs.alpn protosBs)
                have hhs1_eq : (Eq (hs1.At hsPtr) ⋆ R) m1 := by
                  have hm1' : (Eq (protosBs.At (hsPtr + BitVec.ofNat 64 2664)) ⋆
                      (Eq ((hs.toBytes.drop (2664 + protosBs.length)).At
                        (hsPtr + BitVec.ofNat 64 2664 + BitVec.ofNat 64 protosBs.length)) ⋆
                        (Eq ((hs.toBytes.take 2664).At hsPtr) ⋆ R))) m1 := by
                    rw [hprotosL]; fperm hm1
                  exact hs_arr_prefix_unfocus hsPtr hs hs1 2664 hs.alpn protosBs R m1 (by decide)
                    (by omega) (SSL_HANDSHAKE.slice_alpn hs) (SSL_HANDSHAKE.set_alpn_toBytes hs _)
                    hm1'
                clear hm1 hmF
                have hlen8 : protosLen.setWidth 8 = BitVec.ofNat 8 protosBs.length := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hprotosL]
                sym => fsteps; tactic =>
                  have hmaskEq :
                      BitVec.setWidth 16 (BitVec.setWidth 32 hs.ch_exts_sent_mask ||| 8#32) =
                      hs.ch_exts_sent_mask ||| 8#16 := by
                    rw [show (8#32 : BitVec 32) = (8#16).setWidth 32 from rfl,
                      bv16_or_zext32_trunc16]
                  unfold hsSetAlpn
                  rw [← hlen8, ← hmaskEq]; framecalc

#assert_std3 bssl_tls13_set_alpn_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

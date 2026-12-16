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
# WP Soundness Proof for `bssl_tls13_set_sni` (`Proofs.Ssl.HandshakeClient.bssl_tls13_set_sni`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- Canonical WP proof for `bssl_tls13_set_sni` against `bsslTls13SetSniSpec ro`:
gates all heap requirements strictly after null/bounds checks, accepts RAM or `.rodata`
`host` via `BytesReadableDisj`, and preserves every unmodified field of `SSL_HANDSHAKE`. -/
public theorem bssl_tls13_set_sni_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslTls13SetSniSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_set_sni_body a m Q X := by
  rintro ⟨hsPtr, hostPtr, hostLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_tls13_set_sni_body
  by_cases hbad : hsPtr = 0#64 ∨ hostPtr = 0#64 ∨ hostLen = 0#64 ∨ 64 < hostLen.toNat
  · rw [bsslTls13SetSniSpec, ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl | rfl | hgt
    · sym => fsteps
    · sym => fsteps
    · sym => fsteps
    · have : 64#64 < hostLen := by rw [BitVec.lt_def]; simp; omega
      sym => fsteps
  · rw [bsslTls13SetSniSpec, ite_eq_right hbad] at hspec
    rcases hspec with ⟨hs, hostBs, R, hhostL, hm, hRead, hQ⟩
    simp only [not_or, Nat.not_lt] at hbad
    rcases hbad with ⟨hnnHs, hnnHost, hnzLen, hle64⟩
    have hnotGt : ¬ (64#64 < hostLen) := by rw [BitVec.lt_def]; simp; omega
    have hmF := hs_arr_prefix_focus hsPtr hs 2600 64 hostLen.toNat R m (by decide) (by omega) hm
    have hReadCall := bytesReadableDisj_frame_l ro
      (Eq ((hs.toBytes.drop (2600 + hostLen.toNat)).At
        (hsPtr + 2600#64 + BitVec.ofNat 64 hostLen.toNat)) ⋆
        Eq ((hs.toBytes.take 2600).At hsPtr)) R m hostPtr hostBs hRead
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call (vs := (hsPtr + 2600#64, hostPtr, hostLen, ()))
          (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (hMemcpy _ m _ _ (Or.inr (Or.inr ⟨hostBs, _, hhostL, by fperm hmF,
            bytesReadableDisj_to_memcpy ro _ m hostPtr hostBs (by
              rcases hReadCall with hram | hro
              · left; intro mr hmr; exact hram mr (by fperm hmr)
              · exact Or.inr hro),
            fun m1 hm1 => ?_⟩)))
        let hs1 := hs.set_sni (Spec.Ssl.HandshakeClient.c0ArrSetPrefix hs.sni hostBs)
        have hhs1_eq : (Eq (hs1.At hsPtr) ⋆ R) m1 := by
          have hm1' : (Eq (hostBs.At (hsPtr + BitVec.ofNat 64 2600)) ⋆
              (Eq ((hs.toBytes.drop (2600 + hostBs.length)).At
                (hsPtr + BitVec.ofNat 64 2600 + BitVec.ofNat 64 hostBs.length)) ⋆
                (Eq ((hs.toBytes.take 2600).At hsPtr) ⋆ R))) m1 := by
            rw [hhostL]; fperm hm1
          exact hs_arr_prefix_unfocus hsPtr hs hs1 2600 hs.sni hostBs R m1 (by decide)
            (by omega) (SSL_HANDSHAKE.slice_sni hs) (SSL_HANDSHAKE.set_sni_toBytes hs _) hm1'
        clear hm1 hmF
        have hlen8 : hostLen.setWidth 8 = BitVec.ofNat 8 hostBs.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hhostL]
        sym => fsteps; tactic =>
          have hmaskEq : BitVec.setWidth 16 (BitVec.setWidth 32 hs.ch_exts_sent_mask ||| 1#32) =
              hs.ch_exts_sent_mask ||| 1#16 := by
            rw [show (1#32 : BitVec 32) = (1#16).setWidth 32 from rfl, bv16_or_zext32_trunc16]
          unfold hsSetSni
          rw [← hlen8, ← hmaskEq]; framecalc

#assert_std3 bssl_tls13_set_sni_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

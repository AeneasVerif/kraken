/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_ssl_set_trusted_root`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_ssl_set_trusted_root(hs, root_pk32)` rejects null pointers, copies 32 bytes from RAM,
`.rodata`, or in-place `&hs->trusted_root_pubkey[0]`, sets `has_trusted_root := 1`, and returns `1`.
-/
public theorem bssl_ssl_set_trusted_root_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslSslSetTrustedRootSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_set_trusted_root_body a m Q X := by
  rintro ⟨hsPtr, pkPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [bsslSslSetTrustedRootSpec] at hpre
  unfold Func.wpRoInd bssl_ssl_set_trusted_root_body
  by_cases hnull : hsPtr = 0#64 ∨ pkPtr = 0#64
  · rw [ite_eq_left hnull] at hpre
    rcases hnull with rfl | rfl <;> (sym => fsteps)
  · rw [ite_eq_right hnull] at hpre
    simp only [not_or] at hnull
    rcases hnull with ⟨hhs, hpk⟩
    rcases hpre with ⟨hs, pkBs, R, hpkL, hm, hsrc, hQ⟩
    have hpkBytes : c0ArrToBytes (c0ScalarToBytes 1 8)
        (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pkBs) = pkBs :=
      c0ArrToBytes_fromBytes_u8 pkBs hpkL
    generalize hpkDef : c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pkBs = pkArr at hQ hpkBytes
    sym =>
      fsteps
      ftactic =>
        refine wpRoInd_call_m hMcpy ?_
        dsimp only [vals, Arg.val, bsslMemcpyU8Spec]
        have hdst : hsPtr + 2248 + BitVec.signExtend 64 (0 : BitVec 32) = hsPtr + 2248#64 := by
          rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero, BitVec.add_zero]; rfl
        rw [hdst]
        rcases hsrc with ⟨rfl, rfl⟩ | hfr
        · right; left
          have hf := sep_slice_focus hsPtr hs.toBytes 2752 2248 32 R m
            (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
          refine ⟨rfl, ?_, ?_⟩
          · have hreg := eq_At_to_region_sep (n := 32)
              (List.length_take_of_le (by simp [SSL_HANDSHAKE.toBytes_length])) hf
            simpa [show (BitVec.ofNat 64 2248 : BitVec 64) = 2248#64 from rfl] using
              sep_mono_r (fun _ _ => trivial) hreg
          · have heqArr : pkArr = hs.trusted_root_pubkey := by
              rw [← hpkDef]; exact c0ArrFromBytes_toBytes_u8 hs.trusted_root_pubkey
            have hsetId : hs.set_trusted_root_pubkey pkArr = hs := by
              rw [heqArr]; rfl
            rw [hsetId] at hQ; clear hf
            sym => fsteps; tactic => assumption
        · right; right
          have hf := sep_slice_focus hsPtr hs.toBytes 2752 2248 32 R m
            (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
          have hreg := eq_At_to_region_sep (n := 32)
            (List.length_take_of_le (by simp [SSL_HANDSHAKE.toBytes_length])) hf
          refine ⟨pkBs, _, by simpa using hpkL, by
              simpa [show (BitVec.ofNat 64 2248 : BitVec 64) = 2248#64 from rfl] using hreg,
              ?_, fun m1 hm1 => ?_⟩
          · rcases hfr with hR | hRo
            · left; intro mr hmr
              rcases sep_iff.mp hmr with ⟨m1, m23, hu1, hd1, _, hm23⟩
              rcases sep_iff.mp hm23 with ⟨m2, m3, hu2, hd2, _, hm3⟩
              obtain ⟨R', hpk⟩ := hR m3 hm3
              have hc : (Eq m1 ⋆ (Eq m2 ⋆ (Eq (pkBs.At pkPtr) ⋆ R'))) mr :=
                sep_iff.mpr ⟨m1, m23, hu1, hd1, rfl, sep_iff.mpr ⟨m2, m3, hu2, hd2, rfl, hpk⟩⟩
              exact ⟨Eq m1 ⋆ Eq m2 ⋆ R', by fperm hc⟩
            · exact Or.inr hRo
          · have hrep := sep_slice_repack hsPtr hs.toBytes pkBs
              (hs.set_trusted_root_pubkey pkArr).toBytes 2752 2248 32 R m1
              (SSL_HANDSHAKE.toBytes_length hs) hpkL (by decide) (by decide)
              (by have h := SSL_HANDSHAKE.set_trusted_root_pubkey_toBytes hs pkArr
                  rwa [hpkBytes] at h)
              (by simpa [show (BitVec.ofNat 64 2248 : BitVec 64) = 2248#64 from rfl] using hm1)
            clear hf hreg hm1
            sym => fsteps; tactic => assumption

#assert_std3 bssl_ssl_set_trusted_root_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509

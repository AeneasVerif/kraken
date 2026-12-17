/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
import LeanQbe.T.FlatLemmas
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
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_session_init` (`Proofs.Ssl.Tls13PskMtls.bssl_session_init`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem zeroSession_toBytes_eq :
    zeroSession.toBytes =
      List.replicate 16 (0 : UInt8) ++ List.replicate 48 (0 : UInt8) ++
      List.replicate 16 (0 : UInt8) ++ List.replicate 256 (0 : UInt8) := by
  t_kernel_rfl

/-- WP soundness proof for `bssl_session_init` against `bsslSessionInitSpec`. -/
public theorem bssl_session_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslSessionInitSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_session_init_body a m Q X := by
  rintro ⟨sessPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslSessionInitSpec] at hPre
  unfold Func.wpRoInd bssl_session_init_body
  by_cases hnull : sessPtr = 0#64
  · rw [ite_eq_left hnull] at hPre; subst hnull; sym => fsteps
  · rw [ite_eq_right hnull] at hPre
    rcases hPre with ⟨R, hvalid, hm, hQ⟩
    have hsp16 : region sessPtr 336 =
        (region sessPtr 16 ⋆ region (sessPtr + 16#64) 320) :=
      region_split_eq (by decide) (by decide)
    have hsp64 : region (sessPtr + 16#64) 320 =
        (region (sessPtr + 16#64) 48 ⋆ region (sessPtr + 64#64) 272) := by
      have h : region (sessPtr + 16#64) 320 =
          (region (sessPtr + 16#64) 48 ⋆ region (sessPtr + 16#64 + 48#64) 272) :=
        region_split_eq (by decide) (by decide)
      simpa [BitVec.add_assoc] using h
    have hsp80 : region (sessPtr + 64#64) 272 =
        (region (sessPtr + 64#64) 16 ⋆ region (sessPtr + 80#64) 256) := by
      have h : region (sessPtr + 64#64) 272 =
          (region (sessPtr + 64#64) 16 ⋆ region (sessPtr + 64#64 + 16#64) 256) :=
        region_split_eq (by decide) (by decide)
      simpa [BitVec.add_assoc] using h
    have hhdr : region sessPtr 16 =
        (region sessPtr 2 ⋆ region (sessPtr + 2#64) 2 ⋆
         region (sessPtr + 4#64) 1 ⋆ region (sessPtr + 5#64) 1 ⋆
         region (sessPtr + 6#64) 1 ⋆ region (sessPtr + 7#64) 1 ⋆
         region (sessPtr + 8#64) 4 ⋆ region (sessPtr + 12#64) 4) := by
      have s1 : region sessPtr 16 = (region sessPtr 2 ⋆ region (sessPtr + 2#64) 14) :=
        region_split_eq (by decide) (by decide)
      have s2 : region (sessPtr + 2#64) 14 =
          (region (sessPtr + 2#64) 2 ⋆ region (sessPtr + 2#64 + 2#64) 12) :=
        region_split_eq (by decide) (by decide)
      have s3 : region (sessPtr + 4#64) 12 =
          (region (sessPtr + 4#64) 1 ⋆ region (sessPtr + 4#64 + 1#64) 11) :=
        region_split_eq (by decide) (by decide)
      have s4 : region (sessPtr + 5#64) 11 =
          (region (sessPtr + 5#64) 1 ⋆ region (sessPtr + 5#64 + 1#64) 10) :=
        region_split_eq (by decide) (by decide)
      have s5 : region (sessPtr + 6#64) 10 =
          (region (sessPtr + 6#64) 1 ⋆ region (sessPtr + 6#64 + 1#64) 9) :=
        region_split_eq (by decide) (by decide)
      have s6 : region (sessPtr + 7#64) 9 =
          (region (sessPtr + 7#64) 1 ⋆ region (sessPtr + 7#64 + 1#64) 8) :=
        region_split_eq (by decide) (by decide)
      have s7 : region (sessPtr + 8#64) 8 =
          (region (sessPtr + 8#64) 4 ⋆ region (sessPtr + 8#64 + 4#64) 4) :=
        region_split_eq (by decide) (by decide)
      rw [s1, s2]; simp only [BitVec.add_assoc, show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl]
      rw [s3]; simp only [BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl]
      rw [s4]; simp only [BitVec.add_assoc, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl]
      rw [s5]; simp only [BitVec.add_assoc, show (6#64 : BitVec 64) + 1#64 = 7#64 from rfl]
      rw [s6]; simp only [BitVec.add_assoc, show (7#64 : BitVec 64) + 1#64 = 8#64 from rfl]
      rw [s7]; simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl]
      funext m'; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    rw [hsp16, hsp64, hsp80, hhdr] at hm
    obtain ⟨v0, hm1⟩ := region_to_cell_bits (w := 16) rfl rfl
      (by fperm hm : (region sessPtr 2 ⋆ _) m)
    obtain ⟨v1, hm2⟩ := region_to_cell_bits (w := 16) rfl rfl
      (by fperm hm1 : (region (sessPtr + 2#64) 2 ⋆ _) m)
    obtain ⟨v2, hm3⟩ := region_to_cell_bits (w := 8) rfl rfl
      (by fperm hm2 : (region (sessPtr + 4#64) 1 ⋆ _) m)
    obtain ⟨v3, hm4⟩ := region_to_cell_bits (w := 8) rfl rfl
      (by fperm hm3 : (region (sessPtr + 5#64) 1 ⋆ _) m)
    obtain ⟨v4, hm5⟩ := region_to_cell_bits (w := 8) rfl rfl
      (by fperm hm4 : (region (sessPtr + 6#64) 1 ⋆ _) m)
    obtain ⟨v5, hm6⟩ := region_to_cell_bits (w := 8) rfl rfl
      (by fperm hm5 : (region (sessPtr + 7#64) 1 ⋆ _) m)
    obtain ⟨v6, hm7⟩ := region_to_cell_bits (w := 32) rfl rfl
      (by fperm hm6 : (region (sessPtr + 8#64) 4 ⋆ _) m)
    obtain ⟨v7, hm8⟩ := region_to_cell_bits (w := 32) rfl rfl
      (by fperm hm7 : (region (sessPtr + 12#64) 4 ⋆ _) m)
    clear hm hm1 hm2 hm3 hm4 hm5 hm6 hm7
    have hsext : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := rfl
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
        rw [hsext, BitVec.add_zero]
        refine ⟨_, by framecalc, fun m1 hm9 => ?_⟩
        sym =>
          fsteps; ftactic =>
            refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
            dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
            rw [hsext, BitVec.add_zero]
            refine ⟨_, by framecalc, fun m2 hm10 => ?_⟩
            sym =>
              fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                rw [hsext, BitVec.add_zero]
                refine ⟨_, by framecalc, fun m3 hm11 => ?_⟩
                sym => fsteps; tactic =>
                  have hz : Eq (zeroSession.At sessPtr) =
                      (cell (t := i16) sessPtr 0#16 ⋆
                       cell (t := i16) (sessPtr + 2#64) 0#16 ⋆
                       cell (t := i8) (sessPtr + 4#64) 0#8 ⋆
                       cell (t := i8) (sessPtr + 5#64) 0#8 ⋆
                       cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
                       cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
                       cell (t := i32) (sessPtr + 8#64) 0#32 ⋆
                       cell (t := i32) (sessPtr + 12#64) 0#32 ⋆
                       Eq ((List.replicate 48 (0 : UInt8)).At (sessPtr + 16#64)) ⋆
                       Eq ((List.replicate 16 (0 : UInt8)).At (sessPtr + 64#64)) ⋆
                       Eq ((List.replicate 256 (0 : UInt8)).At (sessPtr + 80#64))) := by
                    dsimp only [BSSL_SSL_SESSION.At]
                    rw [zeroSession_toBytes_eq]
                    simp only [List.append_assoc]
                    rw [Mem.At_append_sep _ _ sessPtr
                      (by simp only [List.length_append, List.length_replicate]; decide)]
                    simp only [List.length_replicate]
                    rw [Mem.At_append_sep _ _ (sessPtr + 16#64)
                      (by simp only [List.length_append, List.length_replicate]; decide)]
                    simp only [List.length_replicate, BitVec.add_assoc,
                      show (16#64 : BitVec 64) + 48#64 = 64#64 from rfl]
                    rw [Mem.At_append_sep _ _ (sessPtr + 64#64)
                      (by simp only [List.length_replicate]; decide)]
                    simp only [List.length_replicate, BitVec.add_assoc,
                      show (64#64 : BitVec 64) + 16#64 = 80#64 from rfl]
                    have hceq : ∀ (w n : Nat) (q : BitVec 64), (Ty.bits w).bytes = n →
                        cell (t := .bits w) q (BitVec.ofNat w 0) =
                          Eq ((Int.toBytes n 0).At q) := by
                      intro w n q hn
                      funext mx
                      dsimp only [cell, bytes, Ty.bytes, Ty.size] at *
                      have hnb : (w + 7) / 8 = n := hn
                      have hti : (BitVec.setWidth (8 * n)
                          (toBits (t := .bits w) (BitVec.ofNat w 0))).toInt = 0 := by
                        simp [toBits]
                      rw [hnb, hti]
                    have hc16 : Eq ((List.replicate 16 (0 : UInt8)).At sessPtr) =
                        (cell (t := i16) sessPtr 0#16 ⋆
                         cell (t := i16) (sessPtr + 2#64) 0#16 ⋆
                         cell (t := i8) (sessPtr + 4#64) 0#8 ⋆
                         cell (t := i8) (sessPtr + 5#64) 0#8 ⋆
                         cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
                         cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
                         cell (t := i32) (sessPtr + 8#64) 0#32 ⋆
                         cell (t := i32) (sessPtr + 12#64) 0#32) := by
                      have hsplit : List.replicate 16 (0 : UInt8) =
                          Int.toBytes 2 0 ++ Int.toBytes 2 0 ++
                          Int.toBytes 1 0 ++ Int.toBytes 1 0 ++
                          Int.toBytes 1 0 ++ Int.toBytes 1 0 ++
                          Int.toBytes 4 0 ++ Int.toBytes 4 0 := by decide
                      rw [hsplit]; simp only [List.append_assoc]
                      rw [Mem.At_append_sep _ _ sessPtr (by decide),
                        show (Int.toBytes 2 0).length = 2 from rfl,
                        Mem.At_append_sep _ _ (sessPtr + 2#64) (by decide),
                        show (Int.toBytes 2 0).length = 2 from rfl,
                        BitVec.add_assoc, show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl,
                        Mem.At_append_sep _ _ (sessPtr + 4#64) (by decide),
                        show (Int.toBytes 1 0).length = 1 from rfl,
                        BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
                        Mem.At_append_sep _ _ (sessPtr + 5#64) (by decide),
                        show (Int.toBytes 1 0).length = 1 from rfl,
                        BitVec.add_assoc, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
                        Mem.At_append_sep _ _ (sessPtr + 6#64) (by decide),
                        show (Int.toBytes 1 0).length = 1 from rfl,
                        BitVec.add_assoc, show (6#64 : BitVec 64) + 1#64 = 7#64 from rfl,
                        Mem.At_append_sep _ _ (sessPtr + 7#64) (by decide),
                        show (Int.toBytes 1 0).length = 1 from rfl,
                        BitVec.add_assoc, show (7#64 : BitVec 64) + 1#64 = 8#64 from rfl,
                        Mem.At_append_sep _ _ (sessPtr + 8#64) (by decide),
                        show (Int.toBytes 4 0).length = 4 from rfl,
                        BitVec.add_assoc, show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl]
                      rw [hceq 16 2 sessPtr rfl, hceq 16 2 (sessPtr + 2#64) rfl,
                        hceq 8 1 (sessPtr + 4#64) rfl, hceq 8 1 (sessPtr + 5#64) rfl,
                        hceq 8 1 (sessPtr + 6#64) rfl, hceq 8 1 (sessPtr + 7#64) rfl,
                        hceq 32 4 (sessPtr + 8#64) rfl, hceq 32 4 (sessPtr + 12#64) rfl]
                      funext m'; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
                    rw [hc16]
                    funext m'
                    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
                  rw [hz]; framecalc

#assert_std3 bssl_session_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dimacs_hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dec
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_write_dimacs_hdr` (`Proofs.Tseitin.bv_write_dimacs_hdr`)

Proves `bv_write_dimacs_hdr_wp` (`Γ`-parametric `Func.wp` soundness for `bv_write_dimacs_hdr`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

@[local framecalc ←] private theorem bytes_append_fc (a : BitVec 64) (xs ys : List UInt8)
    (hfit : FC.Later (xs.length + ys.length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) m) :
    bytes a (xs ++ ys) m :=
  FC.bytes_append_imp a xs ys hfit m h

@[local framecalc ←] private theorem bytes_cons2_fc (a : BitVec 64) (x y : UInt8)
    (xs : List UInt8) (hfit : FC.Later (1 + (y :: xs).length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a [x] ⋆ bytes (a + BitVec.ofNat 64 1) (y :: xs)) m) :
    bytes a (x :: y :: xs) m :=
  FC.bytes_append_imp a [x] (y :: xs) hfit m h

/-- WP soundness proof for `bv_write_dimacs_hdr` against `bvWriteDimacsHdrSpec`. -/
public theorem bv_write_dimacs_hdr_wp (Γ : Env)
    (hWriteDec : Γ.Has "bv_write_dec" bvWriteDecSpec) :
    ∀ xs m Q X, bvWriteDimacsHdrSpec xs m Q X →
      Func.wp Γ bv_write_dimacs_hdr_body xs m Q X := by
  rintro ⟨p, mv, nc, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  let bs_mv := natToBytes mv.toNat
  let bs_nc := natToBytes nc.toNat
  have hlen_tot :
      (dimacsHeaderPrefix ++ bs_mv ++ [asciiSpace] ++ bs_nc ++ [asciiNewline]).length =
      6 + bs_mv.length + 1 + bs_nc.length + 1 := by
    simp [dimacsHeaderPrefix]; omega
  have h6 : dimacsHeaderPrefix.length = 6 := rfl
  have hmv_le := natToBytes_length_le_10 mv.isLt
  have hnc_le := natToBytes_length_le_10 nc.isLt
  rw [hlen_tot] at hfit hm
  have hsp1 : region p (6 + bs_mv.length + 1 + bs_nc.length + 1) =
      (region p 1 ⋆ region (p + 1#64) 1 ⋆ region (p + 2#64) 1 ⋆
        region (p + 3#64) 1 ⋆ region (p + 4#64) 1 ⋆ region (p + 5#64) 1 ⋆
        region (p + 6#64) bs_mv.length ⋆
        region (p + 6#64 + BitVec.ofNat 64 bs_mv.length) 1 ⋆
        region (p + 6#64 + BitVec.ofNat 64 bs_mv.length + 1#64) bs_nc.length ⋆
        region (p + 6#64 + BitVec.ofNat 64 bs_mv.length + 1#64 +
          BitVec.ofNat 64 bs_nc.length) 1) := by
    rw [show 6 + bs_mv.length + 1 + bs_nc.length + 1 =
      1 + (1 + (1 + (1 + (1 + (1 + (bs_mv.length + (1 + (bs_nc.length + 1)))))))) by omega]
    repeat rw [region_split (by omega)]
    simp only [ptr_add_ofNat, sep_assoc]
  rw [hsp1] at hm
  have hb112 : Int.toBytes 1 (112#8 : BitVec 8).toInt = [asciiP] := rfl
  have hb32 : Int.toBytes 1 (32#8 : BitVec 8).toInt = [asciiSpace] := rfl
  have hb99 : Int.toBytes 1 (99#8 : BitVec 8).toInt = [asciiC] := rfl
  have hb110 : Int.toBytes 1 (110#8 : BitVec 8).toInt = [asciiN] := rfl
  have hb102 : Int.toBytes 1 (102#8 : BitVec 8).toInt = [asciiF] := rfl
  have hb10 : Int.toBytes 1 (10#8 : BitVec 8).toInt = [asciiNewline] := rfl
  sym =>
    fsteps
    ftactic =>
      c0_call hWriteDec
      refine ⟨_, (by change (p + 6#64).toNat + bs_mv.length < 2 ^ 64; bv_omega),
        (by framecalc), fun m2 hm2 => ?_⟩
      dsimp only
    fsteps
    ftactic =>
      c0_call hWriteDec
      refine ⟨_, (by change (p + 6#64 + BitVec.ofNat 64 bs_mv.length + 1#64).toNat +
          bs_nc.length < 2 ^ 64; bv_omega),
        (by framecalc), fun m3 hm3 => ?_⟩
      dsimp only
    fsteps
    ftactic =>
      have hp_fin : p + 6 + BitVec.ofNat 64 bs_mv.length + 1 +
          BitVec.ofNat 64 bs_nc.length + 1 =
          p + BitVec.ofNat 64
            (dimacsHeaderPrefix ++ bs_mv ++ [asciiSpace] ++ bs_nc ++ [asciiNewline]).length := by
        rw [hlen_tot, show (6 : BitVec 64) = BitVec.ofNat 64 6 from rfl,
          show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ptr_add_ofNat]
        bv_omega
      rw [hp_fin]
      apply hQ
    framecalc

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

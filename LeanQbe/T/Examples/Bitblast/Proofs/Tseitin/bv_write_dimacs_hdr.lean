/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# WP Soundness Proof for `bv_write_dimacs_hdr` (`Proofs.Tseitin.bv_write_dimacs_hdr`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

open scoped LeanQbe.T.C0Grind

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
    simp [dimacsHeaderPrefix]; c0_grind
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
      1 + (1 + (1 + (1 + (1 + (1 + (bs_mv.length + (1 + (bs_nc.length + 1)))))))) by c0_grind]
    repeat rw [region_split (by c0_grind)]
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
      apply wp_call_of_spec; apply hWriteDec
      try dsimp only [bvWriteDecSpec, vals, Arg.val, Prod.fst, Prod.snd]
      refine ⟨_, by change (p + 6#64).toNat + bs_mv.length < 2 ^ 64; c0_grind,
        by change (region (p + 6#64) bs_mv.length ⋆ _) _; fperm!, fun m2 hm2 => ?_⟩
      try dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm2 ⊢
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hWriteDec
      try dsimp only [bvWriteDecSpec, vals, Arg.val, Prod.fst, Prod.snd]
      refine ⟨_, by change (p + 6#64 + BitVec.ofNat 64 bs_mv.length + 1#64).toNat +
          bs_nc.length < 2 ^ 64; c0_grind,
        by change (region (p + 6#64 + BitVec.ofNat 64 bs_mv.length + 1#64) bs_nc.length ⋆ _) _
           fperm!,
        fun m3 hm3 => ?_⟩
      try dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm3 ⊢
    fsteps
    ftactic =>
      try rw [hb112] at *; try rw [hb32] at *; try rw [hb99] at *
      try rw [hb110] at *; try rw [hb102] at *; try rw [hb10] at *
      have hp_fin : p + 6 + BitVec.ofNat 64 bs_mv.length + 1 +
          BitVec.ofNat 64 bs_nc.length + 1 =
          p + BitVec.ofNat 64
            (dimacsHeaderPrefix ++ bs_mv ++ [asciiSpace] ++ bs_nc ++ [asciiNewline]).length := by
        rw [hlen_tot, show (6 : BitVec 64) = BitVec.ofNat 64 6 from rfl,
          show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ptr_add_ofNat]
        c0_grind
      rw [hp_fin]; apply hQ
      have hlist : dimacsHeaderPrefix ++ bs_mv ++ [asciiSpace] ++ bs_nc ++ [asciiNewline] =
          [asciiP] ++ ([asciiSpace] ++ ([asciiC] ++ ([asciiN] ++ ([asciiF] ++
            ([asciiSpace] ++ (bs_mv ++ ([asciiSpace] ++ (bs_nc ++ [asciiNewline])))))))) := by
        simp only [dimacsHeaderPrefix, List.append_assoc]; rfl
      change (bytes p (dimacsHeaderPrefix ++ bs_mv ++ [asciiSpace] ++ bs_nc ++ [asciiNewline]) ⋆ R)
        _
      rw [hlist]
      repeat rw [bytes_append_split _ _ _ _ rfl (by simp; c0_grind)]
      simp only [List.length_singleton, show (6 : BitVec 64) = BitVec.ofNat 64 6 from rfl,
        show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ptr_add_ofNat, Nat.reduceAdd] at *
      fperm!

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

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
# WP Soundness Proof for `bv_write_lit` (`Proofs.Tseitin.bv_write_lit`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin LeanQbe.T.Examples.Bitblast.Src.Tseitin

open scoped LeanQbe.T.C0Grind

/-- WP soundness proof for `bv_write_lit` against `bvWriteLitSpec`. -/
public theorem bv_write_lit_wp (Γ : Env)
    (hWriteDec : Γ.Has "bv_write_dec" bvWriteDecSpec) :
    ∀ xs m Q X, bvWriteLitSpec xs m Q X → Func.wp Γ bv_write_lit_body xs m Q X := by
  rintro ⟨p, lit, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  let v := (lit >>> 1) + 1
  let dbs := natToBytes v.toNat
  have hdbs_le : dbs.length ≤ 10 := natToBytes_length_le_10 v.isLt
  have hlen_dbs : (natToBytes (lit >>> 1 + 1).toNat).length = dbs.length := rfl
  have hv_eq : v.toNat = (lit >>> 1).toNat + 1 := bv32_lsr1_add1_toNat lit
  have hbs_eq : encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit)) =
      (if (lit &&& 1#32) == 0#32 then [] else [asciiMinus]) ++ dbs ++ [asciiSpace] := by
    rw [encodeDimacsLit_eq_bv, ← hv_eq]
  have h32 : Int.toBytes 1 (32#8 : BitVec 8).toInt = [asciiSpace] := rfl
  have h45 : Int.toBytes 1 (45#8 : BitVec 8).toInt = [asciiMinus] := rfl
  rw [hbs_eq] at hfit hm hQ
  by_cases h0 : (lit &&& 1#32) = 0#32
  · have h0b : ((lit &&& 1#32) == 0#32) = true := beq_iff_eq.mpr h0
    simp only [h0b, ↓reduceIte, List.nil_append] at hfit hm hQ
    have htot : (dbs ++ [asciiSpace]).length = dbs.length + 1 := by simp
    rw [htot] at hfit
    rw [htot, region_split (by c0_grind)] at hm
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hWriteDec
        try dsimp only [bvWriteDecSpec, vals, Arg.val, Prod.fst, Prod.snd]
        refine ⟨_, by change p.toNat + dbs.length < 2 ^ 64; c0_grind,
          by change (region p dbs.length ⋆ _) m; fperm hm, fun m1 hm1 => ?_⟩
        try dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm1 ⊢
      fsteps
      ftactic =>
        rw [hlen_dbs, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ptr_add_ofNat, ← htot]
        apply hQ
        rw [bytes_append_split p dbs [asciiSpace] dbs.length rfl (by c0_grind), ← h32]
        fperm!
  · have h0b : ((lit &&& 1#32) == 0#32) = false := beq_eq_false_iff_ne.mpr h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hfit hm hQ
    have htot : ([asciiMinus] ++ dbs ++ [asciiSpace]).length = 1 + (dbs.length + 1) := by
      simp; c0_grind
    rw [htot] at hfit
    rw [htot, region_split (by c0_grind), region_split (by c0_grind)] at hm
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hWriteDec
        try dsimp only [bvWriteDecSpec, vals, Arg.val, Prod.fst, Prod.snd]
        refine ⟨_, by change (p + (1 : BitVec 64)).toNat + dbs.length < 2 ^ 64; c0_grind,
          by change (region (p + (1 : BitVec 64)) dbs.length ⋆ _) _; fperm!,
          fun m2 hm2 => ?_⟩
        try dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm2 ⊢
      fsteps
      ftactic =>
        rw [hlen_dbs, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
        repeat rw [ptr_add_ofNat]
        rw [← htot]
        apply hQ
        rw [List.append_assoc, bytes_append_split p [asciiMinus] _ 1 rfl (by c0_grind),
          bytes_append_split _ dbs [asciiSpace] dbs.length rfl (by c0_grind), ← h45, ← h32]
        fperm!

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

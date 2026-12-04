/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_lit
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dec
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_write_lit` (`Proofs.Tseitin.bv_write_lit`)

Proves `bv_write_lit_wp` (`Γ`-parametric `Func.wp` soundness for `bv_write_lit`).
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
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

@[local framecalc ←] private theorem bytes_append_fc (a : BitVec 64) (xs ys : List UInt8)
    (hfit : FC.Later (xs.length + ys.length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) m) :
    bytes a (xs ++ ys) m :=
  FC.bytes_append_imp a xs ys hfit m h

/-- WP soundness proof for `bv_write_lit` against `bvWriteLitSpec`. -/
public theorem bv_write_lit_wp (Γ : Env)
    (hWriteDec : Γ.Has "bv_write_dec" bvWriteDecSpec) :
    ∀ xs m Q X, bvWriteLitSpec xs m Q X → Func.wp Γ bv_write_lit_body xs m Q X := by
  rintro ⟨p, lit, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  let v := (lit >>> 1) + 1
  let dbs := natToBytes v.toNat
  have hdbs_le : dbs.length ≤ 10 := natToBytes_length_le_10 v.isLt
  have hv_eq : v.toNat = (lit >>> 1).toNat + 1 := bv32_lsr1_add1_toNat lit
  have hbs_eq : encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit)) =
      (if (lit &&& 1#32) == 0#32 then [] else [asciiMinus]) ++ dbs ++ [asciiSpace] := by
    rw [encodeDimacsLit_eq_bv, ← hv_eq]
  rw [hbs_eq] at hfit hm hQ
  c0_hsteps_nogrp
  refine wp_join_state1 (fun isNeg : Bool =>
      if isNeg then p + BitVec.ofNat 64 1 else p)
    (fun isNeg ml => isNeg = !((lit &&& 1#32) == 0#32) ∧
      (region (if isNeg then p + BitVec.ofNat 64 1 else p) (dbs.length + 1) ⋆
        (bytes p (if isNeg then [asciiMinus] else []) ⋆ R)) ml)
    ?_ ?_
  · intro _ isNeg ml ⟨his, hml⟩; subst his
    c0_hstraight
    have h32 : Int.toBytes 1 (32#8 : BitVec 8).toInt = [UInt8.ofNat ' '.toNat] := rfl
    have hlen_dbs : (natToBytes (lit >>> 1 + 1).toNat).length = dbs.length := rfl
    cases h0 : (lit &&& 1#32) == 0#32 <;>
      (simp only [h0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
         List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
         List.nil_append] at hfit hml hQ ⊢
       rw [region_split (n1 := dbs.length) (n2 := 1) (by omega)] at hml
       c0_call hWriteDec
       refine ⟨_, (by change _ + (natToBytes _).length < 2 ^ 64; rw [hlen_dbs]; bv_omega),
         (by change (region _ (natToBytes _).length ⋆ _) ml; framecalc), fun ml' hml' => ?_⟩
       dsimp only
       sym =>
         fsteps
         ftactic =>
           rw [hlen_dbs, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
           repeat rw [ptr_add_ofNat]
           try rw [show 1 + (dbs.length + 1) = 1 + dbs.length + 1 by omega]
           apply hQ
         framecalc)
  · intro J hJ
    c0_hsteps_nogrp
    · have hne : ((lit &&& 1#32) == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact hc heq
      have hlen_tot : ((if (lit &&& 1#32) == 0#32 then [] else [asciiMinus]) ++
          dbs ++ [asciiSpace]).length = 1 + (dbs.length + 1) := by simp [hne]; omega
      rw [hlen_tot, region_split (by omega)] at hm
      have h45 : Int.toBytes 1 (45#8 : BitVec 8).toInt = [UInt8.ofNat '-'.toNat] := rfl
      sym =>
        fsteps
        ftactic =>
          refine hJ true _ ⟨by simp [hne], ?_⟩
          simp only [↓reduceIte]
        framecalc
    · have heq : ((lit &&& 1#32) == 0#32) = true := by
        rw [beq_iff_eq]; change lit &&& 1 = 0; c0_bv_omega [hc]
      have hlen_tot : ((if (lit &&& 1#32) == 0#32 then [] else [asciiMinus]) ++
          dbs ++ [asciiSpace]).length = dbs.length + 1 := by simp [heq]
      rw [hlen_tot] at hm
      refine hJ false m ⟨by simp [heq], ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      framecalc

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

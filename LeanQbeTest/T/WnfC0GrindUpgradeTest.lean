/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.SepTree
meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
meta import LeanQbeTest.T.Common.AxiomAudit
meta import Lean.Elab.Command

/-!
# `WnfC0GrindUpgradeTest`: Unit Tests for PR-PA-7 (`Wnf` + `C0Grind` + `c0_bv_pack`)

Verifies:
1. `UInt16` / `UInt32` / `UInt64` width-normal-form rules in `wnf`, `wnf (strict := true)`,
   `wnf_omega`, and `sym => wnf_omega` (including genuine wrap preservation).
2. Disjoint `||| -> +` normalization (`((x <<< k) ||| y).toNat`, commuted OR, `BitVec`-shifted OR,
   `setWidth` + OR, 4-byte little-endian `rdU32` packing, `UInt64` shifted OR, and preservation of
   non-disjoint `(x ||| y).toNat` under default `wnf`).
3. Low-bit clear `&&& ~~~mask`, `&&& -(2^k)`, hex high-masks, symbolic `2^k`, and tagged-pointer
   `((ptr &&& ~~~7#64) ||| tag).toNat` normalization.
4. Literal polarity flip `^^^ 1`, closed `signExtend`, and `Val i32` / `Val i64` / `UInt` equations
   in `wnf_omega`.
5. `c0_bv_pack` under 25-atom `Mem 64` + `SepTree` + `wp` noise (`meta_pack_lo`, `meta_pack_hi`,
   `wdesc_pack_neg`, `wdesc_pack_limbs`, `toNat_mod8_of_and7`, `UInt64` pack/unpack, and compound
   bitfield `=` / `≠` / bound conjunctions).
6. `ProofPrelude` re-export of `C0Grind` + `Common.BitVec` `[scoped grind]` pack, `#grind_lint`,
   and strict `<= std3` axiom verification.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.WnfC0GrindUpgradeTest

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0Grind
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. `UInt16` / `UInt32` / `UInt64` Width-Normal-Form Rules -/

theorem uint32_64_wnf_arith_and_casts (a : UInt32) (b : UInt16) (ha : a < 1000) :
    (a.toUInt64 * 4 + b.toUInt64 + 12).toNat = 4 * a.toNat + b.toNat + 12 := by
  wnf (strict := true) at ha ⊢
  rfl

theorem uint64_sub_no_underflow (a b : UInt64) (hle : b ≤ a) (hne : b ≠ 0) :
    (a - b).toNat = a.toNat - b.toNat ∧ 1 ≤ a.toNat := by
  wnf (strict := true) at hle ⊢
  constructor
  · rfl
  · wnf_omega at hne ⊢

theorem uint32_genuine_wrap_preserved (a b : UInt32) (hcarry : a + b < a) :
    2 ^ 32 ≤ a.toNat + b.toNat := by
  wnf at hcarry
  have hcheck : (a.toNat + b.toNat) % 2 ^ 32 < a.toNat := hcarry
  wnf_omega

theorem uint32_64_eq_ne_wnf_omega (a : UInt32) (ha : a.toNat + 5 < 2 ^ 32)
    (hne : a + 1 ≠ 10) :
    a + 2 + 3 = a + 5 ∧ a.toNat ≠ 9 := by
  constructor
  · wnf_omega
  · wnf_omega at hne

theorem uint64_sym_mode_wnf_omega (u : UInt32) (cap : UInt64)
    (h : u.toUInt64 * 8 + 16 ≤ cap) :
    8 * u.toNat + 16 ≤ cap.toNat := by
  sym =>
    wnf_omega at h ⊢

/-! ## 2. Disjoint `||| -> +` Normalization -/

theorem disjoint_or_bv64_shl_nat_and_bv (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    ((x <<< (1 : Nat)) ||| 1#64).toNat = 2 * x.toNat + 1 ∧
    ((x <<< 1#64) ||| 1#64).toNat = 2 * x.toNat + 1 ∧
    (1#64 ||| (x <<< 1#64)).toNat = 1 + 2 * x.toNat := by
  wnf (strict := true)
  exact ⟨rfl, rfl, rfl⟩

theorem disjoint_or_setWidth32_lit_odd (v : BitVec 64) (hv : v.toNat < 2 ^ 30) :
    (((v <<< 1#64).setWidth 32) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  wnf (strict := true)
  rfl

theorem disjoint_or_le_u32_bytes (b0 b1 b2 b3 : BitVec 8) :
    (b0.setWidth 32 ||| (b1.setWidth 32 <<< 8#32) |||
      (b2.setWidth 32 <<< 16#32) ||| (b3.setWidth 32 <<< 24#32)).toNat =
      b0.toNat + 256 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat := by
  wnf (strict := true)
  rfl

theorem disjoint_or_uint64_tag (p : UInt64) (tag : UInt8)
    (hp : p.toNat < 2 ^ 61) (ht : tag.toNat < 8) :
    ((p <<< 3) ||| tag.toUInt64).toNat = 8 * p.toNat + tag.toNat := by
  wnf (strict := true)
  rfl

theorem non_disjoint_or_preserved_by_default_wnf (x y : BitVec 64)
    (h : (x ||| y).toNat = 0) :
    (x ||| y).toNat = 0 ∧ (((x <<< 1) ||| y).toNat = ((x <<< 1) ||| y).toNat) := by
  wnf (strict := true) at h
  exact ⟨h, rfl⟩

theorem single_bit_flag_eq_preserved_by_wnf (x : BitVec 32)
    (h : x &&& 0x00800000#32 = 0#32) : x &&& 0x00800000#32 = 0#32 := by
  wnf (strict := true) at h
  exact h

/-! ## 3. Low-Bit Clear `&&& ~~~mask`, `-2^k`, and Tagged Pointers -/

theorem high_mask_complement_neg_and_hex (x : BitVec 64) (u : UInt32) :
    (x &&& ~~~7#64).toNat = x.toNat - x.toNat % 8 ∧
    (x &&& (-8#64)).toNat = x.toNat - x.toNat % 8 ∧
    (x &&& 0xFFFFFFFFFFFFFFF8#64).toNat = x.toNat - x.toNat % 8 ∧
    (u &&& ~~~3).toNat = u.toNat - u.toNat % 4 := by
  wnf
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem symbolic_high_mask_bounds (x : BitVec 64) (k : Nat) (_hk : k < 64) :
    (x &&& -(BitVec.ofNat 64 (2 ^ k))).toNat ≤ x.toNat ∧
    x.toNat - (2 ^ k - 1) ≤ (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).toNat := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmod : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  wnf
  omega

theorem tagged_ptr_clear_then_or (ptr : BitVec 64) (tag : BitVec 64) (ht : tag.toNat < 8) :
    ((ptr &&& ~~~7#64) ||| tag).toNat = (ptr.toNat - ptr.toNat % 8) + tag.toNat := by
  wnf
  rfl

/-! ## 4. Polarity Flip `^^^ 1`, Ground `signExtend`, and `Val` Equations -/

theorem xor_one_polarity_suite (l cv : Nat) (lit : BitVec 32)
    (hl : l < 2 * cv) (hlit : lit.toNat < 2 * cv) :
    (lit ^^^ 1#32).toNat / 2 = lit.toNat / 2 ∧
    l ^^^ 1 < 2 * cv ∧
    (lit ^^^ 1#32).toNat < 2 * cv ∧
    (2 * cv) ^^^ 1 = 2 * cv + 1 ∧
    (2 * cv + 1) ^^^ 1 = 2 * cv ∧
    (l ^^^ 1) ^^^ 1 = l := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wnf_omega

theorem ground_sext_and_val_eq (x : Val i64) (v : Val i32) :
    (x >>> (BitVec.signExtend 64 1#32)).toNat = x.toNat / 2 ∧
    v = BitVec.ofNat 32 v.toNat := by
  constructor
  · wnf; rfl
  · wnf_omega

/-! ## 5. `c0_bv_pack` Under 25-Atom Spatial + C0 AST Noise -/

abbrev SpatialNoise25 (p : Fin 25 → BitVec 64) (xs : Fin 25 → List (BitVec 64))
    (ys : List (Val i32)) (v : BitVec 64) (bs : List UInt8) : Mem 64 → Prop :=
  array64 (p 0) (xs 0) ⋆ array64 (p 1) (xs 1) ⋆ array64 (p 2) (xs 2) ⋆
  array64 (p 3) (xs 3) ⋆ array64 (p 4) (xs 4) ⋆ array64 (p 5) (xs 5) ⋆
  array64 (p 6) (xs 6) ⋆ array64 (p 7) (xs 7) ⋆ array64 (p 8) (xs 8) ⋆
  array64 (p 9) (xs 9) ⋆ array64 (p 10) (xs 10) ⋆ array64 (p 11) (xs 11) ⋆
  array64 (p 12) (xs 12) ⋆ array64 (p 13) (xs 13) ⋆ array64 (p 14) (xs 14) ⋆
  array64 (p 15) (xs 15) ⋆ array64 (p 16) (xs 16) ⋆ array64 (p 17) (xs 17) ⋆
  array64 (p 18) (xs 18) ⋆ array64 (p 19) (xs 19) ⋆ array64 (p 20) (xs 20) ⋆
  cell64 (p 21) v ⋆ bytes (p 22) bs ⋆ region (p 23) 4096 ⋆ array (t := i32) (p 24) ys

theorem test_meta_pack_lo_and_hi
    (m : Mem 64) (p : Fin 25 → BitVec 64) (xs : Fin 25 → List (BitVec 64))
    (ys : List (Val i32)) (v : BitVec 64) (bs : List UInt8)
    (_hmem : SpatialNoise25 p xs ys v bs m)
    (Γ : Env) (Q : Post [i64]) (X : XPost) (k : Expr Val Cont [i64]) (_hwp : wp Γ Q X k m)
    (nVarsBv accCapBv : BitVec 64)
    (hnv : nVarsBv.toNat < 2 ^ 32) (hcap : accCapBv.toNat < 2 ^ 32) :
    (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))).toNat % 2 ^ 32 = nVarsBv.toNat ∧
    (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))).toNat / 2 ^ 32 = accCapBv.toNat := by
  c0_bv_pack

theorem test_wdesc_pack_neg_and_limbs
    (m : Mem 64) (p : Fin 25 → BitVec 64) (xs : Fin 25 → List (BitVec 64))
    (ys : List (Val i32)) (v : BitVec 64) (bs : List UInt8)
    (_hmem : SpatialNoise25 p xs ys v bs m)
    (t : SepTree) (_hsep : SepTree.eval t m)
    (wneg wlimbs : BitVec 64)
    (hwn : wneg = 0#64 ∨ wneg = 1#64) (hwl : wlimbs.toNat < 2 ^ 63) :
    (wneg ||| (wlimbs <<< (1 : BitVec 64))) &&& 1#64 = wneg ∧
    (wneg ||| (wlimbs <<< (1 : BitVec 64))).toNat / 2 = wlimbs.toNat := by
  c0_bv_pack

theorem test_toNat_mod8_of_and7_and_garb_pack
    (m : Mem 64) (p : Fin 25 → BitVec 64) (xs : Fin 25 → List (BitVec 64))
    (ys : List (Val i32)) (v : BitVec 64) (bs : List UInt8)
    (_hmem : SpatialNoise25 p xs ys v bs m)
    (x : BitVec 64) (hx : x &&& 7#64 = 0#64) (hdr : BitVec 32) :
    let h' := hdr ||| 0x00080000#32
    x.toNat % 8 = 0 ∧
    (h' &&& 0x00080000#32) ≠ 0#32 ∧
    (h' &&& 0x00200000#32) = (hdr &&& 0x00200000#32) := by
  c0_bv_pack

theorem test_uint64_pack_projections
    (m : Mem 64) (p : Fin 25 → BitVec 64) (xs : Fin 25 → List (BitVec 64))
    (ys : List (Val i32)) (v : BitVec 64) (bs : List UInt8)
    (_hmem : SpatialNoise25 p xs ys v bs m)
    (lo hi : UInt64) (hlo : lo.toNat < 256) (hhi : hi.toNat < 65536) :
    (lo ||| (hi <<< 8)).toNat % 256 = lo.toNat ∧
    (lo ||| (hi <<< 8)).toNat / 256 = hi.toNat := by
  c0_bv_pack

theorem test_prelude_scoped_grind_common_bitvec (l : Nat) (b : BitVec 8)
    (hsext : b.signExtend 32 = 0#32) :
    (l ^^^ 1) / 2 = l / 2 ∧ ((l ^^^ 1) ^^^ 1) = l ∧ b = 0#8 := by
  c0_grind

theorem test_bv_pack_async_race_early
    (lo hi : UInt64) (hlo : lo.toNat < 256) (hhi : hi.toNat < 65536) :
    (lo ||| (hi <<< 8)).toNat % 256 = lo.toNat ∧
    (lo ||| (hi <<< 8)).toNat / 256 = hi.toNat := by
  have _d1 : (List.range 60).length = 60 := by decide
  have _d2 : (List.range 60).length = 60 := by decide
  try (c0_bv_pack; fail)
  c0_bv_pack

theorem test_bv_pack_async_race_late
    (lo hi : UInt64) (hlo : lo.toNat < 256) (hhi : hi.toNat < 65536) :
    (lo ||| (hi <<< 8)).toNat % 256 = lo.toNat ∧
    (lo ||| (hi <<< 8)).toNat / 256 = hi.toNat := by
  c0_bv_pack

/-! ## 6. `#grind_lint` & Strict `<= std3` Axiom Verification -/

#grind_lint check in LeanQbe.T.C0Grind
#grind_lint check in LeanQbe.T.Examples.Kissat.Proofs.Common

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
    ``uint32_64_wnf_arith_and_casts,
    ``uint64_sub_no_underflow,
    ``uint32_genuine_wrap_preserved,
    ``uint32_64_eq_ne_wnf_omega,
    ``uint64_sym_mode_wnf_omega,
    ``disjoint_or_bv64_shl_nat_and_bv,
    ``disjoint_or_setWidth32_lit_odd,
    ``disjoint_or_le_u32_bytes,
    ``disjoint_or_uint64_tag,
    ``non_disjoint_or_preserved_by_default_wnf,
    ``single_bit_flag_eq_preserved_by_wnf,
    ``high_mask_complement_neg_and_hex,
    ``symbolic_high_mask_bounds,
    ``tagged_ptr_clear_then_or,
    ``xor_one_polarity_suite,
    ``ground_sext_and_val_eq,
    ``test_meta_pack_lo_and_hi,
    ``test_wdesc_pack_neg_and_limbs,
    ``test_toNat_mod8_of_and7_and_garb_pack,
    ``test_uint64_pack_projections,
    ``test_prelude_scoped_grind_common_bitvec,
    ``test_bv_pack_async_race_early,
    ``test_bv_pack_async_race_late
  ]

meta section
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  for (declName, _) in env.constants.map₂.toList do
    let n := declName.toString
    if (hasSub n "test_bv_pack_async_race_early" ||
        hasSub n "test_bv_pack_async_race_late") && hasSub n "_simp_" then
      throwError "async cache regression: unexpected `_simp_` aux lemma minted: {n}"
end

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.LcnfC0StringsSpec
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4dHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4dLoop

/-!
# Legacy Compatibility Shell for `LcnfC0StringsProof4a`

Re-exports `Runtime.Proofs.Strings.L4dHelpers` and specializes the loop lemmas from
`Runtime.Proofs.Strings.L4dLoop` to closed `rtR2bEnv`. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open Std.ExtHashMap
open LeanQbe.T

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings (
  msep_left_comm bv64_toNat_ofNat_lt4 bv64_and_mask32 bv64_ushiftRight32
  bv64_pack32_toNat bv64_pack32_low align8_mod8 strAllocBytes_mono4
  natDigitsRev_zero natDigitsRev_length_pos natDigitsRev_length_le pow_64_lt_pow10_20
  natDigitsRev_take_step mpzLimbsVal_nil mpzLimbsVal_lt_pow list_take_succ_append4
  mpzLimbsVal_pos_of_last_ne trimZeroLimbsLen_val trimZeroLimbsLen_last_ne
  list_take_set_of_le4 u32_split_div10_step mpz_div10_invariant_step mpz_div10_exit_eq
  lcnfHeap_addr_uniq lcnfObjMem_mpz_meta_shift bytes_set_store8 bytes_set_store8_32
  boxedNonzeroExpr trimLimbsExpr copyLoopExpr innerDiv10Expr outerDivExpr revLoopExpr
  boxedExpr mpzFreeExpr revFreeExpr afterDecExpr afterTrimExpr)

theorem nat_to_str_boxed_nonzero_wp {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {rt valBv : Val i64} {st : RtC0State} {m : Mem 64}
    (hpos : 0 < valBv.toNat) (hlt : valBv.toNat < 2 ^ 63)
    (hfree : st.hasFree (strAllocBytes ((natDigitsRev valBv.toNat).length + 1)) ∨
      strAllocBytes ((natDigitsRev valBv.toNat).length + 1) ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ R) m)
    (hpost : ∀ (s : BitVec 64) (st' : RtC0State) (m' : Mem 64),
      s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      have dec := (natDigitsRev valBv.toNat).reverse;
      StrCanon (mkStrObj s (1#32) (dec.length + 1) dec dec.length) →
      (rtC0Inv rt st' ⋆
        lcnfObjMem (mkStrObj s (1#32) (dec.length + 1) dec dec.length) ⋆ R) m' →
      Q (s, ()) m') :
    wp rtR2bEnv Q X (boxedNonzeroExpr rt valBv) m :=
  Runtime.Proofs.Strings.nat_to_str_boxed_nonzero_wp rtR2bEnv
    (Runtime.Spec.Strings.has_r2b_str_alloc_cap rtR2bEnv_sat) hpos hlt hfree hm hpost

theorem nat_to_str_trim_limbs_wp {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {addr sz : Val i64} {xs : List (BitVec 64)} {m : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hsz : sz.toNat ≤ xs.length) (hxsLen : xs.length < 2 ^ 64)
    (hm : (array64 (addr + 16#64) xs ⋆ R) m)
    (hk : ∀ cnBv : Val i64,
      cnBv.toNat = trimZeroLimbsLen xs sz.toNat → cnBv.toNat ≤ sz.toNat →
      wp rtR2bEnv Q X (k cnBv) m) :
    wp rtR2bEnv Q X (trimLimbsExpr addr sz k) m :=
  Runtime.Proofs.Strings.nat_to_str_trim_limbs_wp rtR2bEnv hsz hxsLen hm hk

theorem nat_to_str_copy_loop_wp {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {tmp n cnBv : Val i64} {nXs tmpXs0 : List (BitVec 64)} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hcnLe : cnBv.toNat ≤ nXs.length) (htmpLen : tmpXs0.length = cnBv.toNat)
    (hcnLt : cnBv.toNat < 2 ^ 64)
    (hm : (array64 (tmp + 16#64) tmpXs0 ⋆ array64 (n + 16#64) nXs ⋆ R) m)
    (hk : ∀ tmpXs m', tmpXs.length = cnBv.toNat → tmpXs = List.take cnBv.toNat nXs →
      (array64 (tmp + 16#64) tmpXs ⋆ array64 (n + 16#64) nXs ⋆ R) m' →
      wp rtR2bEnv Q X k m') :
    wp rtR2bEnv Q X (copyLoopExpr tmp n cnBv k) m :=
  Runtime.Proofs.Strings.nat_to_str_copy_loop_wp rtR2bEnv hcnLe htmpLen hcnLt hm hk

end LeanQbe.T.LeanLCNF

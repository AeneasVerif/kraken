/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.LimbOpsProofs
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase2
public import LeanQbe.T.Std.BigNum.Proofs.BigIntAddMul
public import LeanQbe.T.Std.BigNum.Proofs.BigIntDivGcd
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_one
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed `BigInt` Module Certificate (`Std/BigNum/Proofs/BigIntProofs.lean`)

Assembles the closed whole-module soundness certificate for `biMod` (`30` acyclic C0 functions:
`8` reused `LcnfC0BigNum` unsigned limb primitives + `6` self-contained `bi_bn_*` multiply/divide
primitives + `16` signed `BigInt` operations with 63-bit inline small-int fast path, `0` externs,
`0` exits, `<= std3`):
- `biSegCert : SegCert [] biMod.fns biSpecs`
- `biEnv`, `biEnv_sat`, `biMod_allFns_wf`, `biMod_tableImpl`, `biMod_moduleOk`
- Closed `<fn>_sound` theorems for all `16` `bi_*` functions
- `#assert_std3` guards on `biMod_moduleOk` and every closed `_sound` theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.BigNum.Proofs

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt

/-! ## 1. Segment Certificate & Closed `ModuleOk` for `biMod` -/

@[expose] public section

/-- Canonical closed specification environment for `biMod` (`30` rows). -/
abbrev biEnv : Env := Env.ofTable biSpecs

end

public section

/-- Canonical segment certificate for `biMod` (`30` functions, `deps = []`). -/
theorem biSegCert : SegCert [] biMod.fns biSpecs := by
  intro Γ _hDeps hOwn
  have hTrim := has_bn_trim_of_bi hOwn
  have hCopy := has_bn_copy_of_bi hOwn
  have hZero := has_bn_zero_of_bi hOwn
  have hCmpFixed := has_bn_cmp_fixed_of_bi hOwn
  have hCmp := has_bn_cmp_of_bi hOwn
  have hAdd := has_bn_add_of_bi hOwn
  have hAddOne := has_bn_add_one_of_bi hOwn
  have hSub := has_bn_sub_of_bi hOwn
  have hMulRow := has_bi_bn_mul_add_row_of_bi hOwn
  have hMul := has_bi_bn_mul_of_bi hOwn
  have hShl := has_bi_bn_shl1_add_of_bi hOwn
  have hSubI := has_bi_bn_sub_inplace_of_bi hOwn
  have hWord := has_bi_bn_divmod_word_of_bi hOwn
  have hDiv := has_bi_bn_divmod_of_bi hOwn
  have hIsNeg := has_bi_is_neg hOwn
  have hLen := has_bi_limb_len hOwn
  have hUnpack := has_bi_unpack_mag hOwn
  have hMag1 := has_bi_from_mag1 hOwn
  have hPack := has_bi_pack_limbs hOwn
  have hFrom := has_bi_from_i64 hOwn
  have hCmpPool := has_bi_cmp_pool_mag hOwn
  have hNeg := has_bi_neg hOwn
  have hCore := has_bi_add_core hOwn
  simp only [TableImpl, biMod, biLimbPrims, biLimbOps_fns, biCore_fns, biSpecs,
    limbPrimSpecs, biCoreSpecs, List.cons_append, List.nil_append]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bn_trim_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_copy_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_cmp_fixed_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_cmp_wp Γ hTrim hCmpFixed⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_add_wp Γ hTrim⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_add_one_wp Γ hTrim⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_sub_wp Γ hTrim⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_bn_mul_add_row_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_bn_mul_wp Γ hZero hMulRow hTrim⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_bn_shl1_add_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_bn_sub_inplace_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_bn_divmod_word_wp Γ hShl hCmpFixed hSubI⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_bn_divmod_wp Γ hZero hWord⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_pool_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_is_neg_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_limb_len_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_unpack_mag_wp Γ hCopy⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_from_mag1_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_pack_limbs_wp Γ hTrim hMag1 hCopy⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_from_i64_wp Γ hMag1⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_cmp_pool_mag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_cmp_wp Γ hCmpPool⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_neg_wp Γ hMag1 hCopy⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_add_core_wp Γ hNeg hLen hUnpack hAdd hCmp hSub hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_add_wp Γ hFrom hCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_sub_wp Γ hFrom hCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_mul_wp Γ hMag1 hLen hUnpack hMul hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_divmod_wp Γ hMag1 hLen hUnpack hDiv hTrim hAddOne hSub hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_gcd_wp Γ hIsNeg hNeg hMag1 hLen hUnpack hDiv hTrim hCopy hPack⟩,
    trivial⟩

/-- `biEnv` satisfies every row of `biSpecs`. -/
theorem biEnv_sat : biEnv.Sat biSpecs :=
  Env.Sat.ofTable_self biSpecs_nodup

/-- Every function in `biMod` is structurally well-formed. -/
theorem biMod_allFns_wf : AllFns Fn.Wf biMod.fns := by
  simp only [AllFns, biMod, biLimbPrims, biLimbOps_fns, biCore_fns,
    List.cons_append, List.nil_append]
  exact ⟨bn_trim_wf, bn_copy_wf, bn_zero_wf, bn_cmp_fixed_wf, bn_cmp_wf,
    bn_add_wf, bn_add_one_wf, bn_sub_wf,
    bi_bn_mul_add_row_wf, bi_bn_mul_wf, bi_bn_shl1_add_wf,
    bi_bn_sub_inplace_wf, bi_bn_divmod_word_wf, bi_bn_divmod_wf,
    bi_pool_init_wf, bi_is_neg_wf, bi_limb_len_wf, bi_unpack_mag_wf,
    bi_from_mag1_wf, bi_pack_limbs_wf, bi_from_i64_wf, bi_cmp_pool_mag_wf,
    bi_cmp_wf, bi_neg_wf, bi_add_core_wf, bi_add_wf, bi_sub_wf,
    bi_mul_wf, bi_divmod_wf, bi_gcd_wf, trivial⟩

/-- Table implementation witness for `biMod` under canonical `biEnv`. -/
theorem biMod_tableImpl : TableImpl biEnv biMod.fns biSpecs :=
  biSegCert biEnv (Env.Sat.nil biEnv) biEnv_sat

/-- Whole-module soundness proof for `biMod` under canonical `biEnv`. -/
theorem biMod_moduleOk : ModuleOk biEnv biMod :=
  ModuleOk.ofCanonicalSigs biMod_checkAcyclic biMod_allFns_wf biSpecs_sigs
    (fun Γ hOwn => biSegCert Γ (Env.Sat.nil Γ) hOwn)

/-- Per-function soundness lookup for any function in `biMod` under `biEnv`. -/
theorem biMod_fn_sound {fn : Fn} (hfn : fn ∈ biMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : biEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp biEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic biMod_checkAcyclic)
    biMod_tableImpl fn hfn xs m Q X hspec

/-! ## 2. Closed Per-Function Soundness Theorems (`16` `bi_*` Operations) -/

theorem bi_pool_init_sound :
    ∀ xs m Q X, biPoolInitSpec xs m Q X → Func.wp biEnv bi_pool_init.body xs m Q X :=
  bi_pool_init_wp biEnv

theorem bi_is_neg_sound :
    ∀ xs m Q X, biIsNegSpec xs m Q X → Func.wp biEnv bi_is_neg.body xs m Q X :=
  bi_is_neg_wp biEnv

theorem bi_limb_len_sound :
    ∀ xs m Q X, biLimbLenSpec xs m Q X → Func.wp biEnv bi_limb_len.body xs m Q X :=
  bi_limb_len_wp biEnv

theorem bi_unpack_mag_sound :
    ∀ xs m Q X, biUnpackMagSpec xs m Q X → Func.wp biEnv bi_unpack_mag.body xs m Q X :=
  bi_unpack_mag_wp biEnv (has_bn_copy_of_bi biEnv_sat)

theorem bi_from_mag1_sound :
    ∀ xs m Q X, biFromMag1Spec xs m Q X → Func.wp biEnv bi_from_mag1.body xs m Q X :=
  bi_from_mag1_wp biEnv

theorem bi_pack_limbs_sound :
    ∀ xs m Q X, biPackLimbsSpec xs m Q X → Func.wp biEnv bi_pack_limbs.body xs m Q X :=
  bi_pack_limbs_wp biEnv (has_bn_trim_of_bi biEnv_sat) (has_bi_from_mag1 biEnv_sat)
    (has_bn_copy_of_bi biEnv_sat)

theorem bi_from_i64_sound :
    ∀ xs m Q X, biFromI64Spec xs m Q X → Func.wp biEnv bi_from_i64.body xs m Q X :=
  bi_from_i64_wp biEnv (has_bi_from_mag1 biEnv_sat)

theorem bi_cmp_pool_mag_sound :
    ∀ xs m Q X, biCmpPoolMagSpec xs m Q X → Func.wp biEnv bi_cmp_pool_mag.body xs m Q X :=
  bi_cmp_pool_mag_wp biEnv

theorem bi_cmp_sound :
    ∀ xs m Q X, biCmpSpec xs m Q X → Func.wp biEnv bi_cmp.body xs m Q X :=
  bi_cmp_wp biEnv (has_bi_cmp_pool_mag biEnv_sat)

theorem bi_neg_sound :
    ∀ xs m Q X, biNegSpec xs m Q X → Func.wp biEnv bi_neg.body xs m Q X :=
  bi_neg_wp biEnv (has_bi_from_mag1 biEnv_sat) (has_bn_copy_of_bi biEnv_sat)

theorem bi_add_core_sound :
    ∀ xs m Q X, biAddCoreSpec xs m Q X → Func.wp biEnv bi_add_core.body xs m Q X :=
  bi_add_core_wp biEnv (has_bi_neg biEnv_sat) (has_bi_limb_len biEnv_sat)
    (has_bi_unpack_mag biEnv_sat) (has_bn_add_of_bi biEnv_sat) (has_bn_cmp_of_bi biEnv_sat)
    (has_bn_sub_of_bi biEnv_sat) (has_bi_pack_limbs biEnv_sat)

theorem bi_add_sound :
    ∀ xs m Q X, biAddSpec xs m Q X → Func.wp biEnv bi_add.body xs m Q X :=
  bi_add_wp biEnv (has_bi_from_i64 biEnv_sat) (has_bi_add_core biEnv_sat)

theorem bi_sub_sound :
    ∀ xs m Q X, biSubSpec xs m Q X → Func.wp biEnv bi_sub.body xs m Q X :=
  bi_sub_wp biEnv (has_bi_from_i64 biEnv_sat) (has_bi_add_core biEnv_sat)

theorem bi_mul_sound :
    ∀ xs m Q X, biMulSpec xs m Q X → Func.wp biEnv bi_mul.body xs m Q X :=
  bi_mul_wp biEnv (has_bi_from_mag1 biEnv_sat) (has_bi_limb_len biEnv_sat)
    (has_bi_unpack_mag biEnv_sat) (has_bi_bn_mul_of_bi biEnv_sat) (has_bi_pack_limbs biEnv_sat)

theorem bi_divmod_sound :
    ∀ xs m Q X, biDivModSpec xs m Q X → Func.wp biEnv bi_divmod.body xs m Q X :=
  bi_divmod_wp biEnv (has_bi_from_mag1 biEnv_sat) (has_bi_limb_len biEnv_sat)
    (has_bi_unpack_mag biEnv_sat) (has_bi_bn_divmod_of_bi biEnv_sat) (has_bn_trim_of_bi biEnv_sat)
    (has_bn_add_one_of_bi biEnv_sat) (has_bn_sub_of_bi biEnv_sat) (has_bi_pack_limbs biEnv_sat)

theorem bi_gcd_sound :
    ∀ xs m Q X, biGcdSpec xs m Q X → Func.wp biEnv bi_gcd.body xs m Q X :=
  bi_gcd_wp biEnv (has_bi_is_neg biEnv_sat) (has_bi_neg biEnv_sat) (has_bi_from_mag1 biEnv_sat)
    (has_bi_limb_len biEnv_sat) (has_bi_unpack_mag biEnv_sat) (has_bi_bn_divmod_of_bi biEnv_sat)
    (has_bn_trim_of_bi biEnv_sat) (has_bn_copy_of_bi biEnv_sat) (has_bi_pack_limbs biEnv_sat)

end

/-! ## 3. `<= std3` Axiom Hygiene Guards -/

#assert_std3 biSegCert
#assert_std3 biMod_moduleOk
#assert_std3 bi_pool_init_sound
#assert_std3 bi_is_neg_sound
#assert_std3 bi_limb_len_sound
#assert_std3 bi_unpack_mag_sound
#assert_std3 bi_from_mag1_sound
#assert_std3 bi_pack_limbs_sound
#assert_std3 bi_from_i64_sound
#assert_std3 bi_cmp_pool_mag_sound
#assert_std3 bi_cmp_sound
#assert_std3 bi_neg_sound
#assert_std3 bi_add_core_sound
#assert_std3 bi_add_sound
#assert_std3 bi_sub_sound
#assert_std3 bi_mul_sound
#assert_std3 bi_divmod_sound
#assert_std3 bi_gcd_sound

end LeanQbe.T.Std.BigNum.Proofs

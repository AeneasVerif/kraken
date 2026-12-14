/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumNv
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.ScratchLoad
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LcnfDispatch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_int_from_limbs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_one
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_bitwise
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_shl
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_shr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_pow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_gcd
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_int_conv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_int_addsub_cmp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_int_muldiv

/-!
# Segment Certificate Hub for `BigNum` (`Runtime.Proofs.BigNum`)

Upward-only hub assembling `specs_sigs`, `SegCert Runtime.Spec.BigNum.externSpecs rtR1Mod.fns
Runtime.Spec.BigNum.specs`, `rtR1Env`, `rtR1Mod_moduleOk`, `<fn>_sound`, and multi-limb non-vacuity
witnesses from the `34` per-function leaf WP proofs (`0` `public section`, `0` legacy imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem has_at {Γ : Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (he : ts[i]? = some ⟨f, as, bs, S, false⟩) :
    Γ.Has f S :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? he) rfl

private theorem lcnfNatAllocSpec_to_full {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfNatAllocSpec xs m Q X) :
    lcnfNatAllocFullSpec xs m Q X := by
  rcases xs with ⟨rt, nlimbs, ⟨⟩⟩
  rcases h with ⟨st, R, h1, h2, h3, hm, hk⟩
  exact ⟨st, R, h1, h2, h3, hm, fun p st' m' hwf hp8 hpm hle _ hb48 hm' =>
    hk p st' m' hwf hp8 hpm hle hb48 hm'⟩

private theorem lcnfNatAllocSpec_le_full : lcnfNatAllocSpec.Le lcnfNatAllocFullSpec :=
  fun _ _ _ _ h => lcnfNatAllocSpec_to_full h

private theorem allSpecs_nodup :
    (Runtime.Spec.BigNum.allSpecs.map SpecEntry.name).Nodup :=
  listNodup_nodup (by decide)

/-- Signature list of `Runtime.Spec.BigNum.specs` matches `rtR1Mod.fns` 1-to-1. -/
public theorem specs_sigs :
    Runtime.Spec.BigNum.specs.map SpecEntry.sig = rtR1Mod.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `rtR1Mod` (`34` functions, `2` R0 externs). -/
public theorem cert :
    SegCert Runtime.Spec.BigNum.externSpecs rtR1Mod.fns Runtime.Spec.BigNum.specs := by
  intro Γ hExt hOwn
  have hAlloc := has_at hExt 0 rfl
  have hDecCold := has_at hExt 1 rfl
  have hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec :=
    (has_at hOwn 2 rfl).of_le lcnfNatAllocSpec_le_full
  have hDecNat := has_at hOwn 3 rfl
  have hReq := has_at hOwn 4 rfl
  have hTrim := has_at hOwn 5 rfl
  have hCopy := has_at hOwn 6 rfl
  have hZero := has_at hOwn 7 rfl
  have hNatFromLimbs := has_at hOwn 8 rfl
  have hIntFromLimbs := has_at hOwn 9 rfl
  have hNatLen := has_at hOwn 10 rfl
  have hIntLen := has_at hOwn 11 rfl
  have hLoadNat := has_at hOwn 12 rfl
  have hLoadInt := has_at hOwn 13 rfl
  have hCmpFixed := has_at hOwn 14 rfl
  have hCmp := has_at hOwn 15 rfl
  have hAdd := has_at hOwn 16 rfl
  have hAddOne := has_at hOwn 17 rfl
  have hSub := has_at hOwn 18 rfl
  have hSubOne := has_at hOwn 19 rfl
  have hMul := has_at hOwn 20 rfl
  have hBitwise := has_at hOwn 21 rfl
  have hShl := has_at hOwn 22 rfl
  have hShr := has_at hOwn 23 rfl
  have hDivMod := has_at hOwn 24 rfl
  have hNatPow := has_at hOwn 25 rfl
  have hNatGcd := has_at hOwn 26 rfl
  have hNatArith := has_at hOwn 27 rfl
  have hNatBits := has_at hOwn 28 rfl
  have hIntConv := has_at hOwn 30 rfl
  have hIntAddSub := has_at hOwn 31 rfl
  have hIntMulDiv := has_at hOwn 32 rfl
  exact segRow (rt_scratch_wp Γ) <| segRow (rt_scratch_cap_wp Γ) <|
    segRow (lcnf_nat_alloc_wp Γ hAlloc) <| segRow (bn_dec_nat_wp Γ hDecCold) <|
    segRow (bn_require_scratch_wp Γ) <| segRow (bn_trim_wp Γ) <|
    segRow (bn_copy_wp Γ) <| segRow (bn_zero_wp Γ) <|
    segRow (bn_nat_from_limbs_wp Γ hTrim hNatAlloc hCopy) <|
    segRow (bn_int_from_limbs_wp Γ hTrim hNatAlloc hCopy) <|
    segRow (bn_nat_len_wp Γ) <| segRow (bn_int_len_wp Γ) <|
    segRow (bn_load_nat_wp Γ hCopy) <| segRow (bn_load_int_wp Γ hCopy) <|
    segRow (bn_cmp_fixed_wp Γ) <| segRow (bn_cmp_wp Γ hTrim hCmpFixed) <|
    segRow (bn_add_wp Γ hTrim) <| segRow (bn_add_one_wp Γ hTrim) <|
    segRow (bn_sub_wp Γ hTrim) <| segRow (bn_sub_one_wp Γ hTrim) <|
    segRow (bn_mul_wp Γ hZero hTrim) <| segRow (bn_bitwise_wp Γ hTrim) <|
    segRow (bn_shl_wp Γ hZero hCopy hTrim) <| segRow (bn_shr_wp Γ hCopy hTrim) <|
    segRow (bn_divmod_wp Γ) <|
    segRow (bn_nat_pow_wp Γ hNatLen hLoadNat hMul hCopy hNatFromLimbs) <|
    segRow (bn_nat_gcd_wp Γ hNatLen hReq hLoadNat hCmp hDivMod hTrim hNatFromLimbs) <|
    segRow (lcnf_nat_arith_wp Γ hNatLen hReq hLoadNat hAdd hCmp hSub hSubOne hMul hDivMod
      hNatFromLimbs) <|
    segRow (lcnf_nat_bits_wp Γ hNatAlloc hReq hTrim hNatFromLimbs hNatLen hLoadNat hBitwise hShl
      hShr) <|
    segRow (lcnf_nat_slow_wp Γ hNatPow hNatGcd hNatArith hNatBits) <|
    segRow (lcnf_int_conv_wp Γ hNatAlloc hDecNat hReq hNatFromLimbs hIntFromLimbs hNatLen hIntLen
      hLoadInt hAddOne) <|
    segRow (lcnf_int_addsub_cmp_wp Γ hIntLen hReq hLoadInt hIntFromLimbs hAdd hSub hCmp) <|
    segRow (lcnf_int_muldiv_wp Γ hIntLen hReq hLoadInt hIntFromLimbs hMul hCmp hCopy hDivMod hTrim
      hAddOne hSub) <|
    segRow (lcnf_int_op_wp Γ hIntConv hIntAddSub hIntMulDiv)

/-- Canonical `36`-row environment for `rtR1Mod` (`specs ++ externSpecs`). -/
public abbrev rtR1Env : Env := Env.ofTable Runtime.Spec.BigNum.allSpecs

/-- `rtR1Env` satisfies all `34` own `BigNum` specification rows. -/
public theorem rtR1Env_sat : rtR1Env.Sat Runtime.Spec.BigNum.specs :=
  segEnv_sat allSpecs_nodup

/-- `rtR1Env` satisfies the `2` R0 extern specification rows. -/
public theorem rtR1Env_sat_extern : rtR1Env.Sat Runtime.Spec.BigNum.externSpecs :=
  segEnv_sat_extern allSpecs_nodup

/-- Every function in `rtR1Mod` is well-formed. -/
public theorem rtR1Mod_allFns_wf : AllFns Fn.Wf rtR1Mod.fns :=
  allFns_of_forall rtR1_fns_wf

/-- Table implementation witness for `rtR1Mod` under canonical `rtR1Env`. -/
public theorem rtR1Mod_tableImpl :
    TableImpl rtR1Env rtR1Mod.fns Runtime.Spec.BigNum.allSpecs :=
  segMod_tableImpl cert allSpecs_nodup

/-- Whole-module soundness proof for `rtR1Mod` under canonical `rtR1Env`. -/
public theorem rtR1Mod_moduleOk : ModuleOk rtR1Env rtR1Mod :=
  segMod_moduleOk rtR1_checkAcyclic rtR1Mod_allFns_wf rtR1Mod_tableImpl

/-- Per-function soundness lookup for any function in `rtR1Mod` under `rtR1Env`. -/
public theorem rtR1Mod_fn_sound {fn : Fn} (hfn : fn ∈ rtR1Mod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : rtR1Env fn.name fn.as fn.rs xs m Q X) :
    Func.wp rtR1Env fn.body xs m Q X :=
  segMod_fn_sound rtR1_checkAcyclic rtR1Mod_tableImpl hfn hspec

public theorem rt_scratch_sound :
    ∀ xs m Q X, rtScratchSpec xs m Q X → Func.wp rtR1Env rt_scratch.body xs m Q X :=
  rt_scratch_wp rtR1Env

public theorem rt_scratch_cap_sound :
    ∀ xs m Q X, rtScratchCapSpec xs m Q X → Func.wp rtR1Env rt_scratch_cap.body xs m Q X :=
  rt_scratch_cap_wp rtR1Env

/-- Closed R1 soundness theorem: `lcnf_nat_alloc` satisfies `lcnfNatAllocFullSpec`. -/
public theorem lcnf_nat_alloc_full_sound :
    ∀ xs m Q X, lcnfNatAllocFullSpec xs m Q X → Func.wp rtR1Env lcnf_nat_alloc.body xs m Q X :=
  lcnf_nat_alloc_wp rtR1Env (has_at rtR1Env_sat_extern 0 rfl)

/-- Closed R1 soundness theorem: `lcnf_nat_alloc` satisfies `lcnfNatAllocSpec`. -/
public theorem lcnf_nat_alloc_sound :
    ∀ xs m Q X, lcnfNatAllocSpec xs m Q X → Func.wp rtR1Env lcnf_nat_alloc.body xs m Q X :=
  fun xs m Q X hs => lcnf_nat_alloc_full_sound xs m Q X (lcnfNatAllocSpec_to_full hs)

public theorem bn_dec_nat_sound :
    ∀ xs m Q X, bnDecNatSpec xs m Q X → Func.wp rtR1Env bn_dec_nat.body xs m Q X :=
  bn_dec_nat_wp rtR1Env (has_at rtR1Env_sat_extern 1 rfl)

public theorem bn_require_scratch_sound :
    ∀ xs m Q X, bnRequireScratchSpec xs m Q X →
      Func.wp rtR1Env bn_require_scratch.body xs m Q X :=
  bn_require_scratch_wp rtR1Env

public theorem bn_trim_sound :
    ∀ xs m Q X, bnTrimSpec xs m Q X → Func.wp rtR1Env bn_trim.body xs m Q X :=
  bn_trim_wp rtR1Env

public theorem bn_copy_sound :
    ∀ xs m Q X, bnCopySpec xs m Q X → Func.wp rtR1Env bn_copy.body xs m Q X :=
  bn_copy_wp rtR1Env

public theorem bn_zero_sound :
    ∀ xs m Q X, bnZeroSpec xs m Q X → Func.wp rtR1Env bn_zero.body xs m Q X :=
  bn_zero_wp rtR1Env

public theorem bn_nat_from_limbs_sound :
    ∀ xs m Q X, bnNatFromLimbsSpec xs m Q X →
      Func.wp rtR1Env bn_nat_from_limbs.body xs m Q X :=
  bn_nat_from_limbs_wp rtR1Env (has_at rtR1Env_sat 5 rfl)
    ((has_at rtR1Env_sat 2 rfl).of_le lcnfNatAllocSpec_le_full) (has_at rtR1Env_sat 6 rfl)

public theorem bn_int_from_limbs_sound :
    ∀ xs m Q X, bnIntFromLimbsSpec xs m Q X →
      Func.wp rtR1Env bn_int_from_limbs.body xs m Q X :=
  bn_int_from_limbs_wp rtR1Env (has_at rtR1Env_sat 5 rfl)
    ((has_at rtR1Env_sat 2 rfl).of_le lcnfNatAllocSpec_le_full) (has_at rtR1Env_sat 6 rfl)

public theorem bn_nat_len_sound :
    ∀ xs m Q X, bnNatLenSpec xs m Q X → Func.wp rtR1Env bn_nat_len.body xs m Q X :=
  bn_nat_len_wp rtR1Env

public theorem bn_int_len_sound :
    ∀ xs m Q X, bnIntLenSpec xs m Q X → Func.wp rtR1Env bn_int_len.body xs m Q X :=
  bn_int_len_wp rtR1Env

public theorem bn_load_nat_sound :
    ∀ xs m Q X, bnLoadNatSpec xs m Q X → Func.wp rtR1Env bn_load_nat.body xs m Q X :=
  bn_load_nat_wp rtR1Env (has_at rtR1Env_sat 6 rfl)

public theorem bn_load_int_sound :
    ∀ xs m Q X, bnLoadIntSpec xs m Q X → Func.wp rtR1Env bn_load_int.body xs m Q X :=
  bn_load_int_wp rtR1Env (has_at rtR1Env_sat 6 rfl)

public theorem bn_cmp_fixed_sound :
    ∀ xs m Q X, bnCmpFixedSpec xs m Q X → Func.wp rtR1Env bn_cmp_fixed.body xs m Q X :=
  bn_cmp_fixed_wp rtR1Env

public theorem bn_cmp_sound :
    ∀ xs m Q X, bnCmpSpec xs m Q X → Func.wp rtR1Env bn_cmp.body xs m Q X :=
  bn_cmp_wp rtR1Env (has_at rtR1Env_sat 5 rfl) (has_at rtR1Env_sat 14 rfl)

public theorem bn_add_sound :
    ∀ xs m Q X, bnAddSpec xs m Q X → Func.wp rtR1Env bn_add_body xs m Q X :=
  bn_add_wp rtR1Env (has_at rtR1Env_sat 5 rfl)

public theorem bn_add_one_sound :
    ∀ xs m Q X, bnAddOneSpec xs m Q X → Func.wp rtR1Env bn_add_one_body xs m Q X :=
  bn_add_one_wp rtR1Env (has_at rtR1Env_sat 5 rfl)

public theorem bn_sub_sound :
    ∀ xs m Q X, bnSubSpec xs m Q X → Func.wp rtR1Env bn_sub_body xs m Q X :=
  bn_sub_wp rtR1Env (has_at rtR1Env_sat 5 rfl)

public theorem bn_sub_one_sound :
    ∀ xs m Q X, bnSubOneSpec xs m Q X → Func.wp rtR1Env bn_sub_one_body xs m Q X :=
  bn_sub_one_wp rtR1Env (has_at rtR1Env_sat 5 rfl)

public theorem bn_mul_sound :
    ∀ xs m Q X, bnMulSpec xs m Q X → Func.wp rtR1Env bn_mul_body xs m Q X :=
  bn_mul_wp rtR1Env (has_at rtR1Env_sat 7 rfl) (has_at rtR1Env_sat 5 rfl)

public theorem bn_mul_sqr_sound :
    ∀ (a na out : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
      (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
      let sq := limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat)
      let tn := limbLenNat sq
      na.toNat ≤ aXs.length →
      na.toNat + na.toNat ≤ outXs.length → na.toNat + na.toNat < 2 ^ 64 →
      (array64 a aXs ⋆ array64 out outXs ⋆ R) m →
      (∀ outXs' m', outXs'.length = outXs.length → tn ≤ outXs.length →
        limbsVal (outXs'.take tn) = sq →
        (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
        Q (BitVec.ofNat 64 tn, ()) m') →
      Func.wp rtR1Env bn_mul_body (a, na, a, na, out, ()) m Q X :=
  fun a na out m Q X aXs outXs R hna hnout hsum hm hQ =>
    bn_mul_sqr_wp rtR1Env (has_at rtR1Env_sat 5 rfl) (a, na, a, na, out, ()) m Q X
      ⟨rfl, rfl, aXs, outXs, R, hna, hnout, hsum, hm, hQ⟩

public theorem bn_bitwise_sound :
    ∀ xs m Q X, bnBitwiseSpec xs m Q X → Func.wp rtR1Env bn_bitwise_body xs m Q X :=
  bn_bitwise_wp rtR1Env (has_at rtR1Env_sat 5 rfl)

public theorem bn_shl_sound :
    ∀ xs m Q X, bnShlSpec xs m Q X → Func.wp rtR1Env bn_shl_body xs m Q X :=
  bn_shl_wp rtR1Env (has_at rtR1Env_sat 7 rfl) (has_at rtR1Env_sat 6 rfl)
    (has_at rtR1Env_sat 5 rfl)

public theorem bn_shr_sound :
    ∀ xs m Q X, bnShrSpec xs m Q X → Func.wp rtR1Env bn_shr_body xs m Q X :=
  bn_shr_wp rtR1Env (has_at rtR1Env_sat 6 rfl) (has_at rtR1Env_sat 5 rfl)

public theorem bn_divmod_sound :
    ∀ xs m Q X, bnDivModSpec xs m Q X → Func.wp rtR1Env bn_divmod_body xs m Q X :=
  bn_divmod_wp rtR1Env

public theorem bn_nat_pow_sound :
    ∀ xs m Q X, bnNatPowSpec xs m Q X → Func.wp rtR1Env bn_nat_pow.body xs m Q X :=
  bn_nat_pow_wp rtR1Env (has_at rtR1Env_sat 10 rfl) (has_at rtR1Env_sat 12 rfl)
    (has_at rtR1Env_sat 20 rfl) (has_at rtR1Env_sat 6 rfl) (has_at rtR1Env_sat 8 rfl)

public theorem bn_nat_gcd_sound :
    ∀ xs m Q X, bnNatGcdSpec xs m Q X → Func.wp rtR1Env bn_nat_gcd.body xs m Q X :=
  bn_nat_gcd_wp rtR1Env (has_at rtR1Env_sat 10 rfl) (has_at rtR1Env_sat 4 rfl)
    (has_at rtR1Env_sat 12 rfl) (has_at rtR1Env_sat 15 rfl)
    (has_at rtR1Env_sat 24 rfl) (has_at rtR1Env_sat 5 rfl) (has_at rtR1Env_sat 8 rfl)

public theorem lcnf_nat_arith_sound :
    ∀ xs m Q X, lcnfNatArithSpec xs m Q X → Func.wp rtR1Env lcnf_nat_arith.body xs m Q X :=
  lcnf_nat_arith_wp rtR1Env (has_at rtR1Env_sat 10 rfl) (has_at rtR1Env_sat 4 rfl)
    (has_at rtR1Env_sat 12 rfl) (has_at rtR1Env_sat 16 rfl) (has_at rtR1Env_sat 15 rfl)
    (has_at rtR1Env_sat 18 rfl) (has_at rtR1Env_sat 19 rfl) (has_at rtR1Env_sat 20 rfl)
    (has_at rtR1Env_sat 24 rfl) (has_at rtR1Env_sat 8 rfl)

public theorem lcnf_nat_bits_sound :
    ∀ xs m Q X, lcnfNatBitsSpec xs m Q X → Func.wp rtR1Env lcnf_nat_bits.body xs m Q X :=
  lcnf_nat_bits_wp rtR1Env ((has_at rtR1Env_sat 2 rfl).of_le lcnfNatAllocSpec_le_full)
    (has_at rtR1Env_sat 4 rfl) (has_at rtR1Env_sat 5 rfl) (has_at rtR1Env_sat 8 rfl)
    (has_at rtR1Env_sat 10 rfl) (has_at rtR1Env_sat 12 rfl) (has_at rtR1Env_sat 21 rfl)
    (has_at rtR1Env_sat 22 rfl) (has_at rtR1Env_sat 23 rfl)

/-- Closed R1 soundness theorem: `lcnf_nat_slow` satisfies `lcnfNatSlowSpec` against `Nat`. -/
public theorem lcnf_nat_slow_sound :
    ∀ xs m Q X, lcnfNatSlowSpec xs m Q X → Func.wp rtR1Env lcnf_nat_slow.body xs m Q X :=
  lcnf_nat_slow_wp rtR1Env (has_at rtR1Env_sat 25 rfl) (has_at rtR1Env_sat 26 rfl)
    (has_at rtR1Env_sat 27 rfl) (has_at rtR1Env_sat 28 rfl)

public theorem lcnf_int_conv_sound :
    ∀ xs m Q X, lcnfIntConvSpec xs m Q X → Func.wp rtR1Env lcnf_int_conv.body xs m Q X :=
  lcnf_int_conv_wp rtR1Env ((has_at rtR1Env_sat 2 rfl).of_le lcnfNatAllocSpec_le_full)
    (has_at rtR1Env_sat 3 rfl) (has_at rtR1Env_sat 4 rfl) (has_at rtR1Env_sat 8 rfl)
    (has_at rtR1Env_sat 9 rfl) (has_at rtR1Env_sat 10 rfl) (has_at rtR1Env_sat 11 rfl)
    (has_at rtR1Env_sat 13 rfl) (has_at rtR1Env_sat 17 rfl)

public theorem lcnf_int_addsub_cmp_sound :
    ∀ xs m Q X, lcnfIntAddSubCmpSpec xs m Q X →
      Func.wp rtR1Env lcnf_int_addsub_cmp.body xs m Q X :=
  lcnf_int_addsub_cmp_wp rtR1Env (has_at rtR1Env_sat 11 rfl)
    (has_at rtR1Env_sat 4 rfl) (has_at rtR1Env_sat 13 rfl)
    (has_at rtR1Env_sat 9 rfl) (has_at rtR1Env_sat 16 rfl) (has_at rtR1Env_sat 18 rfl)
    (has_at rtR1Env_sat 15 rfl)

public theorem lcnf_int_muldiv_sound :
    ∀ xs m Q X, lcnfIntMulDivSpec xs m Q X →
      Func.wp rtR1Env lcnf_int_muldiv.body xs m Q X :=
  lcnf_int_muldiv_wp rtR1Env (has_at rtR1Env_sat 11 rfl) (has_at rtR1Env_sat 4 rfl)
    (has_at rtR1Env_sat 13 rfl) (has_at rtR1Env_sat 9 rfl) (has_at rtR1Env_sat 20 rfl)
    (has_at rtR1Env_sat 15 rfl) (has_at rtR1Env_sat 6 rfl) (has_at rtR1Env_sat 24 rfl)
    (has_at rtR1Env_sat 5 rfl) (has_at rtR1Env_sat 17 rfl) (has_at rtR1Env_sat 18 rfl)

/-- Closed R1 soundness theorem: `lcnf_int_op` satisfies `lcnfIntOpSpec` against `Int`. -/
public theorem lcnf_int_op_sound :
    ∀ xs m Q X, lcnfIntOpSpec xs m Q X → Func.wp rtR1Env lcnf_int_op.body xs m Q X :=
  lcnf_int_op_wp rtR1Env (has_at rtR1Env_sat 30 rfl)
    (has_at rtR1Env_sat 31 rfl) (has_at rtR1Env_sat 32 rfl)

/-- Concrete `Mem 64` NV: multi-limb `Nat` carry addition yields exact `[4, 4]`. -/
public theorem nv_bn_nat_add_carry :
    Func.wp rtR1Env lcnf_nat_slow.body
      (nvBnRtBase, 1#64, nvBnAddrNatA, nvBnAddrNatB, ()) nvBnMem
      (fun r m' =>
        ∃ st' scrLimbs' objs' obj,
          (r.1 &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = r.1 ∧
          obj.tag = mpzTag ∧ obj.other = 0 ∧ obj.arrSize = 2 ∧
          obj.limbs = [4#64, 4#64] ∧
          (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m')
      (fun _ _ _ _ => False) :=
  nv_bn_nat_add_carry_of lcnf_nat_slow_sound

/-- Concrete `Mem 64` NV: 2×2-limb `Nat` multiplication yields `[0xfffffffffffffffb, 13, 3]`. -/
public theorem nv_bn_nat_mul_2x2 :
    Func.wp rtR1Env lcnf_nat_slow.body
      (nvBnRtBase, 3#64, nvBnAddrNatA, nvBnAddrNatB, ()) nvBnMem
      (fun r m' =>
        ∃ st' scrLimbs' objs' obj,
          (r.1 &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = r.1 ∧
          obj.tag = mpzTag ∧ obj.other = 0 ∧ obj.arrSize = 3 ∧
          obj.limbs = [0xfffffffffffffffb#64, 13#64, 3#64] ∧
          (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m')
      (fun _ _ _ _ => False) :=
  nv_bn_nat_mul_2x2_of lcnf_nat_slow_sound

/-- Concrete `Mem 64` NV: opposite-sign `Int` addition yields `[0xfffffffffffffffa, 1]`. -/
public theorem nv_bn_int_add_opp_sign :
    Func.wp rtR1Env lcnf_int_op.body
      (nvBnRtBase, 4#64, nvBnAddrIntNegA, nvBnAddrIntPosB, ()) nvBnMem
      (fun r m' =>
        ∃ st' scrLimbs' objs' obj,
          (r.1 &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = r.1 ∧
          obj.tag = mpzTag ∧ obj.other = 1 ∧ obj.arrSize = 2 ∧
          obj.limbs = [0xfffffffffffffffa#64, 1#64] ∧
          (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m')
      (fun _ _ _ _ => False) :=
  nv_bn_int_add_opp_sign_of lcnf_int_op_sound

/-- Concrete `Mem 64` NV: negative multi-limb `Int` ediv yields tagged `-5`. -/
public theorem nv_bn_int_ediv_neg :
    Func.wp rtR1Env lcnf_int_op.body
      (nvBnRtBase, 7#64, nvBnAddrIntNegA, nvBnAddrIntPosB, ()) nvBnMem
      (fun r m' =>
        r.1 = BitVec.ofInt 64 (-5) ∧
        ∃ st' scrLimbs' objs',
          (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m')
      (fun _ _ _ _ => False) :=
  nv_bn_int_ediv_neg_of lcnf_int_op_sound

/-- Concrete `Mem 64` NV: negative multi-limb `Int` emod yields `33#64`. -/
public theorem nv_bn_int_emod_neg :
    Func.wp rtR1Env lcnf_int_op.body
      (nvBnRtBase, 8#64, nvBnAddrIntNegA, nvBnAddrIntPosB, ()) nvBnMem
      (fun r m' =>
        r.1 = 33#64 ∧
        ∃ st' scrLimbs' objs',
          (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m')
      (fun _ _ _ _ => False) :=
  nv_bn_int_emod_neg_of lcnf_int_op_sound

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

namespace LeanQbe.T.LeanLCNF

export LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum (
  ptr_add_nat_bn bv64_and1_eq_zero_of_mod8 bv64_add_mul8_eq array64_split2 array64_split3
  array64_join3 zeroPrefix_set lcnfObjMem_mpz_eq region_to_mpz_parts bv64_ofNat_small_enc
  array64_append array64_split4 array64_join4 allFns_of_mem
  rtR1Mod_tableImpl rtR1Mod_moduleOk
  lcnf_nat_alloc_sound lcnf_nat_slow_sound lcnf_int_op_sound
  nv_bn_nat_add_carry nv_bn_nat_mul_2x2 nv_bn_int_add_opp_sign nv_bn_int_ediv_neg
  nv_bn_int_emod_neg)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  nvBnRtBase nvBnWorkCap nvBnRem nvBnScrCap nvBnScr nvBnScrLimbs
  nvBnAddrNatA nvBnAddrNatB nvBnAddrIntNegA nvBnAddrIntPosB nvBnRtState
  nvValNatA nvValNatB nvBnNatA nvBnNatB nvBnIntNegA nvBnIntPosB nvBnObjs
  nvBnHdrWords nvBnRtBytes nvBnObjBytes nvBnHeapBytes nvBnMem nvBnMem_ok
  nvBnNatA_rep nvBnNatB_rep)

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T

public theorem has_lcnf_nat_alloc_full {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_alloc" lcnfNatAllocFullSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 2) rfl) rfl

public theorem has_lcnf_nat_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec :=
  (has_lcnf_nat_alloc_full h).of_le Proofs.BigNum.lcnfNatAllocSpec_le_full

public theorem has_bn_dec_nat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_dec_nat" bnDecNatSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 3) rfl) rfl

public theorem has_bn_require_scratch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_require_scratch" bnRequireScratchSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 4) rfl) rfl

public theorem has_bn_trim {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_trim" bnTrimSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 5) rfl) rfl

public theorem has_bn_copy {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_copy" bnCopySpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 6) rfl) rfl

public theorem has_bn_nat_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_len" bnNatLenSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 10) rfl) rfl

public theorem has_bn_load_nat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_load_nat" bnLoadNatSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 12) rfl) rfl

public theorem has_bn_add {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_add" bnAddSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 16) rfl) rfl

public theorem has_bn_mul {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_mul" bnMulSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 20) rfl) rfl

public theorem has_bn_divmod {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_divmod" bnDivModSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 24) rfl) rfl

public theorem has_bn_nat_pow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_pow" bnNatPowSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 25) rfl) rfl

public theorem has_bn_nat_gcd {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_gcd" bnNatGcdSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 26) rfl) rfl

public theorem has_lcnf_nat_arith {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_arith" lcnfNatArithSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 27) rfl) rfl

public theorem has_lcnf_nat_bits {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_bits" lcnfNatBitsSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 28) rfl) rfl

public theorem has_lcnf_nat_slow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_slow" lcnfNatSlowSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 29) rfl) rfl

public theorem has_lcnf_int_conv {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_conv" lcnfIntConvSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 30) rfl) rfl

public theorem has_lcnf_int_addsub_cmp {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_addsub_cmp" lcnfIntAddSubCmpSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 31) rfl) rfl

public theorem has_lcnf_int_muldiv {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_muldiv" lcnfIntMulDivSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 32) rfl) rfl

public theorem has_lcnf_int_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_op" lcnfIntOpSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 33) rfl) rfl

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
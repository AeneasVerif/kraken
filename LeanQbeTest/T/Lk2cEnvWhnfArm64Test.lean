/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Std.BigNum.Src.BigInt
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.Examples.LeanKernel.Env.Decl
import LeanQbe.T.Examples.LeanKernel.Env.Environment
import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
import LeanQbe.T.Examples.LeanKernel.Env.Spec
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore

/-!
# End-to-End AAPCS64 AArch64 `byteSem` Native Realization for `LK-2c` (`Lk2cEnvWhnfArm64Test`)

Strictly arch-isolated leaf test (`0` x86-64 / `Kraken.X64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`):
1. Certifies the `15`-fn `lk2cDeclHintsNativeMod` (`ReducibilityHints` compare/lt/height +
   `ConstantInfo` hints/is_partial/has_value + `Declaration` quot/is_unsafe_induct +
   driver `lk2c_decl_hints_native`).
2. Certifies the `15`-fn `lk2cEnvWhnfNativeMod` (`lk_expr_is_ground`, `lk_is_prop_sort`,
   `lk_env_{init,mark_quot_init,is_quot_init,trust_level}`, `lk_whnf_ctx_init`,
   `lk_whnf_cache_lookup` miss & ground hit + driver `lk2c_env_whnf_native`).
3. Builds closed, host-free AAPCS64 AArch64 `byteSem` `Realization`s and proves `end_to_end`,
   `consistent`, `exists_run` plus `#assert_std3` axiom hygiene checks.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk2cEnvWhnfArm64Test

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 x86-64 / Kraken.X64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "Lk2cEnvWhnfArm64Test leaked Amd64 imports: {x64.toList}"

/-! ## 1. Verified C0 Native Entry Drivers Over `LK-2c` Env/Decl/Whnf -/

c0_decl! (wf := true) lk2cNatDrv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_hash_map.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"
#include \"lk_whnf.h\"

extern u32 lk_rh_get_height(u64 h);
extern u32 lk_rh_compare(u64 h1, u64 h2);
extern u32 lk_rh_lt(u64 h1, u64 h2);
extern u64 lk_cinfo_hints(u64 ci);
extern u32 lk_cinfo_is_partial(u64 ci);
extern u32 lk_cinfo_has_value(u64 ci, u32 allow_opaque);
extern u64 lk_decl_quot(void);
extern u32 lk_decl_is_unsafe_induct(u64 d);
extern u32 lk_expr_is_ground(u64 e);
extern u32 lk_is_prop_sort(u64 e);
extern void lk_env_init(LkEnv *env, u32 trust_level);
extern void lk_env_mark_quot_init(LkEnv *env);
extern u32 lk_env_is_quot_init(LkEnv *env);
extern u32 lk_env_trust_level(LkEnv *env);
extern void lk_whnf_ctx_init(LkWhnfCtx *ctx, LkEnv *env, u64 fuel);
extern u64 lk_whnf_cache_lookup(LkWhnfCache *c, u64 key);

u64 lk2c_decl_hints_native(u64 arena) {
  u64 pH7 = arena + 16ULL + (arena & 1ULL);
  u64 pH3 = arena + 48ULL + (arena & 1ULL);
  u64 pDV = arena + 80ULL + (arena & 1ULL);
  u64 pCI = arena + 144ULL + (arena & 1ULL);
  u64 pID = arena + 176ULL + (arena & 1ULL);
  *(u64 *)pH7 = 1ULL | (16ULL << 32ULL) | (2ULL << 56ULL);
  *(u32 *)(pH7 + 8ULL) = 7u;
  *(u64 *)pH3 = 1ULL | (16ULL << 32ULL) | (2ULL << 56ULL);
  *(u32 *)(pH3 + 8ULL) = 3u;
  *(u64 *)pDV = 1ULL | (48ULL << 32ULL) | (4ULL << 48ULL);
  *(u64 *)(pDV + 24ULL) = pH7;
  *(u8 *)(pDV + 40ULL) = (u8)2u;
  *(u64 *)pCI = 1ULL | (16ULL << 32ULL) | (1ULL << 48ULL) | (1ULL << 56ULL);
  *(u64 *)(pCI + 8ULL) = pDV;
  *(u64 *)pID = 1ULL | (40ULL << 32ULL) | (3ULL << 48ULL) | (6ULL << 56ULL);
  *(u8 *)(pID + 32ULL) = (u8)1u;
  u64 cmp = (u64)lk_rh_compare(pH7, pH3);
  u64 lt = (u64)lk_rh_lt(pH7, pH3);
  u64 hp = lk_cinfo_hints(pCI);
  u64 hh = (u64)lk_rh_get_height(hp);
  u64 isp = (u64)lk_cinfo_is_partial(pCI);
  u64 hv = (u64)lk_cinfo_has_value(pCI, 0u);
  u64 qd = lk_decl_quot();
  u64 ui = (u64)lk_decl_is_unsafe_induct(pID);
  return cmp | (lt << 4ULL) | (hh << 8ULL) | (isp << 16ULL) |
         (hv << 20ULL) | (qd << 24ULL) | (ui << 32ULL);
}

u64 lk2c_env_whnf_native(u64 arena) {
  u64 pS = arena + 16ULL + (arena & 1ULL);
  LkEnv *env = (LkEnv *)(arena + 48ULL);
  LkWhnfCtx *ctx = (LkWhnfCtx *)(arena + 112ULL);
  LkWhnfCacheEntry *ents = (LkWhnfCacheEntry *)(arena + 208ULL);
  *(u64 *)pS = 1ULL | (24ULL << 32ULL) | (1ULL << 48ULL) | (3ULL << 56ULL);
  *(u64 *)(pS + 8ULL) = 1ULL;
  *(u64 *)(pS + 16ULL) = 0x12345678ULL;
  u64 gr = (u64)lk_expr_is_ground(pS);
  u64 pr = (u64)lk_is_prop_sort(pS);
  lk_env_init(env, 2u);
  lk_env_mark_quot_init(env);
  u64 qi = (u64)lk_env_is_quot_init(env);
  u64 tl = (u64)lk_env_trust_level(env);
  lk_whnf_ctx_init(ctx, env, 1000ULL);
  u64 miss = lk_whnf_cache_lookup(&ctx->whnf_cache, pS);
  ents[0ULL].key = pS;
  ents[0ULL].val = 0x2000ULL;
  ents[0ULL].state = 1ULL;
  ctx->whnf_cache.entries = ents;
  ctx->whnf_cache.cap = 1ULL;
  ctx->whnf_cache.len = 1ULL;
  u64 hit = lk_whnf_cache_lookup(&ctx->whnf_cache, pS);
  return hit | gr | (pr << 1ULL) | (qi << 2ULL) | (tl << 3ULL) | (miss << 8ULL);
}
"

private def lk2cDeclHintsNativeFns : List Fn :=
  [ lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_ctor_get_uint32
  , lk_rh_get_height, lk_rh_compare, lk_rh_lt
  , lk_defn_val_hints, lk_defn_val_safety
  , lk_cinfo_hints, lk_cinfo_is_partial, lk_cinfo_has_value
  , lk_decl_quot, lk_decl_is_unsafe_induct
  , lk2c_decl_hints_native ]

private def lk2cDeclHintsNativeMod : LeanQbe.T.Module :=
  { fns := lk2cDeclHintsNativeFns, externs := [], exits := [] }

private def lk2cEnvWhnfNativeFns : List Fn :=
  [ lk_obj_tag, lk_ctor_get, lk_expr_data, lk_hash_u64
  , lk_env_init, lk_env_mark_quot_init, lk_env_is_quot_init, lk_env_trust_level
  , lk_expr_is_ground, lk_is_prop_sort, lk_whnf_cache_init, lk_pset_init
  , lk_whnf_ctx_init, lk_whnf_cache_lookup
  , lk2c_env_whnf_native ]

private def lk2cEnvWhnfNativeMod : LeanQbe.T.Module :=
  { fns := lk2cEnvWhnfNativeFns, externs := [], exits := [] }

#guard lk2cDeclHintsNativeMod.fns.length == 15
#guard lk2cDeclHintsNativeMod.checkAcyclic == true
#guard lk2cEnvWhnfNativeMod.fns.length == 15
#guard lk2cEnvWhnfNativeMod.checkAcyclic == true

/-! ## 2. FrameCalc WP Proofs, `ModuleOk`, & `QbeUnit` (`<= std3`) -/

private def declHintsDrvSpec : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      arena.toNat + 256 < 2 ^ 64 ∧
      (region arena 256 ⋆ R) m ∧
      ∀ m', Q (0x109110710#64, ()) m'

private def envWhnfDrvSpec : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      arena.toNat + 256 < 2 ^ 64 ∧
      (region arena 256 ⋆ R) m ∧
      ∀ m', Q (0x2017#64, ()) m'

private theorem declHintsDrvSpec_xfree : declHintsDrvSpec.XFree := by xfree
private theorem envWhnfDrvSpec_xfree : envWhnfDrvSpec.XFree := by xfree

private def lk2cDeclHintsNativeSpecs : List SpecEntry :=
  [ ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_ctor_get_uint8", [i64, i32], [i32], lkCtorGetU8Spec, false⟩
  , ⟨"lk_ctor_get_uint32", [i64, i32], [i32], lkCtorGetU32Spec, false⟩
  , ⟨"lk_rh_get_height", [i64], [i32], lkRhGetHeightSpec, false⟩
  , ⟨"lk_rh_compare", [i64, i64], [i32], lkRhCompareSpec, false⟩
  , ⟨"lk_rh_lt", [i64, i64], [i32], lkRhLtSpec, false⟩
  , ⟨"lk_defn_val_hints", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_defn_val_safety", [i64], [i32], lkScalarU8GetSpec 32, false⟩
  , ⟨"lk_cinfo_hints", [i64], [i64], lkCinfoHintsSpec, false⟩
  , ⟨"lk_cinfo_is_partial", [i64], [i32], lkCinfoIsPartialSpec, false⟩
  , ⟨"lk_cinfo_has_value", [i64, i32], [i32], lkCinfoHasValueSpec, false⟩
  , ⟨"lk_decl_quot", [], [i64], lkDeclQuotSpec, false⟩
  , ⟨"lk_decl_is_unsafe_induct", [i64], [i32], lkDeclIsUnsafeInductSpec, false⟩
  , ⟨"lk2c_decl_hints_native", [i64], [i64], declHintsDrvSpec, false⟩ ]

private def lk2cEnvWhnfNativeSpecs : List SpecEntry :=
  [ ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_expr_data", [i64], [i64], lkExprDataSpec, false⟩
  , ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_env_init", [i64, i32], [], lkEnvInitSpec, false⟩
  , ⟨"lk_env_mark_quot_init", [i64], [], lkEnvMarkQuotInitSpec, false⟩
  , ⟨"lk_env_is_quot_init", [i64], [i32], lkEnvIsQuotInitSpec, false⟩
  , ⟨"lk_env_trust_level", [i64], [i32], lkEnvTrustLevelSpec, false⟩
  , ⟨"lk_expr_is_ground", [i64], [i32], lkExprIsGroundSpec, false⟩
  , ⟨"lk_is_prop_sort", [i64], [i32], lkIsPropSortSpec, false⟩
  , ⟨"lk_whnf_cache_init", [i64], [], lkWhnfCacheInitSpec, false⟩
  , ⟨"lk_pset_init", [i64], [], lkPsetInitSpec, false⟩
  , ⟨"lk_whnf_ctx_init", [i64, i64, i64], [], lkWhnfCtxInitSpec, false⟩
  , ⟨"lk_whnf_cache_lookup", [i64, i64], [i64], lkWhnfCacheLookupSpec, false⟩
  , ⟨"lk2c_env_whnf_native", [i64], [i64], envWhnfDrvSpec, false⟩ ]

private abbrev lk2cDeclHintsNativeEnv : Env := Env.ofTable lk2cDeclHintsNativeSpecs
private abbrev lk2cEnvWhnfNativeEnv : Env := Env.ofTable lk2cEnvWhnfNativeSpecs

private theorem region_split_at' {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  (region_merge_eq rfl hfit).symm

private theorem region_to_aligned {arena off : BitVec 64} {n : Nat} {m : Mem 64}
    (hfit : n + 1 ≤ 2 ^ 64) (hm : region (arena + off) (n + 1) m) :
    ∃ (Ppad : Mem 64 → Prop), (region (arena + off + (arena &&& 1#64)) n ⋆ Ppad) m := by
  have hand_cases : (arena &&& 1#64) = 0#64 ∨ (arena &&& 1#64) = 1#64 := by
    have hlt : (arena &&& 1#64).toNat < 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hc : (arena &&& 1#64).toNat = 0 ∨ (arena &&& 1#64).toNat = 1 := by omega
    rcases hc with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  rcases hand_cases with h0 | h1
  · rw [h0, BitVec.add_zero]
    rw [region_split_at' (n1 := n) (n2 := 1) hfit] at hm
    exact ⟨region (arena + off + BitVec.ofNat 64 n) 1, hm⟩
  · rw [h1]
    have hsp : region (arena + off) (n + 1) =
        (region (arena + off) 1 ⋆ region (arena + off + 1#64) n) :=
      (region_merge_eq (by omega) hfit).symm
    rw [hsp] at hm
    exact ⟨region (arena + off) 1, sep_cast hm (by ac_rfl)⟩

private theorem aligned_nskip (arena off : BitVec 64)
    (hoff_pos : 0 < off.toNat) (hoff_even : off.toNat % 2 = 0)
    (hfit : arena.toNat + off.toNat + 1 < 2 ^ 64) :
    let p := arena + off + (arena &&& 1#64)
    p ≠ 0#64 ∧ isTaggedScalar p = false := by
  dsimp only
  have hpar : arena.toNat % 2 = (arena &&& 1#64).toNat := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hp_toNat : (arena + off + (arena &&& 1#64)).toNat =
      arena.toNat + off.toNat + (arena &&& 1#64).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hp_even : ((arena + off + (arena &&& 1#64)) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hp_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl]
    omega
  have hp_ne0 : arena + off + (arena &&& 1#64) ≠ 0#64 := by
    intro hz
    have h1 := congrArg BitVec.toNat hz
    rw [hp_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
    omega
  refine ⟨hp_ne0, ?_⟩
  simp only [isTaggedScalar, hp_even]; decide

private theorem add_ne_zero_of_fit (arena off : BitVec 64)
    (hpos : 0 < off.toNat) (hfit : arena.toNat + off.toNat < 2 ^ 64) :
    arena + off ≠ 0#64 := by
  intro hz
  have h1 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
  omega

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem peel_cell64 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ v, (cell64 a v ⋆ R) m :=
  sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) h)

private theorem peel_cell64_r {a : BitVec 64} {L R : Mem 64 → Prop} {m : Mem 64}
    (h : (L ⋆ (region a 8 ⋆ R)) m) : ∃ v, ((L ⋆ cell64 a v) ⋆ R) m := by
  obtain ⟨v, hv⟩ := peel_cell64 (sep_cast h (by ac_rfl) : (region a 8 ⋆ (L ⋆ R)) m)
  exact ⟨v, sep_cast hv (by ac_rfl)⟩

private theorem peel_cell32_r {a : BitVec 64} {L R : Mem 64 → Prop} {m : Mem 64}
    (h : (L ⋆ (region a 4 ⋆ R)) m) : ∃ v, ((L ⋆ cell (t := i32) a v) ⋆ R) m := by
  obtain ⟨v, hv⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast h (by ac_rfl) : (region a 4 ⋆ (L ⋆ R)) m))
  exact ⟨v, sep_cast hv (by ac_rfl)⟩

private theorem peel_cell8_r {a : BitVec 64} {L R : Mem 64 → Prop} {m : Mem 64}
    (h : (L ⋆ (region a 1 ⋆ R)) m) : ∃ v, ((L ⋆ cell (t := i8) a v) ⋆ R) m := by
  obtain ⟨v, hv⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (sep_cast h (by ac_rfl) : (region a 1 ⋆ (L ⋆ R)) m))
  exact ⟨v, sep_cast hv (by ac_rfl)⟩

private theorem decl_hints_peel_arena (arena : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region arena 256 ⋆ R) m) :
    let pH7 := arena + 16#64 + (arena &&& 1#64)
    let pH3 := arena + 48#64 + (arena &&& 1#64)
    let pDV := arena + 80#64 + (arena &&& 1#64)
    let pCI := arena + 144#64 + (arena &&& 1#64)
    let pID := arena + 176#64 + (arena &&& 1#64)
    ∃ (FGaps : Mem 64 → Prop), ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11,
      (((((((((((cell64 pH7 v1 ⋆ cell (t := i32) (pH7 + 8#64) v2) ⋆ cell64 pH3 v3) ⋆
        cell (t := i32) (pH3 + 8#64) v4) ⋆ cell64 pDV v5) ⋆ cell64 (pDV + 24#64) v6) ⋆
        cell (t := i8) (pDV + 40#64) v7) ⋆ cell64 pCI v8) ⋆ cell64 (pCI + 8#64) v9) ⋆
        cell64 pID v10) ⋆ cell (t := i8) (pID + 32#64) v11) ⋆ FGaps) m := by
  dsimp only
  let pH7 : BitVec 64 := arena + 16#64 + (arena &&& 1#64)
  let pH3 : BitVec 64 := arena + 48#64 + (arena &&& 1#64)
  let pDV : BitVec 64 := arena + 80#64 + (arena &&& 1#64)
  let pCI : BitVec 64 := arena + 144#64 + (arena &&& 1#64)
  let pID : BitVec 64 := arena + 176#64 + (arena &&& 1#64)
  have hm0 : (region arena 256 ⋆ R) m := hm
  rw [show (256 : Nat) = 16 + (17 + (15 + (17 + (15 + (49 + (15 + (17 + (15 + (41 + 39)))))))))
      from rfl] at hm0
  rw [region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide)] at hm0
  rw [show arena + 16#64 + 17#64 = arena + 33#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 33#64 + 15#64 = arena + 48#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 48#64 + 17#64 = arena + 65#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 65#64 + 15#64 = arena + 80#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 80#64 + 49#64 = arena + 129#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 129#64 + 15#64 = arena + 144#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 144#64 + 17#64 = arena + 161#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 161#64 + 15#64 = arena + 176#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 176#64 + 41#64 = arena + 217#64 by rw [BitVec.add_assoc]; rfl] at hm0
  let FBg := region arena 16 ⋆ region (arena + 33#64) 15 ⋆ region (arena + 65#64) 15 ⋆
    region (arena + 129#64) 15 ⋆ region (arena + 161#64) 15 ⋆ region (arena + 217#64) 39 ⋆ R
  obtain ⟨P1, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_aligned (n := 16) (by decide) hx)
    (by dsimp only [FBg]; framecalc using hm0 :
      (region (arena + 16#64) 17 ⋆ (region (arena + 48#64) 17 ⋆ region (arena + 80#64) 49 ⋆
        region (arena + 144#64) 17 ⋆ region (arena + 176#64) 41 ⋆ FBg)) m))
  change ((region pH7 16 ⋆ P1) ⋆ _) m at hm1
  obtain ⟨P2, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_aligned (n := 16) (by decide) hx)
    (by framecalc using hm1 :
      (region (arena + 48#64) 17 ⋆ (region pH7 16 ⋆ P1 ⋆ region (arena + 80#64) 49 ⋆
        region (arena + 144#64) 17 ⋆ region (arena + 176#64) 41 ⋆ FBg)) m))
  change ((region pH3 16 ⋆ P2) ⋆ _) m at hm2
  obtain ⟨P3, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_aligned (n := 48) (by decide) hx)
    (by framecalc using hm2 :
      (region (arena + 80#64) 49 ⋆ (region pH7 16 ⋆ region pH3 16 ⋆ P2 ⋆ P1 ⋆
        region (arena + 144#64) 17 ⋆ region (arena + 176#64) 41 ⋆ FBg)) m))
  change ((region pDV 48 ⋆ P3) ⋆ _) m at hm3
  obtain ⟨P4, hm4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_aligned (n := 16) (by decide) hx)
    (by framecalc using hm3 :
      (region (arena + 144#64) 17 ⋆ (region pH7 16 ⋆ region pH3 16 ⋆ region pDV 48 ⋆
        P3 ⋆ P2 ⋆ P1 ⋆ region (arena + 176#64) 41 ⋆ FBg)) m))
  change ((region pCI 16 ⋆ P4) ⋆ _) m at hm4
  obtain ⟨P5, hm5⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_aligned (n := 40) (by decide) hx)
    (by framecalc using hm4 :
      (region (arena + 176#64) 41 ⋆ (region pH7 16 ⋆ region pH3 16 ⋆ region pDV 48 ⋆
        region pCI 16 ⋆ P4 ⋆ P3 ⋆ P2 ⋆ P1 ⋆ FBg)) m))
  change ((region pID 40 ⋆ P5) ⋆ _) m at hm5
  have hcH7 : region pH7 16 =
      (region pH7 8 ⋆ region (pH7 + 8#64) 4 ⋆ region (pH7 + 12#64) 4) := by
    rw [show (16 : Nat) = 8 + (4 + 4) from rfl,
      region_split_at' (by decide), region_split_at' (by decide),
      show pH7 + 8#64 + 4#64 = pH7 + 12#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hcH3 : region pH3 16 =
      (region pH3 8 ⋆ region (pH3 + 8#64) 4 ⋆ region (pH3 + 12#64) 4) := by
    rw [show (16 : Nat) = 8 + (4 + 4) from rfl,
      region_split_at' (by decide), region_split_at' (by decide),
      show pH3 + 8#64 + 4#64 = pH3 + 12#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hcDV : region pDV 48 =
      (region pDV 8 ⋆ region (pDV + 8#64) 16 ⋆ region (pDV + 24#64) 8 ⋆
       region (pDV + 32#64) 8 ⋆ region (pDV + 40#64) 1 ⋆ region (pDV + 41#64) 7) := by
    rw [show (48 : Nat) = 8 + (16 + (8 + (8 + (1 + 7)))) from rfl,
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide),
      show pDV + 8#64 + 16#64 = pDV + 24#64 by rw [BitVec.add_assoc]; rfl,
      show pDV + 24#64 + 8#64 = pDV + 32#64 by rw [BitVec.add_assoc]; rfl,
      show pDV + 32#64 + 8#64 = pDV + 40#64 by rw [BitVec.add_assoc]; rfl,
      show pDV + 40#64 + 1#64 = pDV + 41#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hcCI : region pCI 16 = (region pCI 8 ⋆ region (pCI + 8#64) 8) :=
    region_split_at' (n1 := 8) (n2 := 8) (by decide)
  have hcID : region pID 40 =
      (region pID 8 ⋆ region (pID + 8#64) 24 ⋆ region (pID + 32#64) 1 ⋆
       region (pID + 33#64) 7) := by
    rw [show (40 : Nat) = 8 + (24 + (1 + 7)) from rfl,
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      show pID + 8#64 + 24#64 = pID + 32#64 by rw [BitVec.add_assoc]; rfl,
      show pID + 32#64 + 1#64 = pID + 33#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  rw [hcH7, hcH3, hcDV, hcCI, hcID] at hm5
  let FGaps := region (pH7 + 12#64) 4 ⋆ region (pH3 + 12#64) 4 ⋆ region (pDV + 8#64) 16 ⋆
    region (pDV + 32#64) 8 ⋆ region (pDV + 41#64) 7 ⋆ region (pID + 8#64) 24 ⋆
    region (pID + 33#64) 7 ⋆ P5 ⋆ P4 ⋆ P3 ⋆ P2 ⋆ P1 ⋆ FBg
  have hm5' : (region pH7 8 ⋆ (region (pH7 + 8#64) 4 ⋆ (region pH3 8 ⋆ (region (pH3 + 8#64) 4 ⋆
      (region pDV 8 ⋆ (region (pDV + 24#64) 8 ⋆ (region (pDV + 40#64) 1 ⋆
      (region pCI 8 ⋆ (region (pCI + 8#64) 8 ⋆ (region pID 8 ⋆
      (region (pID + 32#64) 1 ⋆ FGaps))))))))))) m := by
    dsimp only [FGaps]; framecalc using hm5
  obtain ⟨v1, hc1⟩ := peel_cell64 hm5'
  obtain ⟨v2, hc2⟩ := peel_cell32_r hc1
  obtain ⟨v3, hc3⟩ := peel_cell64_r hc2
  obtain ⟨v4, hc4⟩ := peel_cell32_r hc3
  obtain ⟨v5, hc5⟩ := peel_cell64_r hc4
  obtain ⟨v6, hc6⟩ := peel_cell64_r hc5
  obtain ⟨v7, hc7⟩ := peel_cell8_r hc6
  obtain ⟨v8, hc8⟩ := peel_cell64_r hc7
  obtain ⟨v9, hc9⟩ := peel_cell64_r hc8
  obtain ⟨v10, hc10⟩ := peel_cell64_r hc9
  obtain ⟨v11, hc11⟩ := peel_cell8_r hc10
  exact ⟨FGaps, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, hc11⟩

private theorem decl_hints_read_facts (pH7 pH3 pDV pCI pID : BitVec 64)
    (hH7_ns : isTaggedScalar pH7 = false) (hH3_ns : isTaggedScalar pH3 = false)
    {FGaps : Mem 64 → Prop} {mS : Mem 64}
    (hmS' : (LeanObjHdr.bytesRep.atPtr pH7 (lkMkCtorHdr 2 0 4) ⋆
             cell (t := i32) (pH7 + 8#64) 7#32 ⋆
             LeanObjHdr.bytesRep.atPtr pH3 (lkMkCtorHdr 2 0 4) ⋆
             cell (t := i32) (pH3 + 8#64) 3#32 ⋆
             cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆
             cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
             LeanObjHdr.bytesRep.atPtr pCI (lkMkCtorHdr 1 1 0) ⋆ cell64 (pCI + 8#64) pDV ⋆
             LeanObjHdr.bytesRep.atPtr pID (lkMkCtorHdr 6 3 1) ⋆
             cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps) mS) :
    lkRhValAt pH7 (.regularHint 7#32) mS ∧
    lkRhValAt pH3 (.regularHint 3#32) mS ∧
    (∃ F, (LeanObjHdr.bytesRep.atPtr pH7 (lkMkCtorHdr 2 0 4) ⋆
           cell (t := i32) (pH7 + 8#64) 7#32 ⋆ F) mS) ∧
    (∃ F, (LeanObjHdr.bytesRep.atPtr pCI (lkMkCtorHdr 1 1 0) ⋆ F) mS) ∧
    (∃ F, (cell64 (pCI + 8#64) pDV ⋆ F) mS) ∧
    (∃ F, (cell64 (pDV + 24#64) pH7 ⋆ F) mS) ∧
    (∃ F, (cell (t := i8) (pDV + 40#64) 2#8 ⋆ F) mS) ∧
    (∃ F, (LeanObjHdr.bytesRep.atPtr pID (lkMkCtorHdr 6 3 1) ⋆ F) mS) ∧
    (∃ F, (cell (t := i8) (pID + 32#64) 1#8 ⋆ F) mS) := by
  let hdrRH : LeanObjHdr := lkMkCtorHdr 2 0 4
  let hdrCI : LeanObjHdr := lkMkCtorHdr 1 1 0
  let hdrID : LeanObjHdr := lkMkCtorHdr 6 3 1
  have hmH7 : (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
      (LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
       cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆ cell64 (pDV + 24#64) pH7 ⋆
       cell (t := i8) (pDV + 40#64) 2#8 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
       cell64 (pCI + 8#64) pDV ⋆ LeanObjHdr.bytesRep.atPtr pID hdrID ⋆
       cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps)) mS := by sep_ac hmS'
  have hmH3 : (LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
      (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
       cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆ cell64 (pDV + 24#64) pH7 ⋆
       cell (t := i8) (pDV + 40#64) 2#8 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
       cell64 (pCI + 8#64) pDV ⋆ LeanObjHdr.bytesRep.atPtr pID hdrID ⋆
       cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps)) mS := by sep_ac hmS'
  have hmCi : (LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
      (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
       LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
       cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆ cell64 (pDV + 24#64) pH7 ⋆
       cell (t := i8) (pDV + 40#64) 2#8 ⋆ cell64 (pCI + 8#64) pDV ⋆
       LeanObjHdr.bytesRep.atPtr pID hdrID ⋆ cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps)) mS := by
    sep_ac hmS'
  have hmCiV : (cell64 (pCI + 8#64) pDV ⋆
      (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
       LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
       cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆ cell64 (pDV + 24#64) pH7 ⋆
       cell (t := i8) (pDV + 40#64) 2#8 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
       LeanObjHdr.bytesRep.atPtr pID hdrID ⋆ cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps)) mS := by
    sep_ac hmS'
  have hmDvH : (cell64 (pDV + 24#64) pH7 ⋆
      (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
       LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
       cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆
       cell (t := i8) (pDV + 40#64) 2#8 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
       cell64 (pCI + 8#64) pDV ⋆ LeanObjHdr.bytesRep.atPtr pID hdrID ⋆
       cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps)) mS := by sep_ac hmS'
  have hmDvS : (cell (t := i8) (pDV + 40#64) 2#8 ⋆
      (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
       LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
       cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆ cell64 (pDV + 24#64) pH7 ⋆
       LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ cell64 (pCI + 8#64) pDV ⋆
       LeanObjHdr.bytesRep.atPtr pID hdrID ⋆ cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps)) mS := by
    sep_ac hmS'
  have hmId : (LeanObjHdr.bytesRep.atPtr pID hdrID ⋆
      (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
       LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
       cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆ cell64 (pDV + 24#64) pH7 ⋆
       cell (t := i8) (pDV + 40#64) 2#8 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
       cell64 (pCI + 8#64) pDV ⋆ cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps)) mS := by sep_ac hmS'
  have hmIdU : (cell (t := i8) (pID + 32#64) 1#8 ⋆
      (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
       LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
       cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆ cell64 (pDV + 24#64) pH7 ⋆
       cell (t := i8) (pDV + 40#64) 2#8 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
       cell64 (pCI + 8#64) pDV ⋆ LeanObjHdr.bytesRep.atPtr pID hdrID ⋆ FGaps)) mS := by sep_ac hmS'
  exact ⟨⟨hH7_ns, hdrRH, _, rfl, hmH7⟩, ⟨hH3_ns, hdrRH, _, rfl, hmH3⟩, ⟨_, hmH7⟩,
    ⟨_, hmCi⟩, ⟨_, hmCiV⟩, ⟨_, hmDvH⟩, ⟨_, hmDvS⟩, ⟨_, hmId⟩, ⟨_, hmIdU⟩⟩

private theorem lk2c_decl_hints_native_wp (Γ : Env)
    (hRhH : Γ.Has "lk_rh_get_height" lkRhGetHeightSpec)
    (hRhCmp : Γ.Has "lk_rh_compare" lkRhCompareSpec)
    (hRhLt : Γ.Has "lk_rh_lt" lkRhLtSpec)
    (hCiH : Γ.Has "lk_cinfo_hints" lkCinfoHintsSpec)
    (hCiP : Γ.Has "lk_cinfo_is_partial" lkCinfoIsPartialSpec)
    (hCiV : Γ.Has "lk_cinfo_has_value" lkCinfoHasValueSpec)
    (hDQ : Γ.Has "lk_decl_quot" lkDeclQuotSpec)
    (hDUI : Γ.Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec) :
    ∀ xs m Q X, declHintsDrvSpec xs m Q X →
      Func.wp Γ lk2c_decl_hints_native.body xs m Q X := by
  dsimp [lk2c_decl_hints_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  let pH7 : BitVec 64 := arena + 16#64 + (arena &&& 1#64)
  let pH3 : BitVec 64 := arena + 48#64 + (arena &&& 1#64)
  let pDV : BitVec 64 := arena + 80#64 + (arena &&& 1#64)
  let pCI : BitVec 64 := arena + 144#64 + (arena &&& 1#64)
  let pID : BitVec 64 := arena + 176#64 + (arena &&& 1#64)
  have ⟨_, hH7_ns⟩ := aligned_nskip arena 16#64 (by decide) (by decide)
    (by show arena.toNat + 16 + 1 < 2 ^ 64; omega)
  have ⟨_, hH3_ns⟩ := aligned_nskip arena 48#64 (by decide) (by decide)
    (by show arena.toNat + 48 + 1 < 2 ^ 64; omega)
  have ⟨_, hCI_ns⟩ := aligned_nskip arena 144#64 (by decide) (by decide)
    (by show arena.toNat + 144 + 1 < 2 ^ 64; omega)
  have ⟨_, hID_ns⟩ := aligned_nskip arena 176#64 (by decide) (by decide)
    (by show arena.toNat + 176 + 1 < 2 ^ 64; omega)
  obtain ⟨FGaps, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, hc11⟩ :=
    decl_hints_peel_arena arena hm
  clear hm R hfit
  have hHdrRH : (1#64 ||| (16#64 <<< 32) ||| (2#64 <<< 56)) = (lkMkCtorHdr 2 0 4).toWord := by
    decide
  have hHdrCI : (1#64 ||| (16#64 <<< 32) ||| (1#64 <<< 48) ||| (1#64 <<< 56)) =
      (lkMkCtorHdr 1 1 0).toWord := by decide
  have hHdrID : (1#64 ||| (40#64 <<< 32) ||| (3#64 <<< 48) ||| (6#64 <<< 56)) =
      (lkMkCtorHdr 6 3 1).toWord := by decide
  let hdrRH : LeanObjHdr := lkMkCtorHdr 2 0 4
  let hdrCI : LeanObjHdr := lkMkCtorHdr 1 1 0
  let hdrID : LeanObjHdr := lkMkCtorHdr 6 3 1
  unfold Func.wp lk2c_decl_hints_native_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i mS hmS
      have hmS' :
          (LeanObjHdr.bytesRep.atPtr pH7 (lkMkCtorHdr 2 0 4) ⋆
           cell (t := i32) (pH7 + 8#64) 7#32 ⋆
           LeanObjHdr.bytesRep.atPtr pH3 (lkMkCtorHdr 2 0 4) ⋆
           cell (t := i32) (pH3 + 8#64) 3#32 ⋆
           cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆
           cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
           LeanObjHdr.bytesRep.atPtr pCI (lkMkCtorHdr 1 1 0) ⋆ cell64 (pCI + 8#64) pDV ⋆
           LeanObjHdr.bytesRep.atPtr pID (lkMkCtorHdr 6 3 1) ⋆
           cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps) mS := by
        change (cell64 pH7 (lkMkCtorHdr 2 0 4).toWord ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
          cell64 pH3 (lkMkCtorHdr 2 0 4).toWord ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
          cell64 pDV (1#64 ||| (48#64 <<< 32) ||| (4#64 <<< 48)) ⋆
          cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
          cell64 pCI (lkMkCtorHdr 1 1 0).toWord ⋆ cell64 (pCI + 8#64) pDV ⋆
          cell64 pID (lkMkCtorHdr 6 3 1).toWord ⋆ cell (t := i8) (pID + 32#64) 1#8 ⋆ FGaps) mS
        rw [← hHdrRH, ← hHdrCI, ← hHdrID]; framecalc using hmS
      obtain ⟨hrH7, hrH3, ⟨FH7R, hmH7⟩, ⟨FCiR, hmCi⟩, ⟨FCiVR, hmCiV⟩, ⟨FDvHR, hmDvH⟩,
        ⟨FDvSR, hmDvS⟩, ⟨FIdR, hmId⟩, ⟨FIdUR, hmIdU⟩⟩ :=
        decl_hints_read_facts pH7 pH3 pDV pCI pID hH7_ns hH3_ns hmS'
      clear hmS hmS' hHdrRH hHdrCI hHdrID
      apply wp_call_of_spec; apply hRhCmp
      dsimp only [vals, Arg.val, lkRhCompareSpec]
      refine ⟨.regularHint 7#32, .regularHint 3#32, hrH7, hrH3, ?_⟩
      rw [show (LkReducibilityHints.regularHint 7#32).ordCode (.regularHint 3#32) = 0#32 by decide]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hRhLt
          dsimp only [vals, Arg.val, lkRhLtSpec]
          refine ⟨.regularHint 7#32, .regularHint 3#32, hrH7, hrH3, ?_⟩
          rw [ite_eq_left (by
              decide : (LkReducibilityHints.regularHint 7#32).lt (.regularHint 3#32) = true)]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hCiH
              dsimp only [vals, Arg.val, lkCinfoHintsSpec]
              refine ⟨hCI_ns, hdrCI, FCiR, hmCi, ?_⟩
              rw [ite_eq_left (by decide : hdrCI.tag = 1#8)]
              refine ⟨pDV, pH7, FCiVR, FDvHR, hmCiV, hmDvH, ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hRhH
                  dsimp only [vals, Arg.val, lkRhGetHeightSpec]
                  rw [ite_eq_right (by dsimp only [pH7]; simp [hH7_ns])]
                  refine ⟨hdrRH, FH7R, ?_⟩
                  rw [ite_eq_left (by decide : hdrRH.tag = 2#8)]
                  refine ⟨7#32, hmH7, ?_⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hCiP
                      dsimp only [vals, Arg.val, lkCinfoIsPartialSpec]
                      refine ⟨hCI_ns, hdrCI, FCiR, hmCi, ?_⟩
                      rw [ite_eq_left (by decide : hdrCI.tag = 1#8)]
                      refine ⟨pDV, 2#8, FCiVR, FDvSR, hmCiV, hmDvS, ?_⟩
                      rw [ite_eq_left (by decide : (2#8 : BitVec 8) = 2#8)]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hCiV
                          dsimp only [vals, Arg.val, lkCinfoHasValueSpec, lkObjTagSpec]
                          rw [ite_eq_right (by simp [hCI_ns])]
                          refine ⟨hdrCI, FCiR, hmCi, ?_⟩
                          rw [ite_eq_left (by decide : hdrCI.tag.setWidth 32 = 1#32)]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hDQ
                              dsimp only [vals, Arg.val, lkDeclQuotSpec]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hDUI
                                  dsimp only [vals, Arg.val, lkDeclIsUnsafeInductSpec]
                                  refine ⟨hID_ns, hdrID, FIdR, hmId, ?_⟩
                                  rw [ite_eq_left (by decide : hdrID.tag = 6#8)]
                                  refine ⟨1#8, FIdUR, hmIdU, ?_⟩
                                  sym =>
                                    fsteps

private theorem lk2c_env_whnf_native_wp (Γ : Env)
    (hGr : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hPr : Γ.Has "lk_is_prop_sort" lkIsPropSortSpec)
    (hEnvInit : Γ.Has "lk_env_init" lkEnvInitSpec)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsQ : Γ.Has "lk_env_is_quot_init" lkEnvIsQuotInitSpec)
    (hTL : Γ.Has "lk_env_trust_level" lkEnvTrustLevelSpec)
    (hCtxInit : Γ.Has "lk_whnf_ctx_init" lkWhnfCtxInitSpec)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec) :
    ∀ xs m Q X, envWhnfDrvSpec xs m Q X →
      Func.wp Γ lk2c_env_whnf_native.body xs m Q X := by
  dsimp [lk2c_env_whnf_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  let pS : BitVec 64 := arena + 16#64 + (arena &&& 1#64)
  let pEnv : BitVec 64 := arena + 48#64
  let pCtx : BitVec 64 := arena + 112#64
  let pEnts : BitVec 64 := arena + 208#64
  have ⟨hS_ne0, hS_ns⟩ := aligned_nskip arena 16#64 (by decide) (by decide)
    (by show arena.toNat + 16 + 1 < 2 ^ 64; omega)
  have hEnts_ne0 : pEnts ≠ 0#64 := add_ne_zero_of_fit arena 208#64 (by decide)
    (by show arena.toNat + 208 < 2 ^ 64; omega)
  have hm0 : (region arena 256 ⋆ R) m := hm
  rw [show (256 : Nat) = 16 + (25 + (7 + (40 + (8 + (8 + (8 + (96 + (24 + 24))))))))
      from rfl] at hm0
  rw [region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide)] at hm0
  rw [show arena + 16#64 + 25#64 = arena + 41#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 41#64 + 7#64 = pEnv by rw [BitVec.add_assoc]; rfl,
      show pEnv + 40#64 + 8#64 = pEnv + 48#64 by rw [BitVec.add_assoc]; rfl,
      show pEnv + 48#64 + 8#64 = pEnv + 56#64 by rw [BitVec.add_assoc]; rfl,
      show pEnv + 56#64 + 8#64 = pCtx by
        rw [BitVec.add_assoc]; show arena + 48#64 + 64#64 = arena + 112#64
        rw [BitVec.add_assoc]; rfl,
      show pCtx + 96#64 = pEnts by rw [BitVec.add_assoc]; rfl,
      show pEnts + 24#64 = arena + 232#64 by rw [BitVec.add_assoc]; rfl] at hm0
  let FBg := region arena 16 ⋆ region (arena + 41#64) 7 ⋆ region (arena + 232#64) 24 ⋆ R
  obtain ⟨P1, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_aligned (n := 24) (by decide) hx)
    (by dsimp only [FBg]; framecalc using hm0 :
      (region (arena + 16#64) 25 ⋆ (region pEnv 40 ⋆ region (pEnv + 40#64) 8 ⋆
        region (pEnv + 48#64) 8 ⋆ region (pEnv + 56#64) 8 ⋆ region pCtx 96 ⋆
        region pEnts 24 ⋆ FBg)) m))
  change ((region pS 24 ⋆ P1) ⋆ _) m at hm1
  have hcS : region pS 24 = (region pS 8 ⋆ region (pS + 8#64) 8 ⋆ region (pS + 16#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl,
      region_split_at' (by decide), region_split_at' (by decide),
      show pS + 8#64 + 8#64 = pS + 16#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hcE : region pEnts 24 =
      (region pEnts 8 ⋆ region (pEnts + 8#64) 8 ⋆ region (pEnts + 16#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl,
      region_split_at' (by decide), region_split_at' (by decide),
      show pEnts + 8#64 + 8#64 = pEnts + 16#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  rw [hcS, hcE] at hm1
  let FOuter := P1 ⋆ FBg
  have hm1' : (region pS 8 ⋆ (region (pS + 8#64) 8 ⋆ (region (pS + 16#64) 8 ⋆
      (region pEnts 8 ⋆ (region (pEnts + 8#64) 8 ⋆ (region (pEnts + 16#64) 8 ⋆
      (region pEnv 40 ⋆ region (pEnv + 40#64) 8 ⋆ region (pEnv + 48#64) 8 ⋆
        region (pEnv + 56#64) 8 ⋆ region pCtx 96 ⋆ FOuter))))))) m := by
    dsimp only [FOuter]; framecalc using hm1
  obtain ⟨s0, ha1⟩ := peel_cell64 hm1'
  obtain ⟨s1, ha2⟩ := peel_cell64_r ha1
  obtain ⟨s2, ha3⟩ := peel_cell64_r ha2
  obtain ⟨e0, ha4⟩ := peel_cell64_r ha3
  obtain ⟨e1, ha5⟩ := peel_cell64_r ha4
  obtain ⟨e2, ha6⟩ := peel_cell64_r ha5
  clear hm hm0 hm1 hm1' ha1 ha2 ha3 ha4 ha5
  have hHdrS : (1#64 ||| (24#64 <<< 32) ||| (1#64 <<< 48) ||| (3#64 <<< 56)) =
      (lkMkCtorHdr 3 1 8).toWord := by decide
  let hdrS : LeanObjHdr := lkMkCtorHdr 3 1 8
  let edS : BitVec 64 := 0x12345678#64
  unfold Func.wp lk2c_env_whnf_native_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i mS hmS
      let FEnts := cell64 pEnts e0 ⋆ cell64 (pEnts + 8#64) e1 ⋆ cell64 (pEnts + 16#64) e2 ⋆ FOuter
      let FEnvTail := region (pEnv + 48#64) 8 ⋆ region (pEnv + 56#64) 8
      have hmS' : (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 8#64) 1#64 ⋆
          cell64 (pS + 16#64) edS ⋆ region pEnv 40 ⋆ region (pEnv + 40#64) 8 ⋆ FEnvTail ⋆
            region pCtx 96 ⋆ FEnts) mS := by
        change (cell64 pS (lkMkCtorHdr 3 1 8).toWord ⋆ cell64 (pS + 8#64) 1#64 ⋆
          cell64 (pS + 16#64) 0x12345678#64 ⋆ region pEnv 40 ⋆ region (pEnv + 40#64) 8 ⋆
            FEnvTail ⋆ region pCtx 96 ⋆ FEnts) mS
        rw [← hHdrS]; dsimp only [FEnts, FEnvTail]; framecalc using hmS
      apply wp_call_of_spec; apply hGr
      dsimp only [vals, Arg.val, lkExprIsGroundSpec, lkExprDataSpec]
      refine ⟨hdrS, edS, cell64 (pS + 8#64) 1#64 ⋆ region pEnv 40 ⋆ region (pEnv + 40#64) 8 ⋆
        FEnvTail ⋆ region pCtx 96 ⋆ FEnts,
        ?_, ?_⟩
      · change (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 8#64 + 8#64) edS ⋆ _) mS
        rw [show pS + 8#64 + 8#64 = pS + 16#64 by rw [BitVec.add_assoc]; rfl]; sep_ac hmS'
      · rw [ite_eq_left (by decide : lkDataIsGround edS = true)]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hPr
            dsimp only [vals, Arg.val, lkIsPropSortSpec]
            rw [ite_eq_right (by simp [hS_ne0, hS_ns])]
            refine ⟨hdrS, cell64 (pS + 8#64) 1#64 ⋆ cell64 (pS + 16#64) edS ⋆
              region pEnv 40 ⋆ region (pEnv + 40#64) 8 ⋆ FEnvTail ⋆ region pCtx 96 ⋆ FEnts,
              by change (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ _) mS; sep_ac hmS', ?_⟩
            rw [ite_eq_left (by decide : hdrS.tag = 3#8)]
            refine ⟨1#64, LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 16#64) edS ⋆
              region pEnv 40 ⋆ region (pEnv + 40#64) 8 ⋆ FEnvTail ⋆ region pCtx 96 ⋆ FEnts,
              by change (cell64 (pS + 8#64) 1#64 ⋆ _) mS; sep_ac hmS', ?_⟩
            rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
            let FSort := LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 8#64) 1#64 ⋆
              cell64 (pS + 16#64) edS
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hEnvInit
                dsimp only [vals, Arg.val, lkEnvInitSpec]
                have hmV0 : (region (pEnv + 40#64) 8 ⋆
                    (region (pEnv + 48#64) 8 ⋆ (region (pEnv + 56#64) 8 ⋆
                    (region pEnv 40 ⋆ (FSort ⋆ region pCtx 96 ⋆ FEnts))))) mS := by
                  dsimp only [FSort, FEnvTail] at hmS' ⊢; sep_ac hmS'
                obtain ⟨v8, hmV1⟩ := peel_cell64 hmV0
                obtain ⟨u8, hmV2⟩ := peel_cell64_r hmV1
                obtain ⟨g8, hmV⟩ := peel_cell64_r hmV2
                refine ⟨v8, u8, g8, FSort ⋆ region pCtx 96 ⋆ FEnts,
                  by change (region pEnv 40 ⋆ cell64 (pEnv + 40#64) v8 ⋆
                       cell64 (pEnv + 48#64) u8 ⋆ cell64 (pEnv + 56#64) g8 ⋆
                       (FSort ⋆ region pCtx 96 ⋆ FEnts)) mS
                     sep_ac hmV,
                  fun m3 hm3 => ?_⟩
                unfold lkEnvStructMem at hm3
                change (cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆
                  cell64 (pEnv + 16#64) 0#64 ⋆ cell64 (pEnv + 24#64) 0#64 ⋆
                  cell (t := i32) (pEnv + 32#64) 0#32 ⋆ cell (t := i32) (pEnv + 36#64) 2#32 ⋆
                  cell64 (pEnv + 40#64) 0#64 ⋆ cell64 (pEnv + 48#64) 0#64 ⋆
                  cell64 (pEnv + 56#64) 0#64 ⋆ (FSort ⋆ region pCtx 96 ⋆ FEnts)) m3 at hm3
                let FEnvExt := cell64 (pEnv + 48#64) 0#64 ⋆ cell64 (pEnv + 56#64) 0#64
                have hm3 : (cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆
                    cell64 (pEnv + 16#64) 0#64 ⋆ cell64 (pEnv + 24#64) 0#64 ⋆
                    cell (t := i32) (pEnv + 32#64) 0#32 ⋆ cell (t := i32) (pEnv + 36#64) 2#32 ⋆
                    cell64 (pEnv + 40#64) 0#64 ⋆
                    ((FEnvExt ⋆ FSort) ⋆ region pCtx 96 ⋆ FEnts)) m3 := by
                  dsimp only [FEnvExt]; sep_ac hm3
                let FEnvRest := cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆
                  cell64 (pEnv + 16#64) 0#64 ⋆ cell64 (pEnv + 24#64) 0#64 ⋆
                  cell (t := i32) (pEnv + 36#64) 2#32 ⋆
                  (FEnvExt ⋆ FSort) ⋆ region pCtx 96 ⋆ FEnts
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hMarkQ
                    dsimp only [vals, Arg.val, lkEnvMarkQuotInitSpec]
                    refine ⟨0#32, 0#64, FEnvRest,
                      by change (cell (t := i32) (pEnv + 32#64) 0#32 ⋆
                           cell64 (pEnv + 40#64) 0#64 ⋆ FEnvRest) m3
                         dsimp only [FEnvRest]; sep_ac hm3,
                      fun m4 hm4 => ?_⟩
                    change (cell (t := i32) (pEnv + 32#64) 1#32 ⋆
                      cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvRest) m4 at hm4
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hIsQ
                        dsimp only [vals, Arg.val, lkEnvIsQuotInitSpec]
                        refine ⟨1#32, cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvRest,
                          by change (cell (t := i32) (pEnv + 32#64) 1#32 ⋆
                               (cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvRest)) m4
                             sep_ac hm4, ?_⟩
                        rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
                        let FEnvNoTL := cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆
                          cell64 (pEnv + 16#64) 0#64 ⋆ cell64 (pEnv + 24#64) 0#64 ⋆
                          cell (t := i32) (pEnv + 32#64) 1#32 ⋆
                          cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆
                          (FEnvExt ⋆ FSort) ⋆ region pCtx 96 ⋆ FEnts
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hTL
                            dsimp only [vals, Arg.val, lkEnvTrustLevelSpec]
                            refine ⟨2#32, FEnvNoTL,
                              by change (cell (t := i32) (pEnv + 36#64) 2#32 ⋆ FEnvNoTL) m4
                                 dsimp only [FEnvNoTL, FEnvRest] at hm4 ⊢
                                 framecalc using hm4, ?_⟩
                            let FEnvAll := cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆
                              cell64 (pEnv + 16#64) 0#64 ⋆ cell64 (pEnv + 24#64) 0#64 ⋆
                              cell (t := i32) (pEnv + 32#64) 1#32 ⋆
                              cell (t := i32) (pEnv + 36#64) 2#32 ⋆
                              cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆
                              (FEnvExt ⋆ FSort) ⋆ FEnts
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hCtxInit
                                dsimp only [vals, Arg.val, lkWhnfCtxInitSpec]
                                refine ⟨FEnvAll,
                                  by change (region pCtx 96 ⋆ FEnvAll) m4
                                     dsimp only [FEnvAll, FEnvRest] at hm4 ⊢; sep_ac hm4,
                                  fun m7 hm7 => ?_⟩
                                unfold lkWhnfCtxMem at hm7
                                change (cell64 pCtx pEnv ⋆
                                  lkWhnfCacheMem (pCtx + 8#64) 0#64 0#64 0#64 ⋆
                                  lkPtrPairSetMem (pCtx + 32#64) 0#64 0#64 0#64 ⋆
                                  cell64 (pCtx + 56#64) 1000#64 ⋆
                                  cell (t := i32) (pCtx + 64#64) 0#32 ⋆
                                  cell (t := i32) (pCtx + 68#64) 1#32 ⋆
                                  cell (t := i32) (pCtx + 72#64) 1#32 ⋆
                                  cell (t := i32) (pCtx + 76#64) 0xFFFFFFFF#32 ⋆
                                  cell64 (pCtx + 80#64) 0#64 ⋆
                                  cell64 (pCtx + 88#64) 0#64 ⋆ FEnvAll) m7 at hm7
                                let FCtxRest := cell64 pCtx pEnv ⋆
                                  lkPtrPairSetMem (pCtx + 32#64) 0#64 0#64 0#64 ⋆
                                  cell64 (pCtx + 56#64) 1000#64 ⋆
                                  cell (t := i32) (pCtx + 64#64) 0#32 ⋆
                                  cell (t := i32) (pCtx + 68#64) 1#32 ⋆
                                  cell (t := i32) (pCtx + 72#64) 1#32 ⋆
                                  cell (t := i32) (pCtx + 76#64) 0xFFFFFFFF#32 ⋆
                                  cell64 (pCtx + 80#64) 0#64 ⋆
                                  cell64 (pCtx + 88#64) 0#64
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hLookup
                                    dsimp only [vals, Arg.val, lkWhnfCacheLookupSpec]
                                    rw [ite_eq_right (by simp [hS_ne0, hS_ns])]
                                    refine ⟨hdrS, edS, ⟨cell64 (pS + 8#64) 1#64 ⋆
                                      cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆
                                      cell64 (pEnv + 16#64) 0#64 ⋆ cell64 (pEnv + 24#64) 0#64 ⋆
                                      cell (t := i32) (pEnv + 32#64) 1#32 ⋆
                                      cell (t := i32) (pEnv + 36#64) 2#32 ⋆
                                      cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvExt ⋆ FEnts ⋆
                                      lkWhnfCacheMem (pCtx + 8#64) 0#64 0#64 0#64 ⋆ FCtxRest, ?_⟩,
                                      ?_⟩
                                    · change (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆
                                        cell64 (pS + 8#64 + 8#64) edS ⋆ _) m7
                                      rw [show pS + 8#64 + 8#64 = pS + 16#64 by
                                        rw [BitVec.add_assoc]; rfl]
                                      dsimp only [FCtxRest, FEnvAll,
                                        FSort] at hm7 ⊢; sep_ac hm7
                                    · rw [ite_eq_right (by decide : lkDataIsGround edS ≠ false)]
                                      refine ⟨0#64, 0#64, 0#64, FEnvAll ⋆ FCtxRest, ?_⟩
                                      rw [ite_eq_left (Or.inl rfl)]
                                      refine ⟨?_, ?_⟩
                                      · change (lkWhnfCacheMem (pCtx + 8#64) 0#64 0#64 0#64 ⋆
                                          (FEnvAll ⋆ FCtxRest)) m7
                                        dsimp only [FCtxRest] at hm7 ⊢; sep_ac hm7
                                      · unfold lkWhnfCacheMem at hm7
                                        dsimp only [FEnvAll, FEnts, FSort] at hm7
                                        rw [show pCtx + 8#64 + 8#64 = pCtx + 16#64 by
                                          rw [BitVec.add_assoc]; rfl,
                                          show pCtx + 8#64 + 16#64 = pCtx + 24#64 by
                                            rw [BitVec.add_assoc]; rfl] at hm7
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i m8 hm8
                                            let FNoEnts := cell64 pEnv 0#64 ⋆
                                              cell64 (pEnv + 8#64) 0#64 ⋆
                                              cell64 (pEnv + 16#64) 0#64 ⋆
                                              cell64 (pEnv + 24#64) 0#64 ⋆
                                              cell (t := i32) (pEnv + 32#64) 1#32 ⋆
                                              cell (t := i32) (pEnv + 36#64) 2#32 ⋆
                                              cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆
                                              (FEnvExt ⋆ FSort) ⋆ FOuter
                                            apply wp_call_of_spec; apply hLookup
                                            dsimp only [vals, Arg.val, lkWhnfCacheLookupSpec]
                                            rw [ite_eq_right (by simp [hS_ne0, hS_ns])]
                                            refine ⟨hdrS, edS, ⟨cell64 (pS + 8#64) 1#64 ⋆
                                              cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆
                                              cell64 (pEnv + 16#64) 0#64 ⋆
                                              cell64 (pEnv + 24#64) 0#64 ⋆
                                              cell (t := i32) (pEnv + 32#64) 1#32 ⋆
                                              cell (t := i32) (pEnv + 36#64) 2#32 ⋆
                                              cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvExt ⋆
                                              FOuter ⋆
                                              cell64 pEnts pS ⋆ cell64 (pEnts + 8#64) 0x2000#64 ⋆
                                              cell64 (pEnts + 16#64) 1#64 ⋆
                                              cell64 (pCtx + 8#64) pEnts ⋆
                                              cell64 (pCtx + 16#64) 1#64 ⋆
                                              cell64 (pCtx + 24#64) 1#64 ⋆ FCtxRest, ?_⟩, ?_⟩
                                            · change (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆
                                                cell64 (pS + 8#64 + 8#64) edS ⋆ _) m8
                                              rw [show pS + 8#64 + 8#64 = pS + 16#64 by
                                                rw [BitVec.add_assoc]; rfl]
                                              dsimp only [FCtxRest] at hm8 ⊢; framecalc using hm8
                                            · rw [ite_eq_right (by decide :
                                                  lkDataIsGround edS ≠ false)]
                                              refine ⟨pEnts, 1#64, 1#64, FNoEnts ⋆ FCtxRest, ?_⟩
                                              rw [ite_eq_right (by simp [hEnts_ne0])]
                                              let slots : List LkWhnfEntryVal :=
                                                [⟨pS, 0x2000#64, 1#64⟩]
                                              refine ⟨slots, rfl,
                                                by simp only [slots, List.length_singleton]; decide,
                                                by simp only [slots, List.length_singleton]; decide,
                                                ?_, ?_⟩
                                              · simp only [slots, lkWhnfCacheMem, lkWhnfEntriesMem,
                                                  LkWhnfEntryVal.atPtr, Std.ExtHashMap.sep_emp]
                                                change (cell64 (pCtx + 8#64) pEnts ⋆
                                                  cell64 (pCtx + 8#64 + 8#64) 1#64 ⋆
                                                  cell64 (pCtx + 8#64 + 16#64) 1#64 ⋆
                                                  (cell64 pEnts pS ⋆
                                                   cell64 (pEnts + 8#64) 0x2000#64 ⋆
                                                   cell64 (pEnts + 16#64) 1#64) ⋆
                                                  (FNoEnts ⋆ FCtxRest)) m8
                                                rw [show pCtx + 8#64 + 8#64 = pCtx + 16#64 by
                                                  rw [BitVec.add_assoc]; rfl,
                                                  show pCtx + 8#64 + 16#64 = pCtx + 24#64 by
                                                    rw [BitVec.add_assoc]; rfl]
                                                dsimp only [FNoEnts, FSort,
                                                  FCtxRest] at hm8 ⊢
                                                framecalc using hm8
                                              · have hmask :
                                                    (lkHashU64 pS &&& 0#64).toNat = 0 := by
                                                  simp
                                                have hprobe :
                                                    lkWhnfProbeLookup slots (1#64 - 1#64).toNat
                                                      (arena + 16 + (arena &&& 1))
                                                      ((lkHashU64
                                                          (arena + 16 + (arena &&& 1)) &&&
                                                        (1#64 - 1#64)).toNat)
                                                      slots.length = 0x2000#64 := by
                                                  change lkWhnfProbeLookup slots (1#64 - 1#64).toNat
                                                    pS ((lkHashU64 pS &&& (1#64 - 1#64)).toNat)
                                                    slots.length = 0x2000#64
                                                  rw [show (1#64 : BitVec 64) - 1#64 = 0#64 from
                                                    rfl, hmask]
                                                  simp only [slots, List.length_singleton,
                                                    lkWhnfProbeLookup, List.getElem?_cons_zero]
                                                  decide
                                                rw [hprobe]
                                                sym =>
                                                  fsteps

private theorem lk2cDeclHintsNative_checkAcyclic :
    lk2cDeclHintsNativeMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem lk2cEnvWhnfNative_checkAcyclic :
    lk2cEnvWhnfNativeMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem lk2cDeclHintsNativeSpecs_sigs :
    lk2cDeclHintsNativeSpecs.map SpecEntry.sig = lk2cDeclHintsNativeMod.fns.map Fn.sig := by
  rfl

private theorem lk2cEnvWhnfNativeSpecs_sigs :
    lk2cEnvWhnfNativeSpecs.map SpecEntry.sig = lk2cEnvWhnfNativeMod.fns.map Fn.sig := by
  rfl

private theorem lk2cDeclHintsNative_allFns_wf : AllFns Fn.Wf lk2cDeclHintsNativeMod.fns := by
  simp only [AllFns, lk2cDeclHintsNativeMod, lk2cDeclHintsNativeFns]
  exact ⟨lk_obj_tag_wf, lk_ctor_get_wf, lk_ctor_get_uint8_wf, lk_ctor_get_uint32_wf,
    lk_rh_get_height_wf, lk_rh_compare_wf, lk_rh_lt_wf,
    lk_defn_val_hints_wf, lk_defn_val_safety_wf,
    lk_cinfo_hints_wf, lk_cinfo_is_partial_wf, lk_cinfo_has_value_wf,
    lk_decl_quot_wf, lk_decl_is_unsafe_induct_wf,
    lk2c_decl_hints_native_wf, trivial⟩

private theorem lk2cEnvWhnfNative_allFns_wf : AllFns Fn.Wf lk2cEnvWhnfNativeMod.fns := by
  simp only [AllFns, lk2cEnvWhnfNativeMod, lk2cEnvWhnfNativeFns]
  exact ⟨lk_obj_tag_wf, lk_ctor_get_wf, lk_expr_data_wf, lk_hash_u64_wf,
    lk_env_init_wf, lk_env_mark_quot_init_wf, lk_env_is_quot_init_wf, lk_env_trust_level_wf,
    lk_expr_is_ground_wf, lk_is_prop_sort_wf, lk_whnf_cache_init_wf, lk_pset_init_wf,
    lk_whnf_ctx_init_wf, lk_whnf_cache_lookup_wf,
    lk2c_env_whnf_native_wf, trivial⟩

private theorem lk2cDeclHintsNativeSegCert :
    SegCert [] lk2cDeclHintsNativeFns lk2cDeclHintsNativeSpecs := by
  intro Γ _ hOwn
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hU32 : Γ.Has "lk_ctor_get_uint32" lkCtorGetU32Spec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRhH : Γ.Has "lk_rh_get_height" lkRhGetHeightSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRhCmp : Γ.Has "lk_rh_compare" lkRhCompareSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRhLt : Γ.Has "lk_rh_lt" lkRhLtSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDefH : Γ.Has "lk_defn_val_hints" (lkFieldGetSpec 2) :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDefS : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32) :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCiH : Γ.Has "lk_cinfo_hints" lkCinfoHintsSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCiP : Γ.Has "lk_cinfo_is_partial" lkCinfoIsPartialSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCiV : Γ.Has "lk_cinfo_has_value" lkCinfoHasValueSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDQ : Γ.Has "lk_decl_quot" lkDeclQuotSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDUI : Γ.Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cDeclHintsNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lk2cDeclHintsNativeFns, lk2cDeclHintsNativeSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, env_lk_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_uint8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_uint32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_get_height_wp Γ hTag hU32⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_compare_wp Γ hTag hRhH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_lt_wp Γ hRhCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_hints_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_safety_wp Γ hU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_hints_wp Γ hTag hGet hDefH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_partial_wp Γ hTag hGet hDefS⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_has_value_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_quot_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_is_unsafe_induct_wp Γ hTag hU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk2c_decl_hints_native_wp Γ hRhH hRhCmp hRhLt hCiH hCiP hCiV hDQ hDUI⟩,
    trivial⟩

private theorem lk2cEnvWhnfNativeSegCert :
    SegCert [] lk2cEnvWhnfNativeFns lk2cEnvWhnfNativeSpecs := by
  intro Γ _ hOwn
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hED : Γ.Has "lk_expr_data" lkExprDataSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hEnvInit : Γ.Has "lk_env_init" lkEnvInitSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hIsQ : Γ.Has "lk_env_is_quot_init" lkEnvIsQuotInitSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hTL : Γ.Has "lk_env_trust_level" lkEnvTrustLevelSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGr : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hPr : Γ.Has "lk_is_prop_sort" lkIsPropSortSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCInit : Γ.Has "lk_whnf_cache_init" lkWhnfCacheInitSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hPInit : Γ.Has "lk_pset_init" lkPsetInitSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCtxInit : Γ.Has "lk_whnf_ctx_init" lkWhnfCtxInitSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec :=
    has_of_sat_mem hOwn (by dsimp only [lk2cEnvWhnfNativeSpecs]
                            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lk2cEnvWhnfNativeFns, lk2cEnvWhnfNativeSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, env_lk_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_expr_data_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hash_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_mark_quot_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_is_quot_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_trust_level_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_is_ground_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_prop_sort_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_cache_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_ctx_init_wp Γ hCInit hPInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_cache_lookup_wp Γ hGr hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk2c_env_whnf_native_wp Γ hGr hPr hEnvInit hMarkQ hIsQ hTL hCtxInit hLookup⟩,
    trivial⟩

private theorem lk2cDeclHintsNativeMod_moduleOk :
    ModuleOk lk2cDeclHintsNativeEnv lk2cDeclHintsNativeMod :=
  ModuleOk.ofCanonicalSigs lk2cDeclHintsNative_checkAcyclic lk2cDeclHintsNative_allFns_wf
    lk2cDeclHintsNativeSpecs_sigs (fun Γ hOwn => lk2cDeclHintsNativeSegCert Γ (Env.Sat.nil Γ) hOwn)

private theorem lk2cEnvWhnfNativeMod_moduleOk :
    ModuleOk lk2cEnvWhnfNativeEnv lk2cEnvWhnfNativeMod :=
  ModuleOk.ofCanonicalSigs lk2cEnvWhnfNative_checkAcyclic lk2cEnvWhnfNative_allFns_wf
    lk2cEnvWhnfNativeSpecs_sigs (fun Γ hOwn => lk2cEnvWhnfNativeSegCert Γ (Env.Sat.nil Γ) hOwn)

private def lk2cDeclHintsUnit : QbeUnit :=
  ⟨lk2cDeclHintsNativeMod, lk2cDeclHintsNativeEnv, lk2cDeclHintsNativeMod_moduleOk⟩

private def lk2cEnvWhnfUnit : QbeUnit :=
  ⟨lk2cEnvWhnfNativeMod, lk2cEnvWhnfNativeEnv, lk2cEnvWhnfNativeMod_moduleOk⟩

/-! ## 3. Arch-Free `NativeProc` Contracts -/

private def declHintsAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[256]
private def declHintsDom : NativeDom := nativeArenaDom declHintsAbi
private def declHintsPost : NativePost := fun _ obs => obs.rc = 0x109110710#64

private def envWhnfAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[256]
private def envWhnfDom : NativeDom := nativeArenaDom envWhnfAbi
private def envWhnfPost : NativePost := fun _ obs => obs.rc = 0x2017#64

private theorem scratch_one {n : Nat} {scrBufs : List (BitVec 64 × List UInt8)}
    (h : ArenaMatchesScratch scrBufs #[n]) : ∃ p, scrBufs = [(p, List.replicate n 0)] := by
  obtain ⟨hlen, hval⟩ := h
  rcases scrBufs with _ | ⟨⟨p, bs⟩, _ | ⟨_, _⟩⟩
  · simp at hlen
  · have h0 := hval 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    exact ⟨p, by rw [h0]; rfl⟩
  · simp at hlen

private theorem arena_region {n : Nat} {inBufs : List (BitVec 64 × List UInt8)} {p : BitVec 64}
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem [(p, List.replicate n (0 : UInt8))]) m) :
    (region p n ⋆ arenaMem inBufs) m := by
  have h1 : (arenaMem inBufs ⋆ Eq ((List.replicate n (0 : UInt8)).At p)) m := by
    simpa only [arenaMem, Std.ExtHashMap.sep_emp] using hm
  have h2 : (Eq ((List.replicate n (0 : UInt8)).At p) ⋆ arenaMem inBufs) m :=
    sep_cast h1 (by ac_rfl)
  exact sep_mono (P' := region p n)
    (fun _ hx => ⟨List.replicate n 0, List.length_replicate, hx.symm⟩) h2

private theorem lk2cDeclHintsNativeEnv_sat :
    lk2cDeclHintsNativeEnv.Sat lk2cDeclHintsNativeSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic lk2cDeclHintsNative_checkAcyclic (by
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using
      congrArg (List.map Prod.fst) lk2cDeclHintsNativeSpecs_sigs))

private theorem lk2cEnvWhnfNativeEnv_sat : lk2cEnvWhnfNativeEnv.Sat lk2cEnvWhnfNativeSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic lk2cEnvWhnfNative_checkAcyclic (by
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using
      congrArg (List.map Prod.fst) lk2cEnvWhnfNativeSpecs_sigs))

private theorem lk2cDeclHintsNative_fn_sound {fn : Fn} (hfn : fn ∈ lk2cDeclHintsNativeMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lk2cDeclHintsNativeEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lk2cDeclHintsNativeEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic lk2cDeclHintsNative_checkAcyclic)
    (lk2cDeclHintsNativeSegCert lk2cDeclHintsNativeEnv (Env.Sat.nil lk2cDeclHintsNativeEnv)
      lk2cDeclHintsNativeEnv_sat)
    fn hfn xs m Q X hspec

private theorem lk2cEnvWhnfNative_fn_sound {fn : Fn} (hfn : fn ∈ lk2cEnvWhnfNativeMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lk2cEnvWhnfNativeEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lk2cEnvWhnfNativeEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic lk2cEnvWhnfNative_checkAcyclic)
    (lk2cEnvWhnfNativeSegCert lk2cEnvWhnfNativeEnv (Env.Sat.nil lk2cEnvWhnfNativeEnv)
      lk2cEnvWhnfNativeEnv_sat)
    fn hfn xs m Q X hspec

private theorem declHints_callSpec :
    QbeCallSpec lk2cDeclHintsUnit "lk2c_decl_hints_native"
      declHintsAbi declHintsDom declHintsPost := by
  have hmem : lk2c_decl_hints_native ∈ lk2cDeclHintsNativeFns := by
    dsimp only [lk2cDeclHintsNativeFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  refine ⟨lk2c_decl_hints_native.body, hmem, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ hnw m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  have hp_fit : p.toNat + 256 < 2 ^ 64 := by
    have h0 := hnw (p, List.replicate 256 0) List.mem_cons_self
    dsimp only at h0; rw [List.length_replicate] at h0; exact h0
  apply lk2cDeclHintsNative_fn_sound (fn := lk2c_decl_hints_native) hmem
  apply (lk2cDeclHintsNativeEnv_sat.has
    (e := ⟨"lk2c_decl_hints_native", [i64], [i64], declHintsDrvSpec, false⟩)
    (by dsimp only [lk2cDeclHintsNativeSpecs]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    declHintsDrvSpec_xfree)
  exact ⟨arenaMem inBufs, hp_fit, arena_region hm, fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

private theorem envWhnf_callSpec :
    QbeCallSpec lk2cEnvWhnfUnit "lk2c_env_whnf_native" envWhnfAbi envWhnfDom envWhnfPost := by
  have hmem : lk2c_env_whnf_native ∈ lk2cEnvWhnfNativeFns := by
    dsimp only [lk2cEnvWhnfNativeFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  refine ⟨lk2c_env_whnf_native.body, hmem, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ hnw m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  have hp_fit : p.toNat + 256 < 2 ^ 64 := by
    have h0 := hnw (p, List.replicate 256 0) List.mem_cons_self
    dsimp only at h0; rw [List.length_replicate] at h0; exact h0
  apply lk2cEnvWhnfNative_fn_sound (fn := lk2c_env_whnf_native) hmem
  apply (lk2cEnvWhnfNativeEnv_sat.has
    (e := ⟨"lk2c_env_whnf_native", [i64], [i64], envWhnfDrvSpec, false⟩)
    (by dsimp only [lk2cEnvWhnfNativeSpecs]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    envWhnfDrvSpec_xfree)
  exact ⟨arenaMem inBufs, hp_fit, arena_region hm, fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

private def declHintsProc : NativeProc :=
  { unit := lk2cDeclHintsUnit, fn := "lk2c_decl_hints_native", abi := declHintsAbi,
    dom := declHintsDom, post := declHintsPost, spec := declHints_callSpec }

private def envWhnfProc : NativeProc :=
  { unit := lk2cEnvWhnfUnit, fn := "lk2c_env_whnf_native", abi := envWhnfAbi,
    dom := envWhnfDom, post := envWhnfPost, spec := envWhnf_callSpec }

private theorem declHintsDom_empty : declHintsDom #[] = true := rfl
private theorem envWhnfDom_empty : envWhnfDom #[] = true := rfl

/-! ## 4. Closed Zero-Hypothesis AAPCS64 AArch64 `byteSem` Realizations (`<= std3`) -/

open scoped LeanQbe.T in
linked_seg_cert! lk2cDeclHintsArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2cDeclHintsNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T in
linked_seg_cert! lk2cEnvWhnfArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2cEnvWhnfNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

private def lk2cDeclHintsExports : List Sym := ["lk2c_decl_hints_native"]
private def lk2cEnvWhnfExports : List Sym := ["lk2c_env_whnf_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2cDeclHintsArm64Img := (LeanQbe.T.LinkedCert.code lk2cDeclHintsArm64Cert)
  exports ["lk2c_decl_hints_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2cEnvWhnfArm64Img := (LeanQbe.T.LinkedCert.code lk2cEnvWhnfArm64Cert)
  exports ["lk2c_env_whnf_native"]

theorem lk2cDeclHintsArm64_abiClean : abiClean lk2cDeclHintsArm64Cert.code = true := by
  t_kernel_rfl

theorem lk2cEnvWhnfArm64_abiClean : abiClean lk2cEnvWhnfArm64Cert.code = true := by
  t_kernel_rfl

private theorem lk2cDeclHintsArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2cDeclHintsArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2cDeclHintsArm64Img.core base).prog =
          true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

private theorem lk2cEnvWhnfArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2cEnvWhnfArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2cEnvWhnfArm64Img.core base).prog =
          true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2c` Decl/Hints. -/
private noncomputable def lk2cDeclHintsArm64Real : Realization byteSem lk2cDeclHintsUnit :=
  realizeLinked lk2cDeclHintsUnit lk2cDeclHintsArm64Cert (by decide) lk2cDeclHintsArm64Img.image
    lk2cDeclHintsExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2cDeclHintsArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2cDeclHintsArm64Img.core)
    lk2cDeclHintsArm64Img.hosts lk2cDeclHintsArm64_abiClean lk2cDeclHintsArm64_noLitAddr

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2c` Env & WHNF Cache. -/
private noncomputable def lk2cEnvWhnfArm64Real : Realization byteSem lk2cEnvWhnfUnit :=
  realizeLinked lk2cEnvWhnfUnit lk2cEnvWhnfArm64Cert (by decide) lk2cEnvWhnfArm64Img.image
    lk2cEnvWhnfExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2cEnvWhnfArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2cEnvWhnfArm64Img.core)
    lk2cEnvWhnfArm64Img.hosts lk2cEnvWhnfArm64_abiClean lk2cEnvWhnfArm64_noLitAddr

theorem lk2c_decl_hints_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : declHintsDom ins = true)
    (r : lk2cDeclHintsArm64Img.image.Returns byteSem
      "lk2c_decl_hints_native" declHintsAbi ins obs) :
    obs.rc = 0x109110710#64 :=
  NativeProc.post_of_returns
    (lk2cDeclHintsArm64Real.returns (P := declHintsProc) List.mem_cons_self hdom r)

theorem lk2c_decl_hints_arm64_consistent :
    ¬ QbeCallSpec lk2cDeclHintsUnit "lk2c_decl_hints_native" declHintsAbi declHintsDom
        (fun _ _ => False) :=
  lk2cDeclHintsArm64Real.consistent (P := declHintsProc) List.mem_cons_self declHintsDom_empty

theorem lk2c_decl_hints_arm64_exists_run :
    ∃ obs, lk2cDeclHintsArm64Img.image.Returns byteSem
        "lk2c_decl_hints_native" declHintsAbi #[] obs ∧
      obs.rc = 0x109110710#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2cDeclHintsArm64Real.exists_returns (P := declHintsProc) List.mem_cons_self declHintsDom_empty
  exact ⟨obs, hret, hpost⟩

theorem lk2c_env_whnf_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : envWhnfDom ins = true)
    (r : lk2cEnvWhnfArm64Img.image.Returns byteSem
      "lk2c_env_whnf_native" envWhnfAbi ins obs) :
    obs.rc = 0x2017#64 :=
  NativeProc.post_of_returns
    (lk2cEnvWhnfArm64Real.returns (P := envWhnfProc) List.mem_cons_self hdom r)

theorem lk2c_env_whnf_arm64_consistent :
    ¬ QbeCallSpec lk2cEnvWhnfUnit "lk2c_env_whnf_native" envWhnfAbi envWhnfDom
        (fun _ _ => False) :=
  lk2cEnvWhnfArm64Real.consistent (P := envWhnfProc) List.mem_cons_self envWhnfDom_empty

theorem lk2c_env_whnf_arm64_exists_run :
    ∃ obs, lk2cEnvWhnfArm64Img.image.Returns byteSem
        "lk2c_env_whnf_native" envWhnfAbi #[] obs ∧
      obs.rc = 0x2017#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2cEnvWhnfArm64Real.exists_returns (P := envWhnfProc) List.mem_cons_self envWhnfDom_empty
  exact ⟨obs, hret, hpost⟩

#assert_std3 lk2cDeclHintsNativeMod_moduleOk
#assert_std3 lk2cEnvWhnfNativeMod_moduleOk
#assert_std3 declHints_callSpec
#assert_std3 envWhnf_callSpec

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name :=
    [ ``lk2cDeclHintsArm64_abiClean, ``lk2cEnvWhnfArm64_abiClean
    , ``lk2c_decl_hints_arm64_end_to_end, ``lk2c_decl_hints_arm64_consistent
    , ``lk2c_decl_hints_arm64_exists_run
    , ``lk2c_env_whnf_arm64_end_to_end, ``lk2c_env_whnf_arm64_consistent
    , ``lk2c_env_whnf_arm64_exists_run ]
  for nm in targets do
    let some ci := env.find? nm | throwError "missing {nm}"
    if ci.isUnsafe then
      throwError "unsafe declaration {nm}"
    let axs ← Lean.collectAxioms nm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "disallowed axioms in {nm}: {bad.toList}"

end LeanQbeTest.T.Lk2cEnvWhnfArm64Test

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
import LeanQbe.T.Examples.LeanKernel.Core.Name
import LeanQbe.T.Examples.LeanKernel.Core.Level
import LeanQbe.T.Examples.LeanKernel.Core.Expr
import LeanQbe.T.Examples.LeanKernel.Core.Replace
import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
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
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace

/-!
# End-to-End AAPCS64 AArch64 `byteSem` Native Realization for `LK-2b` (`Lk2bCoreArm64Test`)

Strictly arch-isolated leaf test (`0` x86-64 / `Kraken.X64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`):
1. Certifies the `16`-fn `lk2bDataNativeMod` (`Name` `mix_hash` + 64-bit `Level.Data` +
   64-bit `Expr.Data` `mk_data`/`mk_app_data` + `approx_depth`/`has_fvar`/`loose_bvar_range` +
   `BinderInfo` @ `+8` + `letE.nondep` @ `+8` + driver `lk2b_name_level_expr_data_native`).
2. Certifies the `6`-fn `lk2bReplaceNativeMod` (`lk_is_exclusive`, `lk_is_likely_unshared`,
   `lk_rep_hash`, `lk_rep_cache_init`, `lk_rep_cache_lookup`, `lk2b_replace_cache_native`)
   exercising `!is_likely_unshared` gating and 16-slot inline `LkReplaceCache` init/miss/hit.
3. Builds closed, host-free AAPCS64 AArch64 `byteSem` `Realization`s and proves `end_to_end`,
   `consistent`, `exists_run` plus `#assert_std3` axiom hygiene checks.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk2bCoreArm64Test

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 x86-64 / Kraken.X64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "Lk2bCoreArm64Test leaked Amd64 imports: {x64.toList}"

/-! ## 1. Verified C0 Native Entry Drivers Over `LK-2b` Core -/

c0_decl! (wf := true) lk2bNatDrv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_replace.h\"

extern u64 lk_mix_hash(u64 h, u64 k);
extern u64 lk_level_mk_data(u64 h, u64 depth, u32 has_mvar, u32 has_param);
extern u64 lk_level_data(u64 u);
extern u64 lk_level_depth(u64 u);
extern u64 lk_expr_mk_data(u32 h, u64 bvr, u32 approx_depth, u32 flags);
extern u64 lk_expr_mk_app_data(u64 f_data, u64 a_data);
extern u32 lk_expr_approx_depth(u64 e);
extern u32 lk_expr_has_fvar(u64 e);
extern u64 lk_expr_loose_bvar_range(u64 e);
extern u32 lk_expr_binder_info(u64 e);
extern u32 lk_expr_let_nondep(u64 e);
extern u32 lk_is_likely_unshared(u64 e);
extern u64 lk_rep_hash(u64 key, u32 off);
extern void lk_rep_cache_init(LkReplaceCache *c);
extern u64 lk_rep_cache_lookup(LkReplaceCache *c, u64 key, u32 off);

u64 lk2b_name_level_expr_data_native(u64 arena) {
  u64 lam = arena + 16ULL + (arena & 1ULL);
  u64 letE = arena + 80ULL + (arena & 1ULL);
  u64 ld = lk_level_mk_data(0x12345678ULL, 2ULL, 0u, 1u);
  u64 l0d = lk_level_data(1ULL);
  u64 l0dp = lk_level_depth(1ULL);
  u64 hb = lk_mix_hash(7ULL, 3ULL);
  u64 dB = lk_expr_mk_data((u32)hb, 4ULL, 0u, 0u);
  u64 hf = lk_mix_hash(13ULL, lk_mix_hash(0ULL, 1723ULL));
  u64 dF = lk_expr_mk_data((u32)hf, 0ULL, 0u, 1u);
  u64 dA = lk_expr_mk_app_data(dB, dF);
  *(u64 *)lam = 1ULL | (48ULL << 32ULL) | (3ULL << 48ULL) | (6ULL << 56ULL);
  *(u64 *)(lam + 32ULL) = dA;
  *(u8 *)(lam + 40ULL) = (u8)1u;
  *(u64 *)letE = 1ULL | (56ULL << 32ULL) | (4ULL << 48ULL) | (8ULL << 56ULL);
  *(u8 *)(letE + 48ULL) = (u8)1u;
  u64 ad = (u64)lk_expr_approx_depth(lam);
  u64 hfv = (u64)lk_expr_has_fvar(lam);
  u64 bvr = lk_expr_loose_bvar_range(lam);
  u64 bi = (u64)lk_expr_binder_info(lam);
  u64 nd = (u64)lk_expr_let_nondep(letE);
  return (l0d & 0xFFFFULL) | (l0dp << 16ULL) | (bvr << 20ULL) | (ad << 24ULL) |
         (hfv << 28ULL) | (bi << 29ULL) | (nd << 30ULL) | ((ld >> 32ULL) << 32ULL);
}

u64 lk2b_replace_cache_native(u64 arena) {
  u64 obj = arena + 16ULL + (arena & 1ULL);
  u64 sh = arena + 32ULL + (arena & 1ULL);
  LkReplaceCache *c = (LkReplaceCache *)(arena + 64ULL);
  *(u64 *)obj = 1ULL | (16ULL << 32ULL) | (5ULL << 56ULL);
  *(u64 *)sh = 2ULL | (16ULL << 32ULL) | (5ULL << 56ULL);
  u64 u1 = (u64)lk_is_likely_unshared(obj);
  u64 u2 = (u64)lk_is_likely_unshared(sh);
  lk_rep_cache_init(c);
  u64 miss = lk_rep_cache_lookup(c, 0x1000ULL, 2u);
  u64 slot = lk_rep_hash(0x1000ULL, 2u) & 15ULL;
  c->inline_entries[slot].key = 0x1000ULL;
  c->inline_entries[slot].offset = 2u;
  c->inline_entries[slot].val = 0x2000ULL;
  u64 hit = lk_rep_cache_lookup(c, 0x1000ULL, 2u);
  return hit | u1 | (u2 << 1ULL) | (miss << 2ULL);
}
"

private def lk2bDataNativeFns : List Fn :=
  [ lk_obj_tag, lk_ctor_get_uint8, lk_expr_data
  , lk_mix_hash, lk_mix_hash32
  , lk_level_mk_data, lk_level_data, lk_level_depth
  , lk_expr_mk_data, lk_expr_mk_app_data
  , lk_expr_approx_depth, lk_expr_has_fvar, lk_expr_loose_bvar_range
  , lk_expr_binder_info, lk_expr_let_nondep
  , lk2b_name_level_expr_data_native ]

private def lk2bDataNativeMod : LeanQbe.T.Module :=
  { fns := lk2bDataNativeFns, externs := [], exits := [] }

private def lk2bReplaceNativeFns : List Fn :=
  [ lk_is_exclusive, lk_is_likely_unshared
  , lk_rep_hash, lk_rep_cache_init, lk_rep_cache_lookup
  , lk2b_replace_cache_native ]

private def lk2bReplaceNativeMod : LeanQbe.T.Module :=
  { fns := lk2bReplaceNativeFns, externs := [], exits := [] }

#guard lk2bDataNativeMod.fns.length == 16
#guard lk2bDataNativeMod.checkAcyclic == true
#guard lk2bReplaceNativeMod.fns.length == 6
#guard lk2bReplaceNativeMod.checkAcyclic == true

/-! ## 2. FrameCalc WP Proofs, `ModuleOk`, & `QbeUnit` (`<= std3`) -/

private def dataDrvSpec : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      arena.toNat + 256 < 2 ^ 64 ∧
      (region arena 256 ⋆ R) m ∧
      ∀ m', Q (0x202714008AD#64, ()) m'

private def replaceDrvSpec : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      arena.toNat + 512 < 2 ^ 64 ∧
      (region arena 512 ⋆ R) m ∧
      ∀ m', Q (0x2001#64, ()) m'

private theorem dataDrvSpec_xfree : dataDrvSpec.XFree := by xfree
private theorem replaceDrvSpec_xfree : replaceDrvSpec.XFree := by xfree

private def lk2bDataNativeSpecs : List SpecEntry :=
  [ ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_ctor_get_uint8", [i64, i32], [i32], lkCtorGetU8Spec, false⟩
  , ⟨"lk_expr_data", [i64], [i64], lkExprDataSpec, false⟩
  , ⟨"lk_mix_hash", [i64, i64], [i64], lkMixHashSpec, false⟩
  , ⟨"lk_mix_hash32", [i32, i32], [i32], lkMixHash32Spec, false⟩
  , ⟨"lk_level_mk_data", [i64, i64, i32, i32], [i64], lkLevelMkDataSpec, false⟩
  , ⟨"lk_level_data", [i64], [i64], lkLevelDataSpec, false⟩
  , ⟨"lk_level_depth", [i64], [i64], lkLevelDepthSpec, false⟩
  , ⟨"lk_expr_mk_data", [i32, i64, i32, i32], [i64], lkExprMkDataSpec, false⟩
  , ⟨"lk_expr_mk_app_data", [i64, i64], [i64], lkExprMkAppDataSpec, false⟩
  , ⟨"lk_expr_approx_depth", [i64], [i32], lkExprApproxDepthSpec, false⟩
  , ⟨"lk_expr_has_fvar", [i64], [i32], lkExprHasFVarSpec, false⟩
  , ⟨"lk_expr_loose_bvar_range", [i64], [i64], lkExprLooseBVarRangeSpec, false⟩
  , ⟨"lk_expr_binder_info", [i64], [i32], lkExprBinderInfoSpec, false⟩
  , ⟨"lk_expr_let_nondep", [i64], [i32], lkExprLetNondepSpec, false⟩
  , ⟨"lk2b_name_level_expr_data_native", [i64], [i64], dataDrvSpec, false⟩ ]

private def lk2bReplaceNativeSpecs : List SpecEntry :=
  [ ⟨"lk_is_exclusive", [i64], [i32], lkIsExclusiveSpec, false⟩
  , ⟨"lk_is_likely_unshared", [i64], [i32], lkIsLikelyUnsharedSpec, false⟩
  , ⟨"lk_rep_hash", [i64, i32], [i64], lkRepHashSpec, false⟩
  , ⟨"lk_rep_cache_init", [i64], [], lkRepCacheInitSpec, false⟩
  , ⟨"lk_rep_cache_lookup", [i64, i64, i32], [i64], lkRepCacheLookupSpec, false⟩
  , ⟨"lk2b_replace_cache_native", [i64], [i64], replaceDrvSpec, false⟩ ]

private abbrev lk2bDataNativeEnv : Env := Env.ofTable lk2bDataNativeSpecs
private abbrev lk2bReplaceNativeEnv : Env := Env.ofTable lk2bReplaceNativeSpecs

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

private theorem lk2b_name_level_expr_data_native_wp (Γ : Env)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hLvlMk : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hLvlData : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hLvlDepth : Γ.Has "lk_level_depth" lkLevelDepthSpec)
    (hExprMk : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hExprApp : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec)
    (hApprox : Γ.Has "lk_expr_approx_depth" lkExprApproxDepthSpec)
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hBi : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hNd : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec) :
    ∀ xs m Q X, dataDrvSpec xs m Q X →
      Func.wp Γ lk2b_name_level_expr_data_native.body xs m Q X := by
  dsimp [lk2b_name_level_expr_data_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  let lam := arena + 16#64 + (arena &&& 1#64)
  let letE := arena + 80#64 + (arena &&& 1#64)
  have ⟨_, hlam_ns⟩ := aligned_nskip arena 16#64 (by decide) (by decide)
    (by show arena.toNat + 16 + 1 < 2 ^ 64; omega)
  have ⟨_, hlet_ns⟩ := aligned_nskip arena 80#64 (by decide) (by decide)
    (by show arena.toNat + 80 + 1 < 2 ^ 64; omega)
  have hm0 : (region arena 256 ⋆ R) m := hm
  rw [show (256 : Nat) = 16 + (49 + (15 + (57 + 119))) from rfl] at hm0
  rw [region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide)] at hm0
  have ha65 : arena + 16#64 + 49#64 = arena + 65#64 := by rw [BitVec.add_assoc]; rfl
  have ha80 : arena + 65#64 + 15#64 = arena + 80#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha65, ha80] at hm0
  obtain ⟨Ppad1, hm1⟩ := sep_ex_l.mp (sep_mono
    (fun _ hx => region_to_aligned (n := 48) (by decide) hx)
    (by framecalc using hm0 :
      (region (arena + 16#64) 49 ⋆
        (region arena 16 ⋆ region (arena + 65#64) 15 ⋆
         region (arena + 80#64) 57 ⋆ region (arena + 80#64 + 57#64) 119 ⋆ R)) m))
  change ((region lam 48 ⋆ Ppad1) ⋆
    (region arena 16 ⋆ region (arena + 65#64) 15 ⋆
     region (arena + 80#64) 57 ⋆ region (arena + 80#64 + 57#64) 119 ⋆ R)) m at hm1
  obtain ⟨Ppad2, hm2⟩ := sep_ex_l.mp (sep_mono
    (fun _ hx => region_to_aligned (n := 56) (by decide) hx)
    (by framecalc using hm1 :
      (region (arena + 80#64) 57 ⋆
        (region lam 48 ⋆ Ppad1 ⋆
         region arena 16 ⋆ region (arena + 65#64) 15 ⋆
         region (arena + 80#64 + 57#64) 119 ⋆ R)) m))
  change ((region letE 56 ⋆ Ppad2) ⋆
    (region lam 48 ⋆ Ppad1 ⋆
     region arena 16 ⋆ region (arena + 65#64) 15 ⋆
     region (arena + 80#64 + 57#64) 119 ⋆ R)) m at hm2
  let FOuter := Ppad2 ⋆ Ppad1 ⋆ region arena 16 ⋆ region (arena + 65#64) 15 ⋆
    region (arena + 80#64 + 57#64) 119 ⋆ R
  have hm3 : (region lam 48 ⋆ region letE 56 ⋆ FOuter) m := by
    dsimp only [FOuter]; framecalc using hm2
  have hlam_sp : region lam 48 =
      (region lam 8 ⋆ region (lam + 8#64) 24 ⋆ region (lam + 32#64) 8 ⋆
       region (lam + 40#64) 1 ⋆ region (lam + 41#64) 7) := by
    rw [show (48 : Nat) = 8 + (24 + (8 + (1 + 7))) from rfl,
      region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide),
      show lam + 8#64 + 24#64 = lam + 32#64 by rw [BitVec.add_assoc]; rfl,
      show lam + 32#64 + 8#64 = lam + 40#64 by rw [BitVec.add_assoc]; rfl,
      show lam + 40#64 + 1#64 = lam + 41#64 by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  have hlet_sp : region letE 56 =
      (region letE 8 ⋆ region (letE + 8#64) 40 ⋆
       region (letE + 48#64) 1 ⋆ region (letE + 49#64) 7) := by
    rw [show (56 : Nat) = 8 + (40 + (1 + 7)) from rfl,
      region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide),
      show letE + 8#64 + 40#64 = letE + 48#64 by rw [BitVec.add_assoc]; rfl,
      show letE + 48#64 + 1#64 = letE + 49#64 by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  rw [hlam_sp, hlet_sp] at hm3
  let FGaps := region (lam + 8#64) 24 ⋆ region (lam + 41#64) 7 ⋆
    region (letE + 8#64) 40 ⋆ region (letE + 49#64) 7 ⋆ FOuter
  obtain ⟨wLamH, hm4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm3 (by dsimp only [FGaps]; ac_rfl) :
      (region lam 8 ⋆ (region (lam + 32#64) 8 ⋆ region (lam + 40#64) 1 ⋆
        region letE 8 ⋆ region (letE + 48#64) 1 ⋆ FGaps)) m))
  change (cell64 lam wLamH ⋆ (region (lam + 32#64) 8 ⋆ region (lam + 40#64) 1 ⋆
    region letE 8 ⋆ region (letE + 48#64) 1 ⋆ FGaps)) m at hm4
  obtain ⟨wLamD, hm5⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm4 (by ac_rfl) :
      (region (lam + 32#64) 8 ⋆ (cell64 lam wLamH ⋆ region (lam + 40#64) 1 ⋆
        region letE 8 ⋆ region (letE + 48#64) 1 ⋆ FGaps)) m))
  change (cell64 (lam + 32#64) wLamD ⋆ (cell64 lam wLamH ⋆ region (lam + 40#64) 1 ⋆
    region letE 8 ⋆ region (letE + 48#64) 1 ⋆ FGaps)) m at hm5
  obtain ⟨bLamBi, hm6⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (sep_cast hm5 (by ac_rfl) :
      (region (lam + 40#64) 1 ⋆ (cell64 lam wLamH ⋆ cell64 (lam + 32#64) wLamD ⋆
        region letE 8 ⋆ region (letE + 48#64) 1 ⋆ FGaps)) m))
  change (cell (t := i8) (lam + 40#64) bLamBi ⋆ (cell64 lam wLamH ⋆ cell64 (lam + 32#64) wLamD ⋆
    region letE 8 ⋆ region (letE + 48#64) 1 ⋆ FGaps)) m at hm6
  obtain ⟨wLetH, hm7⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm6 (by ac_rfl) :
      (region letE 8 ⋆ (cell64 lam wLamH ⋆ cell64 (lam + 32#64) wLamD ⋆
        cell (t := i8) (lam + 40#64) bLamBi ⋆ region (letE + 48#64) 1 ⋆ FGaps)) m))
  change (cell64 letE wLetH ⋆ (cell64 lam wLamH ⋆ cell64 (lam + 32#64) wLamD ⋆
    cell (t := i8) (lam + 40#64) bLamBi ⋆ region (letE + 48#64) 1 ⋆ FGaps)) m at hm7
  obtain ⟨bLetNd, hm8⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (sep_cast hm7 (by ac_rfl) :
      (region (letE + 48#64) 1 ⋆ (cell64 lam wLamH ⋆ cell64 (lam + 32#64) wLamD ⋆
        cell (t := i8) (lam + 40#64) bLamBi ⋆ cell64 letE wLetH ⋆ FGaps)) m))
  change (cell (t := i8) (letE + 48#64) bLetNd ⋆ (cell64 lam wLamH ⋆ cell64 (lam + 32#64) wLamD ⋆
    cell (t := i8) (lam + 40#64) bLamBi ⋆ cell64 letE wLetH ⋆ FGaps)) m at hm8
  clear hm hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7
  unfold Func.wp lk2b_name_level_expr_data_native_body
  let ldVal : BitVec 64 := lkLevelMkData 0x12345678#64 2 false true
  let dAVal : BitVec 64 := (LkExpr.app (LkExpr.bvar 3) (LkExpr.fvar .anonymous)).data
  have hld_eq : lkLevelMkData (0x12345678 : BitVec 64) (2 : BitVec 64).toNat
      (((0 : BitVec 32) &&& 1#32) == 1#32) (((1 : BitVec 32) &&& 1#32) == 1#32) = ldVal := by
    decide
  have hdB_eq : lkExprMkDataFlags ((lkMixHash (7 : BitVec 64) (3 : BitVec 64)).setWidth 32)
      (4 : BitVec 64).toNat (0 : BitVec 32).toNat (0 : BitVec 32) = (LkExpr.bvar 3).data := by
    decide
  have hdF_eq : lkExprMkDataFlags
      ((lkMixHash (13 : BitVec 64) (lkMixHash (0 : BitVec 64) (1723 : BitVec 64))).setWidth 32)
      (0 : BitVec 64).toNat (0 : BitVec 32).toNat (1 : BitVec 32) =
      (LkExpr.fvar .anonymous).data := by
    decide
  have hLamHdr : (1#64 ||| (48#64 <<< 32) ||| (3#64 <<< 48) ||| (6#64 <<< 56)) =
      (lkMkCtorHdr 6 3 9).toWord := by decide
  have hLetHdr : (1#64 ||| (56#64 <<< 32) ||| (4#64 <<< 48) ||| (8#64 <<< 56)) =
      (lkMkCtorHdr 8 4 9).toWord := by decide
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLvlMk; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
      rw [hld_eq]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hLvlData; dsimp only [vals, Arg.val, lkLevelDataSpec]
          rw [ite_eq_left (by decide : isTaggedScalar (1 : BitVec 64) = true)]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hLvlDepth
              dsimp only [vals, Arg.val, lkLevelDepthSpec, lkLevelDataSpec]
              rw [ite_eq_left (by decide : isTaggedScalar (1 : BitVec 64) = true)]
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hExprMk
                      dsimp only [vals, Arg.val, lkExprMkDataSpec]
                      rw [hdB_eq]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hMix
                          dsimp only [vals, Arg.val, lkMixHashSpec]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hMix
                              dsimp only [vals, Arg.val, lkMixHashSpec]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hExprMk
                                  dsimp only [vals, Arg.val, lkExprMkDataSpec]
                                  rw [hdF_eq]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hExprApp
                                      dsimp only [vals, Arg.val, lkExprMkAppDataSpec]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i mS hmS
                                          let hLamH : LeanObjHdr := lkMkCtorHdr 6 3 9
                                          let hLetH : LeanObjHdr := lkMkCtorHdr 8 4 9
                                          have hmS' :
                                              (LeanObjHdr.bytesRep.atPtr lam hLamH ⋆
                                               cell64 (lam + 32#64) dAVal ⋆
                                               cell (t := i8) (lam + 40#64) 1#8 ⋆
                                               LeanObjHdr.bytesRep.atPtr letE hLetH ⋆
                                               cell (t := i8) (letE + 48#64) 1#8 ⋆ FGaps) mS := by
                                            change (cell64 lam (lkMkCtorHdr 6 3 9).toWord ⋆
                                              cell64 (lam + 32#64)
                                                (lkExprMkAppData (LkExpr.bvar 3).data
                                                  (LkExpr.fvar .anonymous).data) ⋆
                                              cell (t := i8) (lam + 40#64) 1#8 ⋆
                                              cell64 letE (lkMkCtorHdr 8 4 9).toWord ⋆
                                              cell (t := i8) (letE + 48#64) 1#8 ⋆ FGaps) mS
                                            rw [← hLamHdr, ← hLetHdr]
                                            framecalc using hmS
                                          apply wp_call_of_spec; apply hApprox
                                          dsimp only [vals, Arg.val, lkExprApproxDepthSpec,
                                            lkExprDataSpec]
                                          refine ⟨hLamH, dAVal,
                                            cell (t := i8) (lam + 40#64) 1#8 ⋆
                                            LeanObjHdr.bytesRep.atPtr letE hLetH ⋆
                                            cell (t := i8) (letE + 48#64) 1#8 ⋆ FGaps, ?_, ?_⟩
                                          · change (LeanObjHdr.bytesRep.atPtr lam hLamH ⋆
                                              cell64 (lam + 8#64 + 24#64) dAVal ⋆ _) mS
                                            rw [show lam + 8#64 + 24#64 = lam + 32#64 by
                                              rw [BitVec.add_assoc]; rfl]
                                            sep_ac hmS'
                                          · rw [show BitVec.ofNat 32 (lkDataApproxDepth dAVal) =
                                              1#32 by decide]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                apply wp_call_of_spec; apply hHasFVar
                                                dsimp only [vals, Arg.val, lkExprHasFVarSpec,
                                                  lkExprDataSpec]
                                                refine ⟨hLamH, dAVal,
                                                  cell (t := i8) (lam + 40#64) 1#8 ⋆
                                                  LeanObjHdr.bytesRep.atPtr letE hLetH ⋆
                                                  cell (t := i8) (letE + 48#64) 1#8 ⋆ FGaps, ?_, ?_⟩
                                                · change (LeanObjHdr.bytesRep.atPtr lam hLamH ⋆
                                                    cell64 (lam + 8#64 + 24#64) dAVal ⋆ _) mS
                                                  rw [show lam + 8#64 + 24#64 = lam + 32#64 by
                                                    rw [BitVec.add_assoc]; rfl]
                                                  sep_ac hmS'
                                                · rw [ite_eq_left
                                                    (by decide : lkDataHasFVar dAVal = true)]
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hBvr
                                                      dsimp only [vals, Arg.val,
                                                        lkExprLooseBVarRangeSpec, lkExprDataSpec]
                                                      refine ⟨hLamH, dAVal,
                                                        cell (t := i8) (lam + 40#64) 1#8 ⋆
                                                        LeanObjHdr.bytesRep.atPtr letE hLetH ⋆
                                                        cell (t := i8) (letE + 48#64) 1#8 ⋆ FGaps,
                                                        ?_, ?_⟩
                                                      · change
                                                          (LeanObjHdr.bytesRep.atPtr lam hLamH ⋆
                                                           cell64 (lam + 8#64 + 24#64) dAVal ⋆ _) mS
                                                        rw [show lam + 8#64 + 24#64 = lam + 32#64 by
                                                          rw [BitVec.add_assoc]; rfl]
                                                        sep_ac hmS'
                                                      · rw [show BitVec.ofNat 64
                                                            (lkDataLooseBVarRange dAVal) =
                                                            4#64 by decide]
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            apply wp_call_of_spec; apply hBi
                                                            dsimp only [vals, Arg.val,
                                                              lkExprBinderInfoSpec]
                                                            refine ⟨hlam_ns, hLamH,
                                                              cell64 (lam + 32#64) dAVal ⋆
                                                              LeanObjHdr.bytesRep.atPtr letE hLetH ⋆
                                                              cell (t := i8) (letE + 48#64) 1#8 ⋆
                                                              FGaps, ?_⟩
                                                            rw [ite_eq_left (Or.inl (by decide :
                                                              hLamH.tag = 6#8))]
                                                            refine ⟨1#8, ?_, ?_⟩
                                                            · change (LeanObjHdr.bytesRep.atPtr
                                                                lam hLamH ⋆
                                                                cell (t := i8) (lam + 40#64) 1#8 ⋆
                                                                _) mS
                                                              sep_ac hmS'
                                                            · sym =>
                                                                fsteps_nogrp
                                                                ftactic =>
                                                                  apply wp_call_of_spec; apply hNd
                                                                  dsimp only [vals, Arg.val,
                                                                    lkExprLetNondepSpec]
                                                                  refine ⟨hlet_ns, hLetH,
                                                                    LeanObjHdr.bytesRep.atPtr lam
                                                                      hLamH ⋆
                                                                    cell64 (lam + 32#64) dAVal ⋆
                                                                    cell (t := i8) (lam + 40#64)
                                                                      1#8 ⋆ FGaps, ?_⟩
                                                                  rw [ite_eq_left (by decide :
                                                                    hLetH.tag = 8#8)]
                                                                  refine ⟨1#8, ?_, ?_⟩
                                                                  · change
                                                                      (LeanObjHdr.bytesRep.atPtr
                                                                        letE hLetH ⋆
                                                                       cell (t := i8)
                                                                        (letE + 48#64) 1#8 ⋆ _) mS
                                                                    sep_ac hmS'
                                                                  · sym =>
                                                                      fsteps
                                                                      tactic =>
                                                                        exact Eq.mpr
                                                                          (congrArg
                                                                            (fun v => Q (v, ()) mS)
                                                                            (by decide))
                                                                          (hQ mS)

private theorem lk2b_replace_cache_native_wp (Γ : Env)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hHash : Γ.Has "lk_rep_hash" lkRepHashSpec)
    (hInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hLookup : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec) :
    ∀ xs m Q X, replaceDrvSpec xs m Q X →
      Func.wp Γ lk2b_replace_cache_native.body xs m Q X := by
  dsimp [lk2b_replace_cache_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  let obj := arena + 16#64 + (arena &&& 1#64)
  let sh := arena + 32#64 + (arena &&& 1#64)
  let c := arena + 64#64
  have ⟨hobj_ne0, hobj_ns⟩ := aligned_nskip arena 16#64 (by decide) (by decide)
    (by show arena.toNat + 16 + 1 < 2 ^ 64; omega)
  have ⟨hsh_ne0, hsh_ns⟩ := aligned_nskip arena 32#64 (by decide) (by decide)
    (by show arena.toNat + 32 + 1 < 2 ^ 64; omega)
  have hm0 : (region arena 512 ⋆ R) m := hm
  rw [show (512 : Nat) = 16 + (9 + (7 + (9 + (23 + (408 + 40))))) from rfl] at hm0
  rw [region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide)] at hm0
  have ha25 : arena + 16#64 + 9#64 = arena + 25#64 := by rw [BitVec.add_assoc]; rfl
  have ha32 : arena + 25#64 + 7#64 = arena + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha41 : arena + 32#64 + 9#64 = arena + 41#64 := by rw [BitVec.add_assoc]; rfl
  have ha64 : arena + 41#64 + 23#64 = c := by rw [BitVec.add_assoc]; rfl
  rw [ha25, ha32, ha41, ha64] at hm0
  obtain ⟨Ppad1, hm1⟩ := sep_ex_l.mp (sep_mono
    (fun _ hx => region_to_aligned (n := 8) (by decide) hx)
    (by framecalc using hm0 :
      (region (arena + 16#64) 9 ⋆
        (region arena 16 ⋆ region (arena + 25#64) 7 ⋆
         region (arena + 32#64) 9 ⋆ region (arena + 41#64) 23 ⋆
         region c 408 ⋆ region (c + 408#64) 40 ⋆ R)) m))
  change ((region obj 8 ⋆ Ppad1) ⋆
    (region arena 16 ⋆ region (arena + 25#64) 7 ⋆
     region (arena + 32#64) 9 ⋆ region (arena + 41#64) 23 ⋆
     region c 408 ⋆ region (c + 408#64) 40 ⋆ R)) m at hm1
  obtain ⟨Ppad2, hm2⟩ := sep_ex_l.mp (sep_mono
    (fun _ hx => region_to_aligned (n := 8) (by decide) hx)
    (by framecalc using hm1 :
      (region (arena + 32#64) 9 ⋆
        (region obj 8 ⋆ Ppad1 ⋆
         region arena 16 ⋆ region (arena + 25#64) 7 ⋆ region (arena + 41#64) 23 ⋆
         region c 408 ⋆ region (c + 408#64) 40 ⋆ R)) m))
  change ((region sh 8 ⋆ Ppad2) ⋆
    (region obj 8 ⋆ Ppad1 ⋆
     region arena 16 ⋆ region (arena + 25#64) 7 ⋆ region (arena + 41#64) 23 ⋆
     region c 408 ⋆ region (c + 408#64) 40 ⋆ R)) m at hm2
  let FOuter := Ppad2 ⋆ Ppad1 ⋆ region arena 16 ⋆ region (arena + 25#64) 7 ⋆
    region (arena + 41#64) 23 ⋆ region (c + 408#64) 40 ⋆ R
  obtain ⟨wObj, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (by dsimp only [FOuter]; framecalc using hm2 :
      (region obj 8 ⋆ (region sh 8 ⋆ region c 408 ⋆ FOuter)) m))
  change (cell64 obj wObj ⋆ (region sh 8 ⋆ region c 408 ⋆ FOuter)) m at hm3
  obtain ⟨wSh, hm4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm3 (by ac_rfl) :
      (region sh 8 ⋆ (cell64 obj wObj ⋆ region c 408 ⋆ FOuter)) m))
  change (cell64 sh wSh ⋆ (cell64 obj wObj ⋆ region c 408 ⋆ FOuter)) m at hm4
  clear hm hm0 hm1 hm2 hm3
  unfold Func.wp lk2b_replace_cache_native_body
  let hObj : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hSh : LeanObjHdr := { rc := 2#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  have hObjW : (1#64 ||| (16#64 <<< 32) ||| (5#64 <<< 56)) = hObj.toWord := by decide
  have hShW : (2#64 ||| (16#64 <<< 32) ||| (5#64 <<< 56)) = hSh.toWord := by decide
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hmS
      have hmS' : (LeanObjHdr.bytesRep.atPtr obj hObj ⋆ LeanObjHdr.bytesRep.atPtr sh hSh ⋆
          region c 408 ⋆ FOuter) m1 := by
        change (cell64 obj hObj.toWord ⋆ cell64 sh hSh.toWord ⋆ region c 408 ⋆ FOuter) m1
        rw [← hObjW, ← hShW]; framecalc using hmS
      apply wp_call_of_spec; apply hUnsh
      dsimp only [vals, Arg.val, lkIsLikelyUnsharedSpec, lkIsExclusiveSpec]
      rw [ite_eq_right (by simp [hobj_ne0, hobj_ns])]
      refine ⟨hObj, LeanObjHdr.bytesRep.atPtr sh hSh ⋆ region c 408 ⋆ FOuter,
        by change (LeanObjHdr.bytesRep.atPtr obj hObj ⋆ _) m1; sep_ac hmS', ?_⟩
      rw [ite_eq_left (by decide : (hObj.rc == 1#32) = true)]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hUnsh
          dsimp only [vals, Arg.val, lkIsLikelyUnsharedSpec, lkIsExclusiveSpec]
          rw [ite_eq_right (by simp [hsh_ne0, hsh_ns])]
          refine ⟨hSh, LeanObjHdr.bytesRep.atPtr obj hObj ⋆ region c 408 ⋆ FOuter,
            by change (LeanObjHdr.bytesRep.atPtr sh hSh ⋆ _) m1; sep_ac hmS', ?_⟩
          rw [ite_eq_right (by decide : (hSh.rc == 1#32) ≠ true)]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, lkRepCacheInitSpec]
              refine ⟨LeanObjHdr.bytesRep.atPtr obj hObj ⋆ LeanObjHdr.bytesRep.atPtr sh hSh ⋆
                FOuter, by change (region c 408 ⋆ _) m1; sep_ac hmS', fun m2 hm2 => ?_⟩
              let emptySlots := List.replicate 16 (⟨0#64, 0#32, 0#32, 1#64⟩ : LkRepEntryVal)
              obtain ⟨mA, mB, hu, hd, ⟨_, hA⟩, hB⟩ := sep_iff.mp hm2
              have hm2' : (lkRepEntriesMem c emptySlots ⋆ cell64 (c + 384#64) c ⋆
                  cell64 (c + 392#64) 15#64 ⋆ cell64 (c + 400#64) 0#64 ⋆
                  (LeanObjHdr.bytesRep.atPtr obj hObj ⋆ LeanObjHdr.bytesRep.atPtr sh hSh ⋆
                   FOuter)) m2 := by
                have htmp := sep_iff.mpr ⟨mA, mB, hu, hd, hA, hB⟩
                framecalc using htmp
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hLookup
                  dsimp only [vals, Arg.val, lkRepCacheLookupSpec]
                  rw [ite_eq_right (by decide : (0x1000 : BitVec 64) ≠ 0#64)]
                  refine ⟨c, 15#64, 0#64, emptySlots,
                    LeanObjHdr.bytesRep.atPtr obj hObj ⋆ LeanObjHdr.bytesRep.atPtr sh hSh ⋆ FOuter,
                    by decide, by decide, by framecalc using hm2', ?_⟩
                  rw [show lkRepProbeLookup emptySlots (15#64).toNat (0x1000 : BitVec 64)
                      (2 : BitVec 32)
                      (lkRepHash (0x1000 : BitVec 64) (2 : BitVec 32) &&& 15#64).toNat
                      emptySlots.length = 0#64 by decide]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkRepHashSpec]
                      have hslot :
                          lkRepHash (0x1000 : BitVec 64) (2 : BitVec 32) &&& 15#64 = 15#64 := by
                        decide
                      have hm2_sp := hm2'
                      rw [lkRepEntriesMem_split_at c emptySlots 15 (by decide)] at hm2_sp
                      unfold LkRepEntryVal.atPtr at hm2_sp
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m3 hm3
                          let hitEnt : LkRepEntryVal := ⟨0x1000#64, 2#32, 0#32, 0x2000#64⟩
                          let slots1 := emptySlots.take 15 ++ [hitEnt]
                          have hslots1_mem :
                              (lkRepEntriesMem c slots1 ⋆ cell64 (c + 384#64) c ⋆
                               cell64 (c + 392#64) 15#64 ⋆ cell64 (c + 400#64) 0#64 ⋆
                               (LeanObjHdr.bytesRep.atPtr obj hObj ⋆
                                LeanObjHdr.bytesRep.atPtr sh hSh ⋆ FOuter)) m3 := by
                            have hsp1 := lkRepEntriesMem_split_at c slots1 15 (by decide)
                            have htk : slots1.take 15 = emptySlots.take 15 := rfl
                            have hdp : slots1.drop 16 = [] := rfl
                            have hgt : slots1[15] = hitEnt := rfl
                            have hpad : emptySlots[15].pad = 0#32 := rfl
                            have hdp0 : emptySlots.drop 16 = [] := rfl
                            rw [hdp0, lkRepEntriesMem, hpad] at hm3
                            rw [hsp1, htk, hdp, hgt, lkRepEntriesMem, sep_emp]
                            unfold LkRepEntryVal.atPtr hitEnt; dsimp only
                            framecalc using hm3
                          apply wp_call_of_spec; apply hLookup
                          dsimp only [vals, Arg.val, lkRepCacheLookupSpec]
                          rw [ite_eq_right (by decide : (0x1000 : BitVec 64) ≠ 0#64)]
                          refine ⟨c, 15#64, 0#64, slots1,
                            LeanObjHdr.bytesRep.atPtr obj hObj ⋆
                            LeanObjHdr.bytesRep.atPtr sh hSh ⋆ FOuter,
                            by decide, by decide, by framecalc using hslots1_mem, ?_⟩
                          rw [show lkRepProbeLookup slots1 (15#64).toNat (0x1000 : BitVec 64)
                              (2 : BitVec 32)
                              (lkRepHash (0x1000 : BitVec 64) (2 : BitVec 32) &&& 15#64).toNat
                              slots1.length = 0x2000#64 by decide]
                          sym => fsteps

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem lk2bDataNative_checkAcyclic : lk2bDataNativeMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem lk2bReplaceNative_checkAcyclic : lk2bReplaceNativeMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem lk2bDataNativeSpecs_sigs :
    lk2bDataNativeSpecs.map SpecEntry.sig = lk2bDataNativeMod.fns.map Fn.sig := by
  rfl

private theorem lk2bReplaceNativeSpecs_sigs :
    lk2bReplaceNativeSpecs.map SpecEntry.sig = lk2bReplaceNativeMod.fns.map Fn.sig := by
  rfl

private theorem lk2bDataNative_allFns_wf : AllFns Fn.Wf lk2bDataNativeMod.fns := by
  simp only [AllFns, lk2bDataNativeMod, lk2bDataNativeFns]
  exact ⟨lk_obj_tag_wf, lk_ctor_get_uint8_wf, lk_expr_data_wf,
    lk_mix_hash_wf, lk_mix_hash32_wf,
    lk_level_mk_data_wf, lk_level_data_wf, lk_level_depth_wf,
    lk_expr_mk_data_wf, lk_expr_mk_app_data_wf,
    lk_expr_approx_depth_wf, lk_expr_has_fvar_wf, lk_expr_loose_bvar_range_wf,
    lk_expr_binder_info_wf, lk_expr_let_nondep_wf,
    lk2b_name_level_expr_data_native_wf, trivial⟩

private theorem lk2bReplaceNative_allFns_wf : AllFns Fn.Wf lk2bReplaceNativeMod.fns := by
  simp only [AllFns, lk2bReplaceNativeMod, lk2bReplaceNativeFns]
  exact ⟨lk_is_exclusive_wf, lk_is_likely_unshared_wf,
    lk_rep_hash_wf, lk_rep_cache_init_wf, lk_rep_cache_lookup_wf,
    lk2b_replace_cache_native_wf, trivial⟩

private theorem lk2bDataNativeSegCert :
    SegCert [] lk2bDataNativeFns lk2bDataNativeSpecs := by
  intro Γ _ hOwn
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hED : Γ.Has "lk_expr_data" lkExprDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMix : Γ.Has "lk_mix_hash" lkMixHashSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLvlMk : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLvlData : Γ.Has "lk_level_data" lkLevelDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLvlDepth : Γ.Has "lk_level_depth" lkLevelDepthSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hExprMk : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hExprApp : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hApprox : Γ.Has "lk_expr_approx_depth" lkExprApproxDepthSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hBi : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNd : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lk2bDataNativeFns, lk2bDataNativeSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_data_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mix_hash_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mix_hash32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_data_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_data_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_depth_wp Γ hLvlData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_data_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_app_data_wp Γ hMix32⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_approx_depth_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_fvar_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_loose_bvar_range_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_binder_info_wp Γ hTag hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_let_nondep_wp Γ hTag hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk2b_name_level_expr_data_native_wp Γ hMix hLvlMk hLvlData hLvlDepth
      hExprMk hExprApp hApprox hHasFVar hBvr hBi hNd⟩,
    trivial⟩

private theorem lk2bReplaceNativeSegCert :
    SegCert [] lk2bReplaceNativeFns lk2bReplaceNativeSpecs := by
  intro Γ _ hOwn
  have hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bReplaceNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bReplaceNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHash : Γ.Has "lk_rep_hash" lkRepHashSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bReplaceNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bReplaceNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLookup : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2bReplaceNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lk2bReplaceNativeFns, lk2bReplaceNativeSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_likely_unshared_wp Γ hExcl⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rep_hash_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rep_cache_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rep_cache_lookup_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk2b_replace_cache_native_wp Γ hUnsh hHash hInit hLookup⟩,
    trivial⟩

private theorem lk2bDataNativeMod_moduleOk : ModuleOk lk2bDataNativeEnv lk2bDataNativeMod :=
  ModuleOk.ofCanonicalSigs lk2bDataNative_checkAcyclic lk2bDataNative_allFns_wf
    lk2bDataNativeSpecs_sigs (fun Γ hOwn => lk2bDataNativeSegCert Γ (Env.Sat.nil Γ) hOwn)

private theorem lk2bReplaceNativeMod_moduleOk :
    ModuleOk lk2bReplaceNativeEnv lk2bReplaceNativeMod :=
  ModuleOk.ofCanonicalSigs lk2bReplaceNative_checkAcyclic lk2bReplaceNative_allFns_wf
    lk2bReplaceNativeSpecs_sigs (fun Γ hOwn => lk2bReplaceNativeSegCert Γ (Env.Sat.nil Γ) hOwn)

private def lk2bDataUnit : QbeUnit :=
  ⟨lk2bDataNativeMod, lk2bDataNativeEnv, lk2bDataNativeMod_moduleOk⟩

private def lk2bReplaceUnit : QbeUnit :=
  ⟨lk2bReplaceNativeMod, lk2bReplaceNativeEnv, lk2bReplaceNativeMod_moduleOk⟩

/-! ## 3. Arch-Free `NativeProc` Contracts -/

private def dataAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[256]
private def dataDom : NativeDom := nativeArenaDom dataAbi
private def dataPost : NativePost := fun _ obs => obs.rc = 0x202714008AD#64

private def replaceAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[512]
private def replaceDom : NativeDom := nativeArenaDom replaceAbi
private def replacePost : NativePost := fun _ obs => obs.rc = 0x2001#64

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

private theorem lk2bDataNativeEnv_sat : lk2bDataNativeEnv.Sat lk2bDataNativeSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic lk2bDataNative_checkAcyclic (by
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using
      congrArg (List.map Prod.fst) lk2bDataNativeSpecs_sigs))

private theorem lk2bReplaceNativeEnv_sat : lk2bReplaceNativeEnv.Sat lk2bReplaceNativeSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic lk2bReplaceNative_checkAcyclic (by
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using
      congrArg (List.map Prod.fst) lk2bReplaceNativeSpecs_sigs))

private theorem lk2bDataNative_fn_sound {fn : Fn} (hfn : fn ∈ lk2bDataNativeMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lk2bDataNativeEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lk2bDataNativeEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic lk2bDataNative_checkAcyclic)
    (lk2bDataNativeSegCert lk2bDataNativeEnv (Env.Sat.nil lk2bDataNativeEnv) lk2bDataNativeEnv_sat)
    fn hfn xs m Q X hspec

private theorem lk2bReplaceNative_fn_sound {fn : Fn} (hfn : fn ∈ lk2bReplaceNativeMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lk2bReplaceNativeEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lk2bReplaceNativeEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic lk2bReplaceNative_checkAcyclic)
    (lk2bReplaceNativeSegCert lk2bReplaceNativeEnv (Env.Sat.nil lk2bReplaceNativeEnv)
      lk2bReplaceNativeEnv_sat)
    fn hfn xs m Q X hspec

private theorem data_callSpec :
    QbeCallSpec lk2bDataUnit "lk2b_name_level_expr_data_native" dataAbi dataDom dataPost := by
  have hmem : lk2b_name_level_expr_data_native ∈ lk2bDataNativeFns := by
    dsimp only [lk2bDataNativeFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  refine ⟨lk2b_name_level_expr_data_native.body, hmem, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ hnw m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  have hp_fit : p.toNat + 256 < 2 ^ 64 := by
    have h0 := hnw (p, List.replicate 256 0) List.mem_cons_self
    dsimp only at h0; rw [List.length_replicate] at h0; exact h0
  apply lk2bDataNative_fn_sound (fn := lk2b_name_level_expr_data_native) hmem
  apply (lk2bDataNativeEnv_sat.has
    (e := ⟨"lk2b_name_level_expr_data_native", [i64], [i64], dataDrvSpec, false⟩)
    (by
      dsimp only [lk2bDataNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) dataDrvSpec_xfree)
  exact ⟨arenaMem inBufs, hp_fit, arena_region hm, fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

private theorem replace_callSpec :
    QbeCallSpec lk2bReplaceUnit "lk2b_replace_cache_native"
      replaceAbi replaceDom replacePost := by
  have hmem : lk2b_replace_cache_native ∈ lk2bReplaceNativeFns := by
    dsimp only [lk2bReplaceNativeFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  refine ⟨lk2b_replace_cache_native.body, hmem, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ hnw m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  have hp_fit : p.toNat + 512 < 2 ^ 64 := by
    have h0 := hnw (p, List.replicate 512 0) List.mem_cons_self
    dsimp only at h0; rw [List.length_replicate] at h0; exact h0
  apply lk2bReplaceNative_fn_sound (fn := lk2b_replace_cache_native) hmem
  apply (lk2bReplaceNativeEnv_sat.has
    (e := ⟨"lk2b_replace_cache_native", [i64], [i64], replaceDrvSpec, false⟩)
    (by
      dsimp only [lk2bReplaceNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) replaceDrvSpec_xfree)
  exact ⟨arenaMem inBufs, hp_fit, arena_region hm, fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

private def dataProc : NativeProc :=
  { unit := lk2bDataUnit, fn := "lk2b_name_level_expr_data_native", abi := dataAbi,
    dom := dataDom, post := dataPost, spec := data_callSpec }

private def replaceProc : NativeProc :=
  { unit := lk2bReplaceUnit, fn := "lk2b_replace_cache_native", abi := replaceAbi,
    dom := replaceDom, post := replacePost, spec := replace_callSpec }

private theorem dataDom_empty : dataDom #[] = true := rfl
private theorem replaceDom_empty : replaceDom #[] = true := rfl

/-! ## 4. Closed Zero-Hypothesis AAPCS64 AArch64 `byteSem` Realizations (`<= std3`) -/

open scoped LeanQbe.T in
linked_seg_cert! lk2bDataArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2bDataNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T in
linked_seg_cert! lk2bReplaceArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2bReplaceNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

private def lk2bDataExports : List Sym := ["lk2b_name_level_expr_data_native"]
private def lk2bReplaceExports : List Sym := ["lk2b_replace_cache_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2bDataArm64Img := (LeanQbe.T.LinkedCert.code lk2bDataArm64Cert)
  exports ["lk2b_name_level_expr_data_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2bReplaceArm64Img := (LeanQbe.T.LinkedCert.code lk2bReplaceArm64Cert)
  exports ["lk2b_replace_cache_native"]

theorem lk2bDataArm64_abiClean : abiClean lk2bDataArm64Cert.code = true := by t_kernel_rfl
theorem lk2bReplaceArm64_abiClean : abiClean lk2bReplaceArm64Cert.code = true := by t_kernel_rfl

private theorem lk2bDataArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2bDataArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2bDataArm64Img.core base).prog = true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

private theorem lk2bReplaceArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2bReplaceArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2bReplaceArm64Img.core base).prog = true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2b` Name/Level/Expr Data. -/
private noncomputable def lk2bDataArm64Real : Realization byteSem lk2bDataUnit :=
  realizeLinked lk2bDataUnit lk2bDataArm64Cert (by decide) lk2bDataArm64Img.image
    lk2bDataExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2bDataArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2bDataArm64Img.core)
    lk2bDataArm64Img.hosts lk2bDataArm64_abiClean lk2bDataArm64_noLitAddr

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2b` 16-slot `replace_cache`. -/
private noncomputable def lk2bReplaceArm64Real : Realization byteSem lk2bReplaceUnit :=
  realizeLinked lk2bReplaceUnit lk2bReplaceArm64Cert (by decide) lk2bReplaceArm64Img.image
    lk2bReplaceExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2bReplaceArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2bReplaceArm64Img.core)
    lk2bReplaceArm64Img.hosts lk2bReplaceArm64_abiClean lk2bReplaceArm64_noLitAddr

theorem lk2b_data_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : dataDom ins = true)
    (r : lk2bDataArm64Img.image.Returns byteSem
      "lk2b_name_level_expr_data_native" dataAbi ins obs) :
    obs.rc = 0x202714008AD#64 :=
  NativeProc.post_of_returns
    (lk2bDataArm64Real.returns (P := dataProc) List.mem_cons_self hdom r)

theorem lk2b_data_arm64_consistent :
    ¬ QbeCallSpec lk2bDataUnit "lk2b_name_level_expr_data_native" dataAbi dataDom
        (fun _ _ => False) :=
  lk2bDataArm64Real.consistent (P := dataProc) List.mem_cons_self dataDom_empty

theorem lk2b_data_arm64_exists_run :
    ∃ obs, lk2bDataArm64Img.image.Returns byteSem
        "lk2b_name_level_expr_data_native" dataAbi #[] obs ∧
      obs.rc = 0x202714008AD#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2bDataArm64Real.exists_returns (P := dataProc) List.mem_cons_self dataDom_empty
  exact ⟨obs, hret, hpost⟩

theorem lk2b_replace_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : replaceDom ins = true)
    (r : lk2bReplaceArm64Img.image.Returns byteSem "lk2b_replace_cache_native" replaceAbi ins obs) :
    obs.rc = 0x2001#64 :=
  NativeProc.post_of_returns
    (lk2bReplaceArm64Real.returns (P := replaceProc) List.mem_cons_self hdom r)

theorem lk2b_replace_arm64_consistent :
    ¬ QbeCallSpec lk2bReplaceUnit "lk2b_replace_cache_native" replaceAbi replaceDom
        (fun _ _ => False) :=
  lk2bReplaceArm64Real.consistent (P := replaceProc) List.mem_cons_self replaceDom_empty

theorem lk2b_replace_arm64_exists_run :
    ∃ obs, lk2bReplaceArm64Img.image.Returns byteSem
        "lk2b_replace_cache_native" replaceAbi #[] obs ∧
      obs.rc = 0x2001#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2bReplaceArm64Real.exists_returns (P := replaceProc) List.mem_cons_self replaceDom_empty
  exact ⟨obs, hret, hpost⟩

#assert_std3 lk2bDataNativeMod_moduleOk
#assert_std3 lk2bReplaceNativeMod_moduleOk
#assert_std3 data_callSpec
#assert_std3 replace_callSpec

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name :=
    [ ``lk2bDataArm64_abiClean, ``lk2bReplaceArm64_abiClean
    , ``lk2b_data_arm64_end_to_end, ``lk2b_data_arm64_consistent, ``lk2b_data_arm64_exists_run
    , ``lk2b_replace_arm64_end_to_end, ``lk2b_replace_arm64_consistent
    , ``lk2b_replace_arm64_exists_run ]
  for nm in targets do
    let some ci := env.find? nm | throwError "missing {nm}"
    if ci.isUnsafe then
      throwError "unsafe declaration {nm}"
    let axs ← Lean.collectAxioms nm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "disallowed axioms in {nm}: {bad.toList}"

end LeanQbeTest.T.Lk2bCoreArm64Test

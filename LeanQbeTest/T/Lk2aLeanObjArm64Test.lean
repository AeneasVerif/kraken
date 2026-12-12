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
import LeanQbe.T.Std.Alloc.Spec.Base
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Std.Alloc.Growable.Proofs.c0_mheap_init
import LeanQbe.T.Std.BigNum.Src.BigInt
import LeanQbe.T.Std.BigNum.Spec
import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
import LeanQbe.T.Std.BigNum.LeanNat.Spec
import LeanQbe.T.Std.BigNum.LeanNat.Proofs.ArithProofs
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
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
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap

/-!
# End-to-End AAPCS64 AArch64 `byteSem` Native Realization for `LK-2a` (`Lk2aLeanObjArm64Test`)

Strictly arch-isolated leaf test (`0` x86-64 / `Kraken.X64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`):
1. Certifies the `13`-fn `lk2aRcNativeMod` (`c0_mheap_init`, `lk_rt_init`, `lk_set_non_heap_header`,
   `lk_is_persistent`, `lk_is_exclusive`, `lk_is_exclusive_obj`, `lk_is_shared`,
   `lk_is_mt_or_sticky`, `lk_inc_n`, `lk_inc`, `lk_dec_ref_inline`, `lk_sarray_elem_size`,
   `lk2a_rc_bands_native`) exercising exact upstream `lean.h` v4.37.0 RC bands, ST overflow freeze
   to `LK_RC_STUCK_ST = 0x80010000u`, persistent `m_rc = 0` no-op, `lk_is_exclusive` vs
   `lk_is_exclusive_obj` on scalars, and `LkSArray` linear-mark `0x7F` masking.
2. Certifies the `14`-fn `lk2aBridgeNativeMod` (`bi_pool_init`, `bi_from_mag1`, `ln_from_u64`,
   `ln_to_u64_sat`, `lk_box`, `lk_nat_to_u64_sat`, `lk_nat_to_ln`, `lk_rb_empty`, `lk_rb_is_empty`,
   `lk_hash_u64`, `lk_rcache16_slot`, `lk_rcache16_init`, `lk_rcache16_lookup`,
   `lk2a_bridge_cont_native`) exercising the `2^63 - 1` `LK_MAX_SMALL_NAT` bridge to `LeanNat` plus
   `RbMap` and `LkReplaceCache16`.
3. Builds closed, host-free AAPCS64 AArch64 `byteSem` `Realization`s and proves `end_to_end`,
   `consistent`, `exists_run` plus `#assert_std3` axiom checks!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk2aLeanObjArm64Test

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Src.BigInt LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.LeanNat LeanQbe.T.Std.BigNum.LeanNat.Src
open LeanQbe.T.Std.BigNum.LeanNat.Proofs
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Kraken.X64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "Lk2aLeanObjArm64Test leaked X64 imports: {x64.toList}"

/-! ## 1. Verified C0 Native Entry Drivers Over `LK-2a` Runtime & Containers -/

c0_decl! (wf := true) lk2aNatDrv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_hash_map.h\"

extern void lk_rt_init(LkRuntime *rt);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern u32 lk_is_persistent(u64 o);
extern u32 lk_is_exclusive(u64 o);
extern u32 lk_is_exclusive_obj(u64 o);
extern u32 lk_is_shared(u64 o);
extern u32 lk_is_mt_or_sticky(u64 o);
extern void lk_inc_n(u64 o, u64 n);
extern void lk_inc(u64 o);
extern void lk_dec_ref_inline(u64 o);
extern u32 lk_sarray_elem_size(u64 o);

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 ln_to_u64_sat(BiPool *pool, u64 a);
extern u64 lk_box(u64 n);
extern u64 lk_nat_to_u64_sat(u64 o);
extern u64 lk_nat_to_ln(BiPool *pool, u64 o);
extern u64 lk_rb_empty(void);
extern u32 lk_rb_is_empty(u64 t);
extern u64 lk_rcache16_slot(u64 key);
extern void lk_rcache16_init(LkReplaceCache16 *c);
extern u64 lk_rcache16_lookup(LkReplaceCache16 *c, u64 key);

u64 lk2a_rc_bands_native(u64 arena) {
  LkRuntime *rt = (LkRuntime *)arena;
  u64 obj = arena + 1632ULL + (arena & 1ULL);
  u64 pers = arena + 1648ULL + (arena & 1ULL);
  u64 sa = arena + 1664ULL + (arena & 1ULL);
  lk_rt_init(rt);
  *(u64 *)obj = 1ULL | (16ULL << 32ULL) | (5ULL << 56ULL);
  lk_set_non_heap_header(pers, 8u, 7u, 0u);
  *(u64 *)sa = 1ULL | (24ULL << 32ULL) | (132ULL << 48ULL) | (248ULL << 56ULL);
  u64 e0 = (u64)lk_is_exclusive(obj);
  lk_inc(obj);
  u64 sh1 = (u64)lk_is_shared(obj);
  u64 e1 = (u64)lk_is_exclusive(obj);
  lk_dec_ref_inline(obj);
  u64 e2 = (u64)lk_is_exclusive(obj);
  lk_inc_n(obj, 0x7FFFFFFFULL);
  u64 st1 = (u64)lk_is_mt_or_sticky(obj);
  u64 p1 = (u64)lk_is_persistent(obj);
  lk_inc(obj);
  lk_dec_ref_inline(obj);
  u64 st2 = (u64)lk_is_mt_or_sticky(obj);
  u64 p0 = (u64)lk_is_persistent(pers);
  lk_inc(pers);
  lk_dec_ref_inline(pers);
  u64 p2 = (u64)lk_is_persistent(pers);
  u64 sc = (42ULL << 1ULL) | 1ULL;
  u64 exSc = (u64)lk_is_exclusive(sc);
  u64 exObjSc = (u64)lk_is_exclusive_obj(sc);
  u64 esz = (u64)lk_sarray_elem_size(sa);
  return e0 | (sh1 << 1ULL) | (e1 << 2ULL) | (e2 << 3ULL) |
         (st1 << 4ULL) | (p1 << 5ULL) | (st2 << 6ULL) | (p0 << 7ULL) |
         (p2 << 8ULL) | (exSc << 9ULL) | (exObjSc << 10ULL) | (esz << 12ULL);
}

u64 lk2a_bridge_cont_native(u64 arena) {
  BiPool *pool = (BiPool *)arena;
  u64 *buf = (u64 *)(arena + 40ULL);
  if (bi_pool_init(pool, buf, 16ULL, 6ULL) != 1ULL) {
    return 0ULL;
  }
  u64 o = lk_box(0x7FFFFFFFFFFFFFFFULL);
  if (lk_nat_to_u64_sat(o) != 0x7FFFFFFFFFFFFFFFULL) {
    return 0ULL;
  }
  u64 h = lk_nat_to_ln(pool, o);
  if (ln_to_u64_sat(pool, h) != 0x7FFFFFFFFFFFFFFFULL) {
    return 0ULL;
  }
  u64 t = lk_rb_empty();
  u64 emp = (u64)lk_rb_is_empty(t);
  LkReplaceCache16 *rc = (LkReplaceCache16 *)(arena + 256ULL);
  lk_rcache16_init(rc);
  u64 miss = lk_rcache16_lookup(rc, 42ULL);
  u64 s = lk_rcache16_slot(42ULL);
  rc->keys[s] = 42ULL;
  rc->vals[s] = 99ULL;
  u64 hit = lk_rcache16_lookup(rc, 42ULL);
  if (miss != 0ULL) {
    return 0ULL;
  }
  return (emp << 8ULL) | hit;
}
"

private def lk2aRcNativeFns : List Fn :=
  [ c0_mheap_init, lk_rt_init, lk_set_non_heap_header
  , lk_is_persistent, lk_is_exclusive, lk_is_exclusive_obj
  , lk_is_shared, lk_is_mt_or_sticky
  , lk_inc_n, lk_inc, lk_dec_ref_inline, lk_sarray_elem_size
  , lk2a_rc_bands_native ]

private def lk2aRcNativeMod : LeanQbe.T.Module :=
  { fns := lk2aRcNativeFns, externs := [], exits := [] }

private def lk2aBridgeNativeFns : List Fn :=
  [ bn_trim, bn_copy, bi_pool_init, bi_from_mag1, bi_pack_limbs
  , ln_from_u64, ln_to_u64_sat, ln_from_le_limbs
  , lk_box, lk_nat_to_u64_sat, lk_nat_to_ln
  , lk_rb_empty, lk_rb_is_empty
  , lk_hash_u64, lk_rcache16_slot, lk_rcache16_init, lk_rcache16_lookup
  , lk2a_bridge_cont_native ]

private def lk2aBridgeNativeMod : LeanQbe.T.Module :=
  { fns := lk2aBridgeNativeFns, externs := [], exits := [] }

#guard lk2aRcNativeMod.fns.length == 13
#guard lk2aRcNativeMod.checkAcyclic == true
#guard lk2aBridgeNativeMod.fns.length == 18
#guard lk2aBridgeNativeMod.checkAcyclic == true

/-! ## 2. FrameCalc WP Proofs, `ModuleOk`, & `QbeUnit` (`<= std3`) -/

private def rcDrvSpec : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      arena.toNat + 2080 < 2 ^ 64 ∧
      (region arena 2080 ⋆ R) m ∧
      ∀ m', Q (0x45DB#64, ()) m'

private def bridgeDrvSpec : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      arena.toNat + 512 < 2 ^ 64 ∧
      (region arena 512 ⋆ R) m ∧
      ∀ m', Q (0x163#64, ()) m'

private theorem rcDrvSpec_xfree : rcDrvSpec.XFree := by xfree
private theorem bridgeDrvSpec_xfree : bridgeDrvSpec.XFree := by xfree

private def lk2aRcNativeSpecs : List SpecEntry :=
  [ e_c0_mheap_init
  , ⟨"lk_rt_init", [i64], [], lkRtInitSpec, false⟩
  , ⟨"lk_set_non_heap_header", [i64, i32, i32, i32], [], lkSetNonHeapHeaderSpec, false⟩
  , ⟨"lk_is_persistent", [i64], [i32], lkIsPersistentSpec, false⟩
  , ⟨"lk_is_exclusive", [i64], [i32], lkIsExclusiveSpec, false⟩
  , ⟨"lk_is_exclusive_obj", [i64], [i32], lkIsExclusiveObjSpec, false⟩
  , ⟨"lk_is_shared", [i64], [i32], lkIsSharedSpec, false⟩
  , ⟨"lk_is_mt_or_sticky", [i64], [i32], lkIsMtOrStickySpec, false⟩
  , ⟨"lk_inc_n", [i64, i64], [], lkIncNSpec, false⟩
  , ⟨"lk_inc", [i64], [], lkIncSpec, false⟩
  , ⟨"lk_dec_ref_inline", [i64], [], lkDecRefInlineSpec, false⟩
  , ⟨"lk_sarray_elem_size", [i64], [i32], lkSArrayElemSizeSpec, false⟩
  , ⟨"lk2a_rc_bands_native", [i64], [i64], rcDrvSpec, false⟩ ]

private def lk2aBridgeNativeSpecs : List SpecEntry :=
  [ ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩
  , ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩
  , ⟨"bi_pool_init", [i64, i64, i64, i64], [i64], biPoolInitSpec, false⟩
  , ⟨"bi_from_mag1", [i64, i64, i64], [i64], biFromMag1Spec, false⟩
  , ⟨"bi_pack_limbs", [i64, i64, i64, i64], [i64], biPackLimbsSpec, false⟩
  , ⟨"ln_from_u64", [i64, i64], [i64], lnFromU64Spec, false⟩
  , ⟨"ln_to_u64_sat", [i64, i64], [i64], lnToU64SatSpec, false⟩
  , ⟨"ln_from_le_limbs", [i64, i64, i64], [i64], lnFromLeLimbsSpec, false⟩
  , ⟨"lk_box", [i64], [i64], lkBoxSpec, false⟩
  , ⟨"lk_nat_to_u64_sat", [i64], [i64], lkNatToU64SatSpec, false⟩
  , ⟨"lk_nat_to_ln", [i64, i64], [i64], lkNatToLnSpec, false⟩
  , ⟨"lk_rb_empty", [], [i64], lkRbEmptySpec, false⟩
  , ⟨"lk_rb_is_empty", [i64], [i32], lkRbIsEmptySpec, false⟩
  , ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_rcache16_slot", [i64], [i64], lkRcache16SlotSpec, false⟩
  , ⟨"lk_rcache16_init", [i64], [], lkRcache16InitSpec, false⟩
  , ⟨"lk_rcache16_lookup", [i64, i64], [i64], lkRcache16LookupSpec, false⟩
  , ⟨"lk2a_bridge_cont_native", [i64], [i64], bridgeDrvSpec, false⟩ ]

private abbrev lk2aRcNativeEnv : Env := Env.ofTable lk2aRcNativeSpecs
private abbrev lk2aBridgeNativeEnv : Env := Env.ofTable lk2aBridgeNativeSpecs

private theorem region_split_at' {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  (region_merge_eq rfl hfit).symm

private theorem region_to_array64 :
    ∀ (n : Nat) (p : BitVec 64), 8 * n ≤ 2 ^ 64 →
      ∀ m, region p (8 * n) m → ∃ xs : List (BitVec 64), xs.length = n ∧ array64 p xs m
  | 0, _, _, _, hm => by rw [region_zero] at hm; exact ⟨[], rfl, hm⟩
  | n + 1, p, hfit, m, hm => by
      have hsplit : region p (8 * (n + 1)) = (region p 8 ⋆ region (p + 8#64) (8 * n)) :=
        (region_merge_eq (by omega) hfit).symm
      rw [hsplit] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
      obtain ⟨w, hw⟩ := region_to_cell_bits (b := 8) hm1
      obtain ⟨xs, hlen, hxs⟩ := region_to_array64 n (p + 8#64) (by omega) m2 hm2
      exact ⟨w :: xs, by simp [hlen], sep_iff.mpr ⟨m1, m2, hu, hd, hw, hxs⟩⟩

private theorem region_to_mheapSlot (mh : BitVec 64) {m : Mem 64}
    (hm : region mh 1552 m) : mheapSlot mh m := by
  have h1 : region mh 1552 = (region mh 8 ⋆ region (mh + 8#64) 1544) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h2 : region (mh + 8#64) 1544 =
      (region (mh + 8#64) 8 ⋆ region (mh + 8#64 + 8#64) 1536) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h3 : region (mh + 16#64) 1536 =
      (region (mh + 16#64) 512 ⋆ region (mh + 16#64 + 512#64) 1024) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h4 : region (mh + 528#64) 1024 =
      (region (mh + 528#64) 512 ⋆ region (mh + 528#64 + 512#64) 512) :=
    (region_merge_eq (by decide) (by decide)).symm
  have ha1 : mh + 8#64 + 8#64 = mh + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : mh + 16#64 + 512#64 = mh + 528#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : mh + 528#64 + 512#64 = mh + 1040#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, ha1, h3, ha2, h4, ha3] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (mh + 16#64) (by decide) m3 hm3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (mh + 528#64) (by decide) m4 hm4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (mh + 1040#64) (by decide) m5 hm5
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr,
      sep_iff.mpr ⟨m2, m345, hu2, hd2, hact,
        sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  exact sep_cast hall (by ac_rfl)

private theorem region_to_lkRtSlot (rt : BitVec 64) {m : Mem 64}
    (hm : region rt 1600 m) : lkRtSlot rt m := by
  rw [show (1600 : Nat) = 1552 + 48 from rfl, region_split_at' (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hmh : mheapSlot rt m1 := region_to_mheapSlot rt hm1
  obtain ⟨xs, hlen, harr⟩ := region_to_array64 6 (rt + 1552#64) (by decide) m2 hm2
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [array64, sep_emp] at harr
  have ha1 : rt + 1552#64 + (8 : BitVec 64) = rt + 1560#64 := by bv_omega
  have ha2 : rt + 1560#64 + (8 : BitVec 64) = rt + 1568#64 := by bv_omega
  have ha3 : rt + 1568#64 + (8 : BitVec 64) = rt + 1576#64 := by bv_omega
  have ha4 : rt + 1576#64 + (8 : BitVec 64) = rt + 1584#64 := by bv_omega
  have ha5 : rt + 1584#64 + (8 : BitVec 64) = rt + 1592#64 := by bv_omega
  rw [ha1, ha2, ha3, ha4, ha5] at harr
  refine ⟨x0, x1, x2, x3, x4, x5, ?_⟩
  exact sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, hmh, harr⟩) (by ac_rfl)

private theorem align_cell9 (arena off : BitVec 64) {m : Mem 64}
    (h9 : region (arena + off) 9 m) :
    ∃ w : BitVec 64,
      (cell64 (arena + off + (arena &&& (1 : BitVec 64))) w ⋆
       region (if (arena &&& (1 : BitVec 64)) = 0#64
               then arena + off + 8#64 else arena + off) 1) m := by
  have hand_cases : (arena &&& (1 : BitVec 64)) = 0#64 ∨ (arena &&& (1 : BitVec 64)) = 1#64 := by
    have hlt : (arena &&& (1 : BitVec 64)).toNat < 2 := by
      rw [BitVec.toNat_and, show ((1 : BitVec 64)).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hc : (arena &&& (1 : BitVec 64)).toNat = 0 ∨ (arena &&& (1 : BitVec 64)).toNat = 1 := by
      omega
    rcases hc with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  rcases hand_cases with h0 | h1
  · rw [ite_eq_left h0, h0, BitVec.add_zero]
    have hsp : region (arena + off) 9 = (region (arena + off) 8 ⋆ region (arena + off + 8#64) 1) :=
      (region_merge_eq (by decide) (by decide)).symm
    rw [hsp] at h9
    have h9c := sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) h9
    rcases sep_ex_l.mp h9c with ⟨w, hw⟩
    exact ⟨w, hw⟩
  · rw [ite_eq_right (by rw [h1]; decide), h1]
    have hsp : region (arena + off) 9 = (region (arena + off) 1 ⋆ region (arena + off + 1#64) 8) :=
      (region_merge_eq (by decide) (by decide)).symm
    rw [hsp] at h9
    have h9s : (region (arena + off + 1#64) 8 ⋆ region (arena + off) 1) m :=
      sep_cast h9 (by ac_rfl)
    have h9c := sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) h9s
    rcases sep_ex_l.mp h9c with ⟨w, hw⟩
    exact ⟨w, hw⟩

private theorem aligned_nskip (arena off : BitVec 64)
    (hoff_pos : 0 < off.toNat) (hoff_even : off.toNat % 2 = 0)
    (hfit : arena.toNat + off.toNat + 1 < 2 ^ 64) :
    let p := arena + off + (arena &&& (1 : BitVec 64))
    ¬(p = 0#64 ∨ isTaggedScalar p = true) := by
  dsimp only
  have hpar : arena.toNat % 2 = (arena &&& (1 : BitVec 64)).toNat := by
    rw [BitVec.toNat_and, show ((1 : BitVec 64)).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hp_toNat : (arena + off + (arena &&& (1 : BitVec 64))).toNat =
      arena.toNat + off.toNat + (arena &&& (1 : BitVec 64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hp_even : ((arena + off + (arena &&& (1 : BitVec 64))) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hp_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl]
    omega
  have hp_ne0 : arena + off + (arena &&& (1 : BitVec 64)) ≠ 0#64 := by
    intro hz
    have h1 := congrArg BitVec.toNat hz
    rw [hp_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
    omega
  simp only [hp_ne0, false_or, isTaggedScalar, hp_even]
  decide

private theorem lk2a_rc_bands_native_wp (Γ : Env)
    (hRtInit : Γ.Has "lk_rt_init" lkRtInitSpec)
    (hSetPers : Γ.Has "lk_set_non_heap_header" lkSetNonHeapHeaderSpec)
    (hIsPers : Γ.Has "lk_is_persistent" lkIsPersistentSpec)
    (hIsExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hIsExclObj : Γ.Has "lk_is_exclusive_obj" lkIsExclusiveObjSpec)
    (hIsShared : Γ.Has "lk_is_shared" lkIsSharedSpec)
    (hIsSticky : Γ.Has "lk_is_mt_or_sticky" lkIsMtOrStickySpec)
    (hIncN : Γ.Has "lk_inc_n" lkIncNSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecInl : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec)
    (hSaSz : Γ.Has "lk_sarray_elem_size" lkSArrayElemSizeSpec) :
    ∀ xs m Q X, rcDrvSpec xs m Q X → Func.wp Γ lk2a_rc_bands_native.body xs m Q X := by
  dsimp [lk2a_rc_bands_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  have hm0 : (region arena 2080 ⋆ R) m := hm
  rw [show (2080 : Nat) = 1600 + (32 + (9 + (7 + (9 + (7 + (9 + 407)))))) from rfl] at hm0
  rw [region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
    region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
    region_split_at' (by decide)] at hm0
  have ha1632 : arena + BitVec.ofNat 64 1600 + BitVec.ofNat 64 32 =
      arena + (1632 : BitVec 64) := by bv_omega
  have ha1648 : arena + (1632 : BitVec 64) + BitVec.ofNat 64 9 + BitVec.ofNat 64 7 =
      arena + (1648 : BitVec 64) := by bv_omega
  have ha1664 : arena + (1648 : BitVec 64) + BitVec.ofNat 64 9 + BitVec.ofNat 64 7 =
      arena + (1664 : BitVec 64) := by bv_omega
  rw [ha1632, ha1648, ha1664] at hm0
  let obj : BitVec 64 := arena + (1632 : BitVec 64) + (arena &&& (1 : BitVec 64))
  let pers : BitVec 64 := arena + (1648 : BitVec 64) + (arena &&& (1 : BitVec 64))
  let sa : BitVec 64 := arena + (1664 : BitVec 64) + (arena &&& (1 : BitVec 64))
  have hobj_ns : ¬(obj = 0#64 ∨ isTaggedScalar obj = true) :=
    aligned_nskip arena (1632 : BitVec 64) (by decide) (by decide)
      (by rw [show ((1632 : BitVec 64)).toNat = 1632 from rfl]; omega)
  have hobj_nsN : ¬(obj = 0#64 ∨ isTaggedScalar obj = true ∨ (0x7FFFFFFF#64 : BitVec 64) = 0#64) :=
    fun h => h.elim (fun h1 => hobj_ns (Or.inl h1))
      (fun h2 => h2.elim (fun h3 => hobj_ns (Or.inr h3)) (fun h4 => absurd h4 (by decide)))
  have hpers_ns : ¬(pers = 0#64 ∨ isTaggedScalar pers = true) :=
    aligned_nskip arena (1648 : BitVec 64) (by decide) (by decide)
      (by rw [show ((1648 : BitVec 64)).toNat = 1648 from rfl]; omega)
  let Robj1 : Mem 64 → Prop :=
    region (if (arena &&& (1 : BitVec 64)) = 0#64
      then arena + (1632 : BitVec 64) + 8#64 else arena + (1632 : BitVec 64)) 1
  let Rpers1 : Mem 64 → Prop :=
    region (if (arena &&& (1 : BitVec 64)) = 0#64
      then arena + (1648 : BitVec 64) + 8#64 else arena + (1648 : BitVec 64)) 1
  let Rsa1 : Mem 64 → Prop :=
    region (if (arena &&& (1 : BitVec 64)) = 0#64
      then arena + (1664 : BitVec 64) + 8#64 else arena + (1664 : BitVec 64)) 1
  have hm_a : (region (arena + (1632 : BitVec 64)) 9 ⋆
      (region (arena + (1648 : BitVec 64)) 9 ⋆ region (arena + (1664 : BitVec 64)) 9 ⋆
       region arena 1600 ⋆ region (arena + BitVec.ofNat 64 1600) 32 ⋆
       region (arena + (1632 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
       region (arena + (1648 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
       region (arena + (1664 : BitVec 64) + BitVec.ofNat 64 9) 407 ⋆ R)) m := by
    framecalc using hm0
  have hm_a1 := sep_mono (fun _ hx => align_cell9 arena (1632 : BitVec 64) hx) hm_a
  rcases sep_ex_l.mp hm_a1 with ⟨w0, hm_a2⟩
  have hm_b : (region (arena + (1648 : BitVec 64)) 9 ⋆
      (region (arena + (1664 : BitVec 64)) 9 ⋆ cell64 obj w0 ⋆ Robj1 ⋆ region arena 1600 ⋆
       region (arena + BitVec.ofNat 64 1600) 32 ⋆
       region (arena + (1632 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
       region (arena + (1648 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
       region (arena + (1664 : BitVec 64) + BitVec.ofNat 64 9) 407 ⋆ R)) m := by
    dsimp only [obj, Robj1]; framecalc using hm_a2
  have hm_b1 := sep_mono (fun _ hx => align_cell9 arena (1648 : BitVec 64) hx) hm_b
  rcases sep_ex_l.mp hm_b1 with ⟨w1, hm_b2⟩
  have hm_c : (region (arena + (1664 : BitVec 64)) 9 ⋆
      (cell64 obj w0 ⋆ cell64 pers w1 ⋆ Robj1 ⋆ Rpers1 ⋆ region arena 1600 ⋆
       region (arena + BitVec.ofNat 64 1600) 32 ⋆
       region (arena + (1632 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
       region (arena + (1648 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
       region (arena + (1664 : BitVec 64) + BitVec.ofNat 64 9) 407 ⋆ R)) m := by
    dsimp only [obj, pers, Robj1, Rpers1] at hm_b2 ⊢; framecalc using hm_b2
  have hm_c1 := sep_mono (fun _ hx => align_cell9 arena (1664 : BitVec 64) hx) hm_c
  rcases sep_ex_l.mp hm_c1 with ⟨w2, hm_c2⟩
  let Rrest : Mem 64 → Prop :=
    Robj1 ⋆ Rpers1 ⋆ Rsa1 ⋆ region (arena + BitVec.ofNat 64 1600) 32 ⋆
    region (arena + (1632 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
    region (arena + (1648 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
    region (arena + (1664 : BitVec 64) + BitVec.ofNat 64 9) 407 ⋆ R
  have hm_slot_pre :
      (region arena 1600 ⋆ (cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆ Rrest)) m := by
    dsimp only [obj, pers, sa, Rrest, Robj1, Rpers1, Rsa1] at hm_c2 ⊢; framecalc using hm_c2
  have hm_slot :
      (lkRtSlot arena ⋆ (cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆ Rrest)) m :=
    sep_mono (P' := lkRtSlot arena) (fun _ => region_to_lkRtSlot arena) hm_slot_pre
  let hObj1 : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hObj2 : LeanObjHdr := { rc := 2#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hStuck : LeanObjHdr := { rc := lkRcStuckSt, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hPers : LeanObjHdr := lkMkPersistHdr 8 7 0
  let hSa : LeanObjHdr := { rc := 1#32, csSz := 24#16, other := 132#8, tag := 248#8 }
  have hObj1_wd : (1#64 ||| (16#64 <<< (32 : Nat)) ||| (5#64 <<< (56 : Nat))) = hObj1.toWord := by
    decide
  have hSa_wd : (1#64 ||| (24#64 <<< (32 : Nat)) |||
      (132#64 <<< (48 : Nat)) ||| (248#64 <<< (56 : Nat))) = hSa.toWord := by decide
  have hInc1 : lkIncRcN hObj1 1 = hObj2 := by
    unfold lkIncRcN
    rw [ite_eq_right (by
      rintro (h | h | h)
      · omega
      · exact absurd h (by decide)
      · change 2 ^ 31 ≤ 1 at h; omega)]
    rw [ite_eq_left (by change 1 + 1 < 2 ^ 31; omega)]; rfl
  have hDec2 : lkDecRc1 hObj2 = hObj1 := by
    unfold lkDecRc1; rw [ite_eq_left (by change 1 < 2 ∧ 2 < 2 ^ 31; omega)]; decide
  have hOv : lkIncRcN hObj1 (0x7FFFFFFF : BitVec 64).toNat = hStuck := by
    unfold lkIncRcN
    rw [ite_eq_right (by
      rintro (h | h | h)
      · change 0x7FFFFFFF = 0 at h; omega
      · exact absurd h (by decide)
      · change 2 ^ 31 ≤ 1 at h; omega)]
    rw [ite_eq_right (by change ¬ (1 + 0x7FFFFFFF < 2 ^ 31); omega)]
  have hStInc : lkIncRcN hStuck 1 = hStuck :=
    lkIncRcN_stuck_frozen hStuck 1 (by change 2 ^ 31 ≤ 0x80010000; omega)
  have hStDec : lkDecRc1 hStuck = hStuck :=
    lkDecRc1_stuck_frozen hStuck (by change 2 ^ 31 ≤ 0x80010000; omega)
  have hPInc : lkIncRcN hPers 1 = hPers := lkIncRcN_persistent_noop hPers 1 rfl
  have hPDec : lkDecRc1 hPers = hPers := lkDecRc1_persistent_noop hPers rfl
  unfold Func.wp lk2a_rc_bands_native_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hRtInit; dsimp only [vals, Arg.val]
      refine ⟨cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆ Rrest, hm_slot, fun m1 hm1 => ?_⟩
      let Rrt : Mem 64 → Prop :=
        MultiHeapInv arena [] AllocMap.empty ⋆
        lkRtMetaMem arena { delStack := 0#64, delLen := 0, delCap := 0,
                            liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆ Rrest
      have hm1' : (cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆ Rrt) m1 := by
        dsimp only [Rrt]; framecalc using hm1
      clear hm1 hm_slot hm_slot_pre hm_c2 hm_c1 hm_c hm_b2 hm_b1 hm_b hm_a2 hm_a1 hm_a hm0 hm
      dsimp only [obj, pers, sa] at hm1'
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m2 hm2
          apply wp_call_of_spec; apply hSetPers; dsimp only [vals, Arg.val, lkSetNonHeapHeaderSpec]
          refine ⟨w1, cell64 obj (1#64 ||| (16#64 <<< (32 : Nat)) ||| (5#64 <<< (56 : Nat))) ⋆
            cell64 sa w2 ⋆ Rrt,
            by dsimp only [obj, pers, sa]; framecalc using hm2, fun m3 hm3 => ?_⟩
          have hm3' : (cell64 sa w2 ⋆ LeanObjHdr.bytesRep.atPtr obj hObj1 ⋆
              LeanObjHdr.bytesRep.atPtr pers hPers ⋆ Rrt) m3 := by
            change (cell64 sa w2 ⋆ cell64 obj hObj1.toWord ⋆
              LeanObjHdr.bytesRep.atPtr pers hPers ⋆ Rrt) m3
            dsimp only [obj, pers, sa]; rw [← hObj1_wd]; framecalc using hm3
          clear hm3 hm2
          dsimp only [sa] at hm3'
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m4 hm4
              have hm4_all : (LeanObjHdr.bytesRep.atPtr obj hObj1 ⋆
                  LeanObjHdr.bytesRep.atPtr pers hPers ⋆
                  LeanObjHdr.bytesRep.atPtr sa hSa ⋆ Rrt) m4 := by
                change (LeanObjHdr.bytesRep.atPtr obj hObj1 ⋆
                  LeanObjHdr.bytesRep.atPtr pers hPers ⋆ cell64 sa hSa.toWord ⋆ Rrt) m4
                dsimp only [sa]; rw [← hSa_wd]; framecalc using hm4
              clear hm4 hm3'
              let Fp : Mem 64 → Prop :=
                LeanObjHdr.bytesRep.atPtr pers hPers ⋆ LeanObjHdr.bytesRep.atPtr sa hSa ⋆ Rrt
              apply wp_call_of_spec; apply hIsExcl; dsimp only [vals, Arg.val, lkIsExclusiveSpec]
              change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
              rw [ite_eq_right hobj_ns]
              refine ⟨hObj1, Fp, by dsimp only [Fp]; framecalc using hm4_all, ?_⟩
              rw [show lkRcIsExcl hObj1.rc = true by decide]; simp only [↓reduceIte]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val, lkIncSpec]
                change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                rw [ite_eq_right hobj_ns]
                refine ⟨hObj1, Fp, by dsimp only [Fp]; framecalc using hm4_all, fun m5 hm5 => ?_⟩
                rw [hInc1] at hm5
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hIsShared; dsimp only [vals, Arg.val, lkIsSharedSpec]
                  change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                  rw [ite_eq_right hobj_ns]
                  refine ⟨hObj2, Fp, hm5, ?_⟩
                  rw [show lkRcIsShared hObj2.rc = true by
                    unfold lkRcIsShared; simp only [Bool.and_eq_true, decide_eq_true_eq]
                    change 1 < 2 ∧ 2 < 2 ^ 31; omega]; simp only [↓reduceIte]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hIsExcl
                    dsimp only [vals, Arg.val, lkIsExclusiveSpec]
                    change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                    rw [ite_eq_right hobj_ns]
                    refine ⟨hObj2, Fp, hm5, ?_⟩
                    rw [show lkRcIsExcl hObj2.rc = false by decide]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hDecInl
                      dsimp only [vals, Arg.val, lkDecRefInlineSpec]
                      change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                      rw [ite_eq_right hobj_ns]
                      refine ⟨hObj2, Fp, hm5, fun m6 hm6 => ?_⟩
                      rw [hDec2] at hm6
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hIsExcl
                        dsimp only [vals, Arg.val, lkIsExclusiveSpec]
                        change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                        rw [ite_eq_right hobj_ns]
                        refine ⟨hObj1, Fp, hm6, ?_⟩
                        rw [show lkRcIsExcl hObj1.rc = true by decide]; simp only [↓reduceIte]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hIncN; dsimp only [vals, Arg.val, lkIncNSpec]
                          change if obj = 0#64 ∨ isTaggedScalar obj = true ∨
                              (0x7FFFFFFF#64 : BitVec 64) = 0#64 then _ else _
                          rw [ite_eq_right hobj_nsN]
                          refine ⟨hObj1, Fp, hm6, fun m7 hm7 => ?_⟩
                          rw [hOv] at hm7
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hIsSticky
                            dsimp only [vals, Arg.val, lkIsMtOrStickySpec]
                            change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                            rw [ite_eq_right hobj_ns]
                            refine ⟨hStuck, Fp, hm7, ?_⟩
                            rw [show lkRcIsMtOrSticky hStuck.rc = true by
                              unfold lkRcIsMtOrSticky; simp only [decide_eq_true_eq]
                              change 2 ^ 31 ≤ 0x80010000; omega]
                            simp only [↓reduceIte]
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hIsPers
                              dsimp only [vals, Arg.val, lkIsPersistentSpec]
                              change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                              rw [ite_eq_right hobj_ns]
                              refine ⟨hStuck, Fp, hm7, ?_⟩
                              rw [show lkRcIsPersistent hStuck.rc = false by decide]
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hInc
                                dsimp only [vals, Arg.val, lkIncSpec]
                                change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                                rw [ite_eq_right hobj_ns]
                                refine ⟨hStuck, Fp, hm7, fun m8 hm8 => ?_⟩
                                rw [hStInc] at hm8
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hDecInl
                                  dsimp only [vals, Arg.val, lkDecRefInlineSpec]
                                  change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                                  rw [ite_eq_right hobj_ns]
                                  refine ⟨hStuck, Fp, hm8, fun m9 hm9 => ?_⟩
                                  rw [hStDec] at hm9
                                  sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_of_spec; apply hIsSticky
                                    dsimp only [vals, Arg.val, lkIsMtOrStickySpec]
                                    change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                                    rw [ite_eq_right hobj_ns]
                                    refine ⟨hStuck, Fp, hm9, ?_⟩
                                    rw [show lkRcIsMtOrSticky hStuck.rc = true by
                                      unfold lkRcIsMtOrSticky; simp only [decide_eq_true_eq]
                                      change 2 ^ 31 ≤ 0x80010000; omega]
                                    simp only [↓reduceIte]
                                    let Fo : Mem 64 → Prop :=
                                      LeanObjHdr.bytesRep.atPtr obj hStuck ⋆
                                      LeanObjHdr.bytesRep.atPtr sa hSa ⋆ Rrt
                                    have hm9_p :
                                        (LeanObjHdr.bytesRep.atPtr pers hPers ⋆ Fo) m9 := by
                                      dsimp only [Fp, Fo] at hm9 ⊢; framecalc using hm9
                                    sym => fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hIsPers
                                      dsimp only [vals, Arg.val, lkIsPersistentSpec]
                                      change if pers = 0#64 ∨ isTaggedScalar pers = true
                                        then _ else _
                                      rw [ite_eq_right hpers_ns]
                                      refine ⟨hPers, Fo, hm9_p, ?_⟩
                                      rw [show lkRcIsPersistent hPers.rc = true by decide]
                                      simp only [↓reduceIte]
                                      sym => fsteps_nogrp; ftactic =>
                                        apply wp_call_of_spec; apply hInc
                                        dsimp only [vals, Arg.val, lkIncSpec]
                                        change if pers = 0#64 ∨ isTaggedScalar pers = true
                                          then _ else _
                                        rw [ite_eq_right hpers_ns]
                                        refine ⟨hPers, Fo, hm9_p, fun m10 hm10 => ?_⟩
                                        rw [hPInc] at hm10
                                        sym => fsteps_nogrp; ftactic =>
                                          apply wp_call_of_spec; apply hDecInl
                                          dsimp only [vals, Arg.val, lkDecRefInlineSpec]
                                          change if pers = 0#64 ∨ isTaggedScalar pers = true
                                            then _ else _
                                          rw [ite_eq_right hpers_ns]
                                          refine ⟨hPers, Fo, hm10, fun m11 hm11 => ?_⟩
                                          rw [hPDec] at hm11
                                          sym => fsteps_nogrp; ftactic =>
                                            apply wp_call_of_spec; apply hIsPers
                                            dsimp only [vals, Arg.val, lkIsPersistentSpec]
                                            change if pers = 0#64 ∨ isTaggedScalar pers = true
                                              then _ else _
                                            rw [ite_eq_right hpers_ns]
                                            refine ⟨hPers, Fo, hm11, ?_⟩
                                            rw [show lkRcIsPersistent hPers.rc = true by decide]
                                            simp only [↓reduceIte]
                                            sym => fsteps_nogrp; ftactic =>
                                              have hsc_t :
                                                  ((42#64 <<< (1 : Nat)) ||| 1#64) = 0#64 ∨
                                                  isTaggedScalar ((42#64 <<< (1 : Nat)) ||| 1#64) =
                                                    true := Or.inr (by decide)
                                              apply wp_call_of_spec; apply hIsExcl
                                              dsimp only [vals, Arg.val, lkIsExclusiveSpec]
                                              change if ((42#64 <<< (1 : Nat)) ||| 1#64) = 0#64 ∨
                                                  isTaggedScalar ((42#64 <<< (1 : Nat)) ||| 1#64) =
                                                    true then _ else _
                                              rw [ite_eq_left hsc_t]
                                              sym => fsteps_nogrp; ftactic =>
                                                have hsc_s :
                                                    isTaggedScalar ((42#64 <<< (1 : Nat)) ||| 1#64)
                                                      = true := by decide
                                                apply wp_call_of_spec; apply hIsExclObj
                                                dsimp only [vals, Arg.val, lkIsExclusiveObjSpec]
                                                change if isTaggedScalar
                                                    ((42#64 <<< (1 : Nat)) ||| 1#64) = true
                                                  then _ else _
                                                rw [ite_eq_left hsc_s]
                                                sym => fsteps_nogrp; ftactic =>
                                                  apply wp_call_of_spec; apply hSaSz
                                                  dsimp only [vals, Arg.val, lkSArrayElemSizeSpec]
                                                  refine ⟨hSa,
                                                    LeanObjHdr.bytesRep.atPtr pers hPers ⋆
                                                    LeanObjHdr.bytesRep.atPtr obj hStuck ⋆ Rrt,
                                                    by
                                                      dsimp only [Fo] at hm11; framecalc using hm11,
                                                    ?_⟩
                                                  rw [show (hSa.other &&& 0x7F#8).setWidth 32 =
                                                      4#32 by decide]
                                                  sym => fsteps

private theorem lk2a_bridge_cont_native_wp (Γ : Env)
    (hPoolInit : Γ.Has "bi_pool_init" biPoolInitSpec)
    (hLnToU64 : Γ.Has "ln_to_u64_sat" lnToU64SatSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hNatToU64 : Γ.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec)
    (hNatToLn : Γ.Has "lk_nat_to_ln" lkNatToLnSpec)
    (hRbEmpty : Γ.Has "lk_rb_empty" lkRbEmptySpec)
    (hRbIsEmpty : Γ.Has "lk_rb_is_empty" lkRbIsEmptySpec)
    (hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec)
    (hRcInit : Γ.Has "lk_rcache16_init" lkRcache16InitSpec)
    (hRcLookup : Γ.Has "lk_rcache16_lookup" lkRcache16LookupSpec) :
    ∀ xs m Q X, bridgeDrvSpec xs m Q X → Func.wp Γ lk2a_bridge_cont_native.body xs m Q X := by
  dsimp [lk2a_bridge_cont_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  have hm0 : (region arena 512 ⋆ R) m := hm
  rw [show (512 : Nat) = 168 + (88 + (128 + 128)) from rfl,
    region_split_at' (by decide), region_split_at' (by decide),
    region_split_at' (by decide)] at hm0
  have ha256 : arena + BitVec.ofNat 64 168 + BitVec.ofNat 64 88 = arena + 256#64 := by bv_omega
  have ha384 : arena + 256#64 + BitVec.ofNat 64 128 = arena + 256#64 + 128#64 := by bv_omega
  rw [ha256, ha384] at hm0
  let Rslack : Mem 64 → Prop := region (arena + BitVec.ofNat 64 168) 88 ⋆ R
  have hm_prep : ∃ p0 p1 p2 p3 p4 ws ks0 vs0,
      ws.length = 16 ∧ ks0.length = 16 ∧ vs0.length = 16 ∧
      (cell64 arena p0 ⋆ cell64 (arena + 8#64) p1 ⋆ cell64 (arena + 16#64) p2 ⋆
       cell64 (arena + 24#64) p3 ⋆ cell64 (arena + 32#64) p4 ⋆
       array64 (arena + 40#64) ws ⋆ array64 (arena + 256#64) ks0 ⋆
       array64 (arena + 256#64 + 128#64) vs0 ⋆ Rslack) m := by
    have hA : (region arena 168 ⋆
        (region (arena + 256#64) 128 ⋆ region (arena + 256#64 + 128#64) 128 ⋆ Rslack)) m := by
      dsimp only [Rslack]; framecalc using hm0
    have hB := sep_mono (fun _ hx => region_to_array64 21 arena (by decide) _ hx) hA
    rcases sep_ex_l.mp hB with ⟨xs, hB1⟩
    rcases sep_pure_l.mp hB1 with ⟨hxsL, harr⟩
    have hK : (region (arena + 256#64) 128 ⋆
        (array64 arena xs ⋆ region (arena + 256#64 + 128#64) 128 ⋆ Rslack)) m := by
      framecalc using harr
    have hK1 := sep_mono (fun _ hx => region_to_array64 16 (arena + 256#64) (by decide) _ hx) hK
    rcases sep_ex_l.mp hK1 with ⟨ks0, hK2⟩
    rcases sep_pure_l.mp hK2 with ⟨hks0L, harrK⟩
    have hV : (region (arena + 256#64 + 128#64) 128 ⋆
        (array64 arena xs ⋆ array64 (arena + 256#64) ks0 ⋆ Rslack)) m := by
      framecalc using harrK
    have hV1 := sep_mono
      (fun _ hx => region_to_array64 16 (arena + 256#64 + 128#64) (by decide) _ hx) hV
    rcases sep_ex_l.mp hV1 with ⟨vs0, hV2⟩
    rcases sep_pure_l.mp hV2 with ⟨hvs0L, harrV⟩
    have h5 : (xs.take 5).length = 5 := List.length_take_of_le (by omega)
    have h16 : (xs.drop 5).length = 16 := by simp [hxsL]
    have harrV' : (array64 arena xs ⋆ array64 (arena + 256#64) ks0 ⋆
        array64 (arena + 256#64 + 128#64) vs0 ⋆ Rslack) m := by framecalc using harrV
    rw [← List.take_append_drop 5 xs, array64_append, h5] at harrV'
    rcases hhdr : xs.take 5 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
      simp [hhdr] at h5
    rw [hhdr] at harrV'
    simp only [array64, sep_emp] at harrV'
    have ha0 : arena + (8 : BitVec 64) = arena + 8#64 := rfl
    have ha1 : arena + 8#64 + (8 : BitVec 64) = arena + 16#64 := by bv_omega
    have ha2 : arena + 16#64 + (8 : BitVec 64) = arena + 24#64 := by bv_omega
    have ha3 : arena + 24#64 + (8 : BitVec 64) = arena + 32#64 := by bv_omega
    have ha4 : arena + BitVec.ofNat 64 (8 * 5) = arena + 40#64 := by bv_omega
    rw [ha0, ha1, ha2, ha3, ha4] at harrV'
    exact ⟨p0, p1, p2, p3, p4, xs.drop 5, ks0, vs0, h16, hks0L, hvs0L, sep_cast harrV' (by ac_rfl)⟩
  obtain ⟨p0, p1, p2, p3, p4, ws, ks0, vs0, hwsL, hks0L, hvs0L, hm1⟩ := hm_prep
  let Rrc0 : Mem 64 → Prop :=
    array64 (arena + 256#64) ks0 ⋆ array64 (arena + 256#64 + 128#64) vs0 ⋆ Rslack
  unfold Func.wp lk2a_bridge_cont_native_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hPoolInit; dsimp only [vals, Arg.val]
      refine ⟨p0, p1, p2, p3, p4, ws, Rrc0, by rw [hwsL]; rfl, by rw [hwsL]; decide,
        by dsimp only [Rrc0]; framecalc using hm1, fun hgt => absurd hgt (by decide),
        fun _ m2 hwf2 hm2 => ?_⟩
      let st2 : PoolState :=
        PoolState.mk (arena + 40#64) 0 (ws.take (16 - 6))
          (arena + 40#64 + BitVec.ofNat 64 (8 * (16 - 6))) (ws.drop (16 - 6))
      have hfree2 : st2.freeLimbs = 10 := by
        dsimp only [st2]; unfold PoolState.freeLimbs; simp [hwsL]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hNatToU64; dsimp only [vals, Arg.val, lkNatToU64SatSpec]
            have hsc_max : isTaggedScalar (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) = true := by
              decide
            rw [ite_eq_left hsc_max]
            rw [show lkUnbox (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) =
                (0x7FFFFFFFFFFFFFFF : BitVec 64) by decide]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hNatToLn; dsimp only [vals, Arg.val, lkNatToLnSpec]
              rw [ite_eq_left hsc_max]
              refine ⟨st2, Rrc0, hwf2, by rw [hfree2]; decide, hm2,
                fun h st3 m3 hwf3 _ _ _ hden3 hm3 => ?_⟩
              rw [show (lkUnbox (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64))).toNat =
                  (0x7FFFFFFFFFFFFFFF : BitVec 64).toNat by decide] at hden3
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hLnToU64; dsimp only [vals, Arg.val]
                refine ⟨st3, (0x7FFFFFFFFFFFFFFF : BitVec 64).toNat, Rrc0, hwf3, hden3, hm3, ?_⟩
                rw [show lnToU64Sat (0x7FFFFFFFFFFFFFFF : BitVec 64).toNat =
                    (0x7FFFFFFFFFFFFFFF : BitVec 64) by
                    unfold lnToU64Sat
                    rw [ite_eq_left (by change 0x7FFFFFFFFFFFFFFF < 2 ^ 64; omega)]
                    rfl]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hRbEmpty; dsimp only [vals, Arg.val, lkRbEmptySpec]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hRbIsEmpty
                    dsimp only [vals, Arg.val, lkRbIsEmptySpec]
                    simp only [true_or, ↓reduceIte]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hRcInit
                      dsimp only [vals, Arg.val, lkRcache16InitSpec]
                      refine ⟨ks0, vs0, BiPool.At arena st3 ⋆ Rslack, hks0L, hvs0L,
                        by dsimp only [Rrc0] at hm3; framecalc using hm3, fun m4 hm4 => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hRcLookup
                        dsimp only [vals, Arg.val, lkRcache16LookupSpec]
                        refine ⟨List.replicate 16 0#64, List.replicate 16 1#64,
                          BiPool.At arena st3 ⋆ Rslack, List.length_replicate,
                          List.length_replicate, hm4, ?_⟩
                        have hmiss : ¬ ((42 : BitVec 64) ≠ 0#64 ∧
                            (List.replicate 16 0#64).getD
                              (lkRcache16Slot (42 : BitVec 64)).toNat 0#64 = (42 : BitVec 64)) := by
                          decide
                        rw [ite_eq_right hmiss]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hSlot
                          dsimp only [vals, Arg.val, lkRcache16SlotSpec]
                          have hksL : (List.replicate 16 0#64).length = 16 := List.length_replicate
                          have hvsL : (List.replicate 16 1#64).length = 16 := List.length_replicate
                          have hksLt : (lkRcache16Slot (42 : BitVec 64)).toNat <
                              (List.replicate 16 0#64).length := by decide
                          have hvsLt : (lkRcache16Slot (42 : BitVec 64)).toNat <
                              (List.replicate 16 1#64).length := by decide
                          sym => fsteps_nogrp; ftactic =>
                            rename_i pk1 hpk1 hlen1 _ _ pk2 hpk2 hlen2 hm5
                            apply wp_call_of_spec; apply hRcLookup
                            dsimp only [vals, Arg.val, lkRcache16LookupSpec]
                            refine ⟨pk1, pk2, BiPool.At arena st3 ⋆ Rslack,
                              by rw [hlen1, List.length_replicate],
                              by rw [hlen2, List.length_replicate],
                              by framecalc using hm5, ?_⟩
                            rw [hpk1, hpk2]
                            have hhit : (42 : BitVec 64) ≠ 0#64 ∧
                                ((List.replicate 16 0#64).set
                                  ((lkRcache16Slot 42#64 * 8#64).toNat / 8) 42#64).getD
                                    (lkRcache16Slot (42 : BitVec 64)).toNat 0#64 =
                                  (42 : BitVec 64) := by decide
                            rw [ite_eq_left hhit]
                            have hv99 : ((List.replicate 16 1#64).set
                                  ((lkRcache16Slot 42#64 * 8#64).toNat / 8) 99#64).getD
                                    (lkRcache16Slot (42 : BitVec 64)).toNat 0#64 =
                                  (99 : BitVec 64) := by decide
                            rw [hv99]
                            sym => fsteps

private theorem lk2aRcNative_checkAcyclic : lk2aRcNativeMod.checkAcyclic = true := by t_kernel_rfl
private theorem lk2aBridgeNative_checkAcyclic : lk2aBridgeNativeMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem lk2aRcNativeSpecs_sigs :
    lk2aRcNativeSpecs.map SpecEntry.sig = lk2aRcNativeMod.fns.map Fn.sig := rfl

private theorem lk2aBridgeNativeSpecs_sigs :
    lk2aBridgeNativeSpecs.map SpecEntry.sig = lk2aBridgeNativeMod.fns.map Fn.sig := rfl

private theorem lk2aRcNative_allFns_wf : AllFns Fn.Wf lk2aRcNativeMod.fns := by
  have hmh : ∀ f ∈ c0_mheap_fns, f.Wf := fun f hf =>
    c0MultiHeapMod_wf f (by rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf)
  simp only [AllFns, lk2aRcNativeMod, lk2aRcNativeFns]
  exact ⟨hmh _ (by simp [c0_mheap_fns]), lk_rt_init_wf, lk_set_non_heap_header_wf,
    lk_is_persistent_wf, lk_is_exclusive_wf, lk_is_exclusive_obj_wf,
    lk_is_shared_wf, lk_is_mt_or_sticky_wf,
    lk_inc_n_wf, lk_inc_wf, lk_dec_ref_inline_wf, lk_sarray_elem_size_wf,
    lk2a_rc_bands_native_wf, trivial⟩

private theorem lk2aBridgeNative_allFns_wf : AllFns Fn.Wf lk2aBridgeNativeMod.fns := by
  simp only [AllFns, lk2aBridgeNativeMod, lk2aBridgeNativeFns]
  exact ⟨bn_trim_wf, bn_copy_wf, bi_pool_init_wf, bi_from_mag1_wf, bi_pack_limbs_wf,
    ln_from_u64_wf, ln_to_u64_sat_wf, ln_from_le_limbs_wf,
    lk_box_wf, lk_nat_to_u64_sat_wf, lk_nat_to_ln_wf,
    lk_rb_empty_wf, lk_rb_is_empty_wf,
    lk_hash_u64_wf, lk_rcache16_slot_wf, lk_rcache16_init_wf, lk_rcache16_lookup_wf,
    lk2a_bridge_cont_native_wf, trivial⟩

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem lk2aRcNativeSegCert : SegCert [] lk2aRcNativeMod.fns lk2aRcNativeSpecs := by
  intro Γ _hDeps hOwn
  have hMInit := hOwn.has (e := e_c0_mheap_init) (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) c0MheapInitSpec_xfree
  have hRtInit : Γ.Has "lk_rt_init" lkRtInitSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSetPers : Γ.Has "lk_set_non_heap_header" lkSetNonHeapHeaderSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hIsPers : Γ.Has "lk_is_persistent" lkIsPersistentSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hIsExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hIsExclObj : Γ.Has "lk_is_exclusive_obj" lkIsExclusiveObjSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hIsShared : Γ.Has "lk_is_shared" lkIsSharedSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hIsSticky : Γ.Has "lk_is_mt_or_sticky" lkIsMtOrStickySpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hIncN : Γ.Has "lk_inc_n" lkIncNSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hInc : Γ.Has "lk_inc" lkIncSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDecInl : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSaSz : Γ.Has "lk_sarray_elem_size" lkSArrayElemSizeSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lk2aRcNativeMod, lk2aRcNativeFns, lk2aRcNativeSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, c0_mheap_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rt_init_wp Γ hMInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_set_non_heap_header_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_persistent_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_obj_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_shared_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_mt_or_sticky_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_n_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_wp Γ hIncN⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_ref_inline_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_sarray_elem_size_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk2a_rc_bands_native_wp Γ hRtInit hSetPers hIsPers hIsExcl hIsExclObj
      hIsShared hIsSticky hIncN hInc hDecInl hSaSz⟩,
    trivial⟩

private theorem lk2aBridgeNativeSegCert :
    SegCert [] lk2aBridgeNativeMod.fns lk2aBridgeNativeSpecs := by
  intro Γ _hDeps hOwn
  have hTrim : Γ.Has "bn_trim" bnTrimSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCopy : Γ.Has "bn_copy" bnCopySpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hPoolInit : Γ.Has "bi_pool_init" biPoolInitSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLnFromU64 : Γ.Has "ln_from_u64" lnFromU64Spec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLnToU64 : Γ.Has "ln_to_u64_sat" lnToU64SatSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLnFromLimbs : Γ.Has "ln_from_le_limbs" lnFromLeLimbsSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hBox : Γ.Has "lk_box" lkBoxSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNatToU64 : Γ.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNatToLn : Γ.Has "lk_nat_to_ln" lkNatToLnSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRbEmpty : Γ.Has "lk_rb_empty" lkRbEmptySpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRbIsEmpty : Γ.Has "lk_rb_is_empty" lkRbIsEmptySpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRcInit : Γ.Has "lk_rcache16_init" lkRcache16InitSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRcLookup : Γ.Has "lk_rcache16_lookup" lkRcache16LookupSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lk2aBridgeNativeMod, lk2aBridgeNativeFns, lk2aBridgeNativeSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, bn_trim_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_copy_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_pool_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_from_mag1_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_pack_limbs_wp Γ hTrim hMag1 hCopy⟩,
    ⟨⟨rfl, rfl, rfl⟩, ln_from_u64_wp Γ hMag1⟩,
    ⟨⟨rfl, rfl, rfl⟩, ln_to_u64_sat_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ln_from_le_limbs_wp Γ hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_box_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_u64_sat_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_ln_wp Γ hLnFromU64 hLnFromLimbs⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_empty_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_is_empty_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hash_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_slot_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_lookup_wp Γ hSlot⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk2a_bridge_cont_native_wp Γ hPoolInit hLnToU64 hBox hNatToU64 hNatToLn
      hRbEmpty hRbIsEmpty hSlot hRcInit hRcLookup⟩,
    trivial⟩

private theorem lk2aRcNativeMod_moduleOk : ModuleOk lk2aRcNativeEnv lk2aRcNativeMod :=
  ModuleOk.ofCanonicalSigs lk2aRcNative_checkAcyclic lk2aRcNative_allFns_wf lk2aRcNativeSpecs_sigs
    (fun Γ hOwn => lk2aRcNativeSegCert Γ (Env.Sat.nil Γ) hOwn)

private theorem lk2aBridgeNativeMod_moduleOk : ModuleOk lk2aBridgeNativeEnv lk2aBridgeNativeMod :=
  ModuleOk.ofCanonicalSigs lk2aBridgeNative_checkAcyclic lk2aBridgeNative_allFns_wf
    lk2aBridgeNativeSpecs_sigs (fun Γ hOwn => lk2aBridgeNativeSegCert Γ (Env.Sat.nil Γ) hOwn)

private def lk2aRcUnit : QbeUnit :=
  ⟨lk2aRcNativeMod, lk2aRcNativeEnv, lk2aRcNativeMod_moduleOk⟩

private def lk2aBridgeUnit : QbeUnit :=
  ⟨lk2aBridgeNativeMod, lk2aBridgeNativeEnv, lk2aBridgeNativeMod_moduleOk⟩

/-! ## 3. Arch-Free `NativeProc` Contracts -/

private def rcAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[2080]
private def rcDom : NativeDom := nativeArenaDom rcAbi
private def rcPost : NativePost := fun _ obs => obs.rc = 0x45DB#64

private def bridgeAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[512]
private def bridgeDom : NativeDom := nativeArenaDom bridgeAbi
private def bridgePost : NativePost := fun _ obs => obs.rc = 0x163#64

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

private theorem lk2aRcNativeEnv_sat : lk2aRcNativeEnv.Sat lk2aRcNativeSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic lk2aRcNative_checkAcyclic (by
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using
      congrArg (List.map Prod.fst) lk2aRcNativeSpecs_sigs))

private theorem lk2aBridgeNativeEnv_sat : lk2aBridgeNativeEnv.Sat lk2aBridgeNativeSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic lk2aBridgeNative_checkAcyclic (by
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using
      congrArg (List.map Prod.fst) lk2aBridgeNativeSpecs_sigs))

private theorem lk2aRcNative_fn_sound {fn : Fn} (hfn : fn ∈ lk2aRcNativeMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lk2aRcNativeEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lk2aRcNativeEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic lk2aRcNative_checkAcyclic)
    (lk2aRcNativeSegCert lk2aRcNativeEnv (Env.Sat.nil lk2aRcNativeEnv) lk2aRcNativeEnv_sat)
    fn hfn xs m Q X hspec

private theorem lk2aBridgeNative_fn_sound {fn : Fn} (hfn : fn ∈ lk2aBridgeNativeMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lk2aBridgeNativeEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lk2aBridgeNativeEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic lk2aBridgeNative_checkAcyclic)
    (lk2aBridgeNativeSegCert lk2aBridgeNativeEnv (Env.Sat.nil lk2aBridgeNativeEnv)
      lk2aBridgeNativeEnv_sat)
    fn hfn xs m Q X hspec

private theorem rc_callSpec :
    QbeCallSpec lk2aRcUnit "lk2a_rc_bands_native" rcAbi rcDom rcPost := by
  have hmem : lk2a_rc_bands_native ∈ lk2aRcNativeFns := by
    dsimp only [lk2aRcNativeFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  refine ⟨lk2a_rc_bands_native.body, hmem, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ hnw m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  have hp_fit : p.toNat + 2080 < 2 ^ 64 := by
    have h0 := hnw (p, List.replicate 2080 0) List.mem_cons_self
    dsimp only at h0; rw [List.length_replicate] at h0; exact h0
  apply lk2aRcNative_fn_sound (fn := lk2a_rc_bands_native) hmem
  apply (lk2aRcNativeEnv_sat.has
    (e := ⟨"lk2a_rc_bands_native", [i64], [i64], rcDrvSpec, false⟩)
    (by
      dsimp only [lk2aRcNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) rcDrvSpec_xfree)
  exact ⟨arenaMem inBufs, hp_fit, arena_region hm, fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

private theorem bridge_callSpec :
    QbeCallSpec lk2aBridgeUnit "lk2a_bridge_cont_native" bridgeAbi bridgeDom bridgePost := by
  have hmem : lk2a_bridge_cont_native ∈ lk2aBridgeNativeFns := by
    dsimp only [lk2aBridgeNativeFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  refine ⟨lk2a_bridge_cont_native.body, hmem, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ hnw m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  have hp_fit : p.toNat + 512 < 2 ^ 64 := by
    have h0 := hnw (p, List.replicate 512 0) List.mem_cons_self
    dsimp only at h0; rw [List.length_replicate] at h0; exact h0
  apply lk2aBridgeNative_fn_sound (fn := lk2a_bridge_cont_native) hmem
  apply (lk2aBridgeNativeEnv_sat.has
    (e := ⟨"lk2a_bridge_cont_native", [i64], [i64], bridgeDrvSpec, false⟩)
    (by
      dsimp only [lk2aBridgeNativeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) bridgeDrvSpec_xfree)
  exact ⟨arenaMem inBufs, hp_fit, arena_region hm, fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

private def rcProc : NativeProc :=
  { unit := lk2aRcUnit, fn := "lk2a_rc_bands_native", abi := rcAbi,
    dom := rcDom, post := rcPost, spec := rc_callSpec }

private def bridgeProc : NativeProc :=
  { unit := lk2aBridgeUnit, fn := "lk2a_bridge_cont_native", abi := bridgeAbi,
    dom := bridgeDom, post := bridgePost, spec := bridge_callSpec }

private theorem rcDom_empty : rcDom #[] = true := rfl
private theorem bridgeDom_empty : bridgeDom #[] = true := rfl

/-! ## 4. Closed Zero-Hypothesis AAPCS64 AArch64 `byteSem` Realizations (`<= std3`) -/

open scoped LeanQbe.T in
linked_seg_cert! lk2aRcArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2aRcNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T in
linked_seg_cert! lk2aBridgeArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2aBridgeNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

private def lk2aRcExports : List Sym := ["lk2a_rc_bands_native"]
private def lk2aBridgeExports : List Sym := ["lk2a_bridge_cont_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2aRcArm64Img := (LeanQbe.T.LinkedCert.code lk2aRcArm64Cert)
  exports ["lk2a_rc_bands_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2aBridgeArm64Img := (LeanQbe.T.LinkedCert.code lk2aBridgeArm64Cert)
  exports ["lk2a_bridge_cont_native"]

theorem lk2aRcArm64_abiClean : abiClean lk2aRcArm64Cert.code = true := by t_kernel_rfl
theorem lk2aBridgeArm64_abiClean : abiClean lk2aBridgeArm64Cert.code = true := by t_kernel_rfl

private theorem lk2aRcArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2aRcArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2aRcArm64Img.core base).prog = true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

private theorem lk2aBridgeArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2aBridgeArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2aBridgeArm64Img.core base).prog = true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2a` RC bands. -/
private noncomputable def lk2aRcArm64Real : Realization byteSem lk2aRcUnit :=
  realizeLinked lk2aRcUnit lk2aRcArm64Cert (by decide) lk2aRcArm64Img.image
    lk2aRcExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2aRcArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2aRcArm64Img.core)
    lk2aRcArm64Img.hosts lk2aRcArm64_abiClean lk2aRcArm64_noLitAddr

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2a` `LkMpz` & containers. -/
private noncomputable def lk2aBridgeArm64Real : Realization byteSem lk2aBridgeUnit :=
  realizeLinked lk2aBridgeUnit lk2aBridgeArm64Cert (by decide) lk2aBridgeArm64Img.image
    lk2aBridgeExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2aBridgeArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2aBridgeArm64Img.core)
    lk2aBridgeArm64Img.hosts lk2aBridgeArm64_abiClean lk2aBridgeArm64_noLitAddr

theorem lk2a_rc_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : rcDom ins = true)
    (r : lk2aRcArm64Img.image.Returns byteSem "lk2a_rc_bands_native" rcAbi ins obs) :
    obs.rc = 0x45DB#64 :=
  NativeProc.post_of_returns
    (lk2aRcArm64Real.returns (P := rcProc) List.mem_cons_self hdom r)

theorem lk2a_rc_arm64_consistent :
    ¬ QbeCallSpec lk2aRcUnit "lk2a_rc_bands_native" rcAbi rcDom (fun _ _ => False) :=
  lk2aRcArm64Real.consistent (P := rcProc) List.mem_cons_self rcDom_empty

theorem lk2a_rc_arm64_exists_run :
    ∃ obs, lk2aRcArm64Img.image.Returns byteSem "lk2a_rc_bands_native" rcAbi #[] obs ∧
      obs.rc = 0x45DB#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2aRcArm64Real.exists_returns (P := rcProc) List.mem_cons_self rcDom_empty
  exact ⟨obs, hret, hpost⟩

theorem lk2a_bridge_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : bridgeDom ins = true)
    (r : lk2aBridgeArm64Img.image.Returns byteSem "lk2a_bridge_cont_native" bridgeAbi ins obs) :
    obs.rc = 0x163#64 :=
  NativeProc.post_of_returns
    (lk2aBridgeArm64Real.returns (P := bridgeProc) List.mem_cons_self hdom r)

theorem lk2a_bridge_arm64_consistent :
    ¬ QbeCallSpec lk2aBridgeUnit "lk2a_bridge_cont_native" bridgeAbi bridgeDom
        (fun _ _ => False) :=
  lk2aBridgeArm64Real.consistent (P := bridgeProc) List.mem_cons_self bridgeDom_empty

theorem lk2a_bridge_arm64_exists_run :
    ∃ obs, lk2aBridgeArm64Img.image.Returns byteSem "lk2a_bridge_cont_native" bridgeAbi #[] obs ∧
      obs.rc = 0x163#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2aBridgeArm64Real.exists_returns (P := bridgeProc) List.mem_cons_self bridgeDom_empty
  exact ⟨obs, hret, hpost⟩

#assert_std3 lk2aRcNativeMod_moduleOk
#assert_std3 lk2aBridgeNativeMod_moduleOk
#assert_std3 rc_callSpec
#assert_std3 bridge_callSpec

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name :=
    [ ``lk2aRcArm64_abiClean, ``lk2aBridgeArm64_abiClean
    , ``lk2a_rc_arm64_end_to_end, ``lk2a_rc_arm64_consistent, ``lk2a_rc_arm64_exists_run
    , ``lk2a_bridge_arm64_end_to_end, ``lk2a_bridge_arm64_consistent
    , ``lk2a_bridge_arm64_exists_run ]
  for nm in targets do
    let some ci := env.find? nm | throwError "missing {nm}"
    if ci.isUnsafe then
      throwError "unsafe declaration {nm}"
    let axs ← Lean.collectAxioms nm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "disallowed axioms in {nm}: {bad.toList}"

end LeanQbeTest.T.Lk2aLeanObjArm64Test

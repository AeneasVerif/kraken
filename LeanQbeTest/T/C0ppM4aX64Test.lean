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
import LeanQbe.T.Std.Alloc.Src.HeaderElab
import LeanQbe.T.Std.Alloc.Spec.Base
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Std.Alloc.Growable.Proofs.c0_mheap_init
import LeanQbe.T.Std.Alloc.Growable.Proofs.c0_mheap_find_region
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Std.BigNum.Src.BigInt
import LeanQbe.T.Std.BigNum.Spec
import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
import LeanQbe.T.Std.BigNum.LeanNat.Spec
import LeanQbe.T.Std.BigNum.LeanNat.Proofs.ArithProofs
import LeanQbe.T.Std.BigNum.LeanNat.Proofs.SizedBytesProofs
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat

/-!
# End-to-End SysV x86-64 `byteSem` Native Realization for `C0PP-M4a` (`C0ppM4aX64Test`)

Strictly arch-isolated leaf test (`0` Arm64 / `Kraken.AArch64` imports, all private imports per M6,
`<= std3`, `0` `@[extern]`):
1. Certifies the `6`-fn `m4aGrowableMod` (`c0_mheap_init`, `c0_mheap_find_region`, `lk_inc_n`,
   `lk_inc`, `lk_is_exclusive`, `m4a_growable_rc_native`) and `6`-fn `m4aLeanNatMod`
   (`bi_pool_init`, `bi_from_mag1`, `ln_from_u64`, `ln_to_u64_sat`, `ln_sized_bytes_len`,
   `m4a_leannat_sb_native`) into two closed `QbeUnit`s (`ModuleOk`, `<= std3`).
2. Proves `QbeCallSpec` for both entry points (`0x40100#64` and `0x30001#64`).
3. Certifies SysV x86-64 machine code via `linked_seg_cert!` (`hints := live`, `chunkSize := 1`,
   `compile := true`) and builds **closed, zero-hypothesis** `x64_native_image`s +
   `Realization Amd64.Native.byteSem` for both modules.
4. Proves end-to-end `end_to_end`, `consistent`, `exists_run` for both entry points plus strict
   `<= std3` axiom audits!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.C0ppM4aX64Test

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Src.BigInt LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Std.BigNum.LeanNat LeanQbe.T.Std.BigNum.LeanNat.Src
open LeanQbe.T.Std.BigNum.LeanNat.Proofs
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 Arm64 / Kraken.AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arm := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arm.isEmpty then
    throwError "C0ppM4aX64Test leaked Arm64 imports: {arm.toList}"

/-! ## 1. Verified C0 Native Entry Drivers Over `c0MultiHeapMod`, `LeanObj`, & `leanNatMod` -/

c0_alloc_c0! m4aNatDrv "
#include \"c0_alloc_internal.h\"
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"

extern void c0_mheap_init(C0MultiHeap *mh);
extern u64 c0_mheap_find_region(C0MultiHeap *mh, u64 p);
extern void lk_inc(u64 p);
extern u32 lk_is_exclusive(u64 p);

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 ln_from_u64(BiPool *pool, u64 x);
extern u64 ln_to_u64_sat(BiPool *pool, u64 a);
extern u64 ln_sized_bytes_len(BiPool *pool, u64 a);

u64 m4a_growable_rc_native(u64 arena) {
  C0MultiHeap *mh = (C0MultiHeap *)arena;
  u64 obj = arena + 1600ULL + (arena & 1ULL);
  u64 pers = arena + 1616ULL + (arena & 1ULL);
  c0_mheap_init(mh);
  u64 idx = c0_mheap_find_region(mh, obj);
  *(u64 *)obj = 1ULL | (16ULL << 32ULL) | (1ULL << 48ULL) | (3ULL << 56ULL);
  *(u64 *)pers = (8ULL << 32ULL) | (7ULL << 56ULL);
  u64 ex1 = (u64)lk_is_exclusive(obj);
  lk_inc(obj);
  u64 ex2 = (u64)lk_is_exclusive(obj);
  lk_inc(pers);
  u64 exP = (u64)lk_is_exclusive(pers);
  u64 sc = (42ULL << 1ULL) | 1ULL;
  lk_inc(sc);
  u64 exSc = (u64)lk_is_exclusive(sc);
  return (idx << 12ULL) | (ex1 << 8ULL) | (ex2 << 4ULL) | (exP << 1ULL) | exSc;
}

u64 m4a_leannat_sb_native(u64 arena) {
  BiPool *pool = (BiPool *)arena;
  u64 *buf = (u64 *)(arena + 40ULL);
  if (bi_pool_init(pool, buf, 16ULL, 6ULL) != 1ULL) {
    return 0ULL;
  }
  u64 h1 = ln_from_u64(pool, 0x500000000000002AULL);
  if (ln_to_u64_sat(pool, h1) != 0x500000000000002AULL) {
    return 0ULL;
  }
  u64 hSb = ln_from_u64(pool, 0x017A0041ULL);
  u64 sbLen = ln_sized_bytes_len(pool, hSb);
  u64 hBad = ln_from_u64(pool, 2ULL);
  u64 badLen = ln_sized_bytes_len(pool, hBad);
  u64 badOk = (badLen == 0xFFFFFFFFFFFFFFFFULL) ? 1ULL : 0ULL;
  return (sbLen << 16ULL) | badOk;
}
"

def m4aGrowableFns : List Fn :=
  [ c0_mheap_init, c0_mheap_find_region, lk_inc_n, lk_inc, lk_is_exclusive, m4a_growable_rc_native ]

def m4aGrowableMod : LeanQbe.T.Module :=
  { fns := m4aGrowableFns, externs := [], exits := [] }

def m4aLeanNatFns : List Fn :=
  [ bi_pool_init, bi_from_mag1, ln_from_u64, ln_to_u64_sat, ln_sized_bytes_len,
    m4a_leannat_sb_native ]

def m4aLeanNatMod : LeanQbe.T.Module :=
  { fns := m4aLeanNatFns, externs := [], exits := [] }

#guard m4aGrowableMod.fns.length == 6
#guard m4aGrowableMod.checkAcyclic == true
#guard m4aLeanNatMod.fns.length == 6
#guard m4aLeanNatMod.checkAcyclic == true

/-! ## 2. FrameCalc WP Proofs, `ModuleOk`, & `QbeUnit` (`<= std3`) -/

private def growableDrvSpec : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      arena.toNat + 2080 < 2 ^ 64 ∧
      (region arena 2080 ⋆ R) m ∧
      ∀ m', Q (0x40100#64, ()) m'

private def leanNatDrvSpec : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      arena.toNat + 256 < 2 ^ 64 ∧
      (region arena 256 ⋆ R) m ∧
      ∀ m', Q (0x30001#64, ()) m'

private theorem growableDrvSpec_xfree : growableDrvSpec.XFree := by xfree
private theorem leanNatDrvSpec_xfree : leanNatDrvSpec.XFree := by xfree

private def m4aGrowableSpecs : List SpecEntry :=
  [ e_c0_mheap_init
  , e_c0_mheap_find_region
  , ⟨"lk_inc_n", [i64, i64], [], lkIncNSpec, false⟩
  , ⟨"lk_inc", [i64], [], lkIncSpec, false⟩
  , ⟨"lk_is_exclusive", [i64], [i32], lkIsExclusiveSpec, false⟩
  , ⟨"m4a_growable_rc_native", [i64], [i64], growableDrvSpec, false⟩ ]

private def m4aLeanNatSpecs : List SpecEntry :=
  [ ⟨"bi_pool_init", [i64, i64, i64, i64], [i64], biPoolInitSpec, false⟩
  , ⟨"bi_from_mag1", [i64, i64, i64], [i64], biFromMag1Spec, false⟩
  , ⟨"ln_from_u64", [i64, i64], [i64], lnFromU64Spec, false⟩
  , ⟨"ln_to_u64_sat", [i64, i64], [i64], lnToU64SatSpec, false⟩
  , ⟨"ln_sized_bytes_len", [i64, i64], [i64], lnSizedBytesLenSpec, false⟩
  , ⟨"m4a_leannat_sb_native", [i64], [i64], leanNatDrvSpec, false⟩ ]

private abbrev m4aGrowableEnv : Env := Env.ofTable m4aGrowableSpecs
private abbrev m4aLeanNatEnv : Env := Env.ofTable m4aLeanNatSpecs

private theorem region_split_at {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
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

private theorem m4a_growable_rc_native_wp (Γ : Env)
    (hInit : Γ.Has "c0_mheap_init" c0MheapInitSpec)
    (hFind : Γ.Has "c0_mheap_find_region" c0MheapFindRegionSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec) :
    ∀ xs m Q X, growableDrvSpec xs m Q X → Func.wp Γ m4a_growable_rc_native.body xs m Q X := by
  dsimp [m4a_growable_rc_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  have hm0 : (region arena 2080 ⋆ R) m := hm
  rw [show (2080 : Nat) = 1552 + (48 + (9 + (7 + (9 + 455)))) from rfl] at hm0
  rw [region_split_at (by decide), region_split_at (by decide), region_split_at (by decide),
    region_split_at (by decide), region_split_at (by decide)] at hm0
  have ha1600 : arena + BitVec.ofNat 64 1552 + BitVec.ofNat 64 48 =
      arena + (1600 : BitVec 64) := by bv_omega
  have ha1616 : arena + (1600 : BitVec 64) + BitVec.ofNat 64 9 + BitVec.ofNat 64 7 =
      arena + (1616 : BitVec 64) := by bv_omega
  rw [ha1600, ha1616] at hm0
  let obj : BitVec 64 := arena + (1600 : BitVec 64) + (arena &&& (1 : BitVec 64))
  let pers : BitVec 64 := arena + (1616 : BitVec 64) + (arena &&& (1 : BitVec 64))
  have hobj_nskip : ¬(obj = 0#64 ∨ isTaggedScalar obj = true) :=
    aligned_nskip arena (1600 : BitVec 64) (by decide) (by decide)
      (by rw [show ((1600 : BitVec 64)).toNat = 1600 from rfl]; omega)
  have hpers_nskip : ¬(pers = 0#64 ∨ isTaggedScalar pers = true) :=
    aligned_nskip arena (1616 : BitVec 64) (by decide) (by decide)
      (by rw [show ((1616 : BitVec 64)).toNat = 1616 from rfl]; omega)
  let Robj1 : Mem 64 → Prop :=
    region (if (arena &&& (1 : BitVec 64)) = 0#64
      then arena + (1600 : BitVec 64) + 8#64 else arena + (1600 : BitVec 64)) 1
  let Rpers1 : Mem 64 → Prop :=
    region (if (arena &&& (1 : BitVec 64)) = 0#64
      then arena + (1616 : BitVec 64) + 8#64 else arena + (1616 : BitVec 64)) 1
  have hm_a : (region (arena + (1600 : BitVec 64)) 9 ⋆
      (region (arena + (1616 : BitVec 64)) 9 ⋆ region arena 1552 ⋆
       region (arena + BitVec.ofNat 64 1552) 48 ⋆
       region (arena + (1600 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
       region (arena + (1616 : BitVec 64) + BitVec.ofNat 64 9) 455 ⋆ R)) m := by
    framecalc using hm0
  have hm_a1 := sep_mono (fun _ hx => align_cell9 arena (1600 : BitVec 64) hx) hm_a
  rcases sep_ex_l.mp hm_a1 with ⟨w0, hm_a2⟩
  have hm_b : (region (arena + (1616 : BitVec 64)) 9 ⋆
      (cell64 obj w0 ⋆ Robj1 ⋆ region arena 1552 ⋆
       region (arena + BitVec.ofNat 64 1552) 48 ⋆
       region (arena + (1600 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
       region (arena + (1616 : BitVec 64) + BitVec.ofNat 64 9) 455 ⋆ R)) m := by
    dsimp only [obj, Robj1]; framecalc using hm_a2
  have hm_b1 := sep_mono (fun _ hx => align_cell9 arena (1616 : BitVec 64) hx) hm_b
  rcases sep_ex_l.mp hm_b1 with ⟨w1, hm_b2⟩
  let Rrest : Mem 64 → Prop :=
    Robj1 ⋆ Rpers1 ⋆
    region (arena + BitVec.ofNat 64 1552) 48 ⋆
    region (arena + (1600 : BitVec 64) + BitVec.ofNat 64 9) 7 ⋆
    region (arena + (1616 : BitVec 64) + BitVec.ofNat 64 9) 455 ⋆ R
  have hm_slot_pre : (region arena 1552 ⋆ (cell64 obj w0 ⋆ cell64 pers w1 ⋆ Rrest)) m := by
    dsimp only [obj, pers, Rrest, Robj1, Rpers1] at hm_b2 ⊢; framecalc using hm_b2
  have hm_slot : (mheapSlot arena ⋆ (cell64 obj w0 ⋆ cell64 pers w1 ⋆ Rrest)) m :=
    sep_mono (P' := mheapSlot arena) (fun _ => region_to_mheapSlot arena) hm_slot_pre
  unfold Func.wp m4a_growable_rc_native_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val]
      refine ⟨cell64 obj w0 ⋆ cell64 pers w1 ⋆ Rrest, hm_slot, fun m1 hm1 => ?_⟩
      obtain ⟨st, hwf, hregs_eq, _, hm1_st⟩ := unpack_mheapInv hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
          refine ⟨st, cell64 obj w0 ⋆ cell64 pers w1 ⋆ Rrest, hwf, hm1_st, fun idx hidx => ?_⟩
          have hidx_eq : idx = 64#64 := by
            rcases hidx with ⟨hilt, _, _, _⟩ | ⟨rfl, _⟩
            · rw [hregs_eq] at hilt; simp at hilt
            · rfl
          subst hidx_eq
          let hdr1 : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 1#8, tag := 3#8 }
          let hdr2 : LeanObjHdr := lkIncRcN hdr1 1
          let persHdr : LeanObjHdr := { rc := 0#32, csSz := 8#16, other := 0#8, tag := 7#8 }
          have hhdr1_wd : (1#64 ||| (16#64 <<< (32 : Nat)) |||
              (1#64 <<< (48 : Nat)) ||| (3#64 <<< (56 : Nat))) = hdr1.toWord := by decide
          have hpers_wd : ((8#64 <<< (32 : Nat)) ||| (7#64 <<< (56 : Nat))) = persHdr.toWord := by
            decide
          have hm1_c : (cell64 obj w0 ⋆ cell64 pers w1 ⋆ (mheapMem arena st ⋆ Rrest)) m1 :=
            sep_cast hm1_st (by ac_rfl)
          clear hm1_st hm1
          dsimp only [obj, pers] at hm1_c
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i hm2
              apply wp_call_of_spec; apply hExcl; dsimp only [vals, Arg.val, lkIsExclusiveSpec]
              change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
              rw [ite_eq_right hobj_nskip]
              refine ⟨hdr1, LeanObjHdr.bytesRep.atPtr pers persHdr ⋆ mheapMem arena st ⋆ Rrest,
                ?_, ?_⟩
              · change (cell64 obj hdr1.toWord ⋆
                  (cell64 pers persHdr.toWord ⋆ mheapMem arena st ⋆ Rrest)) _
                dsimp only [obj, pers]; rw [← hhdr1_wd, ← hpers_wd]; framecalc using hm2
              · rw [show lkRcIsExcl hdr1.rc = true by decide]; simp only [↓reduceIte]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val, lkIncSpec]
                    change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                    rw [ite_eq_right hobj_nskip]
                    refine ⟨hdr1, LeanObjHdr.bytesRep.atPtr pers persHdr ⋆
                      mheapMem arena st ⋆ Rrest, ?_, fun m3 hm3 => ?_⟩
                    · change (cell64 obj hdr1.toWord ⋆
                        (cell64 pers persHdr.toWord ⋆ mheapMem arena st ⋆ Rrest)) _
                      dsimp only [obj, pers]; rw [← hhdr1_wd, ← hpers_wd]; framecalc using hm2
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hExcl
                          dsimp only [vals, Arg.val, lkIsExclusiveSpec]
                          change if obj = 0#64 ∨ isTaggedScalar obj = true then _ else _
                          rw [ite_eq_right hobj_nskip]
                          refine ⟨hdr2, LeanObjHdr.bytesRep.atPtr pers persHdr ⋆
                            mheapMem arena st ⋆ Rrest, hm3, ?_⟩
                          rw [show lkRcIsExcl hdr2.rc = false by decide]
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hInc
                              dsimp only [vals, Arg.val, lkIncSpec]
                              change if pers = 0#64 ∨ isTaggedScalar pers = true then _ else _
                              rw [ite_eq_right hpers_nskip]
                              refine ⟨persHdr, LeanObjHdr.bytesRep.atPtr obj hdr2 ⋆
                                mheapMem arena st ⋆ Rrest,
                                sep_cast hm3 (by dsimp only [obj, pers, hdr2]; ac_rfl),
                                fun m4 hm4 => ?_⟩
                              rw [lkIncRcN_persistent_noop persHdr 1 rfl] at hm4
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hExcl
                                  dsimp only [vals, Arg.val, lkIsExclusiveSpec]
                                  change if pers = 0#64 ∨ isTaggedScalar pers = true then _ else _
                                  rw [ite_eq_right hpers_nskip]
                                  refine ⟨persHdr, LeanObjHdr.bytesRep.atPtr obj hdr2 ⋆
                                    mheapMem arena st ⋆ Rrest, hm4, ?_⟩
                                  rw [show lkRcIsExcl persHdr.rc = false by decide]
                                  simp only [Bool.false_eq_true, ↓reduceIte]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      have hsc_t : ((42#64 <<< (1 : Nat)) ||| 1#64) = 0#64 ∨
                                          isTaggedScalar ((42#64 <<< (1 : Nat)) ||| 1#64) = true :=
                                        Or.inr (by decide)
                                      apply wp_call_of_spec; apply hInc
                                      dsimp only [vals, Arg.val, lkIncSpec]
                                      change if ((42#64 <<< (1 : Nat)) ||| 1#64) = 0#64 ∨
                                          isTaggedScalar ((42#64 <<< (1 : Nat)) ||| 1#64) = true
                                        then _ else _
                                      rw [ite_eq_left hsc_t]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply wp_call_of_spec; apply hExcl
                                          dsimp only [vals, Arg.val, lkIsExclusiveSpec]
                                          change if ((42#64 <<< (1 : Nat)) ||| 1#64) = 0#64 ∨
                                              isTaggedScalar ((42#64 <<< (1 : Nat)) ||| 1#64) = true
                                            then _ else _
                                          rw [ite_eq_left hsc_t]
                                          sym => fsteps

private theorem m4a_leannat_sb_native_wp (Γ : Env)
    (hPoolInit : Γ.Has "bi_pool_init" biPoolInitSpec)
    (hFromU64 : Γ.Has "ln_from_u64" lnFromU64Spec)
    (hToU64 : Γ.Has "ln_to_u64_sat" lnToU64SatSpec)
    (hSbLen : Γ.Has "ln_sized_bytes_len" lnSizedBytesLenSpec) :
    ∀ xs m Q X, leanNatDrvSpec xs m Q X → Func.wp Γ m4a_leannat_sb_native.body xs m Q X := by
  dsimp [m4a_leannat_sb_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  have hm0 : (region arena 256 ⋆ R) m := hm
  rw [show (256 : Nat) = 168 + 88 from rfl, region_split_at (by decide)] at hm0
  let Rslack : Mem 64 → Prop := region (arena + BitVec.ofNat 64 168) 88 ⋆ R
  have hm_arr : ∃ p0 p1 p2 p3 p4 ws, ws.length = 16 ∧
      (cell64 arena p0 ⋆ cell64 (arena + 8#64) p1 ⋆ cell64 (arena + 16#64) p2 ⋆
       cell64 (arena + 24#64) p3 ⋆ cell64 (arena + 32#64) p4 ⋆
       array64 (arena + 40#64) ws ⋆ Rslack) m := by
    have hA : (region arena 168 ⋆ Rslack) m := by dsimp only [Rslack]; framecalc using hm0
    have hB := sep_mono (fun _ hx => region_to_array64 21 arena (by decide) _ hx) hA
    rcases sep_ex_l.mp hB with ⟨xs, hB1⟩
    rcases sep_pure_l.mp hB1 with ⟨hxsL, harr⟩
    have h5 : (xs.take 5).length = 5 := List.length_take_of_le (by omega)
    have h16 : (xs.drop 5).length = 16 := by simp [hxsL]
    rw [← List.take_append_drop 5 xs, array64_append, h5] at harr
    rcases hhdr : xs.take 5 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
      simp [hhdr] at h5
    rw [hhdr] at harr
    simp only [array64, sep_emp] at harr
    have ha0 : arena + (8 : BitVec 64) = arena + 8#64 := rfl
    have ha1 : arena + 8#64 + (8 : BitVec 64) = arena + 16#64 := by bv_omega
    have ha2 : arena + 16#64 + (8 : BitVec 64) = arena + 24#64 := by bv_omega
    have ha3 : arena + 24#64 + (8 : BitVec 64) = arena + 32#64 := by bv_omega
    have ha4 : arena + BitVec.ofNat 64 (8 * 5) = arena + 40#64 := by bv_omega
    rw [ha0, ha1, ha2, ha3, ha4] at harr
    exact ⟨p0, p1, p2, p3, p4, xs.drop 5, h16, sep_cast harr (by ac_rfl)⟩
  obtain ⟨p0, p1, p2, p3, p4, ws, hwsL, hm1⟩ := hm_arr
  unfold Func.wp m4a_leannat_sb_native_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hPoolInit; dsimp only [vals, Arg.val]
      refine ⟨p0, p1, p2, p3, p4, ws, Rslack, by rw [hwsL]; rfl, by rw [hwsL]; decide,
        sep_cast hm1 (by ac_rfl), fun hgt => absurd hgt (by decide), fun _ m2 hwf2 hm2 => ?_⟩
      let st2 : PoolState :=
        PoolState.mk (arena + 40#64) 0 (ws.take (16 - 6))
          (arena + 40#64 + BitVec.ofNat 64 (8 * (16 - 6))) (ws.drop (16 - 6))
      have hfree2 : st2.freeLimbs = 10 := by
        dsimp only [st2]; unfold PoolState.freeLimbs; simp [hwsL]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hFromU64; dsimp only [vals, Arg.val]
          refine ⟨st2, Rslack, hwf2, by rw [hfree2]; decide, hm2,
            fun h1 st3 m3 hwf3 hExt23 hlen3 _ hden3 hm3 => ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hToU64; dsimp only [vals, Arg.val]
              refine ⟨st3, (0x500000000000002A#64 : BitVec 64).toNat, Rslack, hwf3, hden3, hm3, ?_⟩
              rw [show lnToU64Sat (0x500000000000002A#64 : BitVec 64).toNat =
                  0x500000000000002A#64 by decide]
              have hfree3 : 2 ≤ st3.freeLimbs := by
                have := hExt23.2.2.1; unfold PoolState.freeLimbs at hfree2 ⊢
                have hlen2 : st2.len = 0 := rfl; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hFromU64; dsimp only [vals, Arg.val]
                  refine ⟨st3, Rslack, hwf3, hfree3, hm3,
                    fun hSb st4 m4 hwf4 hExt34 hlen4 _ hden4 hm4 => ?_⟩
                  have hsb_val :
                      (0x017A0041#64 : BitVec 64).toNat = encodeBytes [0x41, 0x00, 0x7A] :=
                    by decide
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hSbLen; dsimp only [vals, Arg.val]
                      refine ⟨st4, (0x017A0041#64 : BitVec 64).toNat, Rslack, hwf4, hden4, hm4,
                        ?_, ?_⟩
                      · intro _
                        have hblen : byteLen (0x017A0041#64 : BitVec 64).toNat = 3 := by
                          rw [hsb_val]; exact byteLen_encodeBytes [0x41, 0x00, 0x7A]
                        rw [hblen]
                        have hfree4 : 2 ≤ st4.freeLimbs := by
                          have := hExt23.2.2.1; have := hExt34.2.2.1
                          unfold PoolState.freeLimbs at hfree2 ⊢
                          have hlen2 : st2.len = 0 := rfl; omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hFromU64; dsimp only [vals, Arg.val]
                            refine ⟨st4, Rslack, hwf4, hfree4, hm4,
                              fun hBad st5 m5 hwf5 _ _ _ hden5 hm5 => ?_⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hSbLen; dsimp only [vals, Arg.val]
                                refine ⟨st5, (2#64 : BitVec 64).toNat, Rslack, hwf5, hden5, hm5,
                                  ?_, ?_⟩
                                · intro hok
                                  exfalso
                                  have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
                                  rw [h2] at hok
                                  have hlog : Nat.log2 2 % 8 = 1 := by decide
                                  have := hok.1.2; omega
                                · intro _
                                  sym => fsteps
                      · intro hbad
                        exfalso
                        rw [hsb_val] at hbad
                        exact hbad ⟨isEncodedBytes_encodeBytes [0x41, 0x00, 0x7A],
                          by rw [byteLen_encodeBytes]; decide⟩

private theorem m4aGrowable_checkAcyclic : m4aGrowableMod.checkAcyclic = true := by t_kernel_rfl
private theorem m4aLeanNat_checkAcyclic : m4aLeanNatMod.checkAcyclic = true := by t_kernel_rfl

private theorem m4aGrowableSpecs_sigs :
    m4aGrowableSpecs.map SpecEntry.sig = m4aGrowableMod.fns.map Fn.sig := rfl

private theorem m4aLeanNatSpecs_sigs :
    m4aLeanNatSpecs.map SpecEntry.sig = m4aLeanNatMod.fns.map Fn.sig := rfl

private theorem m4aGrowable_allFns_wf : AllFns Fn.Wf m4aGrowableMod.fns := by
  have hmh : ∀ f ∈ c0_mheap_fns, f.Wf := fun f hf =>
    c0MultiHeapMod_wf f (by rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf)
  simp only [AllFns, m4aGrowableMod, m4aGrowableFns]
  exact ⟨hmh _ (by simp [c0_mheap_fns]), hmh _ (by simp [c0_mheap_fns]),
    lk_inc_n_wf, lk_inc_wf, lk_is_exclusive_wf,
    m4a_growable_rc_native_wf, trivial⟩

private theorem m4aLeanNat_allFns_wf : AllFns Fn.Wf m4aLeanNatMod.fns := by
  simp only [AllFns, m4aLeanNatMod, m4aLeanNatFns]
  exact ⟨bi_pool_init_wf, bi_from_mag1_wf, ln_from_u64_wf, ln_to_u64_sat_wf,
    ln_sized_bytes_len_wf, m4a_leannat_sb_native_wf, trivial⟩

private theorem m4aGrowableSegCert : SegCert [] m4aGrowableMod.fns m4aGrowableSpecs := by
  intro Γ _hDeps hOwn
  have hMInit := hOwn.has (e := e_c0_mheap_init) (by simp [m4aGrowableSpecs]) c0MheapInitSpec_xfree
  have hMFind := hOwn.has (e := e_c0_mheap_find_region) (by simp [m4aGrowableSpecs])
    c0MheapFindRegionSpec_xfree
  have hLkIncN := Env.Sat.has_of_noExit_false
    (e := ⟨"lk_inc_n", [i64, i64], [], lkIncNSpec, false⟩)
    hOwn (by simp [m4aGrowableSpecs]) rfl
  have hLkInc := Env.Sat.has_of_noExit_false
    (e := ⟨"lk_inc", [i64], [], lkIncSpec, false⟩)
    hOwn (by simp [m4aGrowableSpecs]) rfl
  have hLkExcl := Env.Sat.has_of_noExit_false
    (e := ⟨"lk_is_exclusive", [i64], [i32], lkIsExclusiveSpec, false⟩)
    hOwn (by simp [m4aGrowableSpecs]) rfl
  simp only [TableImpl, m4aGrowableMod, m4aGrowableFns, m4aGrowableSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, c0_mheap_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, c0_mheap_find_region_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_n_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_wp Γ hLkIncN⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, m4a_growable_rc_native_wp Γ hMInit hMFind hLkInc hLkExcl⟩,
    trivial⟩

private theorem m4aLeanNatSegCert : SegCert [] m4aLeanNatMod.fns m4aLeanNatSpecs := by
  intro Γ _hDeps hOwn
  have hPoolInit := Env.Sat.has_of_noExit_false
    (e := ⟨"bi_pool_init", [i64, i64, i64, i64], [i64], biPoolInitSpec, false⟩)
    hOwn (by simp [m4aLeanNatSpecs]) rfl
  have hMag1 := Env.Sat.has_of_noExit_false
    (e := ⟨"bi_from_mag1", [i64, i64, i64], [i64], biFromMag1Spec, false⟩)
    hOwn (by simp [m4aLeanNatSpecs]) rfl
  have hFromU64 := Env.Sat.has_of_noExit_false
    (e := ⟨"ln_from_u64", [i64, i64], [i64], lnFromU64Spec, false⟩)
    hOwn (by simp [m4aLeanNatSpecs]) rfl
  have hToU64 := Env.Sat.has_of_noExit_false
    (e := ⟨"ln_to_u64_sat", [i64, i64], [i64], lnToU64SatSpec, false⟩)
    hOwn (by simp [m4aLeanNatSpecs]) rfl
  have hSbLen := Env.Sat.has_of_noExit_false
    (e := ⟨"ln_sized_bytes_len", [i64, i64], [i64], lnSizedBytesLenSpec, false⟩)
    hOwn (by simp [m4aLeanNatSpecs]) rfl
  simp only [TableImpl, m4aLeanNatMod, m4aLeanNatFns, m4aLeanNatSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, bi_pool_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bi_from_mag1_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ln_from_u64_wp Γ hMag1⟩,
    ⟨⟨rfl, rfl, rfl⟩, ln_to_u64_sat_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ln_sized_bytes_len_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, m4a_leannat_sb_native_wp Γ hPoolInit hFromU64 hToU64 hSbLen⟩,
    trivial⟩

private theorem m4aGrowableMod_moduleOk : ModuleOk m4aGrowableEnv m4aGrowableMod :=
  ModuleOk.ofCanonicalSigs m4aGrowable_checkAcyclic m4aGrowable_allFns_wf m4aGrowableSpecs_sigs
    (fun Γ hOwn => m4aGrowableSegCert Γ (Env.Sat.nil Γ) hOwn)

private theorem m4aLeanNatMod_moduleOk : ModuleOk m4aLeanNatEnv m4aLeanNatMod :=
  ModuleOk.ofCanonicalSigs m4aLeanNat_checkAcyclic m4aLeanNat_allFns_wf m4aLeanNatSpecs_sigs
    (fun Γ hOwn => m4aLeanNatSegCert Γ (Env.Sat.nil Γ) hOwn)

private def m4aGrowableUnit : QbeUnit :=
  ⟨m4aGrowableMod, m4aGrowableEnv, m4aGrowableMod_moduleOk⟩

private def m4aLeanNatUnit : QbeUnit :=
  ⟨m4aLeanNatMod, m4aLeanNatEnv, m4aLeanNatMod_moduleOk⟩

/-! ## 3. Arch-Free `NativeProc` Contracts (`m4a_growable_rc_native` & `m4a_leannat_sb_native`) -/

private def growableAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[2080]
private def growableDom : NativeDom := nativeArenaDom growableAbi
private def growablePost : NativePost := fun _ obs => obs.rc = 0x40100#64

private def leanNatAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[256]
private def leanNatDom : NativeDom := nativeArenaDom leanNatAbi
private def leanNatPost : NativePost := fun _ obs => obs.rc = 0x30001#64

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

private theorem m4aGrowableEnv_sat : m4aGrowableEnv.Sat m4aGrowableSpecs :=
  Env.Sat.ofTable_self (by decide)

private theorem m4aLeanNatEnv_sat : m4aLeanNatEnv.Sat m4aLeanNatSpecs :=
  Env.Sat.ofTable_self (by decide)

private theorem m4aGrowable_fn_sound {fn : Fn} (hfn : fn ∈ m4aGrowableMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : m4aGrowableEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp m4aGrowableEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic m4aGrowable_checkAcyclic)
    (m4aGrowableSegCert m4aGrowableEnv (Env.Sat.nil m4aGrowableEnv) m4aGrowableEnv_sat)
    fn hfn xs m Q X hspec

private theorem m4aLeanNat_fn_sound {fn : Fn} (hfn : fn ∈ m4aLeanNatMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : m4aLeanNatEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp m4aLeanNatEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic m4aLeanNat_checkAcyclic)
    (m4aLeanNatSegCert m4aLeanNatEnv (Env.Sat.nil m4aLeanNatEnv) m4aLeanNatEnv_sat)
    fn hfn xs m Q X hspec

private theorem mem6_5 {α : Type _} {x0 x1 x2 x3 x4 x5 : α} : x5 ∈ [x0, x1, x2, x3, x4, x5] := by
  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem growable_callSpec :
    QbeCallSpec m4aGrowableUnit "m4a_growable_rc_native" growableAbi growableDom growablePost := by
  refine ⟨m4a_growable_rc_native.body, ?_, rfl, fun _ h => h, ?_⟩
  · change m4a_growable_rc_native ∈ m4aGrowableFns; exact mem6_5
  intro ins _ inBufs scrBufs _ hscr _ hnw m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  have hp_fit : p.toNat + 2080 < 2 ^ 64 := by
    have h0 := hnw (p, List.replicate 2080 0) List.mem_cons_self
    dsimp only at h0; rw [List.length_replicate] at h0; exact h0
  apply m4aGrowable_fn_sound (fn := m4a_growable_rc_native) mem6_5
  apply (m4aGrowableEnv_sat.has
    (e := ⟨"m4a_growable_rc_native", [i64], [i64], growableDrvSpec, false⟩)
    mem6_5 growableDrvSpec_xfree)
  exact ⟨arenaMem inBufs, hp_fit, arena_region hm, fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

private theorem leanNat_callSpec :
    QbeCallSpec m4aLeanNatUnit "m4a_leannat_sb_native" leanNatAbi leanNatDom leanNatPost := by
  refine ⟨m4a_leannat_sb_native.body, ?_, rfl, fun _ h => h, ?_⟩
  · change m4a_leannat_sb_native ∈ m4aLeanNatFns; exact mem6_5
  intro ins _ inBufs scrBufs _ hscr _ hnw m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  have hp_fit : p.toNat + 256 < 2 ^ 64 := by
    have h0 := hnw (p, List.replicate 256 0) List.mem_cons_self
    dsimp only at h0; rw [List.length_replicate] at h0; exact h0
  apply m4aLeanNat_fn_sound (fn := m4a_leannat_sb_native) mem6_5
  apply (m4aLeanNatEnv_sat.has
    (e := ⟨"m4a_leannat_sb_native", [i64], [i64], leanNatDrvSpec, false⟩)
    mem6_5 leanNatDrvSpec_xfree)
  exact ⟨arenaMem inBufs, hp_fit, arena_region hm, fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

private def growableProc : NativeProc :=
  { unit := m4aGrowableUnit, fn := "m4a_growable_rc_native", abi := growableAbi,
    dom := growableDom, post := growablePost, spec := growable_callSpec }

private def leanNatProc : NativeProc :=
  { unit := m4aLeanNatUnit, fn := "m4a_leannat_sb_native", abi := leanNatAbi,
    dom := leanNatDom, post := leanNatPost, spec := leanNat_callSpec }

private theorem growableDom_empty : growableDom #[] = true := rfl
private theorem leanNatDom_empty : leanNatDom #[] = true := rfl

/-! ## 4. Closed Zero-Hypothesis SysV x86-64 `byteSem` Realizations (`<= std3`) -/

open scoped LeanQbe.T in
linked_seg_cert! m4aGrowableX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean m4aGrowableMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := true)

open scoped LeanQbe.T in
linked_seg_cert! m4aLeanNatX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean m4aLeanNatMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := true)

private def m4aGrowableExports : List Sym := ["m4a_growable_rc_native"]
private def m4aLeanNatExports : List Sym := ["m4a_leannat_sb_native"]

x64_native_image m4aGrowableX64Img := m4aGrowableX64Cert.code exports ["m4a_growable_rc_native"]
x64_native_image m4aLeanNatX64Img := m4aLeanNatX64Cert.code exports ["m4a_leannat_sb_native"]

theorem m4aGrowableX64Img_ok : ImageOk m4aGrowableX64Img m4aGrowableExports :=
  ImageOk.of_checkValidNat m4aGrowableX64Img.valid

theorem m4aLeanNatX64Img_ok : ImageOk m4aLeanNatX64Img m4aLeanNatExports :=
  ImageOk.of_checkValidNat m4aLeanNatX64Img.valid

private theorem m4aGrowableX64_abiClean : abiClean m4aGrowableX64Cert.code = true := by t_kernel_rfl
private theorem m4aLeanNatX64_abiClean : abiClean m4aLeanNatX64Cert.code = true := by t_kernel_rfl

private theorem m4aGrowableX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + m4aGrowableX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (m4aGrowableX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck m4aGrowableX64Img.check base).prog = true
  rw [(checkImage_loaded m4aGrowableX64Img.check base hfit).1]
  t_kernel_rfl

private theorem m4aLeanNatX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + m4aLeanNatX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (m4aLeanNatX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck m4aLeanNatX64Img.check base).prog = true
  rw [(checkImage_loaded m4aLeanNatX64Img.check base hfit).1]
  t_kernel_rfl

/-- Closed, host-free SysV x86-64 `byteSem` realization for `Growable` + `RC`. -/
private noncomputable def m4aGrowableX64Real : Realization byteSem m4aGrowableUnit :=
  realizeLinked m4aGrowableUnit m4aGrowableX64Cert (by decide) m4aGrowableX64Img
    m4aGrowableExports m4aGrowableX64Img_ok m4aGrowableX64Img.hostOf m4aGrowableX64Img.loaded
    m4aGrowableX64_abiClean m4aGrowableX64_noBareRelLabel

/-- Closed, host-free SysV x86-64 `byteSem` realization for `LeanNat` + `SizedBytes`. -/
private noncomputable def m4aLeanNatX64Real : Realization byteSem m4aLeanNatUnit :=
  realizeLinked m4aLeanNatUnit m4aLeanNatX64Cert (by decide) m4aLeanNatX64Img
    m4aLeanNatExports m4aLeanNatX64Img_ok m4aLeanNatX64Img.hostOf m4aLeanNatX64Img.loaded
    m4aLeanNatX64_abiClean m4aLeanNatX64_noBareRelLabel

theorem growable_x64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : growableDom ins = true)
    (r : m4aGrowableX64Img.Returns byteSem "m4a_growable_rc_native" growableAbi ins obs) :
    obs.rc = 0x40100#64 :=
  NativeProc.post_of_returns
    (m4aGrowableX64Real.returns (P := growableProc) List.mem_cons_self hdom r)

theorem growable_x64_consistent :
    ¬ QbeCallSpec m4aGrowableUnit "m4a_growable_rc_native" growableAbi growableDom
        (fun _ _ => False) :=
  m4aGrowableX64Real.consistent (P := growableProc) List.mem_cons_self growableDom_empty

theorem growable_x64_exists_run :
    ∃ obs, m4aGrowableX64Img.Returns byteSem "m4a_growable_rc_native" growableAbi #[] obs ∧
      obs.rc = 0x40100#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    m4aGrowableX64Real.exists_returns (P := growableProc) List.mem_cons_self growableDom_empty
  exact ⟨obs, hret, hpost⟩

theorem leannat_x64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : leanNatDom ins = true)
    (r : m4aLeanNatX64Img.Returns byteSem "m4a_leannat_sb_native" leanNatAbi ins obs) :
    obs.rc = 0x30001#64 :=
  NativeProc.post_of_returns
    (m4aLeanNatX64Real.returns (P := leanNatProc) List.mem_cons_self hdom r)

theorem leannat_x64_consistent :
    ¬ QbeCallSpec m4aLeanNatUnit "m4a_leannat_sb_native" leanNatAbi leanNatDom
        (fun _ _ => False) :=
  m4aLeanNatX64Real.consistent (P := leanNatProc) List.mem_cons_self leanNatDom_empty

theorem leannat_x64_exists_run :
    ∃ obs, m4aLeanNatX64Img.Returns byteSem "m4a_leannat_sb_native" leanNatAbi #[] obs ∧
      obs.rc = 0x30001#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    m4aLeanNatX64Real.exists_returns (P := leanNatProc) List.mem_cons_self leanNatDom_empty
  exact ⟨obs, hret, hpost⟩

#assert_std3 m4aGrowableMod_moduleOk
#assert_std3 m4aLeanNatMod_moduleOk
#assert_std3 growable_callSpec
#assert_std3 leanNat_callSpec

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name :=
    [ ``m4aGrowableX64Img_ok, ``m4aLeanNatX64Img_ok
    , ``growable_x64_end_to_end, ``growable_x64_consistent, ``growable_x64_exists_run
    , ``leannat_x64_end_to_end, ``leannat_x64_consistent, ``leannat_x64_exists_run ]
  for nm in targets do
    let some ci := env.find? nm | throwError "missing {nm}"
    if ci.isUnsafe then
      throwError "unsafe declaration {nm}"
    let axs ← Lean.collectAxioms nm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "disallowed axioms in {nm}: {bad.toList}"

end LeanQbeTest.T.C0ppM4aX64Test

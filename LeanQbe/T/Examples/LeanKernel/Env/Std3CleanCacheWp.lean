/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 WPs for `Env/Std3CleanCacheC0` Flags & Core Helpers (`Env/Std3CleanCacheWp`)

Architecture- & `Accel/`-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`,
`set_option framecalc.check true`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`) FrameCalc V2.10
verification of:
1. All `9/9` O(1)/table flag & per-entry clean-bit functions in `lkStd3CleanFlags_fns`:
   `lk_env_clean_valid`, `lk_env_invalidate_clean`, `lk_env_pins_cache_hit`,
   `lk_env_pins_cache_set`, `lk_env_find_entry_state`, `lk_env_is_entry_clean`,
   `lk_env_find_clean_cinfo`, `lk_env_set_entry_clean`, `lk_env_mark_quot_clean4`.
2. Closed `244`-function `ModuleOk` (`lkStd3CleanFlagsCertMod`, `0` externs, `0` exits).
3. Zero-alloc `lk_sc_fast_app_lit_eq_wp` & `~200 ns` `lk_env_const_proof_fastpath_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.Std3CleanCacheWp leaked forbidden imports: {bad.toList}"

private theorem bv64_mul32_eq_sc (i : BitVec 64) (hi : i.toNat * 32 < 2 ^ 64) :
    i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

public section

/-! ## 1. Pure Bit-Layout Predicates & `SpecMono` / `lkCps` Combinators -/

/-- Pure `clean_valid` bit check matching `lk_env_clean_valid`. -/
@[expose] def lkEnvCleanValidOfBits (qi : BitVec 32) (upEnv : BitVec 64) : Bool :=
  upEnv == 0#64 && (qi &&& 0x100#32) != 0#32

/-- Pure per-slot `LK_ENTRY_STD3_CLEAN` bit check. -/
@[expose] def lkEnvSlotCleanOfBits (s : LkEnvSlot) : Bool :=
  (s.state &&& 3#64) == 1#64 && (s.state &&& 0x0000000100000000#64) != 0#64

/-- Pure map of clean constants extracted from `LkEnv` slots & header bits. -/
@[expose] def lkEnvCleanMap (slots : List LkEnvSlot) (kns : Nat → Option LkName)
    (cap : BitVec 64) (qi : BitVec 32) (upEnv : BitVec 64) (nm : LkName) : Bool :=
  if lkEnvCleanValidOfBits qi upEnv then
    match lkEnvFindSlot slots kns nm.hash nm (cap - 1#64)
        (nm.hash &&& (cap - 1#64)) cap.toNat with
    | some j => lkEnvSlotCleanOfBits (slots[j]!)
    | none => false
  else false

theorem lkEnvCleanMap_invalidate_bits (slots : List LkEnvSlot) (kns : Nat → Option LkName)
    (cap : BitVec 64) (qi : BitVec 32) (upEnv : BitVec 64) :
    lkEnvCleanMap slots kns cap (qi &&& 1#32) upEnv = fun _ => false := by
  funext nm
  have h0 : ((qi &&& 1#32) &&& 0x100#32) = 0#32 := by
    rw [BitVec.and_assoc]; change (qi &&& 0#32) = 0#32; simp
  simp [lkEnvCleanMap, lkEnvCleanValidOfBits, h0]

theorem lkEnvCleanMap_attach_upstream (slots : List LkEnvSlot) (kns : Nat → Option LkName)
    (cap : BitVec 64) (qi : BitVec 32) {upEnv : BitVec 64} (hup : upEnv ≠ 0#64) :
    lkEnvCleanMap slots kns cap qi upEnv = fun _ => false := by
  funext nm
  simp [lkEnvCleanMap, lkEnvCleanValidOfBits, hup]

/-- Helper for exit-free CPS call specs. -/
@[expose] def scCps {as bs : List Ty} (S : Spec as bs) (xs : Tup Val as) (K : Post bs)
    (m : Mem 64) : Prop :=
  S xs m K (fun _ _ _ _ => False)

/-- Monotonicity predicate for `Spec`. -/
@[expose] def ScSpecMono {as bs : List Ty} (S : Spec as bs) : Prop :=
  ∀ xs m Q1 Q2 X1 X2, S xs m Q1 X1 →
    (∀ r m', Q1 r m' → Q2 r m') → S xs m Q2 X2

theorem scCps_mono {as bs : List Ty} {S : Spec as bs} (hM : ScSpecMono S)
    {xs : Tup Val as} {m : Mem 64} {K1 K2 : Post bs}
    (h : scCps S xs K1 m) (hi : ∀ r m', K1 r m' → K2 r m') : scCps S xs K2 m :=
  hM xs m K1 K2 _ _ h hi

theorem sc_wp_call_m {Γ : Env} {as bs rs : List Ty} {hint : InlineHint} {f : Sym}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost} {K : Post bs}
    (hHas : Γ.Has f S) (hM : ScSpecMono S) (hPre : scCps S (vals args) K m)
    (hk : ∀ r m', K r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  ⟨K, fun _ _ _ _ => False, hHas (vals args) m K _ (hM _ _ _ _ _ _ hPre fun _ _ h => h),
    hk, fun _ _ _ _ h => h.elim⟩

/-! ## 2. FrameCalc V2.10 WPs for All `9/9` `lkStd3CleanFlags_fns` -/

@[expose] def lkEnvCleanValidSpec : Spec [i64] [i32] :=
  fun (env, ()) m Q _ =>
    if env = 0#64 then Q (0#32, ()) m
    else ∃ (upEnv : BitVec 64) (Ru : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ Ru) m ∧
      if upEnv ≠ 0#64 then Q (0#32, ()) m
      else ∃ (qi : BitVec 32) (Rq : Mem 64 → Prop),
        (cell (t := i32) (env + 32#64) qi ⋆ Rq) m ∧
        Q (if (qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32, ()) m

theorem lkEnvCleanValidSpec_mono : ScSpecMono lkEnvCleanValidSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkEnvCleanValidSpec] at h ⊢
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, Ru, hmu, hbr⟩; refine ⟨up, Ru, hmu, ?_⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢; rcases hbr with ⟨qi, Rq, hmq, hq⟩; exact ⟨qi, Rq, hmq, hi _ _ hq⟩

theorem lk_env_clean_valid_wp (Γ : Env) :
    ∀ xs m Q X, lkEnvCleanValidSpec xs m Q X → Func.wp Γ lk_env_clean_valid.body xs m Q X := by
  dsimp [lk_env_clean_valid]; rintro ⟨env, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_clean_valid_body; dsimp only [lkEnvCleanValidSpec] at h
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h; rcases h with ⟨up, Ru, hmu, hbr⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr; sym => fsteps
  rw [ite_eq_right hup] at hbr; have hup0 : up = 0#64 := Classical.not_not.mp hup; subst hup0
  rcases hbr with ⟨qi, Rq, hmq, hq⟩
  by_cases hcv : (qi &&& 0x100#32) ≠ 0#32
  · rw [ite_eq_left hcv] at hq; sym => fsteps
  · rw [ite_eq_right hcv] at hq
    have hcv0 : (qi &&& 0x100#32) = 0#32 := Classical.not_not.mp hcv; sym => fsteps

@[expose] def lkEnvInvalidateCleanSpec : Spec [i64] [] :=
  fun (env, ()) m Q _ =>
    if env = 0#64 then Q () m
    else ∃ (qi : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (env + 32#64) qi ⋆ R) m ∧
      ∀ m', (cell (t := i32) (env + 32#64) (qi &&& 1#32) ⋆ R) m' → Q () m'

theorem lkEnvInvalidateCleanSpec_mono : ScSpecMono lkEnvInvalidateCleanSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkEnvInvalidateCleanSpec] at h ⊢
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨qi, R, hm, hk⟩
  exact ⟨qi, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

theorem lk_env_invalidate_clean_wp (Γ : Env) :
    ∀ xs m Q X, lkEnvInvalidateCleanSpec xs m Q X →
      Func.wp Γ lk_env_invalidate_clean.body xs m Q X := by
  dsimp [lk_env_invalidate_clean]; rintro ⟨env, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_invalidate_clean_body; dsimp only [lkEnvInvalidateCleanSpec] at h
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h; rcases h with ⟨qi, R, hm, hk⟩
  sym => fsteps; ftactic => framecalc

@[expose] def lkEnvPinsCacheHitSpec : Spec [i64, i64, i64] [i32] :=
  fun (env, pinsPtr, numPins, ()) m Q _ =>
    if env = 0#64 then Q (0#32, ()) m
    else ∃ (upEnv : BitVec 64) (Ru : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ Ru) m ∧
      if upEnv ≠ 0#64 then Q (0#32, ()) m
      else if pinsPtr = 0#64 ∨ numPins = 0#64 ∨ (65535#64 : BitVec 64).ult numPins = true then
        Q (0#32, ()) m
      else ∃ (fl : BitVec 32) (Rfl : Mem 64 → Prop),
        (cell (t := i32) (env + 32#64) fl ⋆ Rfl) m ∧
        if (fl &&& 0x100#32) = 0#32 ∨ (fl &&& 0x200#32) = 0#32 then Q (0#32, ()) m
        else if (fl >>> 16#32).zeroExtend 64 ≠ numPins then Q (0#32, ()) m
        else ∃ (upGen : BitVec 64) (Rg : Mem 64 → Prop),
          (cell64 (env + 56#64) upGen ⋆ Rg) m ∧
          Q (if upGen = pinsPtr then 1#32 else 0#32, ()) m

theorem lkEnvPinsCacheHitSpec_mono : ScSpecMono lkEnvPinsCacheHitSpec := by
  rintro ⟨env, p, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkEnvPinsCacheHitSpec] at h ⊢
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, Ru, hmu, hbr⟩; refine ⟨up, Ru, hmu, ?_⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢
  by_cases hp : p = 0#64 ∨ n = 0#64 ∨ (65535#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hp] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hp] at hbr ⊢; rcases hbr with ⟨fl, Rfl, hmf, hbr2⟩; refine ⟨fl, Rfl, hmf, ?_⟩
  by_cases hfl : (fl &&& 0x100#32) = 0#32 ∨ (fl &&& 0x200#32) = 0#32
  · rw [ite_eq_left hfl] at hbr2 ⊢; exact hi _ _ hbr2
  rw [ite_eq_right hfl] at hbr2 ⊢
  by_cases hc : (fl >>> 16#32).zeroExtend 64 ≠ n
  · rw [ite_eq_left hc] at hbr2 ⊢; exact hi _ _ hbr2
  rw [ite_eq_right hc] at hbr2 ⊢; rcases hbr2 with ⟨ug, Rg, hmg, hq⟩; exact ⟨ug, Rg, hmg, hi _ _ hq⟩

theorem lk_env_pins_cache_hit_wp (Γ : Env) :
    ∀ xs m Q X, lkEnvPinsCacheHitSpec xs m Q X → Func.wp Γ lk_env_pins_cache_hit.body xs m Q X := by
  dsimp [lk_env_pins_cache_hit]; rintro ⟨env, pinsPtr, numPins, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_pins_cache_hit_body; dsimp only [lkEnvPinsCacheHitSpec] at h
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h; rcases h with ⟨up, Ru, hmu, hbr⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr; sym => fsteps
  rw [ite_eq_right hup] at hbr; have hup0 : up = 0#64 := Classical.not_not.mp hup; subst hup0
  by_cases hp : pinsPtr = 0#64 ∨ numPins = 0#64 ∨ (65535#64 : BitVec 64).ult numPins = true
  · rw [ite_eq_left hp] at hbr
    by_cases h1 : pinsPtr = 0#64; · subst h1; sym => fsteps
    by_cases h2 : numPins = 0#64; · subst h2; sym => fsteps
    have h3 := (hp.resolve_left h1).resolve_left h2; sym => fsteps
  rw [ite_eq_right hp] at hbr
  have ⟨hp0, hp1⟩ := not_or.mp hp; have ⟨hn0, hltN⟩ := not_or.mp hp1
  have hltF : (65535#64 : BitVec 64).ult numPins = false := Bool.eq_false_iff.mpr hltN
  rcases hbr with ⟨fl, Rfl, hmf, hbr2⟩
  by_cases hfl : (fl &&& 0x100#32) = 0#32 ∨ (fl &&& 0x200#32) = 0#32
  · rw [ite_eq_left hfl] at hbr2
    by_cases hf1 : (fl &&& 0x100#32) = 0#32; · sym => fsteps
    have hf2 := hfl.resolve_left hf1; sym => fsteps
  rw [ite_eq_right hfl] at hbr2; have ⟨hf1, hf2⟩ := not_or.mp hfl
  by_cases hcnt : (fl >>> 16#32).zeroExtend 64 ≠ numPins
  · rw [ite_eq_left hcnt] at hbr2; sym => fsteps
  rw [ite_eq_right hcnt] at hbr2
  have hcntEq : (fl >>> 16#32).zeroExtend 64 = numPins := Classical.not_not.mp hcnt
  rcases hbr2 with ⟨ug, Rg, hmg, hq⟩
  by_cases hug : ug = pinsPtr
  · rw [ite_eq_left hug] at hq; subst hug; sym => fsteps
  · rw [ite_eq_right hug] at hq; sym => fsteps

@[expose] def lkEnvPinsCacheSetSpec : Spec [i64, i64, i64] [] :=
  fun (env, pinsPtr, numPins, ()) m Q _ =>
    if env = 0#64 then Q () m
    else ∃ (upEnv : BitVec 64) (Ru : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ Ru) m ∧
      if upEnv ≠ 0#64 then Q () m
      else if pinsPtr = 0#64 ∨ numPins = 0#64 ∨ (65535#64 : BitVec 64).ult numPins = true then
        Q () m
      else ∃ (fl : BitVec 32) (oldGen : BitVec 64) (R : Mem 64 → Prop),
        (cell (t := i32) (env + 32#64) fl ⋆ cell64 (env + 56#64) oldGen ⋆ R) m ∧
        if (fl &&& 0x100#32) = 0#32 then Q () m
        else
          let fl' := ((fl &&& 0xFFFF#32) ||| 0x200#32) ||| (numPins.setWidth 32 <<< 16#32)
          ∀ m', (cell (t := i32) (env + 32#64) fl' ⋆ cell64 (env + 56#64) pinsPtr ⋆ R) m' →
            Q () m'

theorem lkEnvPinsCacheSetSpec_mono : ScSpecMono lkEnvPinsCacheSetSpec := by
  rintro ⟨env, p, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkEnvPinsCacheSetSpec] at h ⊢
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, Ru, hmu, hbr⟩; refine ⟨up, Ru, hmu, ?_⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢
  by_cases hp : p = 0#64 ∨ n = 0#64 ∨ (65535#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hp] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hp] at hbr ⊢; rcases hbr with ⟨fl, og, R, hm, hbr2⟩; refine ⟨fl, og, R, hm, ?_⟩
  by_cases hfl : (fl &&& 0x100#32) = 0#32; · rw [ite_eq_left hfl] at hbr2 ⊢; exact hi _ _ hbr2
  rw [ite_eq_right hfl] at hbr2 ⊢; exact fun m' hm' => hi _ _ (hbr2 m' hm')

theorem lk_env_pins_cache_set_wp (Γ : Env) :
    ∀ xs m Q X, lkEnvPinsCacheSetSpec xs m Q X → Func.wp Γ lk_env_pins_cache_set.body xs m Q X := by
  dsimp [lk_env_pins_cache_set]; rintro ⟨env, pinsPtr, numPins, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_pins_cache_set_body; dsimp only [lkEnvPinsCacheSetSpec] at h
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h; rcases h with ⟨up, Ru, hmu, hbr⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr; sym => fsteps
  rw [ite_eq_right hup] at hbr; have hup0 : up = 0#64 := Classical.not_not.mp hup; subst hup0
  by_cases hp : pinsPtr = 0#64 ∨ numPins = 0#64 ∨ (65535#64 : BitVec 64).ult numPins = true
  · rw [ite_eq_left hp] at hbr
    by_cases h1 : pinsPtr = 0#64; · subst h1; sym => fsteps
    by_cases h2 : numPins = 0#64; · subst h2; sym => fsteps
    have h3 := (hp.resolve_left h1).resolve_left h2; sym => fsteps
  rw [ite_eq_right hp] at hbr
  have ⟨hp0, hp1⟩ := not_or.mp hp; have ⟨hn0, hltN⟩ := not_or.mp hp1
  have hltF : (65535#64 : BitVec 64).ult numPins = false := Bool.eq_false_iff.mpr hltN
  rcases hbr with ⟨fl, og, R, hm, hbr2⟩
  by_cases hfl : (fl &&& 0x100#32) = 0#32
  · rw [ite_eq_left hfl] at hbr2; sym => fsteps
  rw [ite_eq_right hfl] at hbr2; sym => fsteps; ftactic => framecalc

/-- Exact linear-probe spec for `lk_env_find_entry_state(pool, env, name)`. -/
@[expose] def lkEnvFindEntryStateSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, name, ()) m Q _ =>
    if env = 0#64 ∨ name = 0#64 then Q (0#64, ()) m
    else ∃ (upEnv : BitVec 64) (Ru : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ Ru) m ∧
      if upEnv ≠ 0#64 then Q (0#64, ()) m
      else ∃ (es cap : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1) m ∧
        if cap = 0#64 ∨ es = 0#64 then Q (0#64, ()) m
        else ∃ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (qnm : LkName)
          (Rs : Mem 64 → Prop),
          (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
          slots.length = cap.toNat ∧ (lkEnvSlots es slots ⋆ Rs) m ∧
          UpNameAt m name qnm ∧ LkEnvSlotsMeta m slots kns ∧
          match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
              (qnm.hash &&& (cap - 1#64)) cap.toNat with
          | some j => Q ((slots[j]!).state, ()) m
          | none => Q (0#64, ()) m

theorem lkEnvFindEntryStateSpec_mono : ScSpecMono lkEnvFindEntryStateSpec := by
  rintro ⟨pool, env, name, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkEnvFindEntryStateSpec] at h ⊢
  by_cases h0 : env = 0#64 ∨ name = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, Ru, hmu, hbr⟩; refine ⟨up, Ru, hmu, ?_⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢; rcases hbr with ⟨es, cap, R1, hm1, hbr2⟩
  refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64; · rw [ite_eq_left hce] at hbr2 ⊢; exact hi _ _ hbr2
  rw [ite_eq_right hce] at hbr2 ⊢
  rcases hbr2 with ⟨slots, kns, qnm, Rs, hp, hlt, hl, hms, hq, hm, hr⟩
  refine ⟨slots, kns, qnm, Rs, hp, hlt, hl, hms, hq, hm, ?_⟩
  cases hpr : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
      cap.toNat <;> rw [hpr] at hr <;> exact hi _ _ hr

theorem lk_env_find_entry_state_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec) (hEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkEnvFindEntryStateSpec xs m Q X →
      Func.wp Γ lk_env_find_entry_state.body xs m Q X := by
  dsimp [lk_env_find_entry_state]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_find_entry_state_body; dsimp only [lkEnvFindEntryStateSpec] at h
  by_cases h0 : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      sym => fsteps
  rw [ite_eq_right h0] at h; have ⟨he0, hn0⟩ := not_or.mp h0
  rcases h with ⟨up, Ru, hmu, hbr⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr; sym => fsteps
  rw [ite_eq_right hup] at hbr; have hup0 : up = 0#64 := Classical.not_not.mp hup; subst hup0
  rcases hbr with ⟨es, cap, R1, hm1, hbr2⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left hce] at hbr2
    rcases hce with rfl | rfl
    · sym => fsteps
    · by_cases hc : cap = 0#64; · subst hc; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hce] at hbr2; have ⟨hcap0, hes0⟩ := not_or.mp hce
  rcases hbr2 with ⟨slots, kns, qnm, Rs, hpow, hclt, hslen, hms, hQnm, hMeta, hRes⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
    refine lkNameHashSpec_of_upName hQnm ?_
    let mask := cap - 1#64; let h0 := qnm.hash
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
          lkEnvFindSlot slots kns h0 qnm mask s.1 (cap.toNat - s.2.toNat) =
            lkEnvFindSlot slots kns h0 qnm mask (h0 &&& mask) cap.toNat)
        (fun _ => Eq m) emp
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          exact hL (h0 &&& mask, 0#64) m
            ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle, hpr⟩ hm1' ih => ?_
      rw [sep_emp] at hm1'; subst hm1'; dsimp only [Blocks.get] at hilt hsle hpr ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 := bv64_mul32_eq_sc idx (by omega)
        have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
        have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
            (lkEnvSlots es (slots.take idx.toNat) ⋆
             lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (slots.drop (idx.toNat + 1)) ⋆ Rs)) m := by
          rw [hm32]; rw [hsp] at hms; framecalc using hms
        unfold LkEnvSlot.atPtr at hmSlot
        rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
        rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
        generalize hcurEq : (slots[idx.toNat]'(by omega)) = curS at hmSlot hpr
        by_cases hst0 : (curS.state &&& 3#64) = 0#64
        · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes; clear ih
          sym => fsteps
        rw [ite_eq_right hst0] at hpr
        by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
        · rcases hst1 with ⟨hs1eq, hheq⟩
          obtain ⟨knm, hknSome, _, hKnAt⟩ := hMeta idx.toNat (by omega) (hcurEq.symm ▸ hs1eq)
          rw [hcurEq] at hKnAt
          by_cases hptrEq : curS.name = name
          · have hnmEq : knm = qnm := upNameAt_det (hptrEq ▸ hKnAt) hQnm
            subst hnmEq; rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
            simp only [List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
              Option.getD_some, hcurEq] at hRes
            clear ih; sym => fsteps
          · sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
              refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
              by_cases hnmEq : knm = qnm
              · subst hnmEq; simp only [↓reduceIte]
                rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                simp only [List.getElem!_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                  Option.getD_some, hcurEq] at hRes
                clear ih; sym => fsteps
              · rw [ite_eq_right hnmEq]
                have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                    kns idx.toNat = some qnm) := by
                  rintro ⟨_, _, hs⟩; rw [hknSome] at hs; exact hnmEq (Option.some.inj hs)
                rw [ite_eq_right hneS] at hpr
                have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
                  (by dsimp only; rw [hs1]; omega)
                  ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                   by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                clear ih; sym => fsteps
        · have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
              kns idx.toNat = some qnm) := fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
          rw [ite_eq_right hneS] at hpr
          have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
            (by dsimp only; rw [hs1]; omega)
            ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
             by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
          clear ih
          by_cases hs1eq : (curS.state &&& 3#64) = 1#64
          · have hhn : curS.hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩; sym => fsteps
          · sym => fsteps
      · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        have hz : cap.toNat - step.toNat = 0 := by omega
        rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
        rw [← hpr] at hRes; dsimp only at hRes; clear ih; sym => fsteps

@[expose] def lkEnvIsEntryCleanSpec : Spec [i64, i64, i64] [i32] :=
  fun (pool, env, name, ()) m Q _ =>
    scCps lkEnvCleanValidSpec (env, ()) (fun (cv, ()) m1 =>
      if cv = 0#32 then Q (0#32, ()) m1
      else scCps lkEnvFindEntryStateSpec (pool, env, name, ()) (fun (st, ()) m2 =>
        Q (if (st &&& 0x0000000100000000#64) ≠ 0#64 then 1#32 else 0#32, ()) m2) m1) m

theorem lkEnvIsEntryCleanSpec_mono : ScSpecMono lkEnvIsEntryCleanSpec := by
  rintro ⟨pool, env, name, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine scCps_mono lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hcv : cv = 0#32; · rw [ite_eq_left hcv] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hcv] at h1 ⊢
  exact scCps_mono lkEnvFindEntryStateSpec_mono h1 fun _ _ h2 => hi _ _ h2

theorem lk_env_is_entry_clean_wp (Γ : Env)
    (hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec)
    (hFs : Γ.Has "lk_env_find_entry_state" lkEnvFindEntryStateSpec) :
    ∀ xs m Q X, lkEnvIsEntryCleanSpec xs m Q X → Func.wp Γ lk_env_is_entry_clean.body xs m Q X := by
  dsimp [lk_env_is_entry_clean]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_is_entry_clean_body; dsimp only [lkEnvIsEntryCleanSpec] at h
  refine sc_wp_call_m hCv lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hcv : cv = 0#32; · rw [ite_eq_left hcv] at h1; subst hcv; sym => fsteps
  rw [ite_eq_right hcv] at h1; sym => fsteps; ftactic =>
    refine sc_wp_call_m hFs lkEnvFindEntryStateSpec_mono h1 fun ⟨st, ⟨⟩⟩ m2 h2 => ?_
    dsimp only at h2 ⊢
    by_cases hcl : (st &&& 0x0000000100000000#64) ≠ 0#64
    · rw [ite_eq_left hcl] at h2; sym => fsteps
    · rw [ite_eq_right hcl] at h2
      have hcl0 : (st &&& 0x0000000100000000#64) = 0#64 := Classical.not_not.mp hcl; sym => fsteps

@[expose] def lkEnvFindCleanCinfoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, name, ()) m Q _ =>
    scCps lkEnvCleanValidSpec (env, ()) (fun (cv, ()) m1 =>
      if cv = 0#32 ∨ name = 0#64 then Q (0#64, ()) m1
      else ∃ (es cap : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1) m1 ∧
        if cap = 0#64 ∨ es = 0#64 then Q (0#64, ()) m1
        else ∃ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (qnm : LkName)
          (Rs : Mem 64 → Prop),
          (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
          slots.length = cap.toNat ∧ (lkEnvSlots es slots ⋆ Rs) m1 ∧
          UpNameAt m1 name qnm ∧ LkEnvSlotsMeta m1 slots kns ∧
          match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
              (qnm.hash &&& (cap - 1#64)) cap.toNat with
          | some j =>
            Q (if ((slots[j]!).state &&& 0x0000000100000000#64) ≠ 0#64 then (slots[j]!).cinfo
               else 0#64, ()) m1
          | none => Q (0#64, ()) m1) m

theorem lkEnvFindCleanCinfoSpec_mono : ScSpecMono lkEnvFindCleanCinfoSpec := by
  rintro ⟨pool, env, name, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine scCps_mono lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : cv = 0#32 ∨ name = 0#64; · rw [ite_eq_left h0] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right h0] at h1 ⊢; rcases h1 with ⟨es, cap, R1, hm1, hbr⟩
  refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64; · rw [ite_eq_left hce] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hce] at hbr ⊢
  rcases hbr with ⟨slots, kns, qnm, Rs, hp, hlt, hl, hms, hq, hm, hr⟩
  refine ⟨slots, kns, qnm, Rs, hp, hlt, hl, hms, hq, hm, ?_⟩
  cases hpr : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
      cap.toNat <;> rw [hpr] at hr <;> exact hi _ _ hr

theorem lk_env_find_clean_cinfo_wp (Γ : Env)
    (hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec) (hEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkEnvFindCleanCinfoSpec xs m Q X →
      Func.wp Γ lk_env_find_clean_cinfo.body xs m Q X := by
  dsimp [lk_env_find_clean_cinfo]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_find_clean_cinfo_body; dsimp only [lkEnvFindCleanCinfoSpec] at h
  refine sc_wp_call_m hCv lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : cv = 0#32 ∨ name = 0#64
  · rw [ite_eq_left h0] at h1
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hc : cv = 0#32; · subst hc; sym => fsteps
      sym => fsteps
  rw [ite_eq_right h0] at h1; have ⟨hcv0, hn0⟩ := not_or.mp h0
  rcases h1 with ⟨es, cap, R1, hm1, hbr2⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left hce] at hbr2
    rcases hce with rfl | rfl
    · sym => fsteps
    · by_cases hc : cap = 0#64; · subst hc; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hce] at hbr2; have ⟨hcap0, hes0⟩ := not_or.mp hce
  rcases hbr2 with ⟨slots, kns, qnm, Rs, hpow, hclt, hslen, hms, hQnm, hMeta, hRes⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
    refine lkNameHashSpec_of_upName hQnm ?_
    let mask := cap - 1#64; let h0 := qnm.hash
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
          lkEnvFindSlot slots kns h0 qnm mask s.1 (cap.toNat - s.2.toNat) =
            lkEnvFindSlot slots kns h0 qnm mask (h0 &&& mask) cap.toNat)
        (fun _ => Eq m1) emp
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          exact hL (h0 &&& mask, 0#64) m1
            ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m2 ⟨hilt, hsle, hpr⟩ hm2 ih => ?_
      rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get] at hilt hsle hpr ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 := bv64_mul32_eq_sc idx (by omega)
        have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
        have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
            (lkEnvSlots es (slots.take idx.toNat) ⋆
             lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (slots.drop (idx.toNat + 1)) ⋆ Rs)) m1 := by
          rw [hm32]; rw [hsp] at hms; framecalc using hms
        unfold LkEnvSlot.atPtr at hmSlot
        rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
        rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
        generalize hcurEq : (slots[idx.toNat]'(by omega)) = curS at hmSlot hpr
        by_cases hst0 : (curS.state &&& 3#64) = 0#64
        · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes; clear ih
          sym => fsteps
        rw [ite_eq_right hst0] at hpr
        by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
        · rcases hst1 with ⟨hs1eq, hheq⟩
          obtain ⟨knm, hknSome, _, hKnAt⟩ := hMeta idx.toNat (by omega) (hcurEq.symm ▸ hs1eq)
          rw [hcurEq] at hKnAt
          by_cases hptrEq : curS.name = name
          · have hnmEq : knm = qnm := upNameAt_det (hptrEq ▸ hKnAt) hQnm
            subst hnmEq; rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
            simp only [List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
              Option.getD_some, hcurEq] at hRes
            clear ih
            by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
            · rw [ite_eq_left hcl] at hRes; sym => fsteps
            · rw [ite_eq_right hcl] at hRes
              have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 := Classical.not_not.mp hcl
              sym => fsteps
          · sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
              refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
              by_cases hnmEq : knm = qnm
              · subst hnmEq; simp only [↓reduceIte]
                rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                simp only [List.getElem!_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                  Option.getD_some, hcurEq] at hRes
                clear ih
                by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
                · rw [ite_eq_left hcl] at hRes; sym => fsteps
                · rw [ite_eq_right hcl] at hRes
                  have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 :=
                    Classical.not_not.mp hcl
                  sym => fsteps
              · rw [ite_eq_right hnmEq]
                have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                    kns idx.toNat = some qnm) := by
                  rintro ⟨_, _, hs⟩; rw [hknSome] at hs; exact hnmEq (Option.some.inj hs)
                rw [ite_eq_right hneS] at hpr
                have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m1
                  (by dsimp only; rw [hs1]; omega)
                  ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                   by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                clear ih; sym => fsteps
        · have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
              kns idx.toNat = some qnm) := fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
          rw [ite_eq_right hneS] at hpr
          have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m1
            (by dsimp only; rw [hs1]; omega)
            ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
             by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
          clear ih
          by_cases hs1eq : (curS.state &&& 3#64) = 1#64
          · have hhn : curS.hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩; sym => fsteps
          · sym => fsteps
      · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        have hz : cap.toNat - step.toNat = 0 := by omega
        rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
        rw [← hpr] at hRes; dsimp only at hRes; clear ih; sym => fsteps

@[expose] def lkEnvSetEntryCleanSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, env, name, ()) m Q _ =>
    scCps lkEnvCleanValidSpec (env, ()) (fun (cv, ()) m1 =>
      if cv = 0#32 ∨ name = 0#64 then Q (0#32, ()) m1
      else ∃ (es cap : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1) m1 ∧
        if cap = 0#64 ∨ es = 0#64 then Q (0#32, ()) m1
        else ∃ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (qnm : LkName)
          (Rs : Mem 64 → Prop),
          (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
          slots.length = cap.toNat ∧ (lkEnvSlots es slots ⋆ Rs) m1 ∧
          UpNameAt m1 name qnm ∧ LkEnvSlotsMeta m1 slots kns ∧
          match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
              (qnm.hash &&& (cap - 1#64)) cap.toNat with
          | some j =>
            let s := slots[j]!
            let slots' := slots.set j { s with state := s.state ||| 0x0000000100000000#64 }
            ∀ m2, (lkEnvSlots es slots' ⋆ Rs) m2 → Q (1#32, ()) m2
          | none => Q (0#32, ()) m1) m

theorem lkEnvSetEntryCleanSpec_mono : ScSpecMono lkEnvSetEntryCleanSpec := by
  rintro ⟨pool, env, name, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine scCps_mono lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : cv = 0#32 ∨ name = 0#64; · rw [ite_eq_left h0] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right h0] at h1 ⊢; rcases h1 with ⟨es, cap, R1, hm1, hbr⟩
  refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64; · rw [ite_eq_left hce] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hce] at hbr ⊢
  rcases hbr with ⟨slots, kns, qnm, Rs, hp, hlt, hl, hms, hq, hm, hr⟩
  refine ⟨slots, kns, qnm, Rs, hp, hlt, hl, hms, hq, hm, ?_⟩
  cases hpr : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
      cap.toNat with
  | none => rw [hpr] at hr; exact hi _ _ hr
  | some j => rw [hpr] at hr; exact fun m2 hm2 => hi _ _ (hr m2 hm2)

theorem lk_env_set_entry_clean_wp (Γ : Env)
    (hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec) (hEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkEnvSetEntryCleanSpec xs m Q X →
      Func.wp Γ lk_env_set_entry_clean.body xs m Q X := by
  dsimp [lk_env_set_entry_clean]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_set_entry_clean_body; dsimp only [lkEnvSetEntryCleanSpec] at h
  refine sc_wp_call_m hCv lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : cv = 0#32 ∨ name = 0#64
  · rw [ite_eq_left h0] at h1
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hc : cv = 0#32; · subst hc; sym => fsteps
      sym => fsteps
  rw [ite_eq_right h0] at h1; have ⟨hcv0, hn0⟩ := not_or.mp h0
  rcases h1 with ⟨es, cap, R1, hm1, hbr2⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left hce] at hbr2
    rcases hce with rfl | rfl
    · sym => fsteps
    · by_cases hc : cap = 0#64; · subst hc; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hce] at hbr2; have ⟨hcap0, hes0⟩ := not_or.mp hce
  rcases hbr2 with ⟨slots, kns, qnm, Rs, hpow, hclt, hslen, hms, hQnm, hMeta, hRes⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
    refine lkNameHashSpec_of_upName hQnm ?_
    let mask := cap - 1#64; let h0 := qnm.hash
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
          lkEnvFindSlot slots kns h0 qnm mask s.1 (cap.toNat - s.2.toNat) =
            lkEnvFindSlot slots kns h0 qnm mask (h0 &&& mask) cap.toNat)
        (fun _ => Eq m1) emp
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          exact hL (h0 &&& mask, 0#64) m1
            ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m2 ⟨hilt, hsle, hpr⟩ hm2 ih => ?_
      rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get] at hilt hsle hpr ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 := bv64_mul32_eq_sc idx (by omega)
        have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
        have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
            (lkEnvSlots es (slots.take idx.toNat) ⋆
             lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (slots.drop (idx.toNat + 1)) ⋆ Rs)) m1 := by
          rw [hm32]; rw [hsp] at hms; framecalc using hms
        unfold LkEnvSlot.atPtr at hmSlot
        rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
        rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
        generalize hcurEq : (slots[idx.toNat]'(by omega)) = curS at hmSlot hpr
        by_cases hst0 : (curS.state &&& 3#64) = 0#64
        · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes; clear ih
          sym => fsteps
        rw [ite_eq_right hst0] at hpr
        by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
        · rcases hst1 with ⟨hs1eq, hheq⟩
          obtain ⟨knm, hknSome, _, hKnAt⟩ := hMeta idx.toNat (by omega) (hcurEq.symm ▸ hs1eq)
          rw [hcurEq] at hKnAt
          by_cases hptrEq : curS.name = name
          · have hnmEq : knm = qnm := upNameAt_det (hptrEq ▸ hKnAt) hQnm
            subst hnmEq; rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
            simp only [List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
              Option.getD_some, hcurEq] at hRes
            clear ih; sym => fsteps; ftactic =>
              rename_i mW hmW
              rw [lkEnvSlots_set es slots idx.toNat (by omega)]
              unfold LkEnvSlot.atPtr; rw [← hm32]; framecalc using hmW
          · sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
              refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
              by_cases hnmEq : knm = qnm
              · subst hnmEq; simp only [↓reduceIte]
                rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                simp only [List.getElem!_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                  Option.getD_some, hcurEq] at hRes
                clear ih; sym => fsteps; ftactic =>
                  rename_i mW hmW
                  rw [lkEnvSlots_set es slots idx.toNat (by omega)]
                  unfold LkEnvSlot.atPtr; rw [← hm32]; framecalc using hmW
              · rw [ite_eq_right hnmEq]
                have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                    kns idx.toNat = some qnm) := by
                  rintro ⟨_, _, hs⟩; rw [hknSome] at hs; exact hnmEq (Option.some.inj hs)
                rw [ite_eq_right hneS] at hpr
                have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m1
                  (by dsimp only; rw [hs1]; omega)
                  ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                   by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                clear ih; sym => fsteps
        · have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
              kns idx.toNat = some qnm) := fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
          rw [ite_eq_right hneS] at hpr
          have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m1
            (by dsimp only; rw [hs1]; omega)
            ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
             by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
          clear ih
          by_cases hs1eq : (curS.state &&& 3#64) = 1#64
          · have hhn : curS.hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩; sym => fsteps
          · sym => fsteps
      · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        have hz : cap.toNat - step.toNat = 0 := by omega
        rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
        rw [← hpr] at hRes; dsimp only at hRes; clear ih; sym => fsteps

@[expose] def lkEnvMarkQuotClean4Spec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (pool, env, nmQ, nmMk, nmL, nmI, ()) m Q _ =>
    scCps lkEnvSetEntryCleanSpec (pool, env, nmQ, ()) (fun _ =>
    scCps lkEnvSetEntryCleanSpec (pool, env, nmMk, ()) (fun _ =>
    scCps lkEnvSetEntryCleanSpec (pool, env, nmL, ()) (fun _ =>
    scCps lkEnvSetEntryCleanSpec (pool, env, nmI, ()) (fun _ => Q ())))) m

theorem lkEnvMarkQuotClean4Spec_mono : ScSpecMono lkEnvMarkQuotClean4Spec :=
  fun _ _ _ _ _ _ h hi =>
    scCps_mono lkEnvSetEntryCleanSpec_mono h fun _ _ h1 =>
    scCps_mono lkEnvSetEntryCleanSpec_mono h1 fun _ _ h2 =>
    scCps_mono lkEnvSetEntryCleanSpec_mono h2 fun _ _ h3 =>
    scCps_mono lkEnvSetEntryCleanSpec_mono h3 fun _ _ h4 => hi () _ h4

theorem lk_env_mark_quot_clean4_wp (Γ : Env)
    (hSet : Γ.Has "lk_env_set_entry_clean" lkEnvSetEntryCleanSpec) :
    ∀ xs m Q X, lkEnvMarkQuotClean4Spec xs m Q X →
      Func.wp Γ lk_env_mark_quot_clean4.body xs m Q X := by
  dsimp [lk_env_mark_quot_clean4]; rintro ⟨pool, env, nmQ, nmMk, nmL, nmI, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_mark_quot_clean4_body; dsimp only [lkEnvMarkQuotClean4Spec] at h
  refine sc_wp_call_m hSet lkEnvSetEntryCleanSpec_mono h fun _ _ h1 => ?_
  refine sc_wp_call_m hSet lkEnvSetEntryCleanSpec_mono h1 fun _ _ h2 => ?_
  refine sc_wp_call_m hSet lkEnvSetEntryCleanSpec_mono h2 fun _ _ h3 => ?_
  exact sc_wp_call_m hSet lkEnvSetEntryCleanSpec_mono h3 fun _ _ h4 => h4

/-! ## 3. Closed `244`-Function `ModuleOk` for `lkStd3CleanFlags_fns` -/

@[expose] def lkStd3CleanFlagsOwnSpecs : List SpecEntry :=
  [ ⟨"lk_env_clean_valid", [i64], [i32], lkEnvCleanValidSpec, false⟩
  , ⟨"lk_env_invalidate_clean", [i64], [], lkEnvInvalidateCleanSpec, false⟩
  , ⟨"lk_env_pins_cache_hit", [i64, i64, i64], [i32], lkEnvPinsCacheHitSpec, false⟩
  , ⟨"lk_env_pins_cache_set", [i64, i64, i64], [], lkEnvPinsCacheSetSpec, false⟩
  , ⟨"lk_env_find_entry_state", [i64, i64, i64], [i64], lkEnvFindEntryStateSpec, false⟩
  , ⟨"lk_env_is_entry_clean", [i64, i64, i64], [i32], lkEnvIsEntryCleanSpec, false⟩
  , ⟨"lk_env_find_clean_cinfo", [i64, i64, i64], [i64], lkEnvFindCleanCinfoSpec, false⟩
  , ⟨"lk_env_set_entry_clean", [i64, i64, i64], [i32], lkEnvSetEntryCleanSpec, false⟩
  , ⟨"lk_env_mark_quot_clean4", [i64, i64, i64, i64, i64, i64], [],
      lkEnvMarkQuotClean4Spec, false⟩ ]

@[expose] def lkStd3CleanFlagsCertMod : LeanQbe.T.Module :=
  { fns := lkEnvCertMod.fns ++ lkStd3CleanFlags_fns
    externs := []
    exits := [] }

@[expose] def lkStd3CleanFlagsCertSpecs : List SpecEntry :=
  lkEnvCertSpecs ++ lkStd3CleanFlagsOwnSpecs

@[expose] def lkStd3CleanFlagsCertEnv : Env :=
  Env.ofTable lkStd3CleanFlagsCertSpecs

theorem lkStd3CleanFlagsCertMod_checkAcyclicTrie :
    lkStd3CleanFlagsCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkStd3CleanFlagsCertSpecs_sigs :
    lkStd3CleanFlagsCertSpecs.map SpecEntry.sig = lkStd3CleanFlagsCertMod.fns.map Fn.sig := by
  simp only [lkStd3CleanFlagsCertSpecs, lkStd3CleanFlagsCertMod, List.map_append,
    lkEnvCertSpecs_sigs]
  rfl

private theorem allFns_wf_of_forall {fs : List Fn} (h : ∀ f ∈ fs, f.Wf) : AllFns Fn.Wf fs := by
  induction fs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)⟩

private theorem allFns_append_sc {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem lkStd3CleanFlagsOwnSegCert :
    SegCert lkEnvCertSpecs lkStd3CleanFlags_fns lkStd3CleanFlagsOwnSpecs := by
  intro Γ hEnv hOwn
  have hHash : Γ.Has "lk_name_hash" lkNameHashSpec :=
    Env.Sat.has_of_noExit_false
      (e := ⟨"lk_name_hash", [i64], [i64], lkNameHashSpec, false⟩) hEnv (by
      dsimp only [lkEnvCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (by
          dsimp only [lkEnvRuntimeSpecs]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))))))) rfl
  have hEq : Γ.Has "lk_name_eq" lkNameEqSpec :=
    Env.Sat.has_of_noExit_false
      (e := ⟨"lk_name_eq", [i64, i64, i64], [i32], lkNameEqSpec, false⟩) hEnv (by
      dsimp only [lkEnvCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (by
          dsimp only [lkEnvRuntimeSpecs]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))))))) rfl
  have hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec :=
    Env.Sat.has_of_noExit_false
      (e := ⟨"lk_env_clean_valid", [i64], [i32], lkEnvCleanValidSpec, false⟩) hOwn (by
      dsimp only [lkStd3CleanFlagsOwnSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) rfl
  have hFs : Γ.Has "lk_env_find_entry_state" lkEnvFindEntryStateSpec :=
    Env.Sat.has_of_noExit_false
      (e := ⟨"lk_env_find_entry_state", [i64, i64, i64], [i64], lkEnvFindEntryStateSpec, false⟩)
      hOwn (by
      dsimp only [lkStd3CleanFlagsOwnSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) rfl
  have hSet : Γ.Has "lk_env_set_entry_clean" lkEnvSetEntryCleanSpec :=
    Env.Sat.has_of_noExit_false
      (e := ⟨"lk_env_set_entry_clean", [i64, i64, i64], [i32], lkEnvSetEntryCleanSpec, false⟩)
      hOwn (by
      dsimp only [lkStd3CleanFlagsOwnSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) rfl
  simp only [TableImpl, lkStd3CleanFlags_fns, lkStd3CleanFlagsOwnSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_env_clean_valid_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_invalidate_clean_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_pins_cache_hit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_pins_cache_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_entry_state_wp Γ hHash hEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_is_entry_clean_wp Γ hCv hFs⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_clean_cinfo_wp Γ hCv hHash hEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_set_entry_clean_wp Γ hCv hHash hEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_mark_quot_clean4_wp Γ hSet⟩, trivial⟩

theorem lkStd3CleanFlagsCertMod_moduleOk :
    ModuleOk lkStd3CleanFlagsCertEnv lkStd3CleanFlagsCertMod :=
  ModuleOk.ofCanonicalTrie lkStd3CleanFlagsCertMod_checkAcyclicTrie
    (allFns_append_sc lkEnvCertMod_allFns_wf (allFns_wf_of_forall lkStd3CleanFlags_fns_wf))
    (by have h := congrArg (List.map Prod.fst) lkStd3CleanFlagsCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => by
      have hEnv : Γ.Sat lkEnvCertSpecs := fun e he => hOwn e (List.mem_append_left _ he)
      have hFlags : Γ.Sat lkStd3CleanFlagsOwnSpecs :=
        fun e he => hOwn e (List.mem_append_right _ he)
      have hLen : lkEnvCertMod.fns.length = lkEnvCertSpecs.length := by
        have h := congrArg List.length lkEnvCertSpecs_sigs
        simpa only [List.length_map] using h.symm
      exact TableImpl.append (lkEnvCert Γ (Env.Sat.nil Γ) hEnv) hLen
        (lkStd3CleanFlagsOwnSegCert Γ hEnv hFlags))

/-! ## 4. `~200 ns` Top-Level `const`-Proof Fast-Path WP (`lk_env_const_proof_fastpath_wp`) -/

@[expose] def lkEnvConstProofFastpathSpec
    (S_tag : Spec [i64] [i32]) (S_cget : Spec [i64, i32] [i64])
    (S_lps : Spec [i64] [i64]) (S_ty : Spec [i64] [i64])
    (S_fastEq : Spec [i64, i64, i64] [i32]) (S_eq : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, proofO, expTy, ()) m Q _ =>
    scCps lkEnvCleanValidSpec (env, ()) (fun (cv, ()) m1 =>
      if cv = 0#32 ∨ proofO = 0#64 ∨ (proofO &&& 1#64) ≠ 0#64 ∨ expTy = 0#64 ∨
          (expTy &&& 1#64) ≠ 0#64 then Q (0#32, ()) m1
      else scCps S_tag (proofO, ()) (fun (tg, ()) m2 =>
        if tg ≠ 4#32 then Q (0#32, ()) m2
        else scCps S_cget (proofO, 1#32, ()) (fun (us, ()) m3 =>
          if us ≠ 1#64 then Q (0#32, ()) m3
          else scCps S_cget (proofO, 0#32, ()) (fun (c, ()) m4 =>
            scCps lkEnvFindCleanCinfoSpec (pool, env, c, ()) (fun (ci, ()) m5 =>
              if ci = 0#64 then Q (0#32, ()) m5
              else scCps S_lps (ci, ()) (fun (lps, ()) m6 =>
                if lps ≠ 1#64 then Q (0#32, ()) m6
                else scCps S_ty (ci, ()) (fun (cty, ()) m7 =>
                  scCps S_fastEq (pool, cty, expTy, ()) (fun (feq, ()) m8 =>
                    if feq ≠ 0#32 then Q (1#32, ()) m8
                    else if rt = 0#64 then Q (0#32, ()) m8
                    else scCps S_eq (rt, pool, cty, expTy, ()) (fun (eq, ()) m9 =>
                      Q (if eq = 1#32 then 1#32 else 0#32, ()) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lk_env_const_proof_fastpath_wp (Γ : Env)
    {S_tag : Spec [i64] [i32]} {S_cget : Spec [i64, i32] [i64]}
    {S_lps : Spec [i64] [i64]} {S_ty : Spec [i64] [i64]}
    {S_fastEq : Spec [i64, i64, i64] [i32]} {S_eq : Spec [i64, i64, i64, i64] [i32]}
    (hTgM : ScSpecMono S_tag) (hCgM : ScSpecMono S_cget) (hLpM : ScSpecMono S_lps)
    (hTyM : ScSpecMono S_ty) (hFeM : ScSpecMono S_fastEq) (hEqM : ScSpecMono S_eq)
    (hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec)
    (hFind : Γ.Has "lk_env_find_clean_cinfo" lkEnvFindCleanCinfoSpec)
    (hTag : Γ.Has "lk_obj_tag" S_tag) (hCget : Γ.Has "lk_ctor_get" S_cget)
    (hLps : Γ.Has "lk_cinfo_lparams" S_lps) (hTy : Γ.Has "lk_cinfo_type" S_ty)
    (hFastEq : Γ.Has "lk_sc_fast_app_lit_eq" S_fastEq) (hEq : Γ.Has "lk_expr_equal" S_eq) :
    ∀ xs m Q X, lkEnvConstProofFastpathSpec S_tag S_cget S_lps S_ty S_fastEq S_eq xs m Q X →
      Func.wp Γ lk_env_const_proof_fastpath.body xs m Q X := by
  dsimp [lk_env_const_proof_fastpath]; rintro ⟨rt, pool, env, proofO, expTy, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_const_proof_fastpath_body; dsimp only [lkEnvConstProofFastpathSpec] at h
  refine sc_wp_call_m hCv lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hbad : cv = 0#32 ∨ proofO = 0#64 ∨ (proofO &&& 1#64) ≠ 0#64 ∨
      expTy = 0#64 ∨ (expTy &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hbad] at h1
    by_cases h1c : cv = 0#32; · subst h1c; sym => fsteps
    by_cases h2c : proofO = 0#64; · subst h2c; sym => fsteps
    by_cases h3c : (proofO &&& 1#64) ≠ 0#64; · sym => fsteps
    by_cases h4c : expTy = 0#64; · subst h4c; sym => fsteps
    have h5c := (((hbad.resolve_left h1c).resolve_left h2c).resolve_left h3c).resolve_left h4c
    sym => fsteps
  rw [ite_eq_right hbad] at h1
  have ⟨hcv, hb1⟩ := not_or.mp hbad; have ⟨hpo, hb2⟩ := not_or.mp hb1
  have ⟨hnsN, hb3⟩ := not_or.mp hb2; have ⟨hex, hexnsN⟩ := not_or.mp hb3
  have hns : (proofO &&& 1#64) = 0#64 := Classical.not_not.mp hnsN
  have hexns : (expTy &&& 1#64) = 0#64 := Classical.not_not.mp hexnsN
  clear hbad hb1 hb2 hb3 hnsN hexnsN
  sym => fsteps; ftactic =>
    refine sc_wp_call_m hTag hTgM h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_
    dsimp only at h2 ⊢
    by_cases htg : tg ≠ 4#32; · rw [ite_eq_left htg] at h2; sym => fsteps
    rw [ite_eq_right htg] at h2; have ht4 : tg = 4#32 := Classical.not_not.mp htg; subst ht4
    sym => fsteps; ftactic =>
      refine sc_wp_call_m hCget hCgM h2 fun ⟨us, ⟨⟩⟩ m3 h3 => ?_
      dsimp only at h3 ⊢
      by_cases hus : us ≠ 1#64; · rw [ite_eq_left hus] at h3; sym => fsteps
      rw [ite_eq_right hus] at h3; have hu1 : us = 1#64 := Classical.not_not.mp hus; subst hu1
      sym => fsteps; ftactic =>
        refine sc_wp_call_m hCget hCgM h3 fun ⟨c, ⟨⟩⟩ m4 h4 => ?_
        sym => fsteps; ftactic =>
          refine sc_wp_call_m hFind lkEnvFindCleanCinfoSpec_mono h4 fun ⟨ci, ⟨⟩⟩ m5 h5 => ?_
          dsimp only at h5 ⊢
          by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at h5; subst hci; sym => fsteps
          rw [ite_eq_right hci] at h5; sym => fsteps; ftactic =>
            refine sc_wp_call_m hLps hLpM h5 fun ⟨lps, ⟨⟩⟩ m6 h6 => ?_
            dsimp only at h6 ⊢
            by_cases hlps : lps ≠ 1#64; · rw [ite_eq_left hlps] at h6; sym => fsteps
            rw [ite_eq_right hlps] at h6; have hl1 : lps = 1#64 := Classical.not_not.mp hlps
            subst hl1; sym => fsteps; ftactic =>
              refine sc_wp_call_m hTy hTyM h6 fun ⟨cty, ⟨⟩⟩ m7 h7 => ?_
              sym => fsteps; ftactic =>
                refine sc_wp_call_m hFastEq hFeM h7 fun ⟨feq, ⟨⟩⟩ m8 h8 => ?_
                dsimp only at h8 ⊢
                by_cases hfe : feq ≠ 0#32; · rw [ite_eq_left hfe] at h8; sym => fsteps
                rw [ite_eq_right hfe] at h8; have hfe0 : feq = 0#32 := Classical.not_not.mp hfe
                subst hfe0
                by_cases hrt : rt = 0#64; · rw [ite_eq_left hrt] at h8; subst hrt; sym => fsteps
                rw [ite_eq_right hrt] at h8; sym => fsteps; ftactic =>
                  refine sc_wp_call_m hEq hEqM h8 fun ⟨eq, ⟨⟩⟩ m9 h9 => ?_
                  dsimp only at h9 ⊢
                  by_cases heq : eq = 1#32
                  · rw [ite_eq_left heq] at h9; subst heq; sym => fsteps
                  · rw [ite_eq_right heq] at h9; sym => fsteps

end

private theorem lkStd3CleanCacheWp_std3_bundle : True := by
  let _ := @lkEnvCleanMap_invalidate_bits
  let _ := @lkEnvCleanMap_attach_upstream
  let _ := @lkStd3CleanFlagsCertMod_checkAcyclicTrie
  let _ := @lkStd3CleanFlagsCertMod_moduleOk
  let _ := @lk_env_const_proof_fastpath_wp
  trivial

#assert_std3 lkStd3CleanCacheWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp

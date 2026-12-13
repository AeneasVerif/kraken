/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntProofs
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Std.BigNum.LeanNat.Spec
public import LeanQbe.T.Std.BigNum.LeanNat.Proofs.ArithProofs
public import LeanQbe.T.Std.BigNum.LeanNat.Proofs.BitwiseShiftProofs
public import LeanQbe.T.Std.BigNum.LeanNat.Proofs.SizedBytesProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_bitwise
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_shl
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_shr
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed `LeanNat` Module Certificate (`Std/BigNum/LeanNat/Proofs/Cert.lean`)

Assembles the closed whole-module soundness certificate for `leanNatMod` (`52` acyclic C0
functions: `13` reused `LcnfC0BigNum` unsigned limb primitives + `16` signed `BigInt` operations +
`23` unsigned `LeanNat` arithmetic, bitwise/shift, `LeanMPZ` limb interop, and `NatBytes`
`SizedBytes` wire-codec operations, `0` externs, `0` exits, `<= std3`):
- `leanNatSegCert : SegCert [] leanNatMod.fns leanNatSpecs`
- `leanNatEnv`, `leanNatEnv_sat`, `leanNatMod_allFns_wf`, `leanNatMod_tableImpl`,
  `leanNatMod_moduleOk`, `leanNatMod_fn_sound`
- Closed `<fn>_sound` theorems for all `23` `ln_*` operations
- Concrete `Mem 64` non-vacuity witness (`nv_leanNat_arith_and_sizedBytes`)
- `#assert_std3` guards on every exported certificate and soundness theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.BigNum.LeanNat.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Std.BigNum.LeanNat
open LeanQbe.T.Std.BigNum.LeanNat.Src
open scoped LeanQbe.T.FC

/-! ## 1. Segment Certificate & Closed `ModuleOk` for `leanNatMod` -/

@[expose] public section

/-- Canonical closed specification environment for `leanNatMod` (`52` rows). -/
abbrev leanNatEnv : Env := Env.ofTable leanNatSpecs

end

private theorem tableImpl_split {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h : TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2)) :
    TableImpl Γ fs1 ss1 ∧ TableImpl Γ fs2 ss2 := by
  induction fs1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact ⟨trivial, h⟩
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons s ss =>
      obtain ⟨h1, h2⟩ := ih (by simpa using hlen) h.2
      exact ⟨⟨h.1, h1⟩, h2⟩

private theorem tableImpl_append {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact h2
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons s ss => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_split {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h : AllFns P (fs1 ++ fs2)) : AllFns P fs1 ∧ AllFns P fs2 := by
  induction fs1 with
  | nil => exact ⟨trivial, h⟩
  | cons _ _ ih =>
    obtain ⟨h1, h2⟩ := ih h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

private theorem allFns_append {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

public section

/-- Canonical segment certificate for `leanNatMod` (`52` functions, `deps = []`). -/
theorem leanNatSegCert : SegCert [] leanNatMod.fns leanNatSpecs := by
  intro Γ hDeps hOwn
  have hBi : Γ.Sat biSpecs := sat_biSpecs_of_leanNatSpecs hOwn
  obtain ⟨hBiLimbs, hBiCore⟩ :=
    tableImpl_split (fs1 := biLimbPrims) (ss1 := limbPrimSpecs) rfl (biSegCert Γ hDeps hBi)
  have hTrim := has_bn_trim_of_bi hBi
  have hCopy := has_bn_copy_of_bi hBi
  have hZero := has_bn_zero_of_bi hBi
  have hDivMod := has_bn_divmod_of_bi hBi
  have hBwPrim := has_bn_bitwise_of_ln hOwn
  have hShlPrim := has_bn_shl_of_ln hOwn
  have hShrPrim := has_bn_shr_of_ln hOwn
  have hLen := has_bi_limb_len hBi
  have hUnpack := has_bi_unpack_mag hBi
  have hMag1 := has_bi_from_mag1 hBi
  have hPack := has_bi_pack_limbs hBi
  have hCmp := has_bi_cmp hBi
  have hAdd := has_bi_add hBi
  have hSub := has_bi_sub hBi
  have hMul := has_bi_mul hBi
  have hBiDiv := has_bi_divmod hBi
  have hGcd := has_bi_gcd hBi
  have hToU64 := has_ln_to_u64_sat hOwn
  have hPowU64 := has_ln_pow_u64 hOwn
  have hLnBw := has_ln_bitwise hOwn
  have hSbLen := has_ln_sized_bytes_len hOwn
  have hExtraLimbs :
      TableImpl Γ [bn_bitwise, bn_shl, bn_shr]
        [ ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseSpec, false⟩
        , ⟨"bn_shl", [i64, i64, i64, i64, i64], [i64], bnShlSpec, false⟩
        , ⟨"bn_shr", [i64, i64, i64, i64, i64], [i64], bnShrSpec, false⟩ ] := by
    dsimp only [TableImpl]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, bn_bitwise_wp Γ hTrim⟩,
      ⟨⟨rfl, rfl, rfl⟩, bn_shl_wp Γ hZero hCopy hTrim⟩,
      ⟨⟨rfl, rfl, rfl⟩, bn_shr_wp Γ hCopy hTrim⟩, trivial⟩
  have hLnLimbs : TableImpl Γ lnLimbPrims lnLimbPrimSpecs :=
    tableImpl_append rfl hBiLimbs hExtraLimbs
  have hLnCore : TableImpl Γ lnCore_fns lnCoreSpecs := by
    dsimp only [TableImpl, lnCore_fns, lnCoreSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, ln_from_u64_wp Γ hMag1⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_to_u64_sat_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_beq_wp Γ hCmp⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_ble_wp Γ hCmp⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_add_wp Γ hAdd⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_sub_wp Γ hCmp hSub⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_mul_wp Γ hMul⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_div_wp Γ hBiDiv⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_mod_wp Γ hMag1 hLen hUnpack hDivMod hPack⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_gcd_wp Γ hGcd⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_pow_u64_wp Γ hMul⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_pow_wp Γ hLen hToU64 hPowU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_bitwise_wp Γ hLen hUnpack hBwPrim hPack⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_land_wp Γ hLnBw⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_lor_wp Γ hLnBw⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_lxor_wp Γ hLnBw⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_shift_left_wp Γ hLen hToU64 hUnpack hShlPrim hPack⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_shift_right_wp Γ hLen hToU64 hUnpack hShrPrim hPack⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_from_le_limbs_wp Γ hPack⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_to_le_limbs_wp Γ hLen hUnpack⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_encode_sized_bytes_wp Γ hPack⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_sized_bytes_len_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, ln_decode_sized_bytes_wp Γ hSbLen⟩,
      trivial⟩
  change TableImpl Γ ((lnLimbPrims ++ biCore_fns) ++ lnCore_fns)
    ((lnLimbPrimSpecs ++ biCoreSpecs) ++ lnCoreSpecs)
  exact tableImpl_append rfl (tableImpl_append rfl hLnLimbs hBiCore) hLnCore

/-- `leanNatEnv` satisfies every row of `leanNatSpecs`. -/
theorem leanNatEnv_sat : leanNatEnv.Sat leanNatSpecs :=
  Env.Sat.ofTable_self leanNatSpecs_nodup

/-- `leanNatEnv` satisfies every row of `biSpecs`. -/
theorem leanNatEnv_sat_bi : leanNatEnv.Sat biSpecs :=
  sat_biSpecs_of_leanNatSpecs leanNatEnv_sat

/-- Every function in `leanNatMod` is structurally well-formed. -/
theorem leanNatMod_allFns_wf : AllFns Fn.Wf leanNatMod.fns := by
  obtain ⟨hBiLimbsWf, hBiCoreWf⟩ :=
    allFns_split (fs1 := biLimbPrims) (fs2 := biCore_fns) biMod_allFns_wf
  have hExtraWf : AllFns Fn.Wf [bn_bitwise, bn_shl, bn_shr] :=
    ⟨bn_bitwise_wf, bn_shl_wf, bn_shr_wf, trivial⟩
  have hLnLimbsWf : AllFns Fn.Wf lnLimbPrims := allFns_append hBiLimbsWf hExtraWf
  have hLnCoreWf : AllFns Fn.Wf lnCore_fns := by
    dsimp only [AllFns, lnCore_fns]
    exact ⟨ln_from_u64_wf, ln_to_u64_sat_wf, ln_beq_wf, ln_ble_wf, ln_add_wf, ln_sub_wf,
      ln_mul_wf, ln_div_wf, ln_mod_wf, ln_gcd_wf, ln_pow_u64_wf, ln_pow_wf, ln_bitwise_wf,
      ln_land_wf, ln_lor_wf, ln_lxor_wf, ln_shift_left_wf, ln_shift_right_wf,
      ln_from_le_limbs_wf, ln_to_le_limbs_wf, ln_encode_sized_bytes_wf, ln_sized_bytes_len_wf,
      ln_decode_sized_bytes_wf, trivial⟩
  exact allFns_append (allFns_append hLnLimbsWf hBiCoreWf) hLnCoreWf

/-- Table implementation witness for `leanNatMod` under canonical `leanNatEnv`. -/
theorem leanNatMod_tableImpl : TableImpl leanNatEnv leanNatMod.fns leanNatSpecs :=
  leanNatSegCert leanNatEnv (Env.Sat.nil leanNatEnv) leanNatEnv_sat

/-- Whole-module soundness proof for `leanNatMod` under canonical `leanNatEnv`. -/
theorem leanNatMod_moduleOk : ModuleOk leanNatEnv leanNatMod :=
  ModuleOk.ofCanonicalSigs leanNatMod_checkAcyclic leanNatMod_allFns_wf leanNatSpecs_sigs
    (fun Γ hOwn => leanNatSegCert Γ (Env.Sat.nil Γ) hOwn)

/-- Per-function soundness lookup for any function in `leanNatMod` under `leanNatEnv`. -/
theorem leanNatMod_fn_sound {fn : Fn} (hfn : fn ∈ leanNatMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : leanNatEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp leanNatEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic leanNatMod_checkAcyclic)
    leanNatMod_tableImpl fn hfn xs m Q X hspec

/-! ## 2. Closed Per-Function Soundness Theorems (`23` `ln_*` Operations) -/

theorem ln_from_u64_sound :
    ∀ xs m Q X, lnFromU64Spec xs m Q X → Func.wp leanNatEnv ln_from_u64.body xs m Q X :=
  ln_from_u64_wp leanNatEnv (has_bi_from_mag1 leanNatEnv_sat_bi)

theorem ln_to_u64_sat_sound :
    ∀ xs m Q X, lnToU64SatSpec xs m Q X → Func.wp leanNatEnv ln_to_u64_sat.body xs m Q X :=
  ln_to_u64_sat_wp leanNatEnv

theorem ln_beq_sound :
    ∀ xs m Q X, lnBeqSpec xs m Q X → Func.wp leanNatEnv ln_beq.body xs m Q X :=
  ln_beq_wp leanNatEnv (has_bi_cmp leanNatEnv_sat_bi)

theorem ln_ble_sound :
    ∀ xs m Q X, lnBleSpec xs m Q X → Func.wp leanNatEnv ln_ble.body xs m Q X :=
  ln_ble_wp leanNatEnv (has_bi_cmp leanNatEnv_sat_bi)

theorem ln_add_sound :
    ∀ xs m Q X, lnAddSpec xs m Q X → Func.wp leanNatEnv ln_add.body xs m Q X :=
  ln_add_wp leanNatEnv (has_bi_add leanNatEnv_sat_bi)

theorem ln_sub_sound :
    ∀ xs m Q X, lnSubSpec xs m Q X → Func.wp leanNatEnv ln_sub.body xs m Q X :=
  ln_sub_wp leanNatEnv (has_bi_cmp leanNatEnv_sat_bi) (has_bi_sub leanNatEnv_sat_bi)

theorem ln_mul_sound :
    ∀ xs m Q X, lnMulSpec xs m Q X → Func.wp leanNatEnv ln_mul.body xs m Q X :=
  ln_mul_wp leanNatEnv (has_bi_mul leanNatEnv_sat_bi)

theorem ln_div_sound :
    ∀ xs m Q X, lnDivSpec xs m Q X → Func.wp leanNatEnv ln_div.body xs m Q X :=
  ln_div_wp leanNatEnv (has_bi_divmod leanNatEnv_sat_bi)

theorem ln_mod_sound :
    ∀ xs m Q X, lnModSpec xs m Q X → Func.wp leanNatEnv ln_mod.body xs m Q X :=
  ln_mod_wp leanNatEnv (has_bi_from_mag1 leanNatEnv_sat_bi) (has_bi_limb_len leanNatEnv_sat_bi)
    (has_bi_unpack_mag leanNatEnv_sat_bi) (has_bn_divmod_of_bi leanNatEnv_sat_bi)
    (has_bi_pack_limbs leanNatEnv_sat_bi)

theorem ln_gcd_sound :
    ∀ xs m Q X, lnGcdSpec xs m Q X → Func.wp leanNatEnv ln_gcd.body xs m Q X :=
  ln_gcd_wp leanNatEnv (has_bi_gcd leanNatEnv_sat_bi)

theorem ln_pow_u64_sound :
    ∀ xs m Q X, lnPowU64Spec xs m Q X → Func.wp leanNatEnv ln_pow_u64.body xs m Q X :=
  ln_pow_u64_wp leanNatEnv (has_bi_mul leanNatEnv_sat_bi)

theorem ln_pow_sound :
    ∀ xs m Q X, lnPowSpec xs m Q X → Func.wp leanNatEnv ln_pow.body xs m Q X :=
  ln_pow_wp leanNatEnv (has_bi_limb_len leanNatEnv_sat_bi)
    (has_ln_to_u64_sat leanNatEnv_sat) (has_ln_pow_u64 leanNatEnv_sat)

theorem ln_bitwise_sound :
    ∀ xs m Q X, lnBitwiseSpec xs m Q X → Func.wp leanNatEnv ln_bitwise.body xs m Q X :=
  ln_bitwise_wp leanNatEnv (has_bi_limb_len leanNatEnv_sat_bi)
    (has_bi_unpack_mag leanNatEnv_sat_bi) (has_bn_bitwise_of_ln leanNatEnv_sat)
    (has_bi_pack_limbs leanNatEnv_sat_bi)

theorem ln_land_sound :
    ∀ xs m Q X, lnLandSpec xs m Q X → Func.wp leanNatEnv ln_land.body xs m Q X :=
  ln_land_wp leanNatEnv (has_ln_bitwise leanNatEnv_sat)

theorem ln_lor_sound :
    ∀ xs m Q X, lnLorSpec xs m Q X → Func.wp leanNatEnv ln_lor.body xs m Q X :=
  ln_lor_wp leanNatEnv (has_ln_bitwise leanNatEnv_sat)

theorem ln_lxor_sound :
    ∀ xs m Q X, lnLxorSpec xs m Q X → Func.wp leanNatEnv ln_lxor.body xs m Q X :=
  ln_lxor_wp leanNatEnv (has_ln_bitwise leanNatEnv_sat)

theorem ln_shift_left_sound :
    ∀ xs m Q X, lnShiftLeftSpec xs m Q X → Func.wp leanNatEnv ln_shift_left.body xs m Q X :=
  ln_shift_left_wp leanNatEnv (has_bi_limb_len leanNatEnv_sat_bi)
    (has_ln_to_u64_sat leanNatEnv_sat) (has_bi_unpack_mag leanNatEnv_sat_bi)
    (has_bn_shl_of_ln leanNatEnv_sat) (has_bi_pack_limbs leanNatEnv_sat_bi)

theorem ln_shift_right_sound :
    ∀ xs m Q X, lnShiftRightSpec xs m Q X → Func.wp leanNatEnv ln_shift_right.body xs m Q X :=
  ln_shift_right_wp leanNatEnv (has_bi_limb_len leanNatEnv_sat_bi)
    (has_ln_to_u64_sat leanNatEnv_sat) (has_bi_unpack_mag leanNatEnv_sat_bi)
    (has_bn_shr_of_ln leanNatEnv_sat) (has_bi_pack_limbs leanNatEnv_sat_bi)

theorem ln_from_le_limbs_sound :
    ∀ xs m Q X, lnFromLeLimbsSpec xs m Q X → Func.wp leanNatEnv ln_from_le_limbs.body xs m Q X :=
  ln_from_le_limbs_wp leanNatEnv (has_bi_pack_limbs leanNatEnv_sat_bi)

theorem ln_to_le_limbs_sound :
    ∀ xs m Q X, lnToLeLimbsSpec xs m Q X → Func.wp leanNatEnv ln_to_le_limbs.body xs m Q X :=
  ln_to_le_limbs_wp leanNatEnv (has_bi_limb_len leanNatEnv_sat_bi)
    (has_bi_unpack_mag leanNatEnv_sat_bi)

theorem ln_encode_sized_bytes_sound :
    ∀ xs m Q X, lnEncodeSizedBytesSpec xs m Q X →
      Func.wp leanNatEnv ln_encode_sized_bytes.body xs m Q X :=
  ln_encode_sized_bytes_wp leanNatEnv (has_bi_pack_limbs leanNatEnv_sat_bi)

theorem ln_sized_bytes_len_sound :
    ∀ xs m Q X, lnSizedBytesLenSpec xs m Q X →
      Func.wp leanNatEnv ln_sized_bytes_len.body xs m Q X :=
  ln_sized_bytes_len_wp leanNatEnv

theorem ln_decode_sized_bytes_sound :
    ∀ xs m Q X, lnDecodeSizedBytesSpec xs m Q X →
      Func.wp leanNatEnv ln_decode_sized_bytes.body xs m Q X :=
  ln_decode_sized_bytes_wp leanNatEnv (has_ln_sized_bytes_len leanNatEnv_sat)

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witness -/

/-- Non-vacuity: constructs a concrete raw `126`-byte `Mem 64` buffer, initializes `BiPool` via
`bi_pool_init`, computes `40 + 2 = 42` via `ln_add_sound`, and round-trips `[0x41, 0x42, 0x43]`
through `ln_encode_sized_bytes_sound` + `ln_decode_sized_bytes_sound`. -/
theorem nv_leanNat_arith_and_sizedBytes :
    let pool : BitVec 64 := 0x1000#64
    let buf : BitVec 64 := pool + 40#64
    let src : BitVec 64 := pool + 120#64
    let dst : BitVec 64 := pool + 123#64
    let payload : List UInt8 := [0x41, 0x42, 0x43]
    let m0 : Mem 64 := (List.replicate 120 (0 : UInt8) ++ payload ++ List.replicate 3 0).At pool
    Func.wp leanNatEnv bi_pool_init.body (pool, buf, 10#64, 4#64, ()) m0
      (fun r0 m1 => r0 = (1#64, ()) ∧
        Func.wp leanNatEnv ln_add.body (pool, 81#64, 5#64, ()) m1
          (fun r1 m2 =>
            (∃ st2, st2.Wf ∧ LeanNat.Denotes st2 r1.1 42 ∧
              Func.wp leanNatEnv ln_encode_sized_bytes.body (pool, src, 3#64, ()) m2
                (fun r2 m3 =>
                  Func.wp leanNatEnv ln_decode_sized_bytes.body (pool, r2.1, dst, 3#64, ()) m3
                    (fun r3 m4 => r3 = (3#64, ()) ∧
                      ∃ st4, st4.Wf ∧
                        (BiPool.At pool st4 ⋆ bytes src payload ⋆ bytes dst payload) m4)
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False)))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pool : BitVec 64 := 0x1000#64
  let buf : BitVec 64 := pool + 40#64
  let src : BitVec 64 := pool + 120#64
  let dst : BitVec 64 := pool + 123#64
  let payload : List UInt8 := [0x41, 0x42, 0x43]
  let m0 : Mem 64 := (List.replicate 120 (0 : UInt8) ++ payload ++ List.replicate 3 0).At pool
  have hm0_sp : (bytes pool (List.replicate 120 0) ⋆
      (bytes src payload ⋆ region dst 3)) m0 := by
    have h1 : Eq ((List.replicate 120 (0 : UInt8) ++ payload ++ List.replicate 3 0).At pool) m0 :=
      rfl
    rw [List.append_assoc,
      eq_append_At pool (List.replicate 120 0) (payload ++ List.replicate 3 0)
        (by simp [payload]),
      List.length_replicate,
      eq_append_At (pool + BitVec.ofNat 64 120) payload (List.replicate 3 0)
        (by simp [payload])] at h1
    have hsrc : pool + BitVec.ofNat 64 120 = src := by decide
    have hdst : src + BitVec.ofNat 64 payload.length = dst := by decide
    rw [hsrc, hdst] at h1
    change (bytes pool (List.replicate 120 0) ⋆
      (bytes src payload ⋆ bytes dst (List.replicate 3 0))) m0 at h1
    have hReg3 : ∀ m', bytes dst (List.replicate 3 0) m' → region dst 3 m' :=
      fun _ hb => by simpa [List.length_replicate] using bytes_to_region hb
    sep_frame h1 using [hReg3]
  have hm0_arr : ∃ (p0 p1 p2 p3 p4 : BitVec 64) (ws : List (BitVec 64)),
      ws.length = 10 ∧
      (cell64 pool p0 ⋆ cell64 (pool + 8#64) p1 ⋆ cell64 (pool + 16#64) p2 ⋆
       cell64 (pool + 24#64) p3 ⋆ cell64 (pool + 32#64) p4 ⋆
       array64 buf ws ⋆ (bytes src payload ⋆ region dst 3)) m0 := by
    have hToReg : ∀ m', bytes pool (List.replicate 120 0) m' → region pool (8 * 15) m' :=
      fun _ h => ⟨List.replicate 120 0, by simp, h.symm⟩
    have hreg : (region pool (8 * 15) ⋆ (bytes src payload ⋆ region dst 3)) m0 := by
      sep_frame hm0_sp using [hToReg]
    let arrPred : Mem 64 → Prop := fun m' => ∃ xs, xs.length = 15 ∧ array64 pool xs m'
    have hToArr : ∀ m', region pool (8 * 15) m' → arrPred m' :=
      fun _ h => region_to_array64 15 (by decide) h
    have hsep : (arrPred ⋆ (bytes src payload ⋆ region dst 3)) m0 := by
      sep_frame hreg using [hToArr]
    dsimp only [arrPred] at hsep
    rw [sep_ex_l] at hsep; obtain ⟨xs, hsep⟩ := hsep
    rw [sep_pure_l] at hsep; obtain ⟨hxsL, harr⟩ := hsep
    have h5 : (xs.take 5).length = 5 := List.length_take_of_le (by omega)
    have h10 : (xs.drop 5).length = 10 := by simp [hxsL]
    rw [← List.take_append_drop 5 xs, array64_append, h5] at harr
    rcases hhdr : xs.take 5 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
      simp [hhdr] at h5
    rw [hhdr] at harr
    dsimp only [array64] at harr; simp only [sep_emp] at harr
    have hbuf : pool + BitVec.ofNat 64 (8 * 5) = buf := by decide
    have ha1 : pool + 8 = pool + 8#64 := rfl
    have ha2 : pool + 8#64 + 8 = pool + 16#64 := by decide
    have ha3 : pool + 16#64 + 8 = pool + 24#64 := by decide
    have ha4 : pool + 24#64 + 8 = pool + 32#64 := by decide
    rw [hbuf, ha1, ha2, ha3, ha4] at harr
    exact ⟨p0, p1, p2, p3, p4, xs.drop 5, h10, by fperm harr⟩
  obtain ⟨p0, p1, p2, p3, p4, ws, hwsL, hm0'⟩ := hm0_arr
  refine bi_pool_init_wp leanNatEnv (pool, buf, 10#64, 4#64, ()) m0 _ _
    ⟨p0, p1, p2, p3, p4, ws, bytes src payload ⋆ region dst 3,
      by rw [hwsL]; rfl, by rw [hwsL]; decide, hm0',
      fun hgt => absurd hgt (by decide), fun _ m1 hwf1 hm1 => ?_⟩
  let st1 : PoolState :=
    PoolState.mk buf 0 (ws.take (10 - 4))
      (buf + BitVec.ofNat 64 (8 * (10 - 4))) (ws.drop (10 - 4))
  have hfree1 : st1.freeLimbs = 6 := by
    dsimp only [st1]; unfold PoolState.freeLimbs; simp [hwsL]
  have hscr1 : st1.scratch.length = 4 := by dsimp only [st1]; simp [hwsL]
  have h40 : LeanNat.Denotes st1 81#64 40 :=
    Or.inl ⟨by unfold isInlineInt; omega, by decide⟩
  have h2 : LeanNat.Denotes st1 5#64 2 :=
    Or.inl ⟨by unfold isInlineInt; omega, by decide⟩
  refine ⟨rfl, ?_⟩
  refine ln_add_sound (pool, 81#64, 5#64, ()) m1 _ _
    ⟨st1, 40, 2, bytes src payload ⋆ region dst 3, hwf1, h40, h2,
      by decide, by decide, by rw [hfree1]; decide, by rw [hscr1]; decide, hm1, ?_⟩
  intro res1 st2 m2 hwf2 hExt12 hlen2 _ hden2 hm2
  have hfree2 : payload.length / 8 + 2 ≤ st2.freeLimbs := by
    have hL := hExt12.2.2.1
    unfold PoolState.freeLimbs at hfree1 ⊢
    have hlim40 : lnLimbs 40 = 1 := by decide
    have hlim2 : lnLimbs 2 = 1 := by decide
    rw [hlim40, hlim2] at hlen2
    have hlen1 : st1.len = 0 := rfl
    have hplen : payload.length = 3 := rfl
    omega
  have hscr2 : payload.length / 8 + 1 ≤ st2.scratch.length := by
    rw [hExt12.2.2.2.1, hscr1]; decide
  refine ⟨st2, hwf2, hden2, ?_⟩
  have hm2' : (BiPool.At pool st2 ⋆ bytes src payload ⋆ region dst 3 ⋆ emp) m2 := by
    rw [← sep_emp (region dst 3)] at hm2; fperm hm2
  refine ln_sized_bytes_roundtrip_wp leanNatEnv
    (has_bi_pack_limbs leanNatEnv_sat_bi) (has_ln_sized_bytes_len leanNatEnv_sat)
    (dstCap := 3#64) (R := emp) hwf2 (by decide) (by decide) hfree2 hscr2 hm2' ?_
  intro st4 m4 hwf4 _ _ hm4
  refine ⟨rfl, st4, hwf4, ?_⟩
  simp only [show (3#64 : BitVec 64).toNat - payload.length = 0 from rfl,
    region_zero, sep_emp] at hm4
  fperm hm4

end

/-! ## 4. `<= std3` Axiom Hygiene Guards -/

#assert_std3 leanNatSegCert
#assert_std3 leanNatMod_moduleOk
#assert_std3 ln_from_u64_sound
#assert_std3 ln_to_u64_sat_sound
#assert_std3 ln_beq_sound
#assert_std3 ln_ble_sound
#assert_std3 ln_add_sound
#assert_std3 ln_sub_sound
#assert_std3 ln_mul_sound
#assert_std3 ln_div_sound
#assert_std3 ln_mod_sound
#assert_std3 ln_gcd_sound
#assert_std3 ln_pow_u64_sound
#assert_std3 ln_pow_sound
#assert_std3 ln_bitwise_sound
#assert_std3 ln_land_sound
#assert_std3 ln_lor_sound
#assert_std3 ln_lxor_sound
#assert_std3 ln_shift_left_sound
#assert_std3 ln_shift_right_sound
#assert_std3 ln_from_le_limbs_sound
#assert_std3 ln_to_le_limbs_sound
#assert_std3 ln_encode_sized_bytes_sound
#assert_std3 ln_sized_bytes_len_sound
#assert_std3 ln_decode_sized_bytes_sound
#assert_std3 nv_leanNat_arith_and_sizedBytes

end LeanQbe.T.Std.BigNum.LeanNat.Proofs

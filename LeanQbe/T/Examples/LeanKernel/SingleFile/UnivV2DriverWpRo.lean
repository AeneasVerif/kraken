/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeTop
public import LeanQbe.T.Rodata
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.StepSimp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Rep.RoBridge
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Single-File Driver — PIC `.rodata`/`.data.rel.ro` Accessor WP & Baked-In `mv_kissat` Decode
(`SingleFile/UnivV2DriverWpRo`)

100% architecture-free (`0` ISA imports, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` open structures):

1. Exact `Func.wpRo` & `Func.wpRoInd` specs for all `4` PIC `.rodata`/`.data.rel.ro` accessors in
   `KernelV2.lean`:
   - `lk_sf_v2_native_bin_table_ptr`
   - `lk_sf_v2_native_bin_table_count`
   - `lk_sf_v2_builtin_mv_ptr`
   - `lk_sf_v2_builtin_mv_len`
2. Exact `.rodata`/`.data.rel.ro` extraction theorems for `mkLkSfV2BuiltinMvRodataDefs`,
   `mkLkSfV2NativeBinRodataDefs`, and
   `lkSfV2FullModWithRodata "lk_sf_native_bin_table" [bvSolveVerifiedBin.toTableEntry trigSym]`.
3. Pure byte-level `univDecodeModeVBlobPure` parity with `decodeLkmvBlob` and exact baked-in
   `mv_kissat` (`2018` B) decode properties (`evalNativeBinRc`, `NativeBinWp`, `12` pins including
   `"ByteArray.mk"`, `SfModeVBlobSafeMeta`).
4. Framed-RO `univDecodeModeVBlobRoSpec` + compiled `lk_sf_decode_mode_v_blob_builtin_mv_ro_wp`
   on baked-in `.rodata` `lk_sf_v2_builtin_mv_bytes` (`rc = 0`, `leaked = 0`, `ModeVBlobDen`,
   `SfModeVRootsIn`, `"ByteArray.mk"` pin handle, and `SfNativeBinRootedCtxInv` over
   `[bvSolveVerifiedBin]`).
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpRo

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.StepSimp
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeTop
open scoped LeanQbe.T.FC

set_option framecalc.check true
set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DriverWpRo leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact `Func.wpRo` & `Func.wpRoInd` Specs for the `4` V2 PIC Accessors -/

/-- Exact `RoState`-parameterized WP spec for `lk_sf_v2_native_bin_table_ptr()`. -/
@[expose] def lkSfV2NativeBinTablePtrRoSpec (ro : RoState) : Spec [] [i64] :=
  fun _ m Q _ => ∃ p : BitVec 64, ro.addr "lk_sf_native_bin_table" = some p ∧ Q (p, ()) m

theorem lkSfV2NativeBinTablePtrRoSpec_mono (ro : RoState) :
    ∀ xs m Q Q' X X', (∀ r m', Q r m' → Q' r m') → (∀ f as vs m', X f as vs m' → X' f as vs m') →
      lkSfV2NativeBinTablePtrRoSpec ro xs m Q X → lkSfV2NativeBinTablePtrRoSpec ro xs m Q' X' := by
  intro xs m Q Q' X X' hQ _ ⟨p, hp, hpost⟩
  exact ⟨p, hp, hQ _ _ hpost⟩

theorem lk_sf_v2_native_bin_table_ptr_wpRo (ro : RoState) (Γ : Env) :
    ∀ xs m Q X, lkSfV2NativeBinTablePtrRoSpec ro xs m Q X →
      Func.wpRo ro Γ lk_sf_v2_native_bin_table_ptr.body xs m Q X := by
  rintro ⟨⟩ m Q X ⟨p, hp, hpost⟩
  unfold lk_sf_v2_native_bin_table_ptr lk_sf_v2_native_bin_table_ptr_body
  simpa [Func.wpRo, wpRo_roAddr, wpRo_ret] using ⟨p, hp, hpost⟩

theorem lk_sf_v2_native_bin_table_ptr_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkSfV2NativeBinTablePtrRoSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_table_ptr.body xs m Q X :=
  fun xs m Q X h => wpRo_to_wpRoInd _ _ (lk_sf_v2_native_bin_table_ptr_wpRo ro Γ xs m Q X h)

/-- Exact `RoState`-parameterized WP spec for `lk_sf_v2_native_bin_table_count()`. -/
@[expose] def lkSfV2NativeBinTableCountRoSpec (ro : RoState) : Spec [] [i64] :=
  fun _ m Q _ =>
    ∃ p n : BitVec 64,
      ro.addr "lk_sf_native_bin_count" = some p ∧
      loadVal (roLoadMem ro.mem m) i64 p = some n ∧
      Q (n, ()) m

theorem lkSfV2NativeBinTableCountRoSpec_mono (ro : RoState) :
    ∀ xs m Q Q' X X', (∀ r m', Q r m' → Q' r m') → (∀ f as vs m', X f as vs m' → X' f as vs m') →
      lkSfV2NativeBinTableCountRoSpec ro xs m Q X →
      lkSfV2NativeBinTableCountRoSpec ro xs m Q' X' := by
  intro xs m Q Q' X X' hQ _ ⟨p, n, hp, hld, hpost⟩
  exact ⟨p, n, hp, hld, hQ _ _ hpost⟩

theorem lk_sf_v2_native_bin_table_count_wpRo (ro : RoState) (Γ : Env) :
    ∀ xs m Q X, lkSfV2NativeBinTableCountRoSpec ro xs m Q X →
      Func.wpRo ro Γ lk_sf_v2_native_bin_table_count.body xs m Q X := by
  rintro ⟨⟩ m Q X ⟨p, n, hp, hld, hpost⟩
  unfold lk_sf_v2_native_bin_table_count lk_sf_v2_native_bin_table_count_body
  simpa [Func.wpRo, wpRo_roAddr, wpRo_load, wpRo_ret] using ⟨p, hp, n, hld, hpost⟩

theorem lk_sf_v2_native_bin_table_count_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkSfV2NativeBinTableCountRoSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_table_count.body xs m Q X :=
  fun xs m Q X h => wpRo_to_wpRoInd _ _ (lk_sf_v2_native_bin_table_count_wpRo ro Γ xs m Q X h)

/-- Exact `RoState`-parameterized WP spec for `lk_sf_v2_builtin_mv_ptr()`. -/
@[expose] def lkSfV2BuiltinMvPtrRoSpec (ro : RoState) : Spec [] [i64] :=
  fun _ m Q _ => ∃ p : BitVec 64, ro.addr "lk_sf_v2_builtin_mv_bytes" = some p ∧ Q (p, ()) m

theorem lkSfV2BuiltinMvPtrRoSpec_mono (ro : RoState) :
    ∀ xs m Q Q' X X', (∀ r m', Q r m' → Q' r m') → (∀ f as vs m', X f as vs m' → X' f as vs m') →
      lkSfV2BuiltinMvPtrRoSpec ro xs m Q X → lkSfV2BuiltinMvPtrRoSpec ro xs m Q' X' := by
  intro xs m Q Q' X X' hQ _ ⟨p, hp, hpost⟩
  exact ⟨p, hp, hQ _ _ hpost⟩

theorem lk_sf_v2_builtin_mv_ptr_wpRo (ro : RoState) (Γ : Env) :
    ∀ xs m Q X, lkSfV2BuiltinMvPtrRoSpec ro xs m Q X →
      Func.wpRo ro Γ lk_sf_v2_builtin_mv_ptr.body xs m Q X := by
  rintro ⟨⟩ m Q X ⟨p, hp, hpost⟩
  unfold lk_sf_v2_builtin_mv_ptr lk_sf_v2_builtin_mv_ptr_body
  simpa [Func.wpRo, wpRo_roAddr, wpRo_ret] using ⟨p, hp, hpost⟩

theorem lk_sf_v2_builtin_mv_ptr_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkSfV2BuiltinMvPtrRoSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_builtin_mv_ptr.body xs m Q X :=
  fun xs m Q X h => wpRo_to_wpRoInd _ _ (lk_sf_v2_builtin_mv_ptr_wpRo ro Γ xs m Q X h)

/-- Exact `RoState`-parameterized WP spec for `lk_sf_v2_builtin_mv_len()`. -/
@[expose] def lkSfV2BuiltinMvLenRoSpec (ro : RoState) : Spec [] [i64] :=
  fun _ m Q _ =>
    ∃ p n : BitVec 64,
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some p ∧
      loadVal (roLoadMem ro.mem m) i64 p = some n ∧
      Q (n, ()) m

theorem lkSfV2BuiltinMvLenRoSpec_mono (ro : RoState) :
    ∀ xs m Q Q' X X', (∀ r m', Q r m' → Q' r m') → (∀ f as vs m', X f as vs m' → X' f as vs m') →
      lkSfV2BuiltinMvLenRoSpec ro xs m Q X →
      lkSfV2BuiltinMvLenRoSpec ro xs m Q' X' := by
  intro xs m Q Q' X X' hQ _ ⟨p, n, hp, hld, hpost⟩
  exact ⟨p, n, hp, hld, hQ _ _ hpost⟩

theorem lk_sf_v2_builtin_mv_len_wpRo (ro : RoState) (Γ : Env) :
    ∀ xs m Q X, lkSfV2BuiltinMvLenRoSpec ro xs m Q X →
      Func.wpRo ro Γ lk_sf_v2_builtin_mv_len.body xs m Q X := by
  rintro ⟨⟩ m Q X ⟨p, n, hp, hld, hpost⟩
  unfold lk_sf_v2_builtin_mv_len lk_sf_v2_builtin_mv_len_body
  simpa [Func.wpRo, wpRo_roAddr, wpRo_load, wpRo_ret] using ⟨p, hp, n, hld, hpost⟩

theorem lk_sf_v2_builtin_mv_len_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkSfV2BuiltinMvLenRoSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_builtin_mv_len.body xs m Q X :=
  fun xs m Q X h => wpRo_to_wpRoInd _ _ (lk_sf_v2_builtin_mv_len_wpRo ro Γ xs m Q X h)

end

/-! ## 2. Exact `.rodata`/`.data.rel.ro` Extraction for `KernelV2` -/

private theorem bv_toInt_take64 (v : BitVec 64) :
    (v.toInt.take 64) = (v.toNat : Int) := by
  have hnn : 0 ≤ (v.toNat : Int) := Int.natCast_nonneg _
  have hlt : (v.toNat : Int) < (2 : Int) ^ 64 := by exact_mod_cast v.isLt
  rw [Int.take, BitVec.toInt]
  split
  · exact Int.emod_eq_of_lt hnn hlt
  · have h2 : ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 := by simp
    rw [h2, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hnn hlt

private theorem u64ToLeBytes_at_eq_cell64 (p v : BitVec 64) :
    Eq ((u64ToLeBytes v).At p) = cell64 p v := by
  have hnat : u64ToLeBytes v = Int.toBytes 8 (v.toNat : Int) := by
    have h255 : ∀ n : Nat, n &&& 0xFF = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
    have hsh : ∀ n k : Nat, n >>> k = n / 2 ^ k := fun n k => Nat.shiftRight_eq_div_pow n k
    have hed : ∀ n : Nat, ((n : Int) / (256 : Int)) = ((n / 256 : Nat) : Int) := fun _ => rfl
    have hdiv : ∀ n k : Nat, n / 2 ^ k / 256 = n / 2 ^ (k + 8) := fun n k => by
      rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    simp only [u64ToLeBytes, Int.toBytes, Int.take, h255, hsh, hed]
    have h8 : v.toNat / 256 = v.toNat / 2 ^ 8 := rfl
    rw [h8, hdiv, hdiv, hdiv, hdiv, hdiv, hdiv]
    rfl
  rw [hnat, ← bv_toInt_take64 v, Int.toBytes_emod 8 v.toInt]
  rfl

private theorem rodataMemAt_extract_def_v2 {roAddr : RoEnv} {ca : CodeAddrEnv} :
    ∀ (ds : List RodataDef) (d : RodataDef), d ∈ ds →
      ∀ {R : Mem 64 → Prop} {m : Mem 64}, (rodataMemAt roAddr ca ds ⋆ R) m →
      ∃ p bs R', roAddr d.name = some p ∧ d.evalBytesAt roAddr ca = some bs ∧
        (Eq (bs.At p) ⋆ R') m
  | [], _, hmem, _, _, _ => nomatch hmem
  | d0 :: ds, d, hmem, R, m, hm => by
    dsimp only [rodataMemAt] at hm
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨p0, bs0, ha0, he0, _, _, _, h12⟩, hR⟩
    have hm' : ((Eq (bs0.At p0) ⋆ rodataMemAt roAddr ca ds) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, h12, hR⟩
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact ⟨p0, bs0, rodataMemAt roAddr ca ds ⋆ R, ha0, he0, sep_cast hm' (sep_assoc _ _ _)⟩
    · have hm2 : (rodataMemAt roAddr ca ds ⋆ (Eq (bs0.At p0) ⋆ R)) m := by framecalc using hm'
      exact rodataMemAt_extract_def_v2 ds d htl hm2

private theorem rodataMemAt_append_v2 {roAddr : RoEnv} {ca : CodeAddrEnv} :
    ∀ (ds1 ds2 : List RodataDef) (m : Mem 64),
      rodataMemAt roAddr ca (ds1 ++ ds2) m ↔
        (rodataMemAt roAddr ca ds1 ⋆ rodataMemAt roAddr ca ds2) m
  | [], ds2, m => by simp only [rodataMemAt]; rw [sep_comm, sep_emp]; exact Iff.rfl
  | d :: ds1, ds2, m => by
    constructor
    · rintro ⟨p, bs, ha, he, hal, hdvd, hlt, hsep⟩
      rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
      rcases sep_iff.mp ((rodataMemAt_append_v2 ds1 ds2 m2).mp h2) with
        ⟨m2a, m2b, hu2, hd2, h2a, h2b⟩
      rcases sep_iff.mp (sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, h1,
          sep_iff.mpr ⟨m2a, m2b, hu2, hd2, h2a, h2b⟩⟩) (sep_assoc _ _ _).symm)
        with ⟨ma, mb, hua, hda, hma, hmb⟩
      exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨p, bs, ha, he, hal, hdvd, hlt, hma⟩, hmb⟩
    · intro h
      rcases sep_iff.mp h with ⟨ma, mb, hu, hd, ⟨p, bs, ha, he, hal, hdvd, hlt, hma⟩, hmb⟩
      rcases sep_iff.mp (sep_cast (sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩) (sep_assoc _ _ _))
        with ⟨m1, m2, hu1, hd1, h1, h2⟩
      exact ⟨p, bs, ha, he, hal, hdvd, hlt,
        sep_iff.mpr ⟨m1, m2, hu1, hd1, h1, (rodataMemAt_append_v2 ds1 ds2 m2).mpr h2⟩⟩

private theorem evalBytesAt_single_bytes (roAddr : RoEnv) (ca : CodeAddrEnv)
    (name : Sym) (al : Nat) (bs : List UInt8) (isG : Bool) :
    RodataDef.evalBytesAt roAddr ca
        { name := name, align := al, items := [.bytes (ByteArray.mk bs.toArray)]
        , isGlobal := isG } =
      some bs := by
  unfold RodataDef.evalBytesAt
  dsimp only [RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure]
  simp

public section

/-- Extract baked-in `lk_sf_v2_builtin_mv_bytes` and `lk_sf_v2_builtin_mv_len_val` from any
conforming `rodataMemAt` containing `mkLkSfV2BuiltinMvRodataDefs mvBytes`. -/
theorem rodataMemAt_extract_builtinMv {ro : RoState} {ds : List RodataDef} {R0 : Mem 64 → Prop}
    {mvBytes : List UInt8} (hne : mvBytes.isEmpty = false)
    (hsub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mvBytes, d ∈ ds)
    (hro : (rodataMemAt ro.addr ro.codeAddr ds ⋆ R0) ro.mem) :
    ∃ (pMv pLen : BitVec 64) (Rmv Rlen : Mem 64 → Prop),
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some pMv ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some pLen ∧
      (bytes pMv mvBytes ⋆ Rmv) ro.mem ∧
      (cell64 pLen (BitVec.ofNat 64 mvBytes.length) ⋆ Rlen) ro.mem ∧
      (∀ m : Mem 64, m.inter ro.mem = ∅ →
        loadVal (roLoadMem ro.mem m) i64 pLen = some (BitVec.ofNat 64 mvBytes.length)) := by
  let dMv : RodataDef :=
    { name := "lk_sf_v2_builtin_mv_bytes", align := 8
    , items := [.bytes (ByteArray.mk mvBytes.toArray)], isGlobal := true }
  let dLen : RodataDef :=
    { name := "lk_sf_v2_builtin_mv_len_val", align := 8
    , items := [.bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 mvBytes.length)).toArray)]
    , isGlobal := true }
  have hMvIn : dMv ∈ ds := hsub dMv (by simp [mkLkSfV2BuiltinMvRodataDefs, hne, dMv])
  have hLenIn : dLen ∈ ds := hsub dLen (by simp [mkLkSfV2BuiltinMvRodataDefs, dLen])
  obtain ⟨pMv, bsMv, Rmv, haMv, heMv, hmMv⟩ := rodataMemAt_extract_def_v2 ds dMv hMvIn hro
  obtain ⟨pLen, bsLen, Rlen, haLen, heLen, hmLen⟩ := rodataMemAt_extract_def_v2 ds dLen hLenIn hro
  have hbsMv : bsMv = mvBytes :=
    Option.some.inj (heMv.symm.trans (evalBytesAt_single_bytes _ _ _ _ _ _))
  have hbsLen : bsLen = u64ToLeBytes (BitVec.ofNat 64 mvBytes.length) :=
    Option.some.inj (heLen.symm.trans (evalBytesAt_single_bytes _ _ _ _ _ _))
  subst hbsMv; subst hbsLen
  rw [u64ToLeBytes_at_eq_cell64] at hmLen
  exact ⟨pMv, pLen, Rmv, Rlen, haMv, haLen, hmMv, hmLen, fun m hdisj =>
    loadVal_roLoadMem_of_ro hdisj (loadVal_cell64 hmLen)⟩

/-- Extract `lk_sf_native_bin_table`, `lk_sf_native_bin_count`, and baked-in `mv_kissat` from
`RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro`. -/
theorem rodataMemAt_extract_v2_count {ro : RoState} {entries : List NativeBinTableEntry}
    (hconf : RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro) :
    ∃ (pTbl pCnt pMv pLen : BitVec 64) (Rcnt Rmv Rlen : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some pTbl ∧
      ro.addr "lk_sf_native_bin_count" = some pCnt ∧
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some pMv ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some pLen ∧
      (cell64 pCnt (BitVec.ofNat 64 entries.length) ⋆ Rcnt) ro.mem ∧
      (bytes pMv mv_kissat ⋆ Rmv) ro.mem ∧
      (cell64 pLen (BitVec.ofNat 64 mv_kissat.length) ⋆ Rlen) ro.mem ∧
      (∀ m : Mem 64, m.inter ro.mem = ∅ →
        loadVal (roLoadMem ro.mem m) i64 pCnt = some (BitVec.ofNat 64 entries.length) ∧
        loadVal (roLoadMem ro.mem m) i64 pLen = some (BitVec.ofNat 64 mv_kissat.length)) := by
  obtain ⟨_, R0, hm0⟩ := hconf
  have hneMv : mv_kissat.isEmpty = false :=
    (fun (n : Nat) (rest : List UInt8) => (rfl : (sfPu64 n ++ rest).isEmpty = false)) _ _
  have hMvSub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mv_kissat,
      d ∈ (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries).rodata := fun d hd => by
    dsimp only [lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs]
    exact List.mem_append_right _ hd
  obtain ⟨pMv, pLen, Rmv, Rlen, haMv, haLen, hmMv, hmLen, hldLen⟩ :=
    rodataMemAt_extract_builtinMv hneMv hMvSub hm0
  let dCnt : RodataDef :=
    { name := "lk_sf_native_bin_count", align := 8
    , items := [.bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 entries.length)).toArray)]
    , isGlobal := true }
  have hCntIn : dCnt ∈ (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries).rodata := by
    dsimp only [lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs]
    apply List.mem_append_left
    cases entries with
    | nil => simp [dCnt]
    | cons _ _ => exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨pCnt, bsCnt, Rcnt, haCnt, heCnt, hmCnt⟩ := rodataMemAt_extract_def_v2 _ dCnt hCntIn hm0
  have hbsCnt : bsCnt = u64ToLeBytes (BitVec.ofNat 64 entries.length) :=
    Option.some.inj (heCnt.symm.trans (evalBytesAt_single_bytes _ _ _ _ _ _))
  subst hbsCnt; rw [u64ToLeBytes_at_eq_cell64] at hmCnt
  have hTbl : ∃ pTbl, ro.addr "lk_sf_native_bin_table" = some pTbl := by
    cases entries with
    | nil =>
      let dT : RodataDef :=
        { name := "lk_sf_native_bin_table", align := 8, items := [.zero 40], isGlobal := true }
      have hIn : dT ∈ (lkSfV2FullModWithRodata "lk_sf_native_bin_table" []).rodata := by
        dsimp only [lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs]; simp [dT]
      obtain ⟨pTbl, _, _, haTbl, _, _⟩ := rodataMemAt_extract_def_v2 _ dT hIn hm0
      exact ⟨pTbl, haTbl⟩
    | cons e es =>
      let dT : RodataDef :=
        { name := "lk_sf_native_bin_table", align := 8
        , items := (e :: es).flatMap nativeBinEntryRodataItems, isGlobal := true }
      have hIn : dT ∈ (lkSfV2FullModWithRodata "lk_sf_native_bin_table" (e :: es)).rodata := by
        dsimp only [lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs]
        apply List.mem_append_left; apply List.mem_append_left
        dsimp only [mkNativeBinRodataDefs]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨pTbl, _, _, haTbl, _, _⟩ := rodataMemAt_extract_def_v2 _ dT hIn hm0
      exact ⟨pTbl, haTbl⟩
  obtain ⟨pTbl, haTbl⟩ := hTbl
  exact ⟨pTbl, pCnt, pMv, pLen, Rcnt, Rmv, Rlen, haTbl, haCnt, haMv, haLen,
    hmCnt, hmMv, hmLen, fun m hd =>
      ⟨loadVal_roLoadMem_of_ro hd (loadVal_cell64 hmCnt), hldLen m hd⟩⟩

/-- Extract a full `SfNativeBinTableMem ro [bvSolveVerifiedBin] pTbl` + count `1#64` + baked-in
`mv_kissat` `.rodata` from `RoConformsAt` of the 1-entry Kissat V2 module! -/
theorem rodataMemAt_extract_v2_bvSolveTable {ro : RoState} (trigSym : Sym)
    (hconf : RoConformsAt
      (lkSfV2FullModWithRodata "lk_sf_native_bin_table"
        [bvSolveVerifiedBin.toTableEntry trigSym]) ro) :
    ∃ (pTbl pCnt pMv pLen : BitVec 64) (Rtbl Rcnt Rmv Rlen : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some pTbl ∧
      ro.addr "lk_sf_native_bin_count" = some pCnt ∧
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some pMv ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some pLen ∧
      (SfNativeBinTableMem ro [bvSolveVerifiedBin] pTbl ⋆ Rtbl) ro.mem ∧
      (cell64 pCnt 1#64 ⋆ Rcnt) ro.mem ∧
      (bytes pMv mv_kissat ⋆ Rmv) ro.mem ∧
      (cell64 pLen (BitVec.ofNat 64 mv_kissat.length) ⋆ Rlen) ro.mem ∧
      (∀ m : Mem 64, m.inter ro.mem = ∅ →
        loadVal (roLoadMem ro.mem m) i64 pCnt = some 1#64 ∧
        loadVal (roLoadMem ro.mem m) i64 pLen = some (BitVec.ofNat 64 mv_kissat.length)) := by
  obtain ⟨pTbl, pCnt, pMv, pLen, Rcnt, Rmv, Rlen, haTbl, haCnt, haMv, haLen,
    hmCnt, hmMv, hmLen, hlds⟩ := rodataMemAt_extract_v2_count hconf
  obtain ⟨hndConf, R0, hm0⟩ := hconf
  let e := bvSolveVerifiedBin.toTableEntry trigSym
  let dCnt : RodataDef :=
    { name := "lk_sf_native_bin_count", align := 8
    , items := [.bytes (ByteArray.mk (u64ToLeBytes 1#64).toArray)], isGlobal := true }
  have hmUnp :
      (rodataMemAt ro.addr ro.codeAddr (mkNativeBinRodataDefs "lk_sf_native_bin_table" [e]) ⋆
       (rodataMemAt ro.addr ro.codeAddr [dCnt] ⋆
        rodataMemAt ro.addr ro.codeAddr (mkLkSfV2BuiltinMvRodataDefs mv_kissat) ⋆ R0)) ro.mem := by
    dsimp only [lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs] at hm0
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton] at hm0
    rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, h1, h2⟩
    rcases sep_iff.mp ((rodataMemAt_append_v2 _ _ m1).mp h1) with ⟨m1a, m1b, hu1, hd1, h11, h12⟩
    have ht2 : (((rodataMemAt ro.addr ro.codeAddr
            (mkNativeBinRodataDefs "lk_sf_native_bin_table" [e]) ⋆
          rodataMemAt ro.addr ro.codeAddr [dCnt]) ⋆
        rodataMemAt ro.addr ro.codeAddr (mkLkSfV2BuiltinMvRodataDefs mv_kissat)) ⋆ R0) ro.mem :=
      sep_iff.mpr ⟨m1, m2, hu, hd,
        sep_iff.mpr ⟨m1a, m1b, hu1, hd1, (rodataMemAt_append_v2 _ _ m1a).mp h11, h12⟩, h2⟩
    framecalc using ht2
  have hNbConf : RoConformsAt (lkSfNativeBinModWithRodata "lk_sf_native_bin_table" [e]) ro := by
    refine ⟨?_, _, hmUnp⟩
    dsimp only [Module.roNames, lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs] at hndConf
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_append] at hndConf
    exact ((List.nodup_append.mp hndConf).1 |> List.nodup_append.mp).1
  obtain ⟨pTbl', vals, hlen, _, haTbl', _, hall⟩ :=
    rodataMemAt_extract_nativeBinTable (by simp : [e].length * 40 ≤ 2 ^ 64) hNbConf
  have hpEq : pTbl' = pTbl := Option.some.inj (haTbl'.symm.trans haTbl)
  subst pTbl'
  rcases vals with _ | ⟨v0, _ | _⟩ <;> try (simp at hlen)
  obtain ⟨hTrAddr, hTrLen, hFnAddr, hMaxW, hOutL, _, _⟩ := hall 0 (by simp)
  dsimp only [List.getElem_cons_zero] at hTrAddr hTrLen hFnAddr hMaxW hOutL
  dsimp only [mkNativeBinRodataDefs, List.map, List.cons_append, List.nil_append] at hmUnp
  rcases sep_iff.mp hmUnp with ⟨mNb, mRest, huR, hdR, ⟨pS, bsS, haS, heS, _, _, _, hSsep⟩, hRest⟩
  rcases sep_iff.mp hSsep with ⟨mS, mT0, huST, hdST, hEqS, ⟨pT, bsT, haT, heT, _, _, _, hTsep⟩⟩
  rw [show rodataMemAt ro.addr ro.codeAddr [] = emp from rfl, sep_emp] at hTsep
  have hpSEq : pS = v0.trigPtr := Option.some.inj (haS.symm.trans hTrAddr)
  have hpTEq : pT = pTbl := Option.some.inj (haT.symm.trans haTbl)
  subst pS; subst pT
  have hbsS : bsS = bvSolveVerifiedBin.triggerName.toUTF8.data.toList := by
    unfold RodataDef.ofBytes RodataDef.evalBytesAt at heS
    dsimp only [RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure] at heS
    simp only [List.append_nil, Option.some.injEq] at heS; exact heS.symm
  subst hbsS
  have hbsT : Eq (bsT.At pTbl) = lkSfNativeBinTableMem pTbl [v0] := by
    have hItems : RodataItem.listEvalBytesAt ro.addr ro.codeAddr
        (nativeBinEntryRodataItems e) = some bsT := by
      unfold RodataDef.evalBytesAt at heT
      simpa [nativeBinEntryRodataItems, List.flatMap, List.append_nil, e] using heT
    unfold nativeBinEntryRodataItems at hItems
    simp only [RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure,
      hTrAddr, hFnAddr, Option.map_some, Int64.toBitVec_ofNat, List.append_nil] at hItems
    have hItemsEq := Option.some.inj hItems
    rw [← hItemsEq]
    have hl : ∀ v : BitVec 64, (u64ToLeBytes v).length = 8 := fun _ => rfl
    have hSp : Eq ((u64ToLeBytes v0.trigPtr ++
        (u64ToLeBytes (BitVec.ofNat 64 e.triggerName.utf8ByteSize) ++
         (u64ToLeBytes v0.fnPtr ++
          (u64ToLeBytes (BitVec.ofNat 64 e.maxWorkCap) ++
           u64ToLeBytes (BitVec.ofNat 64 e.outLen))))).At pTbl) =
        lkSfNativeBinTableMem pTbl [v0] := by
      rw [eq_append_At _ _ _ (by simp [hl]), hl, eq_append_At _ _ _ (by simp [hl]), hl,
        eq_append_At _ _ _ (by simp [hl]), hl, eq_append_At _ _ _ (by simp [hl]), hl,
        u64ToLeBytes_at_eq_cell64, u64ToLeBytes_at_eq_cell64, u64ToLeBytes_at_eq_cell64,
        u64ToLeBytes_at_eq_cell64, u64ToLeBytes_at_eq_cell64, ← hTrLen, ← hMaxW, ← hOutL]
      simp only [lkSfNativeBinTableMem, lkSfNativeBinEntryMem, sep_emp, BitVec.add_assoc,
        show (8#64 + 8#64 : BitVec 64) = 16#64 from rfl,
        show (16#64 + 8#64 : BitVec 64) = 24#64 from rfl,
        show (24#64 + 8#64 : BitVec 64) = 32#64 from rfl, sep_assoc]
    simpa [List.append_assoc] using hSp
  have hTableMem : (SfNativeBinTableMem ro [bvSolveVerifiedBin] pTbl ⋆
      (rodataMemAt ro.addr ro.codeAddr [dCnt] ⋆
        rodataMemAt ro.addr ro.codeAddr (mkLkSfV2BuiltinMvRodataDefs mv_kissat) ⋆ R0)) ro.mem := by
    have hmST : (lkSfNativeBinTableMem pTbl [v0] ⋆
        SfNativeBinTrigsMem [(v0, bvSolveVerifiedBin.triggerName.toUTF8.data.toList)]) mNb := by
      rw [show SfNativeBinTrigsMem [(v0, bvSolveVerifiedBin.triggerName.toUTF8.data.toList)] =
          bytes v0.trigPtr bvSolveVerifiedBin.triggerName.toUTF8.data.toList by
        simp [SfNativeBinTrigsMem, sep_emp]]
      have hmt : lkSfNativeBinTableMem pTbl [v0] mT0 := by rw [← hbsT]; exact hTsep
      exact sep_cast (sep_iff.mpr ⟨mS, mT0, huST, hdST, hEqS, hmt⟩) (sep_comm _ _)
    refine sep_iff.mpr ⟨mNb, mRest, huR, hdR,
      ⟨by decide, [(v0, bvSolveVerifiedBin.triggerName.toUTF8.data.toList)], rfl, ?_, hmST⟩, hRest⟩
    intro i hi _
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hLt : bvSolveVerifiedBin.triggerName.utf8ByteSize < 2 ^ 64 := by
      unfold bvSolveVerifiedBin; decide
    have hOut0 : v0.outLen = 0#64 := by
      simpa [e, VerifiedNativeBin.toTableEntry, bvSolveVerifiedBin.outLen_zero] using hOutL
    have hTrL' : v0.trigLen = BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize := by
      simpa [e, VerifiedNativeBin.toTableEntry] using hTrLen
    refine ⟨hFnAddr, by simpa [e, VerifiedNativeBin.toTableEntry] using hMaxW, hOut0, ?_, ?_⟩
    · rw [List.getElem_cons_zero]; rw [hTrL', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]; rfl
    · rw [List.getElem_cons_zero]; rw [hTrL', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]; exact hLt
  exact ⟨pTbl, pCnt, pMv, pLen, _, Rcnt, Rmv, Rlen, haTbl, haCnt, haMv, haLen,
    hTableMem, hmCnt, hmMv, hmLen, hlds⟩

end

/-! ## 3. Pure `univDecodeModeVBlobPure` Parity & Exact Baked-In `mv_kissat` (`2018` B) Theorem -/

private theorem opt_bind_eq {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y :=
  Option.bind_eq_some_iff.mp h

private theorem univDecU8_eq_cw (bs : List UInt8) :
    univDecU8 bs = ConcreteWitnesses.sfDecU8 bs := by cases bs <;> rfl

private theorem univDecU32_eq_cw (bs : List UInt8) :
    univDecU32 bs = ConcreteWitnesses.sfDecU32 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rfl

private theorem univDecU64_eq_cw (bs : List UInt8) :
    univDecU64 bs = ConcreteWitnesses.sfDecU64 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem univDecBytesExact_eq_cw :
    ∀ (n : Nat) (bs : List UInt8),
      univDecBytesExact n bs = ConcreteWitnesses.sfDecBytesExact n bs
  | 0, _ => rfl
  | k + 1, [] => rfl
  | k + 1, b :: r => by
    simp only [univDecBytesExact, ConcreteWitnesses.sfDecBytesExact, univDecBytesExact_eq_cw k r]

private theorem univDecString_eq_cw (bs : List UInt8) :
    univDecString bs = ConcreteWitnesses.sfDecString bs := by
  unfold univDecString ConcreteWitnesses.sfDecString
  rw [univDecU32_eq_cw]; cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl | some p => dsimp only [bind, Option.bind]; split <;> simp [univDecBytesExact_eq_cw]

private theorem univDecIdxListAux_eq_cw {α : Type} (tbl : Array α) :
    ∀ (n : Nat) (bs : List UInt8),
      univDecIdxListAux tbl n bs = ConcreteWitnesses.sfDecIdxListAux tbl n bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold univDecIdxListAux ConcreteWitnesses.sfDecIdxListAux
    rw [univDecU32_eq_cw]; cases ConcreteWitnesses.sfDecU32 bs with
    | none => rfl
    | some p =>
      dsimp only [bind, Option.bind]
      cases tbl[p.1]? with | none => rfl | some _ => dsimp; rw [univDecIdxListAux_eq_cw tbl k p.2]

private theorem univDecIdxList_eq_cw {α : Type} (tbl : Array α) (bs : List UInt8) :
    univDecIdxList tbl bs = ConcreteWitnesses.sfDecIdxList tbl bs := by
  unfold univDecIdxList ConcreteWitnesses.sfDecIdxList
  rw [univDecU32_eq_cw]; cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl | some p => dsimp only [bind, Option.bind]; split <;> simp [univDecIdxListAux_eq_cw]

private theorem univDecNamesAux_eq_cw :
    ∀ (n : Nat) (acc : Array LkName) (bs : List UInt8),
      univDecNamesAux n acc bs = ConcreteWitnesses.sfDecNamesAux n acc bs
  | 0, _, _ => rfl
  | k + 1, acc, bs => by
    unfold univDecNamesAux ConcreteWitnesses.sfDecNamesAux
    simp only [univDecU8_eq_cw, univDecU32_eq_cw, univDecU64_eq_cw, univDecString_eq_cw]
    cases ConcreteWitnesses.sfDecU8 bs with
    | none => rfl
    | some p =>
      dsimp only [bind, Option.bind]
      split; · exact univDecNamesAux_eq_cw k _ _
      split
      · cases ConcreteWitnesses.sfDecU32 p.2 with
        | none => rfl
        | some p2 =>
          dsimp only [Option.bind]; cases acc[p2.1]? with
          | none => rfl
          | some _ =>
            dsimp only [Option.bind]; cases ConcreteWitnesses.sfDecString p2.2 with
            | none => rfl | some _ => dsimp; exact univDecNamesAux_eq_cw k _ _
      split
      · cases ConcreteWitnesses.sfDecU32 p.2 with
        | none => rfl
        | some p2 =>
          dsimp only [Option.bind]; cases ConcreteWitnesses.sfDecU64 p2.2 with
          | none => rfl
          | some _ =>
            dsimp only [Option.bind]; cases acc[p2.1]? with
            | none => rfl | some _ => dsimp; exact univDecNamesAux_eq_cw k _ _
      · rfl

private theorem sfDecLevelsAux_mono_mem (names : Array LkName) :
    ∀ (k : Nat) (acc res : Array LkLevel) (bs rem : List UInt8),
      ConcreteWitnesses.sfDecLevelsAux names k acc bs = some (res, rem) →
      ∀ l ∈ acc.toList, l ∈ res.toList
  | 0, acc, res, _, _, h => by
    simp only [ConcreteWitnesses.sfDecLevelsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact fun _ hl => hl
  | k + 1, acc, res, bs, rem, h => by
    unfold ConcreteWitnesses.sfDecLevelsAux at h
    rcases opt_bind_eq h with ⟨⟨tag, bs1⟩, _, h⟩; dsimp only at h
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at h
      exact fun l hl => sfDecLevelsAux_mono_mem names k _ res bs1 rem h l
        (by simp [Array.toList_push, hl])
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : (tag == 1) = true
    · simp only [h1, ↓reduceIte] at h
      rcases opt_bind_eq h with ⟨⟨_, bs2⟩, _, h⟩; rcases opt_bind_eq h with ⟨_, _, h⟩
      exact fun l hl => sfDecLevelsAux_mono_mem names k _ res bs2 rem h l
        (by simp [Array.toList_push, hl])
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h23 : ((tag == 2) || (tag == 3)) = true
    · simp only [h23, ↓reduceIte] at h
      rcases opt_bind_eq h with ⟨⟨_, bs2⟩, _, h⟩; rcases opt_bind_eq h with ⟨⟨_, bs3⟩, _, h⟩
      rcases opt_bind_eq h with ⟨_, _, h⟩; rcases opt_bind_eq h with ⟨_, _, h⟩
      exact fun l hl => sfDecLevelsAux_mono_mem names k _ res bs3 rem h l
        (by simp [Array.toList_push, hl])
    simp only [h23, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h4 : (tag == 4) = true
    · simp only [h4, ↓reduceIte] at h
      rcases opt_bind_eq h with ⟨⟨_, bs2⟩, _, h⟩; rcases opt_bind_eq h with ⟨_, _, h⟩
      exact fun l hl => sfDecLevelsAux_mono_mem names k _ res bs2 rem h l
        (by simp [Array.toList_push, hl])
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem univDecLevelsAux_of_cw (names : Array LkName) :
    ∀ (n : Nat) (acc res : Array LkLevel) (bs rem : List UInt8),
      ConcreteWitnesses.sfDecLevelsAux names n acc bs = some (res, rem) →
      (∀ l ∈ res.toList, l.structDepth ≤ lkLevelMaxDepth) →
      univDecLevelsAux names n acc bs = some (res, rem)
  | 0, acc, res, _, _, h, _ => by
    simp only [ConcreteWitnesses.sfDecLevelsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | k + 1, acc, res, bs, rem, h, hbd => by
    unfold ConcreteWitnesses.sfDecLevelsAux at h
    rcases opt_bind_eq h with ⟨⟨tag, bs1⟩, htag, h⟩; dsimp only at h
    unfold univDecLevelsAux; rw [univDecU8_eq_cw, htag]; dsimp only [bind, Option.bind]
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at h ⊢; exact univDecLevelsAux_of_cw names k _ res bs1 rem h hbd
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h1 : (tag == 1) = true
    · simp only [h1, ↓reduceIte] at h ⊢
      rcases opt_bind_eq h with ⟨⟨_, bs2⟩, hu, h⟩; rcases opt_bind_eq h with ⟨lu, hlu, h⟩
      rw [univDecU32_eq_cw, hu]; dsimp only [Option.bind]; rw [hlu]; dsimp only [Option.bind]
      have hle : lu.structDepth + 1 ≤ lkLevelMaxDepth :=
        hbd (.succ lu)
          (sfDecLevelsAux_mono_mem names k _ res bs2 rem h _ (by simp [Array.toList_push]))
      rw [ite_eq_right (by omega)]
      exact univDecLevelsAux_of_cw names k _ res bs2 rem h hbd
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h23 : ((tag == 2) || (tag == 3)) = true
    · simp only [h23, ↓reduceIte] at h ⊢
      rcases opt_bind_eq h with ⟨⟨_, bs2⟩, hu, h⟩; rcases opt_bind_eq h with ⟨⟨_, bs3⟩, hv, h⟩
      rcases opt_bind_eq h with ⟨lu, hlu, h⟩; rcases opt_bind_eq h with ⟨lv, hlv, h⟩
      rw [univDecU32_eq_cw, hu]; dsimp only [Option.bind]
      rw [univDecU32_eq_cw, hv]; dsimp only [Option.bind]
      rw [hlu]; dsimp only [Option.bind]; rw [hlv]; dsimp only [Option.bind]
      have hle : Nat.max lu.structDepth lv.structDepth + 1 ≤ lkLevelMaxDepth := by
        have := hbd (if (tag == 2) = true then lu.max lv else lu.imax lv)
          (sfDecLevelsAux_mono_mem names k _ res bs3 rem h _ (by simp [Array.toList_push]))
        split at this <;> exact this
      rw [ite_eq_right (by omega)]
      exact univDecLevelsAux_of_cw names k _ res bs3 rem h hbd
    simp only [h23, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h4 : (tag == 4) = true
    · simp only [h4, ↓reduceIte] at h ⊢
      rcases opt_bind_eq h with ⟨⟨_, bs2⟩, hni, h⟩; rcases opt_bind_eq h with ⟨_, hnm, h⟩
      rw [univDecU32_eq_cw, hni]; dsimp only [Option.bind]; rw [hnm]; dsimp only [Option.bind]
      exact univDecLevelsAux_of_cw names k _ res bs2 rem h hbd
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem univDecLimbsAux_eq_cw :
    ∀ (n : Nat) (bs : List UInt8),
      univDecLimbsAux n bs = ConcreteWitnesses.sfDecLimbsAux n bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold univDecLimbsAux ConcreteWitnesses.sfDecLimbsAux
    rw [univDecU64_eq_cw]; cases ConcreteWitnesses.sfDecU64 bs with
    | none => rfl | some p => dsimp only [bind, Option.bind]; rw [univDecLimbsAux_eq_cw k p.2]

private theorem univLimbsToNat_eq_cw :
    ∀ ls : List Nat, univLimbsToNat ls = ConcreteWitnesses.sfLimbsToNat ls
  | [] => rfl
  | w :: ws => by simp [univLimbsToNat, ConcreteWitnesses.sfLimbsToNat, univLimbsToNat_eq_cw ws]

private theorem univDecBinderInfo_eq_cw (n : Nat) :
    univDecBinderInfo n = ConcreteWitnesses.sfDecBinderInfo n := by
  cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ n => cases n <;> rfl

private theorem univDecExprOne_of_cw {names : Array LkName} {levels : Array LkLevel}
    {exprs : Array LkExpr} {bs rem : List UInt8} {e : LkExpr}
    (h : ConcreteWitnesses.sfDecExprOne names levels exprs bs = some (e, rem))
    (hbv : ∀ bv, e = .bvar bv → bv < lkExprMaxBvr) :
    univDecExprOne names levels exprs bs = some (e, rem) := by
  unfold ConcreteWitnesses.sfDecExprOne at h
  rcases opt_bind_eq h with ⟨⟨tag, bs1⟩, htag, h⟩; dsimp only at h
  unfold univDecExprOne
  rw [univDecU8_eq_cw, htag]; dsimp only [bind, Option.bind]
  by_cases h0 : (tag == 0) = true
  · simp only [h0, ↓reduceIte] at h ⊢
    rcases opt_bind_eq h with ⟨⟨bv, bs2⟩, hbvDec, h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    rw [univDecU64_eq_cw, hbvDec]; dsimp only [Option.bind]
    rw [ite_eq_left (hbv bv rfl)]
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  simpa only [univDecU8_eq_cw, univDecU32_eq_cw, univDecU64_eq_cw, univDecString_eq_cw,
    univDecIdxList_eq_cw, univDecLimbsAux_eq_cw, univLimbsToNat_eq_cw, univDecBinderInfo_eq_cw,
    bind, Option.bind] using h

private theorem sfDecExprsAux_mono_mem (names : Array LkName) (levels : Array LkLevel) :
    ∀ (k : Nat) (acc res : Array LkExpr) (bs rem : List UInt8),
      ConcreteWitnesses.sfDecExprsAux names levels k acc bs = some (res, rem) →
      ∀ e ∈ acc.toList, e ∈ res.toList
  | 0, acc, res, bs, rem, h => by
    simp only [ConcreteWitnesses.sfDecExprsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; intro e he; exact he
  | k + 1, acc, res, bs, rem, h => by
    unfold ConcreteWitnesses.sfDecExprsAux at h
    rcases opt_bind_eq h with ⟨⟨ex, bs1⟩, _, h⟩
    intro e he
    exact sfDecExprsAux_mono_mem names levels k _ res bs1 rem h e (by simp [Array.toList_push, he])

private theorem univDecExprsAux_of_cw (names : Array LkName) (levels : Array LkLevel) :
    ∀ (n : Nat) (acc res : Array LkExpr) (bs rem : List UInt8),
      ConcreteWitnesses.sfDecExprsAux names levels n acc bs = some (res, rem) →
      (∀ e ∈ res.toList, ∀ bv, e = .bvar bv → bv < lkExprMaxBvr) →
      univDecExprsAux names levels n acc bs = some (res, rem)
  | 0, acc, res, bs, rem, h, _ => by
    simp only [ConcreteWitnesses.sfDecExprsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | k + 1, acc, res, bs, rem, h, hbv => by
    unfold ConcreteWitnesses.sfDecExprsAux at h
    rcases opt_bind_eq h with ⟨⟨ex, bs1⟩, hex, h⟩
    have hmem : ex ∈ res.toList :=
      sfDecExprsAux_mono_mem names levels k _ res bs1 rem h ex (by simp [Array.toList_push])
    unfold univDecExprsAux
    rw [univDecExprOne_of_cw hex (hbv ex hmem)]; dsimp only [bind, Option.bind]
    exact univDecExprsAux_of_cw names levels k _ res bs1 rem h hbv

private theorem univDecHints_eq_cw (bs : List UInt8) :
    univDecHints bs = ConcreteWitnesses.sfDecHints bs := by
  unfold univDecHints ConcreteWitnesses.sfDecHints
  simp only [univDecU8_eq_cw, univDecU32_eq_cw]

private theorem univDecPinOne_of_cw {names : Array LkName} {exprs : Array LkExpr}
    {bs rem : List UInt8} {p : LkSfPinSpec}
    (h : ConcreteWitnesses.sfDecPinOne names exprs bs = some (p, rem)) :
    univDecPinOne names exprs bs = some (⟨p.name, p.expected, p.pinKind⟩, rem) := by
  unfold ConcreteWitnesses.sfDecPinOne at h
  rcases opt_bind_eq h with ⟨p1, h1, h⟩; rcases opt_bind_eq h with ⟨p2, h2, h⟩
  rcases opt_bind_eq h with ⟨nm, hnm, h⟩; rcases opt_bind_eq h with ⟨p3, h3, h⟩
  rcases opt_bind_eq h with ⟨p4, h4, h⟩; rcases opt_bind_eq h with ⟨ty, hty, h⟩
  unfold univDecPinOne
  simp only [univDecU8_eq_cw, univDecU32_eq_cw, univDecU64_eq_cw, univDecIdxList_eq_cw,
    univDecHints_eq_cw, h1, h2, hnm, h3, h4, hty, bind, Option.bind]
  by_cases hk0 : (p1.1 == 0) = true
  · simp only [hk0, ↓reduceIte] at h ⊢
    rcases opt_bind_eq h with ⟨p5, h5, h⟩; rcases opt_bind_eq h with ⟨val, hv, h⟩
    simp only [h5, hv, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  simp only [hk0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hk1 : (p1.1 == 1) = true
  · simp only [hk1, ↓reduceIte] at h ⊢
    rcases opt_bind_eq h with ⟨p5, h5, h⟩; rcases opt_bind_eq h with ⟨val, hv, h⟩
    rcases opt_bind_eq h with ⟨p6, h6, h⟩; rcases opt_bind_eq h with ⟨p7, h7, h⟩
    rcases opt_bind_eq h with ⟨saf, hsaf, h⟩
    have hcl : univDecSafetyClamp p7.1 = saf := by
      unfold ConcreteWitnesses.sfDecSafety at hsaf
      match p7.1, hsaf with | 0, rfl => rfl | 1, rfl => rfl | 2, rfl => rfl
    simp only [h5, hv, h6, h7, hcl, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  simp only [hk1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hk2 : (p1.1 == 2) = true
  · simp only [hk2, ↓reduceIte] at h ⊢
    rcases opt_bind_eq h with ⟨p5, h5, h⟩; rcases opt_bind_eq h with ⟨p6, h6, h⟩
    rcases opt_bind_eq h with ⟨p7, h7, h⟩; rcases opt_bind_eq h with ⟨p8, h8, h⟩
    rcases opt_bind_eq h with ⟨p9, h9, h⟩; rcases opt_bind_eq h with ⟨p10, h10, h⟩
    simp only [h5, h6, h7, h8, h9, h10, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  simp only [hk2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hk3 : (p1.1 == 3) = true
  · simp only [hk3, ↓reduceIte] at h ⊢
    rcases opt_bind_eq h with ⟨p5, h5, h⟩; rcases opt_bind_eq h with ⟨indNm, hind, h⟩
    rcases opt_bind_eq h with ⟨p6, h6, h⟩; rcases opt_bind_eq h with ⟨p7, h7, h⟩
    rcases opt_bind_eq h with ⟨p8, h8, h⟩; rcases opt_bind_eq h with ⟨p9, h9, h⟩
    simp only [h5, hind, h6, h7, h8, h9, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  simp only [hk3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hk5 : (p1.1 == 5) = true
  · simp only [hk5, ↓reduceIte] at h ⊢
    rcases opt_bind_eq h with ⟨p5, h5, h⟩; rcases opt_bind_eq h with ⟨qk, hqk, h⟩
    have hcl : univDecQuotKindClamp p5.1 = qk := by
      unfold ConcreteWitnesses.sfDecQuotKind at hqk
      match p5.1, hqk with | 0, rfl => rfl | 1, rfl => rfl | 2, rfl => rfl | 3, rfl => rfl
    simp only [h5, hcl, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  · simp only [hk5, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem univDecPinsAux_of_cw {names : Array LkName} {exprs : Array LkExpr} :
    ∀ (k : Nat) (bs rem : List UInt8) (ps : List LkSfPinSpec),
      ConcreteWitnesses.sfDecPinsAux names exprs k bs = some (ps, rem) →
      univDecPinsAux names exprs k bs =
        some (ps.map fun p => ⟨p.name, p.expected, p.pinKind⟩, rem)
  | 0, bs, rem, ps, h => by
    simp only [ConcreteWitnesses.sfDecPinsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | k + 1, bs, rem, ps, h => by
    unfold ConcreteWitnesses.sfDecPinsAux at h
    rcases opt_bind_eq h with ⟨p1, h1, h⟩; rcases opt_bind_eq h with ⟨p2, h2, h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    unfold univDecPinsAux
    rw [univDecPinOne_of_cw h1]; dsimp only [bind, Option.bind]
    rw [univDecPinsAux_of_cw k p1.2 p2.2 p2.1 h2]; rfl

private theorem sfNatLimbsAux_length_eq :
    ∀ (k fuel n : Nat), k ≤ fuel →
      (k = 0 → n = 0) →
      (∀ j, k = j + 1 → (2 ^ 64) ^ j ≤ n) →
      n < (2 ^ 64) ^ k →
      (sfNatLimbsAux fuel n).length = k
  | 0, fuel, n, _, hz, _, _ => by
    have hn : n = 0 := hz rfl; subst hn; cases fuel <;> simp [sfNatLimbsAux]
  | k + 1, fuel, n, hle, _, hlo, hhi => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hlo1 : (2 ^ 64) ^ k ≤ n := hlo k rfl
      have hpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (by decide)
      have hne : (n == 0) = false := beq_false_of_ne (by omega)
      simp only [sfNatLimbsAux, hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hdivLo : ∀ j, k = j + 1 → (2 ^ 64) ^ j ≤ n / 2 ^ 64 := by
        intro j hj; subst hj; rw [Nat.pow_succ] at hlo1
        exact (Nat.le_div_iff_mul_le (by decide)).mpr hlo1
      have hdivHi : n / 2 ^ 64 < (2 ^ 64) ^ k := by
        rw [Nat.pow_succ] at hhi; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hhi
      have hdivZ : k = 0 → n / 2 ^ 64 = 0 := by
        intro hk0; subst hk0; simp at hdivHi; omega
      exact congrArg Nat.succ
        (sfNatLimbsAux_length_eq k fuel' (n / 2 ^ 64) (by omega) hdivZ hdivLo hdivHi)

private theorem sfNatLimbsAux_encodeBytes_len {bs : List UInt8} {k : Nat}
    (hlen : bs.length = 8 * k) (hk : k + 1 ≤ 64) :
    (sfNatLimbsAux 64 (encodeBytes bs)).length = k + 1 := by
  have hlt := littleEndian_lt bs
  have hlo : (2 ^ 64) ^ k ≤ encodeBytes bs := by
    unfold encodeBytes; rw [← Nat.pow_mul, show 64 * k = 8 * bs.length by omega]; omega
  have hhi : encodeBytes bs < (2 ^ 64) ^ (k + 1) := by
    unfold encodeBytes
    have h1 : littleEndian bs + 2 ^ (8 * bs.length) < 2 ^ (8 * bs.length + 1) := by
      rw [Nat.pow_succ]; omega
    have h2 : 2 ^ (8 * bs.length + 1) < (2 ^ 64) ^ (k + 1) := by
      rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.lt_trans h1 h2
  exact sfNatLimbsAux_length_eq (k + 1) 64 (encodeBytes bs) hk (by omega)
    (fun j hj => by injection hj with hj; subst hj; exact hlo) hhi

private theorem encodeBytes_lt_pow64_64_v2 {bs : List UInt8} (hle : bs.length ≤ 510) :
    encodeBytes bs < (2 ^ 64) ^ 64 := by
  unfold encodeBytes
  have hlt := littleEndian_lt bs
  have h1 : littleEndian bs + 2 ^ (8 * bs.length) < 2 ^ (8 * bs.length + 1) := by
    rw [Nat.pow_succ]; omega
  have hmul : ∀ a b : Nat, 8 * bs.length + 1 < a * b →
      2 ^ (8 * bs.length + 1) < (2 ^ a) ^ b := fun a b hab => by
    rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) hab
  exact Nat.lt_trans h1 (hmul 64 64 (by omega))

public section

/-- Pure parity theorem: any `bs : List UInt8` accepted by `decodeLkmvBlob` whose decoded level
table has `structDepth ≤ lkLevelMaxDepth` and expression table has `.bvar n → n < lkExprMaxBvr`
is identically decoded by `univDecodeModeVBlobPure`! -/
theorem univDecodeModeVBlobPure_of_decodeLkmvBlob {bs : List UInt8} {blob : LkSfModeVBlob}
    (h : decodeLkmvBlob bs = some blob)
    (hTables : ∀ tl bs1 magic bs2 nN bs3 nL bs4 nE bs5 nP bs6 rsv bs7 ns bs8 ls bs9 es bs10,
      ConcreteWitnesses.sfDecU64 bs = some (tl, bs1) →
      ConcreteWitnesses.sfDecU32 bs1 = some (magic, bs2) →
      ConcreteWitnesses.sfDecU32 bs2 = some (nN, bs3) →
      ConcreteWitnesses.sfDecU32 bs3 = some (nL, bs4) →
      ConcreteWitnesses.sfDecU32 bs4 = some (nE, bs5) →
      ConcreteWitnesses.sfDecU32 bs5 = some (nP, bs6) →
      ConcreteWitnesses.sfDecU32 bs6 = some (rsv, bs7) →
      ConcreteWitnesses.sfDecNamesAux nN #[] bs7 = some (ns, bs8) →
      ConcreteWitnesses.sfDecLevelsAux ns nL #[] bs8 = some (ls, bs9) →
      ConcreteWitnesses.sfDecExprsAux ns ls nE #[] bs9 = some (es, bs10) →
      (∀ l ∈ ls.toList, l.structDepth ≤ lkLevelMaxDepth) ∧
      (∀ e ∈ es.toList, ∀ bv, e = .bvar bv → bv < lkExprMaxBvr)) :
    univDecodeModeVBlobPure bs = some
      { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
      , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
      , csWithinHead := blob.csWithinHead, csHead := blob.csHead
      , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ } := by
  unfold decodeLkmvBlob at h
  rcases opt_bind_eq h with ⟨⟨tl, bs1⟩, h0, h⟩; dsimp only at h
  by_cases hbad0 : (tl < 32 || tl > 16777216 || tl != bs.length) = true
  · simp only [hbad0, ↓reduceIte] at h; cases h
  simp only [hbad0, Bool.false_eq_true, ↓reduceIte] at h
  have h32 : ¬ tl < 32 := by simp at hbad0; omega
  have hmax : ¬ tl > 16777216 := by simp at hbad0; omega
  have hlen : tl = bs.length := by simp at hbad0; omega
  have hbody : (bs.take tl).drop 8 = bs1 := by
    rw [hlen, List.take_length]
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | r⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [ConcreteWitnesses.sfDecU64] at h0
    exact h0.2
  rcases opt_bind_eq h with ⟨⟨magic, bs2⟩, h1, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨nNames, bs3⟩, h2, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨nLevels, bs4⟩, h3, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨nExprs, bs5⟩, h4, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨nPins, bs6⟩, h5, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨reserved, bs7⟩, h6, h⟩; dsimp only at h
  by_cases hbad1 : (magic != lkMvMagic || reserved != 0 || nNames > 65536 ||
      nLevels > 65536 || nExprs > 65536 || nPins == 0 || nPins > 256) = true
  · simp only [hbad1, ↓reduceIte] at h; cases h
  simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at h
  have hbad1U : (magic != univMagicLkmv || reserved != 0 || nNames > 65536 ||
      nLevels > 65536 || nExprs > 65536 || nPins == 0 || nPins > 256) = false :=
    Bool.eq_false_iff.mpr hbad1
  have hpinOk : (nPins == 0 || nPins > 256) = false := by
    simp only [Bool.or_eq_false_iff] at hbad1U ⊢; exact ⟨hbad1U.1.2, hbad1U.2⟩
  rcases opt_bind_eq h with ⟨⟨names, bs8⟩, hn, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨levels, bs9⟩, hl, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨exprs, bs10⟩, he, h⟩; dsimp only at h
  have ⟨hLvBd, hExBd⟩ :=
    hTables tl bs1 magic bs2 nNames bs3 nLevels bs4 nExprs bs5 nPins bs6 reserved bs7
      names bs8 levels bs9 exprs bs10 h0 h1 h2 h3 h4 h5 h6 hn hl he
  have hlu := univDecLevelsAux_of_cw names nLevels #[] levels bs8 bs9 hl hLvBd
  have heu := univDecExprsAux_of_cw names levels nExprs #[] exprs bs9 bs10 he hExBd
  rcases opt_bind_eq h with ⟨⟨r1, bs11⟩, hr1, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨r2, bs12⟩, hr2, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨r3, bs13⟩, hr3, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨r4, bs14⟩, hr4, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨r5, bs15⟩, hr5, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨⟨r6, bs16⟩, hr6, h⟩; dsimp only at h
  rcases opt_bind_eq h with ⟨o1, ho1, h⟩; rcases opt_bind_eq h with ⟨o2, ho2, h⟩
  rcases opt_bind_eq h with ⟨o3, ho3, h⟩; rcases opt_bind_eq h with ⟨o4, ho4, h⟩
  rcases opt_bind_eq h with ⟨o5, ho5, h⟩; rcases opt_bind_eq h with ⟨o6, ho6, h⟩
  rcases opt_bind_eq h with ⟨⟨pins, bs17⟩, hp, h⟩; dsimp only at h
  by_cases hemp : bs17.isEmpty = true
  · simp only [hemp, ↓reduceIte] at h; injection h with h; subst h
    have hbad0U : (tl < 32 || tl > 16777216 || bs.length < tl) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hopt : ∀ {α : Type} (t : Array α) (i : Nat),
        univOptTableGet t i = ConcreteWitnesses.sfOptTableGet t i := fun _ _ => rfl
    unfold univDecodeModeVBlobPure univDecModeVSpec
    simp only [univDecU64_eq_cw, h0, bind, Option.bind, hbad0U, Bool.false_eq_true, ↓reduceIte,
      hbody, univDecU32_eq_cw, h1, h2, h3, h4, h5, h6, hbad1U,
      univDecNamesAux_eq_cw, hn, hlu, heu, hpinOk, hr1, hr2, hr3, hr4, hr5, hr6,
      hopt, ho1, ho2, ho3, ho4, ho5, ho6, univDecPinsAux_of_cw nPins bs16 bs17 pins hp, hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Exact byte length of baked-in `.rodata` `mv_kissat` (`2018` bytes). -/
theorem mv_kissat_length_eq : mv_kissat.length = 2018 := by
  have hL1 : (sfNatLimbsAux 64 kissatUnsatProgNat).length = 22 := by
    unfold kissatUnsatProgNat
    exact sfNatLimbsAux_encodeBytes_len (k := 21) (by rw [kissatUnsatProgBytes_length]) (by decide)
  have hL2 : (sfNatLimbsAux 64 kissatFuelNat).length = 2 := by
    unfold kissatFuelNat
    exact sfNatLimbsAux_encodeBytes_len (k := 1) (by rw [kissatFuelBytes_length]) (by decide)
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hS8 : ∀ xs : List Nat, (xs.map fun _ => 8).sum = xs.length * 8 := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  unfold mv_kissat kwEncLkmvBlob
  generalize h1 : kissatUnsatProgNat = pN at hL1 ⊢
  generalize h2 : kissatFuelNat = fN at hL2 ⊢
  simp only [kwBaseNames, kwBaseLevels, kwBaseExprs, mvKissatPins, kwEncExpr,
    sfEncName, sfEncLevel, sfEncExpr, sfEncPin, sfEncCval, sfPstr, sfPidxList,
    List.length_append, List.length_flatMap, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, h8, h32, h64, hS8, hL1, hL2]
  clear h1 h2 hL1 hL2 h8 h32 h64 hS8 pN fN
  decide

private def exprBvarOkB : LkExpr → Bool
  | .bvar bv => decide (bv < lkExprMaxBvr)
  | _ => true

private theorem sfEvalExprsRev_one_len_v2 (ns : List LkName) (ls : List LkLevel)
    (e : SfExprEnc) (len : Nat) (acc r : List LkExpr)
    (h : sfEvalExprsRev ns ls [e] len acc = some r) : r.length = acc.length + 1 := by
  cases e with
  | bvar _ => simp [sfEvalExprsRev] at h; subst h; rfl
  | sort li =>
    simp only [sfEvalExprsRev] at h
    rcases opt_bind_eq h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | const ni lvs =>
    simp only [sfEvalExprsRev] at h
    rcases opt_bind_eq h with ⟨_, _, h⟩
    by_cases hgt : lvs.length > 256
    · simp only [hgt, ↓reduceIte] at h; cases h
    · simp only [hgt, ↓reduceIte] at h
      rcases opt_bind_eq h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | app fi ai =>
    simp only [sfEvalExprsRev] at h
    rcases opt_bind_eq h with ⟨_, _, h⟩; rcases opt_bind_eq h with ⟨_, _, h⟩
    injection h with h; subst h; rfl
  | lam ni ti bi _ | forallE ni ti bi _ =>
    simp only [sfEvalExprsRev] at h
    rcases opt_bind_eq h with ⟨_, _, h⟩; rcases opt_bind_eq h with ⟨_, _, h⟩
    rcases opt_bind_eq h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | litNat _ | litNatBig _ => simp [sfEvalExprsRev] at h; subst h; rfl

private theorem kwEvalExprsAux_eq_rev_v2 (ns : List LkName) (ls : List LkLevel)
    (exprs : List KwExprEnc) (acc : List LkExpr) :
    kwEvalExprsAux (Array.mk ns) (Array.mk ls) exprs (Array.mk acc) =
      (kwEvalExprsRev ns ls exprs acc.length acc.reverse).map (fun r => Array.mk r.reverse) := by
  induction exprs generalizing acc with
  | nil => simp [kwEvalExprsAux, kwEvalExprsRev]
  | cons ex rest ih =>
    cases ex with
    | base e =>
      simp only [kwEvalExprsAux, kwEvalExprsRev, sfEvalExprsAux_eq_rev]
      cases h1 : sfEvalExprsRev ns ls [e] acc.length acc.reverse with
      | none => rfl
      | some r1 =>
        simp only [Option.map_some]
        have hlen : r1.reverse.length = acc.length + 1 := by
          rw [List.length_reverse, sfEvalExprsRev_one_len_v2 ns ls e acc.length acc.reverse r1 h1,
            List.length_reverse]
        change kwEvalExprsAux _ _ _ _ = _
        rw [ih r1.reverse, hlen, List.reverse_reverse]
        rfl
    | litStr s =>
      simp only [kwEvalExprsAux, kwEvalExprsRev, sf_arr_push_mk]
      have h := ih (acc ++ [.lit (.strVal s.toUTF8.data.toList)])
      simpa [List.reverse_append] using h

private theorem exprBvarOkB_imp {e : LkExpr} (h : exprBvarOkB e = true) :
    ∀ bv, e = .bvar bv → bv < lkExprMaxBvr := by
  intro bv he; subst he; exact of_decide_eq_true h

/-- Exact `univDecodeModeVBlobPure` specification for baked-in `.rodata` `mv_kissat` (`2018` B):
succeeds with exact `evalWpName = evalNativeBinRc`, `csHead = .const NativeBinWp []`, `12` pins
containing `ByteArray.mk`, omitting `fakeNativeBinRc`, and satisfying `SfModeVBlobSafeMeta`! -/
theorem univDecodeModeVBlobPure_mv_kissat :
    ∃ mvM : UnivModeVBlob,
      univDecodeModeVBlobPure mv_kissat = some mvM ∧
      mvM.rslWpName = none ∧
      mvM.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
      mvM.resOkHead = none ∧
      mvM.prodMkHead = none ∧
      mvM.csWithinHead = none ∧
      mvM.csHead = some (.const (lkStrName1 "NativeBinWp") []) ∧
      mvM.pins.length = 12 ∧
      mvM.pins.map UnivPinSpec.name =
        [ lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"
        , lkStrName1 "String", lkStrName2 "String" "mk", lkStrName1 "UInt64"
        , lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk", lkStrName1 "NativeBinWp"
        , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
        , lkStrName1 "bvSolveRc" ] ∧
      (∃ pin ∈ mvM.pins, pin.name = lkStrName2 "ByteArray" "mk") ∧
      mvM.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true ∧
      SfModeVBlobSafeMeta mvM := by
  have hLen : mv_kissat.length ≤ 16777216 := by rw [mv_kissat_length_eq]; decide
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hB0 : kissatUnsatProgNat < (2 ^ 64) ^ 64 := encodeBytes_lt_pow64_64_v2 hU
  have hB1 : kissatFuelNat < (2 ^ 64) ^ 64 := encodeBytes_lt_pow64_64_v2 (by decide)
  have hExOk : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 20).all kwExprEncOkB = true := by
    generalize h1 : kissatUnsatProgNat = pN at hB0 ⊢
    generalize h2 : kissatFuelNat = fN at hB1 ⊢
    simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
      decide_eq_true hB0, decide_eq_true hB1]
    decide
  have hNmOk : (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").all sfNameEncOkB = true := by
    simp only [kwBaseNames, List.all_cons, List.all_nil, sfNameEncOkB, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    decide
  have hDec : decodeLkmvBlob mv_kissat = kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok")
      kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins } := by
    unfold mv_kissat at hLen ⊢
    exact decodeLkmvBlob_kwEncLkmvBlob _ _ _ _
      hNmOk (by decide) hExOk
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide)
      ⟨by decide, by decide, by simp [kwBaseExprs], by decide, by decide, hLen⟩
  have hEv : ∃ blob, kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok")
      kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins } = some blob ∧
      blob.rslWpName = none ∧
      blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
      blob.resOkHead = none ∧
      blob.prodMkHead = none ∧
      blob.csWithinHead = none ∧
      blob.csHead = some (.const (lkStrName1 "NativeBinWp") []) ∧
      blob.pins.map LkSfPinSpec.name =
        [ lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"
        , lkStrName1 "String", lkStrName2 "String" "mk", lkStrName1 "UInt64"
        , lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk", lkStrName1 "NativeBinWp"
        , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
        , lkStrName1 "bvSolveRc" ] := by
    generalize kissatUnsatProgNat = pN
    generalize kissatFuelNat = fN
    unfold kwEvalLkmv
    have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length > 65536 ||
        kwBaseLevels.length > 65536 ||
        (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 20 20).length > 65536 ||
        mvKissatPins.length == 0 || mvKissatPins.length > 256) = false := by
      simp [kwBaseNames, kwBaseLevels, kwBaseExprs, mvKissatPins]
    have hNmEv : sfEvalNamesAux (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") #[] =
        some #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
              , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
              , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
              , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
              , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
              , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_ok", lkStrName1 "a"
              , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
              , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α" ] := by
      simp only [kwBaseNames, sfEvalNamesAux, lkStrName1, lkStrName2,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
      rfl
    simp only [hG, Bool.false_eq_true, ↓reduceIte, hNmEv, bind, Option.bind]
    rw [show sfEvalLevelsAux _ kwBaseLevels #[] =
      some #[.zero, .succ .zero, .param (lkStrName1 "u")] from rfl]
    dsimp only [Option.bind]
    rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, kwEvalExprsAux_eq_rev_v2]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hEv with ⟨blob, hblob, hrsl, hev, hro, hpm, hcw, hcs, hnames⟩
  have hdec := hDec.trans hblob
  have hKwDecExprs : ∀ (ns : Array LkName) (ls : Array LkLevel) (es : List KwExprEnc),
      es.all kwExprEncOkB = true → ∀ (acc : Array LkExpr) (r : List UInt8),
        ConcreteWitnesses.sfDecExprsAux ns ls es.length acc (es.flatMap kwEncExpr ++ r) =
          (kwEvalExprsAux ns ls es acc).map fun res => (res, r) := by
    intro ns ls es; induction es with
    | nil => intro _ acc r; rfl
    | cons e es ih =>
      intro hok acc r
      simp only [List.all_cons, Bool.and_eq_true] at hok
      cases e with
      | base eb =>
        have h1 : ConcreteWitnesses.sfDecExprsAux ns ls 1 acc
              (sfEncExpr eb ++ (es.flatMap kwEncExpr ++ r)) =
            (sfEvalExprsAux ns ls [eb] acc).map fun a1 => (a1, es.flatMap kwEncExpr ++ r) := by
          have := sfDecExprsAux_enc ns ls [eb] (fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx
            have hok1 : sfExprEncOkB x = true := hok.1
            cases x with
            | bvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | litNat _ | litNatBig _ =>
              simpa [sfExprEncOkB] using hok1
            | const _ _ =>
              simp only [sfExprEncOkB, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true] at hok1
              exact ⟨hok1.1.1, hok1.1.2, hok1.2⟩) acc (es.flatMap kwEncExpr ++ r)
          simpa using this
        unfold ConcreteWitnesses.sfDecExprsAux at h1
        have hstep : ConcreteWitnesses.sfDecExprsAux ns ls (es.length + 1) acc
            (sfEncExpr eb ++ es.flatMap kwEncExpr ++ r) =
            (ConcreteWitnesses.sfDecExprOne ns ls acc
              (sfEncExpr eb ++ (es.flatMap kwEncExpr ++ r))).bind fun p =>
                ConcreteWitnesses.sfDecExprsAux ns ls es.length (acc.push p.1) p.2 := by
          simp only [List.append_assoc, ConcreteWitnesses.sfDecExprsAux, bind]
        rw [show (KwExprEnc.base eb :: es).length = es.length + 1 from rfl,
          List.flatMap_cons, kwEncExpr, hstep]
        cases hd : ConcreteWitnesses.sfDecExprOne ns ls acc
            (sfEncExpr eb ++ (es.flatMap kwEncExpr ++ r)) with
        | none =>
          rw [hd] at h1; dsimp only [bind, Option.bind] at h1
          cases hev1 : sfEvalExprsAux ns ls [eb] acc with
          | none => simp [kwEvalExprsAux, hev1]
          | some _ => rw [hev1] at h1; cases h1
        | some p =>
          rw [hd] at h1; simp only [bind, Option.bind, ConcreteWitnesses.sfDecExprsAux] at h1
          cases hev1 : sfEvalExprsAux ns ls [eb] acc with
          | none => rw [hev1] at h1; cases h1
          | some a1 =>
            rw [hev1] at h1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨ha1, hrem⟩
            simp only [Option.bind, kwEvalExprsAux, hev1, bind]
            rw [ha1, hrem]
            exact ih hok.2 a1 r
      | litStr s =>
        have hsLe : s.toUTF8.data.toList.length ≤ 65536 := of_decide_eq_true hok.1
        have hs : s.toUTF8.data.toList.length < 2 ^ 32 := by omega
        have hng : ¬ (s.toUTF8.data.toList.length > 65536) := by omega
        simp only [List.length_cons, List.flatMap_cons, List.append_assoc, kwEncExpr,
          ConcreteWitnesses.sfDecExprsAux, ConcreteWitnesses.sfDecExprOne, sfDecU8_pu8,
          bind, Option.bind,
          show (10 % 256 == 0) = false from rfl, show (10 % 256 == 3) = false from rfl,
          show (10 % 256 == 4) = false from rfl, show (10 % 256 == 5) = false from rfl,
          show (10 % 256 == 6 || 10 % 256 == 7) = false from rfl,
          show (10 % 256 == 8) = false from rfl, show (10 % 256 == 9) = false from rfl,
          show (10 % 256 == 10) = true from rfl, Bool.false_eq_true, ↓reduceIte,
          sfDecString_pstr s hs, hng, kwEvalExprsAux]
        exact ih hok.2 _ r
  have hu : univDecodeModeVBlobPure mv_kissat = some
      { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
      , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
      , csWithinHead := blob.csWithinHead, csHead := blob.csHead
      , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ } := by
    refine univDecodeModeVBlobPure_of_decodeLkmvBlob hdec fun
        tl bs1 magic bs2 nN bs3 nL bs4 nE bs5 nP bs6 rsv bs7 ns bs8 ls bs9 es bs10
        h0 h1 h2 h3 h4 h5 h6 hn hl he => ?_
    unfold mv_kissat kwEncLkmvBlob at h0
    have hBodyLt : (sfPu32 lkMvMagic ++
        sfPu32 (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length ++
        sfPu32 kwBaseLevels.length ++
        sfPu32 (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
          kissatWorkCap 20 20).length ++
        sfPu32 mvKissatPins.length ++ sfPu32 0 ++
        (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").flatMap sfEncName ++
        kwBaseLevels.flatMap sfEncLevel ++
        (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
          kissatWorkCap 20 20).flatMap kwEncExpr ++
        sfPu32 lkSfNoIdx ++ sfPu32 14 ++ sfPu32 lkSfNoIdx ++ sfPu32 lkSfNoIdx ++
        sfPu32 lkSfNoIdx ++ sfPu32 28 ++ mvKissatPins.flatMap sfEncPin).length + 8 < 2 ^ 64 := by
      have hmv := mv_kissat_length_eq
      unfold mv_kissat kwEncLkmvBlob at hmv; dsimp only at hmv
      have h8 : ∀ n, (sfPu64 n).length = 8 := fun _ => rfl
      rw [List.length_append, h8] at hmv; omega
    rw [sfDecU64_pu64 _ hBodyLt] at h0
    injection h0 with h0; injection h0 with _ hbs1; subst hbs1
    simp only [List.append_assoc, sfDecU32_pu32 lkMvMagic (by decide),
      Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩
    simp only [sfDecU32_pu32 (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length (by decide),
      Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
    simp only [sfDecU32_pu32 kwBaseLevels.length (by decide),
      Option.some.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, rfl⟩
    simp only [sfDecU32_pu32 (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 20).length (by simp [kwBaseExprs]),
      Option.some.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨rfl, rfl⟩
    simp only [sfDecU32_pu32 mvKissatPins.length (by decide),
      Option.some.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl⟩
    simp only [sfDecU32_pu32 0 (by decide),
      Option.some.injEq, Prod.mk.injEq] at h6; rcases h6 with ⟨_, rfl⟩
    have hNmOkAll : ∀ nm ∈ kwBaseNames "mk_bv_unsat" "kissat_unsat_ok",
        match nm with
        | .anon => True
        | .str pre s => pre < 2 ^ 32 ∧ s.toUTF8.data.toList.length < 2 ^ 32
        | .num pre n => pre < 2 ^ 32 ∧ n < 2 ^ 64 := by
      intro nm hnm; have h := List.all_eq_true.mp hNmOk nm hnm
      cases nm <;> simp [sfNameEncOkB] at h ⊢ <;> omega
    rw [sfDecNamesAux_enc _ hNmOkAll #[]] at hn
    have hNmEv0 : sfEvalNamesAux (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") #[] =
        some #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
              , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
              , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
              , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
              , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
              , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_ok", lkStrName1 "a"
              , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
              , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α" ] := by
      simp only [kwBaseNames, sfEvalNamesAux, lkStrName1, lkStrName2,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; rfl
    rw [hNmEv0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
    rcases hn with ⟨rfl, rfl⟩
    have hLvOkAll : ∀ lv ∈ kwBaseLevels,
        match lv with
        | .zero => True | .succ u => u < 2 ^ 32 | .param ni => ni < 2 ^ 32 := by
      intro lv hlv; simp [kwBaseLevels] at hlv; rcases hlv with rfl | rfl | rfl <;> decide
    rw [sfDecLevelsAux_enc _ _ hLvOkAll #[]] at hl
    rw [show sfEvalLevelsAux _ kwBaseLevels #[] =
      some #[.zero, .succ .zero, .param (lkStrName1 "u")] from rfl,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl⟩
    rw [hKwDecExprs _ _ _ hExOk #[]] at he
    have hExEv : ∀ pN fN : Nat,
        ∀ resE, kwEvalExprsAux
          #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
           , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
           , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
           , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
           , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
           , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_ok", lkStrName1 "a"
           , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
           , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α" ]
          #[.zero, .succ .zero, .param (lkStrName1 "u")]
          (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 20 20) #[] = some resE →
        ∀ e ∈ resE.toList, ∀ bv, e = .bvar bv → bv < lkExprMaxBvr := by
      intro pN fN resE hres
      rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, kwEvalExprsAux_eq_rev_v2] at hres
      rcases Option.map_eq_some_iff.mp hres with ⟨rev, hrev, rfl⟩
      dsimp only [List.length_nil, List.reverse_nil] at hrev
      have hrevEq : rev = (kwEvalExprsRev
          [ LkName.anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
          , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
          , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
          , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
          , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
          , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_ok", lkStrName1 "a"
          , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
          , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α" ]
          [.zero, .succ .zero, .param (lkStrName1 "u")]
          (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 20 20) 0 []).getD [] := by
        rw [hrev]; rfl
      have hall : rev.all exprBvarOkB = true := by rw [hrevEq]; rfl
      intro e he
      exact exprBvarOkB_imp (List.all_eq_true.mp hall e (by simpa using he))
    cases hEvE : kwEvalExprsAux _ _
        (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
          kissatWorkCap 20 20) #[] with
    | none => rw [hEvE] at he; cases he
    | some resE =>
      rw [hEvE, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, _⟩
      exact ⟨by decide, hExEv kissatUnsatProgNat kissatFuelNat resE hEvE⟩
  obtain ⟨blob2, hdec2, _, _, _, _, hnofake2⟩ := mv_kissat_decode_ok
  have hbeq : blob = blob2 := Option.some.inj (hdec.symm.trans hdec2)
  subst hbeq
  refine ⟨_, hu, hrsl, hev, hro, hpm, hcw, hcs, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg List.length hnames; simpa using this
  · simpa [List.map_map, Function.comp_def] using hnames
  · have hmem : lkStrName2 "ByteArray" "mk" ∈ blob.pins.map LkSfPinSpec.name := by
      rw [hnames]; simp
    rcases List.mem_map.mp hmem with ⟨pin, hpin, hnm⟩
    exact ⟨⟨pin.name, pin.expected, pin.pinKind⟩, List.mem_map.mpr ⟨pin, hpin, rfl⟩, hnm⟩
  · simpa [List.all_map] using hnofake2
  · refine ⟨(fun nm h => by rw [hrsl] at h; cases h),
      (fun nm h => by rw [hev] at h; injection h with h; subst h; decide),
      (fun e h => by rw [hro] at h; cases h),
      (fun e h => by rw [hpm] at h; cases h)⟩

/-! ## 4. Framed-RO `lk_sf_decode_mode_v_blob` on Baked-In `.rodata` `mv_kissat` &
`SfNativeBinRootedCtxInv` (`[bvSolveVerifiedBin]`) -/

/-- Dual-source (mutable heap OR `.rodata`) WP spec for `lk_sf_decode_mode_v_blob` under `ro`.
Matches `NativeBinMulti.fnSpecRo_of_fnSpec_framed` losslessly so a single L1 compiled spec
serves BOTH caller-supplied `trusted_mv_ptr` (`lk_sf_v2_check_arena_native`) AND baked-in
`.rodata` `lk_sf_v2_builtin_mv_bytes` (`lk_sf_v2_check_single_file_std3`). -/
@[expose] def univDecodeModeVBlobRoSpec (ro : RoState) (M : DecodeModel) :
    Spec [i64, i64, i64] [i32] :=
  fun (rt, mvPtr, outMv, ()) m Q X =>
    univDecodeModeVBlobSpec M (rt, mvPtr, outMv, ()) m Q X ∨
    (rt ≠ 0#64 ∧ mvPtr ≠ 0#64 ∧ outMv ≠ 0#64 ∧ m.inter ro.mem = ∅ ∧
      ∃ (bs : List UInt8) (st : M.St) (roots : Bag) (mvPad : BitVec 32)
        (Rmut Rro : Mem 64 → Prop),
        8 ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
        (∀ totalLen rest, univDecU64 bs = some (totalLen, rest) →
          32 ≤ totalLen → totalLen ≤ 16777216 → totalLen ≤ bs.length) ∧
        (bytes mvPtr bs ⋆ Rro) ro.mem ∧
        (M.inv rt st roots ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m ∧
        (∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
          rc ≠ 0#32 → M.PreservesRoots st st' roots →
          (M.inv rt st' (bagAdd extra roots) ⋆
            sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
          Q (rc, ()) m') ∧
        (∀ (st' : M.St) (extra : Bag) (rsl ev roH pm cw cs pins np : BitVec 64)
          (pes : List PinEntryTuple) (tokP : M.RawTok) (mvM : UnivModeVBlob) (m' : Mem 64),
          M.PreservesRoots st st' roots →
          univDecodeModeVBlobPure bs = some mvM →
          1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧ pes.length = np.toNat ∧
          M.rawLive st' pins (np.toNat * 32) tokP ∧
          ModeVBlobDen M st' rsl ev roH pm cw cs pes mvM →
          (M.inv rt st' (bagAdd extra (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
            (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
              (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                roots)))))))) ⋆
            sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
            univPinArrayMem pins pes ⋆ M.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) m' →
          Q (0#32, ()) m'))

theorem univDecodeModeVBlobRoSpec_mono (ro : RoState) (M : DecodeModel) :
    SfSpecMono (univDecodeModeVBlobRoSpec ro M) := by
  rintro ⟨rt, mp, om, ⟨⟩⟩ m Q1 Q2 X1 X2 h imp
  rcases h with hMut |
    ⟨h1, h2, h3, hd, bs, st, roots, mvPad, Rmut, Rro, h8, hf, htl, hro, hm, herr, hok⟩
  · exact Or.inl (univDecodeModeVBlobSpec_mono M _ m Q1 Q2 X1 X2 hMut imp)
  · exact Or.inr ⟨h1, h2, h3, hd, bs, st, roots, mvPad, Rmut, Rro, h8, hf, htl, hro, hm,
      fun rc st' ex m' a b c => imp _ _ (herr rc st' ex m' a b c),
      fun st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' a b c d =>
        imp _ _ (hok st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' a b c d)⟩

/-- Direct bridge from `univDecodeModeVBlobRoSpec ro M` on `m_mut` to `univDecodeModeVBlobSpec M`
on `m_mut.union ro.mem` (preserving `Eq ro.mem` verbatim), matching
`NativeBinMulti.fnSpecRo_of_fnSpec_framed`! -/
theorem univDecodeModeVBlobRoSpec_to_framed (ro : RoState) (M : DecodeModel) :
    ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ →
      univDecodeModeVBlobRoSpec ro M args m_mut Q X →
      univDecodeModeVBlobSpec M args (m_mut.union ro.mem)
        (fun rets m' => (Q rets ⋆ Eq ro.mem) m') (fun _ _ _ _ => False) := by
  rintro ⟨rt, mvPtr, outMv, ⟨⟩⟩ m_mut Q X hdisj h
  rcases h with
    ⟨h1, h2, h3, bs, st, roots, mvPad, R, h8, hfit, htl, hm, herr, hok⟩ |
    ⟨h1, h2, h3, _, bs, st, roots, mvPad, Rmut, Rro, h8, hfit, htl, hro, hm, herr, hok⟩
  · refine ⟨h1, h2, h3, bs, st, roots, mvPad, R ⋆ Eq ro.mem, h8, hfit, htl, ?_, ?_, ?_⟩
    · have hu : ((M.inv rt st roots ⋆ bytes mvPtr bs ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ R) ⋆
          Eq ro.mem) (m_mut.union ro.mem) :=
        sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, hm, rfl⟩
      framecalc using hu
    · intro rc st' ex m' hrc hpr hm'
      have hs : ((M.inv rt st' (bagAdd ex roots) ⋆ bytes mvPtr bs ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ R) ⋆
          Eq ro.mem) m' := by framecalc using hm'
      rcases sep_iff.mp hs with ⟨m1, m2, hu, hd, h1m, h2m⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd, herr rc st' ex m1 hrc hpr h1m, h2m⟩
    · intro st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' hpr hdec hmeta hm'
      have hs : ((M.inv rt st' (bagAdd ex (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
          (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
            (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
              roots)))))))) ⋆
          bytes mvPtr bs ⋆
          sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
          univPinArrayMem pins pes ⋆ M.rawSlack pins (np.toNat * 32) tokP ⋆ R) ⋆
          Eq ro.mem) m' := by framecalc using hm'
      rcases sep_iff.mp hs with ⟨m1, m2, hu, hd, h1m, h2m⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd,
        hok st' ex rsl ev roH pm cw cs pins np pes tokP mvM m1 hpr hdec hmeta h1m, h2m⟩
  · rcases sep_iff.mp hro with ⟨mBs, mRoRest, huRo, hdRo, hBsEq, _⟩
    have hRoEq : Eq ro.mem = (bytes mvPtr bs ⋆ Eq mRoRest) := by
      funext mX; apply propext; constructor
      · rintro rfl; exact sep_iff.mpr ⟨mBs, mRoRest, huRo, hdRo, hBsEq, rfl⟩
      · intro hX
        rcases sep_iff.mp hX with ⟨m1, m2, huX, _, h1X, h2X⟩
        have h1e : m1 = mBs := h1X.symm.trans hBsEq
        subst h1e; subst h2X; exact huRo.symm.trans huX
    refine ⟨h1, h2, h3, bs, st, roots, mvPad, Rmut ⋆ Eq mRoRest, h8, hfit, htl, ?_, ?_, ?_⟩
    · have hu : ((M.inv rt st roots ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) ⋆
          (bytes mvPtr bs ⋆ Eq mRoRest)) (m_mut.union ro.mem) :=
        sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, hm, hRoEq ▸ rfl⟩
      framecalc using hu
    · intro rc st' ex m' hrc hpr hm'
      have hs : ((M.inv rt st' (bagAdd ex roots) ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) ⋆
          (bytes mvPtr bs ⋆ Eq mRoRest)) m' := by framecalc using hm'
      rw [← hRoEq] at hs
      rcases sep_iff.mp hs with ⟨m1, m2, hu, hd, h1m, h2m⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd, herr rc st' ex m1 hrc hpr h1m, h2m⟩
    · intro st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' hpr hdec hmeta hm'
      have hs : ((M.inv rt st' (bagAdd ex (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
          (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
            (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
              roots)))))))) ⋆
          sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
          univPinArrayMem pins pes ⋆ M.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) ⋆
          (bytes mvPtr bs ⋆ Eq mRoRest)) m' := by framecalc using hm'
      rw [← hRoEq] at hs
      rcases sep_iff.mp hs with ⟨m1, m2, hu, hd, h1m, h2m⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd,
        hok st' ex rsl ev roH pm cw cs pins np pes tokP mvM m1 hpr hdec hmeta h1m, h2m⟩

/-- Exact `Target.FnSpecRo` lifter for `lk_sf_decode_mode_v_blob`: lifts any machine-level
`T.FnSpec` for `univDecodeModeVBlobSpec lkDecodeModel` into `T.FnSpecRo` for dual-source
`univDecodeModeVBlobRoSpec ro lkDecodeModel`! -/
theorem fnSpecRo_decode_mode_v_blob_of_fnSpec {T : Target} {h : T.mach.Host} {ro : RoState}
    {n : Nat}
    (hf : T.FnSpec h "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel) n 0) :
    T.FnSpecRo h ro "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobRoSpec ro lkDecodeModel) n 0 :=
  fnSpecRo_of_fnSpec_framed hf (univDecodeModeVBlobRoSpec_to_framed ro lkDecodeModel)

/-- **Exact Compiled `lk_sf_decode_mode_v_blob` WP on Baked-In `.rodata` `mv_kissat` (`2018` B):**
executes live compiled `lk_sf_decode_mode_v_blob.body` in `lkDecodeBridgeEnv` reading `mv_kissat`
directly from immutable `.rodata` (`lk_sf_v2_builtin_mv_bytes`), preserving `Eq ro.mem`, with
`XPost := False` and `0` leaks, and producing the verified `mv_kissat` `ModeVBlobDen`,
`SfModeVRootsIn`, `"ByteArray.mk"` pin handle, and `SfModeVBlobSafeMeta`! -/
theorem lk_sf_decode_mode_v_blob_builtin_mv_ro_wp
    {ro : RoState} {ds : List RodataDef} {R0 Rmut : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
    {m : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : m.inter ro.mem = ∅)
    (hsub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mv_kissat, d ∈ ds)
    (hro : (rodataMemAt ro.addr ro.codeAddr ds ⋆ R0) ro.mem)
    (haMv : ro.addr "lk_sf_v2_builtin_mv_bytes" = some pMv)
    (hm : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : DecodeSt) (extra : Bag) (ev cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (mvM : UnivModeVBlob)
      (m' : Mem 64),
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure mv_kissat = some mvM →
      np = 12#64 ∧ pins ≠ 0#64 ∧ pes.length = 12 ∧
      lkDecodeModel.rawLive st' pins (12 * 32) tokP ∧
      ev ≠ 0#64 ∧ lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
      cs ≠ 0#64 ∧ lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
      (∃ pe ∈ pes, pe.1 ≠ 0#64 ∧ lkDecodeModel.den st' pe.1 (.name (lkStrName2 "ByteArray" "mk"))) ∧
      ModeVBlobDen lkDecodeModel st' 0#64 ev 0#64 0#64 0#64 cs pes mvM ∧
      SfModeVRootsIn 0#64 ev 0#64 0#64 0#64 cs pes roots' ∧
      SfModeVBlobSafeMeta mvM ∧
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv 0#64 ev 0#64 0#64 0#64 cs pins 12#64 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (12 * 32) tokP ⋆ Rmut) m' →
      Q (0#32, ()) m') :
    Func.wp lkDecodeBridgeEnv lk_sf_decode_mode_v_blob.body (rt, pMv, outMv, ())
      (m.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m') (fun _ _ _ _ => False) := by
  have hneMv : mv_kissat.isEmpty = false :=
    (fun (n : Nat) (rest : List UInt8) => (rfl : (sfPu64 n ++ rest).isEmpty = false)) _ _
  obtain ⟨pMv', _, Rmv, _, haMv', _, hmMv, _, _⟩ := rodataMemAt_extract_builtinMv hneMv hsub hro
  have hpEq : pMv' = pMv := Option.some.inj (haMv'.symm.trans haMv)
  subst hpEq
  have h8 : 8 ≤ mv_kissat.length := by rw [mv_kissat_length_eq]; decide
  have hfit : mv_kissat.length < 2 ^ 64 := by rw [mv_kissat_length_eq]; decide
  have htl := (sfModeVBlobHeaderSafe_sound sfModeVBlobHeaderSafe_mv_kissat).2
  obtain ⟨mvK, hdecK, hrslK, hevK, hroK, hpmK, hcwK, hcsK, hplenK, _, hBaK, _, hMetaK⟩ :=
    univDecodeModeVBlobPure_mv_kissat
  apply lk_sf_decode_mode_v_blob_live_wp
  refine univDecodeModeVBlobRoSpec_to_framed ro lkDecodeModel _ m Q (fun _ _ _ _ => False) hdisj
    (Or.inr ⟨hrt, hpMv, hout, hdisj, mv_kissat, st, roots, mvPad, Rmut, Rmv,
      h8, hfit, htl, hmMv, hm, hErr, ?_⟩)
  intro st' extra rsl ev roH pm cw cs pins np pes tokP mvM m' hpr hdec hmeta hm'
  have hmvEq : mvM = mvK := Option.some.inj (hdec.symm.trans hdecK)
  subst mvM
  rcases hmeta with ⟨_, _, hpinsNe, hpesLen, hrawL, hDen⟩
  have hrsl0 : rsl = 0#64 := by have h := hDen.1; rw [hrslK] at h; exact h
  have hro0 : roH = 0#64 := by have h := hDen.2.2.1; rw [hroK] at h; exact h
  have hpm0 : pm = 0#64 := by have h := hDen.2.2.2.1; rw [hpmK] at h; exact h
  have hcw0 : cw = 0#64 := by have h := hDen.2.2.2.2.1; rw [hcwK] at h; exact h
  have ⟨hevNe, hevDen⟩ :
      ev ≠ 0#64 ∧ lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) := by
    have h := hDen.2.1; rw [hevK] at h; exact h
  have ⟨hcsNe, hcsDen⟩ :
      cs ≠ 0#64 ∧ lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) := by
    have h := hDen.2.2.2.2.2.1; rw [hcsK] at h; exact h
  subst hrsl0; subst hro0; subst hpm0; subst hcw0
  have hPins := hDen.2.2.2.2.2.2
  have hpes12 : pes.length = 12 := hPins.1.trans hplenK
  have hnp12 : np = 12#64 := BitVec.eq_of_toNat_eq (by simpa using hpesLen.symm.trans hpes12)
  subst hnp12
  have hBaPin : ∃ pe ∈ pes,
      pe.1 ≠ 0#64 ∧ lkDecodeModel.den st' pe.1 (.name (lkStrName2 "ByteArray" "mk")) := by
    rcases hBaK with ⟨pin, hpinMem, hpinNm⟩
    rcases List.mem_iff_getElem.mp hpinMem with ⟨i, hi, rfl⟩
    have hiP : i < pes.length := hPins.1.symm ▸ hi
    have hPi := hPins.2 i hiP hi
    exact ⟨pes[i]'hiP, List.getElem_mem hiP, hPi.1, hpinNm ▸ hPi.2.2.2.2.1⟩
  have hRootsEq :
      bagAdd extra (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt ev)
        (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
          (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) roots))))))) =
      bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots) := by
    funext q; simp only [sfModeVRootsBag, bagAdd, bagOfOpt, ite_true]; omega
  have hRootsIn : SfModeVRootsIn 0#64 ev 0#64 0#64 0#64 cs pes
      (bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots)) := by
    intro q _; simp only [bagAdd]; omega
  rw [hRootsEq] at hm'
  exact hOk st' extra ev cs pins 12#64 pes tokP mvK m' hpr hdecK
    ⟨rfl, hpinsNe, hpes12, hrawL, hevNe, hevDen, hcsNe, hcsDen, hBaPin, hDen,
      hRootsIn, hMetaK, hm'⟩

/-- **Exact `SfNativeBinRootedCtxInv` (`[bvSolveVerifiedBin]`) Builder from Decoded `mv_kissat`:**
assembles the concrete `SfNativeBinRootedCtxInv` over `[bvSolveVerifiedBin]` directly from the
decoded baked-in `mv_kissat` (`ModeVBlobDen`, `SfModeVRootsIn`, `cs` denoting ground
`.const "NativeBinWp" []`), `.data.rel.ro` `SfNativeBinTableMem`, initialized `mvTc`, `trBuf`,
and 1-element `singH` array `[cs]`! -/
theorem sfNativeBinRootedCtxInv_of_builtin_mv_decode
    {ro : RoState} {rt cbCtx blk pins tbl trBuf singH ev cs mvEnv mrd fl rsv : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {roots : Bag} {st : DecodeSt}
    {mvTc : LkDecodeTcStateData} {trWords : List (BitVec 64)} {m : Mem 64}
    (hblk : blk ≠ 0#64) (hpins : pins ≠ 0#64) (htbl : tbl ≠ 0#64)
    (htr : trBuf ≠ 0#64) (hsing : singH ≠ 0#64) (hcs : cs ≠ 0#64)
    (hpes : pes.length = 12)
    (hDen : ModeVBlobDen lkDecodeModel st 0#64 ev 0#64 0#64 0#64 cs pes mvM)
    (hCsDen : lkDecodeModel.den st cs (.expr (.const (lkStrName1 "NativeBinWp") [])))
    (hRootsIn : SfModeVRootsIn 0#64 ev 0#64 0#64 0#64 cs pes roots)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc)
    (hTrLen : trWords.length = 8)
    (hm : (mvTc.mem st blk rt 0#64 mvEnv ⋆
      lkSfNativeBinCtxMem cbCtx blk pins 12#64 tbl 1#64 trBuf singH cs cs cs mrd fl rsv ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 trBuf trWords ⋆ array64 singH [cs] ⋆
      univPinArrayMem pins pes) m) :
    SfNativeBinRootedCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins 12#64 tbl trBuf singH
      cs cs cs pes mvM 0#64 ev 0#64 0#64 0#64 cs roots st mvTc.bag m := by
  have hCsRoot : 0 < roots cs := by
    apply hRootsIn cs
    unfold sfModeVRootsBag
    simp only [bagAdd, bagOfOpt, ite_eq_right hcs, bagSingle, ite_true]
    omega
  have hCsGrd : lkDataIsGround (LkExpr.const (lkStrName1 "NativeBinWp") []).data = true := by
    have h0 : ∀ h32 : BitVec 32,
        lkDataIsGround (lkExprMkData h32 0 0 false false false false) = true := by
      intro h32
      have hmk : lkExprMkData h32 0 0 false false false false = h32.setWidth 64 := by
        unfold lkExprMkData lkExprMkDataFlags lkExprFlagsWord; simp
      rw [hmk]; simp only [lkDataIsGround, beq_iff_eq]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
      by_cases hlt : i < 32
      · have hm : lkNonGroundMask.getLsbD i = false :=
          (by decide : ∀ j : Fin 32, lkNonGroundMask.getLsbD j.val = false) ⟨i, hlt⟩
        rw [hm, Bool.and_false]
      · have hge : h32.getLsbD i = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le h32.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hge, Bool.and_false, Bool.false_and]
    exact h0 _
  refine ⟨hblk, hpins, by decide, by decide, hpes, htbl, by decide, by decide,
    htr, hsing, hcs, hcs, hcs, hDen,
    ⟨_, hCsDen, hCsGrd⟩, ⟨_, hCsDen⟩, hCsRoot, ⟨_, hCsDen⟩, hCsRoot,
    mvTc, mvEnv, mrd, fl, rsv, trWords, [cs], rfl, hMvTc, hTrLen, rfl, ?_, hm⟩
  intro i hi _
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  exact ⟨⟨_, hCsDen⟩, hCsRoot⟩

end

#assert_std3 lkSfV2NativeBinTablePtrRoSpec
#assert_std3 lkSfV2NativeBinTablePtrRoSpec_mono
#assert_std3 lk_sf_v2_native_bin_table_ptr_wpRo
#assert_std3 lk_sf_v2_native_bin_table_ptr_wpRoInd
#assert_std3 lkSfV2NativeBinTableCountRoSpec
#assert_std3 lkSfV2NativeBinTableCountRoSpec_mono
#assert_std3 lk_sf_v2_native_bin_table_count_wpRo
#assert_std3 lk_sf_v2_native_bin_table_count_wpRoInd
#assert_std3 lkSfV2BuiltinMvPtrRoSpec
#assert_std3 lkSfV2BuiltinMvPtrRoSpec_mono
#assert_std3 lk_sf_v2_builtin_mv_ptr_wpRo
#assert_std3 lk_sf_v2_builtin_mv_ptr_wpRoInd
#assert_std3 lkSfV2BuiltinMvLenRoSpec
#assert_std3 lkSfV2BuiltinMvLenRoSpec_mono
#assert_std3 lk_sf_v2_builtin_mv_len_wpRo
#assert_std3 lk_sf_v2_builtin_mv_len_wpRoInd
#assert_std3 rodataMemAt_extract_builtinMv
#assert_std3 rodataMemAt_extract_v2_count
#assert_std3 rodataMemAt_extract_v2_bvSolveTable
#assert_std3 univDecodeModeVBlobPure_of_decodeLkmvBlob
#assert_std3 mv_kissat_length_eq
#assert_std3 univDecodeModeVBlobPure_mv_kissat
#assert_std3 univDecodeModeVBlobRoSpec
#assert_std3 univDecodeModeVBlobRoSpec_mono
#assert_std3 univDecodeModeVBlobRoSpec_to_framed
#assert_std3 fnSpecRo_decode_mode_v_blob_of_fnSpec
#assert_std3 lk_sf_decode_mode_v_blob_builtin_mv_ro_wp
#assert_std3 sfNativeBinRootedCtxInv_of_builtin_mv_decode

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpRo

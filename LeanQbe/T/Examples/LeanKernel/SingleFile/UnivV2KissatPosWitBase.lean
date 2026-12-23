/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
public import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Kissat Positive Witness Base (`SingleFile/UnivV2KissatPosWitBase`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) foundations for the live V2 Kissat positive
non-vacuity capstone (`S2-G`):

1. **Exact `bs_kissat` Decoding & V2 Runtime Guard Mirrors (`depth ≤ 64`, `M = 0`, `<= std3`):**
   - Pure executable mirrors `v2NameDepthOk`, `v2ExprDepthNoMdata`, `v2CValDepthNoMdata`,
     `v2DeclDepthNoMdata`, `v2IsStdQuotName`, `v2CheckStd3DeclPure`, `v2DeclZeroCustomAxioms`,
     `v2DeclNoUnsafeOpaqueMutual` matching `KernelV2.lean` (`lk_sf_v2_decl_depth_no_mdata` &
     `lk_sf_v2_check_std3_decl`).
   - Proves `bs_kissat` decodes via both `decodeLksfStream` and `sfDecodeFilePure` to the exact
     `10` `LkDecl`s (`bs_kissat_decls`), ALL passing `v2DeclDepthNoMdata d 12 = true` (hence
     `depth ≤ 12 ≤ 64`, `M = 0`) and `v2CheckStd3DeclPure d = true` (`0` custom axioms, `0`
     unsafe/opaque/mutual), plus parity on `kissat10MkDecls`.
2. **Compiled C0 V2 `.rodata` Accessor WPs (`lk_sf_v2_builtin_mv_*` &
   `lk_sf_v2_native_bin_table_*`):**
   - Exact `Func.wpRoInd` proofs for `lk_sf_v2_builtin_mv_ptr`, `lk_sf_v2_builtin_mv_len`,
     `lk_sf_v2_native_bin_table_ptr`, and `lk_sf_v2_native_bin_table_count`.
3. **Baked-in `.rodata` `mv_kissat` (`2,018` B) + `"ByteArray.mk"` Pin + `V2SymMatchesBin`:**
   - Exact `mv_kissat` decode (`2,018` B, `12` pins including `"ByteArray.mk"`,
     `evalWpName = evalNativeBinRc`, `csHead = NativeBinWp`), exact `.rodata` packing
     (`mkLkSfV2BuiltinMvRodataDefs mv_kissat`), and
     `V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin`
     (fed into `UnivV2KissatPosWitNb5`'s positively-inhabited `V2Nb5EnvPinnedFaithfulB8`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitBase

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open TypeChecker.Spec
open Accel.Qbe3WpKernelSound Accel.Qbe3WpKernelWitness
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.ByteSemBridge
open SingleFile.ConcreteWitnesses SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.UnivDecodeSpec SingleFile.UnivSingleFileTopWp
open SingleFile.UnivKissatGEnvEnv SingleFile.UnivKissatGEnvTrEnv
open SingleFile.UnivKissat10ModeVStepsChain SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatPosWitBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure V2 Runtime Guard & `<= std3` Decl Mirrors on `bs_kissat` -/

/-- Exact pure mirror of `lk_sf_v2_name_depth_ok(nm, max_depth)` (`KernelV2.lean`). -/
@[expose] def v2NameDepthOk : LkName → Nat → Bool
  | .anonymous, _ => true
  | .str p _, maxDepth => if maxDepth == 0 then false else v2NameDepthOk p (maxDepth - 1)
  | .num p _, maxDepth => if maxDepth == 0 then false else v2NameDepthOk p (maxDepth - 1)

/-- Exact pure mirror of `lk_sf_v2_expr_depth_no_mdata(rt, e, max_depth)` (`KernelV2.lean`):
verifies `depth ≤ maxDepth`, ZERO `.mdata` (`M = 0`), and every embedded `LkName` has depth
`≤ maxDepth`. -/
@[expose] def v2ExprDepthNoMdataAux (nameMax : Nat) : LkExpr → Nat → Bool
  | .bvar _, _ => true
  | .sort _, _ => true
  | .lit _, _ => true
  | .const nm _, _ => v2NameDepthOk nm nameMax
  | .fvar nm, _ => v2NameDepthOk nm nameMax
  | .mvar nm, _ => v2NameDepthOk nm nameMax
  | .mdata _ _, _ => false
  | .app f a, rem =>
      if rem == 0 then false
      else v2ExprDepthNoMdataAux nameMax f (rem - 1) && v2ExprDepthNoMdataAux nameMax a (rem - 1)
  | .lam nm ty bd _, rem =>
      if rem == 0 then false
      else v2NameDepthOk nm nameMax &&
        v2ExprDepthNoMdataAux nameMax ty (rem - 1) && v2ExprDepthNoMdataAux nameMax bd (rem - 1)
  | .forallE nm ty bd _, rem =>
      if rem == 0 then false
      else v2NameDepthOk nm nameMax &&
        v2ExprDepthNoMdataAux nameMax ty (rem - 1) && v2ExprDepthNoMdataAux nameMax bd (rem - 1)
  | .letE nm ty val bd _, rem =>
      if rem == 0 then false
      else v2NameDepthOk nm nameMax &&
        v2ExprDepthNoMdataAux nameMax ty (rem - 1) &&
        v2ExprDepthNoMdataAux nameMax val (rem - 1) &&
        v2ExprDepthNoMdataAux nameMax bd (rem - 1)
  | .proj nm _ st, rem =>
      if rem == 0 then false
      else v2NameDepthOk nm nameMax && v2ExprDepthNoMdataAux nameMax st (rem - 1)

/-- Top-level mirror of `lk_sf_v2_expr_depth_no_mdata(rt, e, max_depth)`. -/
@[expose] def v2ExprDepthNoMdata (e : LkExpr) (maxDepth : Nat) : Bool :=
  v2ExprDepthNoMdataAux maxDepth e maxDepth

/-- Exact pure mirror of `lk_sf_v2_cval_depth_no_mdata(rt, cv, max_depth)`. -/
@[expose] def v2CValDepthNoMdata (cv : LkConstantVal) (maxDepth : Nat) : Bool :=
  v2NameDepthOk cv.name maxDepth &&
  cv.levelParams.all (fun lp => v2NameDepthOk lp maxDepth) &&
  v2ExprDepthNoMdata cv.type maxDepth

/-- Exact pure mirror of `lk_sf_v2_decl_depth_no_mdata(rt, decl, max_depth)`. -/
@[expose] def v2DeclDepthNoMdata (d : LkDecl) (maxDepth : Nat) : Bool :=
  if maxDepth == 0 then false
  else match d with
  | .quotDecl => true
  | .axDecl av => v2CValDepthNoMdata av.toConstantVal maxDepth
  | .defnDecl dv =>
      v2CValDepthNoMdata dv.toConstantVal maxDepth && v2ExprDepthNoMdata dv.value maxDepth
  | .thmDecl tv =>
      v2CValDepthNoMdata tv.toConstantVal maxDepth && v2ExprDepthNoMdata tv.value maxDepth
  | .opaqueDecl ov =>
      v2CValDepthNoMdata ov.toConstantVal maxDepth && v2ExprDepthNoMdata ov.value maxDepth
  | .mutualDefnDecl dvs =>
      dvs.all fun dv =>
        v2CValDepthNoMdata dv.toConstantVal maxDepth && v2ExprDepthNoMdata dv.value maxDepth
  | .inductDecl lps _ types _ =>
      lps.all (fun lp => v2NameDepthOk lp maxDepth) &&
      types.all fun it =>
        v2NameDepthOk it.name (maxDepth - 1) &&
        v2ExprDepthNoMdata it.type maxDepth &&
        it.ctors.all fun c =>
          v2NameDepthOk c.name maxDepth && v2ExprDepthNoMdata c.type maxDepth

/-- Exact byte-level mirror of `lk_sc_std_quot_tag(nm) != 0` (`Quot`, `Quot.mk`, `Quot.lift`,
`Quot.ind`). -/
@[expose] def v2IsStdQuotName (nm : LkName) : Bool :=
  match nm with
  | .str .anonymous bs => bs == "Quot".toUTF8.toList
  | .str (.str .anonymous bs1) bs2 =>
      bs1 == "Quot".toUTF8.toList &&
        (bs2 == "mk".toUTF8.toList || bs2 == "lift".toUTF8.toList ||
         bs2 == "ind".toUTF8.toList)
  | _ => false

/-- Exact pure mirror of `lk_sf_v2_check_std3_decl` (`KernelV2.lean`): allows safe non-quot
definitions, non-quot theorems, non-unsafe non-quot inductives (with non-quot ctors), and
rejects all custom axioms, `opaqueDecl`, `mutualDefnDecl`, unsafe defns/inducts, and `Quot*`
shadowing! -/
@[expose] def v2CheckStd3DeclPure : LkDecl → Bool
  | .defnDecl dv =>
      (dv.safety == .safeDef) && !v2IsStdQuotName dv.toConstantVal.name
  | .thmDecl tv => !v2IsStdQuotName tv.toConstantVal.name
  | .inductDecl _ _ types isUnsafe =>
      !isUnsafe && types.all fun it =>
        !v2IsStdQuotName it.name && it.ctors.all fun c => !v2IsStdQuotName c.name
  | .axDecl _ => false
  | .opaqueDecl _ => false
  | .mutualDefnDecl _ => false
  | .quotDecl => false

/-- Predicate certifying `0` axioms in a declaration (`lk_sf_v2_check_std3_decl` axiom-free). -/
@[expose] def v2DeclZeroCustomAxioms : LkDecl → Bool
  | .axDecl _ => false
  | _ => true

/-- Predicate certifying `0` unsafe, opaque, or mutual declarations. -/
@[expose] def v2DeclNoUnsafeOpaqueMutual : LkDecl → Bool
  | .defnDecl dv => dv.safety == .safeDef
  | .inductDecl _ _ types isUnsafe => !isUnsafe && types.length == 1
  | .thmDecl _ => true
  | .quotDecl => true
  | .axDecl av => !av.isUnsafe
  | .opaqueDecl _ => false
  | .mutualDefnDecl _ => false

private theorem v2_not_quot_str1 {s : String} (h : s ≠ "Quot") :
    v2IsStdQuotName (lkStrName1 s) = false := by
  unfold v2IsStdQuotName lkStrName1
  simp only [beq_eq_false_iff_ne]
  intro heq
  exact h (String.toUTF8_toList_inj heq)

private theorem v2_not_quot_str2 {s1 s2 : String} (h : s1 ≠ "Quot") :
    v2IsStdQuotName (lkStrName2 s1 s2) = false := by
  unfold v2IsStdQuotName lkStrName2 lkStrName1
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact Or.inl fun heq => h (String.toUTF8_toList_inj heq)

/-- **Exact `bs_kissat` Decoding & All-10-Decl V2 Guard + `<= std3` Safety Theorem (`<= std3`):**
`bs_kissat` decodes via both `decodeLksfStream` and `sfDecodeFilePure` to the exact `10`
declarations `bs_kissat_decls`, EVERY ONE of which passes `v2DeclDepthNoMdata d 12 = true`
(hence `v2DeclDepthNoMdata d 64 = true`, `M = 0`, depth `≤ 12 ≤ 64`),
`v2CheckStd3DeclPure d = true`, `v2DeclZeroCustomAxioms d = true`, and
`v2DeclNoUnsafeOpaqueMutual d = true`! -/
theorem bs_kissat_v2_decode_and_guards :
    decodeLksfStream bs_kissat = some bs_kissat_decls ∧
    sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
    bs_kissat_decls.length = 10 ∧
    (∀ d ∈ bs_kissat_decls,
      v2DeclDepthNoMdata d 12 = true ∧
      v2DeclDepthNoMdata d 64 = true ∧
      v2CheckStd3DeclPure d = true ∧
      v2DeclZeroCustomAxioms d = true ∧
      v2DeclNoUnsafeOpaqueMutual d = true) := by
  obtain ⟨hDec, _, hLen, _⟩ := bs_kissat_decode_ok
  have hSf : sfDecodeFilePure bs_kissat = some bs_kissat_decls := sfDecodeFilePure_bs_kissat.1
  refine ⟨hDec, hSf, hLen, fun d hd => ?_⟩
  unfold bs_kissat_decls at hd
  generalize kissatUnsatProgNat = b0 at hd
  generalize kissatFuelNat = b1 at hd
  generalize ("bv_solve_bytes_buf" : String) = sym at hd
  simp only [mkNativeBinDecls, mkNativeBinPreludeDecls, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "False") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "Nat") (by decide),
      v2_not_quot_str2 (s1 := "Nat") (s2 := "zero") (by decide),
      v2_not_quot_str2 (s1 := "Nat") (s2 := "succ") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "String") (by decide),
      v2_not_quot_str2 (s1 := "String") (s2 := "mk") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "UInt64") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "ByteArray") (by decide),
      v2_not_quot_str2 (s1 := "ByteArray") (s2 := "mk") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "Eq") (by decide),
      v2_not_quot_str2 (s1 := "Eq") (s2 := "refl") (by decide)]
  · refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp [v2DeclDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux, v2NameDepthOk,
        lkStrName1, lkStrName2]
    · simp [v2DeclDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux, v2NameDepthOk,
        lkStrName1, lkStrName2]
    · simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "NativeBinWp") (by decide),
        v2_not_quot_str2 (s1 := "NativeBinWp") (s2 := "mk_bv_unsat") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "evalNativeBinRc") (by decide)]
  · refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkStrName1]
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkStrName1]
    · simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "bvSolveRc") (by decide)]
  · refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkStrName1, lkStrName2]
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkStrName1, lkStrName2]
    · simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "kissat_unsat_ok") (by decide)]

/-- Parity V2 guard & `<= std3` theorem on `kissat10MkDecls stubRet claimRet` (`MR 105` 10-decl
stream). -/
theorem kissat10MkDecls_v2_guards (stubRet claimRet : Nat) :
    ∀ d ∈ kissat10MkDecls stubRet claimRet,
      v2DeclDepthNoMdata d 12 = true ∧
      v2DeclDepthNoMdata d 64 = true ∧
      v2CheckStd3DeclPure d = true ∧
      v2DeclZeroCustomAxioms d = true ∧
      v2DeclNoUnsafeOpaqueMutual d = true := by
  intro d hd
  simp only [kissat10MkDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "False") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "Nat") (by decide),
      v2_not_quot_str2 (s1 := "Nat") (s2 := "zero") (by decide),
      v2_not_quot_str2 (s1 := "Nat") (s2 := "succ") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "String") (by decide),
      v2_not_quot_str2 (s1 := "String") (s2 := "mk") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, lkUInt64DefnValK, v2_not_quot_str1 (s := "UInt64") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "ByteArray") (by decide),
      v2_not_quot_str2 (s1 := "ByteArray") (s2 := "mk") (by decide)]
  · refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "Eq") (by decide),
      v2_not_quot_str2 (s1 := "Eq") (s2 := "refl") (by decide)]
  · refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp [v2DeclDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux, v2NameDepthOk,
        lkWpIndValK, lkWpCtorValK, lkAppsK, lkSymExprK, lkBAExprK, lkStrName1, lkStrName2]
    · simp [v2DeclDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux, v2NameDepthOk,
        lkWpIndValK, lkWpCtorValK, lkAppsK, lkSymExprK, lkBAExprK, lkStrName1, lkStrName2]
    · simp [v2CheckStd3DeclPure, v2_not_quot_str1 (s := "NativeBinWp") (by decide),
        v2_not_quot_str2 (s1 := "NativeBinWp") (s2 := "mk_bv_unsat") (by decide)]
  · refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkEvalBinDefnValK, lkAppsK, lkStrName1]
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkEvalBinDefnValK, lkAppsK, lkStrName1]
    · simp [v2CheckStd3DeclPure, lkEvalBinDefnValK,
        v2_not_quot_str1 (s := "evalNativeBinRc") (by decide)]
  · refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkBvSolveDefnValK, lkAppsK, lkSymExprK, lkStrName1, lkStrName2]
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkBvSolveDefnValK, lkAppsK, lkSymExprK, lkStrName1, lkStrName2]
    · simp [v2CheckStd3DeclPure, lkBvSolveDefnValK,
        v2_not_quot_str1 (s := "bvSolveRc") (by decide)]
  · refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkKissatThmValK, lkAppsK, lkSymExprK, lkBAExprK, lkStrName1, lkStrName2]
    · simp [v2DeclDepthNoMdata, v2CValDepthNoMdata, v2ExprDepthNoMdata, v2ExprDepthNoMdataAux,
        v2NameDepthOk, lkKissatThmValK, lkAppsK, lkSymExprK, lkBAExprK, lkStrName1, lkStrName2]
    · simp [v2CheckStd3DeclPure, lkKissatThmValK,
        v2_not_quot_str1 (s := "kissat_unsat_ok") (by decide)]

/-! ## 2. Compiled C0 V2 `.rodata` Accessor WPs -/

/-- Exact compiled `Func.wpRoInd` for `lk_sf_v2_builtin_mv_ptr`: returns `.rodata` symbol
`"lk_sf_v2_builtin_mv_bytes"` with zero memory writes. -/
theorem lk_sf_v2_builtin_mv_ptr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {mvPtr : BitVec 64} (ha : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (mvPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_builtin_mv_ptr.body () m Q X :=
  ⟨mvPtr, ha, hQ⟩

/-- Exact compiled `Func.wpRoInd` for `lk_sf_v2_builtin_mv_len`: loads `u64` length (e.g.
`2018#64` for `mv_kissat`) from `.rodata` `"lk_sf_v2_builtin_mv_len_val"`. -/
theorem lk_sf_v2_builtin_mv_len_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {mvLenPtr mvLen : BitVec 64} {R : Mem 64 → Prop}
    (ha : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hro : (cell64 mvLenPtr mvLen ⋆ R) ro.mem)
    (m : Mem 64) (hdisj : m.inter ro.mem = ∅) (Q : Post [i64]) (X : XPost)
    (hQ : Q (mvLen, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_builtin_mv_len.body () m Q X := by
  refine ⟨mvLenPtr, ha, mvLen, ?_, hQ⟩
  exact loadVal_roLoadMem_of_ro hdisj (loadVal_cell64 hro)

/-- Exact compiled `Func.wpRoInd` for `lk_sf_v2_native_bin_table_ptr`: returns `.data.rel.ro`
symbol `"lk_sf_native_bin_table"`. -/
theorem lk_sf_v2_native_bin_table_ptr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {tblPtr : BitVec 64} (ha : ro.addr "lk_sf_native_bin_table" = some tblPtr)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (tblPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_table_ptr.body () m Q X :=
  ⟨tblPtr, ha, hQ⟩

/-- Exact compiled `Func.wpRoInd` for `lk_sf_v2_native_bin_table_count`: loads `u64` count
(e.g. `1#64` for `[bvSolveVerifiedBin]`) from `.rodata` `"lk_sf_native_bin_count"`. -/
theorem lk_sf_v2_native_bin_table_count_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {cntPtr cnt : BitVec 64} {R : Mem 64 → Prop}
    (ha : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hro : (cell64 cntPtr cnt ⋆ R) ro.mem)
    (m : Mem 64) (hdisj : m.inter ro.mem = ∅) (Q : Post [i64]) (X : XPost)
    (hQ : Q (cnt, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_table_count.body () m Q X := by
  refine ⟨cntPtr, ha, cnt, ?_, hQ⟩
  exact loadVal_roLoadMem_of_ro hdisj (loadVal_cell64 hro)

/-! ## 3. Baked-In `.rodata` `mv_kissat` (`2,018` B), `"ByteArray.mk"` Pin, & `V2SymMatchesBin` -/

private theorem sfNatLimbsAux_len_of_bounds :
    ∀ (k fuel n : Nat), k ≤ fuel →
      (if k = 0 then n = 0 else (2 ^ 64) ^ (k - 1) ≤ n ∧ n < (2 ^ 64) ^ k) →
      (sfNatLimbsAux fuel n).length = k
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, _, hn => by
    simp only [↓reduceIte] at hn; subst hn; rfl
  | k + 1, 0, _, hk, _ => by omega
  | k + 1, fuel + 1, n, hk, hn => by
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one] at hn
    have hpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (by decide)
    have hne : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [sfNatLimbsAux, hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    congr 1
    apply sfNatLimbsAux_len_of_bounds k fuel (n / 2 ^ 64) (by omega)
    cases k with
    | zero =>
      simp only [↓reduceIte]
      exact Nat.div_eq_of_lt (by simpa using hn.2)
    | succ k' =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
      have hB : 0 < 2 ^ 64 := by decide
      constructor
      · exact (Nat.le_div_iff_mul_le hB).mpr (by rw [← Nat.pow_succ]; exact hn.1)
      · exact (Nat.div_lt_iff_lt_mul hB).mpr (by rw [← Nat.pow_succ]; exact hn.2)

private theorem encodeBytes_bounds (bs : List UInt8) :
    2 ^ (8 * bs.length) ≤ encodeBytes bs ∧ encodeBytes bs < 2 * 2 ^ (8 * bs.length) := by
  have h : encodeBytes bs / 2 ^ (8 * bs.length) = 1 := by
    have hv := SizedBytes.ofList_valid bs
    unfold SizedBytes.Valid SizedBytes.ofList at hv
    simpa [Nat.shiftRight_eq_div_pow] using hv
  have hpos : 0 < 2 ^ (8 * bs.length) := Nat.pow_pos (by decide)
  have hdiv := Nat.div_add_mod (encodeBytes bs) (2 ^ (8 * bs.length))
  have hmod := Nat.mod_lt (encodeBytes bs) hpos
  rw [h, Nat.mul_one] at hdiv
  omega

private theorem sfEncExpr_litNatBig_len (n : Nat) :
    (sfEncExpr (.litNatBig n)).length = 5 + 8 * (sfNatLimbsAux 64 n).length := by
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  simp only [sfEncExpr, sfPu8, sfPu32, List.length_append, List.length_flatMap, h64]
  have hsum : ∀ xs : List Nat, (xs.map fun _ => 8).sum = 8 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons _ tl ih => simp [ih, Nat.mul_add]; omega
  rw [hsum]; simp

theorem mv_kissat_length_2018 : mv_kissat.length = 2018 := by
  have hUb := encodeBytes_bounds kissatUnsatProgBytes
  have hUlen : kissatUnsatProgBytes.length = 168 := kissatUnsatProgBytes_length
  have hFb := encodeBytes_bounds kissatFuelBytes
  have hFlen : kissatFuelBytes.length = 8 := kissatFuelBytes_length
  have hUlimbs : (sfNatLimbsAux 64 kissatUnsatProgNat).length = 22 := by
    apply sfNatLimbsAux_len_of_bounds 22 64 kissatUnsatProgNat (by decide)
    simp only [show (22 : Nat) ≠ 0 by decide, ↓reduceIte]
    unfold kissatUnsatProgNat
    refine ⟨?_, ?_⟩
    · have h1344 : 64 * 21 = 8 * kissatUnsatProgBytes.length := by rw [hUlen]
      calc (2 ^ 64) ^ 21 = 2 ^ (64 * 21) := (Nat.pow_mul 2 64 21).symm
        _ = 2 ^ (8 * kissatUnsatProgBytes.length) := by rw [h1344]
        _ ≤ encodeBytes kissatUnsatProgBytes := hUb.1
    · calc encodeBytes kissatUnsatProgBytes
          < 2 * 2 ^ (8 * kissatUnsatProgBytes.length) := hUb.2
        _ = 2 ^ (8 * kissatUnsatProgBytes.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ (64 * 22) := Nat.pow_le_pow_right (by omega) (by rw [hUlen]; decide)
        _ = (2 ^ 64) ^ 22 := Nat.pow_mul 2 64 22
  have hFlimbs : (sfNatLimbsAux 64 kissatFuelNat).length = 2 := by
    apply sfNatLimbsAux_len_of_bounds 2 64 kissatFuelNat (by decide)
    simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
    unfold kissatFuelNat
    refine ⟨?_, ?_⟩
    · have h64e : 64 * 1 = 8 * kissatFuelBytes.length := by rw [hFlen]
      calc (2 ^ 64) ^ 1 = 2 ^ (64 * 1) := (Nat.pow_mul 2 64 1).symm
        _ = 2 ^ (8 * kissatFuelBytes.length) := by rw [h64e]
        _ ≤ encodeBytes kissatFuelBytes := hFb.1
    · calc encodeBytes kissatFuelBytes
          < 2 * 2 ^ (8 * kissatFuelBytes.length) := hFb.2
        _ = 2 ^ (8 * kissatFuelBytes.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ (64 * 2) := Nat.pow_le_pow_right (by omega) (by rw [hFlen]; decide)
        _ = (2 ^ 64) ^ 2 := Nat.pow_mul 2 64 2
  have hUB : (kwEncExpr (.base (.litNatBig kissatUnsatProgNat))).length = 181 := by
    change (sfEncExpr (.litNatBig kissatUnsatProgNat)).length = 181
    rw [sfEncExpr_litNatBig_len, hUlimbs]
  have hFB : (kwEncExpr (.base (.litNatBig kissatFuelNat))).length = 21 := by
    change (sfEncExpr (.litNatBig kissatFuelNat)).length = 21
    rw [sfEncExpr_litNatBig_len, hFlimbs]
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hDiff : ∀ (pN fN : Nat),
      ((kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 20 20).map
        (fun x => (kwEncExpr x).length)).sum + 10 =
      ((kwBaseExprs "bv_solve_bytes_buf" 0 0 kissatWorkCap 20 20).map
        (fun x => (kwEncExpr x).length)).sum +
      (kwEncExpr (.base (.litNatBig pN))).length +
      (kwEncExpr (.base (.litNatBig fN))).length := by
    intro pN fN
    have hZ : (kwEncExpr (.base (.litNatBig 0))).length = 5 := by decide
    unfold kwBaseExprs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hZ]
    omega
  have hSum0 :
      56 +
      ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").map (fun x => (sfEncName x).length)).sum +
      (kwBaseLevels.map (fun x => (sfEncLevel x).length)).sum +
      ((kwBaseExprs "bv_solve_bytes_buf" 0 0 kissatWorkCap 20 20).map
        (fun x => (kwEncExpr x).length)).sum +
      (mvKissatPins.map (fun x => (sfEncPin x).length)).sum = 1826 := by
    have hLit0 : (kwEncExpr (.base (.litNatBig 0))).length = 5 := by decide
    have hStr : (kwEncExpr (.litStr "bv_solve_bytes_buf")).length = 23 := by
      simp only [kwEncExpr, sfPstr, List.length_append, h8, h32]; decide
    simp only [kwBaseNames, kwBaseLevels, kwBaseExprs, mvKissatPins,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLit0, hStr]
    simp only [sfEncName, sfEncLevel, sfEncPin, sfEncCval, kwEncExpr, sfEncExpr, sfPstr,
      sfPidxList, List.length_append, List.length_flatMap, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, h8, h32, h64]
    decide
  unfold mv_kissat kwEncLkmvBlob
  simp only [List.length_append, List.length_flatMap, h64, h32]
  have hD := hDiff kissatUnsatProgNat kissatFuelNat
  rw [hUB, hFB] at hD
  omega

/-- Exact byte-size, `LKMV` pin decoding (including `"ByteArray.mk"` pin!), `.rodata` packing,
and `V2SymMatchesBin` witness for baked-in `mv_kissat` (`2,018` B) & `bvSolveVerifiedBin`. -/
theorem mv_kissat_v2_rodata_and_pins :
    mv_kissat.length = 2018 ∧
    V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin ∧
    (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
      decodeU64LE mv_kissat = 2018 ∧
      blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
      blob.csHead = some (.const (lkStrName1 "NativeBinWp") []) ∧
      blob.pins.length = 12 ∧
      (∃ p ∈ blob.pins, p.name = lkV2BaMkName) ∧
      blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true) ∧
    (mkLkSfV2BuiltinMvRodataDefs mv_kissat =
      [ { name := "lk_sf_v2_builtin_mv_bytes", align := 8
        , items := [.bytes (ByteArray.mk mv_kissat.toArray)], isGlobal := true }
      , { name := "lk_sf_v2_builtin_mv_len_val", align := 8
        , items := [.bytes (ByteArray.mk (u64ToLeBytes 2018#64).toArray)]
        , isGlobal := true } ]) := by
  have hlen : mv_kissat.length = 2018 := mv_kissat_length_2018
  have hSym : V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin :=
    Or.inl (by dsimp only [bvSolveVerifiedBin]; decide)
  have hRo : mkLkSfV2BuiltinMvRodataDefs mv_kissat =
      [ { name := "lk_sf_v2_builtin_mv_bytes", align := 8
        , items := [.bytes (ByteArray.mk mv_kissat.toArray)], isGlobal := true }
      , { name := "lk_sf_v2_builtin_mv_len_val", align := 8
        , items := [.bytes (ByteArray.mk (u64ToLeBytes 2018#64).toArray)]
        , isGlobal := true } ] := by
    have hne : mv_kissat.isEmpty = false := by
      cases hmv : mv_kissat with
      | nil => rw [hmv] at hlen; cases hlen
      | cons _ _ => rfl
    unfold mkLkSfV2BuiltinMvRodataDefs; dsimp only; rw [hne, hlen]; rfl
  obtain ⟨blob, hdec, hhdr, heval, hcs, hplen, hnofake⟩ := mv_kissat_decode_ok
  have hBaPin : ∃ p ∈ blob.pins, p.name = lkV2BaMkName := by
    have hUb := encodeBytes_bounds kissatUnsatProgBytes
    have hUlen : kissatUnsatProgBytes.length = 168 := kissatUnsatProgBytes_length
    have hFb := encodeBytes_bounds kissatFuelBytes
    have hFlen : kissatFuelBytes.length = 8 := kissatFuelBytes_length
    have h1 : kissatUnsatProgNat < (2 ^ 64) ^ 64 := by
      unfold kissatUnsatProgNat
      calc encodeBytes kissatUnsatProgBytes
            < 2 * 2 ^ (8 * kissatUnsatProgBytes.length) := hUb.2
          _ = 2 ^ (8 * kissatUnsatProgBytes.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (64 * 64) := Nat.pow_le_pow_right (by omega) (by rw [hUlen]; decide)
          _ = (2 ^ 64) ^ 64 := Nat.pow_mul 2 64 64
    have h2 : kissatFuelNat < (2 ^ 64) ^ 64 := by
      unfold kissatFuelNat
      calc encodeBytes kissatFuelBytes
            < 2 * 2 ^ (8 * kissatFuelBytes.length) := hFb.2
          _ = 2 ^ (8 * kissatFuelBytes.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (64 * 64) := Nat.pow_le_pow_right (by omega) (by rw [hFlen]; decide)
          _ = (2 ^ 64) ^ 64 := Nat.pow_mul 2 64 64
    have hLenLe : mv_kissat.length ≤ 16777216 := by rw [hlen]; decide
    have hExOk : ∀ (pN fN : Nat), pN < (2 ^ 64) ^ 64 → fN < (2 ^ 64) ^ 64 →
        (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 20 20).all kwExprEncOkB = true := by
      intro pN fN hp hf
      have h0 :
          (kwBaseExprs "bv_solve_bytes_buf" 0 0 kissatWorkCap 20 20).all kwExprEncOkB = true := by
        decide
      have hAll0 := List.all_eq_true.mp h0
      refine List.all_eq_true.mpr fun e he => ?_
      have hmem0 : e ∈ kwBaseExprs "bv_solve_bytes_buf" 0 0 kissatWorkCap 20 20 ∨
          e = .base (.litNatBig pN) ∨ e = .base (.litNatBig fN) := by
        unfold kwBaseExprs at he ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl
        all_goals first
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)
          | (left; simp)
      have hBigOk : ∀ n, n < (2 ^ 64) ^ 64 → kwExprEncOkB (.base (.litNatBig n)) = true :=
        fun n hn => by unfold kwExprEncOkB sfExprEncOkB; exact decide_eq_true hn
      rcases hmem0 with h0m | rfl | rfl
      · exact hAll0 e h0m
      · exact hBigOk pN hp
      · exact hBigOk fN hf
    have hDecKw : decodeLkmvBlob mv_kissat =
        kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
          (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20)
          { evalWpName := 14, csHead := 28, pins := mvKissatPins } := by
      unfold mv_kissat at hLenLe ⊢
      exact decodeLkmvBlob_kwEncLkmvBlob _ _ _ _ (by decide) (by decide) (hExOk _ _ h1 h2)
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        (by decide)
        ⟨by decide, by decide, by simp [kwBaseExprs], by decide, by decide, hLenLe⟩
    rw [hdec] at hDecKw
    have hMapEq : ∀ (es : List KwExprEnc) (b : LkSfModeVBlob),
        es.length ≤ 65536 →
        some b = kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels es
          { evalWpName := 14, csHead := 28, pins := mvKissatPins } →
        ∃ p ∈ b.pins, p.name = lkV2BaMkName := by
      intro es b hesLen hb
      have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length > 65536 ||
          kwBaseLevels.length > 65536 || es.length > 65536 ||
          mvKissatPins.length == 0 || mvKissatPins.length > 256) = false := by
        have h1 : (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length ≤ 65536 := by decide
        have h2 : kwBaseLevels.length ≤ 65536 := by decide
        have h3 : mvKissatPins.length = 12 := by decide
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        omega
      unfold kwEvalLkmv at hb
      simp only [hG, Bool.false_eq_true, ↓reduceIte] at hb
      have hNs : sfEvalNamesAux (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") #[] =
          some #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
                , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
                , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
                , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
                , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
                , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_ok", lkStrName1 "a"
                , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
                , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α" ] := by
        simp only [kwBaseNames, sfEvalNamesAux, lkStrName1, lkStrName2,
          Spec.byteArray_toList_eq_data_toList]
        rfl
      rw [hNs] at hb
      have hEval := hb.symm
      change (some _ >>= _) = some b at hEval
      rw [show ∀ {α β : Type} (x : α) (f : α → Option β), (some x >>= f) = f x from fun _ _ => rfl]
        at hEval
      simp only [Bind.bind, Option.bind_eq_some_iff] at hEval
      rcases hEval with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ps, hps, hbo⟩
      have hpsEq : b.pins = ps := by
        have h' := Option.some.inj hbo
        exact congrArg LkSfModeVBlob.pins h'.symm
      rw [hpsEq]
      have hmemEnc : SfPinEnc.ctor 9 [] 8 8 0 0 1 0 ∈ mvKissatPins := by unfold mvKissatPins; simp
      have hMap : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
          xs.mapM f = some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = some y := by
        intro α β f xs
        induction xs with
        | nil => intro _ _ _ hx; cases hx
        | cons a as ih =>
          intro ys hmap x hx
          rw [List.mapM_cons] at hmap
          cases hfa : f a with
          | none => simp [hfa, Bind.bind, Option.bind] at hmap
          | some b0 =>
            cases hfas : List.mapM f as with
            | none => simp [hfa, hfas, Bind.bind, Option.bind] at hmap
            | some bs =>
              simp [hfa, hfas] at hmap
              subst hmap
              rcases List.mem_cons.mp hx with rfl | htl
              · exact ⟨b0, List.mem_cons_self, hfa⟩
              · obtain ⟨y, hy, hfy⟩ := ih hfas x htl
                exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
      obtain ⟨p, hpMem, hfp⟩ := hMap hps _ hmemEnc
      have hpn : p.name = lkV2BaMkName := by
        simp only [sfEvalPin, sfEvalCval, Bind.bind, Option.bind_eq_some_iff] at hfp
        have h9 :
            (#[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
              , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
              , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
              , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
              , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
              , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_ok", lkStrName1 "a"
              , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
              , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α" ] : Array LkName)[9]?
              = some lkV2BaMkName := rfl
        rw [h9] at hfp
        rcases hfp with ⟨cv, ⟨nm, hnm, ls, _, ty, _, hcv⟩, indNm, _, hpEq⟩
        cases hnm; cases hcv; cases hpEq; rfl
      exact ⟨p, hpMem, hpn⟩
    exact hMapEq _ blob (by simp [kwBaseExprs]) hDecKw
  exact ⟨hlen, hSym, ⟨blob, hdec, hlen ▸ hhdr, heval, hcs, hplen, hBaPin, hnofake⟩, hRo⟩


end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 v2NameDepthOk
#assert_std3 v2ExprDepthNoMdataAux
#assert_std3 v2ExprDepthNoMdata
#assert_std3 v2CValDepthNoMdata
#assert_std3 v2DeclDepthNoMdata
#assert_std3 v2IsStdQuotName
#assert_std3 v2CheckStd3DeclPure
#assert_std3 v2DeclZeroCustomAxioms
#assert_std3 v2DeclNoUnsafeOpaqueMutual
#assert_std3 bs_kissat_v2_decode_and_guards
#assert_std3 kissat10MkDecls_v2_guards
#assert_std3 lk_sf_v2_builtin_mv_ptr_wp
#assert_std3 lk_sf_v2_builtin_mv_len_wp
#assert_std3 lk_sf_v2_native_bin_table_ptr_wp
#assert_std3 lk_sf_v2_native_bin_table_count_wp
#assert_std3 mv_kissat_length_2018
#assert_std3 mv_kissat_v2_rodata_and_pins

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitBase

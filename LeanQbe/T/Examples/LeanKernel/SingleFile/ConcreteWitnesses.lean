/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.ModelEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs
public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete Non-Vacuity `LKSF` & `LKMV` Witnesses for `SingleFile` Native Kernels

Pure-Lean (`<= std3`, `#assert_std3`, `0` ISA imports, `0` `sorry`, `0` `maxHeartbeats`, `0`
custom axioms) concrete non-vacuity witness data, exact wire-format decoders, pure-model
`LkSingleFileSeqB (≤ 8)` / `LkSingleFileSeqStd3` soundness proofs, and plug-and-play
`RoCodeImage.Spec` instantiation helpers ready for
`lkSf{X64,Arm64}_spec_of_entries_{plain,modeV}`:

1. **Exact Pure-Lean Wire Decoders (`decodeLksfStream`, `decodeLkmvBlob`, `sfDeclsOf`)**:
   - Byte-for-byte mirror of `SingleFile/Decode.lean`'s `lk_sf_decode_file` (`LKSF`, `0x46534B4C`)
     and `lk_sf_decode_mode_v_blob` (`LKMV`, `u64 total_len` + `0x564D4B4C`, Lean `4.38.0` 7-flag
     `InductiveVal` pin layout).
2. **Concrete Witness 1 (Plain Mode, `trusted_mv_ptr = 0`, `lkSfArenaAbi`)**:
   - `sfWitness1Bytes` (byte-for-byte identical to `sfStreamValid7`: `False`, `True`, `Bool`,
     `idBool`, `appIdBool`, `idProp`, `idProp_true`) and `sfWitness1Ins := #[sfWitness1Bytes]`.
   - Proves `sfWitness1_dom_true`, `sfWitness1_decode_ok` (`sfWitness1Decls ≠ []`, contains
     `False : Prop`), `sfWitness1_seqB8` (`0` extra hyps beyond `std3`), and `sfWitness1_seqStd3`.
3. **Concrete Witness 2 (Live Mode-V JIT Mode, `trusted_mv_ptr = .ptr 1`, `lkSfArenaAbiModeV`,
   `progCopyXor -> (4, sampleOutBuf)`, `False : Prop`)**:
   - Untrusted `sfWitness2FileBytes` (`ins[0]`: `False`, `Nat`, `Pair`, `Eq.{u}`, 3-index
     singleton `CallSafe` with `CallSafe.mk_copyxor : CallSafe progCopyXor sampleInBuf 8`,
     `evalWpLqb0`, `test_copyxor`) strictly separated from caller-owned trusted `sfWitness2MvBytes`
     (`ins[1]`: exact 8-byte LE `total_len` + `LKMV` magic + heads + all 8 pins for `Nat`,
     `Nat.zero`, `Nat.succ`, `Pair`, `Pair.mk`, `CallSafe`, `CallSafe.mk_copyxor`, `evalWpLqb0`).
   - Proves `sfWitness2_modeVDom_true`, `sfWitness2_decode_ok`, `sfWitness2_mv_decode_ok`,
     `sfWitness2_seqB8` (with `e'.constants stdFalseName = some ⟨0, .sort .zero⟩` AND exact 8-pin
     match `∀ p ∈ sfWitness2MvSpec.pins, lk'.find? p.name = some p.expected`),
     `sfWitness2_seqStd3`, AND `sfWitness2_faithful_copyXor_coupled` (coupling `WT28`'s
     `exists_faithful_lqb0_{bounded8,unbounded}`, `IsDefEqB ... (vRunSafeLqb0IsOk ...) Bool.true
     Bool` in `envFaithfulLqb0`, and zero-SFI `JitWpBackend` agreement!).
4. **Plug-and-Play Native `RoCodeImage.Spec` Instantiation Helpers**:
   - `lkSf_roSpec_nonvacuity_at`, `lkSf_roSpec_plain_witness1_corollaries`,
     `lkSf_roSpec_modeV_witness2_corollaries`, and `lkSf_roSpec_dual_witnesses_corollaries`
     immediately deriving `¬ img.Spec ... False`, `∃ obs, img.Returns ...`, `declsOf ins ≠ []`,
     and (whenever `obs.rc = 0#64`) `False` unprovability, `TcCheckRule` rejection, and (in
     Mode-V) `minHits ≤ decodeModeVHits obs` + `JitWp` soundness!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses

open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.ConcreteWitnesses leaked arch imports: {arch.toList}"

public section

/-! ## 3. Concrete Witness 1 — Plain Mode (`trusted_mv_ptr = 0`, `lkSfArenaAbi`) -/

/-- Concrete `False : Prop` inductive declaration decoded from both Witness 1 and Witness 2. -/
@[expose] def sfWitness1FalseDecl : LkDecl :=
  .inductDecl [] 0 [{ name := lkStrName1 "False", type := .sort .zero, ctors := [] }] false

/-- Concrete untrusted flat `LKSF` byte stream for Witness 1 (byte-for-byte identical to
`Lk4fSingleFileCommon.sfStreamValid7`: `False`, `True`, `Bool`, `idBool`, `appIdBool`, `idProp`,
`idProp_true`). -/
@[expose] def sfWitness1Bytes : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "False", .str 0 "True", .str 2 "intro", .str 0 "Bool", .str 4 "false"
    , .str 4 "true", .str 0 "idBool", .str 0 "b", .str 0 "appIdBool", .str 0 "idProp"
    , .str 0 "P", .str 0 "idProp_true" ]
  let levels : List SfLevelEnc := [.zero, .succ 0]
  let exprs : List SfExprEnc :=
    [ .sort 0, .sort 1, .const 2 [], .const 4 [], .bvar 0, .forallE 8 3 3, .lam 8 3 4
    , .const 7 [], .const 6 [], .app 7 8, .forallE 11 0 0, .lam 11 0 4, .const 10 []
    , .app 12 2, .const 3 [] ]
  let decls : List SfDeclEnc :=
    [ .inductDecl [] 0 0 [(1, 0, [])], .inductDecl [] 0 0 [(2, 0, [(3, 2)])]
    , .inductDecl [] 0 0 [(4, 1, [(5, 3), (6, 3)])], .defnDecl 7 [] 5 6 2 1 1
    , .defnDecl 9 [] 3 9 2 2 1, .defnDecl 10 [] 10 11 2 1 1, .thmDecl 12 [] 13 14 ]
  encLksfStream names levels exprs decls

/-- Concrete `NativeInputs` for Witness 1 (`#[sfWitness1Bytes]`, plain mode). -/
@[expose] def sfWitness1Ins : NativeInputs := #[sfWitness1Bytes]

/-- Exact 7-declaration `List LkDecl` decoded from `sfWitness1Bytes`. -/
@[expose] def sfWitness1Decls : List LkDecl :=
  let nmB := lkStrName1 "b"; let nmP := lkStrName1 "P"
  let eTrue := LkExpr.const (lkStrName1 "True") []; let eBool := LkExpr.const (lkStrName1 "Bool") []
  [ sfWitness1FalseDecl
  , .inductDecl [] 0
      [ { name := lkStrName1 "True", type := .sort .zero
        , ctors := [{ name := lkStrName2 "True" "intro", type := eTrue }] } ] false
  , .inductDecl [] 0
      [ { name := lkStrName1 "Bool", type := .sort (.succ .zero)
        , ctors := [{ name := lkStrName2 "Bool" "false", type := eBool }
                  , { name := lkStrName2 "Bool" "true", type := eBool }] } ] false
  , .defnDecl ⟨⟨lkStrName1 "idBool", [], .forallE nmB eBool eBool .default⟩,
      .lam nmB eBool (.bvar 0) .default, .regularHint 1#32, .safeDef, []⟩
  , .defnDecl ⟨⟨lkStrName1 "appIdBool", [], eBool⟩,
      .app (.const (lkStrName1 "idBool") []) (.const (lkStrName2 "Bool" "true") []),
      .regularHint 2#32, .safeDef, []⟩
  , .defnDecl ⟨⟨lkStrName1 "idProp", [], .forallE nmP (.sort .zero) (.sort .zero) .default⟩,
      .lam nmP (.sort .zero) (.bvar 0) .default, .regularHint 1#32, .safeDef, []⟩
  , .thmDecl ⟨⟨lkStrName1 "idProp_true", [], .app (.const (lkStrName1 "idProp") []) eTrue⟩,
      .const (lkStrName2 "True" "intro") [], []⟩ ]

/-- Witness 1 satisfies `lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extra` for any valid slab
size `4096 ≤ slabLen` with `sfWitness1Bytes.length + slabLen ≤ maxNativeArenaBytes`. -/
theorem sfWitness1_dom_true {slabLen : Nat} (hmin : 4096 ≤ slabLen)
    (hmax : sfWitness1Bytes.length + slabLen ≤ maxNativeArenaBytes)
    {extra : NativeDom} (hextra : extra sfWitness1Ins = true) :
    lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extra sfWitness1Ins = true := by
  unfold lkSfArenaDom nativeArenaDom NativeAbi.guardDom
  simp only [Bool.and_eq_true, decide_eq_true_eq, hextra, and_true]
  refine ⟨⟨?_, ?_⟩, hmin⟩
  · exact lkSfArenaAbi_wellFormed_one slabLen
  · simpa [sfWitness1Ins, lkSfArenaAbi, NativeAbi.ofArgs] using hmax

private theorem sfWitness1Bytes_length_le : sfWitness1Bytes.length ≤ 4096 := by
  simp only [sfWitness1Bytes, encLksfStream, sfPu32, sfPu8, sfPu64, sfPstr, sfPidxList, sfEncName,
    sfEncLevel, sfEncExpr, sfEncCval, sfEncDecl, List.length_append, List.length_flatMap,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  decide

/-- Concrete Witness 1 arena domain proof at default `slabLen = 1048576` (`1` MiB). -/
theorem sfWitness1_dom_true_default {extra : NativeDom} (hextra : extra sfWitness1Ins = true) :
    lkSfArenaDom (lkSfArenaAbi lkSfDefaultSlabLen) lkSfDefaultSlabLen extra sfWitness1Ins = true :=
  sfWitness1_dom_true (by decide)
    (Nat.le_trans (Nat.add_le_add_right sfWitness1Bytes_length_le lkSfDefaultSlabLen) (by decide))
    hextra

/-- Exact pure-Lean `LKSF` decoding theorem for Witness 1 (`sfWitness1Decls ≠ []`, length `7`,
contains `False : Prop`, and `sfDeclsOf sfWitness1Ins = sfWitness1Decls`). -/
theorem sfWitness1_decode_ok :
    decodeLksfStream sfWitness1Bytes = some sfWitness1Decls ∧
    sfWitness1Decls ≠ [] ∧
    sfWitness1Decls.length = 7 ∧
    sfWitness1FalseDecl ∈ sfWitness1Decls ∧
    sfDeclsOf sfWitness1Ins = sfWitness1Decls := by
  have hdec : decodeLksfStream sfWitness1Bytes = some sfWitness1Decls := by
    unfold sfWitness1Bytes
    dsimp only
    rw [decodeLksfStream_encLksfStream_of_bool _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [sfWitness1Decls, sfWitness1FalseDecl, lkStrName1, lkStrName2,
      byteArray_toList_eq_data_toList]
    rfl
  refine ⟨hdec, by simp [sfWitness1Decls], rfl, List.mem_cons_self, ?_⟩
  simp [sfDeclsOf, sfWitness1Ins, hdec]

end

private theorem sfW_stepFalse :
    let e1 := canonFalseDecl.addInduct Spec.VEnv.empty
    let b1 := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    ∃ lk1 : LkEnv,
      LkSingleFileStepB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        sfWitness1FalseDecl b1 lk1 e1 ∧
      LkSingleFileStepStd3 {} Spec.VEnv.empty sfWitness1FalseDecl lk1 e1 ∧
      TrEnv' lk1 e1 ∧
      e1.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  have hFalseWf : canonFalseDecl.WF Spec.VEnv.empty :=
    { nonempty := by decide, level_wf := trivial
    , names_nodup := by
        simp only [VInductDecl.allDeclaredNames, canonFalseDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          List.nodup_nil, and_true]
        exact VName.mkStr1_ne_mkStr2 "False" "False" "rec"
    , names_fresh := fun _ _ => rfl, params_wf := .nil
    , indices_wf := fun it hit => (by simp [canonFalseDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit _ hc => (by simp [canonFalseDecl] at hit; subst hit; cases hc)
    , largeElim_iff := ⟨fun _ => Or.inr trivial, fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => False.elim h.2)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  have hFalseWfB : InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      canonFalseDecl (fun _ => True) :=
    ⟨hFalseWf, fun _ _ _ => ⟨Nat.zero_le 8, .nil,
      fun it hit => by simp [canonFalseDecl] at hit; subst hit; exact .nil,
      fun it hit _ hc => by simp [canonFalseDecl] at hit; subst hit; cases hc⟩⟩
  let e1 := canonFalseDecl.addInduct Spec.VEnv.empty
  have hFConst1 : e1.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have h := (addInduct_const_lookup hFalseWf).1 0 (by simp [canonFalseDecl])
    simpa [e1, canonFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls, stdFalseName] using h
  have hFalseRecTy : e1.IsType 1 [] (canonFalseDecl.recTypeExpr 0 canonFalseDecl.types[0]) := by
    have hFTy : ∀ Γ, e1.HasType 1 Γ (.const stdFalseName []) (.sort .zero) := fun Γ =>
      .constDF hFConst1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
    have hMot : e1.HasType 1 [] (.forallE (.const stdFalseName []) (.sort (.param 0)))
        (.sort (.imax .zero (.succ (.param 0)))) :=
      .forallEDF (hFTy []) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _))
    have hApp : e1.HasType 1
        [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort (.param 0))]
        (.app (.bvar 1) (.bvar 0)) (.sort (.param 0)) := by
      have hb1 : e1.HasType 1
          [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort (.param 0))]
          (.bvar 1) (.forallE (.const stdFalseName []) (.sort (.param 0))) := .bvar (.succ .zero)
      exact .appDF hb1 (.bvar .zero)
    exact ⟨_, .forallEDF hMot (.forallEDF (hFTy _) hApp)⟩
  obtain ⟨lk1, hS1B, hS1U, _, _, _, hTr1, _⟩ := sf_addInduct1_step
    (bud := VBudget.empty) (lkenv := {}) (env := Spec.VEnv.empty)
    (vd := canonFalseDecl) (vIt := canonFalseDecl.types[0]) (okInd := fun _ => True)
    (lps := []) (recLps := [lkStrName1 "u"])
    (lkIt := { name := lkStrName1 "False", type := .sort .zero, ctors := [] })
    trEnv'_empty rfl hFalseWf hFalseWfB respectsStdHooks_false_cw
    List.nodup_nil rfl (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) rfl rfl rfl (.sort rfl)
    ⟨.succ .zero, .sortDF trivial trivial (fun _ => rfl)⟩
    (fun _ _ _ h => nomatch h) hFalseRecTy
  exact ⟨lk1, hS1B, hS1U, hTr1, hFConst1⟩

private theorem sfW1_chain :
    ∃ (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        sfWitness1Decls bud' lk' e' ∧
      LkSingleFileSeqStd3 {} Spec.VEnv.empty sfWitness1Decls lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  let e1 := canonFalseDecl.addInduct Spec.VEnv.empty
  let b1 := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl (fun _ => True)
  obtain ⟨lk1, hS1B, hS1U, hTr1, hFConst1⟩ := sfW_stepFalse
  -- Step 2: `True : Prop | intro : True`
  have hTrueWf : vTrueDecl.WF e1 :=
    { nonempty := vTrueDecl_wf.nonempty, level_wf := vTrueDecl_wf.level_wf
    , names_nodup := vTrueDecl_wf.names_nodup
    , names_fresh := fun nm hnm =>
        addInduct_none_of_root' rfl (vTrueDecl_roots_cw nm hnm) vFalseDecl_roots_cw (by decide)
    , params_wf := .nil
    , indices_wf := fun it hit => by simp [vTrueDecl] at hit; subst hit; exact .nil
    , ctors_wf := fun it hit c hc => by
        simp [vTrueDecl] at hit; subst hit; simp at hc; subst hc
        exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
    , largeElim_iff := vTrueDecl_wf.largeElim_iff, isK_iff := vTrueDecl_wf.isK_iff
    , synth_closed := vTrueDecl_wf.synth_closed }
  have hTrueWfB : InductWFB (fun k => k ≤ 8) b1 e1 vTrueDecl (fun _ => True) :=
    ⟨hTrueWf, fun _ _ _ => ⟨Nat.zero_le 8, .nil,
      fun it hit => by simp [vTrueDecl] at hit; subst hit; exact .nil,
      fun it hit c hc => by
        simp [vTrueDecl] at hit; subst hit; simp at hc; subst hc; exact ⟨.nil, .nil⟩⟩⟩
  let e2 := vTrueDecl.addInduct e1
  let b2 := addInductBudget (InBound := fun k => k ≤ 8) b1 vTrueDecl (fun _ => True)
  have hTrueConst2 : e2.constants vNameTrue = some ⟨0, .sort .zero⟩ := by
    simpa [e2, vTrueDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup hTrueWf).1 0 (by simp [vTrueDecl])
  have hTrueIntroConst2 : e2.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ := by
    simpa [e2, vTrueDecl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
      VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
      (addInduct_const_lookup hTrueWf).2.1 0 (by simp [vTrueDecl]) 0 (by simp [vTrueDecl])
  have hTrueRecTy : e2.IsType 1 [] (vTrueDecl.recTypeExpr 0 vTrueDecl.types[0]) := by
    have hMot : e2.HasType 1 [] (.forallE (.const vNameTrue []) (.sort (.param 0)))
        (.sort (.imax .zero (.succ (.param 0)))) :=
      .forallEDF (sf_const0 hTrueConst2) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
    have hMin : e2.HasType 1 [.forallE (.const vNameTrue []) (.sort (.param 0))]
        (.app (.bvar 0) (.const vNameTrueIntro [])) (.sort (.param 0)) := by
      have hb0 : e2.HasType 1 [.forallE (.const vNameTrue []) (.sort (.param 0))]
          (.bvar 0) (.forallE (.const vNameTrue []) (.sort (.param 0))) := .bvar .zero
      exact .appDF hb0 (sf_const0 hTrueIntroConst2)
    have hRet : e2.HasType 1
        [.const vNameTrue [], .app (.bvar 0) (.const vNameTrueIntro []),
         .forallE (.const vNameTrue []) (.sort (.param 0))]
        (.app (.bvar 2) (.bvar 0)) (.sort (.param 0)) := by
      have hb2 : e2.HasType 1
          [.const vNameTrue [], .app (.bvar 0) (.const vNameTrueIntro []),
           .forallE (.const vNameTrue []) (.sort (.param 0))]
          (.bvar 2) (.forallE (.const vNameTrue []) (.sort (.param 0))) :=
        .bvar (.succ (.succ .zero))
      exact .appDF hb2 (.bvar .zero)
    exact ⟨_, .forallEDF hMot (.forallEDF hMin (.forallEDF (sf_const0 hTrueConst2) hRet))⟩
  have hTrueHooks : RespectsStdHooks (.induct vTrueDecl) :=
    respectsStdHooks_of_root_ne vTrueDecl_roots_cw (by decide) (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨lk2, hS2B, hS2U, _, _, _, hTr2, hLe12⟩ := sf_addInduct1_step
    (bud := b1) (lkenv := lk1) (env := e1) (vd := vTrueDecl) (vIt := vTrueDecl.types[0])
    (okInd := fun _ => True) (lps := []) (recLps := [lkStrName1 "u"])
    (lkIt := { name := lkStrName1 "True", type := .sort .zero
             , ctors := [{ name := lkStrName2 "True" "intro",
                           type := .const (lkStrName1 "True") [] }] })
    hTr1 rfl hTrueWf hTrueWfB hTrueHooks List.nodup_nil rfl
    (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) rfl rfl rfl
    (.sort rfl) ⟨.succ .zero, .sortDF trivial trivial (fun _ => rfl)⟩
    (fun ci lkC vC hlk hv => by
      cases ci with
      | succ _ => cases hlk
      | zero =>
        simp only [vTrueDecl, List.getElem_cons_zero, List.getElem?_cons_zero,
          Option.some.injEq] at hlk hv
        subst hlk; subst hv
        have hTInd : (vTrueDecl.addIndTypes e1).constants vNameTrue = some ⟨0, .sort .zero⟩ := by
          simp [VInductDecl.addIndTypes, vTrueDecl, VEnv.addConstRaw, VInductDecl.indTypeExpr,
            VExpr.foralls]
        exact ⟨rfl, .const rfl, ⟨.zero, sf_const0 hTInd⟩, ⟨.zero, sf_const0 hTrueConst2⟩⟩)
    hTrueRecTy
  -- Step 3: `Bool : Type | false : Bool | true : Bool`
  have hBoolWf : vBoolDecl.WF e2 :=
    { nonempty := vBoolDecl_wf.nonempty, level_wf := vBoolDecl_wf.level_wf
    , names_nodup := vBoolDecl_wf.names_nodup
    , names_fresh := fun nm hnm =>
        addInduct_none_of_root'
          (addInduct_none_of_root' rfl (vBoolDecl_roots_cw nm hnm) vFalseDecl_roots_cw (by decide))
          (vBoolDecl_roots_cw nm hnm) vTrueDecl_roots_cw (by decide)
    , params_wf := .nil
    , indices_wf := fun it hit => by simp [vBoolDecl] at hit; subst hit; exact .nil
    , ctors_wf := fun it hit c hc => by
        simp [vBoolDecl] at hit; subst hit; simp at hc
        rcases hc with rfl | rfl <;> exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
    , largeElim_iff := vBoolDecl_wf.largeElim_iff, isK_iff := vBoolDecl_wf.isK_iff
    , synth_closed := vBoolDecl_wf.synth_closed }
  have hBoolWfB : InductWFB (fun k => k ≤ 8) b2 e2 vBoolDecl (fun _ => True) :=
    ⟨hBoolWf, fun _ _ _ => ⟨show 1 ≤ 8 from by decide, .nil,
      fun it hit => by simp [vBoolDecl] at hit; subst hit; exact .nil,
      fun it hit c hc => by
        simp [vBoolDecl] at hit; subst hit; simp at hc
        rcases hc with rfl | rfl <;> exact ⟨.nil, .nil⟩⟩⟩
  let e3 := vBoolDecl.addInduct e2
  let b3 := addInductBudget (InBound := fun k => k ≤ 8) b2 vBoolDecl (fun _ => True)
  have hBoolConst3 : e3.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    simpa [e3, vBoolDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup hBoolWf).1 0 (by simp [vBoolDecl])
  have hBoolFalse3 : e3.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ := by
    simpa [e3, vBoolDecl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
      VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
      (addInduct_const_lookup hBoolWf).2.1 0 (by simp [vBoolDecl]) 0 (by simp [vBoolDecl])
  have hBoolTrue3 : e3.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    simpa [e3, vBoolDecl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
      VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
      (addInduct_const_lookup hBoolWf).2.1 0 (by simp [vBoolDecl]) 1 (by simp [vBoolDecl])
  have hBoolRecTy : e3.IsType 1 [] (vBoolDecl.recTypeExpr 0 vBoolDecl.types[0]) := by
    let mot : VExpr := .forallE (.const vNameBool []) (.sort (.param 0))
    have hMot : e3.HasType 1 [] mot (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
      .forallEDF (sf_const0 hBoolConst3) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
    have hM0 : e3.HasType 1 [mot] (.app (.bvar 0) (.const vNameBoolFalse []))
        (.sort (.param 0)) := by
      have hb0 : e3.HasType 1 [mot] (.bvar 0) mot := .bvar .zero
      exact .appDF hb0 (sf_const0 hBoolFalse3)
    have hM1 : e3.HasType 1 [.app (.bvar 0) (.const vNameBoolFalse []), mot]
        (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort (.param 0)) := by
      have hb1 : e3.HasType 1 [.app (.bvar 0) (.const vNameBoolFalse []), mot]
          (.bvar 1) mot := .bvar (.succ .zero)
      exact .appDF hb1 (sf_const0 hBoolTrue3)
    have hRet : e3.HasType 1
        [.const vNameBool [], .app (.bvar 1) (.const vNameBoolTrue []),
         .app (.bvar 0) (.const vNameBoolFalse []), mot]
        (.app (.bvar 3) (.bvar 0)) (.sort (.param 0)) := by
      have hb3 : e3.HasType 1
          [.const vNameBool [], .app (.bvar 1) (.const vNameBoolTrue []),
           .app (.bvar 0) (.const vNameBoolFalse []), mot]
          (.bvar 3) mot := .bvar (.succ (.succ (.succ .zero)))
      exact .appDF hb3 (.bvar .zero)
    exact ⟨_, .forallEDF hMot
      (.forallEDF hM0 (.forallEDF hM1 (.forallEDF (sf_const0 hBoolConst3) hRet)))⟩
  have hBoolHooks : RespectsStdHooks (.induct vBoolDecl) :=
    respectsStdHooks_of_root_ne vBoolDecl_roots_cw (by decide) (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨lk3, hS3B, hS3U, _, _, _, hTr3, hLe23⟩ := sf_addInduct1_step
    (bud := b2) (lkenv := lk2) (env := e2) (vd := vBoolDecl) (vIt := vBoolDecl.types[0])
    (okInd := fun _ => True) (lps := []) (recLps := [lkStrName1 "u"])
    (lkIt := { name := lkStrName1 "Bool", type := .sort (.succ .zero)
             , ctors :=
                 [ { name := lkStrName2 "Bool" "false", type := .const (lkStrName1 "Bool") [] }
                 , { name := lkStrName2 "Bool" "true", type := .const (lkStrName1 "Bool") [] } ] })
    hTr2 rfl hBoolWf hBoolWfB hBoolHooks List.nodup_nil rfl
    (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) rfl rfl rfl
    (.sort rfl) ⟨.succ (.succ .zero), .sortDF trivial trivial (fun _ => rfl)⟩
    (fun ci lkC vC hlk hv => by
      have hBInd : (vBoolDecl.addIndTypes e2).constants vNameBool =
          some ⟨0, .sort (.succ .zero)⟩ := by
        simp [VInductDecl.addIndTypes, vBoolDecl, VEnv.addConstRaw, VInductDecl.indTypeExpr,
          VExpr.foralls]
      match ci with
      | 0 =>
        simp only [vBoolDecl, List.getElem_cons_zero, List.getElem?_cons_zero,
          Option.some.injEq] at hlk hv
        subst hlk; subst hv
        exact ⟨rfl, .const rfl, ⟨.succ .zero, sf_const0 hBInd⟩,
          ⟨.succ .zero, sf_const0 hBoolConst3⟩⟩
      | 1 =>
        simp only [vBoolDecl, List.getElem_cons_zero, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hlk hv
        subst hlk; subst hv
        exact ⟨rfl, .const rfl, ⟨.succ .zero, sf_const0 hBInd⟩,
          ⟨.succ .zero, sf_const0 hBoolConst3⟩⟩
      | _ + 2 => cases hlk)
    hBoolRecTy
  -- Step 4: `def idBool : Bool → Bool := fun b => b`
  let vIdBoolNm := VName.mkStr1 "idBool"
  let vIdBoolTy : VExpr := .forallE (.const vNameBool []) (.const vNameBool [])
  let vIdBoolVal : VExpr := .lam (.const vNameBool []) (.bvar 0)
  have hIdBFresh : e3.constants vIdBoolNm = none :=
    addInduct_none_of_root' (addInduct_none_of_root'
      (addInduct_none_of_root' rfl (rk := "idBool") rfl vFalseDecl_roots_cw (by decide))
      (rk := "idBool") rfl vTrueDecl_roots_cw (by decide))
      (rk := "idBool") rfl vBoolDecl_roots_cw (by decide)
  have hOkBool3 : b3.okConst vNameBool [] := by
    simp [b3, addInductBudget, VInductDecl.indNames, vBoolDecl]
  have hOkBoolTrue3 : b3.okConst vNameBoolTrue [] := by
    simp [b3, addInductBudget, VInductDecl.indNames, vBoolDecl]
  have hOkTrue3 : b3.okConst vNameTrue [] :=
    addInductBudget_okConst_old
      (not_mem_of_root_ne (rc := "True") rfl vBoolDecl_roots_cw (by decide))
      (by simp [b2, addInductBudget, VInductDecl.indNames, vTrueDecl])
  have hOkTrueIntro3 : b3.okConst vNameTrueIntro [] :=
    addInductBudget_okConst_old
      (not_mem_of_root_ne (rc := "True") rfl vBoolDecl_roots_cw (by decide))
      (by simp [b2, addInductBudget, VInductDecl.indNames, vTrueDecl])
  have hBTyB3 : ∀ Γ, HasTypeB (fun k => k ≤ 8) b3 e3 0 (fun _ => 0) Γ
      (.const vNameBool []) (.sort (.succ .zero)) := fun Γ =>
    .constDF hBoolConst3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkBool3
  let dv4 : LkDefinitionVal :=
    { toConstantVal :=
        { name := lkStrName1 "idBool", levelParams := []
        , type := .forallE (lkStrName1 "b") (.const (lkStrName1 "Bool") [])
            (.const (lkStrName1 "Bool") []) .default }
    , value := .lam (lkStrName1 "b") (.const (lkStrName1 "Bool") []) (.bvar 0) .default
    , hints := .regularHint 1#32, safety := .safeDef, all := [] }
  have hS4 := sf_addDefn0_step (bud := b3) (lkenv := lk3) (env := e3)
    (dv := dv4) (ty' := vIdBoolTy) (val' := vIdBoolVal)
    hTr3 rfl rfl hIdBFresh
    (respectsStdHooks_of_root_ne (root := "idBool")
      (fun c hc => by simp [declDeclaredNames] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (.forallE (.const rfl) (.const rfl)) (.lam (.const rfl) (.bvar rfl))
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vIdBoolTy, VExpr.hasConst, hBoolConst3])
    (by simp [vIdBoolVal, VExpr.hasConst, hBoolConst3])
    ⟨.imax (.succ .zero) (.succ .zero), .forallEDF (hBTyB3 []).toIsDefEq (hBTyB3 _).toIsDefEq⟩
    (.lamDF (by decide) (hBTyB3 []) (.bvar .zero))
  obtain ⟨hS4B, hS4U, _, _, hTr4, hLe34, hBud34⟩ := hS4
  let e4 := (e3.addConstRaw vIdBoolNm ⟨0, vIdBoolTy⟩).addDefEq
    ⟨0, .const vIdBoolNm [], vIdBoolVal, vIdBoolTy⟩
  let b4 : VBudget :=
    { okConst := fun c us => if c = vIdBoolNm then True else b3.okConst c us
    , okDefEq := fun d us => if d = ⟨0, .const vIdBoolNm [], vIdBoolVal, vIdBoolTy⟩ then True
        else b3.okDefEq d us }
  -- Step 5: `def appIdBool : Bool := idBool Bool.true`
  let vAppNm := VName.mkStr1 "appIdBool"
  let vAppVal : VExpr := .app (.const vIdBoolNm []) (.const vNameBoolTrue [])
  have hAppFresh : e4.constants vAppNm = none := by
    have hne : vAppNm ≠ vIdBoolNm := VName.mkStr1_ne_of_ne (by decide)
    simp only [e4, VEnv.addDefEq, VEnv.addConstRaw, hne, ↓reduceIte]
    exact addInduct_none_of_root' (addInduct_none_of_root'
      (addInduct_none_of_root' rfl (rk := "appIdBool") rfl vFalseDecl_roots_cw (by decide))
      (rk := "appIdBool") rfl vTrueDecl_roots_cw (by decide))
      (rk := "appIdBool") rfl vBoolDecl_roots_cw (by decide)
  have hIdBIn4 : e4.constants vIdBoolNm = some ⟨0, vIdBoolTy⟩ := by
    simp [e4, VEnv.addDefEq, VEnv.addConstRaw]
  have hBC4 : e4.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := hLe34.1 _ _ hBoolConst3
  have hBT4 : e4.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := hLe34.1 _ _ hBoolTrue3
  have hAppTyB4 : HasTypeB (fun k => k ≤ 8) b4 e4 0 (fun _ => 0) [] vAppVal (.const vNameBool []) :=
    .appDF (sf_constB0 hIdBIn4 (by simp [b4])) (sf_constB0 hBT4 (hBud34.1 _ _ hOkBoolTrue3))
  let dv5 : LkDefinitionVal :=
    { toConstantVal :=
        { name := lkStrName1 "appIdBool", levelParams := [], type := .const (lkStrName1 "Bool") [] }
    , value := .app (.const (lkStrName1 "idBool") []) (.const (lkStrName2 "Bool" "true") [])
    , hints := .regularHint 2#32, safety := .safeDef, all := [] }
  have hS5 := sf_addDefn0_step (bud := b4) (lkenv := _) (env := e4)
    (dv := dv5) (ty' := .const vNameBool []) (val' := vAppVal)
    hTr4 rfl rfl hAppFresh
    (respectsStdHooks_of_root_ne (root := "appIdBool")
      (fun c hc => by simp [declDeclaredNames] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (.const rfl) (.app (.const rfl) (.const rfl))
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [VExpr.hasConst, hBC4])
    (by simp [vAppVal, VExpr.hasConst, hIdBIn4, hBT4])
    ⟨.succ .zero, (hBTyB3 []).toIsDefEq.mono_env hLe34⟩ hAppTyB4
  obtain ⟨hS5B, hS5U, _, _, hTr5, hLe45, hBud45⟩ := hS5
  let e5 := (e4.addConstRaw vAppNm ⟨0, .const vNameBool []⟩).addDefEq
    ⟨0, .const vAppNm [], vAppVal, .const vNameBool []⟩
  let b5 : VBudget :=
    { okConst := fun c us => if c = vAppNm then True else b4.okConst c us
    , okDefEq := fun d us => if d = ⟨0, .const vAppNm [], vAppVal, .const vNameBool []⟩ then True
        else b4.okDefEq d us }
  -- Step 6: `def idProp : Prop → Prop := fun P => P`
  let vIdPropNm := VName.mkStr1 "idProp"
  let vIdPropTy : VExpr := .forallE (.sort .zero) (.sort .zero)
  let vIdPropVal : VExpr := .lam (.sort .zero) (.bvar 0)
  have hIdPFresh : e5.constants vIdPropNm = none := by
    have hne1 : vIdPropNm ≠ vAppNm := VName.mkStr1_ne_of_ne (by decide)
    have hne2 : vIdPropNm ≠ vIdBoolNm := VName.mkStr1_ne_of_ne (by decide)
    simp only [e5, e4, VEnv.addDefEq, VEnv.addConstRaw, hne1, hne2, ↓reduceIte]
    exact addInduct_none_of_root' (addInduct_none_of_root'
      (addInduct_none_of_root' rfl (rk := "idProp") rfl vFalseDecl_roots_cw (by decide))
      (rk := "idProp") rfl vTrueDecl_roots_cw (by decide))
      (rk := "idProp") rfl vBoolDecl_roots_cw (by decide)
  have hPropB5 : ∀ Γ, HasTypeB (fun k => k ≤ 8) b5 e5 0 (fun _ => 0) Γ
      (.sort .zero) (.sort (.succ .zero)) := fun _ =>
    .sortDF trivial trivial (fun _ => rfl) (by decide)
  let dv6 : LkDefinitionVal :=
    { toConstantVal :=
        { name := lkStrName1 "idProp", levelParams := []
        , type := .forallE (lkStrName1 "P") (.sort .zero) (.sort .zero) .default }
    , value := .lam (lkStrName1 "P") (.sort .zero) (.bvar 0) .default
    , hints := .regularHint 1#32, safety := .safeDef, all := [] }
  have hS6 := sf_addDefn0_step (bud := b5) (lkenv := _) (env := e5)
    (dv := dv6) (ty' := vIdPropTy) (val' := vIdPropVal)
    hTr5 rfl rfl hIdPFresh
    (respectsStdHooks_of_root_ne (root := "idProp")
      (fun c hc => by simp [declDeclaredNames] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (.forallE (.sort rfl) (.sort rfl)) (.lam (.sort rfl) (.bvar rfl))
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vIdPropTy, VExpr.hasConst]) (by simp [vIdPropVal, VExpr.hasConst])
    ⟨.imax (.succ .zero) (.succ .zero), .forallEDF (hPropB5 []).toIsDefEq (hPropB5 _).toIsDefEq⟩
    (.lamDF (by decide) (hPropB5 []) (.bvar .zero))
  obtain ⟨hS6B, hS6U, _, _, hTr6, hLe56, hBud56⟩ := hS6
  let e6 := (e5.addConstRaw vIdPropNm ⟨0, vIdPropTy⟩).addDefEq
    ⟨0, .const vIdPropNm [], vIdPropVal, vIdPropTy⟩
  let b6 : VBudget :=
    { okConst := fun c us => if c = vIdPropNm then True else b5.okConst c us
    , okDefEq := fun d us => if d = ⟨0, .const vIdPropNm [], vIdPropVal, vIdPropTy⟩ then True
        else b5.okDefEq d us }
  -- Step 7: `thm idProp_true : idProp True := True.intro`
  let vThmNm := VName.mkStr1 "idProp_true"
  let vThmTy : VExpr := .app (.const vIdPropNm []) (.const vNameTrue [])
  have hLe26 : e2.LE e6 := VEnv.le_trans hLe23 (VEnv.le_trans hLe34 (VEnv.le_trans hLe45 hLe56))
  have hBud36 : b3.LE b6 :=
    ⟨fun c us h => hBud56.1 _ _ (hBud45.1 _ _ (hBud34.1 _ _ h)),
     fun d us h => hBud56.2 _ _ (hBud45.2 _ _ (hBud34.2 _ _ h))⟩
  have hThmFresh : e6.constants vThmNm = none := by
    have h1 : vThmNm ≠ vIdPropNm := VName.mkStr1_ne_of_ne (by decide)
    have h2 : vThmNm ≠ vAppNm := VName.mkStr1_ne_of_ne (by decide)
    have h3 : vThmNm ≠ vIdBoolNm := VName.mkStr1_ne_of_ne (by decide)
    simp only [e6, e5, e4, VEnv.addDefEq, VEnv.addConstRaw, h1, h2, h3, ↓reduceIte]
    exact addInduct_none_of_root' (addInduct_none_of_root'
      (addInduct_none_of_root' rfl (rk := "idProp_true") rfl vFalseDecl_roots_cw (by decide))
      (rk := "idProp_true") rfl vTrueDecl_roots_cw (by decide))
      (rk := "idProp_true") rfl vBoolDecl_roots_cw (by decide)
  have hTC6 : e6.constants vNameTrue = some ⟨0, .sort .zero⟩ := hLe26.1 _ _ hTrueConst2
  have hTI6 : e6.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ :=
    hLe26.1 _ _ hTrueIntroConst2
  have hTrueTyB6 : HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      (.const vNameTrue []) (.sort .zero) := sf_constB0 hTC6 (hBud36.1 _ _ hOkTrue3)
  have hTrueIntroB6 : HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      (.const vNameTrueIntro []) (.const vNameTrue []) :=
    sf_constB0 hTI6 (hBud36.1 _ _ hOkTrueIntro3)
  have hIdPUnf6 : IsDefEqB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      (.const vIdPropNm []) vIdPropVal vIdPropTy := by
    have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := b6) (env := e6)
      (U := 0) (v := fun _ => 0) (Γ := []) (ls := [])
      (df := ⟨0, .const vIdPropNm [], vIdPropVal, vIdPropTy⟩)
      (Or.inr rfl) rfl (fun _ h => nomatch h) (by simp [b6])
    simpa [vIdPropVal, vIdPropTy, VExpr.instL, VLevel.inst] using h0
  have hIdPTrueEq : IsDefEqB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      vThmTy (.const vNameTrue []) (.sort .zero) := by
    have h1 := IsDefEqB.appDF hIdPUnf6 hTrueTyB6
    have h2 : IsDefEqB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
        (.app vIdPropVal (.const vNameTrue [])) (.const vNameTrue []) (.sort .zero) :=
      .beta (u := .succ .zero) (by decide) (.sortDF trivial trivial (fun _ => rfl) (by decide))
        (.bvar .zero) hTrueTyB6
    exact .trans h1 h2
  have hThmValB6 : HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      (.const vNameTrueIntro []) vThmTy :=
    .defeq (by decide) (.symm hIdPTrueEq) hTrueIntroB6
  let tv7 : LkTheoremVal :=
    { toConstantVal :=
        { name := lkStrName1 "idProp_true", levelParams := []
        , type := .app (.const (lkStrName1 "idProp") []) (.const (lkStrName1 "True") []) }
    , value := .const (lkStrName2 "True" "intro") [], all := [] }
  have hS7 := sf_addThm0_step (bud := b6) (lkenv := _) (env := e6)
    (tv := tv7) (ty' := vThmTy) (val' := .const vNameTrueIntro [])
    hTr6 rfl hThmFresh
    (respectsStdHooks_of_root_ne (root := "idProp_true")
      (fun c hc => by simp [declDeclaredNames] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (.app (.const rfl) (.const rfl)) (.const rfl)
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vThmTy, VExpr.hasConst, hTC6,
      show e6.constants vIdPropNm = some ⟨0, vIdPropTy⟩ by
        simp [e6, VEnv.addDefEq, VEnv.addConstRaw]])
    (by simp [VExpr.hasConst, hTI6])
    (IsDefEqB.refl_l hIdPTrueEq).toIsDefEq hThmValB6
  obtain ⟨hS7B, hS7U, _, _, hLe67, _⟩ := hS7
  have hFalseFinal : (e6.addConstRaw vThmNm ⟨0, vThmTy⟩).constants stdFalseName =
      some ⟨0, .sort .zero⟩ :=
    (VEnv.le_trans hLe12 (VEnv.le_trans hLe26 hLe67)).1 _ _ hFConst1
  exact ⟨_, _, _,
    .cons hS1B (.cons hS2B (.cons hS3B (.cons hS4B (.cons hS5B (.cons hS6B (.cons hS7B .nil)))))),
    .cons hS1U (.cons hS2U (.cons hS3U (.cons hS4U (.cons hS5U (.cons hS6U (.cons hS7U .nil)))))),
    hFalseFinal⟩

public section

/-- Witness 1 bounded (`Sort 0..8`, `0` extra hypotheses beyond `std3`!) single-file acceptance
sequence admitting all 7 declarations of `sfWitness1Decls` including `False : Prop`! -/
theorem sfWitness1_seqB8 :
    ∃ (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        sfWitness1Decls bud' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  obtain ⟨bud', lk', e', hB, _, hF⟩ := sfW1_chain
  exact ⟨bud', lk', e', hB, hF⟩

/-- Witness 1 unbounded (`WFStd3StdHooks`) single-file acceptance sequence admitting all 7
declarations of `sfWitness1Decls` including `False : Prop`! -/
theorem sfWitness1_seqStd3 :
    ∃ (lk' : LkEnv) (e' : SpecVEnv),
      LkSingleFileSeqStd3 {} Spec.VEnv.empty sfWitness1Decls lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  obtain ⟨_, lk', e', _, hU, hF⟩ := sfW1_chain
  exact ⟨lk', e', hU, hF⟩

end

public section

/-! ## 4. Concrete Witness 2 — Live Mode-V JIT (`trusted_mv_ptr = .ptr 1`, `progCopyXor`) -/

@[expose] def sfW2EncExprs (pN inN outN : Nat) : List SfExprEnc :=
  [ .sort 0, .sort 1, .const 2 [], .forallE 13 2 2, .const 5 [], .forallE 14 2 4
  , .forallE 13 2 5, .bvar 0, .bvar 1, .bvar 2, .forallE 14 8 0, .forallE 13 7 10
  , .sort 2, .forallE 20 12 11, .const 7 [2], .app 14 8, .app 15 7, .app 16 7
  , .forallE 13 7 17, .forallE 20 12 18, .forallE 17 2 0, .forallE 16 2 20
  , .forallE 15 2 21, .const 9 [], .app 23 9, .app 24 8, .app 25 7
  , .litNatBig pN, .litNat inN, .litNat 8, .app 23 27, .app 30 28, .app 31 29
  , .forallE 18 26 4, .forallE 17 2 33, .forallE 16 2 34, .forallE 15 2 35
  , .const 6 [], .litNat 4, .litNat outN, .app 37 38, .app 40 39
  , .lam 18 26 41, .lam 17 2 42, .lam 16 2 43, .lam 15 2 44, .const 10 []
  , .const 11 [], .app 47 27, .app 48 28, .app 49 29, .app 50 46
  , .const 7 [1], .app 52 4, .app 53 51, .app 54 41, .const 8 [1], .app 56 4, .app 57 41 ]

@[expose] def sfW2MvEncExprs (pN inN outN : Nat) : List SfExprEnc :=
  [ .sort 0, .sort 1, .const 1 [], .forallE 9 2 2, .const 4 [], .forallE 10 2 4
  , .forallE 9 2 5, .const 5 [], .const 6 [], .forallE 13 2 0, .forallE 12 2 9
  , .forallE 11 2 10, .litNatBig pN, .litNat inN, .litNat 8, .app 8 12, .app 15 13, .app 16 14
  , .bvar 0, .bvar 1, .bvar 2, .app 8 20, .app 21 19, .app 22 18
  , .forallE 14 23 4, .forallE 13 2 24, .forallE 12 2 25, .forallE 11 2 26
  , .litNat 4, .litNat outN, .app 7 28, .app 30 29
  , .lam 14 23 31, .lam 13 2 32, .lam 12 2 33, .lam 11 2 34 ]

@[expose] def sfW2EncNames : List SfNameEnc :=
  [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ", .str 0 "Pair"
  , .str 5 "mk", .str 0 "Eq", .str 7 "refl", .str 0 "CallSafe", .str 9 "mk_copyxor"
  , .str 0 "evalWpLqb0", .str 0 "test_copyxor", .str 0 "a", .str 0 "b", .str 0 "p"
  , .str 0 "i", .str 0 "s", .str 0 "h", .str 0 "u", .str 0 "α" ]

@[expose] def sfW2EncDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])], .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 6)])], .inductDecl [19] 2 0 [(7, 13, [(8, 19)])]
  , .inductDecl [] 0 0 [(9, 22, [(10, 32)])], .defnDecl 11 [] 36 45 2 1 1, .thmDecl 12 [] 55 58 ]

/-- Concrete untrusted flat `LKSF` byte stream (`ins[0]`, `0` host pointers, `0` Mode-V fields!)
for Witness 2: declares `False : Prop`, `Nat`, `Pair`, `Eq.{u}`, 3-index singleton `CallSafe`
(`mk_copyxor : CallSafe progCopyXor sampleInBuf 8`), `evalWpLqb0`, and `test_copyxor`. -/
@[expose] def sfWitness2FileBytes : List UInt8 :=
  encLksfStream sfW2EncNames [.zero, .succ 0, .param 19]
    (sfW2EncExprs (encodeMod0 progCopyXor) sampleInBuf sampleOutBuf) sfW2EncDecls

/-- Separate caller-owned trusted `LKMV` Mode-V config/pin buffer (`ins[1]`), prefixed by exact
8-byte LE `total_len` + `LKMV` magic (`0x564D4B4C`) pinning ALL 8 symbols (`Nat`, `Nat.zero`,
`Nat.succ`, `Pair`, `Pair.mk`, `CallSafe`, `CallSafe.mk_copyxor`, `evalWpLqb0`) strictly outside
untrusted `ins[0]`. -/
@[expose] def sfWitness2MvBytes : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ", .str 0 "Pair", .str 4 "mk"
    , .str 0 "CallSafe", .str 6 "mk_copyxor", .str 0 "evalWpLqb0", .str 0 "a", .str 0 "b"
    , .str 0 "p", .str 0 "i", .str 0 "s", .str 0 "h" ]
  let levels : List SfLevelEnc := [.zero, .succ 0]
  let pins : List SfPinEnc :=
    [ .induct 1 [] 1 0 0 [1] [2, 3] 0 1
    , .ctor 2 [] 2 1 0 0 0 0
    , .ctor 3 [] 3 1 1 0 1 0
    , .induct 4 [] 1 0 0 [4] [5] 0 0
    , .ctor 5 [] 6 4 0 0 2 0
    , .induct 6 [] 11 0 3 [6] [7] 0 0
    , .ctor 7 [] 17 6 0 0 0 0
    , .defn 8 [] 27 35 2 1 1 ]
  encLkmvBlob names levels (sfW2MvEncExprs (encodeMod0 progCopyXor) sampleInBuf sampleOutBuf)
    { evalWpName := 8, prodMkHead := 7, csHead := 8, pins := pins }

/-- Concrete `NativeInputs` for Witness 2 (`#[sfWitness2FileBytes, sfWitness2MvBytes]`). -/
@[expose] def sfWitness2Ins : NativeInputs := #[sfWitness2FileBytes, sfWitness2MvBytes]

/-- Exact `LkDefinitionVal` for `evalWpLqb0` shared between `sfWitness2Decls` and
`sfWitness2MvSpec.pins`. -/
@[expose] def sfWitness2EvalWpDefn : LkDefinitionVal :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let ePair := LkExpr.const (lkStrName1 "Pair") []
  let eCsApp := LkExpr.app (.app (.app (.const (lkStrName1 "CallSafe") []) (.bvar 2)) (.bvar 1))
    (.bvar 0)
  let eOut := LkExpr.app (.app (.const (lkStrName2 "Pair" "mk") []) (.lit (.natVal 4)))
    (.lit (.natVal sampleOutBuf))
  { toConstantVal :=
      { name := lkStrName1 "evalWpLqb0", levelParams := []
      , type := .forallE (lkStrName1 "p") eNat (.forallE (lkStrName1 "i") eNat
          (.forallE (lkStrName1 "s") eNat (.forallE (lkStrName1 "h") eCsApp ePair .default)
            .default) .default) .default }
  , value := .lam (lkStrName1 "p") eNat (.lam (lkStrName1 "i") eNat
      (.lam (lkStrName1 "s") eNat (.lam (lkStrName1 "h") eCsApp eOut .default) .default)
      .default) .default
  , hints := .regularHint 1#32, safety := .safeDef, all := [] }

@[expose] def sfW2DeclNat : LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  .inductDecl [] 0
    [ { name := lkStrName1 "Nat", type := .sort (.succ .zero)
      , ctors :=
          [ { name := lkStrName2 "Nat" "zero", type := eNat }
          , { name := lkStrName2 "Nat" "succ"
            , type := .forallE (lkStrName1 "a") eNat eNat .default } ] } ] false

@[expose] def sfW2DeclPair : LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  .inductDecl [] 0
    [ { name := lkStrName1 "Pair", type := .sort (.succ .zero)
      , ctors :=
          [ { name := lkStrName2 "Pair" "mk"
            , type := .forallE (lkStrName1 "a") eNat (.forallE (lkStrName1 "b") eNat
                (.const (lkStrName1 "Pair") []) .default) .default } ] } ] false

@[expose] def sfW2DeclEq : LkDecl :=
  let uLv := LkLevel.param (lkStrName1 "u")
  .inductDecl [lkStrName1 "u"] 2
    [ { name := lkStrName1 "Eq"
      , type := .forallE (lkStrName1 "α") (.sort uLv) (.forallE (lkStrName1 "a") (.bvar 0)
          (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default
      , ctors :=
          [ { name := lkStrName2 "Eq" "refl"
            , type := .forallE (lkStrName1 "α") (.sort uLv) (.forallE (lkStrName1 "a") (.bvar 0)
                (.app (.app (.app (.const (lkStrName1 "Eq") [uLv]) (.bvar 1)) (.bvar 0))
                  (.bvar 0)) .default) .default } ] } ] false

/-- 3-index singleton `CallSafe : Nat → Nat → Nat → Prop` inhabited ONLY at
`(encodeMod0 progCopyXor, sampleInBuf, 8)` via nullary constructor `CallSafe.mk_copyxor`. -/
@[expose] def sfW2DeclCs : LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  .inductDecl [] 0
    [ { name := lkStrName1 "CallSafe"
      , type := .forallE (lkStrName1 "p") eNat (.forallE (lkStrName1 "i") eNat
          (.forallE (lkStrName1 "s") eNat (.sort .zero) .default) .default) .default
      , ctors :=
          [ { name := lkStrName2 "CallSafe" "mk_copyxor"
            , type := .app (.app (.app (.const (lkStrName1 "CallSafe") [])
                (.lit (.natVal (encodeMod0 progCopyXor)))) (.lit (.natVal sampleInBuf)))
                (.lit (.natVal 8)) } ] } ] false

@[expose] def sfW2DeclsOf (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 :
    LkName) (pN inN outN : Nat) : List LkDecl :=
  let eNat := LkExpr.const n2 []; let ePair := LkExpr.const n5 []
  let eEqU := LkExpr.const n7 [.param n19]; let eCs := LkExpr.const n9 []
  let eCsApp := LkExpr.app (.app (.app eCs (.bvar 2)) (.bvar 1)) (.bvar 0)
  let eCsMkTy := LkExpr.app (.app (.app eCs (.lit (.natVal pN))) (.lit (.natVal inN)))
    (.lit (.natVal 8))
  let eOut := LkExpr.app (.app (.const n6 []) (.lit (.natVal 4))) (.lit (.natVal outN))
  let eEval := LkExpr.app (.app (.app (.app (.const n11 []) (.lit (.natVal pN)))
    (.lit (.natVal inN))) (.lit (.natVal 8))) (.const n10 [])
  [ .inductDecl [] 0 [{ name := n1, type := .sort .zero, ctors := [] }] false
  , .inductDecl [] 0
      [ { name := n2, type := .sort (.succ .zero)
        , ctors :=
            [ { name := n3, type := eNat }
            , { name := n4, type := .forallE n13 eNat eNat .default } ] } ] false
  , .inductDecl [] 0
      [ { name := n5, type := .sort (.succ .zero)
        , ctors :=
            [ { name := n6
              , type := .forallE n13 eNat (.forallE n14 eNat ePair .default) .default } ] } ] false
  , .inductDecl [n19] 2
      [ { name := n7
        , type := .forallE n20 (.sort (.param n19)) (.forallE n13 (.bvar 0)
            (.forallE n14 (.bvar 1) (.sort .zero) .default) .default) .default
        , ctors :=
            [ { name := n8
              , type := .forallE n20 (.sort (.param n19)) (.forallE n13 (.bvar 0)
                  (.app (.app (.app eEqU (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default } ] } ]
      false
  , .inductDecl [] 0
      [ { name := n9
        , type := .forallE n15 eNat (.forallE n16 eNat (.forallE n17 eNat (.sort .zero) .default)
            .default) .default
        , ctors := [{ name := n10, type := eCsMkTy }] } ] false
  , .defnDecl
      { toConstantVal :=
          { name := n11, levelParams := []
          , type := .forallE n15 eNat (.forallE n16 eNat (.forallE n17 eNat
              (.forallE n18 eCsApp ePair .default) .default) .default) .default }
      , value := .lam n15 eNat (.lam n16 eNat (.lam n17 eNat
          (.lam n18 eCsApp eOut .default) .default) .default) .default
      , hints := .regularHint 1#32, safety := .safeDef, all := [] }
  , .thmDecl
      { toConstantVal :=
          { name := n12, levelParams := []
          , type := .app (.app (.app (.const n7 [.succ .zero]) ePair) eEval) eOut }
      , value := .app (.app (.const n8 [.succ .zero]) ePair) eOut, all := [] } ]

/-- Exact 7-declaration `List LkDecl` decoded from `sfWitness2FileBytes`. -/
@[expose] def sfWitness2Decls : List LkDecl :=
  sfW2DeclsOf (lkStrName1 "False") (lkStrName1 "Nat") (lkStrName2 "Nat" "zero")
    (lkStrName2 "Nat" "succ") (lkStrName1 "Pair") (lkStrName2 "Pair" "mk") (lkStrName1 "Eq")
    (lkStrName2 "Eq" "refl") (lkStrName1 "CallSafe") (lkStrName2 "CallSafe" "mk_copyxor")
    (lkStrName1 "evalWpLqb0") (lkStrName1 "test_copyxor") (lkStrName1 "a") (lkStrName1 "b")
    (lkStrName1 "p") (lkStrName1 "i") (lkStrName1 "s") (lkStrName1 "h") (lkStrName1 "u")
    (lkStrName1 "α") (encodeMod0 progCopyXor) sampleInBuf sampleOutBuf

@[expose] def sfW2MvSpecOf (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : LkName)
    (pN inN outN : Nat) : LkSfModeVBlob :=
  let eNat := LkExpr.const n1 []
  let ePair := LkExpr.const n4 []
  let eCsTy := LkExpr.forallE n11 eNat (.forallE n12 eNat
    (.forallE n13 eNat (.sort .zero) .default) .default) .default
  let eCsApp := LkExpr.app (.app (.app (.const n6 []) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let eCsMkTy := LkExpr.app (.app (.app (.const n6 []) (.lit (.natVal pN))) (.lit (.natVal inN)))
    (.lit (.natVal 8))
  let eOut := LkExpr.app (.app (.const n5 []) (.lit (.natVal 4))) (.lit (.natVal outN))
  let pInd (nm : LkName) (ty : LkExpr) (nidx : Nat) (cts : List LkName) (recB : Bool) :
      LkSfPinSpec :=
    { name := nm, pinKind := 2
    , expected := .inductInfo
        { toConstantVal := { name := nm, levelParams := [], type := ty }
        , numParams := 0, numIndices := nidx, all := [nm], ctors := cts, numNested := 0
        , isRec := recB, isUnsafe := false } }
  let pCtor (nm : LkName) (ty : LkExpr) (ind : LkName) (ci nf : Nat) : LkSfPinSpec :=
    { name := nm, pinKind := 3
    , expected := .ctorInfo
        { toConstantVal := { name := nm, levelParams := [], type := ty }
        , induct := ind, cidx := ci, numParams := 0, numFields := nf, isUnsafe := false } }
  { rslWpName := none, evalWpName := some n8, resOkHead := none
  , prodMkHead := some (.const n5 []), csWithinHead := none, csHead := some (.const n6 [])
  , pins :=
      [ pInd n1 (.sort (.succ .zero)) 0 [n2, n3] true
      , pCtor n2 eNat n1 0 0
      , pCtor n3 (.forallE n9 eNat eNat .default) n1 1 1
      , pInd n4 (.sort (.succ .zero)) 0 [n5] false
      , pCtor n5 (.forallE n9 eNat (.forallE n10 eNat ePair .default) .default) n4 0 2
      , pInd n6 eCsTy 3 [n7] false
      , pCtor n7 eCsMkTy n6 0 0
      , { name := n8, pinKind := 1
        , expected := .defnInfo
            { toConstantVal :=
                { name := n8, levelParams := []
                , type := .forallE n11 eNat (.forallE n12 eNat (.forallE n13 eNat
                    (.forallE n14 eCsApp ePair .default) .default) .default) .default }
            , value := .lam n11 eNat (.lam n12 eNat (.lam n13 eNat
                (.lam n14 eCsApp eOut .default) .default) .default) .default
            , hints := .regularHint 1#32, safety := .safeDef, all := [] } } ] }

/-- Exact decoded `LkSfModeVBlob` from `sfWitness2MvBytes` pinning ALL 8 symbols (`Nat`,
`Nat.zero`, `Nat.succ`, `Pair`, `Pair.mk`, `CallSafe`, `CallSafe.mk_copyxor`, `evalWpLqb0`). -/
@[expose] def sfWitness2MvSpec : LkSfModeVBlob :=
  sfW2MvSpecOf (lkStrName1 "Nat") (lkStrName2 "Nat" "zero") (lkStrName2 "Nat" "succ")
    (lkStrName1 "Pair") (lkStrName2 "Pair" "mk") (lkStrName1 "CallSafe")
    (lkStrName2 "CallSafe" "mk_copyxor") (lkStrName1 "evalWpLqb0") (lkStrName1 "a")
    (lkStrName1 "b") (lkStrName1 "p") (lkStrName1 "i") (lkStrName1 "s") (lkStrName1 "h")
    (encodeMod0 progCopyXor) sampleInBuf sampleOutBuf

private theorem sfWitness2MvBytes_length :
    32 ≤ sfWitness2MvBytes.length ∧ sfWitness2MvBytes.length ≤ 4096 := by
  have hlim := sfNatLimbsAux_length_le 64 (encodeMod0 progCopyXor)
  simp only [sfWitness2MvBytes, sfW2MvEncExprs, encLkmvBlob, sfPu64, sfPu32, sfPu8, sfPstr,
    sfPidxList, sfEncName, sfEncLevel, sfEncExpr, sfEncCval, sfEncPin, List.length_append,
    List.length_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, sfMap_const8_sum]
  have hN : ("Nat".toUTF8.data.toList.length + "zero".toUTF8.data.toList.length +
      "succ".toUTF8.data.toList.length + "Pair".toUTF8.data.toList.length +
      "mk".toUTF8.data.toList.length + "CallSafe".toUTF8.data.toList.length +
      "mk_copyxor".toUTF8.data.toList.length + "evalWpLqb0".toUTF8.data.toList.length +
      "a".toUTF8.data.toList.length + "b".toUTF8.data.toList.length +
      "p".toUTF8.data.toList.length + "i".toUTF8.data.toList.length +
      "s".toUTF8.data.toList.length + "h".toUTF8.data.toList.length) ≤ 128 := by decide
  omega

private theorem sfW2FileLen_le (progN : Nat) :
    (encLksfStream sfW2EncNames [.zero, .succ 0, .param 19]
      (sfW2EncExprs progN sampleInBuf sampleOutBuf) sfW2EncDecls).length ≤ 65536 := by
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hNames : (sfW2EncNames.flatMap sfEncName).length ≤ 512 := by
    simp only [sfW2EncNames, sfEncName, sfPstr, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hLvls : ([SfLevelEnc.zero, .succ 0, .param 19].flatMap sfEncLevel).length ≤ 64 := by
    simp only [sfEncLevel, List.length_flatMap, List.length_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, h8, h32]; decide
  have hDecls : (sfW2EncDecls.flatMap sfEncDecl).length ≤ 512 := by
    simp only [sfW2EncDecls, sfEncDecl, sfEncCval, sfPidxList, List.length_flatMap,
      List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32, h64]
    decide
  have hExprs :
      ((sfW2EncExprs progN sampleInBuf sampleOutBuf).flatMap sfEncExpr).length ≤ 30503 :=
    sfFlatMap_expr_len_le _ rfl
  simp only [encLksfStream, List.length_append, h32, Nat.add_assoc]
  exact (by omega : ∀ a b c d, a ≤ 512 → b ≤ 64 → c ≤ 30503 → d ≤ 512 →
    4 + (4 + (4 + (4 + (4 + (a + (b + (c + d))))))) ≤ 65536) _ _ _ _ hNames hLvls hExprs hDecls

private theorem sfWitness2FileBytes_length_le : sfWitness2FileBytes.length ≤ 65536 :=
  sfW2FileLen_le (encodeMod0 progCopyXor)

private theorem sfWitness2MvBytes_hdr :
    decodeU64LE sfWitness2MvBytes = sfWitness2MvBytes.length := by
  have hlt : sfWitness2MvBytes.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt sfWitness2MvBytes_length.2 (by decide)
  unfold sfWitness2MvBytes at hlt ⊢; dsimp only at hlt ⊢
  exact decodeU64LE_encLkmvBlob _ _ _ _ hlt

/-- Witness 2 satisfies `LkSfArenaModeVDom slabLen sfWitness2MvBytes extra` for any valid slab
size `4096 ≤ slabLen` fitting inside `maxNativeArenaBytes`! -/
theorem sfWitness2_modeVDom_true {slabLen : Nat} (hmin : 4096 ≤ slabLen)
    (hmax : sfWitness2FileBytes.length + sfWitness2MvBytes.length + (slabLen + 8) ≤
      maxNativeArenaBytes)
    {extra : NativeDom} (hextra : extra sfWitness2Ins = true) :
    LkSfArenaModeVDom slabLen sfWitness2MvBytes extra sfWitness2Ins = true := by
  unfold LkSfArenaModeVDom lkSfArenaDom nativeArenaDom NativeAbi.guardDom
  simp only [Bool.and_eq_true, decide_eq_true_eq, hextra, and_true]
  refine ⟨⟨⟨lkSfArenaAbiModeV_wellFormed_two slabLen, ?_⟩, hmin⟩, ?_⟩
  · simpa [sfWitness2Ins, lkSfArenaAbiModeV, NativeAbi.ofArgs] using hmax
  · exact ⟨rfl, rfl, sfWitness2MvBytes_length.1,
      Nat.le_trans sfWitness2MvBytes_length.2 (by decide), sfWitness2MvBytes_hdr⟩

/-- Concrete Witness 2 Mode-V arena domain proof at default `slabLen = 1048576` (`1` MiB). -/
theorem sfWitness2_modeVDom_true_default {extra : NativeDom} (hextra : extra sfWitness2Ins = true) :
    LkSfArenaModeVDom lkSfDefaultSlabLen sfWitness2MvBytes extra sfWitness2Ins = true :=
  sfWitness2_modeVDom_true (by decide)
    (Nat.le_trans
      (Nat.add_le_add_right
        (Nat.add_le_add sfWitness2FileBytes_length_le sfWitness2MvBytes_length.2)
        (lkSfDefaultSlabLen + 8))
      (by decide))
    hextra

private theorem sfW2_eval_exprs_param (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16
    n17 n18 n19 n20 : LkName) (pN inN outN : Nat) :
    let ns : Array LkName :=
      #[ n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19
       , n20 ]
    let ls : Array LkLevel := #[.zero, .succ .zero, .param n19]
    (do let es ← sfEvalExprsAux ns ls (sfW2EncExprs pN inN outN) #[]
        sfW2EncDecls.mapM (sfEvalDeclOne ns es)) =
      some (sfW2DeclsOf n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20
        pN inN outN) := by
  intro ns ls
  rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, sfEvalExprsAux_eq_rev]; rfl

private theorem sfW2_eval_mv_param (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : LkName)
    (pN inN outN : Nat) :
    let ns : Array LkName :=
      #[n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14]
    let ls : Array LkLevel := #[.zero, .succ .zero]
    let pins : List SfPinEnc :=
      [ .induct 1 [] 1 0 0 [1] [2, 3] 0 1, .ctor 2 [] 2 1 0 0 0 0, .ctor 3 [] 3 1 1 0 1 0
      , .induct 4 [] 1 0 0 [4] [5] 0 0, .ctor 5 [] 6 4 0 0 2 0, .induct 6 [] 11 0 3 [6] [7] 0 0
      , .ctor 7 [] 17 6 0 0 0 0, .defn 8 [] 27 35 2 1 1 ]
    (do let es ← sfEvalExprsAux ns ls (sfW2MvEncExprs pN inN outN) #[]
        let rslNm ← sfOptTableGet ns lkSfNoIdx; let evNm ← sfOptTableGet ns 8
        let roHd ← sfOptTableGet es lkSfNoIdx; let pmHd ← sfOptTableGet es 7
        let cwHd ← sfOptTableGet es lkSfNoIdx; let csHd ← sfOptTableGet es 8
        let ps ← pins.mapM (sfEvalPin ns es)
        some { rslWpName := rslNm, evalWpName := evNm, resOkHead := roHd, prodMkHead := pmHd
             , csWithinHead := cwHd, csHead := csHd, pins := ps }) =
      some (sfW2MvSpecOf n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 pN inN outN) := by
  intro ns ls pins
  rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, sfEvalExprsAux_eq_rev]; rfl

/-- Exact pure-Lean `LKSF` decoding theorem for Witness 2 (`sfWitness2Decls ≠ []`, length `7`,
contains `False : Prop`, and `sfDeclsOf sfWitness2Ins = sfWitness2Decls`). -/
theorem sfWitness2_decode_ok :
    decodeLksfStream sfWitness2FileBytes = some sfWitness2Decls ∧
    sfWitness2Decls ≠ [] ∧ sfWitness2Decls.length = 7 ∧
    sfWitness1FalseDecl ∈ sfWitness2Decls ∧ sfDeclsOf sfWitness2Ins = sfWitness2Decls := by
  have hdec : decodeLksfStream sfWitness2FileBytes = some sfWitness2Decls := by
    unfold sfWitness2FileBytes
    rw [decodeLksfStream_encLksfStream_of_bool _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    unfold sfEvalLksf
    have hNs : sfEvalNamesAux sfW2EncNames #[] =
        some #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
              , lkStrName2 "Nat" "succ", lkStrName1 "Pair", lkStrName2 "Pair" "mk"
              , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "CallSafe"
              , lkStrName2 "CallSafe" "mk_copyxor", lkStrName1 "evalWpLqb0"
              , lkStrName1 "test_copyxor", lkStrName1 "a", lkStrName1 "b", lkStrName1 "p"
              , lkStrName1 "i", lkStrName1 "s", lkStrName1 "h", lkStrName1 "u"
              , lkStrName1 "α" ] := by
      simp only [lkStrName1, lkStrName2, byteArray_toList_eq_data_toList]; rfl
    have hLs : ∀ n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20,
        sfEvalLevelsAux #[n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15,
          n16, n17, n18, n19, n20] [.zero, .succ 0, .param 19] #[] =
          some #[.zero, .succ .zero, .param n19] :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
    rw [ite_eq_right (fun h => absurd h (by decide)), hNs, sf_opt_bind_some, hLs, sf_opt_bind_some]
    rw [sfW2_eval_exprs_param .anonymous (lkStrName1 "False") (lkStrName1 "Nat")
      (lkStrName2 "Nat" "zero") (lkStrName2 "Nat" "succ") (lkStrName1 "Pair")
      (lkStrName2 "Pair" "mk") (lkStrName1 "Eq") (lkStrName2 "Eq" "refl") (lkStrName1 "CallSafe")
      (lkStrName2 "CallSafe" "mk_copyxor") (lkStrName1 "evalWpLqb0") (lkStrName1 "test_copyxor")
      (lkStrName1 "a") (lkStrName1 "b") (lkStrName1 "p") (lkStrName1 "i") (lkStrName1 "s")
      (lkStrName1 "h") (lkStrName1 "u") (lkStrName1 "α")
      (encodeMod0 progCopyXor) sampleInBuf sampleOutBuf]; rfl
  refine ⟨hdec, by simp [sfWitness2Decls, sfW2DeclsOf], rfl, List.mem_cons_self, ?_⟩
  change (decodeLksfStream sfWitness2FileBytes).getD [] = sfWitness2Decls; rw [hdec]; rfl

/-- Exact pure-Lean `LKMV` trusted Mode-V blob decoding theorem for Witness 2 (matching
`SingleFile/Decode.lean` Lean `4.38.0` 7-flag `InductiveVal` ABI, `LkSfArenaModeVDom` header length
check, and all 8 trusted pins!). -/
theorem sfWitness2_mv_decode_ok :
    decodeLkmvBlob sfWitness2MvBytes = some sfWitness2MvSpec ∧
    decodeU64LE sfWitness2MvBytes = sfWitness2MvBytes.length ∧
    sfWitness2MvSpec.evalWpName = some (lkStrName1 "evalWpLqb0") ∧
    sfWitness2MvSpec.prodMkHead = some (.const (lkStrName2 "Pair" "mk") []) ∧
    sfWitness2MvSpec.csHead = some (.const (lkStrName1 "CallSafe") []) ∧
    sfWitness2MvSpec.pins.length = 8 := by
  have hdec : decodeLkmvBlob sfWitness2MvBytes = some sfWitness2MvSpec := by
    have hmax : sfWitness2MvBytes.length ≤ 16777216 :=
      Nat.le_trans sfWitness2MvBytes_length.2 (by decide)
    unfold sfWitness2MvBytes at hmax ⊢; dsimp only at hmax ⊢
    rw [decodeLkmvBlob_encLkmvBlob_of_bool _ _ _ _ (by decide) (by decide) (by decide)
      (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide, hmax⟩]
    unfold sfEvalLkmv
    have hNs : sfEvalNamesAux
        [ .anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ", .str 0 "Pair", .str 4 "mk"
        , .str 0 "CallSafe", .str 6 "mk_copyxor", .str 0 "evalWpLqb0", .str 0 "a", .str 0 "b"
        , .str 0 "p", .str 0 "i", .str 0 "s", .str 0 "h" ] #[] =
        some #[ .anonymous, lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"
              , lkStrName1 "Pair", lkStrName2 "Pair" "mk", lkStrName1 "CallSafe"
              , lkStrName2 "CallSafe" "mk_copyxor", lkStrName1 "evalWpLqb0", lkStrName1 "a"
              , lkStrName1 "b", lkStrName1 "p", lkStrName1 "i", lkStrName1 "s"
              , lkStrName1 "h" ] := by
      simp only [lkStrName1, lkStrName2, byteArray_toList_eq_data_toList]; rfl
    have hLs : ∀ n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14,
        sfEvalLevelsAux #[n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14]
          [.zero, .succ 0] #[] = some #[.zero, .succ .zero] :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
    rw [ite_eq_right (fun h => absurd h (by decide)), hNs, sf_opt_bind_some, hLs, sf_opt_bind_some]
    rw [sfW2_eval_mv_param .anonymous (lkStrName1 "Nat") (lkStrName2 "Nat" "zero")
      (lkStrName2 "Nat" "succ") (lkStrName1 "Pair") (lkStrName2 "Pair" "mk") (lkStrName1 "CallSafe")
      (lkStrName2 "CallSafe" "mk_copyxor") (lkStrName1 "evalWpLqb0") (lkStrName1 "a")
      (lkStrName1 "b") (lkStrName1 "p") (lkStrName1 "i") (lkStrName1 "s") (lkStrName1 "h")
      (encodeMod0 progCopyXor) sampleInBuf sampleOutBuf]; rfl
  exact ⟨hdec, sfWitness2MvBytes_hdr, rfl, rfl, rfl, rfl⟩

end

private def vNamePair1 : VName := VName.mkStr1 "Pair"
private def vNamePairMk1 : VName := VName.mkStr2 "Pair" "mk"
private def vNameCs1 : VName := VName.mkStr1 "CallSafe"
private def vNameCsMk1 : VName := VName.mkStr2 "CallSafe" "mk_copyxor"
private def vCsIdxP : VExpr := trNatLit (encodeMod0 progCopyXor)
private def vCsIdxI : VExpr := trNatLit sampleInBuf
private def vCsIdxS : VExpr := trNatLit 8

private def vPair1Decl : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
  , types :=
      [{ name := vNamePair1, indices := []
       , ctors := [{ name := vNamePairMk1, fields := [.const vNameNat [], .const vNameNat []]
                   , fieldSorts := [.succ .zero, .succ .zero], indices := [] }] }] }

private def vCs1Decl : VInductDecl :=
  { uvars := 0, params := [], level := .zero, largeElim := true, isK := true
  , types :=
      [{ name := vNameCs1
       , indices := [.const vNameNat [], .const vNameNat [], .const vNameNat []]
       , ctors := [{ name := vNameCsMk1, fields := [], fieldSorts := []
                   , indices := [vCsIdxP, vCsIdxI, vCsIdxS] }] }] }

private theorem vPair1Decl_roots_cw :
    ∀ nm ∈ vPair1Decl.allDeclaredNames, vNameRoot nm = some "Pair".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [vPair1Decl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩

private theorem vCs1Decl_roots_cw :
    ∀ nm ∈ vCs1Decl.allDeclaredNames, vNameRoot nm = some "CallSafe".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [vCs1Decl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩

private abbrev sfW2B (b : VBudget) (vd : VInductDecl) (ok : List Nat → Prop := fun _ => True) :
    VBudget := addInductBudget (InBound := fun k => k ≤ 8) b vd ok
private abbrev sfW2E1 : SpecVEnv := canonFalseDecl.addInduct Spec.VEnv.empty
private abbrev sfW2B1 : VBudget := sfW2B VBudget.empty canonFalseDecl
private abbrev sfW2E2 : SpecVEnv := vNatDecl.addInduct sfW2E1
private abbrev sfW2B2 : VBudget := sfW2B sfW2B1 vNatDecl
private abbrev sfW2E3 : SpecVEnv := vPair1Decl.addInduct sfW2E2
private abbrev sfW2B3 : VBudget := sfW2B sfW2B2 vPair1Decl
private abbrev sfW2Ok6 : List Nat → Prop := fun us => ∀ u ∈ us, u ≤ 6
private abbrev sfW2E4 : SpecVEnv := canonEqDecl.addInduct sfW2E3
private abbrev sfW2B4 : VBudget := sfW2B sfW2B3 canonEqDecl sfW2Ok6
private abbrev sfW2E5 : SpecVEnv := vCs1Decl.addInduct sfW2E4
private abbrev sfW2B5 : VBudget := sfW2B sfW2B4 vCs1Decl

private theorem sfW2_stepNatPair :
    ∀ lk1, TrEnv' lk1 sfW2E1 →
    ∃ lk2 lk3 : LkEnv,
      LkSingleFileStepB (fun k => k ≤ 8) sfW2B1 lk1 sfW2E1 sfW2DeclNat sfW2B2 lk2 sfW2E2 ∧
      LkSingleFileStepStd3 lk1 sfW2E1 sfW2DeclNat lk2 sfW2E2 ∧
      LkSingleFileStepB (fun k => k ≤ 8) sfW2B2 lk2 sfW2E2 sfW2DeclPair sfW2B3 lk3 sfW2E3 ∧
      LkSingleFileStepStd3 lk2 sfW2E2 sfW2DeclPair lk3 sfW2E3 ∧
      TrEnv' lk3 sfW2E3 ∧ sfW2E1.LE sfW2E3 ∧
      sfW2E3.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
      sfW2E3.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
      sfW2E3.constants vNameNatSucc = some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
      sfW2E3.constants vNamePair1 = some ⟨0, .sort (.succ .zero)⟩ ∧
      sfW2E3.constants vNamePairMk1 =
        some ⟨0, .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
          (.const vNamePair1 []))⟩ ∧
      sfW2B3.okConst vNameNat [] ∧ sfW2B3.okConst vNameNatZero [] ∧ sfW2B3.okConst vNameNatSucc [] ∧
      sfW2B3.okConst vNamePair1 [] ∧ sfW2B3.okConst vNamePairMk1 [] ∧
      (∀ p ∈ sfWitness2MvSpec.pins.take 5, lk3.find? p.name = some p.expected) := by
  intro lk1 hTr1
  let e1 := canonFalseDecl.addInduct Spec.VEnv.empty
  let b1 := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl (fun _ => True)
  let e2 := vNatDecl.addInduct e1
  let b2 := addInductBudget (InBound := fun k => k ≤ 8) b1 vNatDecl (fun _ => True)
  let e3 := vPair1Decl.addInduct e2
  let b3 := addInductBudget (InBound := fun k => k ≤ 8) b2 vPair1Decl (fun _ => True)
  -- Step 2: `Nat`
  have hNatInd : (vNatDecl.addIndTypes e1).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    simp [VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw, VInductDecl.indTypeExpr,
      VExpr.foralls]
  have hNatPos : vNatDecl.IsPosField 0 (.const vNameNat []) :=
    Or.inr (by
      simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
        VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indLvls,
        VInductDecl.numParams, VLevel.params, VExpr.getAppFn, VExpr.getAppArgs,
        VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl])
  have hNatWf : vNatDecl.WF e1 :=
    { nonempty := vNatDecl_wf.nonempty, level_wf := vNatDecl_wf.level_wf
    , names_nodup := vNatDecl_wf.names_nodup
    , names_fresh := fun nm hnm =>
        addInduct_none_of_root' rfl (vNatDecl_roots_cw nm hnm) vFalseDecl_roots_cw (by decide)
    , params_wf := .nil
    , indices_wf := fun it hit => by simp [vNatDecl] at hit; subst hit; exact .nil
    , ctors_wf := fun it hit c hc => by
        simp [vNatDecl] at hit; subst hit; simp at hc
        rcases hc with rfl | rfl
        · exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
        · exact ⟨.cons trivial (Or.inl (VLevel.le_refl _)) (sf_const0 hNatInd) hNatPos .nil,
            (fun _ h => nomatch h), .nil⟩
    , largeElim_iff := vNatDecl_wf.largeElim_iff, isK_iff := vNatDecl_wf.isK_iff
    , synth_closed := vNatDecl_wf.synth_closed }
  have hNatWfB : InductWFB (fun k => k ≤ 8) b1 e1 vNatDecl (fun _ => True) :=
    ⟨hNatWf, fun _ _ _ => ⟨show 1 ≤ 8 from by decide, .nil,
      fun it hit => by simp [vNatDecl] at hit; subst hit; exact .nil,
      fun it hit c hc => by
        simp [vNatDecl] at hit; subst hit; simp at hc
        rcases hc with rfl | rfl
        · exact ⟨.nil, .nil⟩
        · exact ⟨.cons trivial (Or.inl (VLevel.le_refl _)) (show 1 ≤ 8 from by decide)
            (sf_constB0 hNatInd (by simp [addIndTypesBudget, VInductDecl.indNames, vNatDecl]))
            hNatPos .nil, .nil⟩⟩⟩
  have hNatC2 : e2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    simpa [e2, vNatDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup hNatWf).1 0 (by simp [vNatDecl])
  have hNatZ2 : e2.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    simpa [e2, vNatDecl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
      VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
      (addInduct_const_lookup hNatWf).2.1 0 (by simp [vNatDecl]) 0 (by simp [vNatDecl])
  have hNatS2 : e2.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    simpa [e2, vNatDecl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
      VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
      (addInduct_const_lookup hNatWf).2.1 0 (by simp [vNatDecl]) 1 (by simp [vNatDecl])
  have hNatRecTy : e2.IsType 1 [] (vNatDecl.recTypeExpr 0 vNatDecl.types[0]) := by
    let natSuccCtor : VInductCtor :=
      { name := vNameNatSucc, fields := [.const vNameNat []],
        fieldSorts := [.succ .zero], indices := [] }
    have hRf1 : vNatDecl.recFieldsOf natSuccCtor = [(0, [], 0, [])] := by
      simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
        VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
        VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
        VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
        VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl, natSuccCtor]
    have hM1 : vNatDecl.minorBase 0 natSuccCtor =
        .forallE (.const vNameNat []) (.forallE (.app (.bvar 1) (.bvar 0))
          (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      unfold VInductDecl.minorBase; rw [hRf1]; rfl
    have hMin : vNatDecl.minorTele =
        [vNatDecl.minorBase 0
          { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] },
         (vNatDecl.minorBase 0 natSuccCtor).liftN 1 0] := rfl
    have hEq : vNatDecl.recTypeExpr 0 vNatDecl.types[0] =
        .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
          (.forallE (.app (.bvar 0) (.const vNameNatZero []))
            (.forallE (.forallE (.const vNameNat [])
                (.forallE (.app (.bvar 2) (.bvar 0))
                  (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
              (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
      unfold VInductDecl.recTypeExpr; rw [hMin, hM1]; rfl
    rw [hEq]
    have hMot : e2.HasType 1 [] (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
      .forallEDF (sf_const0 hNatC2) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
    have hM0 : e2.HasType 1 [.forallE (.const vNameNat []) (.sort (.param 0))]
        (.app (.bvar 0) (.const vNameNatZero [])) (.sort (.param 0)) := by
      have hb0 : e2.HasType 1 [.forallE (.const vNameNat []) (.sort (.param 0))]
          (.bvar 0) (.forallE (.const vNameNat []) (.sort (.param 0))) := .bvar .zero
      exact .appDF hb0 (sf_const0 hNatZ2)
    have hM1 : e2.HasType 1
        [.app (.bvar 0) (.const vNameNatZero []),
         .forallE (.const vNameNat []) (.sort (.param 0))]
        (.forallE (.const vNameNat [])
          (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.sort (.imax (.succ .zero) (.imax (.param 0) (.param 0)))) := by
      have hb2 : e2.HasType 1
          [.const vNameNat [], .app (.bvar 0) (.const vNameNatZero []),
           .forallE (.const vNameNat []) (.sort (.param 0))]
          (.bvar 2) (.forallE (.const vNameNat []) (.sort (.param 0))) :=
        .bvar (.succ (.succ .zero))
      have hb3 : e2.HasType 1
          [.app (.bvar 2) (.bvar 0), .const vNameNat [], .app (.bvar 0) (.const vNameNatZero []),
           .forallE (.const vNameNat []) (.sort (.param 0))]
          (.bvar 3) (.forallE (.const vNameNat []) (.sort (.param 0))) :=
        .bvar (.succ (.succ (.succ .zero)))
      exact .forallEDF (sf_const0 hNatC2) (.forallEDF (.appDF hb2 (.bvar .zero))
        (.appDF hb3 (.appDF (sf_const0 hNatS2) (.bvar (.succ .zero)))))
    have hRet : e2.HasType 1
        [.const vNameNat [],
         .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
           (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))),
         .app (.bvar 0) (.const vNameNatZero []),
         .forallE (.const vNameNat []) (.sort (.param 0))]
        (.app (.bvar 3) (.bvar 0)) (.sort (.param 0)) := by
      let Γr : List VExpr :=
        [.const vNameNat [],
         .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
           (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))),
         .app (.bvar 0) (.const vNameNatZero []),
         .forallE (.const vNameNat []) (.sort (.param 0))]
      have hb3 : e2.HasType 1 Γr (.bvar 3) (.forallE (.const vNameNat []) (.sort (.param 0))) :=
        .bvar (.succ (.succ (.succ .zero)))
      exact .appDF hb3 (.bvar .zero)
    exact ⟨_, .forallEDF hMot
      (.forallEDF hM0 (.forallEDF hM1 (.forallEDF (sf_const0 hNatC2) hRet)))⟩
  obtain ⟨lk2, hS2B, hS2U, _, hFindNat2, hFindNatC2, hTr2, hLe12⟩ := sf_addInduct1_step
    (bud := b1) (lkenv := lk1) (env := e1) (vd := vNatDecl) (vIt := vNatDecl.types[0])
    (okInd := fun _ => True) (lps := []) (recLps := [lkStrName1 "u"])
    (lkIt := { name := lkStrName1 "Nat", type := .sort (.succ .zero)
             , ctors :=
                 [ { name := lkStrName2 "Nat" "zero", type := .const (lkStrName1 "Nat") [] }
                 , { name := lkStrName2 "Nat" "succ",
                     type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
                       (.const (lkStrName1 "Nat") []) .default } ] })
    hTr1 rfl hNatWf hNatWfB
    (respectsStdHooks_of_root_ne vNatDecl_roots_cw (by decide) (by decide) (by decide)
      (by decide) (by decide))
    List.nodup_nil rfl (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) rfl rfl rfl
    (.sort rfl) ⟨.succ (.succ .zero), .sortDF trivial trivial (fun _ => rfl)⟩
    (fun ci lkC vC hlk hv => by
      match ci with
      | 0 =>
        simp only [vNatDecl, List.getElem_cons_zero, List.getElem?_cons_zero,
          Option.some.injEq] at hlk hv
        subst hlk; subst hv
        exact ⟨rfl, .const rfl, ⟨_, sf_const0 hNatInd⟩, ⟨_, sf_const0 hNatC2⟩⟩
      | 1 =>
        simp only [vNatDecl, List.getElem_cons_zero, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hlk hv
        subst hlk; subst hv
        exact ⟨rfl, .forallE (.const rfl) (.const rfl),
          ⟨_, .forallEDF (sf_const0 hNatInd) (sf_const0 hNatInd)⟩,
          ⟨_, .forallEDF (sf_const0 hNatC2) (sf_const0 hNatC2)⟩⟩
      | _ + 2 => cases hlk)
    hNatRecTy
  -- Step 3: `Pair : Type | mk : Nat → Nat → Pair`
  have hNatNePair : vNameNat ≠ vNamePair1 := VName.mkStr1_ne_of_ne (by decide)
  have hNatInd2 : (vPair1Decl.addIndTypes e2).constants vNameNat =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simp [VInductDecl.addIndTypes, vPair1Decl, VEnv.addConstRaw, hNatNePair, hNatC2]
  have hPairInd2 : (vPair1Decl.addIndTypes e2).constants vNamePair1 =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simp [VInductDecl.addIndTypes, vPair1Decl, VEnv.addConstRaw, VInductDecl.indTypeExpr,
      VExpr.foralls]
  have hNoOccN : vPair1Decl.hasIndOcc (.const vNameNat []) = false := by
    simp only [vPair1Decl, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
      List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_false_of_ne hNatNePair]
  have hPairRecF : vPair1Decl.isRec = false := by
    unfold VInductDecl.isRec
    rw [show vPair1Decl.types =
      [{ name := vNamePair1, indices := []
       , ctors := [{ name := vNamePairMk1, fields := [.const vNameNat [], .const vNameNat []]
                   , fieldSorts := [.succ .zero, .succ .zero], indices := [] }] }] from rfl]
    simp only [List.any_cons, List.any_nil, Bool.or_false, hNoOccN]
  let pairMkCtor : VInductCtor :=
    { name := vNamePairMk1, fields := [.const vNameNat [], .const vNameNat []]
    , fieldSorts := [.succ .zero, .succ .zero], indices := [] }
  have hPairRf : vPair1Decl.recFieldsOf pairMkCtor = [] := by
    unfold VInductDecl.recFieldsOf
    simp only [pairMkCtor, VInductDecl.recFieldsOf.go, hNoOccN, Bool.false_eq_true, ↓reduceIte]
  have hPairAllCtors : vPair1Decl.allCtors = [(0, pairMkCtor)] := rfl
  have hPairSynth : vPair1Decl.synthClosedBool = true := by
    have hNR : vPair1Decl.isNonRecStruct = true := by
      simp only [VInductDecl.isNonRecStruct, hPairRecF, Bool.not_false, Bool.true_and]; rfl
    have hU : vPair1Decl.isUnitStruct = false := by
      simp only [VInductDecl.isUnitStruct, hPairRecF, Bool.not_false, Bool.true_and]; rfl
    unfold VInductDecl.synthClosedBool
    rw [VInductDecl.allDefEqs]
    simp only [VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.recTypeExpr, hPairAllCtors, VInductDecl.mkIotaDefEq, VInductDecl.minorTele,
      List.mapIdx, List.mapIdx.go, VInductDecl.minorBase, hNR, hU]
    rw [hPairRf]
    decide
  have hPairWf : vPair1Decl.WF e2 :=
    { nonempty := by decide, level_wf := trivial
    , names_nodup := by
        simp only [VInductDecl.allDeclaredNames, vPair1Decl, vNamePair1, vNamePairMk1,
          List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨VName.mkStr1_ne_mkStr2 "Pair" "Pair" "mk",
          VName.mkStr1_ne_mkStr2 "Pair" "Pair" "rec"⟩, VName.mkStr2_ne_of_snd_ne (by decide)⟩
    , names_fresh := fun nm hnm =>
        addInduct_none_of_root'
          (addInduct_none_of_root' rfl (vPair1Decl_roots_cw nm hnm) vFalseDecl_roots_cw (by decide))
          (vPair1Decl_roots_cw nm hnm) vNatDecl_roots_cw (by decide)
    , params_wf := .nil
    , indices_wf := fun it hit => by simp [vPair1Decl] at hit; subst hit; exact .nil
    , ctors_wf := fun it hit c hc => by
        simp [vPair1Decl] at hit; subst hit; simp at hc; subst hc
        exact ⟨.cons trivial (Or.inl (VLevel.le_refl _)) (sf_const0 hNatInd2) (Or.inl hNoOccN)
          (.cons trivial (Or.inl (VLevel.le_refl _)) (sf_const0 hNatInd2) (Or.inl hNoOccN) .nil),
          (fun _ h => nomatch h), .nil⟩
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool hPairSynth }
  have hOkNat2 : b2.okConst vNameNat [] := by
    simp [b2, addInductBudget, VInductDecl.indNames, vNatDecl]
  have hPairWfB : InductWFB (fun k => k ≤ 8) b2 e2 vPair1Decl (fun _ => True) :=
    ⟨hPairWf, fun _ _ _ => ⟨show 1 ≤ 8 from by decide, .nil,
      fun it hit => by simp [vPair1Decl] at hit; subst hit; exact .nil,
      fun it hit c hc => by
        simp [vPair1Decl] at hit; subst hit; simp at hc; subst hc
        have hOkN : (addIndTypesBudget b2 vPair1Decl (fun _ => True)).okConst vNameNat [] := by
          simp [addIndTypesBudget, VInductDecl.indNames, vPair1Decl, hOkNat2]
        exact ⟨.cons trivial (Or.inl (VLevel.le_refl _)) (show 1 ≤ 8 from by decide)
          (sf_constB0 hNatInd2 hOkN) (Or.inl hNoOccN)
          (.cons trivial (Or.inl (VLevel.le_refl _)) (show 1 ≤ 8 from by decide)
            (sf_constB0 hNatInd2 hOkN) (Or.inl hNoOccN) .nil), .nil⟩⟩⟩
  have hPairC3 : e3.constants vNamePair1 = some ⟨0, .sort (.succ .zero)⟩ := by
    simpa [e3, vPair1Decl, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup hPairWf).1 0 (by simp [vPair1Decl])
  have hPairMk3 : e3.constants vNamePairMk1 =
      some ⟨0, .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
        (.const vNamePair1 []))⟩ := by
    simpa [e3, vPair1Decl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
      VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
      (addInduct_const_lookup hPairWf).2.1 0 (by simp [vPair1Decl]) 0 (by simp [vPair1Decl])
  have hLe23 : e2.LE e3 := VInductDecl.le_addInduct hPairWf
  have hPairRecTy : e3.IsType 1 [] (vPair1Decl.recTypeExpr 0 vPair1Decl.types[0]) := by
    have hEqP : vPair1Decl.recTypeExpr 0 vPair1Decl.types[0] =
        .forallE (.forallE (.const vNamePair1 []) (.sort (.param 0)))
          (.forallE (.forallE (.const vNameNat []) (.forallE (.const vNameNat [])
              (.app (.bvar 2) (.app (.app (.const vNamePairMk1 []) (.bvar 1)) (.bvar 0)))))
            (.forallE (.const vNamePair1 []) (.app (.bvar 2) (.bvar 0)))) := by
      unfold VInductDecl.recTypeExpr VInductDecl.minorTele
      rw [hPairAllCtors]
      dsimp only [List.mapIdx, List.mapIdx.go]
      unfold VInductDecl.minorBase
      rw [hPairRf]
      rfl
    rw [hEqP]
    have hMot : e3.HasType 1 [] (.forallE (.const vNamePair1 []) (.sort (.param 0)))
        (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
      .forallEDF (sf_const0 hPairC3) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
    have hMin : e3.HasType 1 [.forallE (.const vNamePair1 []) (.sort (.param 0))]
        (.forallE (.const vNameNat []) (.forallE (.const vNameNat [])
          (.app (.bvar 2) (.app (.app (.const vNamePairMk1 []) (.bvar 1)) (.bvar 0)))))
        (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.param 0)))) := by
      have hb2 : e3.HasType 1
          [.const vNameNat [], .const vNameNat [],
           .forallE (.const vNamePair1 []) (.sort (.param 0))]
          (.bvar 2) (.forallE (.const vNamePair1 []) (.sort (.param 0))) :=
        .bvar (.succ (.succ .zero))
      exact .forallEDF (sf_const0 (hLe23.1 _ _ hNatC2))
        (.forallEDF (sf_const0 (hLe23.1 _ _ hNatC2))
          (.appDF hb2 (.appDF (.appDF (sf_const0 hPairMk3) (.bvar (.succ .zero))) (.bvar .zero))))
    have hRet : e3.HasType 1
        [.const vNamePair1 [],
         .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
           (.app (.bvar 2) (.app (.app (.const vNamePairMk1 []) (.bvar 1)) (.bvar 0)))),
         .forallE (.const vNamePair1 []) (.sort (.param 0))]
        (.app (.bvar 2) (.bvar 0)) (.sort (.param 0)) := by
      let Γr : List VExpr :=
        [.const vNamePair1 [],
         .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
           (.app (.bvar 2) (.app (.app (.const vNamePairMk1 []) (.bvar 1)) (.bvar 0)))),
         .forallE (.const vNamePair1 []) (.sort (.param 0))]
      have hb2 : e3.HasType 1 Γr (.bvar 2) (.forallE (.const vNamePair1 []) (.sort (.param 0))) :=
        .bvar (.succ (.succ .zero))
      exact .appDF hb2 (.bvar .zero)
    exact ⟨_, .forallEDF hMot (.forallEDF hMin (.forallEDF (sf_const0 hPairC3) hRet))⟩
  obtain ⟨lk3, hS3B, hS3U, hPres23, hFindPair3, hFindPairC3, hTr3, _⟩ := sf_addInduct1_step
    (bud := b2) (lkenv := lk2) (env := e2) (vd := vPair1Decl) (vIt := vPair1Decl.types[0])
    (okInd := fun _ => True) (lps := []) (recLps := [lkStrName1 "u"])
    (lkIt := { name := lkStrName1 "Pair", type := .sort (.succ .zero)
             , ctors := [{ name := lkStrName2 "Pair" "mk"
                         , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
                             (.forallE (lkStrName1 "b") (.const (lkStrName1 "Nat") [])
                               (.const (lkStrName1 "Pair") []) .default) .default }] })
    hTr2 rfl hPairWf hPairWfB
    (respectsStdHooks_of_root_ne vPair1Decl_roots_cw (by decide) (by decide) (by decide)
      (by decide) (by decide))
    List.nodup_nil rfl (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) rfl rfl rfl
    (.sort rfl) ⟨.succ (.succ .zero), .sortDF trivial trivial (fun _ => rfl)⟩
    (fun ci lkC vC hlk hv => by
      cases ci with
      | succ _ => cases hlk
      | zero =>
        simp only [vPair1Decl, List.getElem_cons_zero, List.getElem?_cons_zero,
          Option.some.injEq] at hlk hv
        subst hlk; subst hv
        exact ⟨rfl, .forallE (.const rfl) (.forallE (.const rfl) (.const rfl)),
          ⟨_, .forallEDF (sf_const0 hNatInd2) (.forallEDF (sf_const0 hNatInd2)
            (sf_const0 hPairInd2))⟩,
          ⟨_, .forallEDF (sf_const0 (hLe23.1 _ _ hNatC2))
            (.forallEDF (sf_const0 (hLe23.1 _ _ hNatC2)) (sf_const0 hPairC3))⟩⟩)
    hPairRecTy
  have hNotP : ∀ c, vNameRoot c = some "Nat".toUTF8.toList → c ∉ vPair1Decl.allDeclaredNames :=
    fun _ hc => not_mem_of_root_ne hc vPair1Decl_roots_cw (by decide)
  exact ⟨lk2, lk3, hS2B, hS2U, hS3B, hS3U, hTr3, VEnv.le_trans hLe12 hLe23,
    hLe23.1 _ _ hNatC2, hLe23.1 _ _ hNatZ2, hLe23.1 _ _ hNatS2, hPairC3, hPairMk3,
    addInductBudget_okConst_old (hNotP _ rfl) hOkNat2,
    addInductBudget_okConst_old (hNotP _ rfl)
      (by simp [addInductBudget, VInductDecl.indNames, vNatDecl]),
    addInductBudget_okConst_old (hNotP _ rfl)
      (by simp [addInductBudget, VInductDecl.indNames, vNatDecl]),
    by simp [addInductBudget, VInductDecl.indNames, vPair1Decl],
    by simp [addInductBudget, VInductDecl.indNames, vPair1Decl],
    fun p hp => by
      simp only [sfWitness2MvSpec, sfW2MvSpecOf, List.take_succ_cons, List.take_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      have hNatRec : vNatDecl.isRec = true := by
        simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
          vNatDecl]
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · have hN := hPres23 _ _ hFindNat2; rw [hNatRec] at hN
        simpa [VInductDecl.numParams, VInductDecl.isReflexive, vNatDecl] using hN
      · exact hPres23 _ _ (hFindNatC2 0 _ _ rfl rfl)
      · exact hPres23 _ _ (hFindNatC2 1 _ _ rfl rfl)
      · rw [hPairRecF] at hFindPair3
        simpa [VInductDecl.numParams, VInductDecl.isReflexive, vPair1Decl] using hFindPair3
      · exact hFindPairC3 0 _ _ rfl rfl⟩

private theorem sfW2_stepEq :
    ∀ lk3, TrEnv' lk3 sfW2E3 →
    ∃ lk4 : LkEnv,
      LkSingleFileStepB (fun k => k ≤ 8) sfW2B3 lk3 sfW2E3 sfW2DeclEq sfW2B4 lk4 sfW2E4 ∧
      LkSingleFileStepStd3 lk3 sfW2E3 sfW2DeclEq lk4 sfW2E4 ∧ TrEnv' lk4 sfW2E4 ∧
      sfW2E3.LE sfW2E4 ∧ (∀ nm ci, lk3.find? nm = some ci → lk4.find? nm = some ci) ∧
      sfW2E4.constants vNameEq = some ⟨1, vEqType⟩ ∧
      sfW2E4.constants vNameEqRefl = some ⟨1, vEqReflType⟩ := by
  intro lk3 hTr3; let e3 := sfW2E3; let b3 := sfW2B3; let ok6 := sfW2Ok6
  let e4 := canonEqDecl.addInduct e3
  let b4 := addInductBudget (InBound := fun k => k ≤ 8) b3 canonEqDecl ok6
  -- Step 4: `Eq.{u}` (`canonEqDecl`)
  have hEqWf : canonEqDecl.WF e3 :=
    { nonempty := vEqDecl_wf.nonempty, level_wf := vEqDecl_wf.level_wf
    , names_nodup := vEqDecl_wf.names_nodup
    , names_fresh := fun nm hnm =>
        addInduct_none_of_root' (addInduct_none_of_root'
          (addInduct_none_of_root' rfl (vEqDecl_roots_cw nm hnm) vFalseDecl_roots_cw (by decide))
          (vEqDecl_roots_cw nm hnm) vNatDecl_roots_cw (by decide))
          (vEqDecl_roots_cw nm hnm) vPair1Decl_roots_cw (by decide)
    , params_wf := .cons (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        (.cons (.bvar .zero) .nil)
    , indices_wf := fun it hit => by
        simp [canonEqDecl] at hit; subst hit; exact .cons (.bvar (.succ .zero)) .nil
    , ctors_wf := fun it hit c hc => by
        simp [canonEqDecl] at hit; subst hit; simp at hc; subst hc
        exact ⟨.nil, (fun idx h => by simp at h; subst h; rfl), .cons (.bvar .zero) .nil⟩
    , largeElim_iff := vEqDecl_wf.largeElim_iff, isK_iff := vEqDecl_wf.isK_iff
    , synth_closed := vEqDecl_wf.synth_closed }
  have hEqWfB : InductWFB (fun k => k ≤ 8) b3 e3 canonEqDecl ok6 :=
    ⟨hEqWf, fun us hlen hok => by
      cases us with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu6 : u ≤ 6 := hok u List.mem_cons_self
          refine ⟨Nat.zero_le 8, .cons (by simp [VLevel.eval]; omega)
            (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]; omega))
            (.cons (by simp [VLevel.eval]; omega) (.bvar .zero) .nil),
            fun it hit => by
              simp [canonEqDecl] at hit; subst hit
              exact .cons (by simp [VLevel.eval]; omega) (.bvar (.succ .zero)) .nil,
            fun it hit c hc => by
              simp [canonEqDecl] at hit; subst hit; simp at hc; subst hc
              exact ⟨.nil, .cons (.bvar .zero) .nil⟩⟩⟩
  have hEqC4 : e4.constants vNameEq = some ⟨1, vEqType⟩ := by
    simpa [e4, canonEqDecl, vEqType, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup hEqWf).1 0 (by simp [canonEqDecl])
  have hEqRefl4 : e4.constants vNameEqRefl = some ⟨1, vEqReflType⟩ := by
    simpa [e4, canonEqDecl, vEqReflType, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
      VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
      (addInduct_const_lookup hEqWf).2.1 0 (by simp [canonEqDecl]) 0 (by simp [canonEqDecl])
  have hEqInd4 : (canonEqDecl.addIndTypes e3).constants vNameEq = some ⟨1, vEqType⟩ := by
    simp [VInductDecl.addIndTypes, canonEqDecl, vEqType, VEnv.addConstRaw,
      VInductDecl.indTypeExpr, VExpr.foralls]
  have hEqAppAt : ∀ (env0 : SpecVEnv) (U : Nat) (l : VLevel) (hl : l.WF U) (Γ : List VExpr),
      env0.constants vNameEq = some ⟨1, vEqType⟩ →
      env0.HasType U Γ (.const vNameEq [l])
        (.forallE (.sort l) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
    intro env0 U l hl Γ hc
    have h0 := VEnv.IsDefEq.constDF (env := env0) (U := U) (Γ := Γ) hc rfl rfl
      (fun x hx => by simp at hx; subst hx; exact hl)
      (fun x hx => by simp at hx; subst hx; exact hl) (.cons (fun _ => rfl) .nil)
    simpa [VEnv.HasType, vEqType, VExpr.instL, VLevel.inst] using h0
  have hEqReflAt2 : ∀ Γ, e4.HasType 2 Γ (.const vNameEqRefl [.param 1])
      (.forallE (.sort (.param 1)) (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar 1, .bvar 0, .bvar 0]))) := fun Γ => by
    have h0 := VEnv.IsDefEq.constDF (env := e4) (U := 2) (Γ := Γ)
      (ls1 := [.param 1]) (ls2 := [.param 1]) hEqRefl4 rfl rfl
      (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two)
      (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two) (.cons (fun _ => rfl) .nil)
    simpa [VEnv.HasType, vEqReflType, VExpr.instL, VLevel.inst, VExpr.apps] using h0
  have hEqRecTy : e4.IsType 2 [] (canonEqDecl.recTypeExpr 0 canonEqDecl.types[0]) := by
    have hSort1 : ∀ Γ, e4.HasType 2 Γ (.sort (.param 1)) (.sort (.succ (.param 1))) := fun _ =>
      .sortDF (l1 := .param 1) (l2 := .param 1) Nat.one_lt_two Nat.one_lt_two (fun _ => rfl)
    have hEqApp2 : ∀ Γ {α a b : VExpr}, e4.HasType 2 Γ α (.sort (.param 1)) →
        e4.HasType 2 Γ a α → e4.HasType 2 Γ b α →
        e4.HasType 2 Γ (VExpr.apps (.const vNameEq [.param 1]) [α, a, b]) (.sort .zero) := by
      intro Γ α a b hα ha hb
      have h1 := VEnv.IsDefEq.appDF (hEqAppAt e4 2 (.param 1) Nat.one_lt_two Γ hEqC4) hα
      simp only [VExpr.inst, VExpr.liftN_zero] at h1
      have h2 := VEnv.IsDefEq.appDF h1 ha
      simp only [VExpr.inst, show ¬ (1 < 0 + 1) from by decide, ↓reduceIte, Nat.zero_add,
        VExpr.inst_liftN] at h2
      exact .appDF h2 hb
    have hMot : e4.HasType 2 [.bvar 0, .sort (.param 1)]
        (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
          [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
        (.sort (.imax (.param 1) (.imax .zero (.succ (.param 0))))) :=
      .forallEDF (.bvar (.succ .zero))
        (.forallEDF (hEqApp2 _ (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero))
          (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_two Nat.zero_lt_two
            (fun _ => rfl)))
    let Γmin : List VExpr :=
      [.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
        [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
       .bvar 0, .sort (.param 1)]
    have hReflPf : e4.HasType 2 Γmin
        (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 1]) := by
      have h1 := VEnv.IsDefEq.appDF (hEqReflAt2 Γmin) (.bvar (.succ (.succ .zero)))
      simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN_zero] at h1
      have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ .zero))
      simpa [VEnv.HasType, VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil,
        VExpr.liftN] using h2
    have hMin : e4.HasType 2 Γmin
        (.app (.app (.bvar 0) (.bvar 1))
          (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
        (.sort (.param 0)) := by
      have hb0 : e4.HasType 2 Γmin (.bvar 0)
          (.forallE (.bvar 2) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 3, .bvar 2, .bvar 0]) (.sort (.param 0)))) := .bvar .zero
      have h1 := VEnv.IsDefEq.appDF hb0 (.bvar (.succ .zero))
      simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] at h1
      exact .appDF h1 hReflPf
    let Γret : List VExpr :=
      [VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0], .bvar 3,
       .app (.app (.bvar 0) (.bvar 1))
         (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]),
       .forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
         [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
       .bvar 0, .sort (.param 1)]
    have hRet : e4.HasType 2 Γret
        (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) (.sort (.param 0)) := by
      have hb3 : e4.HasType 2 Γret (.bvar 3)
          (.forallE (.bvar 5) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 6, .bvar 5, .bvar 0]) (.sort (.param 0)))) :=
        .bvar (.succ (.succ (.succ .zero)))
      have h1 := VEnv.IsDefEq.appDF hb3 (.bvar (.succ .zero))
      simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] at h1
      exact .appDF h1 (.bvar .zero)
    exact ⟨_, .forallEDF (hSort1 []) (.forallEDF (.bvar .zero) (.forallEDF hMot
      (.forallEDF hMin (.forallEDF (.bvar (.succ (.succ (.succ .zero))))
        (.forallEDF (hEqApp2 _ (.bvar (.succ (.succ (.succ (.succ .zero)))))
          (.bvar (.succ (.succ (.succ .zero)))) (.bvar .zero)) hRet)))))⟩
  obtain ⟨lk4, hS4B, hS4U, hPres34, _, _, hTr4, hLe34⟩ := sf_addInduct1_step
    (bud := b3) (lkenv := lk3) (env := e3) (vd := canonEqDecl) (vIt := canonEqDecl.types[0])
    (okInd := ok6) (lps := [lkStrName1 "u"]) (recLps := [lkStrName1 "m", lkStrName1 "u"])
    (lkIt := { name := lkStrName1 "Eq"
             , type := .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
                 (.forallE (lkStrName1 "a") (.bvar 0)
                   (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default
             , ctors := [{ name := lkStrName2 "Eq" "refl"
                         , type := .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
                             (.forallE (lkStrName1 "a") (.bvar 0)
                               (.app (.app (.app (.const (lkStrName1 "Eq")
                                 [.param (lkStrName1 "u")]) (.bvar 1)) (.bvar 0)) (.bvar 0))
                               .default) .default }] })
    hTr3 rfl hEqWf hEqWfB respectsStdHooks_eq_cw
    (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) rfl
    (List.nodup_cons.mpr ⟨fun h => by
        simp only [List.mem_singleton] at h
        exact (by decide : "m" ≠ "u") (String.toUTF8_toList_inj (by injection h)),
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
    rfl rfl rfl
    (.forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
      (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl))))
    ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
      (.forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero))
        (.sortDF trivial trivial (fun _ => rfl))))⟩
    (fun ci lkC vC hlk hv => by
      cases ci with
      | succ _ => cases hlk
      | zero =>
        simp only [canonEqDecl, List.getElem_cons_zero, List.getElem?_cons_zero,
          Option.some.injEq] at hlk hv
        subst hlk; subst hv
        have htrC : TrExprS (canonEqDecl.addIndTypes e3) lk3 [lkStrName1 "u"] .empty
            (.forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
              (.forallE (lkStrName1 "a") (.bvar 0)
                (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")]) (.bvar 1))
                  (.bvar 0)) (.bvar 0)) .default) .default) vEqReflType :=
          .forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])) (.forallE (.bvar rfl)
            (.app (.app (.app (.const (by simp [lkLevelsToVLevels, lkLevelToVLevel,
              lkLookupParamIdx])) (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
        have hTyOf : ∀ env0 : SpecVEnv, env0.constants vNameEq = some ⟨1, vEqType⟩ →
            env0.IsType 1 [] vEqReflType := fun env0 hc => by
          have h1 := VEnv.IsDefEq.appDF (hEqAppAt env0 1 (.param 0) Nat.zero_lt_one
            [.bvar 0, .sort (.param 0)] hc) (.bvar (.succ .zero))
          simp only [VExpr.inst, VExpr.liftN_zero] at h1
          have h2 := VEnv.IsDefEq.appDF h1 (.bvar .zero)
          simp only [VExpr.inst] at h2
          exact ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
            (.forallEDF (.bvar .zero) (.appDF h2 (.bvar .zero)))⟩
        exact ⟨rfl, htrC, hTyOf _ hEqInd4, hTyOf _ hEqC4⟩)
    hEqRecTy
  exact ⟨lk4, hS4B, hS4U, hTr4, hLe34, hPres34, hEqC4, hEqRefl4⟩

private theorem sfW2_stepCs :
    ∀ lk4, TrEnv' lk4 sfW2E4 →
      sfW2E4.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ →
      sfW2E4.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ →
      sfW2E4.constants vNameNatSucc = some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ →
      sfW2B4.okConst vNameNat [] → sfW2B4.okConst vNameNatZero [] → sfW2B4.okConst vNameNatSucc [] →
    ∃ lk5 : LkEnv,
      LkSingleFileStepB (fun k => k ≤ 8) sfW2B4 lk4 sfW2E4 sfW2DeclCs sfW2B5 lk5 sfW2E5 ∧
      LkSingleFileStepStd3 lk4 sfW2E4 sfW2DeclCs lk5 sfW2E5 ∧ TrEnv' lk5 sfW2E5 ∧
      sfW2E4.LE sfW2E5 ∧ (∀ nm ci, lk4.find? nm = some ci → lk5.find? nm = some ci) ∧
      sfW2E5.constants vNameCs1 = some ⟨0, .forallE (.const vNameNat [])
        (.forallE (.const vNameNat []) (.forallE (.const vNameNat []) (.sort .zero)))⟩ ∧
      sfW2E5.constants vNameCsMk1 =
        some ⟨0, VExpr.apps (.const vNameCs1 []) [vCsIdxP, vCsIdxI, vCsIdxS]⟩ ∧
      sfW2B5.okConst vNameCs1 [] ∧ sfW2B5.okConst vNameCsMk1 [] ∧
      (∀ p ∈ (sfWitness2MvSpec.pins.drop 5).take 2, lk5.find? p.name = some p.expected) := by
  intro lk4 hTr4 hNatC4 hNatZ4 hNatS4 hOkNat4 hOkNatZ4 hOkNatS4
  let e4 := sfW2E4; let b4 := sfW2B4
  let e5 := vCs1Decl.addInduct e4
  let b5 := addInductBudget (InBound := fun k => k ≤ 8) b4 vCs1Decl (fun _ => True)
  have hNZNeCs : vNameNatZero ≠ vNameCs1 := fun h => by cases h
  have hNSNeCs : vNameNatSucc ≠ vNameCs1 := fun h => by cases h
  have hNoOccNatLit : ∀ n, vCs1Decl.hasIndOcc (trNatLit n) = false := fun n =>
    trNatLit_hasConst (fun m => vCs1Decl.indNames.contains m)
      (by simp only [vCs1Decl, VInductDecl.indNames, List.map_cons, List.map_nil,
        List.contains_cons, List.contains_nil, Bool.or_false, beq_false_of_ne hNZNeCs])
      (by simp only [vCs1Decl, VInductDecl.indNames, List.map_cons, List.map_nil,
        List.contains_cons, List.contains_nil, Bool.or_false, beq_false_of_ne hNSNeCs]) n
  have hNZInd : (vCs1Decl.addIndTypes e4).constants vNameNatZero =
      some ⟨0, .const vNameNat []⟩ := by
    simp [VInductDecl.addIndTypes, vCs1Decl, VEnv.addConstRaw, hNZNeCs, e4, hNatZ4]
  have hNSInd : (vCs1Decl.addIndTypes e4).constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    simp [VInductDecl.addIndTypes, vCs1Decl, VEnv.addConstRaw, hNSNeCs, e4, hNatS4]
  have hOkNZInd : (addIndTypesBudget b4 vCs1Decl (fun _ => True)).okConst vNameNatZero [] := by
    simp [addIndTypesBudget, VInductDecl.indNames, vCs1Decl, b4, hOkNatZ4]
  have hOkNSInd : (addIndTypesBudget b4 vCs1Decl (fun _ => True)).okConst vNameNatSucc [] := by
    simp [addIndTypesBudget, VInductDecl.indNames, vCs1Decl, b4, hOkNatS4]
  have hCsSynth : vCs1Decl.SynthClosed := by
    have hTL : ∀ U n, (trNatLit n).LevelWF U := fun U n => (trNatLit_wf U 0 n).1
    have hTC : ∀ k n, (trNatLit n).ClosedN k := fun k n => (trNatLit_wf 0 k n).2
    refine ⟨fun it hit => by
        simp [vCs1Decl] at hit; subst hit; exact VExpr.wf_of_wfBool (by decide),
      fun it hit c hc => by
        simp [vCs1Decl] at hit; subst hit; simp at hc; subst hc
        simp [VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams, VLevel.params,
          VExpr.foralls, VExpr.apps, VExpr.bvars, vCs1Decl, vCsIdxP, vCsIdxI, vCsIdxS,
          VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, hTL, hTC],
      fun d hd => by
        have hd0 : d = 0 := by simp [vCs1Decl] at hd; omega
        subst hd0
        simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
          VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.shiftRec,
          VInductDecl.indLvlsInRec, VInductDecl.elimLevel, VInductDecl.allCtors,
          VInductDecl.allCtors.go, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
          VInductDecl.recUvars, VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps,
          VExpr.bvars, List.mapIdx, List.mapIdx.go, vCs1Decl, vCsIdxP, vCsIdxI, vCsIdxS,
          trNatLit_instL, trNatLit_liftN, VExpr.instL, VExpr.liftN, VExpr.WF, VExpr.LevelWF,
          VExpr.ClosedN, VLevel.WF, hTL, hTC],
      fun df hdf => by
        have hall : vCs1Decl.allDefEqs =
            [vCs1Decl.mkIotaDefEq 0 0 vCs1Decl.types[0] vCs1Decl.types[0].ctors[0],
             vCs1Decl.kDefEq?.get (by rfl)] := rfl
        rw [hall, List.mem_cons, List.mem_singleton] at hdf
        rcases hdf with rfl | rfl <;>
          simp [VInductDecl.kDefEq?, VInductDecl.mkIotaDefEq, VInductDecl.motiveTele,
            VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
            VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.elimLevel,
            VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.recFieldsOf,
            VInductDecl.recFieldsOf.go, VInductDecl.recUvars, VInductDecl.numParams, VLevel.params,
            VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, List.mapIdx, List.mapIdx.go,
            vCs1Decl, vCsIdxP, vCsIdxI, vCsIdxS, trNatLit_instL, trNatLit_liftN, VExpr.instL,
            VExpr.liftN, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF, hTL, hTC]⟩
  have hNInst : ∀ xs, (VExpr.const vNameNat []).instList xs = .const vNameNat [] := by
    intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [VExpr.instList, VExpr.inst, ih]
  have hCsWf : vCs1Decl.WF e4 :=
    { nonempty := by decide, level_wf := trivial
    , names_nodup := by
        simp only [VInductDecl.allDeclaredNames, vCs1Decl, vNameCs1, vNameCsMk1,
          List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨VName.mkStr1_ne_mkStr2 "CallSafe" "CallSafe" "mk_copyxor",
          VName.mkStr1_ne_mkStr2 "CallSafe" "CallSafe" "rec"⟩,
          VName.mkStr2_ne_of_snd_ne (by decide)⟩
    , names_fresh := fun nm hnm =>
        addInduct_none_of_root' (addInduct_none_of_root' (addInduct_none_of_root'
          (addInduct_none_of_root' rfl (vCs1Decl_roots_cw nm hnm) vFalseDecl_roots_cw (by decide))
          (vCs1Decl_roots_cw nm hnm) vNatDecl_roots_cw (by decide))
          (vCs1Decl_roots_cw nm hnm) vPair1Decl_roots_cw (by decide))
          (vCs1Decl_roots_cw nm hnm) vEqDecl_roots_cw (by decide)
    , params_wf := .nil
    , indices_wf := fun it hit => by
        simp [vCs1Decl] at hit; subst hit
        exact .cons (sf_const0 hNatC4) (.cons (sf_const0 hNatC4) (.cons (sf_const0 hNatC4) .nil))
    , ctors_wf := fun it hit c hc => by
        simp [vCs1Decl] at hit; subst hit; simp at hc; subst hc
        refine ⟨.nil, fun idx hidx => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
          rcases hidx with rfl | rfl | rfl <;> exact hNoOccNatLit _
        · exact .cons (by rw [hNInst]; exact hTrNatLit_of_nat hNZInd hNSInd _)
            (.cons (by rw [hNInst]; exact hTrNatLit_of_nat hNZInd hNSInd _)
              (.cons (by rw [hNInst]; exact hTrNatLit_of_nat hNZInd hNSInd _) .nil))
    , largeElim_iff := ⟨fun _ => Or.inr (fun _ h => nomatch h), fun _ => rfl⟩
    , isK_iff := ⟨fun _ => ⟨VLevel.isZero_zero, rfl⟩, fun _ => rfl⟩
    , synth_closed := hCsSynth }
  have hCsWfB : InductWFB (fun k => k ≤ 8) b4 e4 vCs1Decl (fun _ => True) :=
    ⟨hCsWf, fun us hlen _ => by
      cases us with
      | cons _ _ => cases hlen
      | nil =>
        have hv0 : (fun i => ([] : List Nat).getD i 0) = fun _ => 0 := rfl
        refine ⟨Nat.zero_le 8, .nil,
          fun it hit => by
            simp [vCs1Decl] at hit; subst hit
            exact .cons (u := .succ .zero) (show 1 ≤ 8 from by decide) (sf_constB0 hNatC4 hOkNat4)
              (.cons (u := .succ .zero) (show 1 ≤ 8 from by decide) (sf_constB0 hNatC4 hOkNat4)
                (.cons (u := .succ .zero) (show 1 ≤ 8 from by decide) (sf_constB0 hNatC4 hOkNat4)
                  .nil)),
          fun it hit c hc => by
            simp [vCs1Decl] at hit; subst hit; simp at hc; subst hc; rw [hv0]
            exact ⟨.nil,
              .cons (by rw [hNInst]; exact hTrNatLitB_of_nat hNZInd hNSInd hOkNZInd hOkNSInd _)
                (.cons (by rw [hNInst]; exact hTrNatLitB_of_nat hNZInd hNSInd hOkNZInd hOkNSInd _)
                  (.cons (by rw [hNInst]; exact hTrNatLitB_of_nat hNZInd hNSInd hOkNZInd hOkNSInd _)
                    .nil))⟩⟩⟩
  have hCsC5 : e5.constants vNameCs1 =
      some ⟨0, .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
        (.forallE (.const vNameNat []) (.sort .zero)))⟩ := by
    simpa [e5, vCs1Decl, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup hCsWf).1 0 (by simp [vCs1Decl])
  have hCsI5 : e5.constants vNameCsMk1 =
      some ⟨0, VExpr.apps (.const vNameCs1 []) [vCsIdxP, vCsIdxI, vCsIdxS]⟩ := by
    simpa [e5, vCs1Decl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
      VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
      (addInduct_const_lookup hCsWf).2.1 0 (by simp [vCs1Decl]) 0 (by simp [vCs1Decl])
  have hLe45 : e4.LE e5 := VInductDecl.le_addInduct hCsWf
  have hCsRecTy : e5.IsType 1 [] (vCs1Decl.recTypeExpr 0 vCs1Decl.types[0]) := by
    let mot : VExpr := .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
      (.forallE (.const vNameNat []) (.forallE (VExpr.apps (.const vNameCs1 [])
        [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0)))))
    have hRecEq : vCs1Decl.recTypeExpr 0 vCs1Decl.types[0] =
        .forallE mot (.forallE (VExpr.apps (.bvar 0)
          [vCsIdxP, vCsIdxI, vCsIdxS, .const vNameCsMk1 []])
          (.forallE (.const vNameNat []) (.forallE (.const vNameNat [])
            (.forallE (.const vNameNat []) (.forallE (VExpr.apps (.const vNameCs1 [])
              [.bvar 2, .bvar 1, .bvar 0])
              (VExpr.apps (.bvar 5) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])))))) := by
      simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
        VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VInductDecl.elimLevel, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
        VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars, List.mapIdx,
        List.mapIdx.go, vCs1Decl, mot, vCsIdxP, vCsIdxI, vCsIdxS, trNatLit_instL, trNatLit_liftN,
        VExpr.instL, VExpr.liftN]
    rw [hRecEq]
    have hN5 : ∀ Γ, e5.HasType 1 Γ (.const vNameNat []) (.sort (.succ .zero)) := fun _ =>
      sf_const0 (hLe45.1 _ _ hNatC4)
    have hCsApp5 : ∀ Γ {a b c : VExpr}, e5.HasType 1 Γ a (.const vNameNat []) →
        e5.HasType 1 Γ b (.const vNameNat []) → e5.HasType 1 Γ c (.const vNameNat []) →
        e5.HasType 1 Γ (VExpr.apps (.const vNameCs1 []) [a, b, c]) (.sort .zero) :=
      fun _ {_ _ _} ha hb hc => .appDF (.appDF (.appDF (sf_const0 hCsC5) ha) hb) hc
    have hMot : e5.HasType 1 [] mot
        (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
          (.imax .zero (.succ (.param 0))))))) :=
      .forallEDF (hN5 []) (.forallEDF (hN5 _) (.forallEDF (hN5 _)
        (.forallEDF (hCsApp5 _ (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero))
          (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_one Nat.zero_lt_one
            (fun _ => rfl)))))
    have hMin : e5.HasType 1 [mot]
        (VExpr.apps (.bvar 0) [vCsIdxP, vCsIdxI, vCsIdxS, .const vNameCsMk1 []])
        (.sort (.param 0)) := by
      have hb0 : e5.HasType 1 [mot] (.bvar 0) mot := .bvar .zero
      have h1 := VEnv.IsDefEq.appDF hb0
        (hTrNatLit_of_nat (hLe45.1 _ _ hNatZ4) (hLe45.1 _ _ hNatS4) (encodeMod0 progCopyXor))
      simp only [mot, VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, Nat.zero_add,
        show (1 + 1) = 2 from rfl, Nat.lt_irrefl, Nat.one_lt_two, Nat.zero_lt_two, ↓reduceIte,
        trNatLit_liftN] at h1
      have h2 := VEnv.IsDefEq.appDF h1
        (hTrNatLit_of_nat (hLe45.1 _ _ hNatZ4) (hLe45.1 _ _ hNatS4) sampleInBuf)
      simp only [VExpr.inst, Nat.zero_add, Nat.lt_irrefl, Nat.zero_lt_one, ↓reduceIte,
        trNatLit_inst, trNatLit_liftN] at h2
      have h3 := VEnv.IsDefEq.appDF h2
        (hTrNatLit_of_nat (hLe45.1 _ _ hNatZ4) (hLe45.1 _ _ hNatS4) 8)
      simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, trNatLit_inst, trNatLit_liftN] at h3
      exact .appDF h3 (sf_const0 hCsI5 (by simp [VExpr.instL, trNatLit_instL]))
    let ΓcsRet : List VExpr :=
      [VExpr.apps (.const vNameCs1 []) [.bvar 2, .bvar 1, .bvar 0],
       .const vNameNat [], .const vNameNat [], .const vNameNat [],
       VExpr.apps (.bvar 0) [vCsIdxP, vCsIdxI, vCsIdxS, .const vNameCsMk1 []], mot]
    have hRet : e5.HasType 1 ΓcsRet
        (VExpr.apps (.bvar 5) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0)) := by
      have hb5 : e5.HasType 1 ΓcsRet (.bvar 5) mot :=
        .bvar (.succ (.succ (.succ (.succ (.succ .zero)))))
      have h1 := VEnv.IsDefEq.appDF hb5 (.bvar (.succ (.succ (.succ .zero))))
      simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] at h1
      have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ (.succ .zero)))
      simp only [VExpr.inst] at h2
      have h3 := VEnv.IsDefEq.appDF h2 (.bvar (.succ .zero))
      exact .appDF h3 (.bvar .zero)
    exact ⟨_, .forallEDF hMot (.forallEDF hMin (.forallEDF (hN5 _) (.forallEDF (hN5 _)
      (.forallEDF (hN5 _) (.forallEDF (hCsApp5 _ (.bvar (.succ (.succ .zero)))
        (.bvar (.succ .zero)) (.bvar .zero)) hRet)))))⟩
  let lkCsCtorTy : LkExpr := .app (.app (.app (.const (lkStrName1 "CallSafe") [])
    (.lit (.natVal (encodeMod0 progCopyXor)))) (.lit (.natVal sampleInBuf))) (.lit (.natVal 8))
  obtain ⟨lk5, hS5B, hS5U, hPres45, hFindCs5, hFindCsC5, hTr5, _⟩ := sf_addInduct1_step
    (bud := b4) (lkenv := lk4) (env := e4) (vd := vCs1Decl) (vIt := vCs1Decl.types[0])
    (okInd := fun _ => True) (lps := []) (recLps := [lkStrName1 "u"])
    (lkIt := { name := lkStrName1 "CallSafe"
             , type := .forallE (lkStrName1 "p") (.const (lkStrName1 "Nat") [])
                 (.forallE (lkStrName1 "i") (.const (lkStrName1 "Nat") [])
                   (.forallE (lkStrName1 "s") (.const (lkStrName1 "Nat") []) (.sort .zero) .default)
                   .default) .default
             , ctors := [{ name := lkStrName2 "CallSafe" "mk_copyxor", type := lkCsCtorTy }] })
    hTr4 rfl hCsWf hCsWfB
    (respectsStdHooks_of_root_ne vCs1Decl_roots_cw (by decide) (by decide) (by decide)
      (by decide) (by decide))
    List.nodup_nil rfl (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) rfl rfl rfl
    (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl) (.sort rfl))))
    ⟨_, .forallEDF (sf_const0 hNatC4) (.forallEDF (sf_const0 hNatC4)
      (.forallEDF (sf_const0 hNatC4) (.sortDF trivial trivial (fun _ => rfl))))⟩
    (fun ci lkC vC hlk hv => by
      cases ci with
      | succ _ => cases hlk
      | zero =>
        simp only [vCs1Decl, List.getElem_cons_zero, List.getElem?_cons_zero,
          Option.some.injEq] at hlk hv
        subst hlk; subst hv
        have hCsInd : (vCs1Decl.addIndTypes e4).constants vNameCs1 =
            some ⟨0, .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
              (.forallE (.const vNameNat []) (.sort .zero)))⟩ := by
          simp [VInductDecl.addIndTypes, vCs1Decl, VEnv.addConstRaw, VInductDecl.indTypeExpr,
            VExpr.foralls]
        have hTyOf : ∀ env0 : SpecVEnv,
            env0.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ →
            env0.constants vNameNatSucc =
              some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ →
            env0.constants vNameCs1 =
              some ⟨0, .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
                (.forallE (.const vNameNat []) (.sort .zero)))⟩ →
            env0.IsType 0 [] (vCs1Decl.ctorTypeExpr vCs1Decl.types[0] vCs1Decl.types[0].ctors[0]) :=
          fun env0 hZ hS hC => ⟨.zero,
            .appDF (.appDF (.appDF (sf_const0 hC) (hTrNatLit_of_nat hZ hS _))
              (hTrNatLit_of_nat hZ hS _)) (hTrNatLit_of_nat hZ hS _)⟩
        exact ⟨rfl, .app (.app (.app (.const rfl) .lit) .lit) .lit,
          hTyOf _ hNZInd hNSInd hCsInd,
          hTyOf _ (hLe45.1 _ _ hNatZ4) (hLe45.1 _ _ hNatS4) hCsC5⟩)
    hCsRecTy
  exact ⟨lk5, hS5B, hS5U, hTr5, hLe45, hPres45, hCsC5, hCsI5,
    by simp [addInductBudget, VInductDecl.indNames, vCs1Decl],
    by simp [addInductBudget, VInductDecl.indNames, vCs1Decl],
    fun p hp => by
      simp only [sfWitness2MvSpec, sfW2MvSpecOf, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil] at hp
      rcases hp with rfl | rfl | h
      · exact hFindCs5
      · exact hFindCsC5 0 _ _ rfl rfl
      · exact False.elim h⟩

private theorem sfW2_chain :
    ∃ (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        sfWitness2Decls bud' lk' e' ∧
      LkSingleFileSeqStd3 {} Spec.VEnv.empty sfWitness2Decls lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (∀ p ∈ sfWitness2MvSpec.pins, lk'.find? p.name = some p.expected) := by
  let e5 := sfW2E5; let b5 := sfW2B5; let b3 := sfW2B3; let e3 := sfW2E3
  obtain ⟨lk1, hS1B, hS1U, hTr1, hFConst1⟩ := sfW_stepFalse
  obtain ⟨lk2, lk3, hS2B, hS2U, hS3B, hS3U, hTr3, hLe13, hNatC3, hNatZ3, hNatS3, hPairC3, hPairMk3,
    hOkNat3, hOkNatZ3, hOkNatS3, hOkPair3, hOkPairMk3, hPinsNP⟩ := sfW2_stepNatPair lk1 hTr1
  obtain ⟨lk4, hS4B, hS4U, hTr4, hLe34, hPres34, hEqC4, hEqRefl4⟩ := sfW2_stepEq lk3 hTr3
  have hOkN4 : ∀ {c : VName}, vNameRoot c = some "Nat".toUTF8.toList → b3.okConst c [] →
      sfW2B4.okConst c [] := fun hc h =>
    addInductBudget_okConst_old (not_mem_of_root_ne hc vEqDecl_roots_cw (by decide)) h
  obtain ⟨lk5, hS5B, hS5U, hTr5, hLe45, hPres45, hCsC5, hCsI5, hOkCs5, hOkCsI5, hPinsCs⟩ :=
    sfW2_stepCs lk4 hTr4 (hLe34.1 _ _ hNatC3) (hLe34.1 _ _ hNatZ3) (hLe34.1 _ _ hNatS3)
      (hOkN4 rfl hOkNat3) (hOkN4 rfl hOkNatZ3) (hOkN4 rfl hOkNatS3)
  have hLe35 : e3.LE e5 := VEnv.le_trans hLe34 hLe45
  have hPres35 : ∀ nm ci, lk3.find? nm = some ci → lk5.find? nm = some ci := fun nm ci h =>
    hPres45 nm ci (hPres34 nm ci h)
  have hEqC5 := hLe45.1 _ _ hEqC4; have hEqRefl5 := hLe45.1 _ _ hEqRefl4
  have hNotCs : ∀ c, vNameRoot c = some "Eq".toUTF8.toList → c ∉ vCs1Decl.allDeclaredNames :=
    fun _ hc => not_mem_of_root_ne hc vCs1Decl_roots_cw (by decide)
  have hOkEq5 : b5.okConst vNameEq [1] := addInductBudget_okConst_old (hNotCs _ rfl)
    (by simp [sfW2B4, sfW2B, sfW2Ok6, addInductBudget, VInductDecl.indNames, canonEqDecl])
  have hOkEqRefl5 : b5.okConst vNameEqRefl [1] := addInductBudget_okConst_old (hNotCs _ rfl)
    (by simp [sfW2B4, sfW2B, sfW2Ok6, addInductBudget, VInductDecl.indNames, canonEqDecl])
  have hLift35 : ∀ {c : VName} {rc : String}, vNameRoot c = some rc.toUTF8.toList →
      rc ≠ "Eq" → rc ≠ "CallSafe" → b3.okConst c [] → b5.okConst c [] := fun hc h1 h2 hok =>
    addInductBudget_okConst_old (not_mem_of_root_ne hc vCs1Decl_roots_cw h2)
      (addInductBudget_okConst_old (not_mem_of_root_ne hc vEqDecl_roots_cw h1) hok)
  have hOkNat5 : b5.okConst vNameNat [] := hLift35 rfl (by decide) (by decide) hOkNat3
  have hOkNatZ5 : b5.okConst vNameNatZero [] := hLift35 rfl (by decide) (by decide) hOkNatZ3
  have hOkNatS5 : b5.okConst vNameNatSucc [] := hLift35 rfl (by decide) (by decide) hOkNatS3
  have hOkPair5 : b5.okConst vNamePair1 [] := hLift35 rfl (by decide) (by decide) hOkPair3
  have hOkPairMk5 : b5.okConst vNamePairMk1 [] := hLift35 rfl (by decide) (by decide) hOkPairMk3
  -- Step 6: `def evalWpLqb0`
  let vEvalNm := VName.mkStr1 "evalWpLqb0"
  let vCsApp := VExpr.apps (.const vNameCs1 []) [.bvar 2, .bvar 1, .bvar 0]
  let vOut := VExpr.apps (.const vNamePairMk1 []) [trNatLit 4, trNatLit sampleOutBuf]
  let vEvalTy : VExpr := .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
    (.forallE (.const vNameNat []) (.forallE vCsApp (.const vNamePair1 []))))
  let vEvalVal : VExpr := .lam (.const vNameNat []) (.lam (.const vNameNat [])
    (.lam (.const vNameNat []) (.lam vCsApp vOut)))
  have hFresh5 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
      r ≠ "False" → r ≠ "Nat" → r ≠ "Pair" → r ≠ "Eq" → r ≠ "CallSafe" → e5.constants nm = none :=
    fun h h1 h2 h3 h4 h5 => addInduct_none_of_root' (addInduct_none_of_root'
      (addInduct_none_of_root' (addInduct_none_of_root' (addInduct_none_of_root' rfl h
        vFalseDecl_roots_cw h1) h vNatDecl_roots_cw h2) h vPair1Decl_roots_cw h3)
      h vEqDecl_roots_cw h4) h vCs1Decl_roots_cw h5
  have hEvalFresh : e5.constants vEvalNm = none :=
    hFresh5 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have hOutB5 : ∀ Γ, HasTypeB (fun k => k ≤ 8) b5 e5 0 (fun _ => 0) Γ vOut (.const vNamePair1 []) :=
    fun _ => .appDF (.appDF (sf_constB0 (hLe35.1 _ _ hPairMk3) hOkPairMk5)
      (hTrNatLitB_of_nat (hLe35.1 _ _ hNatZ3) (hLe35.1 _ _ hNatS3) hOkNatZ5 hOkNatS5 4))
      (hTrNatLitB_of_nat (hLe35.1 _ _ hNatZ3) (hLe35.1 _ _ hNatS3) hOkNatZ5 hOkNatS5 sampleOutBuf)
  have hCsAppB5 : HasTypeB (fun k => k ≤ 8) b5 e5 0 (fun _ => 0)
      [.const vNameNat [], .const vNameNat [], .const vNameNat []] vCsApp (.sort .zero) :=
    .appDF (.appDF (.appDF (sf_constB0 hCsC5 hOkCs5) (.bvar (.succ (.succ .zero))))
      (.bvar (.succ .zero))) (.bvar .zero)
  have hN5B : ∀ Γ, HasTypeB (fun k => k ≤ 8) b5 e5 0 (fun _ => 0) Γ
      (.const vNameNat []) (.sort (.succ .zero)) := fun _ => sf_constB0 (hLe35.1 _ _ hNatC3) hOkNat5
  have hEvalValB5 : HasTypeB (fun k => k ≤ 8) b5 e5 0 (fun _ => 0) [] vEvalVal vEvalTy :=
    .lamDF (by decide) (hN5B []) (.lamDF (by decide) (hN5B _) (.lamDF (by decide) (hN5B _)
      (.lamDF (by decide) hCsAppB5 (hOutB5 _))))
  have hOutWf : ∀ k, vOut.WF 0 k := fun k =>
    ⟨⟨⟨(fun _ h => nomatch h), (trNatLit_wf 0 k 4).1⟩, (trNatLit_wf 0 k sampleOutBuf).1⟩,
     ⟨⟨trivial, (trNatLit_wf 0 k 4).2⟩, (trNatLit_wf 0 k sampleOutBuf).2⟩⟩
  have hEvalValWf : vEvalVal.WF 0 0 :=
    ⟨⟨(fun _ h => nomatch h), ⟨(fun _ h => nomatch h), ⟨(fun _ h => nomatch h),
        ⟨⟨⟨⟨(fun _ h => nomatch h), trivial⟩, trivial⟩, trivial⟩, (hOutWf 4).1⟩⟩⟩⟩,
     ⟨trivial, ⟨trivial, ⟨trivial,
       ⟨⟨⟨⟨trivial, show 2 < 3 from by decide⟩, show 1 < 3 from by decide⟩,
         show 0 < 3 from by decide⟩, (hOutWf 4).2⟩⟩⟩⟩⟩
  have hNC5 : e5.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := hLe35.1 _ _ hNatC3
  have hNZ5 : e5.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := hLe35.1 _ _ hNatZ3
  have hNS5 : e5.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := hLe35.1 _ _ hNatS3
  have hPC5 : e5.constants vNamePair1 = some ⟨0, .sort (.succ .zero)⟩ := hLe35.1 _ _ hPairC3
  have hPM5 : e5.constants vNamePairMk1 =
      some ⟨0, .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
        (.const vNamePair1 []))⟩ := hLe35.1 _ _ hPairMk3
  have hCsC5' : e5.constants vNameCs1 =
      some ⟨0, .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
        (.forallE (.const vNameNat []) (.sort .zero)))⟩ := hCsC5
  have hS6 := sf_addDefn0_step (bud := b5) (lkenv := lk5) (env := e5)
    (dv := sfWitness2EvalWpDefn) (ty' := vEvalTy) (val' := vEvalVal)
    hTr5 rfl rfl hEvalFresh
    (respectsStdHooks_of_root_ne (root := "evalWpLqb0")
      (fun c hc => by simp [declDeclaredNames] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
      (.forallE (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
        (.const rfl)))))
    (.lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
      (.lam (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
        (.app (.app (.const rfl) .lit) .lit)))))
    (VExpr.wf_of_wfBool (by decide)) hEvalValWf
    (by simp [vEvalTy, vCsApp, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.hasConst,
      hNC5, hCsC5', hPC5])
    (by simp [vEvalVal, vCsApp, vOut, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.hasConst,
      hNC5, hCsC5', hPM5,
      trNatLit_hasConst (fun n => (e5.constants n).isNone) (by simp [hNZ5]) (by simp [hNS5])])
    ⟨_, .forallEDF (hN5B []).toIsDefEq (.forallEDF (hN5B _).toIsDefEq (.forallEDF (hN5B _).toIsDefEq
      (.forallEDF hCsAppB5.toIsDefEq (sf_const0 hPC5))))⟩
    hEvalValB5
  obtain ⟨hS6B, hS6U, hFindEval6, hPres56, hTr6, hLe56, hBud56⟩ := hS6
  let e6 := (e5.addConstRaw vEvalNm ⟨0, vEvalTy⟩).addDefEq ⟨0, .const vEvalNm [], vEvalVal, vEvalTy⟩
  let b6 : VBudget :=
    { okConst := fun c us => if c = vEvalNm then True else b5.okConst c us
    , okDefEq := fun d us => if d = ⟨0, .const vEvalNm [], vEvalVal, vEvalTy⟩ then True
        else b5.okDefEq d us }
  -- Step 7: `thm test_copyxor`
  let vThmNm := VName.mkStr1 "test_copyxor"
  let vPf : VExpr := .const vNameCsMk1 []
  let vEvApp := VExpr.apps (.const vEvalNm []) [vCsIdxP, vCsIdxI, vCsIdxS, vPf]
  let vThmTy := VExpr.apps (.const vNameEq [.succ .zero]) [.const vNamePair1 [], vEvApp, vOut]
  let vThmVal := VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNamePair1 [], vOut]
  have hThmFresh : e6.constants vThmNm = none := by
    have hne : vThmNm ≠ vEvalNm := VName.mkStr1_ne_of_ne (by decide)
    simp only [e6, VEnv.addDefEq, VEnv.addConstRaw, hne, ↓reduceIte]
    exact hFresh5 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have hLe36 : e3.LE e6 := VEnv.le_trans hLe35 hLe56
  have hPfB6 : HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) [] vPf
      (VExpr.apps (.const vNameCs1 []) [vCsIdxP, vCsIdxI, vCsIdxS]) :=
    sf_constB0 (hLe56.1 _ _ hCsI5) (hBud56.1 _ _ hOkCsI5)
      (by simp [VExpr.apps, vCsIdxP, vCsIdxI, vCsIdxS, VExpr.instL, trNatLit_instL])
  have hEvalUnf6 : IsDefEqB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      (.const vEvalNm []) vEvalVal vEvalTy := by
    have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := b6) (env := e6)
      (U := 0) (v := fun _ => 0) (Γ := []) (ls := [])
      (df := ⟨0, .const vEvalNm [], vEvalVal, vEvalTy⟩) (Or.inr rfl) rfl (fun _ h => nomatch h)
      (by simp [b6])
    have hVId : vEvalVal.instL [] = vEvalVal := VExpr.instL_id (U := 0) hEvalValWf.1
    have hTId : vEvalTy.instL [] = vEvalTy :=
      VExpr.instL_id (U := 0) (VExpr.wf_of_wfBool (by decide : vEvalTy.wfBool 0 0 = true)).1
    have hCId : (VExpr.const vEvalNm []).instL [] = .const vEvalNm [] := rfl
    rwa [hCId, hVId, hTId] at h0
  have hNatB6G : ∀ Γ n, HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ (trNatLit n)
      (.const vNameNat []) := fun _ =>
    hTrNatLitB_of_nat (hLe36.1 _ _ hNatZ3) (hLe36.1 _ _ hNatS3)
      (hBud56.1 _ _ hOkNatZ5) (hBud56.1 _ _ hOkNatS5)
  have hEvRedOf : ∀ {a b c pf : VExpr}, a.ClosedN 0 → b.ClosedN 0 → c.ClosedN 0 →
      (∀ Γ, HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ a (.const vNameNat [])) →
      (∀ Γ, HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ b (.const vNameNat [])) →
      (∀ Γ, HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ c (.const vNameNat [])) →
      HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) [] pf
        (VExpr.apps (.const vNameCs1 []) [a, b, c]) →
      IsDefEqB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
        (VExpr.apps (.const vEvalNm []) [a, b, c, pf]) vOut (.const vNamePair1 []) := by
    intro a b c pf hca hcb hcc ha hb hc hpf
    have hN6 : ∀ Γ, HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ
        (.const vNameNat []) (.sort (.succ .zero)) :=
      fun _ => sf_constB0 (hLe36.1 _ _ hNatC3) (hBud56.1 _ _ hOkNat5)
    have hOutB6 : ∀ Γ, HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ vOut
        (.const vNamePair1 []) := fun Γ =>
      .appDF (.appDF (sf_constB0 (hLe36.1 _ _ hPairMk3) (hBud56.1 _ _ hOkPairMk5))
        (hNatB6G Γ 4)) (hNatB6G Γ sampleOutBuf)
    have hCsB6 : ∀ Γ {x y z : VExpr}, HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ x
        (.const vNameNat []) → HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ y
        (.const vNameNat []) → HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ z
        (.const vNameNat []) →
        HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) Γ
          (VExpr.apps (.const vNameCs1 []) [x, y, z]) (.sort .zero) := fun _ {_ _ _} hx hy hz =>
      .appDF (.appDF (.appDF (sf_constB0 (hLe56.1 _ _ hCsC5) (hBud56.1 _ _ hOkCs5)) hx) hy) hz
    have hClO : vOut.ClosedN 0 := (hOutWf 0).2
    have hA1 := IsDefEqB.appDF hEvalUnf6 (ha [])
    simp only [vCsApp, VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil,
      Nat.zero_add, show (1 + 1) = 2 from rfl, Nat.lt_irrefl, Nat.one_lt_two, Nat.zero_lt_two,
      ↓reduceIte, liftN_closed0 hca] at hA1
    have hA2 := IsDefEqB.appDF hA1 (hb [])
    simp only [VExpr.inst, Nat.zero_add, Nat.lt_irrefl, Nat.zero_lt_one, ↓reduceIte,
      inst_closed0 hca, liftN_closed0 hcb] at hA2
    have hA3 := IsDefEqB.appDF hA2 (hc [])
    simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, inst_closed0 hca, inst_closed0 hcb,
      liftN_closed0 hcc] at hA3
    have hA4 := IsDefEqB.appDF hA3 hpf
    simp only [VExpr.inst] at hA4
    have hB1 := IsDefEqB.beta (u := .succ .zero) (by decide) (hN6 [])
      (.lamDF (by decide) (hN6 _) (.lamDF (by decide) (hN6 _)
        (.lamDF (by decide)
          (hCsB6 _ (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero))
          (hOutB6 _)))) (ha [])
    simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      show (1 + 1) = 2 from rfl, Nat.lt_irrefl, Nat.one_lt_two, Nat.zero_lt_two, ↓reduceIte,
      liftN_closed0 hca, inst_closed0 hClO] at hB1
    have hB1' := IsDefEqB.appDF (IsDefEqB.appDF hB1 (hb [])) (hc [])
    simp only [VExpr.inst, Nat.zero_add, Nat.lt_irrefl, Nat.zero_lt_one, ↓reduceIte,
      inst_closed0 hca, inst_closed0 hcb, liftN_closed0 hcb, VExpr.liftN_zero] at hB1'
    have hB1'' := IsDefEqB.appDF hB1' hpf
    simp only [VExpr.inst] at hB1''
    have hB2 := IsDefEqB.beta (u := .succ .zero) (by decide) (hN6 [])
      (.lamDF (by decide) (hN6 _)
        (.lamDF (by decide) (hCsB6 _ (ha _) (.bvar (.succ .zero)) (.bvar .zero))
          (hOutB6 _))) (hb [])
    simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      Nat.lt_irrefl, Nat.zero_lt_one, ↓reduceIte, inst_closed0 hca, liftN_closed0 hcb,
      inst_closed0 hClO] at hB2
    have hB2' := IsDefEqB.appDF hB2 (hc [])
    simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, inst_closed0 hca, inst_closed0 hcb,
      VExpr.liftN_zero] at hB2'
    have hB2'' := IsDefEqB.appDF hB2' hpf
    simp only [VExpr.inst] at hB2''
    have hB3 := IsDefEqB.beta (u := .succ .zero) (by decide) (hN6 [])
      (.lamDF (by decide) (hCsB6 _ (ha _) (hb _) (.bvar .zero)) (hOutB6 _)) (hc [])
    simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, Nat.lt_irrefl,
      ↓reduceIte, inst_closed0 hca, inst_closed0 hcb, VExpr.liftN_zero, inst_closed0 hClO] at hB3
    have hB3' := IsDefEqB.appDF hB3 hpf
    simp only [VExpr.inst] at hB3'
    have hB4 := IsDefEqB.beta (u := .zero) (by decide)
      (hCsB6 [] (ha []) (hb []) (hc [])) (hOutB6 _) hpf
    simp only [inst_closed0 hClO] at hB4
    exact .trans hA4 (.trans hB1'' (.trans hB2'' (.trans hB3' hB4)))
  have hEvRed : IsDefEqB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      vEvApp vOut (.const vNamePair1 []) :=
    hEvRedOf (trNatLit_wf 0 0 _).2 (trNatLit_wf 0 0 _).2 (trNatLit_wf 0 0 _).2
      (fun Γ => hNatB6G Γ _) (fun Γ => hNatB6G Γ _) (fun Γ => hNatB6G Γ _) hPfB6
  have hPairB6 : HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) [] (.const vNamePair1 [])
      (.sort (.succ .zero)) := sf_constB0 (hLe36.1 _ _ hPairC3) (hBud56.1 _ _ hOkPair5)
  have hEqB6 : HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) [] (.const vNameEq [.succ .zero])
      (vEqType.instL [.succ .zero]) :=
    .constDF (hLe56.1 _ _ hEqC5) rfl rfl
      (fun l hl => by simp at hl; subst hl; trivial) (fun l hl => by simp at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil)
      (by dsimp only [VLevel.eval, List.map]; exact hBud56.1 _ _ hOkEq5)
  have hEqReflB6 : HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      (.const vNameEqRefl [.succ .zero]) (vEqReflType.instL [.succ .zero]) :=
    .constDF (hLe56.1 _ _ hEqRefl5) rfl rfl
      (fun l hl => by simp at hl; subst hl; trivial) (fun l hl => by simp at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil)
      (by dsimp only [VLevel.eval, List.map]; exact hBud56.1 _ _ hOkEqRefl5)
  have hEqPair6 : HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      (.app (.const vNameEq [.succ .zero]) (.const vNamePair1 []))
      (.forallE (.const vNamePair1 []) (.forallE (.const vNamePair1 []) (.sort .zero))) := by
    have h := IsDefEqB.appDF hEqB6 hPairB6
    simpa [HasTypeB, vEqType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN] using h
  have hEqReflPair6 : ∀ {x : VExpr},
      HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) [] x (.const vNamePair1 []) →
      HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
        (VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNamePair1 [], x])
        (VExpr.apps (.const vNameEq [.succ .zero]) [.const vNamePair1 [], x, x]) := by
    intro x hx
    have h1 := IsDefEqB.appDF hEqReflB6 hPairB6
    simp only [VExpr.instL, List.map_cons, List.map_nil, VLevel.inst, VExpr.apps, List.foldl_cons,
      List.foldl_nil, VExpr.inst, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1 hx
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst,
      VExpr.liftN_zero] using h2
  have hEqCong6 : IsDefEqB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) []
      vThmTy (VExpr.apps (.const vNameEq [.succ .zero]) [.const vNamePair1 [], vOut, vOut])
      (.sort .zero) := by
    have h1 := IsDefEqB.appDF hEqPair6 hEvRed
    simp only [VExpr.inst] at h1
    exact IsDefEqB.appDF h1 (IsDefEqB.refl_r hEvRed)
  have hThmValB6 : HasTypeB (fun k => k ≤ 8) b6 e6 0 (fun _ => 0) [] vThmVal vThmTy :=
    .defeq (by decide) (.symm hEqCong6) (hEqReflPair6 (IsDefEqB.refl_r hEvRed))
  let tv7 : LkTheoremVal :=
    { toConstantVal :=
        { name := lkStrName1 "test_copyxor", levelParams := []
        , type := .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero])
            (.const (lkStrName1 "Pair") []))
            (.app (.app (.app (.app (.const (lkStrName1 "evalWpLqb0") [])
              (.lit (.natVal (encodeMod0 progCopyXor)))) (.lit (.natVal sampleInBuf)))
              (.lit (.natVal 8)))
              (.const (lkStrName2 "CallSafe" "mk_copyxor") [])))
            (.app (.app (.const (lkStrName2 "Pair" "mk") []) (.lit (.natVal 4)))
              (.lit (.natVal sampleOutBuf))) }
    , value := .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero])
        (.const (lkStrName1 "Pair") []))
        (.app (.app (.const (lkStrName2 "Pair" "mk") []) (.lit (.natVal 4)))
          (.lit (.natVal sampleOutBuf)))
    , all := [] }
  have hEqC6 : e6.constants vNameEq = some ⟨1, vEqType⟩ := hLe56.1 _ _ hEqC5
  have hEqR6 : e6.constants vNameEqRefl = some ⟨1, vEqReflType⟩ := hLe56.1 _ _ hEqRefl5
  have hCsI6 : e6.constants vNameCsMk1 =
      some ⟨0, VExpr.apps (.const vNameCs1 []) [vCsIdxP, vCsIdxI, vCsIdxS]⟩ := hLe56.1 _ _ hCsI5
  have hPC6 : e6.constants vNamePair1 = some ⟨0, .sort (.succ .zero)⟩ := hLe36.1 _ _ hPairC3
  have hPM6 : e6.constants vNamePairMk1 =
      some ⟨0, .forallE (.const vNameNat []) (.forallE (.const vNameNat [])
        (.const vNamePair1 []))⟩ := hLe36.1 _ _ hPairMk3
  have hNZ6 : e6.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := hLe36.1 _ _ hNatZ3
  have hNS6 : e6.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := hLe36.1 _ _ hNatS3
  have hS7 := sf_addThm0_step (bud := b6) (lkenv := _) (env := e6)
    (tv := tv7) (ty' := vThmTy) (val' := vThmVal) hTr6 rfl hThmFresh
    (respectsStdHooks_of_root_ne (root := "test_copyxor")
      (fun c hc => by simp [declDeclaredNames] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (.app (.app (.app (.const rfl) (.const rfl))
      (.app (.app (.app (.app (.const rfl) .lit) .lit) .lit) (.const rfl)))
      (.app (.app (.const rfl) .lit) .lit))
    (.app (.app (.const rfl) (.const rfl)) (.app (.app (.const rfl) .lit) .lit))
    ⟨⟨⟨⟨(fun l hl => by simp at hl; subst hl; trivial), (fun _ h => nomatch h)⟩,
       ⟨⟨⟨⟨(fun _ h => nomatch h), (trNatLit_wf 0 0 _).1⟩, (trNatLit_wf 0 0 _).1⟩,
          (trNatLit_wf 0 0 _).1⟩, (fun _ h => nomatch h)⟩⟩, (hOutWf 0).1⟩,
     ⟨⟨⟨trivial, trivial⟩,
       ⟨⟨⟨⟨trivial, (trNatLit_wf 0 0 _).2⟩, (trNatLit_wf 0 0 _).2⟩, (trNatLit_wf 0 0 _).2⟩,
        trivial⟩⟩, (hOutWf 0).2⟩⟩
    ⟨⟨⟨(fun l hl => by simp at hl; subst hl; trivial), (fun _ h => nomatch h)⟩, (hOutWf 0).1⟩,
     ⟨⟨trivial, trivial⟩, (hOutWf 0).2⟩⟩
    (by simp [vThmTy, vEvApp, vPf, vCsIdxP, vCsIdxI, vCsIdxS, vOut, VExpr.apps, List.foldl_cons,
      List.foldl_nil, VExpr.hasConst, hEqC6, hPC6, hCsI6, hPM6,
      show e6.constants vEvalNm = some ⟨0, vEvalTy⟩ by simp [e6, VEnv.addDefEq, VEnv.addConstRaw],
      trNatLit_hasConst (fun n => (e6.constants n).isNone) (by simp [hNZ6]) (by simp [hNS6])])
    (by simp [vThmVal, vOut, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.hasConst,
      hEqR6, hPC6, hPM6,
      trNatLit_hasConst (fun n => (e6.constants n).isNone) (by simp [hNZ6]) (by simp [hNS6])])
    (IsDefEqB.refl_l hEqCong6).toIsDefEq hThmValB6
  obtain ⟨hS7B, hS7U, hPres67, _, hLe67, _⟩ := hS7
  refine ⟨_, _, _,
    .cons hS1B (.cons hS2B (.cons hS3B (.cons hS4B (.cons hS5B (.cons hS6B (.cons hS7B .nil)))))),
    .cons hS1U (.cons hS2U (.cons hS3U (.cons hS4U (.cons hS5U (.cons hS6U (.cons hS7U .nil)))))),
    (VEnv.le_trans hLe13 (VEnv.le_trans hLe36 hLe67)).1 _ _ hFConst1,
    fun p hp => by
      have hsplit : sfWitness2MvSpec.pins =
          sfWitness2MvSpec.pins.take 5 ++ (sfWitness2MvSpec.pins.drop 5).take 2 ++
          [{ name := lkStrName1 "evalWpLqb0", pinKind := 1
           , expected := .defnInfo sfWitness2EvalWpDefn }] := rfl
      rw [hsplit] at hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with (h1 | h2) | rfl
      · exact hPres67 _ _ (hPres56 _ _ (hPres35 _ _ (hPinsNP p h1)))
      · exact hPres67 _ _ (hPres56 _ _ (hPinsCs p h2))
      · exact hPres67 _ _ hFindEval6⟩

public section

/-- Witness 2 bounded (`Sort 0..8`, `0` extra hypotheses beyond `std3`!) single-file acceptance
sequence admitting all 7 declarations of `sfWitness2Decls` including `False : Prop` AND exact
trusted `LKMV` pin agreement (`∀ p ∈ sfWitness2MvSpec.pins, lk'.find? p.name = some p.expected`)!
-/
theorem sfWitness2_seqB8 :
    ∃ (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        sfWitness2Decls bud' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (∀ p ∈ sfWitness2MvSpec.pins, lk'.find? p.name = some p.expected) := by
  obtain ⟨bud', lk', e', hB, _, hF, hPin⟩ := sfW2_chain
  exact ⟨bud', lk', e', hB, hF, hPin⟩

/-- Witness 2 unbounded (`WFStd3StdHooks`) single-file acceptance sequence admitting all 7
declarations of `sfWitness2Decls` including `False : Prop` AND exact trusted `LKMV` pin agreement!
-/
theorem sfWitness2_seqStd3 :
    ∃ (lk' : LkEnv) (e' : SpecVEnv),
      LkSingleFileSeqStd3 {} Spec.VEnv.empty sfWitness2Decls lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (∀ p ∈ sfWitness2MvSpec.pins, lk'.find? p.name = some p.expected) := by
  obtain ⟨_, lk', e', _, hU, hF, hPin⟩ := sfW2_chain
  exact ⟨lk', e', hU, hF, hPin⟩

/-- Coupled `WT28` (`exists_faithful_lqb0_{bounded8,unbounded}`) + `progCopyXor`
(`(4, sampleOutBuf)`) + `JitWpBackend` soundness theorem for Witness 2 (`<= std3`, `0` extra
hypotheses!):
- Reuses `exists_faithful_lqb0_bounded8` & `exists_faithful_lqb0_unbounded`,
- Proves `progCopyXor` satisfies `runSafeLqb0 ... = .ok (4, sampleOutBuf)` and `CallSafe`,
- Proves `IsDefEqB (≤ 8) budFaithfulLqb0_8 envFaithfulLqb0` relates `vRunSafeLqb0IsOk` to
  `Bool.true : Bool` via `envFaithfulLqb0_faithful_bud8.runSafeLqb0_isOk_defEq`, AND
- Couples ANY fitting zero-SFI `JitWpBackend` `B` (`JitWpX64` or `JitWpA64`) to exact
  `decodeJitWpOk ... = (4, sampleOutBuf)` and `B.toSoundInterp.run ... = (4, sampleOutBuf)`! -/
theorem sfWitness2_faithful_copyXor_coupled (B : JitWpBackend) (hfit : B.fits progCopyXor) :
    (∃ (ns : LkAccelNames) (bud : VBudget) (env : SpecVEnv),
      WFStd3B (fun k => k ≤ 8) bud env ∧ VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env) ∧
    (∃ (ns : LkAccelNames) (env : SpecVEnv),
      WFStd3StdHooks env ∧ VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top env) ∧
    runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) ∧
    CallSafe (encodeMod0 progCopyXor) sampleInBuf 8 ∧
    IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (vRunSafeLqb0IsOk {} (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6))
      (.const vNameBoolTrue []) (.const vNameBool []) ∧
    (∃ (jitImg : CodeImage) (jitObs : NativeObs),
      jitImg.arch = B.arch ∧ B.compileMod progCopyXor = .ok jitImg ∧
      jitImg.Returns B.sem jitWpEntrySym
        (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
        #[nvSfSampleInBytes] jitObs ∧
      decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
      B.toSoundInterp.run (encodeMod0 progCopyXor) sampleInBuf 8
        (nvSfSampleInBytes_enc ▸ nv_progCopyXor_callSafe)
        ⟨progCopyXor, nv_progCopyXor_decode, hfit⟩ = (4, sampleOutBuf)) := by
  have hDefEq := envFaithfulLqb0_faithful_bud8.runSafeLqb0_isOk_defEq
    (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6)
  rw [nv_progCopyXor_runSafe] at hDefEq
  exact ⟨exists_faithful_lqb0_bounded8, exists_faithful_lqb0_unbounded,
    nv_progCopyXor_runSafe, nvSfSampleInBytes_enc ▸ nv_progCopyXor_callSafe,
    hDefEq, nv_progCopyXor_jitWp_returns B hfit⟩

/-! ## 5. Plug-and-Play Native `RoCodeImage.Spec` Instantiation Helpers -/

/-- Generic 1-step non-vacuity helper for ANY `RoCodeImage.Spec` on `lk_sf_check_arena_native`. -/
theorem lkSf_roSpec_nonvacuity_at {img : RoCodeImage} {sem : RoNativeSem} {dom : NativeDom}
    {abi : NativeAbi} {post : NativePost} {ins : NativeInputs}
    (hspec : img.Spec sem dom lkSfArenaEntrySym abi post) (hdom : dom ins = true) :
    (¬ img.Spec sem dom lkSfArenaEntrySym abi (fun _ _ => False)) ∧
    (∃ obs, img.Returns sem lkSfArenaEntrySym abi ins obs ∧ post ins obs) :=
  ⟨fun hF => by obtain ⟨_, _, hf⟩ := RoCodeImage.total_of_spec hF hdom; exact hf,
   RoCodeImage.total_of_spec hspec hdom⟩

/-- Transparent shorthand for unbounded `WFStd3StdHooks` + `False` unprovability & `TcCheckRule`
rejection (under `OmegaInaccessible`) on decoded stream `decls`. -/
abbrev LkSfUnboundedNoFalse.{u} (decls : List LkDecl) : Prop :=
  OmegaInaccessible.{u} → ∃ lk' e',
    LkSingleFileSeqStd3 {} Spec.VEnv.empty decls lk' e' ∧
    WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧
    (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
      (¬ ∃ e : LkExpr, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])))

/-- **Plug-and-Play Plain-Mode Witness 1 Helper (`RoCodeImage.Spec`)**:
instantiating ANY `lkSf{X64,Arm64}_spec_of_entries_plain` result at `sfWitness1Ins` immediately
yields non-vacuity (`¬ img.Spec ... False`), termination (`∃ obs, img.Returns ...`), non-empty
decoded stream (`declsOf sfWitness1Ins ≠ []`), AND (whenever `obs.rc = 0#64`) bounded `False`
unprovability (`0` extra hyps beyond `std3`) + unbounded `False` unprovability & `TcCheckRule`
rejection (under `OmegaInaccessible`). -/
theorem lkSf_roSpec_plain_witness1_corollaries
    {img : RoCodeImage} {sem : RoNativeSem} {slabLen : Nat} {extra : NativeDom}
    {declsOf : NativeInputs → List LkDecl}
    (hdom1 : lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extra sfWitness1Ins = true)
    (hdecls1 : declsOf sfWitness1Ins = sfWitness1Decls)
    (hSpecB8 : img.Spec sem (lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extra)
      lkSfArenaEntrySym (lkSfArenaAbi slabLen) (LkSingleFileNativePostB8 declsOf))
    (hSpecStd3 : img.Spec sem (lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extra)
      lkSfArenaEntrySym (lkSfArenaAbi slabLen) (LkSingleFileNativePostStd3 declsOf)) :
    (¬ img.Spec sem (lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extra)
      lkSfArenaEntrySym (lkSfArenaAbi slabLen) (fun _ _ => False)) ∧
    (∃ obs, img.Returns sem lkSfArenaEntrySym (lkSfArenaAbi slabLen) sfWitness1Ins obs) ∧
    declsOf sfWitness1Ins ≠ [] ∧
    (∀ obs, img.Returns sem lkSfArenaEntrySym (lkSfArenaAbi slabLen) sfWitness1Ins obs →
      obs.rc = 0#64 →
      LkSingleFileNativePostB8 declsOf sfWitness1Ins obs ∧
      LkSfUnboundedNoFalse (declsOf sfWitness1Ins)) := by
  obtain ⟨hNv, obs0, hret0, _⟩ := lkSf_roSpec_nonvacuity_at hSpecB8 hdom1
  refine ⟨hNv, ⟨obs0, hret0⟩, hdecls1 ▸ sfWitness1_decode_ok.2.1, fun obs hret hrc => ?_⟩
  refine ⟨RoCodeImage.post_of_returns hSpecB8 hdom1 hret, fun H => ?_⟩
  obtain ⟨lk', e', hseq, _, _, _⟩ := RoCodeImage.post_of_returns hSpecStd3 hdom1 hret hrc
  obtain ⟨hwf, hstd, htr, hnoF⟩ := lkSingleFile_seq_unbounded_consistent H hseq
  exact ⟨lk', e', hseq, hwf, hstd, htr, hnoF⟩

/-- **Plug-and-Play Mode-V Witness 2 Helper (`RoCodeImage.Spec` + `JitWpBackend`)**:
instantiating ANY `lkSf{X64,Arm64}_spec_of_entries_modeV` result at `sfWitness2Ins` immediately
yields non-vacuity, termination, `declsOf sfWitness2Ins ≠ []`, `decodeLkmvBlob` 8-pin match,
live `progCopyXor -> (4, sampleOutBuf)` `JitWp` execution, AND (whenever `obs.rc = 0#64`)
`minHits ≤ decodeModeVHits obs` + bounded & unbounded `False` unprovability + `TcCheckRule`
rejection + universal `JitWp` soundness! -/
theorem lkSf_roSpec_modeV_witness2_corollaries
    {img : RoCodeImage} {sem : RoNativeSem} (B : JitWpBackend) (hfit : B.fits progCopyXor)
    {slabLen minHits : Nat} {extra : NativeDom}
    {declsOf : NativeInputs → List LkDecl}
    (hdom2 : LkSfArenaModeVDom slabLen sfWitness2MvBytes extra sfWitness2Ins = true)
    (hdecls2 : declsOf sfWitness2Ins = sfWitness2Decls)
    (hSpecModeV : img.Spec sem (LkSfArenaModeVDom slabLen sfWitness2MvBytes extra)
      lkSfArenaEntrySym (lkSfArenaAbiModeV slabLen)
      (LkSingleFileNativePostModeV declsOf minHits)) :
    (¬ img.Spec sem (LkSfArenaModeVDom slabLen sfWitness2MvBytes extra)
      lkSfArenaEntrySym (lkSfArenaAbiModeV slabLen) (fun _ _ => False)) ∧
    (∃ obs, img.Returns sem lkSfArenaEntrySym (lkSfArenaAbiModeV slabLen) sfWitness2Ins obs) ∧
    declsOf sfWitness2Ins ≠ [] ∧
    decodeLkmvBlob sfWitness2MvBytes = some sfWitness2MvSpec ∧
    (∃ (jitImg : CodeImage) (jitObs : NativeObs),
      jitImg.arch = B.arch ∧ B.compileMod progCopyXor = .ok jitImg ∧
      jitImg.Returns B.sem jitWpEntrySym
        (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
        #[nvSfSampleInBytes] jitObs ∧
      decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf)) ∧
    (∀ obs, img.Returns sem lkSfArenaEntrySym (lkSfArenaAbiModeV slabLen) sfWitness2Ins obs →
      obs.rc = 0#64 →
      minHits ≤ decodeModeVHits obs ∧
      LkSingleFileNativePostB8 declsOf sfWitness2Ins obs ∧
      LkSfUnboundedNoFalse (declsOf sfWitness2Ins)) ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen) (hdomB : B.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        B.toSoundInterp.run prog inBuf scrLen hsafe hdomB) := by
  obtain ⟨hNv, obs0, hret0, _⟩ := lkSf_roSpec_nonvacuity_at hSpecModeV hdom2
  obtain ⟨jitImg, jitObs, hjA, hcomp, hjRet, hjDec, _⟩ := nv_progCopyXor_jitWp_returns B hfit
  refine ⟨hNv, ⟨obs0, hret0⟩, hdecls2 ▸ sfWitness2_decode_ok.2.1, sfWitness2_mv_decode_ok.1,
    ⟨jitImg, jitObs, hjA, hcomp, hjRet, hjDec⟩, fun obs hret hrc => ?_,
    fun prog inBuf scrLen hsafe hdomB => B.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdomB⟩
  obtain ⟨hB8, hU, hHits⟩ := RoCodeImage.post_of_returns hSpecModeV hdom2 hret
  refine ⟨hHits hrc, hB8, fun H => ?_⟩
  obtain ⟨lk', e', hseq, _, _, _⟩ := hU hrc
  obtain ⟨hwf, hstd, htr, hnoF⟩ := lkSingleFile_seq_unbounded_consistent H hseq
  exact ⟨lk', e', hseq, hwf, hstd, htr, hnoF⟩

/-- **Combined Dual-Witness `RoCodeImage.Spec` Helper**: instantiates BOTH Witness 1 (Plain) and
Witness 2 (Live Mode-V) on the **exact same** `img : RoCodeImage` in a single theorem call,
preserving full non-vacuity, termination, `decodeLkmvBlob` 8-pin match, live `JitWp` execution,
`obs.rc = 0#64` soundness / `False` unprovability / `minHits` bounds, and universal `JitWp`
soundness! -/
theorem lkSf_roSpec_dual_witnesses_corollaries.{u}
    {img : RoCodeImage} {sem : RoNativeSem} (B : JitWpBackend) (hfit : B.fits progCopyXor)
    {slabLen minHits : Nat} {extraPlain extraModeV : NativeDom}
    (hdom1 : lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extraPlain sfWitness1Ins = true)
    (hdom2 : LkSfArenaModeVDom slabLen sfWitness2MvBytes extraModeV sfWitness2Ins = true)
    (hPlainB8 : img.Spec sem (lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extraPlain)
      lkSfArenaEntrySym (lkSfArenaAbi slabLen) (LkSingleFileNativePostB8 sfDeclsOf))
    (hPlainStd3 : img.Spec sem (lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extraPlain)
      lkSfArenaEntrySym (lkSfArenaAbi slabLen) (LkSingleFileNativePostStd3 sfDeclsOf))
    (hModeV : img.Spec sem (LkSfArenaModeVDom slabLen sfWitness2MvBytes extraModeV)
      lkSfArenaEntrySym (lkSfArenaAbiModeV slabLen)
      (LkSingleFileNativePostModeV sfDeclsOf minHits)) :
    (¬ img.Spec sem (lkSfArenaDom (lkSfArenaAbi slabLen) slabLen extraPlain)
      lkSfArenaEntrySym (lkSfArenaAbi slabLen) (fun _ _ => False)) ∧
    (¬ img.Spec sem (LkSfArenaModeVDom slabLen sfWitness2MvBytes extraModeV)
      lkSfArenaEntrySym (lkSfArenaAbiModeV slabLen) (fun _ _ => False)) ∧
    (∃ obs1, img.Returns sem lkSfArenaEntrySym (lkSfArenaAbi slabLen) sfWitness1Ins obs1) ∧
    (∃ obs2, img.Returns sem lkSfArenaEntrySym (lkSfArenaAbiModeV slabLen) sfWitness2Ins obs2) ∧
    sfDeclsOf sfWitness1Ins ≠ [] ∧
    sfDeclsOf sfWitness2Ins ≠ [] ∧
    decodeLkmvBlob sfWitness2MvBytes = some sfWitness2MvSpec ∧
    (∃ (jitImg : CodeImage) (jitObs : NativeObs),
      jitImg.arch = B.arch ∧ B.compileMod progCopyXor = .ok jitImg ∧
      jitImg.Returns B.sem jitWpEntrySym
        (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
        #[nvSfSampleInBytes] jitObs ∧
      decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf)) ∧
    (∀ obs1, img.Returns sem lkSfArenaEntrySym (lkSfArenaAbi slabLen) sfWitness1Ins obs1 →
      obs1.rc = 0#64 →
      LkSingleFileNativePostB8 sfDeclsOf sfWitness1Ins obs1 ∧
      LkSfUnboundedNoFalse.{u} (sfDeclsOf sfWitness1Ins)) ∧
    (∀ obs2, img.Returns sem lkSfArenaEntrySym (lkSfArenaAbiModeV slabLen) sfWitness2Ins obs2 →
      obs2.rc = 0#64 →
      minHits ≤ decodeModeVHits obs2 ∧
      LkSingleFileNativePostB8 sfDeclsOf sfWitness2Ins obs2 ∧
      LkSfUnboundedNoFalse.{u} (sfDeclsOf sfWitness2Ins)) ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen) (hdomB : B.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        B.toSoundInterp.run prog inBuf scrLen hsafe hdomB) := by
  have h1 := lkSf_roSpec_plain_witness1_corollaries.{u} hdom1 sfWitness1_decode_ok.2.2.2.2
    hPlainB8 hPlainStd3
  have h2 := lkSf_roSpec_modeV_witness2_corollaries.{u} B hfit hdom2
    sfWitness2_decode_ok.2.2.2.2 hModeV
  exact ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
    h1.2.2.2, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2⟩

end

/-! ## 6. `#assert_std3` Axiom Hygiene Audit -/

private theorem lkSfConcreteWitnesses_std3_bundle : True := by
  let _ := @sfWitness1_dom_true; let _ := @sfWitness1_dom_true_default
  let _ := @sfWitness1_decode_ok; let _ := @sfWitness1_seqB8; let _ := @sfWitness1_seqStd3
  let _ := @sfWitness2_modeVDom_true; let _ := @sfWitness2_modeVDom_true_default
  let _ := @sfWitness2_decode_ok; let _ := @sfWitness2_mv_decode_ok
  let _ := @sfWitness2_seqB8; let _ := @sfWitness2_seqStd3
  let _ := @sfWitness2_faithful_copyXor_coupled; let _ := @lkSf_roSpec_nonvacuity_at
  let _ := @lkSf_roSpec_plain_witness1_corollaries.{0}
  let _ := @lkSf_roSpec_modeV_witness2_corollaries.{0}
  let _ := @lkSf_roSpec_dual_witnesses_corollaries.{0}
  trivial

#assert_std3 lkSfConcreteWitnesses_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses

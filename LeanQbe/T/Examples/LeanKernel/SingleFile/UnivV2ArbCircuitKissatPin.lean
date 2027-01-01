/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynSem
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinFullLink
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
public import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Kissat `mvKissatCicArb` 12-Pin & Dynamic Hit-Soundness Layer
(`SingleFile/UnivV2ArbCircuitKissatPin`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Generalizes `UnivV2PinDynSem` + `UnivV2PinDynKissat` from the singleton `kissatUnsatProgBytes`
(`workCap = 8192`, `stubRet = 20`) to **ARBITRARY `BVP1` circuits
`(progBytes fuelBytes : List UInt8) (workCap : Nat)`**:

1. **Parameterized `mvKissatCicArb`, `kwPinWpCtorTypeArb`, `kwPinSpecsArb`, `kwPinBlobArb`:**
   - Exact definitional specialization (`rfl`) to `mv_kissat_cic`, `kwPinWpCtorType`, `kwPinSpecs`,
     and `kwPinBlob` at `(kissatUnsatProgNat, kissatFuelNat, kissatWorkCap8K, 20)`.
   - Exact symbolic `decodeLkmvBlob` round-trip (`mvKissatCicArb_decode_exact`) for arbitrary
     `progNat < (2^64)^64`, `fuelNat < (2^64)^64`, `workCap < 2^64`, `stubRet < 2^64`.
   - Non-empty, mdata-free, non-reflexive 12-pin characterization
     (`kwPinSpecsArb_noMData_and_not_refl`) + `lkSfEnvPassesPins_kwPinSpecsArb_extract`.
2. **Universal Arbitrary-Circuit `bv_solve_bytes_buf` Execution & Soundness
   (`bvSolve_arbCircuit_slabIndep_sound`):**
   - Given ANY `(progBytes fuelBytes : List UInt8) (workCap : Nat)` with
     `progBytes.length + fuelBytes.length + workCap ≤ qbe3MaxBytes`, combines
     `bvSolve_universal_qbe3WpSingleton`, `bvSolve_universal_alignedSlabIndep`, and
     `BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_parse` to deliver the unique
     `rc : UInt64` with `NativeBinAlignedSlabIndep`, UNSAT soundness
     (`rc = 20#64 → ∀ e, BVProg.parse progBytes = some e → e.Unsat`), and SAT non-forgeability
     (`(∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → rc ≠ 20#64`).
3. **Parameterized Dynamic 12-Pin Hit → `V2DynHitSoundB8` + `LkDefEqRel` + UNSAT/SAT Bridge
   (`V2ArbKissatCicHitB8`, `v2ArbKissatHitB8_to_dynHitSound`,
   `obstruct_arbCircuit_sat_claim20_impossible`):**
   - Forces `b0 = ByteArray.mk progBytes.toArray ∧ b1 = ByteArray.mk fuelBytes.toArray ∧
     workCap' = workCap` via `nativeBinWp_bytes_unique_arb_of_wfStd3CastB`, pins `rc.toNat =
     stubRet`, delivers BOTH `V2DynHitSoundB8` and `LkDefEqRel lkenv eE (.lit (.natVal rc.toNat))`,
     and proves SAT circuits CANNOT forge `rc = 20#64` or `IsDefEqCastB ... (trNatLit 20) Nat`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatPin

open Std.Tactic.BVDecide
open LeanQbe.T hiding VEnv
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.TcEnvMetaCastCore
open Accel.Qbe3WpKernelSound
open SingleFile.ByteSemBridge
open SingleFile.ConcreteWitnesses
open SingleFile.KissatWitness
open SingleFile.NativeBinCb
open SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp
open SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.UnivNativeBinSlabIndepBitblast
open SingleFile.UnivTcFullCicBase
open SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivMetaIndPreserveWitness
open SingleFile.UnivKissatGEnvEnv
open SingleFile.UnivKissatGEnvTrEnv
open SingleFile.UnivV2AccelSoundBase
open SingleFile.UnivV2PinRoDecode
open SingleFile.UnivV2PinDynSem
open SingleFile.UnivV2PinDynCb
open SingleFile.UnivV2PinFullLink

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitKissatPin leaked arch imports: {arch.toList}"

private theorem akp_opt_bind_eq {α β : Type _} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem akp_sfEvalExprsRev_one_len (ns : List LkName) (ls : List LkLevel)
    (e : SfExprEnc) (len : Nat) (acc r : List LkExpr)
    (h : sfEvalExprsRev ns ls [e] len acc = some r) : r.length = acc.length + 1 := by
  cases e with
  | bvar _ => simp [sfEvalExprsRev] at h; subst h; rfl
  | sort li =>
    simp only [sfEvalExprsRev] at h
    rcases akp_opt_bind_eq h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | const ni lvs =>
    simp only [sfEvalExprsRev] at h
    rcases akp_opt_bind_eq h with ⟨_, _, h⟩
    by_cases hgt : lvs.length > 256
    · simp only [hgt, ↓reduceIte] at h; cases h
    · simp only [hgt, ↓reduceIte] at h
      rcases akp_opt_bind_eq h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | app fi ai =>
    simp only [sfEvalExprsRev] at h
    rcases akp_opt_bind_eq h with ⟨_, _, h⟩; rcases akp_opt_bind_eq h with ⟨_, _, h⟩
    injection h with h; subst h; rfl
  | lam ni ti bi _ | forallE ni ti bi _ =>
    simp only [sfEvalExprsRev] at h
    rcases akp_opt_bind_eq h with ⟨_, _, h⟩; rcases akp_opt_bind_eq h with ⟨_, _, h⟩
    rcases akp_opt_bind_eq h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | litNat _ | litNatBig _ => simp [sfEvalExprsRev] at h; subst h; rfl

private theorem akp_kwEvalExprsAux_eq_rev (ns : List LkName) (ls : List LkLevel)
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
          rw [List.length_reverse, akp_sfEvalExprsRev_one_len ns ls e acc.length acc.reverse r1 h1,
            List.length_reverse]
        change kwEvalExprsAux _ _ _ _ = _
        rw [ih r1.reverse, hlen, List.reverse_reverse]
        rfl
    | litStr s =>
      simp only [kwEvalExprsAux, kwEvalExprsRev, sf_arr_push_mk]
      have h := ih (acc ++ [.lit (.strVal s.toUTF8.data.toList)])
      simpa [List.reverse_append] using h

private theorem akp_kwEncExpr_len_le {e : KwExprEnc}
    (hs : match e with
      | .base b => sfExprSmallB b = true
      | .litStr s => s.toUTF8.data.toList.length ≤ 512) :
    (kwEncExpr e).length ≤ 517 := by
  cases e with
  | base b => exact sfEncExpr_len_le hs
  | litStr s =>
    simp only [kwEncExpr, sfPu8, sfPstr, sfPu32, List.length_append, List.length_cons,
      List.length_nil]
    omega

private theorem akp_kwFlatMap_expr_len_le :
    ∀ (es : List KwExprEnc),
      (∀ e ∈ es, match e with
        | .base b => sfExprSmallB b = true
        | .litStr s => s.toUTF8.data.toList.length ≤ 512) →
      (es.flatMap kwEncExpr).length ≤ 517 * es.length
  | [], _ => Nat.le_refl 0
  | e :: es, h => by
    have h1 := akp_kwEncExpr_len_le (h e List.mem_cons_self)
    have h2 := akp_kwFlatMap_expr_len_le es (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

private theorem akp_trNatLit_inst (n : Nat) (a : VExpr) (k : Nat) :
    (trNatLit n).inst a k = trNatLit n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [trNatLit, vNatSucc, VExpr.inst, ih]

private theorem akp_trNatLit_instL (n : Nat) (ls : List VLevel) :
    (trNatLit n).instL ls = trNatLit n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [trNatLit, vNatSucc, VExpr.instL, ih]

private theorem akp_vExpr_liftN_succ (e : VExpr) (k : Nat) :
    (e.liftN k 0).liftN 1 k = e.liftN (k + 1) 0 := by
  have hgen : ∀ (t : VExpr) (c : Nat), (t.liftN k c).liftN 1 (c + k) = t.liftN (k + 1) c := by
    intro t
    induction t with
    | bvar i =>
      intro c
      simp only [VExpr.liftN]
      split
      · rename_i h1
        simp only [VExpr.liftN]
        split
        · simp only [VExpr.bvar.injEq]; omega
        · omega
      · rename_i h1
        simp only [VExpr.liftN]
        split
        · omega
        · rfl
    | sort _ => intro _; rfl
    | const _ _ => intro _; rfl
    | app f a ihf iha => intro c; simp only [VExpr.liftN, ihf c, iha c]
    | lam ty b iht ihb =>
      intro c
      simp only [VExpr.liftN, iht c]
      have h1 := ihb (c + 1)
      have h2 : c + 1 + k = c + k + 1 := by omega
      rw [h2] at h1; rw [h1]
    | forallE ty b iht ihb =>
      intro c
      simp only [VExpr.liftN, iht c]
      have h1 := ihb (c + 1)
      have h2 : c + 1 + k = c + k + 1 := by omega
      rw [h2] at h1; rw [h1]
  simpa using hgen e 0

private theorem akp_vExpr_inst_liftN_hi (e a : VExpr) (k : Nat) :
    (e.liftN (k + 1) 0).inst a k = e.liftN k 0 := by
  rw [← akp_vExpr_liftN_succ e k]
  have hgen : ∀ (t u : VExpr) (d : Nat), (t.liftN 1 d).inst u d = t := by
    intro t
    induction t with
    | bvar i =>
      intro u d
      simp only [VExpr.liftN]
      split
      · rename_i h1
        simp only [VExpr.inst]
        split
        · omega
        · split
          · omega
          · simp only [VExpr.bvar.injEq]; omega
      · rename_i h1
        simp only [VExpr.inst]
        split
        · rfl
        · omega
    | sort _ => intro _ _; rfl
    | const _ _ => intro _ _; rfl
    | app f b ihf ihb => intro u d; simp only [VExpr.liftN, VExpr.inst, ihf u d, ihb u d]
    | lam ty b iht ihb => intro u d; simp only [VExpr.liftN, VExpr.inst, iht u d, ihb u (d + 1)]
    | forallE ty b iht ihb =>
      intro u d; simp only [VExpr.liftN, VExpr.inst, iht u d, ihb u (d + 1)]
  exact hgen (e.liftN k 0) a k

private theorem akp_wfStd3CastB_curIdx_lt {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf := by
  induction hwf with
  | empty _ _ => intro _ _ _ _ _ _ h; exact False.elim h
  | @decl _ _ _ _ _ _ d _ _ _ ih =>
    intro I np ni nf nrecs curIdx h
    rcases h with h1 | h2
    · exact ih h1
    · cases d with
      | induct decl =>
        rcases h2 with ⟨_, _, _, _, _, _, _, rfl, _, hlt, _, _⟩
        exact hlt
      | _ => exact False.elim h2

private theorem akp_hasTypeCastB_trNatLit {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hNat : VEnvHasNatRec1 bud env) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (trNatLit n) (.const vNameNat []) := by
  induction n with
  | zero =>
    exact .constDF hNat.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hNat.2.2.2.2.2.2.2.1
  | succ k ih =>
    have hSc : HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hNat.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hNat.2.2.2.2.2.2.2.2.1
    exact .appDF hSc ih

private theorem akp_hasTypeCastB_vBAExpr {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hNat : VEnvHasNatRec1 bud env) (hBa : VEnvHasByteArrayRec1 bud env) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (vBAExpr n) (.const vNameByteArray []) := by
  have hMk : HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (.const vNameByteArrayMk [])
      (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
    .constDF hBa.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hBa.2.2.2.2.2.2.2.1
  exact .appDF hMk (akp_hasTypeCastB_trNatLit hNat n)

private theorem akp_hasTypeCastB_trNatLit_u64 {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {symIdx : VExpr} {b0Nat b1Nat workCap : Nat}
    (hNat : VEnvHasNatRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env symIdx b0Nat b1Nat workCap) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (trNatLit n) (.const vNameUInt64W []) := by
  have hU64EqNat : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
    have hEx := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
      (oneCtor := oc) (U := U) (v := v) (Γ := Γ) (ls := []) hWp.2.2.2.1 rfl
      (fun _ h => nomatch h) (by simpa using hWp.2.2.2.2.2.2.2.2.2.1)
    simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using hEx
  exact .defeq (u := .succ .zero) (by simp [VLevel.eval]) (.symm hU64EqNat)
    (akp_hasTypeCastB_trNatLit hNat n)

private theorem akp_trExprS_vEvalBinVal_inv {env : Spec.VEnv} {lkenv : LkEnv}
    {stubRet : Nat} {val' : VExpr}
    (h : TrExprS env lkenv [] .empty (kwPinEvalNbVal stubRet) val') :
    val' = vEvalBinVal stubRet := by
  dsimp only [kwPinEvalNbVal] at h
  cases h with | lam hS h1 =>
  cases hS with | const hu0 =>
  simp [lkLevelsToVLevels] at hu0; subst hu0
  cases h1 with | lam hB0 h2 =>
  cases hB0 with | const hu1 =>
  simp [lkLevelsToVLevels] at hu1; subst hu1
  cases h2 with | lam hB1 h3 =>
  cases hB1 with | const hu2 =>
  simp [lkLevelsToVLevels] at hu2; subst hu2
  cases h3 with | lam hU h4 =>
  cases hU with | const hu3 =>
  simp [lkLevelsToVLevels] at hu3; subst hu3
  cases h4 with | lam hW h5 =>
  cases hW with | app hW1 hW0 =>
  cases hW0 with | bvar hb0 =>
  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb0; subst hb0
  cases hW1 with | app hW2 hWb1 =>
  cases hWb1 with | bvar hb1 =>
  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb1; subst hb1
  cases hW2 with | app hW3 hWb2 =>
  cases hWb2 with | bvar hb2 =>
  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb2; subst hb2
  cases hW3 with | app hWh hWb3 =>
  cases hWb3 with | bvar hb3 =>
  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb3; subst hb3
  cases hWh with | const hu4 =>
  simp [lkLevelsToVLevels] at hu4; subst hu4
  cases h5 with | lit => rfl

private theorem akp_trExprS_vEvalBinTy_inv {env : Spec.VEnv} {lkenv : LkEnv} {ty' : VExpr}
    (h : TrExprS env lkenv [] .empty kwPinEvalNbType ty') :
    ty' = vEvalBinTy := by
  dsimp only [kwPinEvalNbType] at h
  cases h with | forallE hS h1 =>
  cases hS with | const hu0 =>
  simp [lkLevelsToVLevels] at hu0; subst hu0
  cases h1 with | forallE hB0 h2 =>
  cases hB0 with | const hu1 =>
  simp [lkLevelsToVLevels] at hu1; subst hu1
  cases h2 with | forallE hB1 h3 =>
  cases hB1 with | const hu2 =>
  simp [lkLevelsToVLevels] at hu2; subst hu2
  cases h3 with | forallE hU h4 =>
  cases hU with | const hu3 =>
  simp [lkLevelsToVLevels] at hu3; subst hu3
  cases h4 with | forallE hW h5 =>
  cases hW with | app hW1 hW0 =>
  cases hW0 with | bvar hb0 =>
  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb0; subst hb0
  cases hW1 with | app hW2 hWb1 =>
  cases hWb1 with | bvar hb1 =>
  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb1; subst hb1
  cases hW2 with | app hW3 hWb2 =>
  cases hWb2 with | bvar hb2 =>
  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb2; subst hb2
  cases hW3 with | app hWh hWb3 =>
  cases hWb3 with | bvar hb3 =>
  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb3; subst hb3
  cases hWh with | const hu4 =>
  simp [lkLevelsToVLevels] at hu4; subst hu4
  cases h5 with | const hu5 =>
  simp [lkLevelsToVLevels] at hu5; subst hu5
  rfl

public section

/-! ## 1. Parameterized `mvKissatCicArb` & 12-Pin Specs -/

/-- Parameterized CIC-faithful `LKMV` pin blob for ANY `(progNat fuelNat workCap stubRet : Nat)`
using the exact 12-pin `mvKissatPins` layout (`evalWpName = evalNativeBinRc`,
`csHead = NativeBinWp`, `resOkHead = prodMkHead = csWithinHead = none`). -/
@[expose] def mvKissatCicArb (progNat fuelNat workCap stubRet : Nat) : List UInt8 :=
  kwEncLkmvBlob (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
    (kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat workCap stubRet stubRet)
    { evalWpName := 14, csHead := 28, pins := mvKissatPins }

/-- Parameterized `LkExpr` type of `NativeBinWp.mk_bv_unsat` pinned at
`(progNat, fuelNat, workCap)`. -/
@[expose] def kwPinWpCtorTypeArb (progNat fuelNat workCap : Nat) : LkExpr :=
  .app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") [])
    (.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)))
    (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal progNat))))
    (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal fuelNat))))
    (.lit (.natVal workCap))

/-- Parameterized 12-entry `List LkSfPinSpec` decoded from
`mvKissatCicArb progNat fuelNat workCap stubRet`. -/
@[expose] def kwPinSpecsArb (progNat fuelNat workCap stubRet : Nat) : List LkSfPinSpec :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eWp := LkExpr.const (lkStrName1 "NativeBinWp") []
  let eSym := LkExpr.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)
  let eWp3 := LkExpr.app (.app (.app (.app eWp eSym) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let eEvBody := LkExpr.app (.app (.app (.app (.app (.const (lkStrName1 "evalNativeBinRc") [])
    eSym) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  [ { name := lkStrName1 "Nat", pinKind := 2
    , expected := .inductInfo
        { toConstantVal :=
            { name := lkStrName1 "Nat", levelParams := [], type := .sort (.succ .zero) }
        , numParams := 0, numIndices := 0, all := [lkStrName1 "Nat"]
        , ctors := [lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"]
        , numNested := 0, isRec := true, isUnsafe := false, isReflexive := false } }
  , { name := lkStrName2 "Nat" "zero", pinKind := 3
    , expected := .ctorInfo
        { toConstantVal := { name := lkStrName2 "Nat" "zero", levelParams := [], type := eNat }
        , induct := lkStrName1 "Nat", cidx := 0, numParams := 0, numFields := 0
        , isUnsafe := false } }
  , { name := lkStrName2 "Nat" "succ", pinKind := 3
    , expected := .ctorInfo
        { toConstantVal :=
            { name := lkStrName2 "Nat" "succ", levelParams := []
            , type := .forallE (lkStrName1 "a") eNat eNat .default }
        , induct := lkStrName1 "Nat", cidx := 1, numParams := 0, numFields := 1
        , isUnsafe := false } }
  , { name := lkStrName1 "String", pinKind := 2
    , expected := .inductInfo
        { toConstantVal :=
            { name := lkStrName1 "String", levelParams := [], type := .sort (.succ .zero) }
        , numParams := 0, numIndices := 0, all := [lkStrName1 "String"]
        , ctors := [lkStrName2 "String" "mk"]
        , numNested := 0, isRec := false, isUnsafe := false, isReflexive := false } }
  , { name := lkStrName2 "String" "mk", pinKind := 3
    , expected := .ctorInfo
        { toConstantVal :=
            { name := lkStrName2 "String" "mk", levelParams := []
            , type := .forallE (lkStrName1 "a") eNat eStr .default }
        , induct := lkStrName1 "String", cidx := 0, numParams := 0, numFields := 1
        , isUnsafe := false } }
  , { name := lkStrName1 "UInt64", pinKind := 1
    , expected := .defnInfo
        { toConstantVal :=
            { name := lkStrName1 "UInt64", levelParams := [], type := .sort (.succ .zero) }
        , value := eNat, hints := .regularHint 1#32, safety := .safeDef, all := [] } }
  , { name := lkStrName1 "ByteArray", pinKind := 2
    , expected := .inductInfo
        { toConstantVal :=
            { name := lkStrName1 "ByteArray", levelParams := [], type := .sort (.succ .zero) }
        , numParams := 0, numIndices := 0, all := [lkStrName1 "ByteArray"]
        , ctors := [lkStrName2 "ByteArray" "mk"]
        , numNested := 0, isRec := false, isUnsafe := false, isReflexive := false } }
  , { name := lkStrName2 "ByteArray" "mk", pinKind := 3
    , expected := .ctorInfo
        { toConstantVal :=
            { name := lkStrName2 "ByteArray" "mk", levelParams := []
            , type := .forallE (lkStrName1 "a") eNat eBA .default }
        , induct := lkStrName1 "ByteArray", cidx := 0, numParams := 0, numFields := 1
        , isUnsafe := false } }
  , { name := lkStrName1 "NativeBinWp", pinKind := 2
    , expected := .inductInfo
        { toConstantVal :=
            { name := lkStrName1 "NativeBinWp", levelParams := []
            , type := .forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
                (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64 (.sort .zero)
                  .default) .default) .default) .default }
        , numParams := 0, numIndices := 4, all := [lkStrName1 "NativeBinWp"]
        , ctors := [lkStrName2 "NativeBinWp" "mk_bv_unsat"]
        , numNested := 0, isRec := false, isUnsafe := false, isReflexive := false } }
  , { name := lkStrName2 "NativeBinWp" "mk_bv_unsat", pinKind := 3
    , expected := .ctorInfo
        { toConstantVal :=
            { name := lkStrName2 "NativeBinWp" "mk_bv_unsat", levelParams := []
            , type := kwPinWpCtorTypeArb progNat fuelNat workCap }
        , induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
        , isUnsafe := false } }
  , { name := lkStrName1 "evalNativeBinRc", pinKind := 1
    , expected := .defnInfo
        { toConstantVal :=
            { name := lkStrName1 "evalNativeBinRc", levelParams := [], type := kwPinEvalNbType }
        , value := kwPinEvalNbVal stubRet, hints := .regularHint 2#32
        , safety := .safeDef, all := [] } }
  , { name := lkStrName1 "bvSolveRc", pinKind := 1
    , expected := .defnInfo
        { toConstantVal :=
            { name := lkStrName1 "bvSolveRc", levelParams := []
            , type := .forallE (lkStrName1 "b0") eBA (.forallE (lkStrName1 "b1") eBA
                (.forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") eWp3 eU64 .default)
                  .default) .default) .default }
        , value := .lam (lkStrName1 "b0") eBA (.lam (lkStrName1 "b1") eBA
            (.lam (lkStrName1 "w") eU64 (.lam (lkStrName1 "h") eWp3 eEvBody .default)
              .default) .default) .default
        , hints := .regularHint 3#32, safety := .safeDef, all := [] } } ]

/-- Parameterized `LkSfModeVBlob` decoded from `mvKissatCicArb progNat fuelNat workCap stubRet`. -/
@[expose] def kwPinBlobArb (progNat fuelNat workCap stubRet : Nat) : LkSfModeVBlob :=
  { rslWpName := none
  , evalWpName := some (lkStrName1 "evalNativeBinRc")
  , resOkHead := none
  , prodMkHead := none
  , csWithinHead := none
  , csHead := some (.const (lkStrName1 "NativeBinWp") [])
  , pins := kwPinSpecsArb progNat fuelNat workCap stubRet }

/-- Exact definitional specialization: `mvKissatCicArb` at `(kissatUnsatProgNat, kissatFuelNat,
kissatWorkCap8K, 20)` is definitionally equal to `mv_kissat_cic` (`rfl`). -/
theorem mvKissatCicArb_unsat_eq :
    mvKissatCicArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20 = mv_kissat_cic := rfl

theorem kwPinWpCtorTypeArb_unsat_eq (workCap : Nat) :
    kwPinWpCtorTypeArb kissatUnsatProgNat kissatFuelNat workCap = kwPinWpCtorType workCap := rfl

theorem kwPinSpecsArb_unsat_eq (workCap stubRet : Nat) :
    kwPinSpecsArb kissatUnsatProgNat kissatFuelNat workCap stubRet =
      kwPinSpecs workCap stubRet := rfl

theorem kwPinBlobArb_unsat_eq (workCap stubRet : Nat) :
    kwPinBlobArb kissatUnsatProgNat kissatFuelNat workCap stubRet =
      kwPinBlob workCap stubRet := rfl

/-- Exact symbolic `decodeLkmvBlob` round-trip for `mvKissatCicArb` at ARBITRARY
`(progNat fuelNat workCap stubRet : Nat)` within `litNatBig` (`< (2^64)^64`) and `u64` bounds. -/
theorem mvKissatCicArb_decode_exact (progNat fuelNat workCap stubRet : Nat)
    (hp : progNat < (2 ^ 64) ^ 64) (hf : fuelNat < (2 ^ 64) ^ 64)
    (hw : workCap < 2 ^ 64) (hs : stubRet < 2 ^ 64) :
    (mvKissatCicArb progNat fuelNat workCap stubRet).length ≤ 16777216 ∧
    decodeU64LE (mvKissatCicArb progNat fuelNat workCap stubRet) =
      (mvKissatCicArb progNat fuelNat workCap stubRet).length ∧
    decodeLkmvBlob (mvKissatCicArb progNat fuelNat workCap stubRet) =
      some (kwPinBlobArb progNat fuelNat workCap stubRet) := by
  have hExSmall : ∀ e ∈ kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat workCap stubRet stubRet,
      match e with
      | .base b => sfExprSmallB b = true
      | .litStr s => s.toUTF8.data.toList.length ≤ 512 := by
    intro e he
    simp only [kwBaseExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | decide
  have hExLen : ((kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat workCap stubRet
      stubRet).flatMap kwEncExpr).length ≤ 517 * 84 := by
    have h1 := akp_kwFlatMap_expr_len_le _ hExSmall
    have h84 : (kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat workCap stubRet
        stubRet).length = 84 := by simp [kwBaseExprs]
    rwa [h84] at h1
  have hLenLe : (mvKissatCicArb progNat fuelNat workCap stubRet).length ≤ 16777216 := by
    unfold mvKissatCicArb kwEncLkmvBlob
    have h8 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
    have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
    have hNmL : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").flatMap sfEncName).length ≤ 500 := by
      simp only [kwBaseNames, List.flatMap_cons, List.flatMap_nil, List.length_append,
        List.length_nil, sfEncName, sfPu8, sfPu32, sfPstr, List.length_cons]
      decide
    have hLvL : (kwBaseLevels.flatMap sfEncLevel).length ≤ 50 := by
      simp only [kwBaseLevels, List.flatMap_cons, List.flatMap_nil, List.length_append,
        List.length_nil, sfEncLevel, sfPu8, sfPu32, List.length_cons]
      decide
    have hPnL : (mvKissatPins.flatMap sfEncPin).length ≤ 1000 := by
      simp only [mvKissatPins, List.flatMap_cons, List.flatMap_nil, List.length_append,
        List.length_nil, sfEncPin, sfPu8, sfPu32, sfPu64, sfPidxList, List.length_cons]
      decide
    simp only [List.length_append, h8, h32]
    omega
  have hHdr : decodeU64LE (mvKissatCicArb progNat fuelNat workCap stubRet) =
      (mvKissatCicArb progNat fuelNat workCap stubRet).length :=
    decodeU64LE_kwEncLkmvBlob _ _ _ _ (Nat.lt_of_le_of_lt hLenLe (by decide))
  have hExOk : (kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat
      workCap stubRet stubRet).all kwExprEncOkB = true := by
    simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
      decide_eq_true hp, decide_eq_true hf, decide_eq_true hw, decide_eq_true hs]
    decide
  have hNmOk : (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").all sfNameEncOkB = true := by
    simp only [kwBaseNames, List.all_cons, List.all_nil, sfNameEncOkB]
    decide
  have hDec : decodeLkmvBlob (mvKissatCicArb progNat fuelNat workCap stubRet) =
      kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
        (kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat workCap stubRet stubRet)
        { evalWpName := 14, csHead := 28, pins := mvKissatPins } :=
    decodeLkmvBlob_kwEncLkmvBlob _ _ _ _ hNmOk (by decide) hExOk
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide)
      ⟨by decide, by decide, by simp [kwBaseExprs], by decide, by decide, hLenLe⟩
  have hEval : kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat workCap stubRet stubRet)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins } =
      some (kwPinBlobArb progNat fuelNat workCap stubRet) := by
    unfold kwPinBlobArb kwPinSpecsArb kwPinWpCtorTypeArb kwPinEvalNbType kwPinEvalNbVal
    unfold kwEvalLkmv
    have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length > 65536 ||
        kwBaseLevels.length > 65536 ||
        (kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat workCap stubRet stubRet).length > 65536 ||
        mvKissatPins.length == 0 || mvKissatPins.length > 256) = false := by
      simp [kwBaseNames, kwBaseLevels, kwBaseExprs, mvKissatPins]
    simp only [hG, Bool.false_eq_true, ↓reduceIte]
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
    simp only [hNmEv, bind, Option.bind]
    rw [show sfEvalLevelsAux _ kwBaseLevels #[] =
      some #[.zero, .succ .zero, .param (lkStrName1 "u")] from rfl]
    dsimp only [Option.bind]
    rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, akp_kwEvalExprsAux_eq_rev]
    rfl
  exact ⟨hLenLe, hHdr, hDec.trans hEval⟩

/-- All `12` pins of `kwPinSpecsArb progNat fuelNat workCap stubRet` are non-empty, mdata-free
(`LkConstInfoNoMData`), non-reflexive on `.inductInfo`, and `kwPinBlobArb` satisfies
`LkSfModeVBlobTier13Null`. -/
theorem kwPinSpecsArb_noMData_and_not_refl (progNat fuelNat workCap stubRet : Nat) :
    kwPinSpecsArb progNat fuelNat workCap stubRet ≠ [] ∧
    (kwPinSpecsArb progNat fuelNat workCap stubRet).length = 12 ∧
    LkSfModeVBlobTier13Null (kwPinBlobArb progNat fuelNat workCap stubRet) ∧
    (∀ p ∈ kwPinSpecsArb progNat fuelNat workCap stubRet,
      LkConstInfoNoMData p.expected ∧
      (∀ iv, p.expected = .inductInfo iv → iv.isReflexive = false)) := by
  refine ⟨by simp [kwPinSpecsArb], by simp [kwPinSpecsArb], ⟨rfl, rfl, rfl, rfl⟩, fun p hp => ?_⟩
  simp only [kwPinSpecsArb, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi; rfl⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi; rfl⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi; rfl⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi; rfl⟩
  · exact ⟨lkConstInfoNoMData_of_bool (by
      simp [lkConstInfoNoMDataBool, lkExprNoMDataBool, kwPinWpCtorTypeArb]),
      fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool (by
      simp [lkConstInfoNoMDataBool, lkExprNoMDataBool, kwPinEvalNbType, kwPinEvalNbVal]),
      fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩

/-- Extracting exact `UInt64`, `ByteArray.mk`, `NativeBinWp.mk_bv_unsat` (at arbitrary
`(progNat, fuelNat, workCap)`), and `evalNativeBinRc` (at `stubRet`) from any `lkenv` passing
`kwPinSpecsArb progNat fuelNat workCap stubRet`. -/
theorem lkSfEnvPassesPins_kwPinSpecsArb_extract {lkenv : LkEnv}
    {progNat fuelNat workCap stubRet : Nat}
    (hp : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet)) :
    (lkenv.find? (lkStrName1 "UInt64") = some (.defnInfo
      { toConstantVal :=
          { name := lkStrName1 "UInt64", levelParams := [], type := .sort (.succ .zero) }
      , value := .const (lkStrName1 "Nat") [], hints := .regularHint 1#32
      , safety := .safeDef, all := [] })) ∧
    (∃ ci : LkConstInfo, lkenv.find? lkV2BaMkName = some ci) ∧
    (lkenv.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") = some (.ctorInfo
      { toConstantVal :=
          { name := lkStrName2 "NativeBinWp" "mk_bv_unsat", levelParams := []
          , type := kwPinWpCtorTypeArb progNat fuelNat workCap }
      , induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
      , isUnsafe := false })) ∧
    (lkenv.find? (lkStrName1 "evalNativeBinRc") = some (.defnInfo
      { toConstantVal :=
          { name := lkStrName1 "evalNativeBinRc", levelParams := [], type := kwPinEvalNbType }
      , value := kwPinEvalNbVal stubRet, hints := .regularHint 2#32
      , safety := .safeDef, all := [] })) := by
  have hall := hp.2
  have hU64 : lkenv.find? (lkStrName1 "UInt64") = some (.defnInfo
      { toConstantVal :=
          { name := lkStrName1 "UInt64", levelParams := [], type := .sort (.succ .zero) }
      , value := .const (lkStrName1 "Nat") [], hints := .regularHint 1#32
      , safety := .safeDef, all := [] }) := by
    obtain ⟨got, hf, hm⟩ := hall
      ((kwPinSpecsArb progNat fuelNat workCap stubRet)[5]'(by simp [kwPinSpecsArb]))
      (List.getElem_mem _)
    dsimp only [kwPinSpecsArb, lkSfPinMatchesInfo] at hf hm
    cases got with
    | defnInfo gv => rw [hm.2.2] at hf; exact hf
    | _ => exact False.elim hm
  have hBa : ∃ ci : LkConstInfo, lkenv.find? lkV2BaMkName = some ci := by
    obtain ⟨got, hf, _⟩ := hall
      ((kwPinSpecsArb progNat fuelNat workCap stubRet)[7]'(by simp [kwPinSpecsArb]))
      (List.getElem_mem _)
    exact ⟨got, hf⟩
  have hWpCtor : lkenv.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") = some (.ctorInfo
      { toConstantVal :=
          { name := lkStrName2 "NativeBinWp" "mk_bv_unsat", levelParams := []
          , type := kwPinWpCtorTypeArb progNat fuelNat workCap }
      , induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
      , isUnsafe := false }) := by
    obtain ⟨got, hf, hm⟩ := hall
      ((kwPinSpecsArb progNat fuelNat workCap stubRet)[9]'(by simp [kwPinSpecsArb]))
      (List.getElem_mem _)
    dsimp only [kwPinSpecsArb, lkSfPinMatchesInfo] at hf hm
    cases got with
    | ctorInfo gv => rw [hm.2.2] at hf; exact hf
    | _ => exact False.elim hm
  have hEv : lkenv.find? (lkStrName1 "evalNativeBinRc") = some (.defnInfo
      { toConstantVal :=
          { name := lkStrName1 "evalNativeBinRc", levelParams := [], type := kwPinEvalNbType }
      , value := kwPinEvalNbVal stubRet, hints := .regularHint 2#32
      , safety := .safeDef, all := [] }) := by
    obtain ⟨got, hf, hm⟩ := hall
      ((kwPinSpecsArb progNat fuelNat workCap stubRet)[10]'(by simp [kwPinSpecsArb]))
      (List.getElem_mem _)
    dsimp only [kwPinSpecsArb, lkSfPinMatchesInfo] at hf hm
    cases got with
    | defnInfo gv => rw [hm.2.2] at hf; exact hf
    | _ => exact False.elim hm
  exact ⟨hU64, hBa, hWpCtor, hEv⟩

/-! ## 2. Arbitrary-Circuit `NativeBinWp` Uniqueness, Delta-Beta, & `bvSolve` Soundness -/

/-- **Arbitrary-Circuit Byte-Level `NativeBinWp` Uniqueness
(`nativeBinWp_bytes_unique_arb_of_wfStd3CastB`):**
for ANY `(progBytes fuelBytes : List UInt8)` and `pinWorkCap : Nat`, and ANY
`WFStd3CastB (fun k => k ≤ 8)` environment `env` with `VEnvHasNatRec1`, `VEnvHasByteArrayRec1`,
and `VEnvHasNativeBinWpRec0` pinned to `(encodeBytes progBytes, encodeBytes fuelBytes, pinWorkCap)`,
ANY closed `HasTypeCastB` proof of `NativeBinWp symArg (ByteArray.mk (encodeBytes b0))
(ByteArray.mk (encodeBytes b1)) workCap` unconditionally forces
**`b0 = ByteArray.mk progBytes.toArray ∧ b1 = ByteArray.mk fuelBytes.toArray ∧
workCap = pinWorkCap`**!
-/
theorem nativeBinWp_bytes_unique_arb_of_wfStd3CastB
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {progBytes fuelBytes : List UInt8} {pinWorkCap workCap : Nat}
    {symIdx symArg : VExpr} {b0 b1 : ByteArray} {h' : VExpr}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hNat : VEnvHasNatRec1 bud env)
    (hBa : VEnvHasByteArrayRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env symIdx
      (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap)
    (hSymClosed : symIdx.ClosedN 0)
    (hSymIdxTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] symIdx
      (.const vNameString []))
    (hSymArgTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] symArg
      (.const vNameString []))
    (hPrfTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] h'
      (VExpr.apps (.const vNameNativeBinWp [])
        [symArg, vBAExpr (encodeBytes b0.data.toList),
         vBAExpr (encodeBytes b1.data.toList), trNatLit workCap])) :
    b0 = ByteArray.mk progBytes.toArray ∧
    b1 = ByteArray.mk fuelBytes.toArray ∧
    workCap = pinWorkCap := by
  obtain ⟨hcl, huses, _, M, hM, _, _, hsemDF, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwf
  have hSIdx := hSymIdxTy.sound hcl huses hM hsemDF h1c (fun _ h => (List.not_mem_nil h).elim)
    Model.CtxRel.nil
  have hSArg := hSymArgTy.sound hcl huses hM hsemDF h1c (fun _ h => (List.not_mem_nil h).elim)
    Model.CtxRel.nil
  have hP := hPrfTy.sound hcl huses hM hsemDF h1c (fun _ h => (List.not_mem_nil h).elim)
    Model.CtxRel.nil
  have hSymM : boundedHierarchy8.mem (evalExpr boundedHierarchy8 M (fun _ => 0) [] symIdx)
      (boundedHierarchy8.car (M.val vNameString [])) := by
    simpa [evalExpr] using hSIdx.2.1.sEq_mem_left hSIdx.2.2.1
  have hArgM : boundedHierarchy8.mem (evalExpr boundedHierarchy8 M (fun _ => 0) [] symArg)
      (boundedHierarchy8.car (M.val vNameString [])) := by
    simpa [evalExpr] using hSArg.2.1.sEq_mem_left hSArg.2.2.1
  have hInh : ∃ prf, boundedHierarchy8.mem prf (boundedHierarchy8.car
      (boundedHierarchy8.rawApp (boundedHierarchy8.rawApp (boundedHierarchy8.rawApp
        (boundedHierarchy8.rawApp (M.val vNameNativeBinWp [])
          (evalExpr boundedHierarchy8 M (fun _ => 0) [] symArg))
        (boundedHierarchy8.rawApp (M.val vNameByteArrayMk [])
          (evalExpr boundedHierarchy8 M (fun _ => 0) []
            (trNatLit (encodeBytes b0.data.toList)))))
        (boundedHierarchy8.rawApp (M.val vNameByteArrayMk [])
          (evalExpr boundedHierarchy8 M (fun _ => 0) []
            (trNatLit (encodeBytes b1.data.toList)))))
        (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit workCap)))) := by
    refine ⟨evalExpr boundedHierarchy8 M (fun _ => 0) [] h', ?_⟩
    simpa [VExpr.apps, vBAExpr, evalExpr] using hP.2.1.sEq_mem_left hP.2.2.1
  obtain ⟨hE0, hE1, hW⟩ :=
    nativeBinWp_indices_unique_of_envModel hM hNat hBa hWp hSymClosed hSymM hArgM hInh
  have hb0 : b0 = ByteArray.mk progBytes.toArray := by
    have hd := congrArg decodeBytes hE0
    rw [decodeBytes_encodeBytes, decodeBytes_encodeBytes] at hd
    cases b0 with | mk arr =>
      congr 1; exact Array.ext' (by simpa using hd)
  have hb1 : b1 = ByteArray.mk fuelBytes.toArray := by
    have hd := congrArg decodeBytes hE1
    rw [decodeBytes_encodeBytes, decodeBytes_encodeBytes] at hd
    cases b1 with | mk arr =>
      congr 1; exact Array.ext' (by simpa using hd)
  exact ⟨hb0, hb1, hW⟩

/-- Arbitrary-circuit 5-arg `evalNativeBinRc` delta+beta `IsDefEqCastB` theorem under
`kwPinSpecsArb progNat fuelNat pinWorkCap stubRet`. -/
theorem v2Nb5_evalNativeBinRc_delta_beta_castB_arb
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {symIdx : VExpr} {b0Nat b1Nat workCap progNat fuelNat pinWorkCap stubRet U : Nat}
    {v : Nat → Nat} {Γ : List VExpr} {a0 a1 a2 a3 a4 : VExpr}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hNat : VEnvHasNatRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env symIdx b0Nat b1Nat workCap)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat pinWorkCap stubRet))
    (hOkDf : bud.okDefEq (vEvalBinDf stubRet) [])
    (ha0 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ a0 (.const vNameString []))
    (ha1 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ a1 (.const vNameByteArray []))
    (ha2 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ a2 (.const vNameByteArray []))
    (ha3 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ a3 (.const vNameUInt64W []))
    (ha4 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ a4
      (VExpr.apps (.const vNameNativeBinWp []) [a0, a1, a2, a3])) :
    IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (VExpr.apps (.const vNameEvalNativeBinRc []) [a0, a1, a2, a3, a4])
      (trNatLit stubRet) (.const vNameNat []) := by
  have hEvFind := (lkSfEnvPassesPins_kwPinSpecsArb_extract hPins).2.2.2
  have hEvDefn : lkenv.findDefn? (lkStrName1 "evalNativeBinRc") = some
      { toConstantVal :=
          { name := lkStrName1 "evalNativeBinRc", levelParams := [], type := kwPinEvalNbType }
      , value := kwPinEvalNbVal stubRet, hints := .regularHint 2#32
      , safety := .safeDef, all := [] } := by
    simp [LkEnv.findDefn?, hEvFind]
  obtain ⟨vc, hvcConst, _, hvcUv, htrTy⟩ := hTr.consts_tr _ _ hEvFind
  obtain ⟨vc2, val', hvc2, htrVal, hDefEq⟩ := hTr.defns_tr _ _ hEvDefn rfl
  rw [hvcConst] at hvc2; cases hvc2
  have hUv0 : vc.uvars = 0 := hvcUv
  have hTyEq : vc.type = vEvalBinTy := akp_trExprS_vEvalBinTy_inv htrTy
  have hValEq : val' = vEvalBinVal stubRet := akp_trExprS_vEvalBinVal_inv htrVal
  have hDfMem : env.defeqs (vEvalBinDf stubRet) := by
    have hEqDf : (⟨vc.uvars, .const (lkNameToVName (lkStrName1 "evalNativeBinRc"))
        (VLevel.params vc.uvars), val', vc.type⟩ : VDefEq) = vEvalBinDf stubRet := by
      cases vc; simp only at hUv0 hTyEq; subst hUv0 hTyEq hValEq; rfl
    exact hEqDf ▸ hDefEq
  have hStrT : ∀ Δ, HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ
      (.const vNameString []) (.sort (.succ .zero)) := fun Δ =>
    .constDF hWp.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWp.2.2.2.2.2.2.1
  have hBaT : ∀ Δ, HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ
      (.const vNameByteArray []) (.sort (.succ .zero)) := fun Δ =>
    .constDF hWp.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWp.2.2.2.2.2.2.2.1
  have hU64T : ∀ Δ, HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ
      (.const vNameUInt64W []) (.sort (.succ .zero)) := fun Δ =>
    .constDF hWp.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWp.2.2.2.2.2.2.2.2.1
  have hU64EqNat : ∀ Δ, IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Δ
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := fun Δ => by
    have hEx := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
      (oneCtor := oc) (U := U) (v := v) (Γ := Δ) (ls := []) hWp.2.2.2.1 rfl
      (fun _ h => nomatch h) (by simpa using hWp.2.2.2.2.2.2.2.2.2.1)
    simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using hEx
  have hWpHeadT : ∀ Δ, HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ
      (.const vNameNativeBinWp []) wpIndTyK := fun Δ =>
    .constDF hWp.2.2.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWp.2.2.2.2.2.2.2.2.2.2.1
  have hRetT : ∀ Δ, HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ
      (trNatLit stubRet) (.const vNameUInt64W []) := fun Δ =>
    .defeq (u := .succ .zero) (by simp [VLevel.eval]) (.symm (hU64EqNat Δ))
      (akp_hasTypeCastB_trNatLit hNat stubRet)
  have hWpAppT : ∀ Δ x0 x1 x2 x3,
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ x0 (.const vNameString []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ x1 (.const vNameByteArray []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ x2 (.const vNameByteArray []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ x3 (.const vNameUInt64W []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ
        (VExpr.apps (.const vNameNativeBinWp []) [x0, x1, x2, x3]) (.sort .zero) :=
    fun Δ x0 x1 x2 x3 hx0 hx1 hx2 hx3 =>
      .appDF (.appDF (.appDF (.appDF (hWpHeadT Δ) hx0) hx1) hx2) hx3
  have hBv : ∀ Δ i T, VLookup Δ i T →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ (.bvar i) T := fun _ _ _ hl => .bvar hl
  have hDelta : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (.const vNameEvalNativeBinRc []) (vEvalBinVal stubRet) vEvalBinTy := by
    have hEx := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
      (oneCtor := oc) (U := U) (v := v) (Γ := Γ) (ls := []) hDfMem rfl (fun _ h => nomatch h)
      (by simpa using hOkDf)
    have hL : (vEvalBinDf stubRet).lhs.instL [] = .const vNameEvalNativeBinRc [] := rfl
    have hR : (vEvalBinDf stubRet).rhs.instL [] = vEvalBinVal stubRet := by
      simp [vEvalBinDf, vEvalBinVal, VExpr.apps, VExpr.instL, akp_trNatLit_instL]
    have hT : (vEvalBinDf stubRet).type.instL [] = vEvalBinTy := by
      simp [vEvalBinDf, vEvalBinTy, VExpr.apps, VExpr.instL]
    rwa [hL, hR, hT] at hEx
  have hCl := hTr.wf_cast.closed
  have hCur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    akp_wfStd3CastB_curIdx_lt hTr.wf_cast
  have hWknN : ∀ {Δ pre : List VExpr} {e T : VExpr},
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ e T →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v (pre ++ Δ)
        (e.liftN pre.length 0) (T.liftN pre.length 0) := fun h =>
    IsDefEqCastB.liftN hCl hCur (CtxLift.zero rfl) h
  have hIn1 : (1 : Nat) ≤ 8 := by decide
  have hIn0 : (0 : Nat) ≤ 8 := by decide
  have hLam4 : ∀ Δ x0 x1 x2 x3,
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ x0 (.const vNameString []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ x1 (.const vNameByteArray []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ x2 (.const vNameByteArray []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ x3 (.const vNameUInt64W []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Δ
        (.lam (VExpr.apps (.const vNameNativeBinWp []) [x0, x1, x2, x3]) (trNatLit stubRet))
        (.forallE (VExpr.apps (.const vNameNativeBinWp []) [x0, x1, x2, x3])
          (.const vNameUInt64W [])) := fun Δ x0 x1 x2 x3 hx0 hx1 hx2 hx3 =>
    .lamDF (u := .zero) hIn0 (hWpAppT Δ x0 x1 x2 x3 hx0 hx1 hx2 hx3) (hRetT _)
  have hApp0 : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (.app (.const vNameEvalNativeBinRc []) a0)
      (.app (vEvalBinVal stubRet) a0)
      ((VExpr.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp [])
              [.bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W []))))).inst a0 0) :=
    .appDF hDelta ha0
  have hLam1_0 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v (.const vNameString [] :: Γ)
      (.lam (.const vNameByteArray [])
        (.lam (.const vNameByteArray [])
          (.lam (.const vNameUInt64W [])
            (.lam (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (trNatLit stubRet)))))
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp [])
              [.bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W []))))) :=
    .lamDF (u := .succ .zero) hIn1 (hBaT _)
      (.lamDF (u := .succ .zero) hIn1 (hBaT _)
        (.lamDF (u := .succ .zero) hIn1 (hU64T _)
          (hLam4 _ (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
            (hBv _ 3 _ (.succ (.succ (.succ .zero))))
            (hBv _ 2 _ (.succ (.succ .zero)))
            (hBv _ 1 _ (.succ .zero))
            (hBv _ 0 _ .zero))))
  have hB0 : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (.app (.const vNameEvalNativeBinRc []) a0)
      (.lam (.const vNameByteArray [])
        (.lam (.const vNameByteArray [])
          (.lam (.const vNameUInt64W [])
            (.lam (VExpr.apps (.const vNameNativeBinWp [])
              [a0.liftN 3 0, .bvar 2, .bvar 1, .bvar 0]) (trNatLit stubRet)))))
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp [])
              [a0.liftN 3 0, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W []))))) := by
    have hb := IsDefEqCastB.beta (u := .succ .zero) hIn1 (hStrT Γ) hLam1_0 ha0
    have hTr0 := IsDefEqCastB.trans hApp0 hb
    simpa [vEvalBinVal, VExpr.apps, VExpr.inst, akp_trNatLit_inst, VExpr.liftN] using hTr0
  have hLam2_1 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v (.const vNameByteArray [] :: Γ)
      (.lam (.const vNameByteArray [])
        (.lam (.const vNameUInt64W [])
          (.lam (VExpr.apps (.const vNameNativeBinWp [])
            [a0.liftN 3 0, .bvar 2, .bvar 1, .bvar 0]) (trNatLit stubRet))))
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp [])
            [a0.liftN 3 0, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W [])))) :=
    .lamDF (u := .succ .zero) hIn1 (hBaT _)
      (.lamDF (u := .succ .zero) hIn1 (hU64T _)
        (hLam4 _ (a0.liftN 3 0) (.bvar 2) (.bvar 1) (.bvar 0)
          (hWknN (pre := [.const vNameUInt64W [], .const vNameByteArray [],
            .const vNameByteArray []]) ha0)
          (hBv _ 2 _ (.succ (.succ .zero)))
          (hBv _ 1 _ (.succ .zero))
          (hBv _ 0 _ .zero)))
  have hB1 : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (.app (.app (.const vNameEvalNativeBinRc []) a0) a1)
      (.lam (.const vNameByteArray [])
        (.lam (.const vNameUInt64W [])
          (.lam (VExpr.apps (.const vNameNativeBinWp [])
            [a0.liftN 2 0, a1.liftN 2 0, .bvar 1, .bvar 0]) (trNatLit stubRet))))
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp [])
            [a0.liftN 2 0, a1.liftN 2 0, .bvar 1, .bvar 0]) (.const vNameUInt64W [])))) := by
    have hApp1 := IsDefEqCastB.appDF hB0 ha1
    have hb := IsDefEqCastB.beta (u := .succ .zero) hIn1 (hBaT Γ) hLam2_1 ha1
    have hTr1 := IsDefEqCastB.trans hApp1 hb
    simpa [VExpr.apps, VExpr.inst, akp_trNatLit_inst, akp_vExpr_inst_liftN_hi a0 a1 2] using hTr1
  have hLam3_2 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v (.const vNameByteArray [] :: Γ)
      (.lam (.const vNameUInt64W [])
        (.lam (VExpr.apps (.const vNameNativeBinWp [])
          [a0.liftN 2 0, a1.liftN 2 0, .bvar 1, .bvar 0]) (trNatLit stubRet)))
      (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp [])
          [a0.liftN 2 0, a1.liftN 2 0, .bvar 1, .bvar 0]) (.const vNameUInt64W []))) :=
    .lamDF (u := .succ .zero) hIn1 (hU64T _)
      (hLam4 _ (a0.liftN 2 0) (a1.liftN 2 0) (.bvar 1) (.bvar 0)
        (hWknN (pre := [.const vNameUInt64W [], .const vNameByteArray []]) ha0)
        (hWknN (pre := [.const vNameUInt64W [], .const vNameByteArray []]) ha1)
        (hBv _ 1 _ (.succ .zero))
        (hBv _ 0 _ .zero))
  have hB2 : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (.app (.app (.app (.const vNameEvalNativeBinRc []) a0) a1) a2)
      (.lam (.const vNameUInt64W [])
        (.lam (VExpr.apps (.const vNameNativeBinWp [])
          [a0.liftN 1 0, a1.liftN 1 0, a2.liftN 1 0, .bvar 0]) (trNatLit stubRet)))
      (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp [])
          [a0.liftN 1 0, a1.liftN 1 0, a2.liftN 1 0, .bvar 0]) (.const vNameUInt64W []))) := by
    have hApp2 := IsDefEqCastB.appDF hB1 ha2
    have hb := IsDefEqCastB.beta (u := .succ .zero) hIn1 (hBaT Γ) hLam3_2 ha2
    have hTr2 := IsDefEqCastB.trans hApp2 hb
    simpa [VExpr.apps, VExpr.inst, akp_trNatLit_inst, akp_vExpr_inst_liftN_hi a0 a2 1,
      akp_vExpr_inst_liftN_hi a1 a2 1] using hTr2
  have hB3 : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (.app (.app (.app (.app (.const vNameEvalNativeBinRc []) a0) a1) a2) a3)
      (.lam (VExpr.apps (.const vNameNativeBinWp []) [a0, a1, a2, a3]) (trNatLit stubRet))
      (.forallE (VExpr.apps (.const vNameNativeBinWp []) [a0, a1, a2, a3])
        (.const vNameUInt64W [])) := by
    have hApp3 := IsDefEqCastB.appDF hB2 ha3
    have hb := IsDefEqCastB.beta (u := .succ .zero) hIn1 (hU64T Γ)
      (hLam4 _ (a0.liftN 1 0) (a1.liftN 1 0) (a2.liftN 1 0) (.bvar 0)
        (hWknN (pre := [.const vNameUInt64W []]) ha0)
        (hWknN (pre := [.const vNameUInt64W []]) ha1)
        (hWknN (pre := [.const vNameUInt64W []]) ha2)
        (hBv _ 0 _ .zero)) ha3
    have hTr3 := IsDefEqCastB.trans hApp3 hb
    simpa [VExpr.apps, VExpr.inst, akp_trNatLit_inst, akp_vExpr_inst_liftN_hi a0 a3 0,
      akp_vExpr_inst_liftN_hi a1 a3 0, akp_vExpr_inst_liftN_hi a2 a3 0, VExpr.liftN_zero] using hTr3
  have hB4 : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (VExpr.apps (.const vNameEvalNativeBinRc []) [a0, a1, a2, a3, a4])
      (trNatLit stubRet) (.const vNameUInt64W []) := by
    have hApp4 := IsDefEqCastB.appDF hB3 ha4
    have hb := IsDefEqCastB.beta (u := .zero) hIn0 (hWpAppT Γ a0 a1 a2 a3 ha0 ha1 ha2 ha3)
      (hRetT _) ha4
    have hTr4 := IsDefEqCastB.trans hApp4 hb
    simpa [VExpr.apps, VExpr.inst, akp_trNatLit_inst] using hTr4
  exact .defeq (u := .succ .zero) hIn1 (hU64EqNat Γ) hB4

/-- Arbitrary-circuit 5-arg `evalNativeBinRc` `LkDefEqRel` theorem under
`kwPinSpecsArb progNat fuelNat workCap stubRet`. -/
theorem v2Nb5_evalNativeBinRc_lkDefEqRel_arb {lkenv : LkEnv}
    {progNat fuelNat workCap stubRet : Nat}
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (e0 e1 e2 e3 e4 : LkExpr) :
    LkDefEqRel lkenv
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") []) [e0, e1, e2, e3, e4])
      (.lit (.natVal stubRet)) := by
  have hEvFind := (lkSfEnvPassesPins_kwPinSpecsArb_extract hPins).2.2.2
  have hUnf : lkUnfoldDefnPure lkenv
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") []) [e0, e1, e2, e3, e4]) =
      some (lkMkAppSpine (kwPinEvalNbVal stubRet) [e0, e1, e2, e3, e4]) := by
    have hSp : lkAppSpine (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
        [e0, e1, e2, e3, e4]) =
        (.const (lkStrName1 "evalNativeBinRc") [], [e0, e1, e2, e3, e4]) := by
      simp [lkMkAppSpine, lkAppSpine, lkAppSpineAcc]
    simp only [lkUnfoldDefnPure, hSp, LkEnv.findDefn?, hEvFind, List.length_nil, beq_self_eq_true,
      ↓reduceIte]
    have hInst : (kwPinEvalNbVal stubRet).instantiateLParamsPure [] [] = kwPinEvalNbVal stubRet :=
      rfl
    rw [hInst]
  have hStep0 : LkWhnfRel lkenv
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") []) [e0, e1, e2, e3, e4])
      (lkMkAppSpine (kwPinEvalNbVal stubRet) [e0, e1, e2, e3, e4]) :=
    .step (.delta _ _ hUnf) (.refl _)
  have hStep1 : LkWhnfRel lkenv
      (lkMkAppSpine (kwPinEvalNbVal stubRet) [e0, e1, e2, e3, e4])
      (.lit (.natVal stubRet)) := by
    have hPeel : lkPeelLams ([e0, e1, e2, e3, e4] : List LkExpr).length (kwPinEvalNbVal stubRet) =
        (5, .lit (.natVal stubRet)) := rfl
    have hBm := LkWhnfStep.betaMany (env := lkenv) (kwPinEvalNbVal stubRet)
      (.lit (.natVal stubRet)) [e0, e1, e2, e3, e4] 5 (by decide) (by simp) hPeel
    have hEqR : lkMkAppSpine
        ((LkExpr.lit (.natVal stubRet)).instantiatePure 0 ([e0, e1, e2, e3, e4].take 5) true)
        ([e0, e1, e2, e3, e4].drop 5) = .lit (.natVal stubRet) := rfl
    rw [hEqR] at hBm
    exact .step hBm (.refl _)
  exact lkDefEqRel_of_whnf (lkWhnfRel_trans hStep0 hStep1)

/-- **Universal Arbitrary-Circuit `bv_solve_bytes_buf` Slab-Independence & UNSAT/SAT Soundness
(`bvSolve_arbCircuit_slabIndep_sound`):**
for ANY `(progBytes fuelBytes : List UInt8) (workCap : Nat)` with
`progBytes.length + fuelBytes.length + workCap ≤ qbe3MaxBytes`, discharges `Qbe3WpSingleton`,
delivers the unique `rc : UInt64` satisfying `NativeBinAlignedSlabIndep bvSolveVerifiedBin`,
proves **UNSAT soundness (`rc = 20#64 → ∀ e, BVProg.parse progBytes = some e → e.Unsat`)**, and
proves **SAT non-forgeability (`(∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → rc ≠ 20#64`)**!
-/
theorem bvSolve_arbCircuit_slabIndep_sound
    (progBytes fuelBytes : List UInt8) (workCap : Nat)
    (hFit : progBytes.length + fuelBytes.length + workCap ≤ qbe3MaxBytes) :
    let b0 := ByteArray.mk progBytes.toArray
    let b1 := ByteArray.mk fuelBytes.toArray
    ∃ (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 (zeroByteArray workCap))
      (rc : UInt64),
      rc = evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
      (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc' = rc) ∧
      (rc = (20 : UInt64) → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
      ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → rc ≠ (20 : UInt64)) := by
  dsimp only
  let b0 := ByteArray.mk progBytes.toArray
  let b1 := ByteArray.mk fuelBytes.toArray
  have hFitBA : b0.size + b1.size + workCap ≤ qbe3MaxBytes := by
    have hs0 : b0.size = progBytes.length := by simp [b0, ByteArray.size]
    have hs1 : b1.size = fuelBytes.length := by simp [b1, ByteArray.size]
    rw [hs0, hs1]; exact hFit
  have hwp := bvSolve_universal_qbe3WpSingleton b0 b1 workCap hFitBA
  obtain ⟨rc, hsi⟩ := bvSolve_universal_alignedSlabIndep b0 b1 workCap hwp
  have hrcEq : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = rc :=
    evalNativeBinRc_eq_of_alignedSlabIndep hsi hwp
  have hUniq : ∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc' = rc :=
    fun rc' hsi' => (evalNativeBinRc_eq_of_alignedSlabIndep hsi' hwp).symm.trans hrcEq
  have hUnsat : rc = (20 : UInt64) → ∀ e, BVProg.parse progBytes = some e → e.Unsat := by
    intro h20 e hp
    exact unsat_of_evalNativeBinRc_eq_20_parse b0 b1 workCap e hwp (hrcEq.trans h20)
      (by simpa [b0] using hp)
  have hSat : (∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → rc ≠ (20 : UInt64) := by
    rintro ⟨e, hp, hnu⟩ h20
    exact hnu (hUnsat h20 e hp)
  exact ⟨hwp, rc, hrcEq.symm, hsi, hUniq, hUnsat, hSat⟩

/-! ## 3. Parameterized Dynamic 5-Arg Hit Witness & Soundness Bridge -/

/-- **Arbitrary-Circuit Dynamic 5-Arg Hit Witness (`V2ArbKissatCicHitB8`, pure `def`, `0` new
structures!):**
generalizes `V2MvKissatCicHitB8` to ANY `(progBytes fuelBytes : List UInt8) (workCap stubRet : Nat)`
pinned via `kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) workCap stubRet`. -/
@[expose] def V2ArbKissatCicHitB8 (C : NativeBinSyntaxCodec)
    (progBytes fuelBytes : List UInt8) (pinWorkCap stubRet : Nat)
    (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (lps : List LkName) (Δ : VLCtx)
    (symIdx : VExpr) (H' : LkHeapMap) (eE : LkExpr) (r : BitVec 64) : Prop :=
  lkSfEnvPassesPins lkenv
    (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) ∧
  VEnvHasNatRec1 bud env ∧
  VEnvHasByteArrayRec1 bud env ∧
  VEnvHasNativeBinWpRec0 bud env symIdx
    (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap ∧
  symIdx.ClosedN 0 ∧
  HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] symIdx (.const vNameString []) ∧
  bud.okDefEq (vEvalBinDf stubRet) [] ∧
  ∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
    V2SymMatchesBin symBs bvSolveVerifiedBin ∧
    eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") C symBs b0 b1 workCap h ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (trStrLit symBs)
      (.const vNameString []) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx (trStrLit symBs)
      (.const vNameString []) ∧
    (∃ h', TrExprS env lkenv [] .empty h h' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] h'
        (VExpr.apps (.const vNameNativeBinWp [])
          [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
           vBAExpr (encodeBytes b1.data.toList), trNatLit workCap]) ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx h'
        (VExpr.apps (.const vNameNativeBinWp [])
          [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
           vBAExpr (encodeBytes b1.data.toList), trNatLit workCap])) ∧
    (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
    LiveExprIn H' r (lkV2Nb5OutExpr rc) ∧ lkExprLC (lkV2Nb5OutExpr rc) ∧
    TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkV2Nb5OutExpr rc) ∧
    TrExprS env lkenv lps Δ (lkV2Nb5OutExpr rc) (vV2Nb5OutExpr rc) ∧
    (∀ h', TrExprS env lkenv [] .empty h h' →
      TrExprS env lkenv lps Δ
        (lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") C symBs b0 b1 workCap h)
        (VExpr.apps (.const vNameEvalNativeBinRc [])
          [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
           vBAExpr (encodeBytes b1.data.toList), trNatLit workCap, h']))

/-- **Arbitrary-Circuit Dynamic 12-Pin Hit → `V2DynHitSoundB8` + `LkDefEqRel` + UNSAT/SAT Bridge
(`v2ArbKissatHitB8_to_dynHitSound`):**
for ANY `(progBytes fuelBytes : List UInt8) (workCap stubRet : Nat)` with
`hFit : progBytes.length + fuelBytes.length + workCap ≤ qbe3MaxBytes` and faithful `stubRet`
matching the unique return code `rc` of `bvSolve_universal_alignedSlabIndep`, and ANY
`WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB` environment `(env, lkenv)` passing the 12
`kwPinSpecsArb` pins, EVERY `V2ArbKissatCicHitB8` live 5-arg hit forces:
1. `b0 = ByteArray.mk progBytes.toArray ∧ b1 = ByteArray.mk fuelBytes.toArray ∧ workCap' = workCap`,
2. Exact return code `rc : UInt64` with `rc.toNat = stubRet` and `NativeBinAlignedSlabIndep`,
3. **UNSAT soundness:** `rc = 20#64 → ∀ e, BVProg.parse progBytes = some e → e.Unsat`,
4. **SAT non-forgeability:** `(∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → rc ≠ 20#64`,
5. **`V2DynHitSoundB8`** (`IsDefEqCastB` against `trNatLit rc.toNat`) AND
   **`LkDefEqRel lkenv eE (.lit (.natVal rc.toNat))`**! -/
theorem v2ArbKissatHitB8_to_dynHitSound
    {C : NativeBinSyntaxCodec} {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx} {symIdx : VExpr}
    {H' : LkHeapMap} {eE : LkExpr} {r : BitVec 64}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hHit : V2ArbKissatCicHitB8 C progBytes fuelBytes pinWorkCap stubRet
      bud env oc lkenv v lps Δ symIdx H' eE r) :
    ∃ (symBs : List UInt8) (h : LkExpr) (rc : UInt64),
      eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") C symBs
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap h ∧
      rc.toNat = stubRet ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc ∧
      (rc = (20 : UInt64) → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
      ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → rc ≠ (20 : UInt64)) ∧
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ)
        (lkSfEnvPassesPins lkenv
          (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet))
        H' eE r ∧
      LkDefEqRel lkenv eE (.lit (.natVal rc.toNat)) := by
  obtain ⟨hPins, hNat, hBa, hWp, hSymCl, hSymIdxTy, hOkDf,
    symBs, b0, b1, workCap, h, rc, _, heEq, hSymArg0, hSymArgΔ, ⟨h', htrH, hPrf0, hPrfΔ⟩,
    hrcMatch, hrLive, hlcR, hcohR, htrR, htrApp⟩ := hHit
  obtain ⟨hb0, hb1, hw⟩ := nativeBinWp_bytes_unique_arb_of_wfStd3CastB hTr.wf_cast hNat hBa hWp
    hSymCl hSymIdxTy hSymArg0 hPrf0
  subst hb0; subst hb1; subst hw
  obtain ⟨_, rcU, _, hSiU, _, hUnsat, hSat⟩ :=
    bvSolve_arbCircuit_slabIndep_sound progBytes fuelBytes workCap hFit
  have hrcEq : rc = rcU := hrcMatch rcU hSiU
  subst hrcEq
  have hStubEq : rc.toNat = stubRet := hStub rc hSiU
  have hDefCast : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit symBs, vBAExpr (encodeBytes (ByteArray.mk progBytes.toArray).data.toList),
         vBAExpr (encodeBytes (ByteArray.mk fuelBytes.toArray).data.toList),
         trNatLit workCap, h'])
      (trNatLit rc.toNat) (.const vNameNat []) := by
    rw [hStubEq]
    exact v2Nb5_evalNativeBinRc_delta_beta_castB_arb hTr hNat hWp hPins hOkDf hSymArgΔ
      (akp_hasTypeCastB_vBAExpr hNat hBa _) (akp_hasTypeCastB_vBAExpr hNat hBa _)
      (akp_hasTypeCastB_trNatLit_u64 hNat hWp _) hPrfΔ
  have hLkDef : LkDefEqRel lkenv eE (.lit (.natVal rc.toNat)) := by
    rw [heEq, hStubEq]
    exact v2Nb5_evalNativeBinRc_lkDefEqRel_arb hPins _ _ _ _ _
  refine ⟨symBs, h, rc, heEq, hStubEq, hSiU, hUnsat, hSat,
    ⟨hPins, lkV2Nb5OutExpr rc, _, vV2Nb5OutExpr rc, .const vNameNat [], ?_,
      hrLive, hlcR, hcohR, htrR, heEq ▸ htrApp h' htrH⟩, hLkDef⟩
  simpa [vV2Nb5OutExpr] using hDefCast

/-- **SAT Non-Forgeability & Obstruction Theorem (`obstruct_arbCircuit_sat_claim20_impossible`):**
for ANY satisfiable `BVP1` circuit (`∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat`) fitting
within `qbe3MaxBytes`:
1. No faithful `stubRet` matching `bvSolve_universal_alignedSlabIndep` can equal `20`,
2. In ANY `WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB` environment passing `kwPinSpecsArb` with
   faithful `stubRet`, `IsDefEqCastB ... (evalNativeBinRc a0 a1 a2 a3 a4) (trNatLit 20) Nat` is
   **provably `False`**! -/
theorem obstruct_arbCircuit_sat_claim20_impossible
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hSat : ∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet) :
    stubRet ≠ 20 ∧
    ∀ {budSub bud : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
      {symIdx a0 a1 a2 a3 a4 : VExpr} {b0Nat b1Nat workCap : Nat},
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
      VEnvHasNatRec1 bud env →
      VEnvHasNativeBinWpRec0 bud env symIdx b0Nat b1Nat workCap →
      lkSfEnvPassesPins lkenv
        (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) →
      bud.okDefEq (vEvalBinDf stubRet) [] →
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a0 (.const vNameString []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a1 (.const vNameByteArray []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a2 (.const vNameByteArray []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a3 (.const vNameUInt64W []) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a4
        (VExpr.apps (.const vNameNativeBinWp []) [a0, a1, a2, a3]) →
      ¬ IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (VExpr.apps (.const vNameEvalNativeBinRc []) [a0, a1, a2, a3, a4])
        (trNatLit 20) (.const vNameNat []) := by
  obtain ⟨_, rcU, _, hSiU, _, _, hSatNe⟩ :=
    bvSolve_arbCircuit_slabIndep_sound progBytes fuelBytes pinWorkCap hFit
  have hStubNe : stubRet ≠ 20 := by
    intro h20
    have hrcNat : rcU.toNat = 20 := (hStub rcU hSiU).trans h20
    exact hSatNe hSat (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hrcNat))
  refine ⟨hStubNe, fun hTr hNat hWp hPins hOkDf ha0 ha1 ha2 ha3 ha4 hEq20 => ?_⟩
  have hEqS := v2Nb5_evalNativeBinRc_delta_beta_castB_arb hTr hNat hWp hPins hOkDf
    ha0 ha1 ha2 ha3 ha4
  have hSEq20 : IsDefEqCastB (fun k => k ≤ 8) _ _ _ 0 (fun _ => 0) []
      (trNatLit stubRet) (trNatLit 20) (.const vNameNat []) := .trans (.symm hEqS) hEq20
  obtain ⟨hcl, huses, _, M, hM, _, _, hsemDF, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hTr.wf_cast
  have hS := hSEq20.sound hcl huses hM hsemDF h1c (fun _ h => (List.not_mem_nil h).elim)
    Model.CtxRel.nil
  exact hStubNe (trNatLit_inj_of_envModel hM hNat (by simpa [evalExpr] using hS.2.2.1))

end

#assert_std3 mvKissatCicArb
#assert_std3 kwPinWpCtorTypeArb
#assert_std3 kwPinSpecsArb
#assert_std3 kwPinBlobArb
#assert_std3 mvKissatCicArb_unsat_eq
#assert_std3 kwPinWpCtorTypeArb_unsat_eq
#assert_std3 kwPinSpecsArb_unsat_eq
#assert_std3 kwPinBlobArb_unsat_eq
#assert_std3 mvKissatCicArb_decode_exact
#assert_std3 kwPinSpecsArb_noMData_and_not_refl
#assert_std3 lkSfEnvPassesPins_kwPinSpecsArb_extract
#assert_std3 nativeBinWp_bytes_unique_arb_of_wfStd3CastB
#assert_std3 v2Nb5_evalNativeBinRc_delta_beta_castB_arb
#assert_std3 v2Nb5_evalNativeBinRc_lkDefEqRel_arb
#assert_std3 bvSolve_arbCircuit_slabIndep_sound
#assert_std3 V2ArbKissatCicHitB8
#assert_std3 v2ArbKissatHitB8_to_dynHitSound
#assert_std3 obstruct_arbCircuit_sat_claim20_impossible

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatPin

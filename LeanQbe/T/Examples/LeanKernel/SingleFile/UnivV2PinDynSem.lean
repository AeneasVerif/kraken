/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitBase
public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Phase-4 Dynamic Pin-Gate Semantics & `mv_kissat` Obstruction
(`SingleFile/UnivV2PinDynSem`)

Architecture-free (`0` ISA imports `#eval` guard, `0` FFI hooks, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) universal Layer-1A / `WFStd3CastB` dynamic
12-pin soundness & obstruction layer:

1. **CIC-Faithful `mv_kissat_cic` (`stubRet = 20`, `2,018` B) & Exact Pin Decoding:**
   - Defines `mv_kissat_cic` matching `bs_kissat_cic` (`stubRet = 20`, exact same `12` pins
     `mvKissatPins` as `mv_kissat`, `resOkHead = prodMkHead = csWithinHead = none`), proves
     exact byte length `2018`, exact `decodeLkmvBlob` for BOTH `mv_kissat` (`stubRet = 0`) and
     `mv_kissat_cic` (`stubRet = 20`), and defines `lkSfPinMatchesInfo` / `lkSfEnvPassesPins`.
2. **Universal `EnvModel` Injectivity (`Nat`, `ByteArray`, `NativeBinWp`):**
   - Proves `trNatLit_inj_of_envModel`, `baMk_inj_of_envModel`, and
     `nativeBinWp_indices_unique_of_envModel` / `nativeBinWp_bytes_unique_of_wfStd3CastB` for
     **ANY** `EnvModel H bud env M` (works for any `WFStd3CastB (fun k => k ≤ 8)` env built from
     empty `env`, ZERO `GEnvModel` needed!).
3. **Honest Obstruction (`obstruct_mv_kissat_stubRet0_unsound`):**
   - Proves that baked-in `mv_kissat` (`stubRet = 0`, pinning `evalNativeBinRc := 0`) refutes
     `IsDefEqCastB ... (evalNativeBinRc ...) (trNatLit 20) Nat` on ANY `WFStd3CastB` +
     `TrEnvCastB` env with `VEnvHasNatRec1` passing `mv_kissat`'s 12 pins!
4. **Universal Dynamic 12-Pin Delta-Beta Hit Soundness (`mv_kissat_cic`, `stubRet = 20`):**
   - Proves `v2Nb5_evalNativeBinRc_delta_beta_castB` and `v2Nb5_evalNativeBinRc_lkDefEqRel`
     for ANY `WFStd3CastB` + `TrEnvCastB` env passing `mv_kissat_cic`'s 12 pins!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynSem

open LeanQbe.T hiding VEnv
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PinDynSem leaked arch imports: {arch.toList}"

private theorem kw_bind_some_pd {α β : Type _} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem encodeBytes_lt_pow64_64_pd {bs : List UInt8} (hle : bs.length ≤ 510) :
    encodeBytes bs < (2 ^ 64) ^ 64 := by
  have hb := encodeBytes_bounds bs
  calc encodeBytes bs
      < 2 ^ (8 * bs.length + 1) := hb.2
    _ ≤ 2 ^ (64 * 64) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (2 ^ 64) ^ 64 := Nat.pow_mul 2 64 64

private theorem kwExprEnc_len_wc_stub_eq (sym : String) (pN fN w1 w2 s1 s2 c : Nat) :
    ((kwBaseExprs sym pN fN w1 s1 c).flatMap kwEncExpr).length =
      ((kwBaseExprs sym pN fN w2 s2 c).flatMap kwEncExpr).length := by
  have hL : ∀ s : Nat, (kwEncExpr (.base (.litNat s))).length = 9 := fun _ => rfl
  simp only [kwBaseExprs, List.flatMap_cons, List.flatMap_nil, List.length_append, hL]

private theorem trNatLit_inst_pd (n : Nat) (a : VExpr) (k : Nat) :
    (trNatLit n).inst a k = trNatLit n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [trNatLit, vNatSucc, VExpr.inst, ih]

private theorem trNatLit_instL_pd (n : Nat) (ls : List VLevel) :
    (trNatLit n).instL ls = trNatLit n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [trNatLit, vNatSucc, VExpr.instL, ih]

private theorem trNatLit_liftN_pd (n m c : Nat) : (trNatLit n).liftN m c = trNatLit n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [trNatLit, vNatSucc, VExpr.liftN, ih]

private theorem trNatLit_eval_indep_pd {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} (v1 v2 : Nat → Nat) (ρ1 ρ2 : List H.Val) (n : Nat) :
    evalExpr H M v1 ρ1 (trNatLit n) = evalExpr H M v2 ρ2 (trNatLit n) := by
  induction n with
  | zero => rfl
  | succ m ih => simp [trNatLit, vNatSucc, evalExpr, ih]

private theorem vExpr_liftN_succ_pd (e : VExpr) (k : Nat) :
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

private theorem vExpr_inst_liftN_hi_pd (e a : VExpr) (k : Nat) :
    (e.liftN (k + 1) 0).inst a k = e.liftN k 0 := by
  rw [← vExpr_liftN_succ_pd e k]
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

private theorem opt_bind_eq_pd {α β : Type _} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem sfEvalExprsRev_one_len_pd (ns : List LkName) (ls : List LkLevel)
    (e : SfExprEnc) (len : Nat) (acc r : List LkExpr)
    (h : sfEvalExprsRev ns ls [e] len acc = some r) : r.length = acc.length + 1 := by
  cases e with
  | bvar _ => simp [sfEvalExprsRev] at h; subst h; rfl
  | sort li =>
    simp only [sfEvalExprsRev] at h
    rcases opt_bind_eq_pd h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | const ni lvs =>
    simp only [sfEvalExprsRev] at h
    rcases opt_bind_eq_pd h with ⟨_, _, h⟩
    by_cases hgt : lvs.length > 256
    · simp only [hgt, ↓reduceIte] at h; cases h
    · simp only [hgt, ↓reduceIte] at h
      rcases opt_bind_eq_pd h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | app fi ai =>
    simp only [sfEvalExprsRev] at h
    rcases opt_bind_eq_pd h with ⟨_, _, h⟩; rcases opt_bind_eq_pd h with ⟨_, _, h⟩
    injection h with h; subst h; rfl
  | lam ni ti bi _ | forallE ni ti bi _ =>
    simp only [sfEvalExprsRev] at h
    rcases opt_bind_eq_pd h with ⟨_, _, h⟩; rcases opt_bind_eq_pd h with ⟨_, _, h⟩
    rcases opt_bind_eq_pd h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | litNat _ | litNatBig _ => simp [sfEvalExprsRev] at h; subst h; rfl

private theorem kwEvalExprsAux_eq_rev_pd (ns : List LkName) (ls : List LkLevel)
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
          rw [List.length_reverse, sfEvalExprsRev_one_len_pd ns ls e acc.length acc.reverse r1 h1,
            List.length_reverse]
        change kwEvalExprsAux _ _ _ _ = _
        rw [ih r1.reverse, hlen, List.reverse_reverse]
        rfl
    | litStr s =>
      simp only [kwEvalExprsAux, kwEvalExprsRev, sf_arr_push_mk]
      have h := ih (acc ++ [.lit (.strVal s.toUTF8.data.toList)])
      simpa [List.reverse_append] using h

private theorem evalExpr_closedN_pd {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {e : VExpr} {k : Nat}, e.ClosedN k → ∀ {ρ1 ρ2 : List H.Val},
      (∀ i < k, ρ1.getD i H.empty = ρ2.getD i H.empty) →
      evalExpr H M v ρ1 e = evalExpr H M v ρ2 e
  | .bvar i, _, hc, _, _, hρ => hρ i hc
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, k, ⟨hf, ha⟩, ρ1, ρ2, hρ => by
    simp only [evalExpr, evalExpr_closedN_pd hf hρ, evalExpr_closedN_pd ha hρ]
  | .lam ty b, k, ⟨ht, hb⟩, ρ1, ρ2, hρ => by
    simp only [evalExpr, evalExpr_closedN_pd ht hρ]
    congr 1; funext x
    refine evalExpr_closedN_pd hb fun i hi => ?_
    cases i with
    | zero => rfl
    | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi)
  | .forallE ty b, k, ⟨ht, hb⟩, ρ1, ρ2, hρ => by
    simp only [evalExpr, evalExpr_closedN_pd ht hρ]
    congr 1; funext x
    refine evalExpr_closedN_pd hb fun i hi => ?_
    cases i with
    | zero => rfl
    | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi)

private theorem wfStd3CastB_curIdx_lt_pd {InBound : Nat → Prop} {budSub bud : VBudget}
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
        rcases h2 with ⟨it, c, _, _, _, _, _, rfl, _, hlt, _, _⟩
        exact hlt
      | _ => exact False.elim h2

public section

/-! ## 1. CIC-Faithful `mv_kissat_cic` (`stubRet = 20`, `2,018` B) & Exact Pin Specs -/

/-- Canonical kernel-verified 8 KiB workspace cap (`8192` B) matching `MR 105`
`bvSolve_kissatUnsat_alignedSlabIndep_20` and `MR 147` `envV2Nb5Kissat`. -/
@[expose] def kissatWorkCap8K : Nat := 8192

/-- Companion CIC-faithful `LKMV` pin blob (`mv_kissat_cic`, `2,018` B, `workCap = 8192`,
`stubRet = 20`) matching `MR 105` `bvSolve_kissatUnsat_alignedSlabIndep_20` (exact same `12` pins
`mvKissatPins` and `evalWpName`/`csHead` layout as `mv_kissat`, with
`resOkHead = prodMkHead = csWithinHead = none`). -/
@[expose] def mv_kissat_cic : List UInt8 :=
  kwEncLkmvBlob (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
    (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20 20)
    { evalWpName := 14, csHead := 28, pins := mvKissatPins }

/-- Companion 64 KiB CIC-faithful `LKMV` pin blob (`mv_kissat_cic_64k`, `2,018` B,
`workCap = kissatWorkCap = 65536`, `stubRet = 20`) matching `bs_kissat_cic`. -/
@[expose] def mv_kissat_cic_64k : List UInt8 :=
  kwEncLkmvBlob (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
    (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20)
    { evalWpName := 14, csHead := 28, pins := mvKissatPins }

/-- Exact byte length of `mv_kissat_cic` (`2,018` B, matching `mv_kissat_length_2018`). -/
theorem mv_kissat_cic_length_2018 : mv_kissat_cic.length = 2018 := by
  rw [← mv_kissat_length_2018]
  unfold mv_kissat_cic mv_kissat kwEncLkmvBlob
  have h8 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hEl : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
      20 20).length = (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 20).length := by simp [kwBaseExprs]
  simp only [List.length_append, h8, hEl]
  rw [kwExprEnc_len_wc_stub_eq "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
    kissatWorkCap8K kissatWorkCap 20 20 20]

/-- Expected `LkExpr` type of `NativeBinWp.mk_bv_unsat` pinned at `workCap`. -/
@[expose] def kwPinWpCtorType (workCap : Nat) : LkExpr :=
  .app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") [])
    (.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)))
    (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatUnsatProgNat))))
    (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatFuelNat))))
    (.lit (.natVal workCap))

/-- Expected `LkExpr` type of `evalNativeBinRc` pinned in `mv_kissat` / `mv_kissat_cic`. -/
@[expose] def kwPinEvalNbType : LkExpr :=
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eWp4 := LkExpr.app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") [])
    (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  .forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
    (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64
      (.forallE (lkStrName1 "h") eWp4 eU64 .default) .default) .default) .default) .default

/-- Expected `LkExpr` body of `evalNativeBinRc` pinned with literal `stubRet`. -/
@[expose] def kwPinEvalNbVal (stubRet : Nat) : LkExpr :=
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eWp4 := LkExpr.app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") [])
    (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  .lam (lkStrName1 "sym") eStr (.lam (lkStrName1 "b0") eBA
    (.lam (lkStrName1 "b1") eBA (.lam (lkStrName1 "w") eU64
      (.lam (lkStrName1 "h") eWp4 (.lit (.natVal stubRet)) .default)
        .default) .default) .default) .default

/-- Exact 12-entry `List LkSfPinSpec` decoded from `mv_kissat` (`65536, 0`),
`mv_kissat_cic` (`8192, 20`), or `mv_kissat_cic_64k` (`65536, 20`). -/
@[expose] def kwPinSpecs (workCap stubRet : Nat) : List LkSfPinSpec :=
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
            , type := kwPinWpCtorType workCap }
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

/-- Exact `LkSfModeVBlob` decoded from `mv_kissat` (`65536, 0`), `mv_kissat_cic` (`8192, 20`),
or `mv_kissat_cic_64k` (`65536, 20`). -/
@[expose] def kwPinBlob (workCap stubRet : Nat) : LkSfModeVBlob :=
  { rslWpName := none
  , evalWpName := some (lkStrName1 "evalNativeBinRc")
  , resOkHead := none
  , prodMkHead := none
  , csWithinHead := none
  , csHead := some (.const (lkStrName1 "NativeBinWp") [])
  , pins := kwPinSpecs workCap stubRet }

/-- Exact symbolic `decodeLkmvBlob` theorem for `kwEncLkmvBlob ... workCap stubRet 20` covering
`mv_kissat` (`65536, 0`), `mv_kissat_cic` (`8192, 20`), AND `mv_kissat_cic_64k` (`65536, 20`)! -/
theorem mv_kissat_blob_decode_exact (workCap stubRet : Nat) (hw : workCap < 2 ^ 64)
    (hs : stubRet < 2 ^ 64) :
    let blobBytes := kwEncLkmvBlob (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat workCap stubRet 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins }
    blobBytes.length = 2018 ∧
    decodeU64LE blobBytes = 2018 ∧
    decodeLkmvBlob blobBytes = some (kwPinBlob workCap stubRet) := by
  intro blobBytes
  have hlen : blobBytes.length = 2018 := by
    rw [← mv_kissat_length_2018]
    unfold blobBytes mv_kissat kwEncLkmvBlob
    have h8 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
    have hEl : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat workCap
        stubRet 20).length = (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
        kissatWorkCap 20 20).length := by simp [kwBaseExprs]
    simp only [List.length_append, h8, hEl]
    rw [kwExprEnc_len_wc_stub_eq "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      workCap kissatWorkCap stubRet 20 20]
  have hLenLe : blobBytes.length ≤ 16777216 := by rw [hlen]; decide
  have hHdr : decodeU64LE blobBytes = 2018 := by
    have h0 := decodeU64LE_kwEncLkmvBlob (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok")
      kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat workCap stubRet 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins }
      (Nat.lt_of_le_of_lt hLenLe (by decide))
    exact h0.trans hlen
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hF : kissatFuelBytes.length ≤ 510 := by rw [kissatFuelBytes_length]; decide
  have hB0 : kissatUnsatProgNat < (2 ^ 64) ^ 64 := encodeBytes_lt_pow64_64_pd hU
  have hB1 : kissatFuelNat < (2 ^ 64) ^ 64 := encodeBytes_lt_pow64_64_pd hF
  have hExOk : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      workCap stubRet 20).all kwExprEncOkB = true := by
    generalize kissatUnsatProgNat = pN at hB0 ⊢
    generalize kissatFuelNat = fN at hB1 ⊢
    generalize workCap = wC at hw ⊢
    generalize stubRet = sR at hs ⊢
    simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
      decide_eq_true hB0, decide_eq_true hB1, decide_eq_true hw, decide_eq_true hs]
    decide
  have hNmOk : (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").all sfNameEncOkB = true := by
    simp only [kwBaseNames, List.all_cons, List.all_nil, sfNameEncOkB]
    decide
  have hDec : decodeLkmvBlob blobBytes =
      kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
        (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat workCap stubRet 20)
        { evalWpName := 14, csHead := 28, pins := mvKissatPins } :=
    decodeLkmvBlob_kwEncLkmvBlob _ _ _ _ hNmOk (by decide) hExOk
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide)
      ⟨by decide, by decide, by simp [kwBaseExprs], by decide, by decide, hLenLe⟩
  have hEval : kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat workCap stubRet 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins } =
      some (kwPinBlob workCap stubRet) := by
    unfold kwPinBlob kwPinSpecs kwPinWpCtorType kwPinEvalNbType kwPinEvalNbVal
    generalize kissatUnsatProgNat = pN
    generalize kissatFuelNat = fN
    generalize workCap = wC
    generalize stubRet = sR
    unfold kwEvalLkmv
    have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length > 65536 ||
        kwBaseLevels.length > 65536 ||
        (kwBaseExprs "bv_solve_bytes_buf" pN fN wC sR 20).length > 65536 ||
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
    rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, kwEvalExprsAux_eq_rev_pd]
    rfl
  exact ⟨hlen, hHdr, hDec.trans hEval⟩

/-- Exact decode characterization for CIC-faithful `mv_kissat_cic` (`8192, 20`, `2,018` B). -/
theorem mv_kissat_cic_decode_exact :
    mv_kissat_cic.length = 2018 ∧
    decodeU64LE mv_kissat_cic = 2018 ∧
    decodeLkmvBlob mv_kissat_cic = some (kwPinBlob kissatWorkCap8K 20) :=
  mv_kissat_blob_decode_exact kissatWorkCap8K 20 (by decide) (by decide)

/-- Exact decode characterization for 64 KiB CIC-faithful `mv_kissat_cic_64k` (`65536, 20`). -/
theorem mv_kissat_cic_64k_decode_exact :
    mv_kissat_cic_64k.length = 2018 ∧
    decodeU64LE mv_kissat_cic_64k = 2018 ∧
    decodeLkmvBlob mv_kissat_cic_64k = some (kwPinBlob kissatWorkCap 20) :=
  mv_kissat_blob_decode_exact kissatWorkCap 20 (by decide) (by decide)

/-- Exact decode characterization for baked-in `mv_kissat` (`65536, 20`, `2,018` B,
CIC-faithful and identical to `mv_kissat_cic_64k`). -/
theorem mv_kissat_decode_exact :
    mv_kissat.length = 2018 ∧
    decodeU64LE mv_kissat = 2018 ∧
    decodeLkmvBlob mv_kissat = some (kwPinBlob kissatWorkCap 20) :=
  mv_kissat_blob_decode_exact kissatWorkCap 20 (by decide) (by decide)

/-- Exact `LkConstInfo`-level pin entry match mirroring `lk_ro_check_pin_entry` /
`roCheckPinEntryPure` (`pinKind ∈ 0..5`). -/
@[expose] def lkSfPinMatchesInfo (got exp : LkConstInfo) (pinKind : Nat) : Prop :=
  if pinKind = 0 then
    match got, exp with
    | .thmInfo gv, .thmInfo ev => gv.toConstantVal = ev.toConstantVal
    | .axInfo gv, .thmInfo ev => gv.isUnsafe = false ∧ gv.toConstantVal = ev.toConstantVal
    | .thmInfo gv, .axInfo ev => ev.isUnsafe = false ∧ gv.toConstantVal = ev.toConstantVal
    | .axInfo gv, .axInfo ev =>
      gv.isUnsafe = false ∧ ev.isUnsafe = false ∧ gv.toConstantVal = ev.toConstantVal
    | _, _ => False
  else if pinKind = 1 then
    match got, exp with
    | .defnInfo gv, .defnInfo ev =>
      gv.safety = .safeDef ∧ ev.safety = .safeDef ∧ gv = ev
    | _, _ => False
  else if pinKind = 2 then
    match got, exp with
    | .inductInfo gv, .inductInfo ev =>
      gv.isUnsafe = false ∧ ev.isUnsafe = false ∧
      gv.toConstantVal = ev.toConstantVal ∧
      gv.numParams = ev.numParams ∧ gv.numIndices = ev.numIndices ∧
      gv.numNested = ev.numNested ∧ gv.all = ev.all ∧
      gv.ctors = ev.ctors ∧ gv.isRec = ev.isRec ∧ gv.isReflexive = ev.isReflexive
    | _, _ => False
  else if pinKind = 3 then
    match got, exp with
    | .ctorInfo gv, .ctorInfo ev =>
      gv.isUnsafe = false ∧ ev.isUnsafe = false ∧ gv = ev
    | _, _ => False
  else if pinKind = 4 then
    match got, exp with
    | .recInfo gv, .recInfo ev =>
      gv.isUnsafe = false ∧ ev.isUnsafe = false ∧ gv = ev
    | _, _ => False
  else if pinKind = 5 then
    match got, exp with
    | .quotInfo gv, .quotInfo ev => gv = ev
    | _, _ => False
  else
    False

/-- Exact whole-table `LkEnv` pin check matching `lk_sf_verify_env_pinned` (fail-closed on empty
`pins = []`!). -/
@[expose] def lkSfEnvPassesPins (lkenv : LkEnv) (pins : List LkSfPinSpec) : Prop :=
  pins ≠ [] ∧
  ∀ p ∈ pins, ∃ got : LkConstInfo,
    lkenv.find? p.name = some got ∧ lkSfPinMatchesInfo got p.expected p.pinKind

/-- Empty `LkEnv` (`{}`) unconditionally fails `lkSfEnvPassesPins` for EVERY pin list! -/
theorem not_lkSfEnvPassesPins_empty (pins : List LkSfPinSpec) :
    ¬ lkSfEnvPassesPins ({} : LkEnv) pins := by
  rintro ⟨hne, hall⟩
  cases pins with
  | nil => exact hne rfl
  | cons p ps =>
    obtain ⟨got, hfind, _⟩ := hall p List.mem_cons_self
    simp [LkEnv.find?] at hfind

/-- Extracting exact `UInt64`, `ByteArray.mk`, `NativeBinWp.mk_bv_unsat`, and `evalNativeBinRc`
bindings from any `lkenv` dynamically passing the 12 pins of `kwPinSpecs workCap stubRet`. -/
theorem lkSfEnvPassesPins_kwPinSpecs_extract {lkenv : LkEnv} {workCap stubRet : Nat}
    (hp : lkSfEnvPassesPins lkenv (kwPinSpecs workCap stubRet)) :
    (lkenv.find? (lkStrName1 "UInt64") = some (.defnInfo
      { toConstantVal :=
          { name := lkStrName1 "UInt64", levelParams := [], type := .sort (.succ .zero) }
      , value := .const (lkStrName1 "Nat") [], hints := .regularHint 1#32
      , safety := .safeDef, all := [] })) ∧
    (∃ ci : LkConstInfo, lkenv.find? lkV2BaMkName = some ci) ∧
    (lkenv.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") = some (.ctorInfo
      { toConstantVal :=
          { name := lkStrName2 "NativeBinWp" "mk_bv_unsat", levelParams := []
          , type := kwPinWpCtorType workCap }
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
    obtain ⟨got, hf, hm⟩ := hall ((kwPinSpecs workCap stubRet)[5]'(by simp [kwPinSpecs]))
      (List.getElem_mem _)
    dsimp only [kwPinSpecs, lkSfPinMatchesInfo] at hf hm
    cases got with
    | defnInfo gv => rw [hm.2.2] at hf; exact hf
    | _ => exact False.elim hm
  have hBa : ∃ ci : LkConstInfo, lkenv.find? lkV2BaMkName = some ci := by
    obtain ⟨got, hf, _⟩ := hall ((kwPinSpecs workCap stubRet)[7]'(by simp [kwPinSpecs]))
      (List.getElem_mem _)
    exact ⟨got, hf⟩
  have hWpCtor : lkenv.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") = some (.ctorInfo
      { toConstantVal :=
          { name := lkStrName2 "NativeBinWp" "mk_bv_unsat", levelParams := []
          , type := kwPinWpCtorType workCap }
      , induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
      , isUnsafe := false }) := by
    obtain ⟨got, hf, hm⟩ := hall ((kwPinSpecs workCap stubRet)[9]'(by simp [kwPinSpecs]))
      (List.getElem_mem _)
    dsimp only [kwPinSpecs, lkSfPinMatchesInfo] at hf hm
    cases got with
    | ctorInfo gv => rw [hm.2.2] at hf; exact hf
    | _ => exact False.elim hm
  have hEv : lkenv.find? (lkStrName1 "evalNativeBinRc") = some (.defnInfo
      { toConstantVal :=
          { name := lkStrName1 "evalNativeBinRc", levelParams := [], type := kwPinEvalNbType }
      , value := kwPinEvalNbVal stubRet, hints := .regularHint 2#32
      , safety := .safeDef, all := [] }) := by
    obtain ⟨got, hf, hm⟩ := hall ((kwPinSpecs workCap stubRet)[10]'(by simp [kwPinSpecs]))
      (List.getElem_mem _)
    dsimp only [kwPinSpecs, lkSfPinMatchesInfo] at hf hm
    cases got with
    | defnInfo gv => rw [hm.2.2] at hf; exact hf
    | _ => exact False.elim hm
  exact ⟨hU64, hBa, hWpCtor, hEv⟩

/-! ## 2. Universal `EnvModel` Injectivity (`Nat`, `ByteArray`, `NativeBinWp`) -/

/-- Pure `Prop` predicate (`0` new structures) asserting `(bud, env)` contains standard `Nat`
with `Nat.rec.{1}` and its two iota rules (`natIotaZeroDfK`, `natIotaSuccDfK`). -/
@[expose] def VEnvHasNatRec1 (bud : VBudget) (env : Spec.VEnv) : Prop :=
  env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
  env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
  env.constants vNameNatSucc = some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
  env.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩ ∧
  env.defeqs natIotaZeroDfK ∧
  env.defeqs natIotaSuccDfK ∧
  bud.okConst vNameNat [] ∧
  bud.okConst vNameNatZero [] ∧
  bud.okConst vNameNatSucc [] ∧
  bud.okConst vNameNat.mkRec [1] ∧
  bud.okDefEq natIotaZeroDfK [1] ∧
  bud.okDefEq natIotaSuccDfK [1]

/-- Every `trNatLit n` evaluates inside `H.car (M.val vNameNat [])` under `VEnvHasNatRec1`. -/
theorem evalExpr_trNatLit_mem_natRec1 {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    (hM : EnvModel H bud env M) (hNat : VEnvHasNatRec1 bud env)
    (v : Nat → Nat) (ρ : List H.Val) (n : Nat) :
    H.mem (evalExpr H M v ρ (trNatLit n)) (H.car (M.val vNameNat [])) := by
  have hNatS : H.IsSetoid (M.val vNameNat []) :=
    H.isSetoid_of_mem_USetoid (by
      simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
        (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ [] hNat.1 rfl hNat.2.2.2.2.2.2.1).2)
  have hZeroMem : H.mem (M.val vNameNatZero []) (H.car (M.val vNameNat [])) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameNatZero ⟨0, .const vNameNat []⟩ []
        hNat.2.1 rfl hNat.2.2.2.2.2.2.2.1).2
  have hSuccMem : H.mem (M.val vNameNatSucc [])
      (H.car (H.sPi (M.val vNameNat []) fun _ => M.val vNameNat [])) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameNatSucc ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ []
        hNat.2.2.1 rfl hNat.2.2.2.2.2.2.2.2.1).2
  have hRSucc : H.IsRespFam (M.val vNameNat []) (fun _ => M.val vNameNat []) :=
    ⟨hNatS, fun _ _ => hNatS, fun _ _ _ => rfl⟩
  induction n with
  | zero => simpa [trNatLit, vNatZero, evalExpr] using hZeroMem
  | succ k ih =>
    simp only [trNatLit, vNatSucc, evalExpr, List.map_nil]
    exact (H.mem_rawPi.mp ((H.mem_car_sPi hRSucc).mp hSuccMem).1).2 _ ih

/-- **Universal `Nat` Numeral Injectivity (`trNatLit_inj_of_envModel`):**
in ANY `EnvModel H bud env M` satisfying `VEnvHasNatRec1 bud env`, standard numerals
`evalExpr ... (trNatLit m)` and `evalExpr ... (trNatLit n)` are setoid-equal in
`M.val vNameNat []` ONLY WHEN `m = n`! -/
theorem trNatLit_inj_of_envModel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    (hM : EnvModel H bud env M) (hNat : VEnvHasNatRec1 bud env)
    {v : Nat → Nat} {m n : Nat}
    (heq : H.sEq (M.val vNameNat [])
      (evalExpr H M v [] (trNatLit m)) (evalExpr H M v [] (trNatLit n))) :
    m = n := by
  let NatS := M.val vNameNat []
  let z0 := M.val vNameNatZero []
  let sc := M.val vNameNatSucc []
  let rec1 := M.val vNameNat.mkRec [1]
  let U1 := H.USetoid 1 H.inBound_one
  let U0 := H.USetoid 0 H.inBound_zero
  let v1 : Nat → Nat := fun i => ([1] : List Nat).getD i 0
  have hNatS_mem : H.mem NatS (H.car U1) := by
    simpa [NatS, U1, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ [] hNat.1 rfl hNat.2.2.2.2.2.2.1).2
  have hNatS : H.IsSetoid NatS := H.isSetoid_of_mem_USetoid hNatS_mem
  have hZeroMem : H.mem z0 (H.car NatS) := by
    simpa [NatS, z0, evalExpr] using
      (hM.consts_ok vNameNatZero ⟨0, .const vNameNat []⟩ []
        hNat.2.1 rfl hNat.2.2.2.2.2.2.2.1).2
  have hSuccMem : H.mem sc (H.car (H.sPi NatS fun _ => NatS)) := by
    simpa [NatS, sc, evalExpr] using
      (hM.consts_ok vNameNatSucc ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ []
        hNat.2.2.1 rfl hNat.2.2.2.2.2.2.2.2.1).2
  have hRSucc : H.IsRespFam NatS (fun _ => NatS) := ⟨hNatS, fun _ _ => hNatS, fun _ _ _ => rfl⟩
  have hSuccApp : ∀ x, H.mem x (H.car NatS) → H.mem (H.rawApp sc x) (H.car NatS) := fun x hx =>
    (H.mem_rawPi.mp ((H.mem_car_sPi hRSucc).mp hSuccMem).1).2 x hx
  have hU1S : H.IsSetoid U1 := H.isSetoid_USetoid 1 H.inBound_one
  have hU0S : H.IsSetoid U0 := H.isSetoid_USetoid 0 H.inBound_zero
  have hU0Mem : H.mem U0 (H.car U1) := H.USetoid_mem_succ 0 H.inBound_zero H.inBound_one
  have hRMotU1 : H.IsRespFam NatS (fun _ => U1) := ⟨hNatS, fun _ _ => hU1S, fun _ _ _ => rfl⟩
  let tele3 : List VExpr :=
    [ .forallE (.const vNameNat []) (.sort (.param 0))
    , .app (.bvar 0) (.const vNameNatZero [])
    , .forallE (.const vNameNat [])
        (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ]
  have hRecOk := hM.consts_ok vNameNat.mkRec ⟨1, natRecTyK⟩ [1]
    hNat.2.2.2.1 rfl hNat.2.2.2.2.2.2.2.2.2.1
  have hIota0Ok := hM.defeqs_ok natIotaZeroDfK [1] hNat.2.2.2.2.1 rfl
    hNat.2.2.2.2.2.2.2.2.2.2.1
  have hIotaSOk := hM.defeqs_ok natIotaSuccDfK [1] hNat.2.2.2.2.2.1 rfl
    hNat.2.2.2.2.2.2.2.2.2.2.2
  have hRecTyEq : evalExpr H M v1 [] natRecTyK =
      curriedPi H M v1 [] tele3 (fun ρ' =>
        evalExpr H M v1 ρ' (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))) :=
    evalExpr_foralls H M v1 tele3 _ []
  have hIota0TyEq : evalExpr H M v1 [] natIotaZeroDfK.type =
      curriedPi H M v1 [] tele3 (fun ρ' =>
        evalExpr H M v1 ρ' (.app (.bvar 2) (.const vNameNatZero []))) :=
    evalExpr_foralls H M v1 tele3 _ []
  have hIotaSTyEq : evalExpr H M v1 [] natIotaSuccDfK.type =
      curriedPi H M v1 [] tele3 (fun ρ' =>
        evalExpr H M v1 ρ' (.forallE (.const vNameNat [])
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))) :=
    evalExpr_foralls H M v1 tele3 _ []
  have hConstRec : ∀ (C : H.Val) (hCMem : H.mem C (H.car U1))
      (mz : H.Val) (hMz : H.mem mz (H.car C))
      (ms : H.Val) (hMs : H.mem ms (H.car (H.sPi NatS fun _ => H.sPi C fun _ => C))),
      let mot := H.rawLam (H.car NatS) fun _ => C
      let f := H.rawApp (H.rawApp (H.rawApp rec1 mot) mz) ms
      H.mem f (H.car (H.sPi NatS fun _ => C)) ∧
      H.sEq C (H.rawApp f z0) mz ∧
      ∀ x, H.mem x (H.car NatS) →
        H.sEq C (H.rawApp f (H.rawApp sc x)) (H.rawApp (H.rawApp ms x) (H.rawApp f x)) := by
    intro C hCMem mz hMz ms hMs
    have hCS : H.IsSetoid C := H.isSetoid_of_mem_USetoid hCMem
    let mot : H.Val := H.rawLam (H.car NatS) fun _ => C
    have hMotMem : H.mem mot (H.car (H.sPi NatS fun _ => U1)) :=
      H.sLam_mem_sPi hRMotU1 fun _ _ _ => hU1S.sEq_refl hCMem
    have hMotApp : ∀ a, H.mem a (H.car NatS) → H.rawApp mot a = C := fun a ha =>
      H.rawApp_rawLam ha
    have hRInner : H.IsRespFam C (fun _ => C) := ⟨hCS, fun _ _ => hCS, fun _ _ _ => rfl⟩
    have hRMs : H.IsRespFam NatS (fun _ => H.sPi C fun _ => C) :=
      ⟨hNatS, fun _ _ => H.isSetoid_sPi_of_resp hRInner, fun _ _ _ => rfl⟩
    have hMsEqTy : (H.sPi NatS fun n => H.sPi (H.rawApp mot n) fun _ =>
        H.rawApp mot (H.rawApp sc n)) = H.sPi NatS (fun _ => H.sPi C fun _ => C) :=
      H.sPi_congr rfl fun n hn =>
        H.sPi_congr (hMotApp n hn) fun _ _ => hMotApp (H.rawApp sc n) (hSuccApp n hn)
    have hMsS : H.IsSetoid (H.sPi NatS fun n => H.sPi (H.rawApp mot n) fun _ =>
        H.rawApp mot (H.rawApp sc n)) := hMsEqTy ▸ H.isSetoid_sPi_of_resp hRMs
    have hMsMem' : H.mem ms (H.car (H.sPi NatS fun n => H.sPi (H.rawApp mot n) fun _ =>
        H.rawApp mot (H.rawApp sc n))) := hMsEqTy ▸ hMs
    have hTele : TeleRel H M v1 [] [] tele3 [mot, mz, ms] [mot, mz, ms] := by
      refine .cons rfl ?_ ?_ (.cons rfl ?_ ?_ (.cons rfl ?_ ?_ .nil))
      · simp only [evalExpr, VLevel.eval, v1, List.getD_cons_zero,
          evalSort_inBound H H.inBound_one, List.map_nil]
        exact H.isSetoid_sPi_of_resp hRMotU1
      · simp only [evalExpr, VLevel.eval, v1, List.getD_cons_zero,
          evalSort_inBound H H.inBound_one, List.map_nil]
        exact (H.isSetoid_sPi_of_resp hRMotU1).sEq_refl hMotMem
      · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
        change H.IsSetoid (H.rawApp mot z0); rw [hMotApp z0 hZeroMem]; exact hCS
      · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
        change H.sEq (H.rawApp mot z0) mz mz; rw [hMotApp z0 hZeroMem]; exact hCS.sEq_refl hMz
      · simp only [evalExpr, List.getD_cons_zero, List.getD_cons_succ, List.map_nil]
        exact hMsS
      · simp only [evalExpr, List.getD_cons_zero, List.getD_cons_succ, List.map_nil]
        exact hMsS.sEq_refl hMsMem'
    have hRecRes := foldApps_sEq_curriedPi (hRecTyEq ▸ hRecOk.1)
      ((hRecTyEq ▸ hRecOk.1).sEq_refl (hRecTyEq ▸ hRecOk.2)) hTele
    simp only [foldApps, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.singleton_append, evalExpr, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ] at hRecRes
    have hSpiEq : (H.sPi NatS fun a => H.rawApp mot a) = H.sPi NatS (fun _ => C) :=
      H.sPi_congr rfl fun a ha => hMotApp a ha
    have hFMem : H.mem (H.rawApp (H.rawApp (H.rawApp rec1 mot) mz) ms)
        (H.car (H.sPi NatS fun _ => C)) := by
      rw [← hSpiEq]; exact hRecRes.1.sEq_mem_left hRecRes.2
    have hI0 := foldApps_sEq_curriedPi (hIota0TyEq ▸ hIota0Ok.1) (hIota0TyEq ▸ hIota0Ok.2) hTele
    have hI0L : foldApps H (evalExpr H M v1 [] natIotaZeroDfK.lhs) [mot, mz, ms] =
        H.rawApp (H.rawApp (H.rawApp (H.rawApp rec1 mot) mz) ms) z0 := by
      simp only [foldApps, List.foldl, natIotaZeroDfK, evalExpr, VLevel.eval, v1,
        List.getD_cons_zero, List.getD_cons_succ, List.map_nil, List.map_cons,
        evalSort_inBound H H.inBound_one]
      rw [H.rawApp_rawLam hMotMem, H.rawApp_rawLam (by rw [hMotApp z0 hZeroMem]; exact hMz),
        H.rawApp_rawLam hMsMem']
    have hI0R : foldApps H (evalExpr H M v1 [] natIotaZeroDfK.rhs) [mot, mz, ms] = mz := by
      simp only [foldApps, List.foldl, natIotaZeroDfK, evalExpr, VLevel.eval, v1,
        List.getD_cons_zero, List.getD_cons_succ, List.map_nil,
        evalSort_inBound H H.inBound_one]
      rw [H.rawApp_rawLam hMotMem, H.rawApp_rawLam (by rw [hMotApp z0 hZeroMem]; exact hMz),
        H.rawApp_rawLam hMsMem']
    have hEq0 : H.sEq C (H.rawApp (H.rawApp (H.rawApp (H.rawApp rec1 mot) mz) ms) z0) mz := by
      have h0 := hI0.2
      rw [hI0L, hI0R] at h0
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        evalExpr, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at h0
      rwa [hMotApp z0 hZeroMem] at h0
    have hIS := foldApps_sEq_curriedPi (hIotaSTyEq ▸ hIotaSOk.1) (hIotaSTyEq ▸ hIotaSOk.2) hTele
    have hEqS : ∀ x, H.mem x (H.car NatS) →
        H.sEq C (H.rawApp (H.rawApp (H.rawApp (H.rawApp rec1 mot) mz) ms) (H.rawApp sc x))
          (H.rawApp (H.rawApp ms x)
            (H.rawApp (H.rawApp (H.rawApp (H.rawApp rec1 mot) mz) ms) x)) := by
      intro x hx
      have hRx := H.isSetoid_sPi_iff.mp hIS.1
      have hApp := ((H.sEq_sPi hRx).mp hIS.2).2.2 x (by simpa [NatS, evalExpr] using hx)
      have hISL : H.rawApp (foldApps H (evalExpr H M v1 [] natIotaSuccDfK.lhs) [mot, mz, ms]) x =
          H.rawApp (H.rawApp (H.rawApp (H.rawApp rec1 mot) mz) ms) (H.rawApp sc x) := by
        simp only [foldApps, List.foldl, natIotaSuccDfK, evalExpr, VLevel.eval, v1,
          List.getD_cons_zero, List.getD_cons_succ, List.map_nil, List.map_cons,
          evalSort_inBound H H.inBound_one]
        rw [H.rawApp_rawLam hMotMem, H.rawApp_rawLam (by rw [hMotApp z0 hZeroMem]; exact hMz),
          H.rawApp_rawLam hMsMem', H.rawApp_rawLam hx]
      have hISR : H.rawApp (foldApps H (evalExpr H M v1 [] natIotaSuccDfK.rhs) [mot, mz, ms]) x =
          H.rawApp (H.rawApp ms x)
            (H.rawApp (H.rawApp (H.rawApp (H.rawApp rec1 mot) mz) ms) x) := by
        simp only [foldApps, List.foldl, natIotaSuccDfK, evalExpr, VLevel.eval, v1,
          List.getD_cons_zero, List.getD_cons_succ, List.map_nil, List.map_cons,
          evalSort_inBound H H.inBound_one]
        rw [H.rawApp_rawLam hMotMem, H.rawApp_rawLam (by rw [hMotApp z0 hZeroMem]; exact hMz),
          H.rawApp_rawLam hMsMem', H.rawApp_rawLam hx]
      rw [hISL, hISR] at hApp
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        evalExpr, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hApp
      rwa [hMotApp (H.rawApp sc x) (hSuccApp x hx)] at hApp
    exact ⟨hFMem, hEq0, hEqS⟩
  have hZeroNeSucc : ∀ x, H.mem x (H.car NatS) → ¬ H.sEq NatS z0 (H.rawApp sc x) := by
    intro x hx hzs
    have hPT : H.mem H.propTrue (H.car U0) :=
      H.mem_USetoid_zero.mpr (propOfPred_pos H trivial ▸ propOfPred_mem_propSet H True)
    have hPF : H.mem H.propFalse (H.car U0) :=
      H.mem_USetoid_zero.mpr (propOfPred_neg H id ▸ propOfPred_mem_propSet H False)
    have hR0 : H.IsRespFam U0 (fun _ => U0) := ⟨hU0S, fun _ _ => hU0S, fun _ _ _ => rfl⟩
    have hRN0 : H.IsRespFam NatS (fun _ => H.sPi U0 fun _ => U0) :=
      ⟨hNatS, fun _ _ => H.isSetoid_sPi_of_resp hR0, fun _ _ _ => rfl⟩
    let ms0 : H.Val := H.rawLam (H.car NatS) fun _ => H.rawLam (H.car U0) fun _ => H.propFalse
    have hMs0 : H.mem ms0 (H.car (H.sPi NatS fun _ => H.sPi U0 fun _ => U0)) :=
      H.sLam_mem_sPi hRN0 fun _ _ _ =>
        H.sLam_sEq_sPi hR0 fun _ _ _ => hU0S.sEq_refl hPF
    obtain ⟨hFMem, hF0, hFS⟩ := hConstRec U0 hU0Mem H.propTrue hPT ms0 hMs0
    have hRF : H.IsRespFam NatS (fun _ => U0) := ⟨hNatS, fun _ _ => hU0S, fun _ _ _ => rfl⟩
    have hAppEq := ((H.mem_car_sPi hRF).mp hFMem).2 z0 (H.rawApp sc x) hzs
    have hFSx := hFS x hx
    have hFxMem : H.mem (H.rawApp (H.rawApp (H.rawApp (H.rawApp rec1
        (H.rawLam (H.car NatS) fun _ => U0)) H.propTrue) ms0) x) (H.car U0) :=
      (H.mem_rawPi.mp ((H.mem_car_sPi hRF).mp hFMem).1).2 x hx
    rw [H.rawApp_rawLam hx, H.rawApp_rawLam hFxMem] at hFSx
    have hTF : H.sEq U0 H.propTrue H.propFalse :=
      hU0S.sEq_trans (hU0S.sEq_symm hF0) (hU0S.sEq_trans hAppEq hFSx)
    have hEqP : H.propTrue = H.propFalse := (H.sEq_USetoid.mp hTF).2
    have hEmpT : H.mem H.empty (H.car H.propTrue) := by
      rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
    rw [hEqP, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hEmpT
    exact H.not_mem_empty _ hEmpT
  have hSuccInj : ∀ a b, H.mem a (H.car NatS) → H.mem b (H.car NatS) →
      H.sEq NatS (H.rawApp sc a) (H.rawApp sc b) → H.sEq NatS a b := by
    intro a b ha hb hsab
    have hRN1 : H.IsRespFam NatS (fun _ => NatS) := ⟨hNatS, fun _ _ => hNatS, fun _ _ _ => rfl⟩
    have hRN2 : H.IsRespFam NatS (fun _ => H.sPi NatS fun _ => NatS) :=
      ⟨hNatS, fun _ _ => H.isSetoid_sPi_of_resp hRN1, fun _ _ _ => rfl⟩
    let msP : H.Val := H.rawLam (H.car NatS) fun n => H.rawLam (H.car NatS) fun _ => n
    have hMsP : H.mem msP (H.car (H.sPi NatS fun _ => H.sPi NatS fun _ => NatS)) :=
      H.sLam_mem_sPi hRN2 fun _ _ hn12 =>
        H.sLam_sEq_sPi hRN1 fun _ _ _ => hn12
    obtain ⟨hPMem, _, hPS⟩ := hConstRec NatS hNatS_mem z0 hZeroMem msP hMsP
    have hAppEq := ((H.mem_car_sPi hRN1).mp hPMem).2 (H.rawApp sc a) (H.rawApp sc b) hsab
    have hPa := hPS a ha
    have hPb := hPS b hb
    have hPaMem : H.mem (H.rawApp (H.rawApp (H.rawApp (H.rawApp rec1
        (H.rawLam (H.car NatS) fun _ => NatS)) z0) msP) a) (H.car NatS) :=
      (H.mem_rawPi.mp ((H.mem_car_sPi hRN1).mp hPMem).1).2 a ha
    have hPbMem : H.mem (H.rawApp (H.rawApp (H.rawApp (H.rawApp rec1
        (H.rawLam (H.car NatS) fun _ => NatS)) z0) msP) b) (H.car NatS) :=
      (H.mem_rawPi.mp ((H.mem_car_sPi hRN1).mp hPMem).1).2 b hb
    rw [H.rawApp_rawLam ha, H.rawApp_rawLam hPaMem] at hPa
    rw [H.rawApp_rawLam hb, H.rawApp_rawLam hPbMem] at hPb
    exact hNatS.sEq_trans (hNatS.sEq_symm hPa) (hNatS.sEq_trans hAppEq hPb)
  have hInd : ∀ a b : Nat,
      H.sEq NatS (evalExpr H M v [] (trNatLit a)) (evalExpr H M v [] (trNatLit b)) → a = b := by
    intro a
    induction a with
    | zero =>
      intro b h
      cases b with
      | zero => rfl
      | succ b' =>
        simp only [trNatLit, vNatZero, vNatSucc, evalExpr, List.map_nil] at h
        exact False.elim (hZeroNeSucc _ (evalExpr_trNatLit_mem_natRec1 hM hNat v [] b') h)
    | succ a' ih =>
      intro b h
      cases b with
      | zero =>
        simp only [trNatLit, vNatZero, vNatSucc, evalExpr, List.map_nil] at h
        exact False.elim (hZeroNeSucc _ (evalExpr_trNatLit_mem_natRec1 hM hNat v [] a')
          (hNatS.sEq_symm h))
      | succ b' =>
        simp only [trNatLit, vNatSucc, evalExpr, List.map_nil] at h
        exact congrArg Nat.succ (ih b' (hSuccInj _ _
          (evalExpr_trNatLit_mem_natRec1 hM hNat v [] a')
          (evalExpr_trNatLit_mem_natRec1 hM hNat v [] b') h))
  exact hInd m n heq

/-- Pure `Prop` predicate (`0` new structures) asserting `(bud, env)` contains `ByteArray`
(`ByteArray.mk : Nat → ByteArray`) with `ByteArray.rec.{1}` and its iota rule! -/
@[expose] def VEnvHasByteArrayRec1 (bud : VBudget) (env : Spec.VEnv) : Prop :=
  env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
  env.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ ∧
  env.constants vNameByteArrayMk =
    some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ ∧
  env.constants vNameByteArray.mkRec = some ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩ ∧
  env.defeqs (struct1IotaDfK vNameByteArray vNameByteArrayMk) ∧
  bud.okConst vNameNat [] ∧
  bud.okConst vNameByteArray [] ∧
  bud.okConst vNameByteArrayMk [] ∧
  bud.okConst vNameByteArray.mkRec [1] ∧
  bud.okDefEq (struct1IotaDfK vNameByteArray vNameByteArrayMk) [1]

/-- **Universal `ByteArray.mk` Injectivity (`baMk_inj_of_envModel`):**
in ANY `EnvModel H bud env M` satisfying `VEnvHasByteArrayRec1 bud env`,
`ByteArray.mk x ≈ ByteArray.mk y` in `M.val vNameByteArray []` implies `x ≈ y` in
`M.val vNameNat []`! -/
theorem baMk_inj_of_envModel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    (hM : EnvModel H bud env M) (hBa : VEnvHasByteArrayRec1 bud env)
    {x y : H.Val} (hx : H.mem x (H.car (M.val vNameNat [])))
    (hy : H.mem y (H.car (M.val vNameNat [])))
    (heq : H.sEq (M.val vNameByteArray [])
      (H.rawApp (M.val vNameByteArrayMk []) x)
      (H.rawApp (M.val vNameByteArrayMk []) y)) :
    H.sEq (M.val vNameNat []) x y := by
  let NatS := M.val vNameNat []
  let BAS := M.val vNameByteArray []
  let baMk := M.val vNameByteArrayMk []
  let baRec1 := M.val vNameByteArray.mkRec [1]
  let U1 := H.USetoid 1 H.inBound_one
  let v1 : Nat → Nat := fun i => ([1] : List Nat).getD i 0
  have hNatS_mem : H.mem NatS (H.car U1) := by
    simpa [NatS, U1, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ [] hBa.1 rfl hBa.2.2.2.2.2.1).2
  have hNatS : H.IsSetoid NatS := H.isSetoid_of_mem_USetoid hNatS_mem
  have hBAS_mem : H.mem BAS (H.car U1) := by
    simpa [BAS, U1, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameByteArray ⟨0, .sort (.succ .zero)⟩ [] hBa.2.1 rfl
        hBa.2.2.2.2.2.2.1).2
  have hBAS : H.IsSetoid BAS := H.isSetoid_of_mem_USetoid hBAS_mem
  have hMkMem : H.mem baMk (H.car (H.sPi NatS fun _ => BAS)) := by
    simpa [NatS, BAS, baMk, evalExpr] using
      (hM.consts_ok vNameByteArrayMk
        ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ []
        hBa.2.2.1 rfl hBa.2.2.2.2.2.2.2.1).2
  have hRMk : H.IsRespFam NatS (fun _ => BAS) := ⟨hNatS, fun _ _ => hBAS, fun _ _ _ => rfl⟩
  have hMkApp : ∀ n, H.mem n (H.car NatS) → H.mem (H.rawApp baMk n) (H.car BAS) := fun n hn =>
    (H.mem_rawPi.mp ((H.mem_car_sPi hRMk).mp hMkMem).1).2 n hn
  have hU1S : H.IsSetoid U1 := H.isSetoid_USetoid 1 H.inBound_one
  have hRMot : H.IsRespFam BAS (fun _ => U1) := ⟨hBAS, fun _ _ => hU1S, fun _ _ _ => rfl⟩
  let mot : H.Val := H.rawLam (H.car BAS) fun _ => NatS
  have hMotMem : H.mem mot (H.car (H.sPi BAS fun _ => U1)) :=
    H.sLam_mem_sPi hRMot fun _ _ _ => hU1S.sEq_refl hNatS_mem
  have hMotApp : ∀ b, H.mem b (H.car BAS) → H.rawApp mot b = NatS := fun b hb =>
    H.rawApp_rawLam hb
  let idNat : H.Val := H.rawLam (H.car NatS) fun n => n
  have hRId : H.IsRespFam NatS (fun _ => NatS) := ⟨hNatS, fun _ _ => hNatS, fun _ _ _ => rfl⟩
  have hIdMem : H.mem idNat (H.car (H.sPi NatS fun _ => NatS)) :=
    H.sLam_mem_sPi hRId fun _ _ hn => hn
  have hIdTyEq : (H.sPi NatS fun n => H.rawApp mot (H.rawApp baMk n)) =
      H.sPi NatS (fun _ => NatS) :=
    H.sPi_congr rfl fun n hn => hMotApp (H.rawApp baMk n) (hMkApp n hn)
  have hIdMem' : H.mem idNat (H.car (H.sPi NatS fun n => H.rawApp mot (H.rawApp baMk n))) :=
    hIdTyEq ▸ hIdMem
  let tele2 : List VExpr :=
    [ .forallE (.const vNameByteArray []) (.sort (.param 0))
    , .forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const vNameByteArrayMk []) (.bvar 0))) ]
  have hRecOk := hM.consts_ok vNameByteArray.mkRec
    ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩ [1]
    hBa.2.2.2.1 rfl hBa.2.2.2.2.2.2.2.2.1
  have hIotaOk := hM.defeqs_ok (struct1IotaDfK vNameByteArray vNameByteArrayMk) [1]
    hBa.2.2.2.2.1 rfl hBa.2.2.2.2.2.2.2.2.2
  have hRecTyEq : evalExpr H M v1 [] (struct1RecTyK vNameByteArray vNameByteArrayMk) =
      curriedPi H M v1 [] tele2 (fun ρ' =>
        evalExpr H M v1 ρ' (.forallE (.const vNameByteArray []) (.app (.bvar 2) (.bvar 0)))) :=
    evalExpr_foralls H M v1 tele2 _ []
  have hIotaTyEq : evalExpr H M v1 [] (struct1IotaDfK vNameByteArray vNameByteArrayMk).type =
      curriedPi H M v1 [] tele2 (fun ρ' =>
        evalExpr H M v1 ρ' (.forallE (.const vNameNat [])
          (.app (.bvar 2) (.app (.const vNameByteArrayMk []) (.bvar 0))))) :=
    evalExpr_foralls H M v1 tele2 _ []
  have hTele : TeleRel H M v1 [] [] tele2 [mot, idNat] [mot, idNat] := by
    refine .cons rfl ?_ ?_ (.cons rfl ?_ ?_ .nil)
    · simp only [evalExpr, VLevel.eval, v1, List.getD_cons_zero,
        evalSort_inBound H H.inBound_one, List.map_nil]
      exact H.isSetoid_sPi_of_resp hRMot
    · simp only [evalExpr, VLevel.eval, v1, List.getD_cons_zero,
        evalSort_inBound H H.inBound_one, List.map_nil]
      exact (H.isSetoid_sPi_of_resp hRMot).sEq_refl hMotMem
    · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
      change H.IsSetoid (H.sPi NatS fun n => H.rawApp mot (H.rawApp baMk n))
      rw [hIdTyEq]; exact H.isSetoid_sPi_of_resp hRId
    · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
      change H.sEq (H.sPi NatS fun n => H.rawApp mot (H.rawApp baMk n)) idNat idNat
      rw [hIdTyEq]; exact (H.isSetoid_sPi_of_resp hRId).sEq_refl hIdMem
  have hRecRes := foldApps_sEq_curriedPi (hRecTyEq ▸ hRecOk.1)
    ((hRecTyEq ▸ hRecOk.1).sEq_refl (hRecTyEq ▸ hRecOk.2)) hTele
  simp only [foldApps, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, evalExpr, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ] at hRecRes
  have hSpiEq : (H.sPi BAS fun b => H.rawApp mot b) = H.sPi BAS (fun _ => NatS) :=
    H.sPi_congr rfl fun b hb => hMotApp b hb
  have hRF : H.IsRespFam BAS (fun _ => NatS) := ⟨hBAS, fun _ _ => hNatS, fun _ _ _ => rfl⟩
  have hFMem : H.mem (H.rawApp (H.rawApp baRec1 mot) idNat) (H.car (H.sPi BAS fun _ => NatS)) := by
    rw [← hSpiEq]; exact hRecRes.1.sEq_mem_left hRecRes.2
  have hIotaRes := foldApps_sEq_curriedPi (hIotaTyEq ▸ hIotaOk.1) (hIotaTyEq ▸ hIotaOk.2) hTele
  have hGetEq : ∀ n, H.mem n (H.car NatS) →
      H.sEq NatS (H.rawApp (H.rawApp (H.rawApp baRec1 mot) idNat) (H.rawApp baMk n)) n := by
    intro n hn
    have hApp := ((H.sEq_sPi (H.isSetoid_sPi_iff.mp hIotaRes.1)).mp hIotaRes.2).2.2 n
      (by simpa [NatS, evalExpr] using hn)
    have hIL : H.rawApp (foldApps H (evalExpr H M v1 []
        (struct1IotaDfK vNameByteArray vNameByteArrayMk).lhs) [mot, idNat]) n =
        H.rawApp (H.rawApp (H.rawApp baRec1 mot) idNat) (H.rawApp baMk n) := by
      simp only [foldApps, List.foldl, struct1IotaDfK, evalExpr, VLevel.eval, v1,
        List.getD_cons_zero, List.getD_cons_succ, List.map_nil, List.map_cons,
        evalSort_inBound H H.inBound_one]
      rw [H.rawApp_rawLam hMotMem, H.rawApp_rawLam hIdMem', H.rawApp_rawLam hn]
    have hIR : H.rawApp (foldApps H (evalExpr H M v1 []
        (struct1IotaDfK vNameByteArray vNameByteArrayMk).rhs) [mot, idNat]) n = n := by
      simp only [foldApps, List.foldl, struct1IotaDfK, evalExpr, VLevel.eval, v1,
        List.getD_cons_zero, List.getD_cons_succ, List.map_nil,
        evalSort_inBound H H.inBound_one]
      rw [H.rawApp_rawLam hMotMem, H.rawApp_rawLam hIdMem', H.rawApp_rawLam hn, H.rawApp_rawLam hn]
    rw [hIL, hIR] at hApp
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      evalExpr, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hApp
    rwa [hMotApp (H.rawApp baMk n) (hMkApp n hn)] at hApp
  have hFxy := ((H.mem_car_sPi hRF).mp hFMem).2 _ _ heq
  exact hNatS.sEq_trans (hNatS.sEq_symm (hGetEq x hx)) (hNatS.sEq_trans hFxy (hGetEq y hy))

/-- Prop-elimination recursor type of 1-ctor `NativeBinWp` parameterized by arbitrary symbol index
`symIdx` (covers BOTH raw `trStrLit "bv_solve_bytes_buf"` AND `vSymExpr kissatSymNat`!). -/
@[expose] def vWpRecPropTy (symIdx : VExpr) (b0Nat b1Nat workCap : Nat) : VExpr :=
  let motTy : VExpr :=
    .forallE (.const vNameString [])
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (.sort .zero)))))
  let minorTy : VExpr :=
    VExpr.apps (.bvar 0)
      [symIdx, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, .const vNameNativeBinWpCtor []]
  .forallE motTy
    (.forallE minorTy
      (.forallE (.const vNameString [])
        (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray [])
            (.forallE (.const vNameUInt64W [])
              (.forallE (VExpr.apps (.const vNameNativeBinWp [])
                [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
                (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])))))))

/-- Pure `Prop` predicate (`0` new structures) asserting `(bud, env)` contains `NativeBinWp`
with its single constructor `NativeBinWp.mk_bv_unsat` at `(symIdx, b0Nat, b1Nat, workCap)` and
its Prop-elimination recursor `NativeBinWp.rec` (accepting BOTH `largeElim = true` at `[0]` AND
`largeElim = false` at `[]`!). -/
@[expose] def VEnvHasNativeBinWpRec0 (bud : VBudget) (env : Spec.VEnv)
    (symIdx : VExpr) (b0Nat b1Nat workCap : Nat) : Prop :=
  env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧
  env.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ ∧
  env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ ∧
  env.defeqs vUInt64DfW ∧
  env.constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩ ∧
  env.constants vNameNativeBinWpCtor = some ⟨0, VExpr.apps (.const vNameNativeBinWp [])
    [symIdx, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap]⟩ ∧
  bud.okConst vNameString [] ∧
  bud.okConst vNameByteArray [] ∧
  bud.okConst vNameUInt64W [] ∧
  bud.okDefEq vUInt64DfW [] ∧
  bud.okConst vNameNativeBinWp [] ∧
  bud.okConst vNameNativeBinWpCtor [] ∧
  (∃ (recU : Nat) (recTy : VExpr) (recLs : List Nat),
    recLs.length = recU ∧
    env.constants vNameNativeBinWp.mkRec = some ⟨recU, recTy⟩ ∧
    recTy.instL (recLs.map fun _ => .zero) = vWpRecPropTy symIdx b0Nat b1Nat workCap ∧
    (∀ l ∈ recLs, l = 0) ∧
    bud.okConst vNameNativeBinWp.mkRec recLs)

/-- **Universal 1-Ctor `NativeBinWp` Index-Uniqueness (`nativeBinWp_indices_unique_of_envModel`):**
in ANY `EnvModel H bud env M` with `VEnvHasNatRec1`, `VEnvHasByteArrayRec1`, and
`VEnvHasNativeBinWpRec0`, if `NativeBinWp sV (ByteArray.mk n0) (ByteArray.mk n1) w` is inhabited
in `M`, then **`n0 = b0Nat ∧ n1 = b1Nat ∧ w = workCap`**! -/
theorem nativeBinWp_indices_unique_of_envModel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    {symIdx : VExpr} {b0Nat b1Nat workCap : Nat}
    (hM : EnvModel H bud env M)
    (hNat : VEnvHasNatRec1 bud env)
    (hBa : VEnvHasByteArrayRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env symIdx b0Nat b1Nat workCap)
    (hSymClosed : symIdx.ClosedN 0)
    (hSymMem : H.mem (evalExpr H M (fun _ => 0) [] symIdx) (H.car (M.val vNameString [])))
    {sV : H.Val} (hsMem : H.mem sV (H.car (M.val vNameString [])))
    {n0 n1 w : Nat}
    (hInh : ∃ prf, H.mem prf (H.car (H.rawApp (H.rawApp (H.rawApp (H.rawApp
      (M.val vNameNativeBinWp []) sV)
      (H.rawApp (M.val vNameByteArrayMk []) (evalExpr H M (fun _ => 0) [] (trNatLit n0))))
      (H.rawApp (M.val vNameByteArrayMk []) (evalExpr H M (fun _ => 0) [] (trNatLit n1))))
      (evalExpr H M (fun _ => 0) [] (trNatLit w))))) :
    n0 = b0Nat ∧ n1 = b1Nat ∧ w = workCap := by
  let StrS := M.val vNameString []
  let BAS := M.val vNameByteArray []
  let NatS := M.val vNameNat []
  let U64S := M.val vNameUInt64W []
  let U0 := H.USetoid 0 H.inBound_zero
  let wpV := M.val vNameNativeBinWp []
  let mkV := M.val vNameNativeBinWpCtor []
  let baMk := M.val vNameByteArrayMk []
  let v0 : Nat → Nat := fun _ => 0
  have hStrS : H.IsSetoid StrS := H.isSetoid_of_mem_USetoid (by
    simpa [StrS, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameString ⟨0, .sort (.succ .zero)⟩ [] hWp.1 rfl
        hWp.2.2.2.2.2.2.1).2)
  have hBAS : H.IsSetoid BAS := H.isSetoid_of_mem_USetoid (by
    simpa [BAS, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameByteArray ⟨0, .sort (.succ .zero)⟩ [] hWp.2.1 rfl
        hWp.2.2.2.2.2.2.2.1).2)
  have hNatS : H.IsSetoid NatS := H.isSetoid_of_mem_USetoid (by
    simpa [NatS, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ [] hNat.1 rfl hNat.2.2.2.2.2.2.1).2)
  have hU64Eq : U64S = NatS := by
    have hD := (hM.defeqs_ok vUInt64DfW [] hWp.2.2.2.1 rfl hWp.2.2.2.2.2.2.2.2.2.1).2
    simp only [vUInt64DfW, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one,
      List.map_nil] at hD
    exact (H.sEq_USetoid.mp hD).2
  have hU64S : H.IsSetoid U64S := hU64Eq ▸ hNatS
  have hMkBaMem : H.mem baMk (H.car (H.sPi NatS fun _ => BAS)) := by
    simpa [NatS, BAS, baMk, evalExpr] using
      (hM.consts_ok vNameByteArrayMk
        ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ []
        hBa.2.2.1 rfl hBa.2.2.2.2.2.2.2.1).2
  have hRMkBa : H.IsRespFam NatS (fun _ => BAS) := ⟨hNatS, fun _ _ => hBAS, fun _ _ _ => rfl⟩
  have hBaApp : ∀ k : Nat,
      H.mem (H.rawApp baMk (evalExpr H M v0 [] (trNatLit k))) (H.car BAS) := fun k =>
    (H.mem_rawPi.mp ((H.mem_car_sPi hRMkBa).mp hMkBaMem).1).2 _
      (evalExpr_trNatLit_mem_natRec1 hM hNat v0 [] k)
  let sStar := evalExpr H M v0 [] symIdx
  let b0Star := H.rawApp baMk (evalExpr H M v0 [] (trNatLit b0Nat))
  let b1Star := H.rawApp baMk (evalExpr H M v0 [] (trNatLit b1Nat))
  let wStar := evalExpr H M v0 [] (trNatLit workCap)
  have hb0StarM : H.mem b0Star (H.car BAS) := hBaApp b0Nat
  have hb1StarM : H.mem b1Star (H.car BAS) := hBaApp b1Nat
  have hwStarM : H.mem wStar (H.car U64S) :=
    hU64Eq ▸ evalExpr_trNatLit_mem_natRec1 hM hNat v0 [] workCap
  have hWpCtorMem : H.mem mkV (H.car (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV sStar)
      b0Star) b1Star) wStar)) := by
    simpa [wpV, mkV, sStar, b0Star, b1Star, wStar, vBAExpr, baMk, VExpr.apps, evalExpr] using
      (hM.consts_ok vNameNativeBinWpCtor _ [] hWp.2.2.2.2.2.1 rfl
        hWp.2.2.2.2.2.2.2.2.2.2.2.1).2
  have hWpTyOk := hM.consts_ok vNameNativeBinWp ⟨0, wpIndTyK⟩ [] hWp.2.2.2.2.1 rfl
    hWp.2.2.2.2.2.2.2.2.2.2.1
  have hWpFamMem : ∀ s b0 b1 wv, H.mem s (H.car StrS) → H.mem b0 (H.car BAS) →
      H.mem b1 (H.car BAS) → H.mem wv (H.car U64S) →
      H.IsSetoid (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s) b0) b1) wv) := by
    intro s b0 b1 wv hs hb0 hb1 hwv
    let t4 : List VExpr :=
      [.const vNameString [], .const vNameByteArray [], .const vNameByteArray [],
       .const vNameUInt64W []]
    have hEq4 : evalExpr H M v0 [] wpIndTyK =
        curriedPi H M v0 [] t4 (fun _ => U0) := by
      have h1 : wpIndTyK = VExpr.foralls t4 (.sort .zero) := rfl
      rw [h1, evalExpr_foralls]
      simp [U0, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero]
    have hT4 : TeleRel H M v0 [] [] t4 [s, b0, b1, wv] [s, b0, b1, wv] :=
      .cons rfl hStrS (hStrS.sEq_refl hs)
        (.cons rfl hBAS (hBAS.sEq_refl hb0)
          (.cons rfl hBAS (hBAS.sEq_refl hb1)
            (.cons rfl hU64S (hU64S.sEq_refl hwv) .nil)))
    have hRes := foldApps_sEq_curriedPi (hEq4 ▸ hWpTyOk.1)
      ((hEq4 ▸ hWpTyOk.1).sEq_refl (hEq4 ▸ hWpTyOk.2)) hT4
    exact H.isSetoid_of_mem_USetoid (hRes.1.sEq_mem_left hRes.2)
  have hWpFamEq : ∀ s1 s2 b01 b02 b11 b12 w1 w2,
      H.sEq StrS s1 s2 → H.sEq BAS b01 b02 → H.sEq BAS b11 b12 → H.sEq U64S w1 w2 →
      H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s1) b01) b11) w1 =
      H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s2) b02) b12) w2 := by
    intro s1 s2 b01 b02 b11 b12 w1 w2 hs hb0 hb1 hwv
    let t4 : List VExpr :=
      [.const vNameString [], .const vNameByteArray [], .const vNameByteArray [],
       .const vNameUInt64W []]
    have hEq4 : evalExpr H M v0 [] wpIndTyK =
        curriedPi H M v0 [] t4 (fun _ => U0) := by
      have h1 : wpIndTyK = VExpr.foralls t4 (.sort .zero) := rfl
      rw [h1, evalExpr_foralls]
      simp [U0, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero]
    have hT4 : TeleRel H M v0 [] [] t4 [s1, b01, b11, w1] [s2, b02, b12, w2] :=
      .cons rfl hStrS hs (.cons rfl hBAS hb0 (.cons rfl hBAS hb1 (.cons rfl hU64S hwv .nil)))
    have hRes := foldApps_sEq_curriedPi (hEq4 ▸ hWpTyOk.1)
      ((hEq4 ▸ hWpTyOk.1).sEq_refl (hEq4 ▸ hWpTyOk.2)) hT4
    exact (H.sEq_USetoid.mp hRes.2).2
  let Good (b0v b1v wv : H.Val) : Prop :=
    H.sEq BAS b0v b0Star ∧ H.sEq BAS b1v b1Star ∧ H.sEq U64S wv wStar
  let P : H.Val :=
    H.rawLam (H.car StrS) fun s =>
      H.rawLam (H.car BAS) fun b0v =>
        H.rawLam (H.car BAS) fun b1v =>
          H.rawLam (H.car U64S) fun wv =>
            H.rawLam (H.car (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s) b0v) b1v) wv))
              fun _ => propOfPred H (Good b0v b1v wv)
  have hU0S : H.IsSetoid U0 := H.isSetoid_USetoid 0 H.inBound_zero
  have hPApp : ∀ s b0v b1v wv prf, H.mem s (H.car StrS) → H.mem b0v (H.car BAS) →
      H.mem b1v (H.car BAS) → H.mem wv (H.car U64S) →
      H.mem prf (H.car (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s) b0v) b1v) wv)) →
      H.rawApp (H.rawApp (H.rawApp (H.rawApp (H.rawApp P s) b0v) b1v) wv) prf =
        propOfPred H (Good b0v b1v wv) := fun s b0v b1v wv prf hs hb0 hb1 hwv hprf => by
    dsimp only [P]
    rw [H.rawApp_rawLam hs, H.rawApp_rawLam hb0, H.rawApp_rawLam hb1, H.rawApp_rawLam hwv,
      H.rawApp_rawLam hprf]
  have hGoodIff : ∀ {b01 b02 b11 b12 w1 w2},
      H.sEq BAS b01 b02 → H.sEq BAS b11 b12 → H.sEq U64S w1 w2 →
      (Good b01 b11 w1 ↔ Good b02 b12 w2) := fun hb0 hb1 hwv =>
    ⟨fun ⟨h1, h2, h3⟩ =>
      ⟨hBAS.sEq_trans (hBAS.sEq_symm hb0) h1,
       hBAS.sEq_trans (hBAS.sEq_symm hb1) h2,
       hU64S.sEq_trans (hU64S.sEq_symm hwv) h3⟩,
     fun ⟨h1, h2, h3⟩ =>
      ⟨hBAS.sEq_trans hb0 h1, hBAS.sEq_trans hb1 h2, hU64S.sEq_trans hwv h3⟩⟩
  have hR5 : ∀ s b0v b1v wv, H.mem s (H.car StrS) → H.mem b0v (H.car BAS) →
      H.mem b1v (H.car BAS) → H.mem wv (H.car U64S) →
      H.IsRespFam (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s) b0v) b1v) wv) (fun _ => U0) :=
    fun s b0v b1v wv hs hb0 hb1 hwv =>
      ⟨hWpFamMem s b0v b1v wv hs hb0 hb1 hwv, fun _ _ => hU0S, fun _ _ _ => rfl⟩
  have hR4 : ∀ s b0v b1v, H.mem s (H.car StrS) → H.mem b0v (H.car BAS) → H.mem b1v (H.car BAS) →
      H.IsRespFam U64S (fun wv =>
        H.sPi (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s) b0v) b1v) wv) fun _ => U0) :=
    fun s b0v b1v hs hb0 hb1 =>
      ⟨hU64S, fun wv hwv => H.isSetoid_sPi_of_resp (hR5 s b0v b1v wv hs hb0 hb1 hwv),
       fun w1 w2 hw => H.sPi_congr (hWpFamEq _ _ _ _ _ _ _ _
         (hStrS.sEq_refl hs) (hBAS.sEq_refl hb0) (hBAS.sEq_refl hb1) hw) fun _ _ => rfl⟩
  have hR3 : ∀ s b0v, H.mem s (H.car StrS) → H.mem b0v (H.car BAS) →
      H.IsRespFam BAS (fun b1v => H.sPi U64S fun wv =>
        H.sPi (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s) b0v) b1v) wv) fun _ => U0) :=
    fun s b0v hs hb0 =>
      ⟨hBAS, fun b1v hb1 => H.isSetoid_sPi_of_resp (hR4 s b0v b1v hs hb0 hb1),
       fun b11 b12 hb1 => H.sPi_congr rfl fun wv hwv =>
         H.sPi_congr (hWpFamEq _ _ _ _ _ _ _ _
           (hStrS.sEq_refl hs) (hBAS.sEq_refl hb0) hb1 (hU64S.sEq_refl hwv)) fun _ _ => rfl⟩
  have hR2 : ∀ s, H.mem s (H.car StrS) →
      H.IsRespFam BAS (fun b0v => H.sPi BAS fun b1v => H.sPi U64S fun wv =>
        H.sPi (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s) b0v) b1v) wv) fun _ => U0) :=
    fun s hs =>
      ⟨hBAS, fun b0v hb0 => H.isSetoid_sPi_of_resp (hR3 s b0v hs hb0),
       fun b01 b02 hb0 => H.sPi_congr rfl fun b1v hb1 => H.sPi_congr rfl fun wv hwv =>
         H.sPi_congr (hWpFamEq _ _ _ _ _ _ _ _
           (hStrS.sEq_refl hs) hb0 (hBAS.sEq_refl hb1) (hU64S.sEq_refl hwv)) fun _ _ => rfl⟩
  have hR1 : H.IsRespFam StrS (fun s => H.sPi BAS fun b0v => H.sPi BAS fun b1v => H.sPi U64S
      fun wv => H.sPi (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s) b0v) b1v) wv) fun _ => U0) :=
    ⟨hStrS, fun s hs => H.isSetoid_sPi_of_resp (hR2 s hs),
     fun s1 s2 hs => H.sPi_congr rfl fun b0v hb0 => H.sPi_congr rfl fun b1v hb1 =>
       H.sPi_congr rfl fun wv hwv => H.sPi_congr (hWpFamEq _ _ _ _ _ _ _ _
         hs (hBAS.sEq_refl hb0) (hBAS.sEq_refl hb1) (hU64S.sEq_refl hwv)) fun _ _ => rfl⟩
  have hPMem : H.mem P (H.car (H.sPi StrS fun s => H.sPi BAS fun b0v => H.sPi BAS fun b1v =>
      H.sPi U64S fun wv =>
        H.sPi (H.rawApp (H.rawApp (H.rawApp (H.rawApp wpV s) b0v) b1v) wv) fun _ => U0)) := by
    refine H.sLam_mem_sPi hR1 fun s1 s2 hs12 => ?_
    have hs1 := hStrS.sEq_mem_left hs12
    refine H.sLam_sEq_sPi (hR2 s1 hs1) fun b01 b02 hb012 => ?_
    have hb01 := hBAS.sEq_mem_left hb012
    refine H.sLam_sEq_sPi (hR3 s1 b01 hs1 hb01) fun b11 b12 hb112 => ?_
    have hb11 := hBAS.sEq_mem_left hb112
    refine H.sLam_sEq_sPi (hR4 s1 b01 b11 hs1 hb01 hb11) fun w1 w2 hw12 => ?_
    have hw1 := hU64S.sEq_mem_left hw12
    have hWpEq := hWpFamEq _ _ _ _ _ _ _ _ hs12 hb012 hb112 hw12
    rw [← hWpEq]
    refine H.sLam_sEq_sPi (hR5 s1 b01 b11 w1 hs1 hb01 hb11 hw1) fun _ _ _ => ?_
    rw [H.sEq_USetoid]
    refine ⟨H.mem_USetoid_zero.mpr (propOfPred_mem_propSet H _), ?_⟩
    have hiff := hGoodIff hb012 hb112 hw12
    by_cases hg : Good b01 b11 w1
    · rw [propOfPred_pos H hg, propOfPred_pos H (hiff.mp hg)]
    · rw [propOfPred_neg H hg, propOfPred_neg H (fun hg2 => hg (hiff.mpr hg2))]
  have hPMinor : H.rawApp (H.rawApp (H.rawApp (H.rawApp (H.rawApp P sStar)
      b0Star) b1Star) wStar) mkV = H.propTrue := by
    rw [hPApp _ _ _ _ _ hSymMem hb0StarM hb1StarM hwStarM hWpCtorMem]
    exact propOfPred_pos H ⟨hBAS.sEq_refl hb0StarM, hBAS.sEq_refl hb1StarM, hU64S.sEq_refl hwStarM⟩
  have hEmptyPT : H.mem H.empty (H.car H.propTrue) := by
    rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
  obtain ⟨recU, recTy, recLs, hRecLen, hRecC, hRecInst, hRecZeros, hRecOkB⟩ :=
    hWp.2.2.2.2.2.2.2.2.2.2.2.2
  have hVRecEq : (fun i => recLs.getD i 0) = v0 := by
    funext i
    by_cases hi : i < recLs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hRecZeros _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl
  have hRecOk := hM.consts_ok vNameNativeBinWp.mkRec ⟨recU, recTy⟩ recLs hRecC hRecLen hRecOkB
  have hEvalRecTy : evalExpr H M (fun i => recLs.getD i 0) [] recTy =
      evalExpr H M v0 [] (vWpRecPropTy symIdx b0Nat b1Nat workCap) := by
    rw [← hRecInst, evalExpr_instL]
    have hMap : (fun i => ((recLs.map fun _ => VLevel.zero).getD i .zero).eval v0) =
        (fun i => recLs.getD i 0) := by
      rw [hVRecEq]; funext i
      by_cases hi : i < recLs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
        rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        rfl
    rw [hMap]
  obtain ⟨prf, hPrf⟩ := hInh
  let b0V := H.rawApp baMk (evalExpr H M v0 [] (trNatLit n0))
  let b1V := H.rawApp baMk (evalExpr H M v0 [] (trNatLit n1))
  let wV := evalExpr H M v0 [] (trNatLit w)
  have hb0VM : H.mem b0V (H.car BAS) := hBaApp n0
  have hb1VM : H.mem b1V (H.car BAS) := hBaApp n1
  have hwVM : H.mem wV (H.car U64S) := hU64Eq ▸ evalExpr_trNatLit_mem_natRec1 hM hNat v0 [] w
  let motTyV : VExpr :=
    .forallE (.const vNameString [])
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (.sort .zero)))))
  let minorTyV : VExpr :=
    VExpr.apps (.bvar 0)
      [symIdx, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, .const vNameNativeBinWpCtor []]
  let tele7 : List VExpr :=
    [ motTyV, minorTyV, .const vNameString [], .const vNameByteArray [],
      .const vNameByteArray [], .const vNameUInt64W [],
      VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0] ]
  have hRecForalls : evalExpr H M v0 [] (vWpRecPropTy symIdx b0Nat b1Nat workCap) =
      curriedPi H M v0 [] tele7 (fun ρ' =>
        evalExpr H M v0 ρ' (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])) :=
    evalExpr_foralls H M v0 tele7 _ []
  have hTele7 : TeleRel H M v0 [] [] tele7
      [P, H.empty, sV, b0V, b1V, wV, prf] [P, H.empty, sV, b0V, b1V, wV, prf] := by
    refine .cons rfl ?_ ?_ (.cons rfl ?_ ?_ (.cons rfl hStrS (hStrS.sEq_refl hsMem)
      (.cons rfl hBAS (hBAS.sEq_refl hb0VM) (.cons rfl hBAS (hBAS.sEq_refl hb1VM)
        (.cons rfl hU64S (hU64S.sEq_refl hwVM) (.cons rfl ?_ ?_ .nil))))))
    · simp only [motTyV, VExpr.apps, evalExpr, VLevel.eval, List.map_nil,
        evalSort_inBound H H.inBound_zero]
      exact H.isSetoid_sPi_of_resp hR1
    · simp only [motTyV, VExpr.apps, evalExpr, VLevel.eval, List.map_nil,
        evalSort_inBound H H.inBound_zero]
      exact (H.isSetoid_sPi_of_resp hR1).sEq_refl hPMem
    · simp only [minorTyV, VExpr.apps, List.foldl, vBAExpr, evalExpr, List.map_nil,
        List.getD_cons_zero]
      have hSC : evalExpr H M v0 [P] symIdx = sStar :=
        evalExpr_closedN_pd hSymClosed (fun _ h => nomatch h)
      have hN0 : evalExpr H M v0 [P] (trNatLit b0Nat) = evalExpr H M v0 [] (trNatLit b0Nat) :=
        trNatLit_eval_indep_pd v0 v0 [P] [] b0Nat
      have hN1 : evalExpr H M v0 [P] (trNatLit b1Nat) = evalExpr H M v0 [] (trNatLit b1Nat) :=
        trNatLit_eval_indep_pd v0 v0 [P] [] b1Nat
      have hNW : evalExpr H M v0 [P] (trNatLit workCap) = evalExpr H M v0 [] (trNatLit workCap) :=
        trNatLit_eval_indep_pd v0 v0 [P] [] workCap
      rw [hSC, hN0, hN1, hNW]
      change H.IsSetoid (H.rawApp (H.rawApp (H.rawApp (H.rawApp (H.rawApp P sStar)
        b0Star) b1Star) wStar) mkV)
      rw [hPMinor]; exact H.isSetoid_propTrue
    · simp only [minorTyV, VExpr.apps, List.foldl, vBAExpr, evalExpr, List.map_nil,
        List.getD_cons_zero]
      have hSC : evalExpr H M v0 [P] symIdx = sStar :=
        evalExpr_closedN_pd hSymClosed (fun _ h => nomatch h)
      have hN0 : evalExpr H M v0 [P] (trNatLit b0Nat) = evalExpr H M v0 [] (trNatLit b0Nat) :=
        trNatLit_eval_indep_pd v0 v0 [P] [] b0Nat
      have hN1 : evalExpr H M v0 [P] (trNatLit b1Nat) = evalExpr H M v0 [] (trNatLit b1Nat) :=
        trNatLit_eval_indep_pd v0 v0 [P] [] b1Nat
      have hNW : evalExpr H M v0 [P] (trNatLit workCap) = evalExpr H M v0 [] (trNatLit workCap) :=
        trNatLit_eval_indep_pd v0 v0 [P] [] workCap
      rw [hSC, hN0, hN1, hNW]
      change H.sEq (H.rawApp (H.rawApp (H.rawApp (H.rawApp (H.rawApp P sStar)
        b0Star) b1Star) wStar) mkV) H.empty H.empty
      rw [hPMinor]; exact H.isSetoid_propTrue.sEq_refl hEmptyPT
    · simp only [VExpr.apps, List.foldl, evalExpr, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]
      exact hWpFamMem sV b0V b1V wV hsMem hb0VM hb1VM hwVM
    · simp only [VExpr.apps, List.foldl, evalExpr, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]
      exact (hWpFamMem sV b0V b1V wV hsMem hb0VM hb1VM hwVM).sEq_refl hPrf
  have hS7 : H.IsSetoid (curriedPi H M v0 [] tele7 (fun ρ' =>
      evalExpr H M v0 ρ'
        (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))) := by
    rw [← hRecForalls, ← hEvalRecTy]; exact hRecOk.1
  have hM7 : H.mem (M.val vNameNativeBinWp.mkRec recLs) (H.car (curriedPi H M v0 [] tele7
      (fun ρ' => evalExpr H M v0 ρ'
        (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])))) := by
    rw [← hRecForalls, ← hEvalRecTy]; exact hRecOk.2
  have hRes := foldApps_sEq_curriedPi hS7 (hS7.sEq_refl hM7) hTele7
  have hWit := hRes.1.sEq_mem_left hRes.2
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    VExpr.apps, List.foldl, evalExpr, List.getD_cons_zero, List.getD_cons_succ] at hWit
  rw [hPApp sV b0V b1V wV prf hsMem hb0VM hb1VM hwVM hPrf] at hWit
  have hGood : Good b0V b1V wV := by
    by_cases hg : Good b0V b1V wV
    · exact hg
    · rw [propOfPred_neg H hg, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hWit
      exact False.elim (H.not_mem_empty _ hWit)
  have hn0 : n0 = b0Nat := trNatLit_inj_of_envModel hM hNat
    (baMk_inj_of_envModel hM hBa
      (evalExpr_trNatLit_mem_natRec1 hM hNat v0 [] n0)
      (evalExpr_trNatLit_mem_natRec1 hM hNat v0 [] b0Nat) hGood.1)
  have hn1 : n1 = b1Nat := trNatLit_inj_of_envModel hM hNat
    (baMk_inj_of_envModel hM hBa
      (evalExpr_trNatLit_mem_natRec1 hM hNat v0 [] n1)
      (evalExpr_trNatLit_mem_natRec1 hM hNat v0 [] b1Nat) hGood.2.1)
  have hw : w = workCap := trNatLit_inj_of_envModel hM hNat (hU64Eq ▸ hGood.2.2)
  exact ⟨hn0, hn1, hw⟩

/-- **Universal Byte-Level `NativeBinWp` Uniqueness (`nativeBinWp_bytes_unique_of_wfStd3CastB`):**
for ANY `WFStd3CastB (fun k => k ≤ 8)` environment `env` with `VEnvHasNatRec1`,
`VEnvHasByteArrayRec1`, and `VEnvHasNativeBinWpRec0` (pinned to `kissatUnsatProgNat`,
`kissatFuelNat`, `kissatWorkCap`), ANY closed `HasTypeCastB` proof of
`NativeBinWp symExpr (ByteArray.mk (encodeBytes b0)) (ByteArray.mk (encodeBytes b1)) workCap`
**UNCONDITIONALLY FORCES `b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧ workCap = kissatWorkCap`**! -/
theorem nativeBinWp_bytes_unique_of_wfStd3CastB
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {symIdx symArg : VExpr} {b0 b1 : ByteArray} {pinWorkCap workCap : Nat} {h' : VExpr}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hNat : VEnvHasNatRec1 bud env)
    (hBa : VEnvHasByteArrayRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env symIdx kissatUnsatProgNat kissatFuelNat pinWorkCap)
    (hSymClosed : symIdx.ClosedN 0)
    (hSymIdxTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] symIdx
      (.const vNameString []))
    (hSymArgTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] symArg
      (.const vNameString []))
    (hPrfTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] h'
      (VExpr.apps (.const vNameNativeBinWp [])
        [symArg, vBAExpr (encodeBytes b0.data.toList),
         vBAExpr (encodeBytes b1.data.toList), trNatLit workCap])) :
    b0 = ByteArray.mk kissatUnsatProgBytes.toArray ∧
    b1 = ByteArray.mk kissatFuelBytes.toArray ∧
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
  have hb0 : b0 = ByteArray.mk kissatUnsatProgBytes.toArray := by
    have hd := congrArg decodeBytes hE0
    rw [decodeBytes_encodeBytes, kissatUnsatProgNat, decodeBytes_encodeBytes] at hd
    cases b0 with | mk arr =>
      congr 1; exact Array.ext' (by simpa using hd)
  have hb1 : b1 = ByteArray.mk kissatFuelBytes.toArray := by
    have hd := congrArg decodeBytes hE1
    rw [decodeBytes_encodeBytes, kissatFuelNat, decodeBytes_encodeBytes] at hd
    cases b1 with | mk arr =>
      congr 1; exact Array.ext' (by simpa using hd)
  exact ⟨hb0, hb1, hW⟩

/-! ## 3. Universal Dynamic Delta-Beta Soundness & Honest `mv_kissat` Obstruction -/

private theorem trExprS_vEvalBinVal_inv {env : Spec.VEnv} {lkenv : LkEnv}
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
  cases h5 with | lit =>
  rfl

private theorem trExprS_vEvalBinTy_inv {env : Spec.VEnv} {lkenv : LkEnv} {ty' : VExpr}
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

private theorem hasTypeCastB_trNatLit_pd {bud : VBudget} {env : Spec.VEnv}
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

/-- **Universal 5-Arg `evalNativeBinRc` Delta+Beta Theorem
(`v2Nb5_evalNativeBinRc_delta_beta_castB`):**
for ANY `WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB` environment `(env, lkenv)` dynamically
passing `kwPinSpecs stubRet` (with `VEnvHasNatRec1`, `VEnvHasNativeBinWpRec0`, and
`bud.okDefEq (vEvalBinDf stubRet) []`), ANY well-typed 5-arg application
`evalNativeBinRc a0 a1 a2 a3 a4` is **provably `IsDefEqCastB`-equal to `trNatLit stubRet` at type
`Nat` (and at any `Aty` via `IsDefEqCastB.defeq_cast`)**! -/
theorem v2Nb5_evalNativeBinRc_delta_beta_castB
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {symIdx : VExpr} {b0Nat b1Nat workCap pinWorkCap stubRet U : Nat}
    {v : Nat → Nat} {Γ : List VExpr} {a0 a1 a2 a3 a4 : VExpr}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hNat : VEnvHasNatRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env symIdx b0Nat b1Nat workCap)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs pinWorkCap stubRet))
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
  have hEvFind := (lkSfEnvPassesPins_kwPinSpecs_extract hPins).2.2.2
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
  have hTyEq : vc.type = vEvalBinTy := trExprS_vEvalBinTy_inv htrTy
  have hValEq : val' = vEvalBinVal stubRet := trExprS_vEvalBinVal_inv htrVal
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
      (hasTypeCastB_trNatLit_pd hNat stubRet)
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
  -- Delta step on `evalNativeBinRc`:
  have hDelta : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (.const vNameEvalNativeBinRc []) (vEvalBinVal stubRet) vEvalBinTy := by
    have hEx := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
      (oneCtor := oc) (U := U) (v := v) (Γ := Γ) (ls := []) hDfMem rfl (fun _ h => nomatch h)
      (by simpa using hOkDf)
    have hL : (vEvalBinDf stubRet).lhs.instL [] = .const vNameEvalNativeBinRc [] := rfl
    have hR : (vEvalBinDf stubRet).rhs.instL [] = vEvalBinVal stubRet := by
      simp [vEvalBinDf, vEvalBinVal, VExpr.apps, VExpr.instL, trNatLit_instL_pd]
    have hT : (vEvalBinDf stubRet).type.instL [] = vEvalBinTy := by
      simp [vEvalBinDf, vEvalBinTy, VExpr.apps, VExpr.instL]
    rwa [hL, hR, hT] at hEx
  have hCl := hTr.wf_cast.closed
  have hCur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    wfStd3CastB_curIdx_lt_pd hTr.wf_cast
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
  -- Apply `hDelta` + 5 beta steps directly via `IsDefEqCastB.appDF` and `IsDefEqCastB.beta`:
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
              [.bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W []))))) := by
    refine .lamDF (u := .succ .zero) hIn1 (hBaT _)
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
    simpa [vEvalBinVal, VExpr.apps, VExpr.inst, trNatLit_inst_pd, VExpr.liftN] using hTr0
  -- Step 1 (`a1`):
  have hLam2_1 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v (.const vNameByteArray [] :: Γ)
      (.lam (.const vNameByteArray [])
        (.lam (.const vNameUInt64W [])
          (.lam (VExpr.apps (.const vNameNativeBinWp [])
            [a0.liftN 3 0, .bvar 2, .bvar 1, .bvar 0]) (trNatLit stubRet))))
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp [])
            [a0.liftN 3 0, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W [])))) := by
    refine .lamDF (u := .succ .zero) hIn1 (hBaT _)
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
    simpa [VExpr.apps, VExpr.inst, trNatLit_inst_pd, vExpr_inst_liftN_hi_pd a0 a1 2] using hTr1
  -- Step 2 (`a2`):
  have hLam3_2 : HasTypeCastB (fun k => k ≤ 8) bud env oc U v (.const vNameByteArray [] :: Γ)
      (.lam (.const vNameUInt64W [])
        (.lam (VExpr.apps (.const vNameNativeBinWp [])
          [a0.liftN 2 0, a1.liftN 2 0, .bvar 1, .bvar 0]) (trNatLit stubRet)))
      (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp [])
          [a0.liftN 2 0, a1.liftN 2 0, .bvar 1, .bvar 0]) (.const vNameUInt64W []))) := by
    refine .lamDF (u := .succ .zero) hIn1 (hU64T _)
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
    simpa [VExpr.apps, VExpr.inst, trNatLit_inst_pd, vExpr_inst_liftN_hi_pd a0 a2 1,
      vExpr_inst_liftN_hi_pd a1 a2 1] using hTr2
  -- Step 3 (`a3`):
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
    simpa [VExpr.apps, VExpr.inst, trNatLit_inst_pd, vExpr_inst_liftN_hi_pd a0 a3 0,
      vExpr_inst_liftN_hi_pd a1 a3 0, vExpr_inst_liftN_hi_pd a2 a3 0, VExpr.liftN_zero] using hTr3
  -- Step 4 (`a4`) + cast `UInt64 → Nat`:
  have hB4 : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (VExpr.apps (.const vNameEvalNativeBinRc []) [a0, a1, a2, a3, a4])
      (trNatLit stubRet) (.const vNameUInt64W []) := by
    have hApp4 := IsDefEqCastB.appDF hB3 ha4
    have hb := IsDefEqCastB.beta (u := .zero) hIn0 (hWpAppT Γ a0 a1 a2 a3 ha0 ha1 ha2 ha3)
      (hRetT _) ha4
    have hTr4 := IsDefEqCastB.trans hApp4 hb
    simpa [VExpr.apps, VExpr.inst, trNatLit_inst_pd] using hTr4
  exact .defeq (u := .succ .zero) hIn1 (hU64EqNat Γ) hB4

/-- **Universal 5-Arg `evalNativeBinRc` `LkDefEqRel` Theorem (`v2Nb5_evalNativeBinRc_lkDefEqRel`):**
for ANY `lkenv` dynamically passing `kwPinSpecs stubRet`, 1 delta + 1 `betaMany` step reduce
`evalNativeBinRc e0 e1 e2 e3 e4` to `.lit (.natVal stubRet)` under `LkDefEqRel lkenv`! -/
theorem v2Nb5_evalNativeBinRc_lkDefEqRel {lkenv : LkEnv} {workCap stubRet : Nat}
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs workCap stubRet)) (e0 e1 e2 e3 e4 : LkExpr) :
    LkDefEqRel lkenv
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") []) [e0, e1, e2, e3, e4])
      (.lit (.natVal stubRet)) := by
  have hEvFind := (lkSfEnvPassesPins_kwPinSpecs_extract hPins).2.2.2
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

/-- **HONEST OBSTRUCTION THEOREM (`obstruct_mv_kissat_stubRet0_unsound`):**
Baked-in `mv_kissat` (`KissatWitness.lean`, `stubRet = 0`) pins
`evalNativeBinRc := fun _ _ _ _ _ => 0`, whereas `bv_solve_bytes_buf` returns `20` on the concrete
UNSAT Kissat instance. Therefore, on **ANY** `WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB`
environment `(env, lkenv)` with `VEnvHasNatRec1` and `VEnvHasNativeBinWpRec0` dynamically passing
`mv_kissat`'s 12 pins (with `bud.okDefEq (vEvalBinDf 0) []`), `evalNativeBinRc a0 a1 a2 a3 a4` is
**PROVABLY NOT `IsDefEqCastB`-equal to `trNatLit 20`**!
(An untrusted `<= std3` file passing `mv_kissat`'s 12 pins can derive `0 = 20 → False`!) -/
theorem obstruct_mv_kissat_stubRet0_unsound
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {symIdx a0 a1 a2 a3 a4 : VExpr} {b0Nat b1Nat workCap : Nat}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hNat : VEnvHasNatRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env symIdx b0Nat b1Nat workCap)
    (hPins0 : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap 0))
    (hOkDf0 : bud.okDefEq (vEvalBinDf 0) [])
    (ha0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a0 (.const vNameString []))
    (ha1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a1 (.const vNameByteArray []))
    (ha2 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a2 (.const vNameByteArray []))
    (ha3 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a3 (.const vNameUInt64W []))
    (ha4 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a4
      (VExpr.apps (.const vNameNativeBinWp []) [a0, a1, a2, a3])) :
    ¬ IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEvalNativeBinRc []) [a0, a1, a2, a3, a4])
      (trNatLit 20) (.const vNameNat []) := by
  intro hEq20
  have hEq0 := v2Nb5_evalNativeBinRc_delta_beta_castB hTr hNat hWp hPins0 hOkDf0 ha0 ha1 ha2 ha3 ha4
  have h0Eq20 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit 0) (trNatLit 20) (.const vNameNat []) := .trans (.symm hEq0) hEq20
  obtain ⟨hcl, huses, _, M, hM, _, _, hsemDF, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hTr.wf_cast
  have hS := h0Eq20.sound hcl huses hM hsemDF h1c (fun _ h => (List.not_mem_nil h).elim)
    Model.CtxRel.nil
  have hNatEq : (0 : Nat) = 20 :=
    trNatLit_inj_of_envModel hM hNat (by simpa [evalExpr] using hS.2.2.1)
  cases hNatEq

end

#assert_std3 kissatWorkCap8K
#assert_std3 mv_kissat_cic
#assert_std3 mv_kissat_cic_64k
#assert_std3 mv_kissat_cic_length_2018
#assert_std3 kwPinWpCtorType
#assert_std3 kwPinEvalNbType
#assert_std3 kwPinEvalNbVal
#assert_std3 kwPinSpecs
#assert_std3 kwPinBlob
#assert_std3 mv_kissat_blob_decode_exact
#assert_std3 mv_kissat_cic_decode_exact
#assert_std3 mv_kissat_cic_64k_decode_exact
#assert_std3 mv_kissat_decode_exact
#assert_std3 lkSfPinMatchesInfo
#assert_std3 lkSfEnvPassesPins
#assert_std3 not_lkSfEnvPassesPins_empty
#assert_std3 lkSfEnvPassesPins_kwPinSpecs_extract
#assert_std3 VEnvHasNatRec1
#assert_std3 evalExpr_trNatLit_mem_natRec1
#assert_std3 trNatLit_inj_of_envModel
#assert_std3 VEnvHasByteArrayRec1
#assert_std3 baMk_inj_of_envModel
#assert_std3 vWpRecPropTy
#assert_std3 VEnvHasNativeBinWpRec0
#assert_std3 nativeBinWp_indices_unique_of_envModel
#assert_std3 nativeBinWp_bytes_unique_of_wfStd3CastB
#assert_std3 v2Nb5_evalNativeBinRc_delta_beta_castB
#assert_std3 v2Nb5_evalNativeBinRc_lkDefEqRel
#assert_std3 obstruct_mv_kissat_stubRet0_unsound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynSem

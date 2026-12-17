/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TcLowerDeepInv` `Infer` + `instantiate1` Discharge (`SingleFile/UnivTcInferCoreWp`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-B Worker `SF-2b1` top-level discharge of ALL `8`
`Infer` + `instantiate1` fields of `EngineWpFullCic2.TcLowerDeepInv` backed by
`SingleFile/UnivHeapDen.lean` (`LkLiveHeapInvCore`, `LkConcreteHeapDen`, `LkHeapLeOn S`) and
`TypeChecker/EngineWpInfer.lean`:

1. **Remaining Cyclic Loop Proofs**:
   - `infer_app_io_framed_of_lower` (`leanTcInferAppSpec` `io = true` + `collectAppArgsSpec` +
     `leanTcInferAppLoop`),
   - `infer_proj_framed_of_lower` (`leanTcInferProjSpec` + `leanTcInferProjAfterArgs` +
     `leanTcInferProjParamsLoop` + `leanTcInferProjFieldsLoop`).
2. **Master `8/8` Framed Theorem (`tcLowerDeepInferFramed_of_lower`)**:
   combines `infer_const_realizes_of_lower`, `infer_lambda_framed_of_lower`,
   `infer_pi_framed_of_lower`, `infer_app_io_framed_of_lower`, `infer_let_framed_of_lower`,
   `infer_proj_framed_of_lower`, `inst1_app_sound_of_lower`, and `inst1_let_sound_of_lower`
   into `TcLowerDeepInferFramed`.
3. **Formal Unframed-Callee Obstruction & Verbatim `TcLowerDeepInferPart` Assembly**:
   - `tcLowerDeepInv_unframed_vec_obstruction`: proves concretely why unframed `TcLowerDeepInv`
     cyclic callees (`lk_tc_whnf` returning pre-allocation `m0` with `m0[data]? = none`) cannot
     preserve freshly allocated `ScopedU64Vec` buffers across `leanTcInferProjParamsLoop`.
   - `TcInferUnframedVecBridge` & `tcLowerDeepInferPart_of_lower`: assembles exact verbatim
     `TcLowerDeepInferPart` (`infer_const_realizes`, `inst1_app_sound`, `inst1_let_sound`
     discharged directly at `F := emp` with ZERO bridge assumptions!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCoreWp leaked arch imports: {arch.toList}"

local macro "ecallI" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

/-! ## 1. `infer_app_io` (`leanTcInferAppSpec` `io = true` + `leanTcInferAppLoop`) -/

private theorem vExpr_apps_append (hd : VExpr) (xs ys : List VExpr) :
    VExpr.apps hd (xs ++ ys) = VExpr.apps (VExpr.apps hd xs) ys := by
  induction xs generalizing hd with
  | nil => rfl
  | cons x rest ih => exact ih (.app hd x)

private theorem vExpr_apps_snoc (hd : VExpr) (xs : List VExpr) (a : VExpr) :
    VExpr.apps hd (xs ++ [a]) = .app (VExpr.apps hd xs) a := by
  rw [vExpr_apps_append]; rfl

private theorem list_eq_snoc_of_ne_nil {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => (h rfl).elim
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨init, last, heq⟩ := list_eq_snoc_of_ne_nil (b :: rest) (by simp)
    ⟨a :: init, last, by simp [heq]⟩

private theorem vExpr_apps_hasType_peel {env : SpecVEnv} {lkenv : LkEnv} {denE}
    (hmC : TcInferCicMeta env lkenv denE) {U Γ} (hwf : env.CtxWF U Γ) :
    ∀ (args' : List VExpr) {hd' T}, env.HasType U Γ (VExpr.apps hd' args') T →
      (∃ Thd, env.HasType U Γ hd' Thd) ∧
      (∀ (k : Nat) (hk : k < args'.length), ∃ Ak Bk,
        env.HasType U Γ (VExpr.apps hd' (args'.take k)) (.forallE Ak Bk) ∧
        env.HasType U Γ args'[k] Ak) := by
  intro args'
  suffices h : ∀ (n : Nat) (xs : List VExpr) (_hlen : xs.length = n) {hd' T},
      env.HasType U Γ (VExpr.apps hd' xs) T →
      (∃ Thd, env.HasType U Γ hd' Thd) ∧
      (∀ (k : Nat) (hk : k < xs.length), ∃ Ak Bk,
        env.HasType U Γ (VExpr.apps hd' (xs.take k)) (.forallE Ak Bk) ∧
        env.HasType U Γ xs[k] Ak) from fun {hd' T} => h args'.length args' rfl
  intro n; induction n with
  | zero =>
    intro xs hlen hd' T hT
    cases xs with
    | nil => exact ⟨⟨T, hT⟩, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | cons _ _ => cases hlen
  | succ m ih =>
    intro xs hlen hd' T hT
    have hne : xs ≠ [] := fun h => by subst h; cases hlen
    obtain ⟨init, last, hsp⟩ := list_eq_snoc_of_ne_nil xs hne
    subst hsp
    have hdlLen : init.length = m := by simp at hlen; omega
    rw [vExpr_apps_snoc] at hT
    obtain ⟨A, B, hfT, haT⟩ := hmC.app_inv hwf hT
    obtain ⟨hHd, hPrev⟩ := ih init hdlLen hfT
    refine ⟨hHd, fun k hk => ?_⟩
    by_cases hlt : k < m
    · have htake : (init ++ [last]).take k = init.take k :=
        List.take_append_of_le_length (by omega)
      have hget : (init ++ [last])[k] = init[k]'(by omega) := List.getElem_append_left (by omega)
      rw [htake, hget]; exact hPrev k (by omega)
    · have hkEq : k = m := by simp at hk; omega
      subst hkEq
      have htake : (init ++ [last]).take k = init := by rw [← hdlLen, List.take_left]
      have hget : (init ++ [last])[k]'hk = last := by simp [hdlLen]
      rw [htake, hget]; exact ⟨A, B, hfT, haT⟩

private theorem drop_take_snoc {α : Type} (xs : List α) {j i : Nat} (hji : j ≤ i)
    (hi : i < xs.length) :
    (xs.drop j).take (i - j) ++ [xs[i]] = (xs.drop j).take (i + 1 - j) := by
  have hlt : i - j < (xs.drop j).length := by simp; omega
  have h1 := List.take_succ_eq_append_getElem hlt
  have h2 : (xs.drop j)[i - j]'hlt = xs[i]'hi := by
    rw [List.getElem_drop]; congr 1; omega
  rw [show i + 1 - j = (i - j) + 1 by omega, h1, h2]

private theorem inferAppLoop_framed {env lkenv tc inv den Γext Γc}
    (hmC : TcInferCicMeta env lkenv den.expr)
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt e data nargs fE aE hdE args ptrs hd' args'} {F0 : Mem 64 → Prop}
    {Q : Post tExpE}
    (hEnsurePi : TcEnsurePiHypF env lkenv tc inv den Γc k Δ lps)
    (hQ : ∀ ok r err m', (inv Δ lps k ⋆ F0) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.app fE aE) r) → Q (ok, r, err, ()) m')
    (hsp : .app fE aE = lkApps hdE args) (hnargs : nargs.toNat = args.length)
    (hna : ∀ f a, hdE ≠ .app f a)
    (hrelP : ListRel den.expr ptrs args)
    (hrelT : ListRel (TrExprS env lkenv lps Δ) args args')
    (htrHd : TrExprS env lkenv lps Δ hdE hd')
    (hpeel : ∀ (idx : Nat) (hidx : idx < args'.length), ∃ Ak Bk,
      env.HasType lps.length Δ.toVCtx (VExpr.apps hd' (args'.take idx)) (.forallE Ak Bk) ∧
      env.HasType lps.length Δ.toVCtx args'[idx] Ak) :
    ∀ (n : Nat) (i j fType : BitVec 64) (fTypeE : LkExpr) (Ti : VExpr) (ui : VLevel) (m : Mem 64),
      nargs.toNat - i.toNat < n → j.toNat ≤ i.toNat → (hleN : i.toNat ≤ nargs.toNat) →
      (inv Δ lps k ⋆ u64VecMem data nargs nargs ptrs ⋆ F0) m →
      den.expr fType fTypeE →
      TrExprS env lkenv lps Δ
        (fTypeE.instantiatePure 0 ((args.drop j.toNat).take (i.toNat - j.toNat)) true) Ti →
      env.HasType lps.length Δ.toVCtx (VExpr.apps hd' (args'.take i.toNat)) Ti →
      env.HasType lps.length Δ.toVCtx Ti (.sort ui) →
      ((hpos : i.toNat > 0) → ∃ Af Bf,
        env.HasType lps.length Δ.toVCtx
          (VExpr.apps hd' (args'.take (i.toNat - 1))) (.forallE Af Bf) ∧
        env.HasType lps.length Δ.toVCtx (args'[i.toNat - 1]'(by
          have := listRel_length hrelT; rw [← this, ← hnargs]; omega)) Af ∧
        Ti = Bf.inst (args'[i.toNat - 1]'(by
          have := listRel_length hrelT; rw [← this, ← hnargs]; omega)) 0) →
      leanTcInferAppLoop Γc rt tc e data nargs Q n i j fType m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro i j fType fTypeE Ti ui m hlt hji hle hm hdFt htrTi happT hTiU hlast
    dsimp only [leanTcInferAppLoop]
    have hClean : ∀ ft res m', (inv Δ lps k ⋆ u64VecMem data nargs nargs ptrs ⋆ F0) m' →
        (res.1 = true → TcInferPost env lkenv lps den.expr Δ (.app fE aE) res.2.1) →
        cDec Γc rt ft
          (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q res m'')) m' :=
      fun ft ⟨ok, v, err, ⟨⟩⟩ m' hm' hok => by
        ecallI hext hl.dec_ok Δ lps k rt ft m' _ _ (sep_reassoc_r hm') fun _ m1 hm1 => ?_
        ecallI hext hl.u64VecFree_ok Δ lps k rt data nargs nargs ptrs m1 F0 _ (sep_reassoc_l hm1)
          fun m2 hm2 => hQ ok v err m2 hm2 hok
    have hwf : env.CtxWF lps.length Δ.toVCtx := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp (sep_reassoc_r hm)
      exact hl.inv_ctx_wf Δ lps k m1 h1
    have hlenT : args.length = args'.length := listRel_length hrelT
    have hlenP : ptrs.length = args.length := listRel_length hrelP
    by_cases hltN : i.ult nargs = true
    · rw [ite_eq_left hltN]
      have hiLt : i.toNat < nargs.toNat := BitVec.ult_iff_toNat_lt.mp hltN
      have hiLtA : i.toNat < args.length := by omega
      have hiLtA' : i.toNat < args'.length := by omega
      have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := nargs.isLt; omega)]
      have htake1 : args'.take (i.toNat + 1) = args'.take i.toNat ++ [args'[i.toNat]'hiLtA'] :=
        List.take_succ_eq_append_getElem hiLtA'
      have htrArg : TrExprS env lkenv lps Δ args[i.toNat] args'[i.toNat] :=
        listRel_getElem hrelT hiLtA hiLtA'
      obtain ⟨Ai, Bi, hfAi, haAi⟩ := hpeel i.toNat hiLtA'
      ecallI hext hl.tag_ok Δ lps k fType m _ _ (sep_reassoc_r hm)
        fun tag m1 hm1 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases ht7 : tag = 7#32
      · rw [ite_eq_left ht7]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 ht7 fTypeE hdFt
        rw [lkExpr_instantiatePure_forallE] at htrTi
        cases htrTi with | @forallE _ _ _ _ _ At Bt _ htrBody =>
        obtain ⟨w, hdeqPi⟩ := hmC.type_uniq hwf happT hfAi
        obtain ⟨⟨uA, hdeqA⟩, _⟩ := hmC.pi_inj hwf hdeqPi
        have haAt : env.HasType lps.length Δ.toVCtx args'[i.toNat] At :=
          VEnv.HasType.defeq hdeqA.symm haAi
        have htrNext : TrExprS env lkenv lps Δ
            (bodyE.instantiatePure 0 ((args.drop j.toNat).take ((i + 1#64).toNat - j.toNat)) true)
            (Bt.inst args'[i.toNat] 0) := by
          have h1 := trExprS_instantiate1_lam hmC.closed htrBody htrArg haAt
          rw [lkExpr_instantiatePure_rev_snoc, drop_take_snoc args hji hiLtA, ← hi1Nat] at h1
          exact h1
        have happNext : env.HasType lps.length Δ.toVCtx
            (VExpr.apps hd' (args'.take (i + 1#64).toNat)) (Bt.inst args'[i.toNat] 0) := by
          rw [hi1Nat, htake1, vExpr_apps_snoc]; exact VEnv.HasType.app happT haAt
        obtain ⟨uNext, hNextU⟩ := hmC.hasType_isType hwf happNext
        ecallI hext hl.ctorGet_ok Δ lps k fType 2#32 m1 _ _ hm1
          fun bP m2 hm2 _ _ _ _ _ _ _ _ hbP _ _ _ _ _ _ _ => ?_
        ecallI hext hl.inc_ok Δ lps k bP m2 _ _ hm2 fun m3 hm3 => ?_
        ecallI hext hl.dec_ok Δ lps k rt fType m3 _ _ hm3 fun _ m4 hm4 => ?_
        exact ih (i + 1#64) j bP bodyE (Bt.inst args'[i.toNat] 0) uNext m4
          (by omega) (by omega) (by omega) (sep_reassoc_l hm4) (hbP rfl nm domE bodyE bi hdFt)
          htrNext happNext hNextU fun _ =>
            ⟨At, Bt, by simpa [hi1Nat] using happT, by simpa [hi1Nat] using haAt,
              by simp only [hi1Nat, Nat.add_sub_cancel]⟩
      · rw [ite_eq_right ht7]
        have hijSub : (i - j).toNat = i.toNat - j.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hji)
        ecallI hext hl.instRev_ok Δ lps k rt fType fTypeE data nargs nargs ptrs args j (i - j) m1
          F0 _ (sep_reassoc_l hm1) hdFt hrelP (by omega) fun instRaw m2 hm2 hinst => ?_
        refine framedAdoptExpr hl hext (sep_reassoc_r hm2) (fun ec m' hm' =>
          hClean fType (false, 0#64, ec, ()) m' (sep_reassoc_l hm') fun hc => by cases hc)
          fun hinst0 => ?_
        have hdInst : den.expr instRaw (fTypeE.instantiatePure 0
            ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
          simpa [hijSub] using hinst hinst0
        ecallI hext hl.dec_ok Δ lps k rt fType m2 _ _ (sep_reassoc_r hm2) fun _ m3 hm3 => ?_
        refine framedEnsurePi hl hext hEnsurePi hm3 ⟨_, hdInst, htrTi⟩ hTiU
          (fun ec m' hm' => hClean instRaw (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
            fun hc => by cases hc)
          (fun pi nm domE bodyE bi Ap Bp m4 hm4 hdpi htrPi hdeq => ?_)
        have happPi : env.HasType lps.length Δ.toVCtx (VExpr.apps hd' (args'.take i.toNat))
            (.forallE Ap Bp) := VEnv.HasType.defeq hdeq happT
        obtain ⟨w, hdeqPi⟩ := hmC.type_uniq hwf happPi hfAi
        obtain ⟨⟨uA, hdeqA⟩, _⟩ := hmC.pi_inj hwf hdeqPi
        have haAp : env.HasType lps.length Δ.toVCtx args'[i.toNat] Ap :=
          VEnv.HasType.defeq hdeqA.symm haAi
        cases htrPi with | forallE _ htrBody =>
        have htrNext : TrExprS env lkenv lps Δ
            (bodyE.instantiatePure 0 ((args.drop i.toNat).take ((i + 1#64).toNat - i.toNat)) true)
            (Bp.inst args'[i.toNat] 0) := by
          have h1 := trExprS_instantiate1_lam hmC.closed htrBody htrArg haAp
          have htakeS :
              (args.drop i.toNat).take ((i + 1#64).toNat - i.toNat) = [args[i.toNat]] := by
            rw [hi1Nat, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hiLtA]; rfl
          rw [htakeS, lkExpr_instantiatePure_singleton_rev]; exact h1
        have happNext : env.HasType lps.length Δ.toVCtx
            (VExpr.apps hd' (args'.take (i + 1#64).toNat)) (Bp.inst args'[i.toNat] 0) := by
          rw [hi1Nat, htake1, vExpr_apps_snoc]; exact VEnv.HasType.app happPi haAp
        obtain ⟨uNext, hNextU⟩ := hmC.hasType_isType hwf happNext
        ecallI hext hl.dec_ok Δ lps k rt instRaw m4 _ _ hm4 fun _ m5 hm5 => ?_
        ecallI hext hl.ctorGet_ok Δ lps k pi 2#32 m5 _ _ hm5
          fun bP m6 hm6 _ _ _ _ _ _ _ _ hbP _ _ _ _ _ _ _ => ?_
        ecallI hext hl.inc_ok Δ lps k bP m6 _ _ hm6 fun m7 hm7 => ?_
        ecallI hext hl.dec_ok Δ lps k rt pi m7 _ _ hm7 fun _ m8 hm8 => ?_
        exact ih (i + 1#64) i bP bodyE (Bp.inst args'[i.toNat] 0) uNext m8
          (by omega) (by omega) (by omega) (sep_reassoc_l hm8) (hbP rfl nm domE bodyE bi hdpi)
          htrNext happNext hNextU fun _ =>
            ⟨Ap, Bp, by simpa [hi1Nat] using happPi, by simpa [hi1Nat] using haAp,
              by simp only [hi1Nat, Nat.add_sub_cancel]⟩
    · rw [ite_eq_right hltN]
      have hiEq : i.toNat = nargs.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltN))
        omega
      have hnjSub : (nargs - j).toNat = nargs.toNat - j.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
      ecallI hext hl.instRev_ok Δ lps k rt fType fTypeE data nargs nargs ptrs args j (nargs - j) m
        F0 _ hm hdFt hrelP (by omega) fun resRaw m1 hm1 hres => ?_
      refine framedAdoptExpr hl hext (sep_reassoc_r hm1) (fun ec m' hm' =>
        hClean fType (false, 0#64, ec, ()) m' (sep_reassoc_l hm') fun hc => by cases hc)
        fun hres0 => ?_
      have hdRes : den.expr resRaw (fTypeE.instantiatePure 0
          ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
        simpa [hiEq, hnjSub] using hres hres0
      have hneA : args ≠ [] := fun h => by
        subst h; rw [lkApps_nil] at hsp; exact hna fE aE hsp.symm
      have hneA' : args' ≠ [] := fun h =>
        hneA (List.eq_nil_of_length_eq_zero (by rw [hlenT, h]; rfl))
      obtain ⟨aInit, aLast, hspA⟩ := list_eq_snoc_of_ne_nil args hneA
      obtain ⟨aInit', aLast', hspA'⟩ := list_eq_snoc_of_ne_nil args' hneA'
      have hpos : nargs.toNat > 0 := by rw [hnargs, hspA]; simp
      have hsp' := hsp; rw [hspA, lkApps_snoc] at hsp'; injection hsp' with hfEq haEq
      have hinitLen' : aInit'.length = i.toNat - 1 := by
        have h1 : args'.length = aInit'.length + 1 := by simp [hspA']
        omega
      have hinitLen : aInit.length = aInit'.length := by
        have h1 : args.length = aInit.length + 1 := by simp [hspA]
        have h2 : args'.length = aInit'.length + 1 := by simp [hspA']
        omega
      have htakeLast : args'.take (i.toNat - 1) = aInit' := by
        rw [← hinitLen', hspA', List.take_left]
      have hgetLast : args'[i.toNat - 1]'(by omega) = aLast' := by
        simp [hspA', hinitLen']
      have htrF : TrExprS env lkenv lps Δ fE (VExpr.apps hd' aInit') := by
        rw [hfEq]; refine trExprS_lkApps_iff.mpr ⟨hd', aInit', htrHd, ?_, rfl⟩
        have hrelTake : ∀ (xs : List LkExpr) (ys : List VExpr) (m : Nat),
            ListRel (TrExprS env lkenv lps Δ) xs ys →
            ListRel (TrExprS env lkenv lps Δ) (xs.take m) (ys.take m) := by
          intro xs ys m hr; induction hr generalizing m with
          | nil => simp only [List.take_nil]; exact .nil
          | cons h1 _ ih => cases m with | zero => exact .nil | succ j => exact .cons h1 (ih j)
        have h1 := hrelTake args args' aInit.length hrelT
        have ht1 : args.take aInit.length = aInit := by rw [hspA, List.take_left]
        have ht2 : args'.take aInit.length = aInit' := by rw [hinitLen, hspA', List.take_left]
        rw [ht1, ht2] at h1; exact h1
      have htrA : TrExprS env lkenv lps Δ aE aLast' := by
        have h1 := listRel_getElem hrelT (i := aInit.length) (by simp [hspA])
          (by rw [hinitLen]; simp [hspA'])
        have h2 : args[aInit.length]'(by simp [hspA]) = aE := by
          rw [haEq]; simp [hspA]
        have h3 : args'[aInit.length]'(by rw [hinitLen]; simp [hspA']) = aLast' := by
          simp [hspA', hinitLen]
        rwa [h2, h3] at h1
      obtain ⟨Af, Bf, hfT, haT, hTiEq⟩ := hlast (by omega)
      rw [htakeLast] at hfT; rw [hgetLast] at haT hTiEq
      obtain ⟨uAf, huAf⟩ := hmC.hasType_isType hwf haT
      have happE : VExpr.apps hd' (args'.take i.toNat) = .app (VExpr.apps hd' aInit') aLast' := by
        have htAll : args'.take i.toNat = args' := by
          rw [hiEq, hnargs, hlenT]; exact List.take_length
        rw [htAll, hspA', vExpr_apps_snoc]
      rw [happE] at happT
      refine hClean fType (true, resRaw, 0#32, ()) m1 hm1 fun _ =>
        ⟨_, .app (VExpr.apps hd' aInit') aLast', Ti, ui, hdRes,
          .app htrF htrA hfT haT huAf (hTiEq ▸ htrTi), .app htrF htrA, htrTi, happT, hTiU⟩

public section

/-- **Framed Proof #6 (`infer_app_io_realizes`)**: walks `leanTcInferAppSpec` (`io = true`),
`collectAppArgsSpec`, and `leanTcInferAppLoop` end-to-end! -/
theorem infer_app_io_framed_of_lower {env lkenv tc inv den Γext}
    (hmC : TcInferCicMeta env lkenv den.expr)
    (hl : TcInferLowerExt env lkenv tc inv den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {k Δ lps rt e fE aE m Q} {F : Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hde : den.expr e (.app fE aE))
    (hpre : TcInferPre env lkenv lps Δ true (.app fE aE))
    (hInferCore : ∀ {e' eE' m' Q'} {F' : Mem 64 → Prop}, (inv Δ lps k ⋆ F') m' → den.expr e' eE' →
      TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err m'', (inv Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q'
        (fun _ _ _ _ => False))
    (hEnsurePi : TcEnsurePiHypF env lkenv tc inv den Γc k Δ lps)
    (hQ : ∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.app fE aE) r) → Q (ok, r, err, ()) m') :
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferAppSpec]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine framedCollectAppArgs hl hext hm hde (fun m1 hm1 => ?_)
    (fun data nargs hd ptrs hdE args m1 hm1 hsp hnargs hna hdHd hrelP => ?_)
  · simp only [↓reduceIte]
    refine framedFail hl hext (sep_reassoc_r hm1) fun ec m2 hm2 => ?_
    ecallI hext hl.u64VecFree_ok Δ lps k rt 0#64 0#64 0#64 [] m2 F _ (sep_reassoc_l hm2)
      fun m3 hm3 => hQ false 0#64 ec m3 hm3 fun hc => by cases hc
  · by_cases hhd0 : hd = 0#64
    · rw [ite_eq_left hhd0]
      refine framedFail hl hext (sep_reassoc_r hm1) fun ec m2 hm2 => ?_
      ecallI hext hl.u64VecFree_ok Δ lps k rt data nargs nargs ptrs m2 F _ (sep_reassoc_l hm2)
        fun m3 hm3 => hQ false 0#64 ec m3 hm3 fun hc => by cases hc
    · rw [ite_eq_right hhd0]
      obtain ⟨e', T, htrE, heT⟩ := hpre rfl
      rw [hsp] at htrE
      obtain ⟨hd', args', htrHd, hrelT, he'Eq⟩ := trExprS_lkApps_iff.mp htrE
      rw [he'Eq] at heT
      have hwf : env.CtxWF lps.length Δ.toVCtx := by
        obtain ⟨m1a, _, _, _, h1a, _⟩ := sep_iff.mp (sep_reassoc_r hm1)
        exact hl.inv_ctx_wf Δ lps k m1a h1a
      obtain ⟨⟨Thd, hhdT⟩, hpeel⟩ := vExpr_apps_hasType_peel hmC hwf args' heT
      refine cCall_intro (hInferCore (sep_reassoc_r hm1) hdHd (fun _ => ⟨hd', Thd, htrHd, hhdT⟩)
        fun okF fType errF m2 hm2 hfType => ?_)
      dsimp only
      by_cases hok : okF = false
      · rw [ite_eq_left hok]
        ecallI hext hl.u64VecFree_ok Δ lps k rt data nargs nargs ptrs m2 F _ (sep_reassoc_l hm2)
          fun m3 hm3 => hQ false 0#64 errF m3 hm3 fun hc => by cases hc
      · rw [ite_eq_right hok]
        obtain ⟨ftE, hdChk, T0, u0, hdFt, _, htrHdChk, htrT0, hhdChkT0, hT0U⟩ :=
          hfType (bool_ne_false hok)
        have hdeqHd := hmC.tr_defeq hwf hdHd htrHdChk htrHd hhdChkT0
        have hhd'T0 : env.HasType lps.length Δ.toVCtx hd' T0 := hdeqHd.symm.trans hdeqHd
        exact ⟨nargs.toNat + 1, inferAppLoop_framed hmC hl hext hEnsurePi hQ hsp hnargs hna hrelP
          hrelT htrHd hpeel (nargs.toNat + 1) 0#64 0#64 fType ftE T0 u0 m2 (by simp) (Nat.le_refl _)
          (Nat.zero_le _) (sep_reassoc_l hm2) hdFt
          (by simpa [lkExpr_instantiatePure_nil] using htrT0)
          (by simpa [VExpr.apps] using hhd'T0) hT0U fun h0 => by cases h0⟩

end

/-! ## 2. `infer_proj` (`leanTcInferProjSpec` + `ParamsLoop` + `FieldsLoop`) -/

private theorem isRecProjApp_hasType {env U Γ I ls params idxs e' isRec nfields curIdx s projE dom}
    (h : IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx s projE dom) :
    env.HasType U Γ projE dom := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; exact hT

private theorem inferProjFieldsLoop_framed {env lkenv tc inv den Γext Γc}
    (hmC : TcInferCicMeta env lkenv den.expr) (heP : TcEnvProjMeta env lkenv)
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt e sname pe idx sn peE iv cNm cv cci ls' params' pe' eTy uTy rFields}
    {F : Mem 64 → Prop} {cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop}
    (hWhnf : TcWhnfHypF env lkenv tc inv den Γc k Δ lps)
    (hClean : ∀ r res m', (inv Δ lps k ⋆ F) m' →
      (res.1 = true → TcInferPost env lkenv lps den.expr Δ (.proj sn idx.toNat peE) res.2.1) →
      cleanR r res m')
    (hdSn : den.name sname sn) (hdPe : den.expr pe peE) (htrPe : TrExprS env lkenv lps Δ peE pe')
    (hpeT : env.HasType lps.length Δ.toVCtx pe' eTy)
    (hfindI : lkenv.find? sn = some (.inductInfo iv)) (hprojs : iv.hasProjections = true)
    (hctors : iv.ctors = [cNm]) (hidx0 : iv.numIndices = 0)
    (hfindC : lkenv.find? cNm = some (.ctorInfo cv)) (hcvInd : cv.induct = sn)
    (hcvNp : cv.numParams = iv.numParams) (hcci : env.constants (lkNameToVName cNm) = some cci)
    (hlsLen : ls'.length = cci.uvars) (hlsWf : ∀ l ∈ ls', l.WF lps.length)
    (hpLen : params'.length = iv.numParams)
    (heTyEq : env.IsDefEq lps.length Δ.toVCtx eTy
      (VExpr.apps (.const (lkNameToVName sn) ls') params') (.sort uTy))
    (hpeel : TrProjPeelParams env lps.length Δ.toVCtx (cci.type.instL ls') params' rFields) :
    ∀ (n : Nat) (i r : BitVec 64) (r' : VExpr) (uR : VLevel) (m : Mem 64),
      idx.toNat - i.toNat < n → i.toNat ≤ idx.toNat → (inv Δ lps k ⋆ F) m →
      denVOf env lkenv lps den.expr Δ r r' → env.HasType lps.length Δ.toVCtx r' (.sort uR) →
      TrProjFieldPrefix env lps.length Δ.toVCtx (lkNameToVName sn) ls' params' pe' iv.isRec
        cv.numFields uTy.IsZero rFields i.toNat r' →
      leanTcInferProjFieldsLoop Γc rt tc e sname pe idx cleanR n i r m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro i r r' uR m hlt hle hm hdr hrU hpref
    dsimp only [leanTcInferProjFieldsLoop]
    have hwf : env.CtxWF lps.length Δ.toVCtx := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hm; exact hl.inv_ctx_wf Δ lps k m1 h1
    by_cases hltI : i.ult idx = true
    · rw [ite_eq_left hltI]
      have hiLt : i.toNat < idx.toNat := BitVec.ult_iff_toNat_lt.mp hltI
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
      refine framedWhnf hl hext hWhnf hm hdr hrU
        (fun ec m' hm' => hClean r (false, 0#64, ec, ()) m' hm' fun hc => by cases hc)
        (fun wr wr' m1 hm1 ⟨wrE, hdWr, htrWr⟩ hdeq => ?_)
      ecallI hext hl.dec_ok Δ lps k rt r m1 F _ hm1 fun _ m2 hm2 => ?_
      ecallI hext hl.tag_ok Δ lps k wr m2 F _ hm2 fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact framedFail hl hext hm3 fun ec m' hm' =>
          hClean wr (false, 0#64, ec, ()) m' hm' fun hc => by cases hc
      · rw [ite_eq_right hwt]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 (Decidable.of_not_not hwt) wrE hdWr
        cases htrWr with | @forallE _ _ _ _ _ dom' body' _ htrBody =>
        obtain ⟨hcurLt, s, projE, hdomS, hguard, hrec⟩ :=
          heP.hasProj_field_rec hwf hfindI hprojs hctors hfindC hcci hlsLen hlsWf hpLen
            hpeT heTyEq hpeel hpref hdeq
        have hprojT : env.HasType lps.length Δ.toVCtx projE dom' := isRecProjApp_hasType hrec
        have htrProjCur : TrProj env lkenv lps.length Δ.toVCtx sn i.toNat pe' eTy projE dom' :=
          ⟨iv, cNm, cv, cci, ls', params', [], uTy, rFields, hfindI, hctors, hfindC, hcvInd,
            hcvNp, hcurLt, hcci, hlsLen, hlsWf, hpLen, by simp [hidx0], by simpa using heTyEq,
            hpeel, by simpa using trProjFieldPrefix_to_fields hpref (.done hdeq hdomS hguard hrec)⟩
        have htrPE : TrExprS env lkenv lps Δ (.proj sn i.toNat peE) projE :=
          .proj htrPe hpeT htrProjCur
        obtain ⟨uD, uB, hdomU, hbodyU⟩ := hmC.forallE_inv hwf (hdeq.symm.trans hdeq)
        have hinstU : env.HasType lps.length Δ.toVCtx (body'.inst projE 0) (.sort uB) := by
          have hb := VEnv.IsDefEq.beta hdomU hbodyU hprojT
          simpa [VEnv.HasType, VExpr.inst] using hb.symm.trans hb
        have hstep : ∃ nextV,
            (∀ (eNext : LkExpr), TrExprS env lkenv lps Δ eNext (body'.inst projE 0) →
              TrExprS env lkenv lps Δ eNext nextV) ∧
            env.HasType lps.length Δ.toVCtx nextV (.sort uB) ∧
            TrProjFieldPrefix env lps.length Δ.toVCtx (lkNameToVName sn) ls' params' pe' iv.isRec
              cv.numFields uTy.IsZero rFields (i.toNat + 1) nextV := by
          cases hb : body'.hasBVar 0
          · have heqI : body'.inst projE 0 = body'.inst (.sort .zero) 0 :=
              vExpr_inst_of_hasBVar_false projE (.sort .zero) hb
            exact ⟨body'.inst (.sort .zero) 0, fun _ h => heqI ▸ h, heqI ▸ hinstU,
              .stepNonDep hpref hdeq hb⟩
          · exact ⟨body'.inst projE 0, fun _ h => h, hinstU,
              .stepDep hpref hdeq hb hdomS hguard hrec⟩
        obtain ⟨nextV, hcast, hnextU, hpref'⟩ := hstep
        ecallI hext hl.ctorGet_ok Δ lps k wr 2#32 m3 F _ hm3
          fun bodyP m4 hm4 _ _ _ _ _ _ _ _ hbp _ _ _ _ _ _ _ => ?_
        have hdBody : den.expr bodyP bodyE := hbp rfl nm domE bodyE bi hdWr
        ecallI hext hl.hasLooseBvars_ok Δ lps k bodyP bodyE m4 F _ hm4 hdBody
          fun hlb m5 hm5 hlb0 => ?_
        dsimp only
        by_cases hne0 : hlb ≠ 0#32
        · rw [ite_eq_left hne0]
          ecallI hext hl.inc_ok Δ lps k sname m5 F _ hm5 fun m6 hm6 => ?_
          ecallI hext hl.box_ok Δ lps k i m6 F _ hm6 fun biP m7 hm7 hbi => ?_
          ecallI hext hl.inc_ok Δ lps k pe m7 F _ hm7 fun m8 hm8 => ?_
          ecallI hext hl.mkProj_ok Δ lps k rt sname biP pe sn i.toNat peE m8 F _ hm8 hdSn hbi hdPe
            fun prRaw m9 hm9 hpr => ?_
          refine framedAdoptExpr hl hext hm9
            (fun ec m' hm' => hClean wr (false, 0#64, ec, ()) m' hm' fun hc => by cases hc)
            fun hpr0 => ?_
          ecallI hext hl.inst1_ok Δ lps k rt bodyP prRaw bodyE (.proj sn i.toNat peE) m9 F _ hm9
            hdBody (hpr hpr0) fun nxtRaw m10 hm10 hnxt => ?_
          refine framedAdoptExpr hl hext hm10 (fun ec m' hm' => by
            ecallI hext hl.dec_ok Δ lps k rt prRaw m' F _ hm' fun _ m'' hm'' =>
              hClean wr (false, 0#64, ec, ()) m'' hm'' fun hc => by cases hc) fun hnxt0 => ?_
          ecallI hext hl.dec_ok Δ lps k rt wr m10 F _ hm10 fun _ m11 hm11 => ?_
          ecallI hext hl.dec_ok Δ lps k rt prRaw m11 F _ hm11 fun _ m12 hm12 => ?_
          have htrNxt := hcast _ (trExprS_instantiate1_lam hmC.closed htrBody htrPE hprojT)
          exact ih (i + 1#64) nxtRaw nextV uB m12 (by omega) (by omega) hm12
            ⟨_, hnxt hnxt0, htrNxt⟩ hnextU (hi1 ▸ hpref')
        · rw [ite_eq_right hne0]
          have hbvr0 : bodyE.structLooseBVarRange = 0 := hlb0 (Decidable.of_not_not hne0)
          ecallI hext hl.inc_ok Δ lps k bodyP m5 F _ hm5 fun m6 hm6 => ?_
          ecallI hext hl.dec_ok Δ lps k rt wr m6 F _ hm6 fun _ m7 hm7 => ?_
          have htrNxt :=
            hcast _ (trExprS_noLooseBVar0_inst_eq hmC.closed hbvr0 htrBody htrPE hprojT)
          exact ih (i + 1#64) bodyP nextV uB m7 (by omega) (by omega) hm7
            ⟨bodyE, hdBody, htrNxt⟩ hnextU (hi1 ▸ hpref')
    · rw [ite_eq_right hltI]
      have hiEq : i.toNat = idx.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltI))
        omega
      refine framedWhnf hl hext hWhnf hm hdr hrU
        (fun ec m' hm' => hClean r (false, 0#64, ec, ()) m' hm' fun hc => by cases hc)
        (fun wr wr' m1 hm1 ⟨wrE, hdWr, htrWr⟩ hdeq => ?_)
      ecallI hext hl.dec_ok Δ lps k rt r m1 F _ hm1 fun _ m2 hm2 => ?_
      ecallI hext hl.tag_ok Δ lps k wr m2 F _ hm2 fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact framedFail hl hext hm3 fun ec m' hm' =>
          hClean wr (false, 0#64, ec, ()) m' hm' fun hc => by cases hc
      · rw [ite_eq_right hwt]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 (Decidable.of_not_not hwt) wrE hdWr
        cases htrWr with | @forallE _ _ _ _ _ dom' body' htrDom _ =>
        obtain ⟨hcurLt, s, projE, hdomS, hguard, hrec⟩ :=
          heP.hasProj_field_rec hwf hfindI hprojs hctors hfindC hcci hlsLen hlsWf hpLen
            hpeT heTyEq hpeel hpref hdeq
        have hfields := trProjFieldPrefix_to_fields hpref (.done hdeq hdomS hguard hrec)
        have htrProjIdx : TrProj env lkenv lps.length Δ.toVCtx sn idx.toNat pe' eTy projE dom' :=
          ⟨iv, cNm, cv, cci, ls', params', [], uTy, rFields, hfindI, hctors, hfindC, hcvInd,
            hcvNp, hiEq ▸ hcurLt, hcci, hlsLen, hlsWf, hpLen, by simp [hidx0],
            by simpa using heTyEq, hpeel, by simpa [hiEq] using hfields⟩
        ecallI hext hl.ctorGet_ok Δ lps k wr 1#32 m3 F _ hm3
          fun domP m4 hm4 _ _ _ _ _ _ _ hdp _ _ _ _ _ _ _ _ => ?_
        ecallI hext hl.inc_ok Δ lps k domP m4 F _ hm4 fun m5 hm5 => ?_
        exact hClean wr (true, domP, 0#32, ()) m5 hm5 fun _ =>
          ⟨domE, projE, dom', s, hdp rfl nm domE bodyE bi hdWr,
            .proj htrPe hpeT htrProjIdx htrDom, .proj htrPe hpeT htrProjIdx, htrDom,
            isRecProjApp_hasType hrec, hdomS⟩

private theorem inferProjParamsLoop_framed {env lkenv tc inv den Γext Γc}
    (hmC : TcInferCicMeta env lkenv den.expr) (heP : TcEnvProjMeta env lkenv)
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt e sname pe data nparams idx sn peE iv cNm cv cci ls' paramsE params' ptrs
      pe' eTy uTy}
    {F0 : Mem 64 → Prop} {cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop}
    (hWhnf : TcWhnfHypF env lkenv tc inv den Γc k Δ lps)
    (hClean : ∀ r res m', (inv Δ lps k ⋆ u64VecMem data nparams nparams ptrs ⋆ F0) m' →
      (res.1 = true → TcInferPost env lkenv lps den.expr Δ (.proj sn idx.toNat peE) res.2.1) →
      cleanR r res m')
    (hdSn : den.name sname sn) (hdPe : den.expr pe peE) (htrPe : TrExprS env lkenv lps Δ peE pe')
    (hpeT : env.HasType lps.length Δ.toVCtx pe' eTy)
    (hfindI : lkenv.find? sn = some (.inductInfo iv)) (hprojs : iv.hasProjections = true)
    (hctors : iv.ctors = [cNm]) (hidx0 : iv.numIndices = 0)
    (hfindC : lkenv.find? cNm = some (.ctorInfo cv)) (hcvInd : cv.induct = sn)
    (hcvNp : cv.numParams = iv.numParams) (hcci : env.constants (lkNameToVName cNm) = some cci)
    (hlsLen : ls'.length = cci.uvars) (hlsWf : ∀ l ∈ ls', l.WF lps.length)
    (hnpEq : nparams.toNat = params'.length) (hpLen : params'.length = iv.numParams)
    (hrelP : ListRel den.expr ptrs paramsE)
    (hrelT : ListRel (TrExprS env lkenv lps Δ) paramsE params')
    (heTyEq : env.IsDefEq lps.length Δ.toVCtx eTy
      (VExpr.apps (.const (lkNameToVName sn) ls') params') (.sort uTy)) :
    ∀ (n : Nat) (i r : BitVec 64) (r' : VExpr) (uR : VLevel) (m : Mem 64),
      nparams.toNat - i.toNat < n → i.toNat ≤ nparams.toNat →
      (inv Δ lps k ⋆ u64VecMem data nparams nparams ptrs ⋆ F0) m →
      denVOf env lkenv lps den.expr Δ r r' → env.HasType lps.length Δ.toVCtx r' (.sort uR) →
      TrProjPeelPrefix env lps.length Δ.toVCtx (cci.type.instL ls') (params'.take i.toNat) r' →
      leanTcInferProjParamsLoop Γc rt tc e sname pe data nparams idx cleanR n i r m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro i r r' uR m hlt hle hm hdr hrU hpeel
    dsimp only [leanTcInferProjParamsLoop]
    have hwf : env.CtxWF lps.length Δ.toVCtx := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp (sep_reassoc_r hm)
      exact hl.inv_ctx_wf Δ lps k m1 h1
    have hlenT : paramsE.length = params'.length := listRel_length hrelT
    have hlenP : ptrs.length = paramsE.length := listRel_length hrelP
    by_cases hltP : i.ult nparams = true
    · rw [ite_eq_left hltP]
      have hiLt : i.toNat < nparams.toNat := BitVec.ult_iff_toNat_lt.mp hltP
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := nparams.isLt; omega)]
      refine framedWhnf hl hext hWhnf (sep_reassoc_r hm) hdr hrU
        (fun ec m' hm' => hClean r (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
          fun hc => by cases hc)
        (fun wr wr' m1 hm1 ⟨wrE, hdWr, htrWr⟩ hdeq => ?_)
      ecallI hext hl.dec_ok Δ lps k rt r m1 _ _ hm1 fun _ m2 hm2 => ?_
      ecallI hext hl.tag_ok Δ lps k wr m2 _ _ hm2 fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact framedFail hl hext hm3 fun ec m' hm' =>
          hClean wr (false, 0#64, ec, ()) m' (sep_reassoc_l hm') fun hc => by cases hc
      · rw [ite_eq_right hwt]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 (Decidable.of_not_not hwt) wrE hdWr
        cases htrWr with | @forallE _ _ _ _ _ dom' body' _ htrBody =>
        have happU : env.HasType lps.length Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName sn) ls') params') (.sort uTy) :=
          heTyEq.symm.trans heTyEq
        have hpWT : env.HasType lps.length Δ.toVCtx (params'[i.toNat]'(by omega)) dom' :=
          heP.hasProj_param_wellTyped hwf hfindI hprojs hpLen happU hctors hfindC hcci hlsLen hlsWf
            i.toNat (by omega) r' dom' body' uR (trProjPeelPrefix_to_peelParams hpeel) hdeq
        obtain ⟨uD, uB, hdomU, hbodyU⟩ := hmC.forallE_inv hwf (hdeq.symm.trans hdeq)
        have hinstU : env.HasType lps.length Δ.toVCtx
            (body'.inst (params'[i.toNat]'(by omega)) 0) (.sort uB) := by
          have hb := VEnv.IsDefEq.beta hdomU hbodyU hpWT
          simpa [VEnv.HasType, VExpr.inst] using hb.symm.trans hb
        have hdPi : den.expr (ptrs[i.toNat]'(by omega)) (paramsE[i.toNat]'(by omega)) :=
          listRel_getElem hrelP (by omega) (by omega)
        have htrPi : TrExprS env lkenv lps Δ (paramsE[i.toNat]'(by omega))
            (params'[i.toNat]'(by omega)) := listRel_getElem hrelT (by omega) (by omega)
        ecallI hext hl.ctorGet_ok Δ lps k wr 2#32 m3 _ _ hm3
          fun bodyP m4 hm4 _ _ _ _ _ _ _ _ hbp _ _ _ _ _ _ _ => ?_
        refine u64VecMem_rd64 (sep_reassoc_l hm4) (by omega) ?_
        ecallI hext hl.inst1_ok Δ lps k rt bodyP ptrs[i.toNat] bodyE paramsE[i.toNat] m4 _ _ hm4
          (hbp rfl nm domE bodyE bi hdWr) hdPi fun nxtRaw m5 hm5 hnxt => ?_
        refine framedAdoptExpr hl hext hm5 (fun ec m' hm' =>
          hClean wr (false, 0#64, ec, ()) m' (sep_reassoc_l hm') fun hc => by cases hc)
          fun hnxt0 => ?_
        ecallI hext hl.dec_ok Δ lps k rt wr m5 _ _ hm5 fun _ m6 hm6 => ?_
        have hpeel' : TrProjPeelPrefix env lps.length Δ.toVCtx (cci.type.instL ls')
            (params'.take (i + 1#64).toNat) (body'.inst (params'[i.toNat]'(by omega)) 0) := by
          rw [hi1, List.take_succ_eq_append_getElem (by omega)]; exact .snoc hpeel hdeq hpWT
        exact ih (i + 1#64) nxtRaw (body'.inst (params'[i.toNat]'(by omega)) 0) uB m6
          (by omega) (by omega) (sep_reassoc_l hm6)
          ⟨_, hnxt hnxt0, trExprS_instantiate1_lam hmC.closed htrBody htrPi hpWT⟩ hinstU hpeel'
    · rw [ite_eq_right hltP]
      have hiEq : i.toNat = nparams.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltP))
        omega
      have htakeAll : params'.take i.toNat = params' := by
        rw [hiEq, hnpEq]; exact List.take_length
      rw [htakeAll] at hpeel
      exact ⟨idx.toNat + 1, inferProjFieldsLoop_framed hmC heP hl hext hWhnf
        (fun r' res m' hm' hok => hClean r' res m' (sep_reassoc_l hm') hok)
        hdSn hdPe htrPe hpeT hfindI hprojs hctors hidx0 hfindC hcvInd hcvNp hcci hlsLen hlsWf
        hpLen heTyEq (trProjPeelPrefix_to_peelParams hpeel) (idx.toNat + 1) 0#64 r r' uR m
        (by simp) (Nat.zero_le _) (sep_reassoc_r hm) hdr hrU .zero⟩

public section

/-- **Framed Proof #8 (`infer_proj_realizes`)**: walks `leanTcInferProjSpec`,
`leanTcInferProjAfterArgs` (including `WT27` `P1-03` lparams arity check),
`leanTcInferProjParamsLoop`, and `leanTcInferProjFieldsLoop` end-to-end! -/
theorem infer_proj_framed_of_lower {env lkenv tc inv den Γext}
    (hmC : TcInferCicMeta env lkenv den.expr) (heP : TcEnvProjMeta env lkenv)
    (hl : TcInferLowerExt env lkenv tc inv den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {k Δ lps rt e io sn idxN peE m Q} {F : Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hde : den.expr e (.proj sn idxN peE))
    (hpre : TcInferPre env lkenv lps Δ io (.proj sn idxN peE))
    (hInferCore : ∀ {e' io' eE' m' Q'} {F' : Mem 64 → Prop}, (inv Δ lps k ⋆ F') m' →
      den.expr e' eE' → TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err m'', (inv Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False))
    (hWhnf : TcWhnfHypF env lkenv tc inv den Γc k Δ lps)
    (hQ : ∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.proj sn idxN peE) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferProjSpec]
  refine framedTcStPool hl hm fun pool => ?_
  ecallI hext hl.ctorGet_ok Δ lps k e 0#32 m F _ hm
    fun sname m1 hm1 _ _ _ _ _ _ _ _ _ _ _ _ _ hsn _ _ => ?_
  have hdSn : den.name sname sn := hsn rfl sn idxN peE hde
  ecallI hext hl.ctorGet_ok Δ lps k e 1#32 m1 F _ hm1
    fun idxNat m2 hm2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hix _ => ?_
  have hdIdx : den.nat idxNat idxN := hix rfl sn idxN peE hde
  ecallI hext hl.ctorGet_ok Δ lps k e 2#32 m2 F _ hm2
    fun pe m3 hm3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpe => ?_
  have hdPe : den.expr pe peE := hpe rfl sn idxN peE hde
  have hprePe : TcInferPre env lkenv lps Δ io peE := fun hio => by
    obtain ⟨_, _, htrP, _⟩ := hpre hio
    cases htrP with | proj htrPe hpeT _ => exact ⟨_, _, htrPe, hpeT⟩
  refine cCall_intro (hInferCore hm3 hdPe hprePe fun ok0 ty0 err0 m4 hm4 hty0 => ?_)
  dsimp only
  by_cases hok0 : ok0 = false
  · rw [ite_eq_left hok0]; exact hQ false 0#64 err0 m4 hm4 fun hc => by cases hc
  · rw [ite_eq_right hok0]
    obtain ⟨ty0E, pe', ty0', uTy, hdTy0, _, htrPe, htrTy0, hpeT, hty0U⟩ :=
      hty0 (bool_ne_false hok0)
    refine framedWhnf hl hext hWhnf hm4 ⟨ty0E, hdTy0, htrTy0⟩ hty0U
      (fun ec m' hm' => by
        ecallI hext hl.dec_ok Δ lps k rt ty0 m' F _ hm' fun _ m'' hm'' =>
          hQ false 0#64 ec m'' hm'' fun hc => by cases hc)
      (fun type type' m5 hm5 ⟨typeE, hdType, htrType⟩ hdeqTy => ?_)
    ecallI hext hl.toProjIdx_ok Δ lps k idxNat idxN m5 F _ hm5 hdIdx fun idx m6 hm6 hidx => ?_
    dsimp only
    by_cases hbadIdx : idx = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hbadIdx]
      refine framedFail hl hext hm6 fun ec m7 hm7 => ?_
      ecallI hext hl.dec_ok Δ lps k rt type m7 F _ hm7 fun _ m8 hm8 => ?_
      ecallI hext hl.dec_ok Δ lps k rt ty0 m8 F _ hm8 fun _ m9 hm9 =>
        hQ false 0#64 ec m9 hm9 fun hc => by cases hc
    · rw [ite_eq_right hbadIdx]
      have hidxEq : idx.toNat = idxN := hidx hbadIdx
      refine framedCollectAppArgs hl hext hm6 hdType (fun m7 hm7 => ?_)
        (fun data sz ind ptrs hdE args m7 hm7 hsp hsz _ hdInd hrelP => ?_)
      · dsimp only [leanTcInferProjAfterArgs]; rw [ite_eq_left rfl]
        refine framedFail hl hext (sep_reassoc_r hm7) fun ec m8 hm8 => ?_
        ecallI hext hl.u64VecFree_ok Δ lps k rt 0#64 0#64 0#64 [] m8 F _ (sep_reassoc_l hm8)
          fun m9 hm9 => ?_
        ecallI hext hl.dec_ok Δ lps k rt type m9 F _ hm9 fun _ m10 hm10 => ?_
        ecallI hext hl.dec_ok Δ lps k rt ty0 m10 F _ hm10 fun _ m11 hm11 =>
          hQ false 0#64 ec m11 hm11 fun hc => by cases hc
      · dsimp only [leanTcInferProjAfterArgs]
        have hCleanA : ∀ res m', (inv Δ lps k ⋆ u64VecMem data sz sz ptrs ⋆ F) m' →
            (res.1 = true → TcInferPost env lkenv lps den.expr Δ (.proj sn idxN peE) res.2.1) →
            cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
              (cDec Γc rt type (cDec Γc rt ty0 (fun m'' => Q res m''))) m' :=
          fun ⟨ok, v, err, ⟨⟩⟩ m' hm' hok => by
            ecallI hext hl.u64VecFree_ok Δ lps k rt data sz sz ptrs m' F _ hm' fun m8 hm8 => ?_
            ecallI hext hl.dec_ok Δ lps k rt type m8 F _ hm8 fun _ m9 hm9 => ?_
            ecallI hext hl.dec_ok Δ lps k rt ty0 m9 F _ hm9 fun _ m10 hm10 =>
              hQ ok v err m10 hm10 hok
        have hInvProj : ∀ m', (inv Δ lps k ⋆ (u64VecMem data sz sz ptrs ⋆ F)) m' →
            mTcFail Γc tc 11#32 e 0#64 sname (fun ec =>
              cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                (cDec Γc rt type (cDec Γc rt ty0 (fun m'' => Q (false, 0#64, ec, ()) m'')))) m' :=
          fun m' hm' => framedFail hl hext hm' fun ec m8 hm8 =>
            hCleanA (false, 0#64, ec, ()) m8 (sep_reassoc_l hm8) fun hc => by cases hc
        by_cases hind0 : ind = 0#64
        · rw [ite_eq_left hind0]
          exact framedFail hl hext (sep_reassoc_r hm7) fun ec m8 hm8 =>
            hCleanA (false, 0#64, ec, ()) m8 (sep_reassoc_l hm8) fun hc => by cases hc
        · rw [ite_eq_right hind0]
          ecallI hext hl.tag_ok Δ lps k ind m7 _ _ (sep_reassoc_r hm7)
            fun it m8 hm8 _ _ _ hT4 _ _ _ => ?_
          dsimp only
          by_cases hit : it ≠ 4#32
          · rw [ite_eq_left hit]; exact hInvProj m8 hm8
          · rw [ite_eq_right hit]
            obtain ⟨indNmE, indLs, rfl⟩ := hT4 (Decidable.of_not_not hit) hdE hdInd
            ecallI hext hl.ctorGet_ok Δ lps k ind 0#32 m8 _ _ hm8
              fun indNm m9 hm9 _ hindNm _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
            have hdIndNm : den.name indNm indNmE := hindNm rfl indNmE indLs hdInd
            refine framedNameEq hl hext hm9 hdIndNm hdSn fun eqN m10 hm10 heqN => ?_
            by_cases heqF : eqN = false
            · rw [ite_eq_left heqF]; exact hInvProj m10 hm10
            · rw [ite_eq_right heqF]
              have hnmEq : indNmE = sn := heqN (bool_ne_false heqF)
              subst indNmE
              refine framedTcFindCinfo hl hext hm10 hdIndNm fun iInfo m11 hm11 hiInfo => ?_
              dsimp only
              by_cases hi0 : iInfo = 0#64
              · rw [ite_eq_left hi0]
                exact framedFail hl hext hm11 fun ec m' hm' =>
                  hCleanA (false, 0#64, ec, ()) m' (sep_reassoc_l hm') fun hc => by cases hc
              · rw [ite_eq_right hi0]
                obtain ⟨iCinfo, hdICi, hfindI⟩ := hiInfo hi0
                ecallI hext hl.cinfoIsInduct_ok Δ lps k iInfo iCinfo m11 _ _ hm11 hdICi
                  fun isi m12 hm12 hisi => ?_
                dsimp only
                by_cases hisi0 : isi = 0#32
                · rw [ite_eq_left hisi0]; exact hInvProj m12 hm12
                · rw [ite_eq_right hisi0]
                  obtain ⟨iv, rfl⟩ := hisi hisi0
                  ecallI hext hl.cinfoVal_ok Δ lps k iInfo m12 _ _ hm12
                    fun iVal m13 hm13 hiVal => ?_
                  have hdIv : hl.denIndVal iVal iv := hiVal iv hdICi
                  ecallI hext hl.indHasProjs_ok Δ lps k iVal iv m13 _ _ hm13 hdIv
                    fun hp m14 hm14 hhp => ?_
                  dsimp only
                  by_cases hhp0 : hp = 0#32
                  · rw [ite_eq_left hhp0]; exact hInvProj m14 hm14
                  · rw [ite_eq_right hhp0]
                    have hprojs : iv.hasProjections = true := hhp hhp0
                    obtain ⟨cNm, cv, cci, hctors, hidx0, hfindC, hcvInd, hcvNp, hcci, htrCv⟩ :=
                      heP.hasProj_wf hfindI hprojs
                    ecallI hext hl.indNparams_ok Δ lps k iVal iv m14 _ _ hm14 hdIv
                      fun npRaw m15 hm15 hnp => ?_
                    dsimp only
                    by_cases htag : (npRaw &&& 1#64) = 0#64
                    · rw [ite_eq_left htag]; exact hInvProj m15 hm15
                    · rw [ite_eq_right htag]
                      have hnpVal : (npRaw >>> 1#64).toNat = iv.numParams := hnp htag
                      by_cases hszNe : sz ≠ npRaw >>> 1#64
                      · rw [ite_eq_left hszNe]; exact hInvProj m15 hm15
                      · rw [ite_eq_right hszNe]
                        have hszEqNp : sz = npRaw >>> 1#64 := Decidable.of_not_not hszNe
                        ecallI hext hl.indCtors_ok Δ lps k iVal iv m15 _ _ hm15 hdIv
                          fun ctors m16 hm16 hdCtors => ?_
                        dsimp only
                        by_cases hctBad : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
                        · rw [ite_eq_left hctBad]; exact hInvProj m16 hm16
                        · rw [ite_eq_right hctBad]
                          rw [hctors] at hdCtors
                          ecallI hext hl.listHead_ok Δ lps k ctors m16 _ _ hm16
                            fun ctorNm m17 hm17 _ hhdC => ?_
                          have hdCtorNm : den.name ctorNm cNm := hhdC cNm [] hdCtors
                          refine framedTcFindCinfo hl hext hm17 hdCtorNm
                            fun cInfo m18 hm18 hcInfo => ?_
                          dsimp only
                          by_cases hc0 : cInfo = 0#64
                          · rw [ite_eq_left hc0]
                            exact framedFail hl hext hm18 fun ec m' hm' =>
                              hCleanA (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
                                fun hc => by cases hc
                          · rw [ite_eq_right hc0]
                            obtain ⟨cCinfo, hdCCi, hfindC'⟩ := hcInfo hc0
                            rw [hfindC] at hfindC'; injection hfindC' with hcEq; subst hcEq
                            ecallI hext hl.cinfoLparams_ok Δ lps k cInfo (.ctorInfo cv) m18 _ _ hm18
                              hdCCi fun clp m19 hm19 hdClp => ?_
                            ecallI hext hl.listLen_ok Δ lps k clp m19 _ _ hm19
                              fun nclp m20 hm20 hnclp _ => ?_
                            ecallI hext hl.ctorGet_ok Δ lps k ind 1#32 m20 _ _ hm20
                              fun indLvls1 m21 hm21 _ _ hls1 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                            have hdLs1 : hl.denLvls indLvls1 indLs := hls1 rfl sn indLs hdInd
                            ecallI hext hl.listLen_ok Δ lps k indLvls1 m21 _ _ hm21
                              fun nil m22 hm22 _ hnil => ?_
                            dsimp only
                            by_cases hlpNe : nclp ≠ nil
                            · rw [ite_eq_left hlpNe]; exact hInvProj m22 hm22
                            · rw [ite_eq_right hlpNe]
                              have hlpLen : indLs.length = cv.toConstantVal.levelParams.length := by
                                have heq : nclp = nil := Decidable.of_not_not hlpNe
                                rw [← hnil indLs hdLs1, ← heq, hnclp _ hdClp]; rfl
                              ecallI hext hl.cinfoType_ok Δ lps k cInfo (.ctorInfo cv) m22 _ _ hm22
                                hdCCi fun cTy m23 hm23 hdCTy => ?_
                              ecallI hext hl.cinfoLparams_ok Δ lps k cInfo (.ctorInfo cv) m23 _ _
                                hm23 hdCCi fun clp2 m24 hm24 hdClp2 => ?_
                              ecallI hext hl.ctorGet_ok Δ lps k ind 1#32 m24 _ _ hm24
                                fun indLvls2 m25 hm25 _ _ hls2 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                              have hdLs2 : hl.denLvls indLvls2 indLs := hls2 rfl sn indLs hdInd
                              ecallI hext hl.instLParams_ok Δ lps k rt pool cTy clp2 indLvls2
                                cv.toConstantVal.type cv.toConstantVal.levelParams indLs m25 _ _
                                hm25 hdCTy hdClp2 hdLs2 fun rRaw m26 hm26 hrRaw => ?_
                              refine framedAdoptExpr hl hext hm26 (fun ec m' hm' =>
                                hCleanA (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
                                  fun hc => by cases hc) fun hr0 => ?_
                              rw [hsp] at htrType
                              obtain ⟨hd', params', htrHd, hrelT, htyEq'⟩ :=
                                trExprS_lkApps_iff.mp htrType
                              cases htrHd with | const hls' =>
                              rename_i ls'
                              rw [htyEq'] at hdeqTy
                              obtain ⟨_, hcciUv, htrCvTy, uCv, hcvTyT⟩ := htrCv
                              have ⟨hls'Len, hls'Wf⟩ := lkLevelsToVLevels_wf hls'
                              have hlsUvars : ls'.length = cci.uvars :=
                                hls'Len.trans (hlpLen.trans hcciUv.symm)
                              have htrRaw : TrExprS env lkenv lps Δ
                                  (lkExprInstantiateLParamsRaw cv.toConstantVal.type
                                    cv.toConstantVal.levelParams indLs) (cci.type.instL ls') :=
                                trExprS_instantiateLParamsRaw hlpLen hls'
                                  (heP.const_proj_instL hlpLen hls') htrCvTy
                              have hleEquiv := lkExpr_instantiateLParamsPure_levelEquiv_raw hlpLen
                                hls' (trExprS_levelsValid htrCvTy)
                              have hdRaw : den.expr rRaw (lkExprInstantiateLParamsRaw
                                  cv.toConstantVal.type cv.toConstantVal.levelParams indLs) := by
                                obtain ⟨m26a, _, _, _, h26a, _⟩ := sep_iff.mp hm26
                                exact hl.den_levelEquiv Δ lps k m26a rRaw _ _ h26a (hrRaw hr0)
                                  hleEquiv
                              have hcciSort : env.HasType lps.length Δ.toVCtx (cci.type.instL ls')
                                  (.sort (uCv.inst ls')) := by
                                simpa [VEnv.HasType, VExpr.instL] using
                                  vEnv_isDefEq_append_tail (Γtail := Δ.toVCtx) (hcvTyT.instL hls'Wf)
                              have hlenT : args.length = params'.length := listRel_length hrelT
                              have hpLen : params'.length = iv.numParams := by
                                rw [← hlenT, ← hsz, hszEqNp, hnpVal]
                              have hnpParams : (npRaw >>> 1#64).toNat = params'.length := by omega
                              have hm26L : (inv Δ lps k ⋆
                                  u64VecMem data (npRaw >>> 1#64) (npRaw >>> 1#64) ptrs ⋆ F) m26 :=
                                hszEqNp ▸ sep_reassoc_l hm26
                              refine ⟨(npRaw >>> 1#64).toNat + 1,
                                inferProjParamsLoop_framed hmC heP hl hext hWhnf
                                  (fun r' res m' hm' hok => by
                                    ecallI hext hl.dec_ok Δ lps k rt r' m' _ _ (sep_reassoc_r hm')
                                      fun _ m'' hm'' =>
                                        hCleanA res m'' (hszEqNp.symm ▸ sep_reassoc_l hm'')
                                          (fun h => hidxEq ▸ hok h))
                                  hdSn hdPe htrPe hpeT hfindI hprojs hctors hidx0 hfindC hcvInd
                                  hcvNp hcci hlsUvars hls'Wf hnpParams hpLen hrelP hrelT hdeqTy
                                  ((npRaw >>> 1#64).toNat + 1) 0#64 rRaw (cci.type.instL ls')
                                  (uCv.inst ls') m26 (by simp) (Nat.zero_le _) hm26L
                                  ⟨_, hdRaw, htrRaw⟩ hcciSort (by simpa using TrProjPeelPrefix.nil)⟩

/-! ## 3. Master `8/8` Framed Theorem (`tcLowerDeepInferFramed_of_lower`) -/

/-- **Master `8/8` Framed `Infer` + `instantiate1` Theorem**: discharges ALL `8` fields of
`TcLowerDeepInferFramed` (`infer_const`, `infer_lambda`, `infer_pi`, `infer_app_io`, `infer_let`,
`infer_proj`, `inst1_app`, `inst1_let`) from `TcInferCicMeta` + `TcEnvProjMeta` +
`TcInferLowerExt`! -/
theorem tcLowerDeepInferFramed_of_lower {env lkenv tc inv den Γext}
    (hmC : TcInferCicMeta env lkenv den.expr) (heP : TcEnvProjMeta env lkenv)
    (hl : TcInferLowerExt env lkenv tc inv den Γext) :
    TcLowerDeepInferFramed env lkenv tc inv den Γext where
  infer_const_realizes  := infer_const_realizes_of_lower heP hl
  infer_lambda_realizes := infer_lambda_framed_of_lower hmC hl
  infer_pi_realizes     := infer_pi_framed_of_lower hmC hl
  infer_app_io_realizes := infer_app_io_framed_of_lower hmC hl
  infer_let_realizes    := infer_let_framed_of_lower hl
  infer_proj_realizes   := infer_proj_framed_of_lower hmC heP hl
  inst1_app_sound       := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    inst1_app_sound_of_lower hmC hl
  inst1_let_sound       := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    inst1_let_sound_of_lower hmC hl

/-! ## 4. Formal Unframed-Callee Obstruction & Verbatim `TcLowerDeepInferPart` Assembly -/

/-- **Candid Obstruction Theorem (`tcLowerDeepInv_unframed_vec_obstruction`)**:
In read-only `EngineWpFullCic2.TcLowerDeepInv`, cyclic callee hypotheses (`hWhnf`, `hInferCore`,
`hEnsureSort`, `hEnsurePi`, `hIsDefEq`) only preserve unframed `inv Δ' lps k m' → inv Δ' lps k m''`
with NO separation-logic frame `F`. Thus an adversarial valid `Γc` for `lk_tc_whnf` may return a
pre-allocation memory `m0` (satisfying `inv Δ lps k m0` with `m0[data]? = none`), making the
immediate post-`whnf` stack-buffer read `mRd64 (data + 0#64)` in `leanTcInferProjParamsLoop`
provably uninhabited (`False`)! This proves mathematically why `TcLowerDeepInferFramed` is
strictly necessary for all `5` `ScopedObjVec`/`ScopedU64Vec` loop proofs. -/
theorem tcLowerDeepInv_unframed_vec_obstruction
    {env lkenv tc inv den} {k Δ lps} {data : BitVec 64} {m0 : Mem 64}
    (hm0 : inv Δ lps k m0) (habsent : m0[data]? = none) :
    let Γadv : Env := fun nm _ bs _ _ Q' _ =>
      if nm = "lk_tc_whnf" then
        if h : bs = [i64] then (h ▸ Q') (0#64, ()) m0 else False
      else False
    TcWhnfHyp env lkenv tc inv den Γadv k Δ lps ∧
    (∀ (cont : BitVec 64 → Mem 64 → Prop), ¬ mRd64 (data + 0#64) cont m0) := by
  refine ⟨fun _ _ _ hQ => ?_, fun cont ⟨v, R, hcell, _⟩ => ?_⟩
  · simp only [↓reduceIte, ↓reduceDIte]; exact hQ 0#64 m0 hm0 fun h0 => (h0 rfl).elim
  · rw [BitVec.add_zero] at hcell
    obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hcell
    have hmem : data ∈ m1 := by
      have h1' : m1 = (scalarToBytes i64 v).At data := h1.symm
      rw [h1', mem_At_iff, scalarToBytes_length]
      exact ⟨0, by decide, by simp⟩
    have hnm2 : data ∉ m2 := fun h2 =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd data)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem, h2⟩)
    have hget : m0[data]? = some (m1[data]'hmem) := by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hnm2, Std.ExtHashMap.getElem?_eq_some_getElem hmem]; rfl
    rw [habsent] at hget; cases hget

/-- Explicit framing + top-level closedness bridge lifting `TcLowerDeepInferFramed` to exact
verbatim `TcLowerDeepInferPart` for the `5` cyclic loop fields (while `infer_const_realizes`,
`inst1_app_sound`, and `inst1_let_sound` require ZERO bridge assumptions!). -/
structure TcInferUnframedVecBridge (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) : Prop where
  bvr_zero_of_den : ∀ {e eE}, den.expr e eE → eE.structLooseBVarRange = 0
  frame_inferCore : ∀ {Γc : Env} {k lps rt},
    TcInferCoreHyp env lkenv tc inv den Γc k lps rt →
    TcInferCoreHypF env lkenv tc inv den Γc k lps rt
  frame_inferCore_same : ∀ {Γc : Env} {k Δ lps rt},
    (∀ {e' io' eE' m'} {Q' : Post tExpE}, inv Δ lps k m' → den.expr e' eE' →
      TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {e' io' eE' m'} {Q' : Post tExpE} {F' : Mem 64 → Prop}, (inv Δ lps k ⋆ F') m' →
      den.expr e' eE' → TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err m'', (inv Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q' (fun _ _ _ _ => False))
  frame_inferCore_io : ∀ {Γc : Env} {k Δ lps rt},
    (∀ {e' eE' m'} {Q' : Post tExpE}, inv Δ lps k m' → den.expr e' eE' →
      TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {e' eE' m'} {Q' : Post tExpE} {F' : Mem 64 → Prop}, (inv Δ lps k ⋆ F') m' →
      den.expr e' eE' → TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err m'', (inv Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q' (fun _ _ _ _ => False))
  frame_ensureSort : ∀ {Γc : Env} {k lps},
    TcEnsureSortHyp env lkenv tc inv den Γc k lps →
    TcEnsureSortHypF env lkenv tc inv den Γc k lps
  frame_ensurePi : ∀ {Γc : Env} {k Δ lps},
    TcEnsurePiHyp env lkenv tc inv den Γc k Δ lps →
    TcEnsurePiHypF env lkenv tc inv den Γc k Δ lps
  frame_isDefEq : ∀ {Γc : Env} {k lps},
    TcIsDefEqHyp env lkenv tc inv den Γc k lps →
    TcIsDefEqHypF env lkenv tc inv den Γc k lps
  frame_whnf : ∀ {Γc : Env} {k Δ lps},
    TcWhnfHyp env lkenv tc inv den Γc k Δ lps →
    TcWhnfHypF env lkenv tc inv den Γc k Δ lps

/-- **Verbatim `TcLowerDeepInferPart` Constructor**: discharges `infer_const_realizes`,
`inst1_app_sound`, and `inst1_let_sound` directly at `F := emp` with ZERO bridge assumptions,
and lifts all `5` framed loop proofs via `TcInferUnframedVecBridge`! -/
theorem tcLowerDeepInferPart_of_lower {env lkenv tc inv den Γext}
    (hmC : TcInferCicMeta env lkenv den.expr) (heP : TcEnvProjMeta env lkenv)
    (hl : TcInferLowerExt env lkenv tc inv den Γext)
    (hbr : TcInferUnframedVecBridge env lkenv tc inv den) :
    TcLowerDeepInferPart env lkenv tc inv den Γext := by
  have hf := tcLowerDeepInferFramed_of_lower hmC heP hl
  refine
    { infer_const_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _} hm hd hpre hQ =>
        hf.infer_const_realizes hext (F := emp) (by rwa [sep_emp]) hd hpre
          fun ok r err m' hm' => hQ ok r err m' (by rwa [sep_emp] at hm')
      infer_lambda_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _} hm hd hpre hIC hES hQ =>
        hf.infer_lambda_realizes hext (F := emp) (by rwa [sep_emp]) hd (hbr.bvr_zero_of_den hd) hpre
          (hbr.frame_inferCore hIC) (hbr.frame_ensureSort hES)
          fun ok r err m' hm' => hQ ok r err m' (by rwa [sep_emp] at hm')
      infer_pi_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _} hm hd hpre hIC hES hQ =>
        hf.infer_pi_realizes hext (F := emp) (by rwa [sep_emp]) hd (hbr.bvr_zero_of_den hd) hpre
          (hbr.frame_inferCore hIC) (hbr.frame_ensureSort hES)
          fun ok r err m' hm' => hQ ok r err m' (by rwa [sep_emp] at hm')
      infer_app_io_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _} hm hd hpre hIC hEP hQ =>
        hf.infer_app_io_realizes hext (F := emp) (by rwa [sep_emp]) hd hpre
          (hbr.frame_inferCore_io hIC) (hbr.frame_ensurePi hEP)
          fun ok r err m' hm' => hQ ok r err m' (by rwa [sep_emp] at hm')
      infer_let_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _ _} hm hd hpre hIC hES hDE hQ =>
        hf.infer_let_realizes hext (F := emp) (by rwa [sep_emp]) hd (hbr.bvr_zero_of_den hd) hpre
          (hbr.frame_inferCore hIC) (hbr.frame_ensureSort hES) (hbr.frame_isDefEq hDE)
          fun ok r err m' hm' => hQ ok r err m' (by rwa [sep_emp] at hm')
      infer_proj_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _} hm hd hpre hIC hW hQ =>
        hf.infer_proj_realizes hext (F := emp) (by rwa [sep_emp]) hd hpre
          (hbr.frame_inferCore_same hIC) (hbr.frame_whnf hW)
          fun ok r err m' hm' => hQ ok r err m' (by rwa [sep_emp] at hm')
      inst1_app_sound := fun Δ lps k rt fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m Q
          hm hfb harg hpi hf' ha' hfT haT hconv hQ =>
        hf.inst1_app_sound Δ lps k rt fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m Q emp
          (by rwa [sep_emp]) hfb harg hpi hf' ha' hfT haT hconv
          fun res m' hm' => hQ res m' (by rwa [sep_emp] at hm')
      inst1_let_sound := fun Δ lps k rt lb lv nm ty val body nd e' A m Q hm hlb hlv hlet heT hQ =>
        hf.inst1_let_sound Δ lps k rt lb lv nm ty val body nd e' A m Q emp
          (by rwa [sep_emp]) hlb hlv hlet heT
          fun res m' hm' => hQ res m' (by rwa [sep_emp] at hm') }

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_app_io_framed_of_lower
#assert_std3 infer_proj_framed_of_lower
#assert_std3 tcLowerDeepInferFramed_of_lower
#assert_std3 tcLowerDeepInv_unframed_vec_obstruction
#assert_std3 TcInferUnframedVecBridge
#assert_std3 tcLowerDeepInferPart_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp

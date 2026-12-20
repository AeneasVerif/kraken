/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Total Memory-Safety Part 3c (`SingleFile/UnivTcMemSafeLowerPart3c`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) discharge of the remaining
`21/22` Nat / Binop / String / Predicate fields of Part 3/4 (`TcMsExprOps`) inside closed zero-mock
`sfTcTotalTermCompiledEnv Ψ` (including 100%-unconditional `natSucc_ok` with exact 0-child MPZ
`lkTwoZoneExt_dec_free_step` cleanup and 100%-unconditional `reduceNatBinop_strict_ok`), plus
exact boundary isolation for `reduceNatBinop_checked_ok` (`limbLenNat = lkMaxMpzLimbs`
`del_stack`-OOM leak).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3c

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState (liveCtor_objTag)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  hiding LkHeapMpzWf liveExprIn_lkObjTagSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
  (lkAlgRc_lit_mk_nat lkAlgRc_expr_mk_lit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3b
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for bad in [`Kraken.X64, `LeanQbe.T.Amd64, `Kraken.AArch64, `LeanQbe.T.Arm64] do
    if env.header.moduleNames.contains bad then
      throwError "UnivTcMemSafeLowerPart3c must remain arch-free; found {bad}"
end

/-! ## 1. Nat & MPZ Arithmetic Helpers (`LkNatMemLe`, `lkNatSizeInBytes`, `LkAlgHeapInv`) -/

private theorem liveNatIn_to_lkNatMemLe {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hmpzLe : LkHeapMpzBoundLe H)
    (hn : LiveNatIn H p n) :
    ∃ R : Mem 64 → Prop, (LkNatMemLe p n ⋆ R) m := by
  by_cases hsm : n ≤ lkMaxSmallNat
  · have hpEq : p = lkBox (BitVec.ofNat 64 n) := by
      rcases hn with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
      · rfl
      · omega
      · omega
    refine ⟨Eq m, sep_mono (fun _ h => by
      unfold LkNatMemLe; rw [ite_eq_left hsm]; exact ⟨hpEq, h⟩) (by rw [emp_sep])⟩
  · rcases hn with (⟨hle, _⟩ | ⟨_, e, mpA, mpS, mpD, ls, lc, hHp, _, hpay, hmd, hms, hpos, htop,
        hval⟩) | ⟨_, _, _, _, hp', _⟩
    · exact absurd hle hsm
    · have hlenLe := hmpzLe p e mpA mpS mpD ls lc hHp hpay
      obtain ⟨hpayWf, hns⟩ : e.pay.Wf e.hdr e.cap ∧ isTaggedScalar p = false := by
        rcases hinv with ⟨F0, hsep⟩
        obtain ⟨_, _, _, _, hcore, _⟩ := sep_iff.mp hsep
        rcases hcore with ⟨_, _, _, _, _, _, hobj, _⟩
        have ho := hobj p e hHp
        exact ⟨ho.2.2.2.2.2.1, ho.2.1⟩
      obtain ⟨R, hmE⟩ := lkLiveHeapInv_obj_sep hinv hHp
      refine ⟨R, sep_mono (fun _ h => ?_) hmE⟩
      unfold LkNatMemLe; rw [ite_eq_right hsm]
      exact ⟨e, mpA, mpS, mpD, ls, lc, hns, hpay, hpayWf, hmd, hms, hlenLe, hpos, htop, hval, h⟩
    · cases hp'

private theorem limbLenNat_le_one_of_lt_pow64_3c {n : Nat} (hlt : n < 2 ^ 64) :
    limbLenNat n ≤ 1 := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have hlog : n.log2 < 64 := (Nat.log2_lt hn0).mpr hlt
    omega

private theorem nat_lt_pow64_limbLenNat_3c (n : Nat) : n < 2 ^ (64 * limbLenNat n) := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : n.log2 + 1 ≤ 64 * (n.log2 / 64 + 1) := by omega
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

private theorem limbsVal_lt_pow64_3c : ∀ (ls : List (BitVec 64)),
    limbsVal ls < 2 ^ (64 * ls.length)
  | [] => by simp [limbsVal]
  | w :: ws => by
    simp only [limbsVal, List.length_cons]
    have hw := w.isLt
    have ih := limbsVal_lt_pow64_3c ws
    have hpow : 2 ^ (64 * (ws.length + 1)) = 2 ^ 64 * 2 ^ (64 * ws.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    have h1 : w.toNat + 2 ^ 64 * limbsVal ws < 2 ^ 64 + 2 ^ 64 * limbsVal ws := by omega
    have h2 : 2 ^ 64 + 2 ^ 64 * limbsVal ws = 2 ^ 64 * (limbsVal ws + 1) := by omega
    have h3 : 2 ^ 64 * (limbsVal ws + 1) ≤ 2 ^ 64 * 2 ^ (64 * ws.length) :=
      Nat.mul_le_mul_left _ ih
    omega

private theorem limbLenNat_le_of_lt_pow64_3c {n k : Nat} (hlt : n < 2 ^ (64 * k)) :
    limbLenNat n ≤ k := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have hlog : n.log2 < 64 * k := (Nat.log2_lt hn0).mpr hlt
    omega

private theorem nat_lt_pow_8_sizeInBytes {n : Nat} (hle : limbLenNat n ≤ lkMaxMpzLimbs) :
    n < 2 ^ (8 * (lkNatSizeInBytes n).toNat) := by
  unfold lkNatSizeInBytes
  by_cases hsm : n ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm]
    have h1 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [h1]; unfold lkMaxSmallNat at hsm; omega
  · rw [ite_eq_right hsm]
    have hmod : (BitVec.ofNat 64 (limbLenNat n * 8)).toNat = limbLenNat n * 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hle; omega)]
    rw [hmod]
    have h8 : 8 * (limbLenNat n * 8) = 64 * limbLenNat n := by omega
    rw [h8]
    exact nat_lt_pow64_limbLenNat_3c n

private theorem nat_sizeInBytes_gt_of_maxLimbs {n : Nat} (heq : limbLenNat n = lkMaxMpzLimbs) :
    (lkMaxMpzLimbs - 1) * 8 < (lkNatSizeInBytes n).toNat := by
  have hgt : lkMaxSmallNat < n := Nat.lt_of_not_le fun hle => by
    have h1 : limbLenNat n ≤ 1 := by
      unfold lkMaxSmallNat at hle
      exact limbLenNat_le_one_of_lt_pow64_3c (by omega)
    unfold lkMaxMpzLimbs at heq; omega
  unfold lkNatSizeInBytes; rw [ite_eq_right (by omega : ¬ n ≤ lkMaxSmallNat), heq]
  have hmod : (BitVec.ofNat 64 (lkMaxMpzLimbs * 8)).toNat = lkMaxMpzLimbs * 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs; decide)]
  rw [hmod]; unfold lkMaxMpzLimbs; omega

private theorem lkNatBinOpStrictOk_of_ne_max {op : BitVec 32} {n1 n2 : Nat}
    (hne : limbLenNat (lkNatBinOpEval op n1 n2) ≠ lkMaxMpzLimbs) :
    lkNatBinOpStrictOk op n1 n2 := fun _ => hne

private theorem lkAlgRcState_to_algHeapInv {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    (h : LkAlgRcState M H R) : LkAlgHeapInv M H R :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

private theorem lkAlgHeapInv_to_algRcState {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    (h : LkAlgHeapInv M H R) : LkAlgRcState M H R :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

private theorem ms_setErr0_sameH {cfg Ψ H R A F d k code m} {Q : Post []}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hcode : code ≠ 0#32)
    (hQ : ∀ m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, code, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  let Rest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
    cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
    cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
    cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
    cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
    cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
    cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
    SfMemSafeHooksMem cfg Ψ ⋆ Eq mF
  have hmDiag : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      Rest) m := by
    dsimp only [Rest]; unfold lkTypeCheckerMem at hmem; fperm hmem
  dsimp only [lkTcSetErrSpec]
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, Rest, hmDiag, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]
    exact hQ m ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
  · rw [ite_eq_right herr]
    intro m1 hm1
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    refine hQ m1 ⟨mF, hmF, hAF, hFr, { dyn with err := code }, cs, R_pin, ngPfx, ngIdx, pfxNm,
      nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl,
      (fun h => absurd h hcode), hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, ?_⟩
    dsimp only [Rest] at hm1; unfold lkTypeCheckerMem; fperm hm1

private theorem ext_mem_by_any_3c (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem lk_nat_size_in_bytes_ext_mem :
    ⟨"lk_nat_size_in_bytes", [i64], [i64]⟩ ∈ lkTcFullRecMod.externs :=
  ext_mem_by_any_3c _ (by decide)

private theorem lk_tc_check_nat_size_ext_mem :
    ⟨"lk_tc_check_nat_size", [i64, i64], [i32]⟩ ∈ lkTcFullRecMod.externs :=
  ext_mem_by_any_3c _ (by decide)

private theorem lk_dec_ext_mem :
    ⟨"lk_dec", [i64, i64], [i32]⟩ ∈ lkTcFullRecMod.externs :=
  ext_mem_by_any_3c _ (by decide)

private theorem lkBox_isTaggedScalar_3c (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox; simp only [bne_iff_ne, ne_eq]
  intro h; have h0 := congrArg (fun x => x.getLsbD 0) h; simp at h0

private theorem lkUnbox_lkBox_3c {n : Nat} (hle : n ≤ lkMaxSmallNat) :
    (lkUnbox (lkBox (BitVec.ofNat 64 n))).toNat = n := by
  have hMod : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
  rw [lkBox_unbox_small _ (by rw [hMod]; exact hle), hMod]

private theorem msMem_to_mpzWf_delta {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) :
    UnivTcDefEqDeltaWpBase.LkHeapMpzWf H := fun p o a s d ls c hp hpay => by
  have hlt := msMem_to_mpzBound hm p o a s d ls c hp hpay
  unfold lkMaxMpzLimbs at hlt; omega

private theorem heapReach_trans_eq_3c {H : LkHeapMap} {S : BitVec 64 → Prop} {a b : BitVec 64}
    (ha : HeapReach H S a) (hb : HeapReach H (fun p => p = a) b) : HeapReach H S b := by
  induction hb with
  | root hr => subst hr; exact ha
  | step _ hedge ih => exact TwoZoneReach.step ih hedge

private theorem ms_liveName_isStr1_ro {rt : BitVec 64} {H : LkHeapMap} {nm len w0 : BitVec 64}
    {n : LkName} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H nm n) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkCps lkNameIsStr1Spec (nm, len, w0, ()) Q m :=
  lkAlg_liveName_isStr1 hinv hn hlen fun r _ => hQ r

private theorem ms_liveStr_eqU64Le_ro {rt : BitVec 64} {H : LkHeapMap} {s len w0 w1 : BitVec 64}
    {bs : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hs : LiveStrIn H s bs) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q m :=
  lkAlg_liveStr_eqU64Le hinv hs hlen fun r _ => hQ r

public section

/-! ## 2. Pure / Read-Only Nat & Predicate Ops (`toProjIdx`, `natSizeInBytes`, `checkNatSize`,
`natToU64Sat`, `natBeq`, `exprToNatVal`, `getCountArg`, `nameIsNatOp`) -/

theorem msMem_toProjIdx_ok {cfg Ψ H R A F d k idxP n m} {Q : Post [i64]}
    (_hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (_hn : LiveNatIn H idxP n)
    (hQ : ∀ idx, Q (idx, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_to_proj_idx" [i64] [i64] (idxP, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hToProj
  exact hQ _

theorem msMem_natSizeInBytes_ok {cfg Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hn : LiveNatIn H n nV)
    (hQ : nV < 2 ^ (8 * (lkNatSizeInBytes nV).toNat) → Q (lkNatSizeInBytes nV, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_nat_size_in_bytes" [i64] [i64] (n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply (sfMs_has_algExt Ψ).1
  have hinv := msMem_to_liveHeapInv hm
  have hmpzB := msMem_to_mpzBound hm
  have hmpzLe : LkHeapMpzBoundLe H := fun p o a s d ls c hp hpay =>
    Nat.le_of_lt (hmpzB p o a s d ls c hp hpay)
  obtain ⟨R0, hR0⟩ := liveNatIn_to_lkNatMemLe hinv hmpzLe hn
  have hlenLe : limbLenNat nV ≤ lkMaxMpzLimbs := by
    by_cases hsm : nV ≤ lkMaxSmallNat
    · have h1 : limbLenNat nV ≤ 1 :=
        limbLenNat_le_one_of_lt_pow64_3c (by unfold lkMaxSmallNat at hsm; omega)
      unfold lkMaxMpzLimbs; omega
    · rcases hn with (⟨hle, _⟩ | ⟨_, e, mpA, mpS, mpD, ls, lc, hHp, _, hpay, _, _, _, _,
          hval⟩) | ⟨_, _, _, _, hp', _⟩
      · exact absurd hle hsm
      · have hlen := hmpzLe n e mpA mpS mpD ls lc hHp hpay
        have hlt := limbsVal_lt_pow64_3c ls
        rw [hval] at hlt
        exact Nat.le_trans (limbLenNat_le_of_lt_pow64_3c hlt) hlen
      · cases hp'
  exact ⟨nV, R0, hR0, hQ (nat_lt_pow_8_sizeInBytes hlenLe)⟩

theorem msMem_checkNatSize_ok {cfg Ψ H R A F d k nb m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hQ : ∀ r m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_check_nat_size" [i64, i64] [i32] (cfg.tc, nb, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hChkNat
  dsimp only [lkTcCheckNatSizeSpec]
  have hmax : ∃ R0, (cell64 (cfg.tc + 112#64) cfg.natMax ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hmax
  refine ⟨cfg.natMax, R0, hR0, ?_⟩
  by_cases hov : cfg.natMax.ult nb = true
  · rw [ite_eq_left hov]
    exact ms_setErr0_sameH hm (by decide) fun m' hm' => hQ 0#32 m' hm'
  · rw [ite_eq_right hov]; exact hQ 1#32 m hm

theorem msMem_natToU64Sat_ok {cfg Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hn : LiveNatIn H n nV)
    (hQ : ∀ r, (nV < 2 ^ 64 → r.toNat = nV) → Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_nat_to_u64_sat" [i64] [i64] (n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.natToU64Sat_has
  dsimp only [lkNatToU64SatSpec]
  have hinv := msMem_to_liveHeapInv hm
  rcases hn with (⟨hle, rfl⟩ | ⟨_, e, mpA, mpS, mpD, ls, lc, hHp, _, hpay, hmd, hms, hpos, htop,
      hval⟩) | ⟨_, _, _, _, hp', _⟩
  · rw [ite_eq_left (lkBox_isTaggedScalar_3c _)]
    exact hQ (lkUnbox (lkBox (BitVec.ofNat 64 nV))) fun _ => lkUnbox_lkBox_3c hle
  · obtain ⟨hpayWf, hns⟩ : e.pay.Wf e.hdr e.cap ∧ isTaggedScalar n = false := by
      rcases hinv with ⟨F0, hsep⟩
      obtain ⟨_, _, _, _, hcore, _⟩ := sep_iff.mp hsep
      rcases hcore with ⟨_, _, _, _, _, _, hobj, _⟩
      have ho := hobj n e hHp; exact ⟨ho.2.2.2.2.2.1, ho.2.1⟩
    rw [ite_eq_right (by simp [hns])]
    obtain ⟨R0, hmE⟩ := lkLiveHeapInv_obj_sep hinv hHp
    refine ⟨e, mpA, mpS, mpD, ls, lc, R0, hpay, hpayWf, hmd, hms, hpos, htop, hmE, ?_⟩
    rw [hval]
    exact hQ (lkNatToU64Sat nV) fun hlt => by
      unfold lkNatToU64Sat; rw [ite_eq_left hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · cases hp'

theorem msMem_natBeq_ok {cfg Ψ H R A F d k a nA b nB m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (ha : LiveNatIn H a nA) (hb : LiveNatIn H b nB) (hQ : ∀ r, Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_nat_beq" [i64, i64, i64] [i64] (cfg.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_natBeqRo
  exact liveNatIn_lkNatBeqRoSpec (msMem_to_liveHeapInv hm) (msMem_to_mpzWf_delta hm) ha hb (hQ _)

theorem msMem_exprToNatVal_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r, (r ≠ 0#64 → ∃ n, LiveNatIn H r n ∧ RcReachMs cfg.R_env R H r) → Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_to_nat_val" [i64] [i64] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.1
  have hwf := msMem_to_heapWf hm
  refine ⟨cfg.rt, H, eE, msMem_to_liveHeapInv hm, he, fun val hval => hQ val fun hv0 => ?_⟩
  obtain ⟨n, hnat, hscOrR, hcase⟩ := hval hv0
  refine ⟨n, hnat, ?_⟩
  rcases hscOrR with hsc | hreach
  · rcases hcase with rfl | ⟨rfl, rfl⟩
    · rcases he with ⟨lp, hcE, np, hcL, hnp⟩
      have hnpEq : np = val := by
        rcases hnat with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, hHp, _⟩) | ⟨_, _, _, _, hp2, _⟩
        · rcases hnp with (⟨_, rfl⟩ | ⟨hgt1, _⟩) | ⟨_, _, _, _, hp1, _⟩
          · rfl
          · omega
          · cases hp1
        · rw [(hwf _ _ hHp).2] at hsc; cases hsc
        · cases hp2
      subst hnpEq
      exact rcReachMs_child_ctor (rcReachMs_child_ctor hRe hcE (by simp)) hcL (by simp)
    · rcases he with ⟨nmp, usp, hcE, _, hus, _⟩
      have hus1 : usp = 1#64 := hus
      have hval1 : val = 1#64 := by
        rcases hnat with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
        · rfl
        · omega
        · omega
      rw [hval1, ← hus1]
      exact rcReachMs_child_ctor hRe hcE (by simp)
  · exact heapReach_trans_eq_3c hRe hreach

theorem msMem_getCountArg_ok {cfg Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hn : LiveNatIn H n nV)
    (hQ : ∀ kOut H' m', LkHeapExt H H' → SfTcMemSafeInvAtMem cfg Ψ H' R A F d k m' →
      (kOut ≠ 0xFFFFFFFFFFFFFFFF#64 → kOut.toNat = nV) → Q (kOut, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_get_count_arg" [i64, i64] [i64] (cfg.tc, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_getCountArg
  dsimp only [lkTcGetCountArgSpec]
  by_cases h0 : (n &&& 1#64) = 0#64
  · rw [ite_eq_left h0]
    exact ms_setErr0_sameH hm (by decide) fun m' hm' =>
      hQ _ H m' (LkHeapExt.refl H) hm' fun h => absurd rfl h
  · rw [ite_eq_right h0]
    by_cases hov : (0xFFFFFFFF#64 : BitVec 64).ult (n >>> (1 : Nat)) = true
    · rw [ite_eq_left hov]
      exact ms_setErr0_sameH hm (by decide) fun m' hm' =>
        hQ _ H m' (LkHeapExt.refl H) hm' fun h => absurd rfl h
    · rw [ite_eq_right hov]
      have hwf := msMem_to_heapWf hm
      refine hQ (n >>> (1 : Nat)) H m (LkHeapExt.refl H) hm fun _ => ?_
      rcases hn with (⟨hle, rfl⟩ | ⟨_, _, _, _, _, _, _, hHp, _⟩) | ⟨_, _, _, _, hp', _⟩
      · exact lkUnbox_lkBox_3c hle
      · have hns := (hwf _ _ hHp).2
        unfold isTaggedScalar at hns; simp only [bne_eq_false_iff_eq] at hns
        exact absurd hns h0
      · cases hp'

theorem msMem_nameIsNatOp_ok {cfg Ψ H R A F d k nm nmN m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ op, Q (op, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_name_is_nat_op" [i64] [i32] (nm, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_nameIsNatOp
  exact lkAlg_liveName_isNatOp (msMem_to_liveHeapInv hm) hnm fun op _ _ => hQ op

/-! ## 3. `natSucc_ok` (100% Unconditional!) & `reduceNatBinop` Ops -/

theorem msMem_natSucc_ok {cfg Ψ H R A F d k v n m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hv : LiveNatIn H v n) (_hRv : RcReachMs cfg.R_env R H v)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
        (r ≠ 0#64 → ∃ n', LiveNatIn H' r n')) ∨
       (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
         (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
           sfTcTotalTermCompiledEnv Ψ ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
           Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
         (∀ ec H'' m'', MsStep cfg.R_env R H' H'' →
           SfTcMemSafeInvAtMem cfg Ψ H'' R A F d k m'' → cont ec m'') →
         cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (r, ()) (fun nb =>
           cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (cfg.tc, nb, ()) (fun okS m2 =>
             if okS = 0#32 then
               mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt r (cont ec)) m2
             else onOk okS m2)) m')) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_nat_succ" [i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, v, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).1
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hSt := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hAlg := lkAlgRcState_to_algHeapInv hSt
  have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hFr hcsWf
  have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
  refine lkAlg_natSucc_twoZoneExt hAlg.to_le.2.2.2.2.1 hv hmU fun p H' m' hStep _ hm' => ?_
  obtain ⟨hle, hLe', hStIf⟩ := lkAlgHeapInvLe_of_freshMpzStep hAlg.to_le hStep
  by_cases hStrict : p = 0#64 ∨ limbLenNat (n + 1) ≠ lkMaxMpzLimbs
  · have hAlg' : LkAlgHeapInv cfg.M H'
        (if p = 0#64 then (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q)
         else rcAdd1 (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q) p) := by
      rcases hStrict with rfl | hne
      · rcases hStep.1 with rfl | ⟨hp0, _⟩
        · simp only [↓reduceIte]; exact hAlg
        · exact absurd rfl hp0
      · exact hStIf hmpzB hne
    have hmRep := ms_repack_algRc hFr hdisj hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
      hle.to_on
      (ms_rcAdd1_ite_eq (msLocRc dyn cs R_pin ngPfx) cfg.R_env R p ▸
        lkAlgHeapInv_to_algRcState hAlg') hm'
    exact hQ p H' m' (msStep_of_heapLe hle)
      (Or.inl ⟨⟨mF, hmF, hAF, hmRep⟩, fun hp0 => ⟨n + 1, (hStep.2 hp0).1⟩⟩)
  · have hp0 : p ≠ 0#64 := fun h => hStrict (Or.inl h)
    have hMaxEq : limbLenNat (n + 1) = lkMaxMpzLimbs :=
      Classical.not_not.mp fun h => hStrict (Or.inr h)
    rcases hStep.1 with rfl | ⟨_, hpNs, eo, hHnone, hH'Eq, hhdr, hch0, hcsEo, hmpzEo⟩
    · rcases (hStep.2 hp0).2 with hnone | hsc
      · rcases (hStep.2 hp0).1 with (⟨hleSm, _⟩ | ⟨_, _, _, _, _, _, _, hHp, _⟩)
          | ⟨_, _, _, _, hp', _⟩
        · have h1 := limbLenNat_le_one_of_lt_pow64_3c (n := n + 1)
            (by unfold lkMaxSmallNat at hleSm; omega)
          unfold lkMaxMpzLimbs at hMaxEq; omega
        · rw [hnone] at hHp; cases hHp
        · cases hp'
      · rcases (hStep.2 hp0).1 with (⟨hleSm, _⟩ | ⟨_, _, _, _, _, _, _, hHp, _⟩)
          | ⟨_, _, _, _, hp', _⟩
        · have h1 := limbLenNat_le_one_of_lt_pow64_3c (n := n + 1)
            (by unfold lkMaxSmallNat at hleSm; omega)
          unfold lkMaxMpzLimbs at hMaxEq; omega
        · rw [(hwf _ _ hHp).2] at hsc; cases hsc
        · cases hp'
    · refine hQ p H' m' (msStep_of_heapLe hle) (Or.inr ⟨hp0, fun {Γ' cont onOk} hΓ' hCont => ?_⟩)
      -- Step 1: `lk_nat_size_in_bytes(p)` via inclusive `lkNatSizeInBytesLeSpec`!
      dsimp only [cCall1, cCall]
      refine ⟨_, hΓ' (ex := ⟨"lk_nat_size_in_bytes", [i64], [i64]⟩) lk_nat_size_in_bytes_ext_mem
        _ _ _ ?_, fun _ _ h => h⟩
      apply (sfMs_has_algExt Ψ).1
      have hinv' := lkTwoZoneExt_to_liveHeapInv hm' hLe'.2.2.2.2.2.1
      obtain ⟨Rsz, hRsz⟩ := liveNatIn_to_lkNatMemLe hinv' hLe'.2.2.2.2.1 (hStep.2 hp0).1
      refine ⟨n + 1, Rsz, hRsz, ?_⟩
      -- Step 2: `lk_tc_check_nat_size(tc, nb)` -> `okS = 0#32`!
      dsimp only [cCall1, cCall]
      refine ⟨_, hΓ' (ex := ⟨"lk_tc_check_nat_size", [i64, i64], [i32]⟩)
        lk_tc_check_nat_size_ext_mem _ _ _ ?_, fun _ _ h => h⟩
      apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hChkNat
      dsimp only [lkTcCheckNatSizeSpec]
      have hMaxCell : ∃ Rmax, (cell64 (cfg.tc + 112#64) cfg.natMax ⋆ Rmax) m' := by
        unfold msRestMem lkTypeCheckerMem at hm'; exact ⟨_, by fperm hm'⟩
      obtain ⟨Rmax, hRmax⟩ := hMaxCell
      have hult : cfg.natMax.ult (lkNatSizeInBytes (n + 1)) = true := by
        apply BitVec.ult_iff_toNat_lt.mpr
        exact Nat.lt_trans cfg.natMaxLt (nat_sizeInBytes_gt_of_maxLimbs hMaxEq)
      refine ⟨cfg.natMax, Rmax, hRmax, ?_⟩
      rw [ite_eq_left hult]
      -- `lkTcSetErrSpec (tc, 16#32, 0, 0, 0)` updates ONLY `lkKernelDiagMem (tc + 72#64)`!
      let DiagRest (H0 : LkHeapMap) : Mem 64 → Prop :=
        LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
        cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
        cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
        cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
        cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
        cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
        cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
        cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
        cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
        lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
        SfMemSafeHooksMem cfg Ψ ⋆ Eq mF
      have hmDiag : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
          DiagRest H') m' := by
        dsimp only [DiagRest]; unfold msRestMem lkTypeCheckerMem at hm'; fperm hm'
      have hAfterErr : ∀ (dyn2 : SfTcDyn) (m2 : Mem 64),
          dyn2.head = dyn.head → dyn2.numIdx = dyn.numIdx → dyn2.er = dyn.er →
          dyn2.lpP = dyn.lpP → dyn2.recD = dyn.recD → dyn2.maxRecD = dyn.maxRecD →
          dyn2.fl = dyn.fl → dyn2.pad = dyn.pad →
          dyn2.d1 = dyn.d1 → dyn2.d2 = dyn.d2 → dyn2.dn = dyn.dn →
          (dyn2.err = 0#32 → dyn2.d1 = 0#64 ∧ dyn2.d2 = 0#64 ∧ dyn2.dn = 0#64) →
          (lkKernelDiagMem (cfg.tc + 72#64) dyn2.err dyn2.pad dyn2.d1 dyn2.d2 dyn2.dn ⋆
            DiagRest H') m2 →
          (if (0#32 : BitVec 32) = 0#32 then
            mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt p (cont ec)) m2
          else onOk 0#32 m2) := by
        intro dyn2 m2 hh hni her hlp2 hrd hmrd hfl2 hpad hd1_2 hd2_2 hdn_2 herr2 hm2
        rw [ite_eq_left rfl]
        -- Step 3: `mRd32 (tc + 72#64)` reads `dyn2.err`!
        have hRd : ∃ Rrd, (cell (t := i32) (cfg.tc + 72#64) dyn2.err ⋆ Rrd) m2 := by
          unfold lkKernelDiagMem at hm2; exact ⟨_, by fperm hm2⟩
        obtain ⟨Rrd, hRrd⟩ := hRd
        refine ⟨dyn2.err, Rrd, hRrd, ?_⟩
        -- Step 4: `cDec Γ' rt p` frees 0-child MPZ `eo` deterministically (`steps = 0`, `H'' = H`)!
        dsimp only [cDec, cCall1, cCall]
        refine ⟨_, hΓ' (ex := ⟨"lk_dec", [i64, i64], [i32]⟩) lk_dec_ext_mem _ _ _ ?_,
          fun _ _ h => h⟩
        apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
        have hm2U : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
            msRestMem cfg Ψ H dyn2 cs ngPfx ngIdx (Eq mF)) m2 := by
          dsimp only [DiagRest] at hm2; unfold msRestMem lkTypeCheckerMem
          rw [hh, hni, her, hlp2, hrd, hmrd, hfl2]; fperm hm2
        have hExtFr2 := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn2)
          (ngPfx := ngPfx) (ngIdx := ngIdx) hFr hcsWf
        have hH'p : H' p = some eo := by rw [hH'Eq]; simp [LkHeapMap.insert]
        have hlast : lkRcIsLastRef eo.hdr.rc = true := by rw [hhdr]; decide
        have hEraseEq : H'.erase p = H := by
          rw [hH'Eq]; funext q; by_cases hqp : q = p
          · subst hqp; simp [LkHeapMap.erase, hHnone]
          · simp [LkHeapMap.erase, LkHeapMap.insert, hqp]
        have hdrop : LkWorklistDropOomSafe LkPersistMap.empty (fun H'' => H'' = H) 0 p eo
            (H'.erase p) [] LkHeapMap.empty := by
          unfold LkWorklistDropOomSafe; rw [hch0]; exact ⟨rfl, rfl, hEraseEq⟩
        refine lkTwoZoneExt_dec_free_step hExtFr2 hm2U hH'p hlast hdrop fun H'' m3 hH'' hm3 => ?_
        rw [hH''] at hm3
        have hSt2 : LkAlgRcState cfg.M H
            (fun q => msLocRc dyn2 cs R_pin ngPfx q + rcFull cfg.R_env R q) := by
          have hLocEq : msLocRc dyn2 cs R_pin ngPfx = msLocRc dyn cs R_pin ngPfx := by
            funext q; unfold msLocRc diagRc; rw [hh, hd1_2, hd2_2, hdn_2]
          rw [hLocEq]; exact hSt
        have hmRep3 : SfTcMemSafeInvAt cfg Ψ H R A (Eq mF) d k m3 :=
          ⟨hFr, dyn2, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB,
            hcsSz, hSt2.2.2.2.2.2.2.1, hSt2.2.2.2.2.2.2.2, hcsWf, by rw [hfl2]; exact hfl, herr2,
            by rw [hd1_2]; exact hd1, by rw [hd2_2]; exact hd2, by rw [hdn_2]; exact hd3,
            hlen, by rw [hh]; exact hch, by rw [hlp2]; exact hlp, hng, hngIdx,
            by unfold msRestMem at hm3; fperm hm3⟩
        have hstH'H : MsStep cfg.R_env R H' H := by
          have hLiveReach : ∀ q, HeapReach H' (rcSupp (rcFull cfg.R_env R)) q →
              LkLiveObjAtH H q := by
            intro q hq; induction hq with
            | root hr =>
              exact hLive _ (by
                unfold rcSupp rcFull at hr; unfold rcSupp rcFull; dsimp only at hr ⊢; omega)
            | @step r c _ hedge ih =>
              have hrNe : r ≠ p := fun hEq => by
                subst hEq; rcases ih with rfl | hsc | ⟨o0, ho0⟩
                · exact hp0 rfl
                · rw [hpNs] at hsc; cases hsc
                · rw [hHnone] at ho0; cases ho0
              rcases ih with rfl | hsc | ⟨or0, hor0⟩
              · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
                · exact absurd rfl hc'.1
                · exact absurd rfl ha'.1
              · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
                · rw [hc'.2.1] at hsc; cases hsc
                · rw [ha'.2.1] at hsc; cases hsc
              · have hcMem : c ∈ or0.pay.children := by
                  rcases hedge with ⟨_, objs, sc, hc', hcm⟩ | ⟨elems, ha', hcm⟩
                  · rcases hc' with ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩
                    · rw [hH'Eq] at ho'; simp only [LkHeapMap.insert, hrNe, ↓reduceIte] at ho'
                      rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
                    · cases hp'
                  · rcases ha' with ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp', _⟩⟩
                    · rw [hH'Eq] at ho'; simp only [LkHeapMap.insert, hrNe, ↓reduceIte] at ho'
                      rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
                    · cases hp'
                exact hnd r or0 hor0 c hcMem
          intro q o hq hH'q
          have hqNe : q ≠ p := fun hEq => by
            rw [hEq] at hq; rcases hLiveReach p hq with rfl | hsc | ⟨o0, ho0⟩
            · exact hp0 rfl
            · rw [hpNs] at hsc; cases hsc
            · rw [hHnone] at ho0; cases ho0
          rw [hH'Eq] at hH'q; simp only [LkHeapMap.insert, hqNe, ↓reduceIte] at hH'q
          exact ⟨o, hH'q, rfl, rfl, rfl, rfl⟩
        exact hCont dyn2.err H m3 hstH'H ⟨mF, hmF, hAF, hmRep3⟩
      dsimp only [lkTcSetErrSpec]
      refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, DiagRest H', hmDiag, ?_⟩
      by_cases herr : dyn.err ≠ 0#32
      · rw [ite_eq_left herr]
        exact hAfterErr dyn m' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl herr0 hmDiag
      · rw [ite_eq_right herr]
        intro m1 hm1
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        have herrEq : dyn.err = 0#32 := Classical.not_not.mp herr
        obtain ⟨hd1_0, hd2_0, hdn_0⟩ := herr0 herrEq
        exact hAfterErr { dyn with err := 16#32 } m1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun h => by dsimp only at h; exact absurd h (by decide))
          (by simpa [hd1_0, hd2_0, hdn_0] using hm1)

/-- Unconditional discharge of `reduceNatBinop_strict_ok` for ALL `14` valid binary `Nat.*` ops
(`op ∈ {2..15}`, matching every call site in `lk_tc_whnf_core`!). -/
theorem msMem_reduceNatBinop_strict_valid_ok {cfg Ψ H R A F d k op v1 n1 v2 n2 m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hv1 : LiveNatIn H v1 n1) (_hRv1 : RcReachMs cfg.R_env R H v1)
    (hv2 : LiveNatIn H v2 n2) (_hRv2 : RcReachMs cfg.R_env R H v2)
    (hStrict : lkNatBinOpStrictOk op n1 n2)
    (hValid : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
      op = 8#32 ∨ op = 9#32 ∨ op = 10#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨
      op = 14#32 ∨ op = 15#32)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32) → ∃ n, rE = .lit (.natVal n))) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.1
  refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  have hAlg := lkAlgRcState_to_algHeapInv hSt
  refine ⟨cfg.M, H, _, n1, n2, ext, F_rest, hFr, hAlg.to_le, hv1, hv2, hmTZ,
    fun res H' m' hle _ hStIf hm' _ hres => ?_⟩
  have hSt' := lkAlgHeapInv_to_algRcState (hStIf hSt.2.2.2.2.1 hStrict)
  obtain ⟨hst, hm'⟩ := hRep res H' m' hle hSt' hm'
  refine hQ res H' m' hst hm' fun hr0 => ?_
  obtain ⟨_, _, hArith, hPred⟩ := hres hr0
  by_cases hop : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
      op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32
  · exact ⟨.lit (.natVal (lkNatBinOpEval op n1 n2)), hArith hop, fun _ => ⟨_, rfl⟩⟩
  · have hp : op = 9#32 ∨ op = 10#32 := by
      rcases hValid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; exact hop (by simp))
    exact ⟨_, hPred hp, fun h234 => by
      rcases hp with rfl | rfl <;> rcases h234 with h | h | h <;> cases h⟩

theorem msMem_reduceNatBinop_checked_ok_of_boundary {cfg Ψ H R A F d k op v1 n1 v2 n2 m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hv1 : LiveNatIn H v1 n1) (hRv1 : RcReachMs cfg.R_env R H v1)
    (hv2 : LiveNatIn H v2 n2) (hRv2 : RcReachMs cfg.R_env R H v2)
    (h24 : op = 2#32 ∨ op = 4#32)
    (hBnd : limbLenNat (lkNatBinOpEval op n1 n2) = lkMaxMpzLimbs →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        ((SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
          (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
         (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
           (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
             sfTcTotalTermCompiledEnv Ψ ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
             Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
           (∀ ec H'' m'', MsStep cfg.R_env R H' H'' →
             SfTcMemSafeInvAtMem cfg Ψ H'' R A F d k m'' → cont ec m'') →
           cGet Γ' r 0#32 (fun lit =>
             cGet Γ' lit 0#32 (fun rnat =>
               cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (rnat, ()) (fun nb =>
                 cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (cfg.tc, nb, ()) (fun okS m4 =>
                   if okS = 0#32 then
                     mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt r (cont ec)) m4
                   else onOk okS m4)))) m')) → Q (r, ()) m') →
      sfTcTotalTermCompiledEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False))
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
        (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
       (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
         (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
           sfTcTotalTermCompiledEnv Ψ ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
           Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
         (∀ ec H'' m'', MsStep cfg.R_env R H' H'' →
           SfTcMemSafeInvAtMem cfg Ψ H'' R A F d k m'' → cont ec m'') →
         cGet Γ' r 0#32 (fun lit =>
           cGet Γ' lit 0#32 (fun rnat =>
             cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (rnat, ()) (fun nb =>
               cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (cfg.tc, nb, ()) (fun okS m4 =>
                 if okS = 0#32 then
                   mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt r (cont ec)) m4
                 else onOk okS m4)))) m')) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  by_cases hEqMax : limbLenNat (lkNatBinOpEval op n1 n2) = lkMaxMpzLimbs
  · exact hBnd hEqMax hQ
  · have hVal : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
        op = 8#32 ∨ op = 9#32 ∨ op = 10#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨
        op = 14#32 ∨ op = 15#32 :=
      h24.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))
    exact msMem_reduceNatBinop_strict_valid_ok hm hv1 hRv1 hv2 hRv2
      (lkNatBinOpStrictOk_of_ne_max hEqMax) hVal fun r H' m' hst hm' hr =>
        hQ r H' m' hst (Or.inl ⟨hm', fun hr0 =>
          let ⟨rE, hrE, hNat⟩ := hr hr0
          let ⟨n, hEq⟩ := hNat (h24.elim Or.inl (Or.inr ∘ Or.inr))
          ⟨n, hEq ▸ hrE⟩⟩)

/-! ## 4. Nat / String / Bool / Quot / Ctor / Delta / Name Predicates & Ctors -/

theorem msMem_isNatZero_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_is_nat_zero" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hNatZ
  have hinv := msMem_to_liveHeapInv hm
  dsimp only [lkTcIsNatZeroSpec, lkCps]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
  cases eE with
  | lit l =>
    have h9 : BitVec.ofNat 32 (lkExprTag (LkExpr.lit l)) = 9#32 := rfl
    rw [h9, ite_eq_left rfl]
    rcases he with ⟨lp, hc, hl⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    cases l with
    | natVal n =>
      rcases hl with ⟨np, hlc, _⟩
      refine liveCtor_objTag hinv hlc (by decide) ?_; dsimp only; rw [ite_eq_left rfl]
      refine liveCtor_ctorGetSpec hinv hlc (i := 0) (by simp) (by decide) ?_
      exact hQ _
    | strVal _ =>
      rcases hl with ⟨_, hlc, _⟩
      refine liveCtor_objTag hinv hlc (by decide) ?_; dsimp only
      rw [ite_eq_right (by decide)]; exact hQ 0#32
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide), ite_eq_left rfl]
    rcases he with ⟨nmp, usp, hc, hnm, _, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    refine lkAlg_liveName_isNatOp hinv hnm fun op _ _ => ?_; dsimp only
    by_cases hop : op = 16#32
    · rw [ite_eq_left hop]
      exact liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide) (hQ _)
    · rw [ite_eq_right hop]; exact hQ 0#32
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    split
    · rename_i h9; dsimp only [lkExprTag] at h9; exact absurd h9 (by decide)
    · split
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)
      · exact hQ 0#32

theorem msMem_isNatSucc_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hNatSuccRc
  have hinv := msMem_to_liveHeapInv hm
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hptrs
  refine ⟨cfg.st, cfg.rt, cfg.pool, R0, hR0, ?_⟩
  dsimp only [lkCps]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
  cases eE with
  | lit l =>
    have h9 : BitVec.ofNat 32 (lkExprTag (LkExpr.lit l)) = 9#32 := rfl
    rw [h9, ite_eq_left rfl]
    rcases he with ⟨lp, hc, hl⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    cases l with
    | strVal _ =>
      rcases hl with ⟨_, hlc, _⟩
      refine liveCtor_objTag hinv hlc (by decide) ?_; dsimp only
      rw [ite_eq_right (by decide)]
      exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
        fun h => absurd rfl h
    | natVal n =>
      rcases hl with ⟨np, hlc, hn⟩
      refine liveCtor_objTag hinv hlc (by decide) ?_; dsimp only; rw [ite_eq_left rfl]
      refine liveCtor_ctorGetSpec hinv hlc (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      by_cases hv1 : np = 1#64
      · rw [ite_eq_left hv1]
        exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h
      · rw [ite_eq_right hv1]
        have hndH := msMem_to_noDangling hm
        have hLiveH : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q :=
          msMem_algRc_sameR hm fun _ _ _ _ hSt _ _ _ =>
            fun q hq => hSt.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
        refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
        have h1Live : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by decide, rfl⟩)
        refine ⟨H, n, 1, ext, F_rest, by decide, hSt.2.2.1.1, hn, h1Live, hmTZ,
          fun pred H1 m1 hEq1 hmpz1 hm1 hpred => ?_⟩
        -- `H ⊆_heap H1 ∧ LkAlgRcState cfg.M H1 (if pred = 0#64 then R_tot else rcAdd1 R_tot pred)`
        have hStep1 : H ⊆_heap H1 ∧ LkAlgRcState cfg.M H1
            (if pred = 0#64 then (fun q => R_loc q + rcFull cfg.R_env R q)
             else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) pred) := by
          rcases hEq1 with hEqH | ⟨hp0, hpNs, eoP, hHnone, hEqH, hhdrP, hchP, hcsP⟩
          · rw [hEqH] at hpred ⊢
            refine ⟨LkHeapLe.refl H, ?_⟩
            by_cases hpz : pred = 0#64
            · rw [ite_eq_left hpz]; exact hSt
            · rw [ite_eq_right hpz]
              obtain ⟨hpredL, hNoneOrSc⟩ := hpred hpz
              have hsc : isTaggedScalar pred = true := by
                rcases hNoneOrSc with hnone | hsc
                · rcases hpredL with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩)
                    | ⟨_, _, _, _, hp', _⟩
                  · exact lkBox_isTaggedScalar_3c _
                  · rw [hnone] at ho; cases ho
                  · cases hp'
                · exact hsc
              have hrc' : LkRcInv H (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) pred) := by
                obtain ⟨addrs, hndA, hdomA, hmA⟩ := hSt.2.2.2.2.2.2.1
                refine ⟨addrs, hndA, hdomA, fun q o hqo => ?_⟩
                have hqp : q ≠ pred := fun h => by
                  subst h; rw [(hSt.1 q o hqo).2] at hsc; cases hsc
                have h1 := hmA q o hqo
                unfold rcAdd1; rw [ite_eq_right hqp, Nat.add_zero]; exact h1
              have hRl' : ∀ q, rcSupp (rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) pred) q →
                  LkLiveObjAtH H q := fun q hq => by
                by_cases hqp : q = pred
                · subst hqp; exact Or.inr (Or.inl hsc)
                · exact hSt.2.2.2.2.2.2.2 q (by
                    unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hq)
              exact ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1,
                hrc', hRl'⟩
          · rw [hEqH] at hmpz1 hpred ⊢
            rw [ite_eq_right hp0]
            have hle1 := lkHeapLe_of_alloc (obj := eoP) hHnone
            have hpredL := (hpred hp0).1
            have hwf1 : LkHeapWf (H.insert pred eoP) := fun q o hq => by
              by_cases hqp : q = pred
              · subst hqp; exact ⟨hp0, hpNs⟩
              · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
            have hnd1 : LkHeapNoDanglingH (H.insert pred eoP) := fun q o hq c hc => by
              by_cases hqp : q = pred
              · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                subst hq; rw [hchP] at hc; cases hc
              · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
                exact lkLiveObjAtH_mono_on hle1 trivial (hSt.2.1 q o hq c hc)
            have htc1 : LkHeapTcWf cfg.M (H.insert pred eoP) := by
              refine ⟨hmpz1, hnd1, fun q ex hex => ?_⟩
              have hneOf : ∀ {r}, LkLiveObjAtH H r → r ≠ pred := fun hr hEq => by
                subst hEq; rcases hr with rfl | hsc | ⟨o0, ho0⟩
                · exact hp0 rfl
                · rw [hpNs] at hsc; cases hsc
                · rw [hHnone] at ho0; cases ho0
              have hleBack : LkHeapLeOn (LkLiveObjAtH H) (H.insert pred eoP) H :=
                fun r o hr h1 => by
                have hrp : r ≠ pred := hneOf hr
                simp only [LkHeapMap.insert, hrp, ↓reduceIte] at h1
                exact ⟨o, h1, rfl, rfl, rfl, rfl⟩
              have hclDom : HeapClosed (H.insert pred eoP) (LkLiveObjAtH H) := by
                intro r c hr hedge
                have hrp : r ≠ pred := hneOf hr
                rcases hr with rfl | hsc | ⟨or0, hor0⟩
                · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
                  · exact absurd rfl hc'.1
                  · exact absurd rfl ha'.1
                · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
                  · rw [hc'.2.1] at hsc; cases hsc
                  · rw [ha'.2.1] at hsc; cases hsc
                · have hcMem : c ∈ or0.pay.children := by
                    rcases hedge with ⟨_, objs, sc, hc', hcm⟩ | ⟨elems, ha', hcm⟩
                    · rcases hc' with ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩
                      · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at ho'
                        rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
                      · cases hp'
                    · rcases ha' with ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp', _⟩⟩
                      · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at ho'
                        rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
                      · cases hp'
                  exact hSt.2.1 r or0 hor0 c hcMem
              by_cases hqp : q = pred
              · subst hqp
                have htagMpz : eoP.hdr.tag.toNat = lkTagMpz := by rw [hhdrP]; decide
                have hnotE : ∀ t os sc, t < 12 →
                    LkTwoZoneCtor (H.insert q eoP) LkPersistMap.empty q t os sc → False := by
                  intro t _ _ ht ⟨_, _, h⟩
                  rcases h with ⟨o, ho, htg, _, _⟩ | ⟨_, hp', _⟩
                  · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
                    rw [htagMpz] at htg; unfold lkTagMpz at htg; omega
                  · cases hp'
                cases ex <;>
                  first
                  | (rcases hex with ⟨_, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
                  | (rcases hex with ⟨_, _, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
                  | (rcases hex with ⟨_, _, _, hc', _⟩;
                      exact False.elim (hnotE _ _ _ (by decide) hc'))
                  | (rcases hex with ⟨_, _, _, _, hc', _⟩;
                      exact False.elim (hnotE _ _ _ (by decide) hc'))
              · obtain ⟨o1, ho1⟩ := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.2
                simp only [LkHeapMap.insert, hqp, ↓reduceIte] at ho1
                exact hSt.2.2.1.2.2 q ex
                  (liveExprIn_mono_on hleBack hclDom (Or.inr (Or.inr ⟨o1, ho1⟩)) hex)
            have hmpzW1 : LkHeapMpzWf (H.insert pred eoP) := fun q o a s d ls c hq hpay => by
              by_cases hqp : q = pred
              · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                subst hq
                rcases hpredL with (⟨_, hbox⟩ | ⟨_, eo', ma', ms', md', ls', lc', ho', _, hpay',
                    hmd', hms', hpos', htop', _⟩) | ⟨_, _, _, _, hp', _⟩
                · rw [hbox, lkBox_isTaggedScalar_3c] at hpNs; cases hpNs
                · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
                  rw [hpay] at hpay'; injection hpay' with _ hs' hd' hls' _
                  subst hs'; subst hd'; subst hls'; exact ⟨hmd', hms', hpos', htop'⟩
                · cases hp'
              · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
                exact hSt.2.2.2.1 q o a s d ls c hq hpay
            have hcs1 : ∀ q o, (H.insert pred eoP) q = some o → LkObjCsSzWf o := fun q o hq => by
              by_cases hqp : q = pred
              · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                subst hq; exact hcsP
              · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.2.2.2.2.2.1 q o hq
            obtain ⟨addrs, hacc⟩ := hSt.2.2.2.2.2.2.1
            have hRtot0 : R_loc pred + rcFull cfg.R_env R pred = 0 := by
              by_cases hz : R_loc pred + rcFull cfg.R_env R pred = 0
              · exact hz
              · exfalso
                rcases hSt.2.2.2.2.2.2.2 pred (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨_, ho⟩
                · exact hp0 h0
                · rw [hpNs] at hsc; cases hsc
                · rw [hHnone] at ho; cases ho
            have hrc1 : LkRcInv (H.insert pred eoP)
                (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) pred) :=
              ⟨pred :: addrs, lkRcAcc_alloc_leaf hacc hSt.2.1 hp0 hpNs hHnone
                (by rw [hhdrP]; rfl) hRtot0 (by rw [hchP]; intro _ h; cases h)⟩
            have hRl1 : ∀ q, rcSupp (rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) pred) q →
                LkLiveObjAtH (H.insert pred eoP) q := fun q hq => by
              by_cases hqp : q = pred
              · subst hqp; exact Or.inr (Or.inr ⟨eoP, by simp [LkHeapMap.insert]⟩)
              · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq
                exact lkLiveObjAtH_mono_on hle1 trivial (hSt.2.2.2.2.2.2.2 q hq)
            exact ⟨hle1, hwf1, hnd1, htc1, hmpzW1, hmpz1, hcs1, hrc1, hRl1⟩
        obtain ⟨hle1, hSt1⟩ := hStep1
        dsimp only
        by_cases hp0 : pred = 0#64
        · rw [ite_eq_left hp0]
          obtain ⟨hst1, hm1Mem⟩ := hRep 0#64 H1 m1 hle1.to_on
            (by rw [ite_eq_left rfl]; rw [ite_eq_left hp0] at hSt1; exact hSt1) hm1
          rw [ite_eq_left rfl] at hm1Mem
          exact ms_setErr0_sameH hm1Mem (by decide) fun m2 hm2 =>
            hQ 0#64 H1 m2 hst1 (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
        · rw [ite_eq_right hp0]
          rw [ite_eq_right hp0] at hSt1
          obtain ⟨hpredL, _⟩ := hpred hp0
          refine lkAlgRc_lit_mk_nat (X := fun _ _ _ _ => False) hFr lkPinBase_empty
            (lkHeapPin_empty H1) (fun _ => Nat.zero_le _) hSt1 hpredL hm1
            fun plit H2 m2 _ hle2 hSt2 hm2 hplit => ?_
          have hle12 : LkHeapLeOn
              (HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H H2 := by
            have hfp := liveFootprint_reach hSt.2.1 hSt.2.2.2.2.2.2.2
            have hsub := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1.to_on
              (fun _ hq => TwoZoneReach.root hq)
            exact hle1.to_on.trans (hle2.anti hsub)
          dsimp only
          by_cases hpl0 : plit = 0#64
          · rw [ite_eq_left hpl0]
            obtain ⟨hst2, hm2Mem⟩ := hRep 0#64 H2 m2 hle12
              (by rw [ite_eq_left rfl]; rw [ite_eq_left hpl0] at hSt2; exact hSt2) hm2
            rw [ite_eq_left rfl] at hm2Mem
            exact ms_setErr0_sameH hm2Mem (by decide) fun m3 hm3 =>
              hQ 0#64 H2 m3 hst2 (by rw [ite_eq_left rfl]; exact hm3) fun h => absurd rfl h
          · rw [ite_eq_right hpl0]
            rw [ite_eq_right hpl0] at hSt2
            refine lkAlgRc_expr_mk_lit (X := fun _ _ _ _ => False) hFr lkPinBase_empty
              (lkHeapPin_empty H2) (fun _ => Nat.zero_le _) hSt2 (hplit hpl0).2 hm2
              fun pe H3 m3 _ hle3 hSt3 hm3 hpe => ?_
            have hle123 : LkHeapLeOn
                (HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H H3 := by
              have hfp := liveFootprint_reach hSt.2.1 hSt.2.2.2.2.2.2.2
              have hsub := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle12
                (fun _ hq => TwoZoneReach.root hq)
              exact hle12.trans (hle3.anti hsub)
            dsimp only
            by_cases hpe0 : pe = 0#64
            · rw [ite_eq_left hpe0]
              obtain ⟨hst3, hm3Mem⟩ := hRep 0#64 H3 m3 hle123
                (by rw [ite_eq_left rfl]; rw [ite_eq_left hpe0] at hSt3; exact hSt3) hm3
              rw [ite_eq_left rfl] at hm3Mem
              exact ms_setErr0_sameH hm3Mem (by decide) fun m4 hm4 =>
                hQ 0#64 H3 m4 hst3 (by rw [ite_eq_left rfl]; exact hm4) fun h => absurd rfl h
            · rw [ite_eq_right hpe0]
              obtain ⟨hst3, hm3Mem⟩ := hRep pe H3 m3 hle123 hSt3 hm3
              exact hQ pe H3 m3 hst3 hm3Mem fun _ => ⟨.lit (.natVal (n - 1)), (hpe hpe0).2⟩
  | app fnE argE =>
    have h5 : BitVec.ofNat 32 (lkExprTag (LkExpr.app fnE argE)) = 5#32 := rfl
    rw [h5, ite_eq_right (by decide), ite_eq_left rfl]
    rcases he with ⟨fp, ap, hc, hfn, harg⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hfn ?_; dsimp only
    cases fnE with
    | const nm us =>
      have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
      rw [h4, ite_eq_left rfl]
      rcases hfn with ⟨nmp, usp, hcFn, hnm, _, _⟩
      refine liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine lkAlg_liveName_isNatOp hinv hnm fun op _ _ => ?_; dsimp only
      by_cases hop : op = 1#32
      · rw [ite_eq_left hop]
        refine liveCtor_ctorGetSpec hinv hcFn (i := 1) (by simp) (by decide) ?_
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        by_cases hus : (usp &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hus]
          refine liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide) ?_
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          obtain ⟨mF, hmF, hAF, hmAt⟩ := hm
          have hapNe : ap ≠ 0#64 := liveExprIn_ne_zero harg
          refine ms_lk_inc_spec hmAt (liveExprIn_liveObjAtH harg) fun m8 hext8 hm8 =>
            hQ ap (H.incAtN ap 1) m8 (msStep_of_heapExt hext8)
              (by rw [ite_eq_right hapNe]; exact ⟨mF, hmF, hAF, hm8⟩)
              fun _ => ⟨argE, liveExprIn_mono hext8.1 harg⟩
        · rw [ite_eq_right hus]
          exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
            fun h => absurd rfl h
      · rw [ite_eq_right hop]
        exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)
      · exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    split
    · rename_i h9; dsimp only [lkExprTag] at h9; exact absurd h9 (by decide)
    · split
      · rename_i h5; dsimp only [lkExprTag] at h5; exact absurd h5 (by decide)
      · exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h

theorem msMem_natLitToCtor_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_nat_lit_to_ctor" [i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.1
  refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  refine ⟨cfg.M, H, _, eE, ext, F_rest, hFr, lkAlgRcState_to_algHeapInv hSt, he, hmTZ,
    fun r H' m' hle hAlg' hm' hres => ?_⟩
  obtain ⟨hst, hm'⟩ := hRep r H' m' hle (lkAlgHeapInv_to_algRcState hAlg') hm'
  refine hQ r H' m' hst hm' fun hr0 => ?_
  obtain ⟨_, _, n, _, h0 | hpos⟩ := hres hr0
  · exact ⟨_, h0.2⟩
  · exact ⟨_, hpos.2⟩

theorem msMem_isStrOfList_ok {cfg Ψ H R A F d k s sE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hs : LiveExprIn H s sE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_is_str_oflist_app" [i64] [i32] (s, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hStrOfList
  have hinv := msMem_to_liveHeapInv hm
  dsimp only [lkIsStrOfListAppSpec, lkCps]
  have hsNe : s ≠ 0#64 := liveExprIn_ne_zero hs
  have hsNs : (s &&& 1#64) = 0#64 := by
    have hns := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hs).2.1
    unfold isTaggedScalar at hns; simpa using hns
  rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hsNe h0; exact h1 hsNs)]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hs ?_; dsimp only
  cases sE with
  | app fnE argE =>
    have h5 : BitVec.ofNat 32 (lkExprTag (LkExpr.app fnE argE)) = 5#32 := rfl
    rw [h5, ite_eq_right (by decide)]
    rcases hs with ⟨fp, _, hc, hfn, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    have hfNe : fp ≠ 0#64 := liveExprIn_ne_zero hfn
    have hfNs : (fp &&& 1#64) = 0#64 := by
      have hns := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hfn).2.1
      unfold isTaggedScalar at hns; simpa using hns
    rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hfNe h0; exact h1 hfNs)]
    refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hfn ?_; dsimp only
    cases fnE with
    | const nm us =>
      have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide)]
      rcases hfn with ⟨nmp, usp, hcFn, hnm, _, _⟩
      refine liveCtor_ctorGetSpec hinv hcFn (i := 1) (by simp) (by decide) ?_
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      by_cases hus : (usp &&& 1#64) = 0#64
      · rw [ite_eq_left hus]; exact hQ 0#32
      · rw [ite_eq_right hus]
        refine liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
        simp only [List.getElem_cons_zero]
        cases nm with
        | anonymous =>
          have hnm1 : nmp = 1#64 := hnm
          subst hnm1; rw [ite_eq_left (by decide)]; exact hQ 0#32
        | str pre bs =>
          rcases hnm with ⟨prep, sp, hcNm, hpre, hbs⟩
          have hnmEv : (nmp &&& 1#64) = 0#64 := by
            have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
          rw [ite_eq_right (by simp [hnmEv])]
          refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
          rw [ite_eq_right (by decide)]
          refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
          simp only [List.getElem_cons_zero]
          refine ms_liveName_isStr1_ro hinv hpre (by decide) fun isS => ?_; dsimp only
          by_cases hS0 : isS = 0#32
          · rw [ite_eq_left hS0]; exact hQ 0#32
          · rw [ite_eq_right hS0]
            refine liveCtor_ctorGetSpec hinv hcNm (i := 1) (by simp) (by decide) ?_
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact ms_liveStr_eqU64Le_ro hinv hbs (by decide) hQ
        | num _ _ =>
          rcases hnm with ⟨_, _, hcNm, _, _⟩
          have hnmEv : (nmp &&& 1#64) = 0#64 := by
            have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
          rw [ite_eq_right (by simp [hnmEv])]
          refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
          rw [ite_eq_left (by decide)]; exact hQ 0#32
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · exact hQ 0#32
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#32
    · rename_i h5; dsimp only [lkExprTag] at h5; exact absurd h5 (by decide)

theorem msMem_strLitToCtor_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_str_lit_to_ctor" [i64, i64] [i64] (cfg.rt, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hStrToCtor
  refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  refine ⟨H, eE, ext, F_rest, hSt.2.2.1.1, hSt.2.2.2.2.2.1, he, hFr, hmTZ,
    fun r H' m' hFr' hm' hr => ?_⟩
  have hle := lkFreshRcOk_to_heapLe hFr'
  obtain ⟨hwf', hnd', hmpz', hmpzB', hrc', hLive'⟩ :=
    lkFreshRcOk_to_lkRcAcc hSt.1 hSt.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.1
      hSt.2.2.2.2.2.2.2 hFr'
  have hEqR : (fun p => (R_loc p + rcFull cfg.R_env R p) +
      (if r = 0#64 then [] else [r]).count p) =
      (if r = 0#64 then (fun p => R_loc p + rcFull cfg.R_env R p)
       else rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) r) := by
    funext p; by_cases hr0 : r = 0#64
    · simp [hr0]
    · rw [ite_eq_right hr0, ite_eq_right hr0]; unfold rcAdd1
      by_cases hpr : p = r <;> simp [hpr, Ne.symm]
  have hSt' : LkAlgRcState cfg.M H'
      (if r = 0#64 then (fun p => R_loc p + rcFull cfg.R_env R p)
       else rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) r) :=
    ⟨hwf', hnd', lkFreshRcOk_to_heapTcWf hSt.2.2.1 hFr', hmpz', hmpzB',
      lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFr', hEqR ▸ hrc', hEqR ▸ hLive'⟩
  obtain ⟨hst, hm'⟩ := hRep r H' m' hle.to_on hSt' hm'
  exact hQ r H' m' hst hm' fun hr0 => let ⟨_, _, hlive⟩ := hr hr0; ⟨_, hlive⟩

theorem msMem_isEagerReduce_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_is_eager_reduce" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hIsEager
  have hinv := msMem_to_liveHeapInv hm
  dsimp only [lkTcIsEagerReduceSpec, lkCps]
  obtain ⟨hd, hsp, hhd⟩ := liveExprIn_appSpine hinv he
  refine ⟨hd, (lkExprAppDecomp eE).2.length, hsp, ?_⟩; dsimp only
  by_cases hn2 : BitVec.ofNat 64 (lkExprAppDecomp eE).2.length ≠ 2#64
  · rw [ite_eq_left hn2]; exact hQ 0#32
  · rw [ite_eq_right hn2]
    refine ⟨hd, (lkExprAppDecomp eE).2.length, hsp, ?_⟩
    refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hhd ?_; dsimp only
    cases hdec : (lkExprAppDecomp eE).1 with
    | const nm us =>
      rw [hdec] at hhd
      have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide)]
      rcases hhd with ⟨nmp, _, hcFn, hnm, _, _⟩
      refine liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      cases nm with
      | anonymous =>
        have hnm1 : nmp = 1#64 := hnm; subst hnm1; rw [ite_eq_left (by decide)]; exact hQ 0#32
      | str pre bs =>
        rcases hnm with ⟨prep, sp, hcNm, _, hbs⟩
        have hnmEv : (nmp &&& 1#64) = 0#64 := by
          have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
        rw [ite_eq_right (by simp [hnmEv])]
        refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
        rw [ite_eq_right (by decide)]
        refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
        simp only [List.getElem_cons_zero]
        by_cases hpre0 : (prep &&& 1#64) = 0#64
        · rw [ite_eq_left hpre0]; exact hQ 0#32
        · rw [ite_eq_right hpre0]
          refine liveCtor_ctorGetSpec hinv hcNm (i := 1) (by simp) (by decide) ?_
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact ms_liveStr_eqU64Le_ro hinv hbs (by decide) hQ
      | num _ _ =>
        rcases hnm with ⟨_, _, hcNm, _, _⟩
        have hnmEv : (nmp &&& 1#64) = 0#64 := by
          have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
        rw [ite_eq_right (by simp [hnmEv])]
        refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
        rw [ite_eq_left (by decide)]; exact hQ 0#32
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · exact hQ 0#32
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)

theorem msMem_isBoolTrue_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hBoolT
  have hinv := msMem_to_liveHeapInv hm
  dsimp only [lkTcIsBoolTrueSpec, lkCps]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
  cases eE with
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide)]
    rcases he with ⟨nmp, _, hc, hnm, _, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    cases nm with
    | anonymous =>
      have hnm1 : nmp = 1#64 := hnm; subst hnm1; rw [ite_eq_left (by decide)]; exact hQ 0#32
    | str pre bs =>
      rcases hnm with ⟨prep, sp, hcNm, hpre, hbs⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine ms_liveName_isStr1_ro hinv hpre (by decide) fun isB => ?_; dsimp only
      by_cases hB0 : isB = 0#32
      · rw [ite_eq_left hB0]; exact hQ 0#32
      · rw [ite_eq_right hB0]
        refine liveCtor_ctorGetSpec hinv hcNm (i := 1) (by simp) (by decide) ?_
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact ms_liveStr_eqU64Le_ro hinv hbs (by decide) hQ
    | num _ _ =>
      rcases hnm with ⟨_, _, hcNm, _, _⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_left (by decide)]; exact hQ 0#32
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#32
    · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)

theorem msMem_isQuotName_ok {cfg Ψ H R A F d k nm nmN m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ r, Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_is_quot_name" [i64] [i32] (nm, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.2
  exact lkAlg_isQuotName_live (msMem_to_liveHeapInv hm) hnm fun r _ _ _ => hQ r

theorem msMem_isCtorApp_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_is_constructor_app" [i64, i64] [i32] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.1
  have hinv := msMem_to_liveHeapInv hm
  have hmpzB := msMem_to_mpzBound hm
  rcases hm with ⟨mF, _, _, _, dyn, cs, _, ngPfx, ngIdx, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hmem⟩
  have hTcSt : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨Fe, hCovM⟩ : ∃ Fe,
      (lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Fe) m := ⟨_, by fperm hmem⟩
  have hEnv : ∃ Fe', (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆ Fe') m :=
    ⟨Fe, sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hCovM⟩
  have hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (cfg.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hc0
    obtain ⟨mE, mR, huE, hdE, hCov, _⟩ := sep_iff.mp hCovM
    rcases lkEnvLiveMemCov_to_liveMem hCov.1 with ⟨_, es, cE, len, tomb, ver, up, qi, tl, sl,
      _, _, _, _, _, _, hmE⟩
    unfold lkEnvStructMem at hmE
    obtain ⟨Re, hcapE⟩ : ∃ Re, (cell64 (cfg.envP + 8#64) cE ⋆ Re) mE := ⟨_, by fperm hmE⟩
    have hcapM : (cell64 (cfg.envP + 8#64) cE ⋆ (Re ⋆ Eq mR)) m := by
      have h0 := sep_iff.mpr ⟨mE, mR, huE, hdE, hcapE, rfl⟩; fperm h0
    have heq : cap = cE :=
      Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 hcapM))
    subst heq; exact hCov.2.2 cap Re hcapE hc0
  exact lkAlg_isCtorApp_live hinv hmpzB hTcSt hEnv hPow he fun r _ _ => hQ r

theorem msMem_isDelta_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ ci, (ci ≠ 0#64 → (∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs cfg.R_env R H ci) ∧
      ∃ nm us, lkExprGetAppFn eE = .const nm us) → Q (ci, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_is_delta" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta
  exact msMem_isDelta_spec hm he fun ci hci => hQ ci fun hci0 =>
    let ⟨dv, nm, us, hciL, hRci, hfn⟩ := hci hci0
    ⟨⟨.defnInfo dv, hciL, hRci⟩, ⟨nm, us, hfn⟩⟩

theorem msMem_nameEq_ok {cfg Ψ H R A F d k a nmA b nmB m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (ha : LiveNameIn H a nmA) (hb : LiveNameIn H b nmB) (hQ : ∀ r, Q (r, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_name_eq" [i64, i64, i64] [i32] (cfg.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_nameEq
  exact liveNameIn_lkNameEqSpec (msMem_to_liveHeapInv hm) (msMem_to_mpzWf_delta hm) ha hb (hQ _)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msMem_toProjIdx_ok
#assert_std3 msMem_natSizeInBytes_ok
#assert_std3 msMem_checkNatSize_ok
#assert_std3 msMem_natToU64Sat_ok
#assert_std3 msMem_natBeq_ok
#assert_std3 msMem_exprToNatVal_ok
#assert_std3 msMem_getCountArg_ok
#assert_std3 msMem_nameIsNatOp_ok
#assert_std3 msMem_natSucc_ok
#assert_std3 msMem_reduceNatBinop_strict_valid_ok
#assert_std3 msMem_reduceNatBinop_checked_ok_of_boundary
#assert_std3 msMem_isNatZero_ok
#assert_std3 msMem_isNatSucc_ok
#assert_std3 msMem_natLitToCtor_ok
#assert_std3 msMem_isStrOfList_ok
#assert_std3 msMem_strLitToCtor_ok
#assert_std3 msMem_isEagerReduce_ok
#assert_std3 msMem_isBoolTrue_ok
#assert_std3 msMem_isQuotName_ok
#assert_std3 msMem_isCtorApp_ok
#assert_std3 msMem_isDelta_ok
#assert_std3 msMem_nameEq_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3c
